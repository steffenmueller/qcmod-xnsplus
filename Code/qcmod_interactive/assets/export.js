/* Freeze the rendered results, including mathematics and fonts, into one offline file. */
(() => {
  const button = document.getElementById('downloadHtml');

  async function resource(url) {
    const response = await fetch(url, {signal: AbortSignal.timeout(15000)});
    if (!response.ok) throw new Error('Could not embed ' + new URL(url, location.href).pathname);
    return response;
  }

  async function dataUrl(url) {
    const blob = await (await resource(url)).blob();
    return new Promise((resolve, reject) => {
      const reader = new FileReader();
      reader.onload = () => resolve(reader.result);
      reader.onerror = () => reject(new Error('Could not embed an asset'));
      reader.readAsDataURL(blob);
    });
  }

  async function stylesheet(url) {
    let css = await (await resource(url)).text();
    // The bundled KaTeX fonts are woff2. Remove its unused woff/ttf fallbacks.
    css = css.replace(/,url\([^)]*\.(?:woff|ttf)\)\s*format\([^)]*\)/g, '');
    const assets = [...new Set([...css.matchAll(/url\(["']?([^"')]+)["']?\)/g)].map(match => match[1]))];
    const embedded = await Promise.all(assets.map(async asset => [asset, await dataUrl(new URL(asset, url))]));
    for (const [asset, data] of embedded) css = css.replaceAll(asset, data);
    return css;
  }

  function recordSection(root, id, title, text) {
    const details = document.createElement('details');
    details.id = id;
    details.className = 'panel shared-record';
    const summary = document.createElement('summary');
    summary.textContent = title;
    const pre = document.createElement('pre');
    pre.textContent = text; // Reports and model source are text, never executable HTML.
    details.append(summary, pre);
    root.querySelector('main').append(details);
  }

  async function exportPage() {
    // Clone before any asynchronous work, preserving a single displayed snapshot.
    const root = document.documentElement.cloneNode(true);
    const styles = [...document.querySelectorAll('link[rel="stylesheet"]')].map(link => link.href);
    const records = [...root.querySelectorAll('#reports a')].filter(link => {
      const url = new URL(link.getAttribute('href'), location.href);
      return url.pathname === '/report' && ['report.md', 'coding_agent_report.md'].includes(url.searchParams.get('file'));
    }).map(link => ({url: new URL(link.getAttribute('href'), location.href), title: link.textContent,
      id: new URL(link.getAttribute('href'), location.href).searchParams.get('file') === 'report.md' ? 'shared-report' : 'shared-review'}));
    const model = root.querySelector('#settings a');
    if (model) {
      const url = new URL(model.getAttribute('href'), location.href);
      url.searchParams.set('download', '1');
      records.push({url, title: 'Exact model used in this run', id: 'shared-model'});
    }
    const [css, texts, images, license] = await Promise.all([
      Promise.all(styles.map(stylesheet)),
      Promise.all(records.map(async record => (await resource(record.url)).text())),
      Promise.all([...root.querySelectorAll('img[src]')].map(async img => [img, await dataUrl(new URL(img.getAttribute('src'), location.href))])),
      resource('/assets/katex/LICENSE').then(response => response.text())
    ]);
    for (const [img, data] of images) img.setAttribute('src', data);
    root.querySelectorAll('script, link, base, meta[http-equiv], .action-row, #error').forEach(node => node.remove());
    // A static document has no polling, run controls or network access.
    const policy = document.createElement('meta');
    policy.httpEquiv = 'Content-Security-Policy';
    policy.content = "default-src 'none'; style-src 'unsafe-inline'; font-src data:; img-src data:; base-uri 'none'; form-action 'none'";
    const style = document.createElement('style');
    style.textContent = css.join('\n');
    root.querySelector('head').append(policy, style);
    records.forEach((record, index) => recordSection(root, record.id, record.title, texts[index]));
    for (const link of root.querySelectorAll('a[href]')) {
      const url = new URL(link.getAttribute('href'), location.href);
      const id = url.pathname === '/model' ? 'shared-model' : url.pathname === '/report' ? 'shared-report' : null;
      if (id && records.some(record => record.id === id)) {
        link.setAttribute('href', '#' + id);
        // The record is visible when followed without JavaScript.
        root.querySelector('#' + id).open = true;
      } else if (url.origin === location.origin) link.removeAttribute('href');
      link.removeAttribute('target');
    }
    const note = document.createElement('p');
    note.className = 'section-meta shared-note';
    note.textContent = 'Offline copy · Run ' + new URLSearchParams(location.search).get('run') + ' · Saved ' + new Date().toISOString();
    root.querySelector('header').append(note);
    root.querySelector('head').append(document.createComment('KaTeX and embedded fonts license:\n' + license.replaceAll('--', '—')));
    return '<!doctype html>\n' + root.outerHTML;
  }

  button.addEventListener('click', async () => {
    button.disabled = true;
    button.textContent = 'Preparing HTML…';
    try {
      const html = await exportPage();
      const url = URL.createObjectURL(new Blob([html], {type: 'text/html;charset=utf-8'}));
      const link = document.createElement('a');
      link.href = url;
      link.download = 'QCMod-N' + button.dataset.level + '-p' + button.dataset.prime + '-' + new URLSearchParams(location.search).get('run').slice(0, 8) + '.html';
      document.body.append(link);
      link.click();
      link.remove();
      setTimeout(() => URL.revokeObjectURL(url), 60000);
    } catch (error) {
      document.getElementById('error').textContent = 'HTML export failed: ' + error.message + '. Please try again.';
    } finally {
      button.disabled = false;
      button.textContent = 'Download HTML';
    }
  });
})();
