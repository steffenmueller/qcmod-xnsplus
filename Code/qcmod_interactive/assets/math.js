/* Local LaTeX typesetting shared by preparation and run reports. */
window.QCMath = {
  escape: value => String(value).replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c])),
  html(tex) { return katex.renderToString(String(tex), {throwOnError:false, strict:'ignore', output:'htmlAndMathml'}); },
  rational(value) {
    const text=String(value); const match=text.match(/^(-?\d+)\/(\d+)$/);
    return match ? (match[1][0]==='-'?'-':'')+'\\frac{'+match[1].replace('-','')+'}{'+match[2]+'}' : text;
  },
  point(number) { return this.html('P_{'+number+'}'); },
  title(level='N') {
    document.getElementById('title').innerHTML='Quadratic Chabauty for '+this.html('X_{\\mathrm{ns}}^{+}('+level+')');
    document.title='Quadratic Chabauty for X_ns+('+level+')';
  },
  render(root=document) { root.querySelectorAll('[data-tex]').forEach(node=>{katex.render(node.dataset.tex,node,{throwOnError:false,strict:'ignore'});}); }
};
