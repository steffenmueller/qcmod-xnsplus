"""The original interface server with portable, source-checked menu metadata."""
import argparse
import copy
import html
import json
import math
import mimetypes
import re
import threading
import time
import uuid
from pathlib import Path
from urllib.parse import urlparse, parse_qs, urlencode
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import workflow
import web_run
import portable_metadata as model_database
import complement
from exact_geometry import rational
ROOT = Path(__file__).resolve().parent
DATASET = workflow.PROJECT / 'Models for X_ns+(N)'
OUTPUT = workflow.PROJECT / 'Code/Data/interactive_runs/menu_choices'
PREPARED_LEVELS = (13, 17, 19, 23, 29)


def check_references(references):
    for reference in references:
        if model_database.file_status(DATASET, reference)['status'] != 'applicable':
            raise ValueError('Geometric input changed: ' + reference['path'])


def levels_overview():
    """Levels with geometric data in the kit, for the landing page (display only)."""
    manifest = json.loads((workflow.PROJECT / 'MANIFEST.json').read_text())
    rows = []
    for level in manifest['levels']:
        try:
            document = model_database.load(level)
        except ValueError as error:
            rows.append({'level': level, 'available': False, 'reason': str(error)}); continue
        menu = document['menu']
        unipatches = []
        for model in menu['models']:
            for prime in model.get('certified_primes', []):
                preview = menu['profiles'].get(f"{model['model']}:{prime}")
                if preview and preview['counts']['finite_bad_boundary'] + preview['counts']['infinity'] == 0 \
                        and prime in (model.get('fitting_primes') or []) and preview['control_limit'].get('count_feasible'):
                    unipatches.append({'model': model['model'], 'prime': prime})
        rows.append({'level': level, 'available': True, 'genus': menu.get('genus'), 'models': len(menu['models']),
                     'runnable': level in PREPARED_LEVELS and web_run.execution_readiness(level)['status'] == 'ready',
                     'previews': len(menu['profiles']), 'unipatches': unipatches})
    return rows


def menu_data(level):
    started = time.perf_counter()
    document = model_database.load(level)
    data = copy.deepcopy(document['menu'])
    for model in data['models']:
        model['path'] = str(workflow.PROJECT / model['path'])
    data['execution'] = web_run.execution_readiness(level)
    # Recommendation overrides (23 Oct 2026): verified-to-finish pairs with a complementary model.
    overrides = json.loads((ROOT / 'recommendations.json').read_text()).get('levels', {}) if (ROOT / 'recommendations.json').exists() else {}
    override = overrides.get(str(level))
    if override and any(m['model'] == override['model'] for m in data['models']):
        data['recommended'] = override['model']
        for m in data['models']:
            if m['model'] == override['model'] and override['prime'] in m.get('certified_primes', []):
                m['recommended_prime'] = override['prime']
        data['recommendation'] = {'override': True, 'model': override['model'], 'prime': override['prime'],
                                  'complement': override.get('complement'), 'note': override.get('note'), 'evidence': override.get('evidence')}
    for profile in data['profiles'].values():
        profile['execution'] = data['execution']
    data['load_ms'] = round((time.perf_counter() - started) * 1000, 2)
    return data


def selected_profile(level, model, prime):
    started = time.perf_counter()
    document = model_database.load(level)
    profile = copy.deepcopy(document['menu']['profiles'].get(f'{model}:{prime}'))
    if profile is None:
        raise ValueError('No data available')
    if level == 13:
        profile = model_database.fresh_n13(document, model, prime, profile)
    profile['execution'] = web_run.execution_readiness(level)
    profile['selection_wall_ms'] = round((time.perf_counter() - started) * 1000, 2)
    return profile


def validate_choices(data, choice):
    model = next((m for m in data['models'] if m['model'] == choice.get('model')), None)
    if not model:
        raise ValueError('Select a catalogue model.')
    prime = choice.get('prime')
    if type(prime) is not int or prime < 3 or any(prime % d == 0 for d in range(2, int(prime**0.5) + 1)):
        raise ValueError('Choose an odd prime.')
    if data['level'] in PREPARED_LEVELS and prime not in model['certified_primes']:
        raise ValueError('This model/prime lacks applicable passing fresh preparation.')
    profile = data['profiles'].get(f"{model['model']}:{prime}")
    if profile:
        ids = {p['id'] for p in profile['points']}
        if choice.get('base') not in ids or not set(choice.get('controls', [])) <= ids:
            raise ValueError('Choose valid points for this model and prime.')
        if choice['base'] in choice['controls']:
            raise ValueError('The base point cannot also be a control point.')
        available = len(ids - {choice['base']} - set(choice['controls']))
        if len(set(choice['controls'])) != len(choice['controls']):
            raise ValueError('Select distinct control points.')
        minimum = profile['control_limit']['minimum_fitting_points']
        if minimum is None:
            raise ValueError('Fitting requirements are unavailable for this model and prime.')
        if available != 2:
            raise ValueError('Leave exactly 2 non-base points for height fitting; reserve every other eligible point as a control.')
        if not profile['control_limit']['count_feasible']:
            raise ValueError('This model/prime cannot fit the pairing with exactly two non-base points.')
    else:
        raise ValueError('Point choices require a matching geometric preview.')
    for key in ('working', 'series'):
        if type(choice.get(key)) is not int or choice[key] <= 0:
            raise ValueError(f'{key} must be a positive integer.')
    if choice.get('rank') not in ('Yes', 'No'):
        raise ValueError('Record the rank check as Yes or No.')
    if choice.get('splitting') not in ('hecke_equivariant', 'unit_root') or choice.get('logarithm') != 'iwasawa':
        raise ValueError('Unsupported height conventions.')
    if choice.get('splitting') == 'unit_root' and profile and profile['ordinarity'].get('ordinary') is not True:
        raise ValueError('Unit-root splitting requires certified ordinarity.')
    if choice.get('complement_of') is not None:
        complement._campaign(str(choice['complement_of']))   # must name an existing run
    if choice.get('budget') not in ('unlimited', 'finite'):
        raise ValueError('Select an execution budget.')
    if choice['budget'] == 'finite' and (type(choice.get('cpu_hours')) not in (int, float) or choice['cpu_hours'] <= 0):
        raise ValueError('Enter a positive CPU-hour limit.')
    readiness = profile.get('execution') or data.get('execution') or web_run.execution_readiness(data['level'])
    if readiness['status'] != 'ready':
        raise ValueError(readiness['message'])
    return {'schema': 'qcmod-menu-choices-v1', 'level': data['level'], 'choices': choice,
            'model_sha256': model['sha256'], 'status': 'choices_only_requires_fresh_validation',
            'point_selection_pending': profile is None, 'created_at': workflow.stamp()}

def json_safe(value):
    # Historical CPU-only process receipts used Infinity for absent cutoffs.
    # Browsers require standard JSON; null preserves the unlimited meaning.
    if isinstance(value, float) and not math.isfinite(value): return None
    if isinstance(value, dict): return {key:json_safe(item) for key,item in value.items()}
    if isinstance(value, list): return [json_safe(item) for item in value]
    return value

def model_page(source, download_url):
    """Readable model source; the download retains the exact Magma bytes."""
    return ('<!doctype html><html lang="en"><meta charset="utf-8">'
            '<meta name="viewport" content="width=device-width,initial-scale=1">'
            '<title>' + html.escape(source.name) + '</title>'
            '<link rel="stylesheet" href="/assets/ui.css">'
            '<style>main{max-width:1100px;margin:40px auto;padding:0 24px}'
            'pre{white-space:pre-wrap;overflow-wrap:anywhere;font:13px/1.6 monospace;'
            'background:white;border:1px solid #ddd;border-radius:8px;padding:24px}'
            'h1{font-size:24px;text-align:left}a{display:inline-block;margin:12px 0}</style>'
            '<main><h1>' + html.escape(source.name) + '</h1><a href="' +
            html.escape(download_url,quote=True) + '">Download Magma file</a><pre>' +
            html.escape(source.read_text()) + '</pre></main></html>')

def serve(level, port):
    class Handler(BaseHTTPRequestHandler):
        def run_connection(self, identifier, viewer):
            expected = 'http://' + self.headers.get('Host', '')
            if self.headers.get('Origin') not in (None, expected) or self.headers.get('Sec-Fetch-Site') == 'cross-site':
                self.reply(403, {'error': 'Open the local run page.'}); return
            status = web_run.viewer_presence(identifier, viewer, sequence=time.time_ns())
            if status['status'] != 'connected':
                self.reply(204, b'', 'text/event-stream'); return
            self.send_response(200)
            self.send_header('Content-Type', 'text/event-stream')
            self.send_header('Cache-Control', 'no-store')
            self.end_headers()
            try:
                while True:
                    self.wfile.write(b': run page connected\n\n')
                    self.wfile.flush()
                    status = web_run.viewer_presence(identifier, viewer, sequence=time.time_ns())
                    if status['status'] != 'connected':
                        break
                    time.sleep(2)
            except OSError:
                # Sleep and network loss also close sockets. Only /presence's
                # explicit pagehide notification may mark this page closed.
                pass

        def reply(self, code, value, kind='application/json', download=None):
            raw = value if isinstance(value, bytes) else value.encode() if isinstance(value, str) else json.dumps(json_safe(value),allow_nan=False).encode()
            self.send_response(code)
            self.send_header('Content-Type', kind)
            if download is not None:
                self.send_header('Content-Disposition', f'attachment; filename="{download}"')
            self.send_header('Cache-Control', 'no-store')
            self.end_headers()
            self.wfile.write(raw)
        def do_GET(self):
            url = urlparse(self.path)
            query = parse_qs(url.query)
            try:
                if url.path == '/':
                    self.reply(200, (ROOT / 'menu.html').read_text(), 'text/html; charset=utf-8')
                elif url.path.startswith('/assets/'):
                    path = (ROOT / url.path.lstrip('/')).resolve()
                    if not path.is_relative_to(ROOT / 'assets') or not path.is_file(): raise ValueError('Unknown asset')
                    self.reply(200,path.read_bytes(),mimetypes.guess_type(path.name)[0] or 'application/octet-stream')
                elif url.path == '/kit-info':
                    self.reply(200, {'root': str(workflow.PROJECT), 'engine': 'qcmod-xnsplus'})
                elif url.path == '/run':
                    self.reply(200, (ROOT / 'dashboard.html').read_text(), 'text/html; charset=utf-8')
                elif url.path == '/status':
                    self.reply(200, web_run.snapshot(query['run'][0]))
                elif url.path == '/connection':
                    self.run_connection(query['run'][0], query['viewer'][0])
                elif url.path == '/report':
                    name = query['file'][0]
                    if name not in ('report.md','coding_agent_report.md','combined_report.md','execution/magma.log','preflight/execution/magma.log','calculation/execution/magma.log'):
                        raise ValueError('Unknown report')
                    campaign = web_run.campaign_path(query['run'][0])
                    path = campaign / name
                    if not path.exists(): path = campaign / 'calculation' / name
                    self.reply(200, path.read_text(), 'text/plain; charset=utf-8')
                elif url.path == '/menu':
                    requested = int(query.get('level', [level or 0])[0])
                    if requested < 1:
                        raise ValueError('No data available')
                    data = menu_data(requested)
                    if not data['models']:
                        raise ValueError('No data available')
                    self.reply(200, data)
                elif url.path == '/profile':
                    self.reply(200, selected_profile(int(query['level'][0]), query['model'][0], int(query['prime'][0])))
                elif url.path == '/complement':
                    self.reply(200, complement.candidates(query['run'][0]))
                elif url.path == '/combine':
                    self.reply(200, complement.combine(query['run'][0], query['with'][0]))
                elif url.path == '/levels':
                    self.reply(200, levels_overview())
                elif url.path == '/readiness':
                    self.reply(200, web_run.execution_readiness(int(query['level'][0])))
                elif url.path == '/model':
                    if 'run' in query:
                        source = web_run.model_source(query['run'][0])
                    else:
                        models = workflow.catalogue(int(query['level'][0]))
                        model = next(m for m in models if m['model'] == query['id'][0])
                        source = Path(model['path'])
                    if query.get('download') == ['1']:
                        self.reply(200, source.read_bytes(), 'text/plain; charset=utf-8', download=source.name)
                    else:
                        params = {key: value[0] for key, value in query.items()}
                        params['download'] = '1'
                        self.reply(200, model_page(source, '/model?' + urlencode(params)), 'text/html; charset=utf-8')
                else:
                    self.reply(404, {'error': 'Not found'})
            except (ValueError, KeyError, StopIteration, AssertionError, OSError) as error:
                self.reply(400, {'error': 'No data available' if url.path == '/menu' else str(error) or 'Unknown model.'})
        def do_POST(self):
            origin = self.headers.get('Origin')
            expected = 'http://' + self.headers.get('Host', '')
            if self.path not in ('/choices','/stop','/presence') or origin != expected or self.headers.get('Content-Type') != 'application/json':
                self.reply(403, {'error': 'Submit from the local menu.'}); return
            try:
                length = int(self.headers.get('Content-Length', 0))
                if not 0 < length <= 16384:
                    raise ValueError('Invalid submission size.')
                choice = json.loads(self.rfile.read(length))
                if self.path == '/presence':
                    self.reply(200, web_run.viewer_presence(choice['run'], choice['viewer'], choice.get('active', True), choice.get('sequence', time.time_ns()))); return
                if self.path == '/stop':
                    web_run.stop(choice['run'])
                    self.reply(200, {'status':'stop_requested'}); return
                data = menu_data(int(choice['level']))
                record = validate_choices(data, choice)
                OUTPUT.mkdir(parents=True, exist_ok=True)
                path = OUTPUT / (uuid.uuid4().hex + '.json')
                workflow.save(path, record)
                identifier = web_run.dispatch(record, choice.get('submission_id'))
                if choice.get('complement_of'):
                    complement.record_link(str(choice['complement_of']), identifier)
                self.reply(202, {'run':identifier, 'url':'/run?run='+identifier, 'status':'queued'})
            except (ValueError, KeyError, TypeError, OSError) as error:
                self.reply(400, {'error': str(error)})
        def log_message(self, *args):
            pass
    server = ThreadingHTTPServer(('127.0.0.1', port), Handler)
    print(json.dumps({'menu_url': f'http://127.0.0.1:{server.server_port}'}), flush=True)
    done = threading.Event()
    watcher = threading.Thread(target=web_run.monitor_pages, args=(done,), daemon=True)
    watcher.start()
    try:
        server.serve_forever()
    finally:
        done.set()
        watcher.join()

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--level', type=int)
    parser.add_argument('--port', default=0, type=int)
    args = parser.parse_args()
    serve(args.level, args.port)
