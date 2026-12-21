"""Complementary charts (temporary feature, 23 October 2026).

After a run finishes, offer other catalogue models at the SAME prime whose good
affine residue disks cover every disk the finished chart left out (or, for an
unipatch, other unipatches as an optional cross-check), and combine
two finished runs disk by disk on the canonical residue-disk inventory.

Everything here reads finished-run evidence and the kit's geometric previews.
It never alters a run's inputs, starts arithmetic, or transports p-adic roots
between charts (the kit ships no birational maps between models), so roots that
are not recognised rational points are compared by count only.
"""
from pathlib import Path
import datetime as dt
import re
import workflow
import web_run


def _campaign(identifier):
    campaign = web_run.campaign_path(identifier)
    if not (campaign / 'choices.json').exists():
        raise ValueError('Unknown run')
    return campaign


def _state(campaign):
    return workflow.load(campaign / 'state.json')


def _choices(campaign):
    return workflow.load(campaign / 'choices.json')['choices']


def _size_key(model):
    return (model.get('degree_y') or 0, model.get('discriminant_degree') or 0)


def existing_complements(identifier):
    """Runs submitted as complementary to this one (by their recorded link)."""
    rows = []
    for path in sorted(web_run.CAMPAIGNS.glob('*/choices.json')):
        try:
            choices = workflow.load(path)['choices']
        except (ValueError, KeyError, OSError):
            continue
        if choices.get('complement_of') == identifier:
            rows.append({'run': path.parent.name, 'model': choices['model'], 'prime': choices['prime'],
                         'status': _state(path.parent).get('status')})
    return rows


def candidates(identifier):
    """Other models at the same prime that would complete (or cross-check) this run."""
    import menu
    campaign = _campaign(identifier)
    choices = _choices(campaign)
    state = _state(campaign)
    if state['status'] != 'finished':
        return {'status': state['status'], 'candidates': [], 'mode': None}
    config = workflow.load(campaign / 'calculation/configuration.json')
    display = web_run.point_display(campaign, config)
    level, prime = choices['level'], choices['prime']
    uncovered = [d['disk_id'] for d in display['disks'] if d['kind'] != 'good_affine']
    mode = 'complete' if uncovered else 'crosscheck'
    data = menu.menu_data(level)
    rows = []
    for model in data['models']:
        if model['model'] == choices['model']:
            continue
        preview = data['profiles'].get(f"{model['model']}:{prime}")
        if not preview:
            continue
        good = {d['disk_id'] for d in preview['coverage'] if d['kind'] == 'good_affine'}
        covered = [i for i in uncovered if i in good]
        counts = preview['counts']
        unipatch = counts['finite_bad_boundary'] + counts['infinity'] == 0
        if mode == 'complete' and len(covered) != len(uncovered):
            continue
        if mode == 'crosscheck' and not unipatch:
            continue
        usable = {p['id'] for p in preview['all_points'] if p['usable']}
        feasible = prime in (model.get('fitting_primes') or []) and bool(preview['control_limit'].get('count_feasible'))
        rows.append({'model': model['model'], 'name': Path(model['path']).name, 'degree_y': model.get('degree_y'),
                     'degree_x': model.get('degree_x'), 'discriminant_degree': model.get('discriminant_degree'),
                     'coefficient_digits': max(model.get('coefficient_digits') or [0]),
                     'covers': len(covered), 'uncovered': len(uncovered), 'unipatch': unipatch,
                     'good_affine': counts['good_affine'], 'proper': counts['proper'],
                     'feasible': feasible, 'maximum_controls': preview['control_limit'].get('maximum'),
                     'base_usable': choices['base'] in usable,
                     'controls_usable': [c for c in choices['controls'] if c in usable],
                     'usable_points': sorted(usable)})
    rows.sort(key=lambda r: (not r['feasible'], _size_key(r)))
    recommended = next((r['model'] for r in rows if r['feasible']), None)
    return {'status': 'finished', 'mode': mode, 'prime': prime, 'level': level, 'model': choices['model'],
            'uncovered': len(uncovered), 'total': len(display['disks']), 'candidates': rows,
            'recommended': recommended, 'existing': existing_complements(identifier),
            'rank': choices.get('rank'), 'base': choices['base'], 'controls': choices['controls'],
            'working': choices['working'], 'series': choices['series']}


def record_link(first, second):
    """Append the second run to the first run's complemented_by list."""
    campaign = _campaign(first)
    path = campaign / 'complemented_by.json'
    value = workflow.read_json_if_present(path)
    runs = value.get('runs', [])
    if second not in runs:
        runs.append(second)
    workflow.save(path, {'purpose': 'complementary_chart_links', 'runs': runs})


def _disk_table(snapshot):
    conclusion = snapshot.get('conclusion') or {}
    disks = conclusion.get('disks') or []
    if not disks or any('canonical_disk_id' not in d for d in disks):
        raise ValueError('This run has no canonical residue-disk identification; its results cannot be combined.')
    table = {}
    for d in disks:
        zeroes = d.get('zeroes') or []
        table[d['canonical_disk_id']] = {
            'number': d.get('number'), 'kind': d['kind'], 'state': d.get('state'),
            'roots': len(zeroes),
            'points': sorted({z['id'] for z in zeroes if z.get('id')}),
            'unidentified': [{'native': z.get('native'), 'precision': z.get('precision')} for z in zeroes if not z.get('id')],
            'precision': min([int(z['precision']) for z in zeroes if str(z.get('precision', '')).isdigit()] or [None]) if zeroes else None}
    return table


def combine(first, second, write=True):
    """Disk-by-disk combination of two finished runs at the same prime."""
    A, B = _campaign(first), _campaign(second)
    for campaign in (A, B):
        if _state(campaign)['status'] != 'finished':
            raise ValueError('Both runs must have finished with passing validation before they can be combined.')
    ca, cb = _choices(A), _choices(B)
    if ca['level'] != cb['level'] or ca['prime'] != cb['prime']:
        raise ValueError('Runs can only be combined for the same curve and the same prime.')
    sa, sb = web_run.snapshot(first), web_run.snapshot(second)
    ta, tb = _disk_table(sa), _disk_table(sb)
    ids = sorted(set(ta) | set(tb))
    if set(ta) != set(tb):
        raise ValueError('The two runs enumerate different residue-disk inventories.')
    rows, mismatches, missing, unresolved, points = [], [], [], [], {}
    records = {}   # chart -> point id -> coordinates on THAT chart
    for name, campaign in (('first', A), ('second', B)):
        config = workflow.load(campaign / 'calculation/configuration.json')
        records[name] = {rec['id']: rec['coordinates'] for rec in config['points']['records']}
    for i in ids:
        a, b = ta[i], tb[i]
        good_a, good_b = a['kind'] == 'good_affine', b['kind'] == 'good_affine'
        responsible = 'first' if good_a else 'second' if good_b else None
        row = {'disk': i, 'first': a, 'second': b, 'responsible': responsible, 'consistent': None}
        if good_a and good_b:
            row['consistent'] = (a['roots'] == b['roots'] and a['points'] == b['points']
                                 and (a['state'] == 'unresolved') == (b['state'] == 'unresolved'))
            if not row['consistent']:
                mismatches.append(i)
        if responsible is None:
            missing.append(i)
        else:
            chart = a if responsible == 'first' else b
            for pid in chart['points']:
                points[pid] = {'coordinates': records[responsible].get(pid), 'chart': responsible}
            if chart['state'] == 'unresolved' or chart['unidentified']:
                unresolved.append({'disk': i, 'chart': responsible, 'state': chart['state'], 'roots': chart['unidentified']})
        rows.append(row)
    precision = [s['conclusion']['precision'].get('root_guarantee') for s in (sa, sb)]
    assumptions = sorted({str(x) for s in (sa, sb) for x in (s['conclusion'].get('assumptions') or [])})
    verdict = {'coverage_complete': not missing, 'consistent': not mismatches, 'all_resolved': not unresolved,
               'provable': not missing and not mismatches and not unresolved}
    result = {'first': {'run': first, 'model': ca['model'], 'rank': ca.get('rank'), 'validation_passed': sa['conclusion']['validation'].get('passed'), 'root_guarantee': precision[0]},
              'second': {'run': second, 'model': cb['model'], 'rank': cb.get('rank'), 'validation_passed': sb['conclusion']['validation'].get('passed'), 'root_guarantee': precision[1]},
              'level': ca['level'], 'prime': ca['prime'], 'disks': rows, 'missing': missing, 'mismatches': mismatches,
              'unresolved': unresolved, 'points': [{'id': k, 'coordinates': v['coordinates'], 'chart': v['chart']} for k, v in sorted(points.items())],
              'minimum_root_guarantee': min(p for p in precision if p is not None) if any(p is not None for p in precision) else None,
              'assumptions': assumptions, 'rank_conditional': not (ca.get('rank') == 'Yes' and cb.get('rank') == 'Yes'),
              'verdict': verdict, 'created_at': dt.datetime.now(dt.timezone.utc).isoformat(),
              'scope': 'Disk-by-disk combination of two finished QC runs at the same prime on the canonical residue-disk inventory. '
                       'Unidentified p-adic roots are compared by count only; no Mordell-Weil sieve is performed.'}
    if write:
        for campaign in (A, B):
            workflow.save(campaign / 'combined_report.json', result)
            (campaign / 'combined_report.md').write_text(markdown(result))
    return result


def markdown(result):
    v = result['verdict']
    lines = [f"# Combined determination: X_ns+({result['level']}) at p={result['prime']}", '',
             f"First run {result['first']['run']} ({result['first']['model']}), second run {result['second']['run']} ({result['second']['model']}).", '',
             f"Coverage complete: {v['coverage_complete']}. Cross-checks consistent: {v['consistent']}. All responsible disks resolved: {v['all_resolved']}.",
             f"Minimum certified root precision: {result['minimum_root_guarantee']} digits. Rank conditional: {result['rank_conditional']}.", '',
             '| Canonical disk | first: kind / state / roots / points | second: kind / state / roots / points | responsible | cross-check |', '|---|---|---|---|---|']
    for r in result['disks']:
        f = lambda c: f"{c['kind']} / {c['state']} / {c['roots']} / {', '.join(c['points']) or '-'}"
        lines.append(f"| {r['disk']} | {f(r['first'])} | {f(r['second'])} | {r['responsible'] or 'NONE'} | {'' if r['consistent'] is None else ('agree' if r['consistent'] else 'DISAGREE')} |")
    lines += ['', '## Rational points found (coordinates on the responsible chart)', ''] + [f"- {p['id']}: {p['coordinates']} ({p['chart']} chart)" for p in result['points']]
    lines += ['', '## Unresolved', ''] + ([f"- disk {u['disk']} ({u['chart']} chart, state {u['state']}): {u['roots']}" for u in result['unresolved']] or ['none'])
    lines += ['', '## Scope', '', result['scope'], '', 'Hypotheses recorded by the runs:', ''] + [f"- {a}" for a in result['assumptions']]
    return '\n'.join(lines) + '\n'
