#!/usr/bin/env python3
"""QCMod preparation, owned execution, exclusive timing and evidence reports.

The skill supplies the dialogue. This module never chooses arithmetic inputs,
resumes checkpoints, lowers requested accuracy, or treats an exit code as a proof.
"""
from pathlib import Path
import argparse
import csv
import datetime as dt
from fractions import Fraction
import hashlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import math
import re
import shutil
import subprocess
import sys
import time
import result_data
import cm_components

ROOT = Path(__file__).resolve().parent
PROJECT = ROOT.parents[1]
ENGINE = PROJECT / 'Code'
CATALOGUE = PROJECT / 'Models for X_ns+(N)/catalogue.json'
PHASES = {
    'curve_geometry': 'Curve geometry and cohomology',
    'precision_accounting': 'Precision accounting',
    'frobenius_structures': 'Frobenius and Hecke structures',
    'hodge_structures': 'Hodge structures and splitting',
    'height_calculations': 'Height preparation and fitting',
    'disk_computations': 'Residue disks and QC roots',
    'proof_assembly': 'Validation and proof assembly',
}
RANK_DISCLAIMER = ('Any determination of rational points in the covered residue disks is conditional '
                   'on the assumption that the rank of the Jacobian over Q equals the genus g.')
EVENT = re.compile(r'V7_PHASE (begin|end) part=(\S+) label=(\S+) cpu=([\d.eE+-]+) wall=([\d.eE+-]+)')


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def stamp():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def save(path, value):
    path = Path(path)
    temporary = path.with_suffix(path.suffix + '.tmp')
    temporary.write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')
    temporary.replace(path)


def load(path):
    return json.loads(Path(path).read_text())


def rational_point_coordinates(value):
    """Read an exact native rational pair, never a p-adic approximation."""
    rational = r'[+-]?\d+(?:/\d+)?'
    match = re.fullmatch(r'\s*\[\s*(' + rational + r')\s*,\s*(' + rational + r')\s*\]\s*', value)
    return [str(Fraction(x)) for x in match.groups()] if match else None


def known_root_points(log):
    """The root TSV indexes QCMod's recovered point order, not the menu order.

    Fibre conversion can reorder seeds or discover additional rational points.
    Use the last exact list printed by the final QC call to resolve those indices.
    """
    rational = r'[+-]?\d+(?:/\d+)?'
    pair = r'\[\s*' + rational + r'\s*,\s*' + rational + r'\s*\]'
    lists = re.findall(r'Good affine rational points:\s*\[\s*((?:' + pair + r'\s*,?\s*)*)\]', log)
    return [rational_point_coordinates(x) for x in re.findall(pair, lists[-1])] if lists else []


def chart_result_lists(log):
    """Emptiness of the remaining-candidate and unresolved-disk lists of the final QCI_CHART_RESULT."""
    if 'QCI_CHART_RESULT' not in log:
        return None, None
    tail = log[log.rfind('QCI_CHART_RESULT'):].split('V7_PHASE end')[0]
    match = re.search(r'remaining candidates\s*(\[.*?\])\s*unresolved disks\s*(\[.*?\])', tail, re.S)
    if not match:
        return None, None
    empty = lambda value: re.sub(r'[\s*]', '', value) == '[]'
    return empty(match[1]), empty(match[2])


def chart_known_points(log):
    """All known rational points found as common zeroes, from the final QCI_CHART_RESULT.

    This list includes the blindly recovered controls; the engine's earlier
    'Good affine rational points' list does not.
    """
    if 'QCI_CHART_RESULT' not in log:
        return []
    tail = log[log.rfind('QCI_CHART_RESULT'):].split('V7_PHASE end')[0]
    match = re.search(r'known\s*\[(.*?)\]\s*remaining candidates', tail, re.S)
    rational = r'[+-]?\d+(?:/\d+)?'
    pair = r'\[\s*' + rational + r'\s*,\s*' + rational + r'\s*\]'
    return [rational_point_coordinates(x) for x in re.findall(pair, match[1])] if match else []


def determination_record(config, counts, coverage, gaps, log, points, root_guarantee, validation, verified, passed):
    """State a provable determination only for a finished unipatch run with nothing left over.

    A unipatch covers every residue disk, so no complementary model is needed.
    The statement names its premises; it is never inferred from an exit code.
    """
    level, genus, p = config['curve']['level'], config['curve']['genus'], config['prime']
    rank = config['hypotheses']['rank_equals_genus']['answer']
    no_candidates, no_unresolved = chart_result_lists(log)
    unipatch = bool(coverage) and counts['finite_bad'] == 0 and counts['infinity'] == 0
    configured = {tuple(str(Fraction(c)) for c in r['coordinates']) for r in config['points']['records']}
    all_known_found = bool(points) and configured <= {tuple(pt) for pt in points}
    provable = (bool(passed) and not gaps and unipatch and no_candidates is True and no_unresolved is True
                and all_known_found)
    by_coordinates = {tuple(str(Fraction(c)) for c in r['coordinates']): r['id'] for r in config['points']['records']}
    names = [by_coordinates.get(tuple(pt), '(' + ', '.join(pt) + ')') for pt in points]
    premises = [f'rank J(Q) = {genus}' + (' (recorded as checked by the researcher)' if rank == 'Yes'
                                          else ' (not checked, so the determination is conditional on it)'),
                'the logarithm map J(Q) ⊗ Q_p → Lie(J) has full rank' + (' (certified in this run: ' + verified['logarithm_map']['short'] + ')'
                                                                     if 'logarithm_map' in verified else ' (not certified in this run)'),
                'the local-height formula and conventions of Code/local_height_assumptions.txt']
    if not provable:
        reasons = list(gaps) or (['the chart omits residue disks; a complementary model is needed'] if not unipatch
                                 else ['a known rational point is missing from the common zeroes'] if not all_known_found
                                 else ['remaining candidates or unresolved disks'])
        return {'status': 'incomplete', 'unipatch': unipatch, 'reasons': reasons, 'premises': premises,
                'rank_conditional': rank != 'Yes'}
    headline = (f'The rational points of X_ns^+({level}) have been provably computed'
                + ('' if rank == 'Yes' else f', under the assumption rank J(Q) = {genus}') + '.')
    listed = ', '.join(f'{name} = ({pt[0]}, {pt[1]})' for name, pt in zip(names, points))
    statement = (f'{headline} X_ns^+({level})(Q) consists of exactly the {len(points)} points {listed}. '
                 f'The chart is a unipatch at p = {p}: all {len(coverage)} residue disks are good affine and covered, '
                 f'none was omitted, so no other model is needed. The common zeroes of the quadratic Chabauty functions '
                 f'are isolated to {p}^{root_guarantee} and are exactly these points, with no remaining candidate and no '
                 f'unresolved disk; the {validation.get("reserved_whole_points", 0)} withheld control points were recovered '
                 f'blindly. Premises: {"; ".join(premises)}.')
    return {'status': 'provable', 'unipatch': True, 'headline': headline, 'statement': statement,
            'points': [{'id': name, 'coordinates': pt} for name, pt in zip(names, points)], 'count': len(points),
            'root_guarantee': root_guarantee, 'premises': premises, 'rank_conditional': rank != 'Yes'}


def check_file(record):
    path = Path(record['path']).resolve()
    if not path.is_file() or digest(path) != record['sha256']:
        raise ValueError(f'Missing or changed evidence/input: {path}')
    return path


def evidence(record):
    if not record or not record.get('claim') or not record.get('location'):
        raise ValueError('A certificate needs a claim, source location and hashed file')
    return check_file(record)


def catalogue(level):
    entries = [entry for entry in load(CATALOGUE) if entry['level'] == level]
    result = []
    for entry in entries:
        path = CATALOGUE.parent / entry['path']
        if digest(path) != entry['sha256']:
            raise ValueError(f'Catalogue model changed: {path}')
        primes = entry.get('qcmod_admissible_primes', [])
        result.append({
            'model': entry['key'], 'path': str(path), 'sha256': entry['sha256'],
            'degree_x': entry['degree_x'], 'degree_y': entry['degree_y'],
            'total_degree': entry['total_degree'], 'discriminant_degree': entry['discriminant_degree'],
            'radical_degree': entry['radical_degree'],
            'smallest_certified_prime': min(primes) if primes else None,
            'minimality_proved': entry.get('smallest_odd_primes_certified', False),
            'certified_primes': primes, 'necessary_screen_primes': entry.get('radical_screen_primes', []),
            'coefficient_digits': [entry.get('numerator_digits'), entry.get('denominator_digits')],
            'normalized_infinity_degrees': entry.get('normalized_infinity_degrees'),
            'geometric_certificate': entry.get('qcmod_prime_certificate'),
            'metrics_scope': 'catalogue metrics for the exact saved expanded equation; hash checked',
        })
    return result


def freeze_model_record(config, path):
    """Pin the selected equation and curve identity, not a mutable catalogue.

    The catalogue digest records where selection came from. Later publication
    of an unrelated model is not an arithmetic dependency of this run.
    """
    raw = CATALOGUE.read_bytes()
    model, curve = config['model'], config['curve']
    entries = [entry for entry in json.loads(raw)
               if entry['level'] == curve['level'] and entry['key'] == model['id']]
    actual = check_file(model)
    if len(entries) != 1 or entries[0]['sha256'] != model['sha256'] or (CATALOGUE.parent / entries[0]['path']).resolve() != actual:
        raise ValueError('Selected equation differs from its catalogue record')
    record = {'schema': 'qcmod-selected-model-v1',
              'curve': {key: curve[key] for key in ('family', 'level', 'genus')},
              'model': {**model, 'path': str(actual)},
              'catalogue_at_selection': {'path': str(CATALOGUE),
                  'sha256': hashlib.sha256(raw).hexdigest(), 'scope': 'selection provenance only'}}
    path = Path(path)
    if path.exists():
        previous = load(path)
        if any(previous.get(key) != record[key] for key in ('schema', 'curve', 'model')):
            raise ValueError('The frozen selected-model record belongs to different inputs')
    else:
        save(path, record)
    return {'path': str(path.resolve()), 'sha256': digest(path)}


def validate_selected_model(config):
    model, curve = config['model'], config['curve']
    actual = check_file(model)
    frozen = config.get('selected_model_record')
    if frozen:
        record = load(check_file(frozen))
        expected_curve = {key: curve[key] for key in ('family', 'level', 'genus')}
        expected_model = {**model, 'path': str(actual)}
        if record.get('schema') != 'qcmod-selected-model-v1' or record.get('curve') != expected_curve or record.get('model') != expected_model:
            raise ValueError('Selected model or curve differs from its frozen record')
        modularity = curve['modularity']
        if any(modularity.get(key) != frozen[key] for key in ('path', 'sha256')):
            raise ValueError('Curve evidence must refer to the frozen selected-model record')
    else:
        # Legacy standalone configurations retain their original catalogue check.
        matches = [m for m in catalogue(curve['level']) if m['model'] == model['id']]
        if len(matches) != 1 or str(actual) != matches[0]['path'] or model['sha256'] != matches[0]['sha256']:
            raise ValueError('Select a catalogue-listed equation with matching path/hash')


def choices_hash(config):
    choices = {key: value for key, value in config.items() if key not in ('admission', 'budgets')}
    return hashlib.sha256(json.dumps(choices, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def engine_sources():
    """Engine Magma sources; the ignored output/ directory of example runs is never an input."""
    return sorted(path for path in (ENGINE / 'QCMod').rglob('*.m') if 'output' not in path.relative_to(ENGINE / 'QCMod').parts)


def implementation_hash():
    paths = [ROOT / 'workflow.py', ROOT / 'result_data.py', ROOT / 'cm_components.py', ENGINE / 'run_bounded.py', ENGINE / 'magma_runtime.py'] + engine_sources()
    hashes = {str(path.relative_to(PROJECT)): digest(path) for path in paths}
    return hashlib.sha256(json.dumps(hashes, sort_keys=True).encode()).hexdigest()


def validate_budgets(budgets):
    if budgets.get('unlimited') is True:
        if any(budgets.get(name) is not None for name in ('cpu_seconds','wall_seconds','rss_gb')) or budgets.get('stage_cpu_seconds',0) != 0:
            raise ValueError('Unlimited execution must explicitly disable every imposed budget')
        return
    if budgets.get('cpu_only') is True:
        if not math.isfinite(budgets['cpu_seconds']) or budgets['cpu_seconds'] <= 0 or budgets.get('wall_seconds') is not None or budgets.get('rss_gb') is not None or budgets.get('stage_cpu_seconds',0) != 0:
            raise ValueError('CPU-only execution needs a positive CPU limit and no wall, memory or stage cutoff')
        return
    for name in ('cpu_seconds','wall_seconds','rss_gb'):
        if not math.isfinite(budgets[name]) or budgets[name] <= 0:
            raise ValueError('Choose positive finite budgets or explicit unlimited execution')


def validate_preflight(config):
    # Geometry/local preparation precedes CM indexing and the frozen point partition.
    if config.get('schema') != 'qcmod-interactive-v1' or config['curve']['family'] != 'xnsplus':
        raise ValueError('Preflight needs an xnsplus configuration')
    level, prime = config['curve']['level'], config['prime']
    if config.get('rational_normalization', 'general') not in ('general', 'certified_nodal'):
        raise ValueError('Unknown rational normalization method')
    if config['hypotheses']['rank_equals_genus']['answer'] not in ('Yes', 'No'):
        raise ValueError('Record the rank question first')
    evidence(config['curve']['modularity'])
    validate_selected_model(config)
    source = check_file(config['local_heights']['source'])
    if source.name != 'LocalHeights_nsplus.m': raise ValueError('Pinned LocalHeights_nsplus.m required')
    if not isinstance(prime, int) or prime < 3 or prime % 2 == 0 or prime == level:
        raise ValueError('Invalid odd working prime')
    for field in ('working', 'series'):
        if not isinstance(config['precision'][field], int) or config['precision'][field] < 1:
            raise ValueError('Positive explicit precision choices are required')
    if config['precision'].get('requested_achieved') is not None and (type(config['precision']['requested_achieved']) is not int or config['precision']['requested_achieved'] < 1):
        raise ValueError('An explicit accuracy threshold must be positive or omitted')
    validate_budgets(config['budgets'])
    return {'status': 'preflight_choices_validated', 'arithmetic_checks': 'fresh geometry and local arithmetic pending'}


def validate_config(config, execution=False):
    """Validate records and immutable choices; Magma certifies the arithmetic."""
    if config.get('schema') != 'qcmod-interactive-v1':
        raise ValueError('Unsupported run configuration schema')
    curve = config['curve']
    if curve['family'] != 'xnsplus':
        raise ValueError('The current deterministic driver supports xnsplus; other families need an explicit adapter')
    level, p, g = curve['level'], config['prime'], curve['genus']
    if not all(isinstance(n, int) and n > 0 for n in (level, p, g)) or p == level or p % 2 == 0:
        raise ValueError('Invalid level, genus or odd working prime')
    evidence(curve['modularity'])
    rank = config['hypotheses']['rank_equals_genus']
    if rank.get('answer') not in ('Yes', 'No'):
        raise ValueError('Record the rank question as Yes or No')
    if rank['answer'] == 'Yes' and rank.get('checked_by') != 'researcher':
        raise ValueError('A Yes answer records that the researcher checked the rank')
    for name in ('logarithm_map', 'local_height_theorem'):
        hypothesis = config['hypotheses'][name]
        allowed = ('checked','assumed','pending_computation') if name == 'logarithm_map' else ('checked','assumed')
        if name == 'local_height_theorem': allowed += ('adopted',)
        if hypothesis.get('status') not in allowed or not hypothesis.get('statement'):
            raise ValueError(f'Record the separate {name} hypothesis')
        if hypothesis['status'] in ('checked','adopted'):
            evidence(hypothesis['evidence'])
    precision = config['precision']
    if precision.get('requested_achieved') is not None and (type(precision['requested_achieved']) is not int or precision['requested_achieved'] < 1):
        raise ValueError('An explicit accuracy threshold must be positive or omitted')
    for name in ('working', 'series'):
        if not isinstance(precision[name], int) or precision[name] < 1:
            raise ValueError(f'Positive integer required: precision.{name}')
    if not precision.get('justification'):
        raise ValueError('Working and series precision need evidence and stated limitations')
    validate_selected_model(config)
    evidence(config['points']['transport_certificate'])
    pts = config['points']['records']
    ids = [pt['id'] for pt in pts]
    if len(ids) != len(set(ids)):
        raise ValueError('Point identifiers must be distinct')
    coords = [tuple(str(Fraction(c)) for c in pt['coordinates']) for pt in pts]
    if len(coords) != len(set(coords)):
        raise ValueError('Point coordinates must be distinct')
    base, training, reserved = (config['points'][name] for name in ('base', 'training', 'reserved'))
    if base not in ids or not training or len(set(training)) != len(training) or len(set(reserved)) != len(reserved):
        raise ValueError('Valid base, nonempty training and distinct reserved lists are required')
    if set(training) & set(reserved) or base in training + reserved:
        raise ValueError('Reserve whole points; exclude the base from fitting and checks')
    budget = config['points']['training_budget']
    if not isinstance(budget, int) or budget != 2 or len(training) != 2 or not set(training + reserved) <= set(ids):
        raise ValueError('Invalid training-point budget or identifiers')
    if set(training + reserved + [base]) != set(ids):
        raise ValueError('Every eligible point outside the base and two fitting points must be reserved as a control')
    evidence(config['points']['selection_certificate'])
    if config['points']['selection_certificate'].get('rhs_inspected') is not False:
        raise ValueError('Training selection must precede RHS and reserved-residual inspection')
    if not config['points'].get('selection_frozen'):
        raise ValueError('Show and freeze the training/reserved sets before execution')
    local = config['local_heights']
    source = check_file(local['source'])
    if source.name != 'LocalHeights_nsplus.m':
        raise ValueError('Use exactly LocalHeights_nsplus.m')
    if local['sign'] not in (-1, 1):
        raise ValueError('The QCMod sign must be independently established')
    evidence(local['sign_certificate'])
    if local['sign_certificate'].get('reserved_checks_used') is not False:
        raise ValueError('Reserved checks cannot establish the sign')
    evidence(local['horizontal_specialization_theorem'])
    for point in cm_components.height_records(config):
        if not isinstance(point.get('cm_discriminant'), int) or point['cm_discriminant'] >= 0:
            raise ValueError(f'Verified CM discriminant required for {point["id"]}')
        evidence(point['cm_certificate'])
        component = point['component']
        if not re.fullmatch(r'C_[1-9]\d*', component['id']):
            raise ValueError('Use the freshly computed horizontal C_j indexing')
        evidence(component['certificate'])
        if not component.get('calculation'):
            raise ValueError('Explain the CM specialization and vector-index match')
    for record in config.get('geometric_inputs', []):
        check_file(record)
        if record.get('role') != 'geometry':
            raise ValueError('Extra model inputs must be geometric')
    budgets = config['budgets']
    validate_budgets(budgets)
    if config['options']['lattice_saturation'] not in ('global', 'p_local'):
        raise ValueError('Choose a documented lattice policy')
    # Normal runs need no separate matched-reference admission receipt. The
    # optional logarithm certificate may remain a recorded hypothesis; native
    # rank, precision, consistency and control checks still run normally.
    return {'status': 'choices_validated', 'rank_conditional': rank['answer'] == 'No',
            'arithmetic_checks': 'fresh Magma admissibility, components, traces, tensors and roots pending'}


def phase_snapshot(log, sampled_cpu=None, sampled_wall=None, terminal=False):
    """Top stack attribution partitions CPU; inclusive TSV timings stay diagnostic."""
    totals = {name: {'cpu_seconds': 0., 'wall_seconds': 0.} for name in PHASES}
    stack, errors, history, detail = [], [], [], []
    previous = None
    last_event = None
    generation = 0
    for line in log.splitlines():
        match = EVENT.search(line)
        if not match:
            if stack and line.strip() and not line.startswith('Loading '):
                detail.append(line[-1200:])
                detail = detail[-24:]
            continue
        action, part, label = match.groups()[:3]
        cpu, wall = float(match[4]), float(match[5])
        if part not in PHASES or not all(math.isfinite(x) and x >= 0 for x in (cpu, wall)):
            errors.append('Invalid phase event'); continue
        if previous is not None:
            dc, dw = cpu - previous[0], wall - previous[1]
            if dc < -1e-6 or dw < -1e-6:
                errors.append('Non-monotone phase clock'); break
            if stack:
                totals[stack[-1][0]]['cpu_seconds'] += max(0, dc)
                totals[stack[-1][0]]['wall_seconds'] += max(0, dw)
        if action == 'begin':
            stack.append((part, label))
        elif not stack or stack[-1] != (part, label):
            errors.append(f'Unmatched phase end: {part}/{label}'); break
        else:
            stack.pop()
        current = stack[-1] if stack else None
        if current != last_event:
            generation += 1
            detail = []
            history.append({'cpu_seconds': cpu, 'phase': current[0] if current else None,
                            'substep': current[1] if current else None})
            last_event = current
        previous = cpu, wall
    # OS direct CPU includes startup/reporting and is explicitly an estimate of
    # unfinished intervals. Never mix an estimate with recorded Magma totals.
    estimate = None
    if stack and previous and sampled_cpu is not None and sampled_cpu >= previous[0]:
        estimate = {'phase': stack[-1][0], 'additional_cpu_seconds': sampled_cpu - previous[0],
                    'kind': 'process-sampled estimate since last Magma phase event'}
    if terminal and stack:
        errors.append('Run ended with open phases; completed totals are partial')
    return {'phases': [{**totals[name], 'id': name, 'name': title} for name, title in PHASES.items()],
            'current_phase': stack[-1][0] if stack else None,
            'current_substep': stack[-1][1] if stack else None,
            'description': detail, 'generation': generation, 'history': history,
            'active_estimate': estimate, 'accounting_errors': errors,
            'scope': 'exclusive CPU/wall intervals; inclusive diagnostics are never added'}


def read_json_if_present(path):
    try:
        return load(path)
    except FileNotFoundError:
        return {}


class LivePhaseLog:
    """Keep phase events and recent progress without rescanning the native log."""
    def __init__(self):
        self.events, self.detail, self.pending, self.correspondences = [], [], '', []

    def append(self, chunk):
        lines = (self.pending + chunk).split('\n')
        self.pending = lines.pop()
        for line in lines:
            if line.startswith(('QCI_CORRESPONDENCE_POLYNOMIAL ', 'EFR7_CORRESPONDENCE_SCALES ')):
                self.correspondences.append(line)
            if EVENT.search(line):
                self.events.append(line)
                self.detail = []
            elif line.strip() and not line.startswith('Loading '):
                self.detail = (self.detail + [line[-1200:]])[-24:]

    def text(self):
        return '\n'.join(self.correspondences + self.events + self.detail)


def snapshot(run, log_text=None):
    run = Path(run)
    execution = run / 'execution'
    progress = read_json_if_present(execution / 'progress.json')
    process = read_json_if_present(execution / 'process.json')
    result = read_json_if_present(execution / 'result.json')
    logpath = execution / 'magma.log'
    text = log_text if log_text is not None else logpath.read_text(errors='replace') if logpath.exists() else ''
    phases = phase_snapshot(text, progress.get('cpu_seconds', result.get('process_cpu_seconds')), terminal=bool(result))
    controller = read_json_if_present(run / 'controller.json')
    return {'updated_at': stamp(), 'run': run.name,
            'status': ('finished' if result.get('passed') else 'incomplete') if result else ('incomplete' if controller.get('ended_at') else progress.get('status', 'prepared')),
            'process': process, 'progress': progress, 'result': result,
            'correspondences': result_data.correspondence_polynomials(text), **phases}


def mag(value):
    if isinstance(value, bool): return 'true' if value else 'false'
    if isinstance(value, int): return str(value)
    if isinstance(value, str): return json.dumps(value, ensure_ascii=False)
    raise TypeError(value)


def point_literal(pt):
    return '[Rationals()|' + ','.join(str(Fraction(c)) for c in pt['coordinates']) + ']'


def systematic_height_checks(config):
    if not config['local_heights'].get('systematic_api'):
        return ''
    monic = config['local_heights'].get('master_api') and config['local_heights'].get('master_normalization') == 'monic_trace_zero'
    master = '''
 // This master already returns the monic trace-zero correspondence.
 assert polys[c] eq x^c-Trace(T^c)/Nrows(T);
 assert master_polys[c+1] eq polys[c];
 master_values:=master_family[c+1];
 assert master_values[1] eq 0;
 assert master_values eq values;
 Append(~master_rows,Eltseq(master_values));
 values:=master_values;
 print "QCI_MASTER_LOCAL_HEIGHT",c,"raw integral scale",1,"values",master_values;
''' if monic else '''
 // The master uses Z_c=(2g)T^c-Tr(T^c|H1)Id. Check the actual
 // family before dividing by 2g; no implicit change of endomorphism.
 assert polys[c] eq x^c-Trace(T^c)/Nrows(T);
 master_values:=LocalHeights(level,p,c);
 assert master_values[1] eq 0;
 assert master_values eq (2*Nrows(T))*values;
 Append(~master_rows,Eltseq(master_values));
 values:=master_values/(2*Nrows(T));
 print "QCI_MASTER_LOCAL_HEIGHT",c,"raw integral scale",2*Nrows(T),"values",master_values;
''' if config['local_heights'].get('master_api') else ''
    batch = '''
assert LocalHeightsOperatorNormalization() eq "monic_trace_zero";
// Compute the whole fresh master family once, rather than repeat modular setup.
master_family,master_polys:=LocalHeightPowerValues(level,p,#polys);
''' if monic and config['local_heights'].get('master_api') else ''
    return batch + '''
// The reviewed systematic API integrates the already-fresh exact vectors.
// Compare with the reference graph, without rerunning modular arithmetic.
horizontal_values:=[* *];master_rows:=[* *];lengths:=[e[3]:e in H`edges];
for c in [1..#polys] do
 traces:=H`vertex_traces[c];
 values:=LocalHeightsFromVectors(level,lengths,
  Vector(Rationals(),H`edge_densities[c]),
  Vector(Rationals(),traces[1..H`ordinary_count]),
  Vector(Rationals(),traces[H`ordinary_count+1..#traces]));
''' + master + '''
 reference:=Vector(Rationals(),[H`potentials[c,H`ordinary_count+j]-H`potentials[c,H`ordinary_count+1]:j in [1..#H`component_dimensions]]);
 assert values eq reference;
 Append(~horizontal_values,Eltseq(values));
end for;
print "QCI_SYSTEMATIC_HEIGHTS_PASS",#polys,"exact normalized vectors agree with the reference graph";
'''


def master_height_audit(config):
    if not config['local_heights'].get('master_api'):
        return ''
    sign=config['local_heights'].get('sign')
    integral_scale='1' if config['local_heights'].get('master_normalization') == 'monic_trace_zero' else '2*Nrows(T)'
    signed='signed_value:="pending";' if sign is None else f'signed_value:={sign}*normalized;'
    return '''
// Fresh master outputs, the actual base shift and the separately chosen sign.
base_ss:=cm_indices[cm_base]-H`ordinary_count;
assert base_ss in [1..#H`component_dimensions];
f:=Open(out cat "/master_local_heights.tsv","w");
fprintf f,"correspondence\\tcomponent_id\\tvector_index\\traw_master\\tintegral_scale\\tgeometric_value\\tbase_component\\tbase_shifted_geometric\\tqcmod_sign\\tsigned_base_shifted_value\\n";
for c in [1..#polys],j in [1..#H`component_dimensions] do
 normalized:=horizontal_values[c,j]-horizontal_values[c,base_ss];
 if j eq base_ss then assert normalized eq 0;end if;
''' + signed + f'''
 fprintf f,"%o\\tC_%o\\t%o\\t%o\\t%o\\t%o\\tC_%o\\t%o\\t%o\\t%o\\n",
  c,j,H`ordinary_count+j,master_rows[c,j],{integral_scale},horizontal_values[c,j],base_ss,normalized,{mag(sign) if sign is not None else mag('pending')},signed_value;
end for;delete f;
print "QCI_MASTER_BASE_SHIFT_PASS",#polys,"exact zeroes at base component",base_ss;
'''


def fresh_admissibility(config):
    """Choose a fresh exact order algorithm, preserving every good-lift check.

    The nodal routine constructs integral orders and certifies their index and
    squarefree trace discriminant. No saved basis or arithmetic is imported.
    Characteristic-p orders are still independently reconstructed by Magma.
    """
    if config.get('rational_normalization', 'general') == 'general':
        return 'QCIAdmissibility(Q,p,level);'
    if config['rational_normalization'] != 'certified_nodal':
        raise ValueError('Unknown rational normalization method')
    native = (ENGINE / 'QCMod/xnsplus_geometry.m').read_text()
    checks = native.split('procedure QCIAdmissibility(Q,p,level)')[1].split('end procedure;')[0]
    for line in [' W0,Wi0,B:=QCINormalization(Q,Rationals(),false);\n',
                 ' W1,Wi1,B1:=QCINormalization(Q,Rationals(),true);\n']:
        if checks.count(line) != 1:
            raise ValueError('Admissibility source changed; review the fresh order adapter')
        checks = checks.replace(line, '')
    return ('procedure QCICheckFreshOrders(Q,p,level,W0,Wi0,B,W1,Wi1,B1)' + checks +
            'end procedure;\n' + '''
QCIQQW0,QCIQQB:=NodalOrder(Q);QCIQQWi0:=QCIQQW0^-1;
QCIQx:=BaseRing(Parent(Q));QCIx:=QCIQx.1;QCIn:=Degree(Q);
QCIs:=Maximum([Ceiling(Degree(Coefficient(Q,j))/(QCIn-j)):j in [0..QCIn-1]|Coefficient(Q,j) ne 0]);
QCIinf:=Parent(Q)![QCIQx!(QCIx^(QCIs*(QCIn-j))*Evaluate(Coefficient(Q,j),1/QCIx)):j in [0..QCIn]];
QCIshift,QCIQQB1:=NodalOrder(QCIinf);QCIK:=BaseRing(QCIshift);
QCIQQW1:=QCIshift*DiagonalMatrix(QCIK,[QCIK.1^(QCIs*j):j in [0..QCIn-1]]);QCIQQWi1:=QCIQQW1^-1;
QCICheckFreshOrders(Q,p,level,QCIQQW0,QCIQQWi0,QCIQQB,QCIQQW1,QCIQQWi1,QCIQQB1);
print "QCI_FRESH_RATIONAL_NORMALIZATION", "certified_nodal";
''')


def geometry_driver(config, run):
    p, level, g = config['prime'], config['curve']['level'], config['curve']['genus']
    out = str(run / 'execution')
    source = config['local_heights']['source']
    script = f'''SetQuitOnError(true);SetColumns(0);SetSeed(314);SetNthreads(1);
load "qc_modular.m";load "xnsplus_geometry.m";load "../inputs/model.m";
p:={p};level:={level};digits:={config['precision']['working']};out:={mag(out)};
total_token:=V7PhaseBegin("proof_assembly","interactive_preflight");
token:=V7PhaseBegin("curve_geometry","fresh_admissibility_and_normalization");
{fresh_admissibility(config)}
static:=cohomology_static_data(Q,p,digits:printlevel:=2);assert static`g eq {g};
QCICoverage(static,out);V7PhaseEnd(token);
// Polynomial metrics are computed from the exact expanded saved equation.
R:=BaseRing(Parent(Q));D:=R!Discriminant(Q);rad:=ExactQuotient(D,GCD(D,Derivative(D)));
dx:=Maximum([Degree(a):a in Coefficients(Q)]);
td:=Maximum([j+Degree(Coefficient(Q,j)):j in [0..Degree(Q)]|Coefficient(Q,j) ne 0]);
print "QCI_MODEL_METRICS",dx,Degree(Q),td,Degree(D),Degree(rad);
load "xnsplus_local.m";
token:=V7PhaseBegin("height_calculations","fresh_local_height_family");
print "QCI_LOCAL_SOURCE",{mag(source['path'])},{mag(source['sha256'])};
polys,H,d:=QCIFreshFamily(level,p,out);T,O:=ModularData(level,p);
assert Nrows(T) eq {g};m:=QCIExactPairingDimension(T);
print "QCI_PREFLIGHT_DIMENSIONS",d,m;
V7PhaseEnd(token);V7PhaseEnd(total_token);
print "QCI_PREFLIGHT_PASS";quit;
'''
    checks = systematic_height_checks(config) + cm_components.driver_checks(config, out) + master_height_audit(config)
    return script.replace('V7PhaseEnd(token);V7PhaseEnd(total_token);', checks + 'V7PhaseEnd(token);V7PhaseEnd(total_token);') if checks else script


def driver(config, run, mode):
    """Generate a readable driver from frozen choices, without saved arithmetic."""
    if mode == 'preflight': return geometry_driver(config, run)
    p, level, g = config['prime'], config['curve']['level'], config['curve']['genus']
    prec = config['precision']; fit_floor = prec.get('requested_achieved') or 1; points = config['points']
    by_id = {record['id']: record for record in points['records']}
    blind_controls = points.get('control_policy') == 'blind_root_recovery'
    height_records = cm_components.height_records(config)
    base = point_literal(by_id[points['base']])
    training = '[' + ','.join(point_literal(by_id[i]) for i in points['training']) + ']'
    reserved = '[' + ','.join(point_literal(by_id[i]) for i in points['reserved']) + ']'
    allpoints = '[' + ','.join(point_literal(pt) for pt in height_records) + ']'
    component_ids = [int(pt['component']['id'][2:]) for pt in height_records]
    indices = [pt['component']['vector_index'] for pt in height_records]
    output = str(run / 'execution')
    script = f'''SetQuitOnError(true);SetColumns(0);SetSeed(314);SetNthreads(1);
load "qc_modular.m";
load "xnsplus_geometry.m";
load "xnsplus_checks.m";
load "../inputs/model.m";
p:={p};level:={level};digits:={prec['working']};series:={prec['series']};genus:={g};
out:={mag(output)};
QCInitTimingFile(out cat "/timings.tsv");
base:={base};training:={training};reserved:={reserved};known:={allpoints};
assert #training eq 2 and #Seqset(training) eq 2;
assert Seqset(known) eq Seqset([base] cat training cat reserved);
assert #known eq 3+#reserved;
total_token:=V7PhaseBegin("proof_assembly","interactive_run");
assert &and[Evaluate(Evaluate(Q,P[2]),P[1]) eq 0:P in known];
token:=V7PhaseBegin("curve_geometry","fresh_admissibility_and_normalization");
{fresh_admissibility(config)}
static:=cohomology_static_data(Q,p,digits:printlevel:=2);
assert static`g eq genus;
QCICoverage(static,out);
disk_catalogue:=Fp_points(static);Fp:=GF(p);rp:=PolynomialRing(Fp)!static`r;
// Derive omissions afresh; no historical disk list enters the driver.
omitted:=[i:i in [1..#disk_catalogue]|not disk_catalogue[i][3] and Evaluate(rp,disk_catalogue[i][1]) eq 0];
// Keep normalized branches distinct, including those above one plane point.
// Both QC calls use this fresh static geometry; verify its catalogue below.
assert &and[Evaluate(rp,Fp!P[1]) ne 0:P in known];
V7PhaseEnd(token);
load "xnsplus_local.m";
token:=V7PhaseBegin("height_calculations","fresh_local_height_family");
print "QCI_LOCAL_SOURCE",{mag(config['local_heights']['source']['path'])},{mag(config['local_heights']['source']['sha256'])};
polys,H,d:=QCIFreshFamily(level,p,out);
T,ordinary:=ModularData(level,p);assert Nrows(T) eq genus;
for c in [1..#polys] do
 assert polys[c] eq x^c+Coefficient(polys[c],0);
 assert Coefficient(polys[c],0) eq -Trace(T^c)/genus;
 print "QCI_CORRESPONDENCE_POLYNOMIAL",c,"coefficients",Eltseq(polys[c]);
end for;
exact_m:=QCIExactPairingDimension(T);lower_bound:=Ceiling(exact_m/#training);
print "QCI_CORRESPONDENCE_LOWER_BOUND",lower_bound,"pairing dimension",exact_m;
if #polys lt lower_bound then error "QCI_TOO_FEW_CORRESPONDENCES";end if;
components:={component_ids};expected_indices:={indices};
assert &and[QCIHorizontalIndex(H,components[j],expected_indices[j]) eq expected_indices[j]:j in [1..#known]];
base_index:=Index(known,base);assert base_index gt 0;
K:=pAdicField(p,digits+10);loglevel:=Log(K!level);sign:={config['local_heights']['sign']};
function Away(c,P)
 j:=Index(known,P);assert j gt 0;
 return QCINormalizedCoefficient(H,c,expected_indices[j],expected_indices[base_index],sign)*loglevel;
end function;
joint:=[*[QCINormalizedCoefficient(H,c,H`ordinary_count+j,expected_indices[base_index],sign)*loglevel:
 c in [1..#polys]]:j in [1..#H`component_dimensions]*];
targets:=QCIUniqueMarginalTargets(joint);
f:=Open(out cat "/marginal_local_height_targets.tsv","w");
fprintf f,"correspondence\\ttarget_index\\texact_normalized_coefficient\\n";
for c in [1..#polys],i in [1..#targets[c]] do
 matches:=[j:j in [1..#joint]|joint[j,c] eq targets[c,i]];
 coefficients:={{QCINormalizedCoefficient(H,c,H`ordinary_count+j,expected_indices[base_index],sign):j in matches}};
 assert #coefficients eq 1;
 fprintf f,"%o\\t%o\\t%o\\n",c,i,Rep(coefficients);
end for;delete f;
f:=Open(out cat "/joint_local_height_targets.tsv","w");
fprintf f,"target_index\\tcomponent_id\\tcorrespondence\\texact_normalized_coefficient\\n";
for j in [1..#H`component_dimensions],c in [1..#polys] do
 a:=QCINormalizedCoefficient(H,c,H`ordinary_count+j,expected_indices[base_index],sign);
 fprintf f,"%o\\tC_%o\\t%o\\t%o\\n",j,j,c,a;
end for;delete f;
f:=Open(out cat "/point_local_heights.tsv","w");
fprintf f,"point_index\\tcorrespondence\\tcomponent_id\\tvector_index\\texact_normalized_coefficient\\tpadic_value\\tprecision\\n";
for j in [1..#known],c in [1..#polys] do
 a:=QCINormalizedCoefficient(H,c,expected_indices[j],expected_indices[base_index],sign);
 h:=Away(c,known[j]);fprintf f,"%o\\t%o\\tC_%o\\t%o\\t%o\\t%o\\t%o\\n",j,c,components[j],expected_indices[j],a,h,AbsolutePrecision(h);
end for;delete f;
V7PhaseEnd(token);
'''
    checks = systematic_height_checks(config)
    if config.get('cm_components'):
        checks += cm_components.driver_checks(config, output) + '\nassert cm_indices eq ' + str(indices) + ';\n'
    checks += master_height_audit(config)
    if checks:
        script = script.replace('components:=', checks + '\ncomponents:=', 1)
    if config['local_heights'].get('systematic_api'):
        script = script.replace('QCINormalizedCoefficient(H,c,', 'SystematicCoefficient(c,')
        script = script.replace('function Away(c,P)', '''function SystematicCoefficient(c,index,base,sgn)
 assert index gt H`ordinary_count and base gt H`ordinary_count;
 return sgn*(horizontal_values[c,index-H`ordinary_count]-horizontal_values[c,base-H`ordinary_count]);
end function;
function Away(c,P)''', 1)
    if blind_controls:
        script = script.replace(f';reserved:={reserved};known:=', ';known:=')
        script = script.replace('Seqset([base] cat training cat reserved)', 'Seqset([base] cat training)')
        script = script.replace('assert #known eq 3+#reserved;', 'assert #known eq 3;')
    common = f'''N:=digits,prec:=series,base_point:=base,polys:=polys,
  number_of_height_correspondences:=#polys,precomputed_cohomology_static:=static,
  height_pairing_training_points:=training,height_pairing_holdout_points:=reserved,
  height_pairing_max_points:={points['training_budget']},height_pairing_min_precision:={fit_floor},
  requested_fit_precision:={fit_floor},certified_hecke_minpoly:=MinimalPolynomial(T),height_pairing_min_heldout:=#reserved,
  away_height_function:=Away,target_values_list:=targets,rational_points:=known,
  qp_skip_disk_indices:=omitted,
  hodge_validate:=true,cohomology_profile:=true,validate_cohomology_linear_algebra:={mag(config['options'].get('dense_cohomology_validation',False))},
  cohomology_lattice_saturation:={mag(config['options']['lattice_saturation'])},
  unit_root_splitting:={mag(config['options'].get('splitting','hecke_equivariant') == 'unit_root')},
  frobenius_algebra_method:="scalar",height_pairing_basis_method:="equivariant",printlevel:=2,
  timing_file:=out cat "/timings.tsv",timing_label:="interactive"'''
    if blind_controls:
        common = common.replace('height_pairing_holdout_points:=reserved',
                                'height_pairing_holdout_points:=[],height_pairing_training_only:=true')
        common = common.replace('height_pairing_min_heldout:=#reserved', 'height_pairing_min_heldout:=0')
    return script + f'''
// Determine a certified successful PREFIX using only known-point disks.
receipt,unused1,unused2,data,unused3,unused4:=QCModAffine(Q,p:
  {common},number_of_correspondences:=1,height_preparation_only:=true,
  checkpoint_prefix:=out cat "/prepare");
assert Fp_points(data) eq disk_catalogue;
selected:=receipt[6];assert receipt[8] eq exact_m;assert selected ge lower_bound;
assert receipt[5] eq training;
QCICertifyFrozenPoints(receipt[10],receipt[8],p,genus,training,{fit_floor},out:verify_logarithm_rank:={mag(config['options'].get('direct_logarithm_rank_certificate',len(points['records']) - 1 >= g))},hecke_minpoly:=MinimalPolynomial(T));
print "QCI_SELECTED_PREFIX",selected,"dimension",receipt[8],"minimality: successful prefix only";
// Same-process data reuse: this is fresh preparation, never a historical replay.
joint_prefix:=[*[row[i]:i in [1..selected]]:row in joint*];
good,chart_success,bad,data,extra,bad_disks:=QCModAffine(Q,p:
  {common},number_of_correspondences:=selected,
  precomputed_data:=receipt[1],eqsplit:=receipt[4],precomputed_cpm:=receipt[11],
  precomputed_hodge_correspondences:=receipt[2],precomputed_frobenius_structures:=receipt[3],
  {('root_recovery_points:=' + reserved) if blind_controls else 'joint_target_vectors:=joint'},
  checkpoint_prefix:=out cat "/qc",qc_zeroes_text_file:=out cat "/roots.txt");
assert Fp_points(data) eq disk_catalogue;
print "QCI_CHART_RESULT",chart_success,"known",good,"remaining candidates",extra,"unresolved disks",bad_disks;
// Runtime success remains distinct from a complete rational-point determination.
V7PhaseEnd(total_token);print "QCI_RUN_PASS";quit;
'''


def prepare(config_path, out, mode):
    config = load(config_path)
    receipt = validate_config(config, execution=mode == 'run') if mode in ('run','pilot') else validate_preflight(config)
    run = Path(out).resolve()
    if run.exists(): raise ValueError('Use a fresh run directory; previous evidence is preserved')
    run.mkdir(parents=True)
    source = run / 'source'
    # Explicit source allowlist: only .m source files, never old arithmetic inputs.
    files = engine_sources()
    for original in files:
        target = source / 'QCMod' / original.relative_to(ENGINE / 'QCMod')
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(original, target)
    inputs = [(check_file(config['model']), 'model.m'),
              (check_file(config['local_heights']['source']), 'LocalHeights_nsplus.m')]
    for record in config.get('geometric_inputs', []):
        inputs.append((check_file(record), record['destination']))
    for original, name in inputs:
        target = source / 'inputs' / name
        if Path(name).name != name or target.exists(): raise ValueError('Geometric input destination must be a unique filename')
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(original, target)
    # The engine's height_calculations/nsplus_bad_heights.m loads ../LocalHeights_nsplus.m
    # relative to the engine directory, so the pinned source is also placed there.
    shutil.copyfile(source / 'inputs/LocalHeights_nsplus.m', source / 'LocalHeights_nsplus.m')
    shutil.copyfile(ENGINE / 'run_bounded.py', run / 'run_bounded.py')
    shutil.copyfile(ENGINE / 'magma_runtime.py', run / 'magma_runtime.py')
    save(run / 'configuration.json', config)
    script = source / 'QCMod/interactive_driver.m'
    script.write_text(driver(config, run, mode))
    # Hash every explicitly copied input, including the non-Magma CM table.
    manifest_paths = [source / 'QCMod' / path.relative_to(ENGINE / 'QCMod') for path in files]
    manifest_paths += [source / 'inputs' / name for _, name in inputs] + [source / 'LocalHeights_nsplus.m', script]
    manifest_files = {str(path): digest(path) for path in sorted(set(manifest_paths))}
    manifest = {'mode': 'clean' if mode in ('run','pilot') else 'geometry', 'files': manifest_files,
                'local_height_source': {'path': str(source / 'LocalHeights_nsplus.m'),
                                        'sha256': digest(source / 'LocalHeights_nsplus.m')},
                'arithmetic_checkpoint_files': [], 'configuration_sha256': digest(run / 'configuration.json'),
                'baseline_manifest_sha256': digest(ROOT / 'baseline_manifest.json'),
                'implementation_sha256': implementation_hash(), 'runner_sha256': digest(run / 'run_bounded.py'), 'runtime_sha256': digest(run / 'magma_runtime.py')}
    save(run / 'manifest.json', manifest)
    save(run / 'preparation.json', {**receipt, 'prepared_at': stamp(), 'mode': mode,
                                  'script_sha256': digest(script), 'snapshot': 'fresh explicit source and geometric input allowlist'})
    return run


def launch(run, mode):
    run = Path(run).resolve()
    config = load(run / 'configuration.json')
    if mode in ('run','pilot'): validate_config(config, execution=mode == 'run')
    else: validate_preflight(config)
    if digest(run / 'configuration.json') != load(run / 'manifest.json')['configuration_sha256']:
        raise ValueError('Frozen configuration changed')
    budgets = config['budgets']
    if (digest(run / 'run_bounded.py') != load(run / 'manifest.json')['runner_sha256']
            or digest(run / 'magma_runtime.py') != load(run / 'manifest.json')['runtime_sha256']):
        raise ValueError('Frozen runner changed')
    command = [sys.executable, str(run / 'run_bounded.py'),
               '--script', str(run / 'source/QCMod/interactive_driver.m'),
               '--source', str(run / 'source/QCMod'), '--out', str(run / 'execution'),
               '--mode', 'clean' if mode in ('run','pilot') else 'geometry',
               '--manifest', str(run / 'manifest.json'),
               '--marker', 'QCI_RUN_PASS' if mode in ('run','pilot') else 'QCI_PREFLIGHT_PASS']
    if budgets.get('unlimited'):
        command.append('--unlimited')
    else:
        command += ['--cpu', str(budgets['cpu_seconds']), '--wall', str(budgets['wall_seconds'] if budgets['wall_seconds'] is not None else math.inf),
                    '--stage-cpu', str(budgets.get('stage_cpu_seconds', 0)), '--rss-gb', str(budgets['rss_gb'] if budgets['rss_gb'] is not None else math.inf)]
    save(run / 'launch.json', {'command': command, 'started_at': stamp()})
    with (run / 'runner.log').open('w') as log:
        child = subprocess.Popen(command, stdout=log, stderr=subprocess.STDOUT)
        offset, live = 0, LivePhaseLog()
        while child.poll() is None:
            logpath = run / 'execution/magma.log'
            appended = ''
            if logpath.exists():
                with logpath.open() as reader:
                    reader.seek(offset); appended = reader.read(); offset = reader.tell()
            live.append(appended)
            # Refresh sampled CPU even during silent subroutines. Only new log
            # bytes are read; completed exclusive totals still use Magma events.
            save(run / 'dashboard.json', snapshot(run, live.text()))
            time.sleep(1)
    save(run / 'controller.json', {'exit_code': child.returncode, 'ended_at': stamp()})
    save(run / 'dashboard.json', snapshot(run))
    report(run)
    return child.returncode


def read_table(path):
    if not path.exists(): return []
    if path.name in ('qc_common_roots.tsv', 'qc_control_recovery.tsv'):
        # Preserve the first blind regression's native evidence: its nested
        # target arrays wrapped across lines. New writers emit flat JSON.
        return result_data.read_root_table(path)
    with path.open() as file:
        if path.name == 'timings.tsv':
            first = file.readline(); file.seek(0)
            if not first.startswith('label\tstage\t'):
                # Earlier fixtures used the documented headerless QCRecordTiming
                # output. This is diagnostic parsing, never an arithmetic input.
                names = ['label','stage','correspondence','seconds','p','N','genus','notes']
                return list(csv.DictReader(file, delimiter='\t', fieldnames=names))
        return list(csv.DictReader(file, delimiter='\t'))


def precision_summary(working, guarantee, requested=None):
    return {'requested':requested, 'working':working,
            'digits_lost':max(0,working-guarantee) if guarantee is not None else None,
            'root_guarantee':guarantee,
            'target_met':guarantee is not None and guarantee >= (requested or 1)}


def memory_summary(stage_results):
    """Summarize saved process telemetry, never add sequential stage peaks."""
    stages = []
    for name, result in stage_results.items():
        kernel = result.get('peak_rss_bytes')
        sampled = result.get('sampled_peak_rss_bytes')
        kernel = kernel if isinstance(kernel, (int, float)) and math.isfinite(kernel) and kernel > 0 else None
        sampled = sampled if isinstance(sampled, (int, float)) and math.isfinite(sampled) and sampled > 0 else None
        stages.append({'stage': name, 'kernel_peak_rss_bytes': kernel,
                       'sampled_peak_rss_bytes': sampled,
                       'recorded_peak_rss_bytes': kernel if kernel is not None else sampled})
    return {'stages': stages,
            'largest_recorded_peak_rss_bytes': max((s['recorded_peak_rss_bytes'] for s in stages
                                                    if s['recorded_peak_rss_bytes'] is not None), default=None),
            'all_kernel_peaks_available': bool(stages) and all(s['kernel_peak_rss_bytes'] is not None for s in stages),
            'scope': 'Resident memory of each owned Magma process; excludes the browser, Python controller and other processes.',
            'method': 'Kernel high-water RSS from wait4; independent ps RSS samples at approximately 0.25-second intervals. Sequential stage peaks are compared, never added.',
            'limitations': 'No memory time series was retained. Average and per-phase memory, swap usage and whole-machine memory are unavailable. A sampled peak alone is a lower bound.'}


def run_memory_summary(run, result):
    run = Path(run)
    stages = {}
    if run.name == 'calculation' and (run.parent / 'choices.json').exists():
        stages['Preparation'] = read_json_if_present(run.parent / 'preflight/execution/result.json')
    stages[{'preflight': 'Preparation', 'calculation': 'Calculation'}.get(run.name, run.name)] = result
    return memory_summary(stages)


def memory_report_lines(memory):
    def gib(value):
        return f'{value / 2**30:.3f}' if value is not None else 'Unavailable'

    peak = memory['largest_recorded_peak_rss_bytes']
    lines = ['## Memory usage', '',
             '| Stage | Kernel peak RSS (GiB) | Sampled peak RSS (GiB) |', '|---|---:|---:|']
    lines += [f'| {s["stage"]} | {gib(s["kernel_peak_rss_bytes"])} | {gib(s["sampled_peak_rss_bytes"])} |'
              for s in memory['stages']]
    lines += ['', ('Largest recorded peak RSS: ' +
                   f'**{peak / 1e9:.2f} GB ({peak / 2**30:.2f} GiB; {peak:,.0f} bytes)**.'
                   if peak is not None else 'Peak RSS: unavailable.')]
    if not memory['all_kernel_peaks_available']:
        lines += ['Kernel peak telemetry is incomplete; the largest recorded value does not establish the full run peak.']
    return lines + ['', memory['scope'], memory['method'], memory['limitations'],
                    'GB = 10^9 bytes; GiB = 2^30 bytes.', '']


def report(run):
    run = Path(run);config = load(run / 'configuration.json');state = snapshot(run)
    execution = run / 'execution';result = state['result']
    memory = run_memory_summary(run, result)
    if load(run / 'preparation.json')['mode'] == 'preflight':
        text = (execution/'magma.log').read_text(errors='replace') if (execution/'magma.log').exists() else ''
        dimensions = re.findall(r'QCI_PREFLIGHT_DIMENSIONS\s+(\d+)\s+(\d+)', text)
        prepared = {'execution': result, 'memory': memory, 'coverage': read_table(execution/'coverage.tsv'),
                    'horizontal_heights': read_table(execution/'horizontal_heights.tsv'),
                    'local_constraints': read_table(execution/'local_constraints.tsv'),
                    'point_components': read_table(execution/'point_components.tsv'),
                    'minimal_polynomial_degree': int(dimensions[-1][0]) if dimensions else None,
                    'pairing_dimension': int(dimensions[-1][1]) if dimensions else None,
                    'status': 'preflight completed' if result.get('passed') else 'preflight incomplete',
                    'next': 'Verify CM specialization, choose and freeze whole points, then obtain matched admission'}
        save(run/'preflight_result.json', prepared)
        return prepared
    coverage = read_table(execution / 'coverage.tsv')
    roots = (execution / 'roots.txt').read_text() if (execution / 'roots.txt').exists() else None
    text = (execution / 'magma.log').read_text(errors='replace') if (execution / 'magma.log').exists() else ''
    common_roots = read_table(execution / 'qc_common_roots.tsv')
    checks = re.findall(r'QC_WHOLE_POINT_DISK_CHECK corr=(\d+) point=(.*?) precision=(\d+) residual_valuation=(\S+)', text)
    check_precisions = [int(row[2]) for row in checks]
    root_guarantees = [int(n) for n in re.findall(r'All isolated roots.*?precision at least \d+\^(\d+)', text)]
    requested = config['precision'].get('requested_achieved')
    accuracy_floor = requested or 1
    counts = {kind: sum(row['kind'] == kind for row in coverage) for kind in ('good_affine','finite_bad','infinity')}
    fit_receipt = re.findall(r'QCI_SELECTED_PREFIX\s+(\d+)\s+dimension\s+(\d+)', text)
    timings = read_table(execution / 'timings.tsv')
    fit_precision = [int(n) for row in timings for n in re.findall(r'Nhtcoeffs=(\d+)', row.get('notes', ''))]
    height_rows = read_table(execution / 'qc_height_checks.tsv')
    actual_training = sorted({row['point'] for row in height_rows if row['fitted'] == 'true'})
    target_met = bool(root_guarantees) and min(root_guarantees) >= accuracy_floor
    assumptions = [name for name, item in config['hypotheses'].items() if item.get('status') in ('assumed','pending_computation','adopted')]
    log_checks = re.findall(r'QCI_LOGARITHM_MAP_CERTIFICATE rank=(\d+) genus=(\d+) precision=(\d+)',text)
    module_checks = re.findall(r'QCI_LOGARITHM_MODULE_CERTIFICATE hecke_module_of_training_logarithms=H\^0\(Omega\)\^dual genus=(\d+) hecke_minpoly_degree=(\d+) squarefree=true training_points=(\d+) conditioning_digits=(\d+)', text)
    if config['hypotheses']['rank_equals_genus']['answer'] == 'No':
        assumptions.append('rank_equals_genus')
    verified_hypotheses = {}
    if log_checks and log_checks[-1][0] == log_checks[-1][1] and int(log_checks[-1][2]) > 0 and result.get('source_unchanged') and result.get('input_unchanged'):
        assumptions = [name for name in assumptions if name != 'logarithm_map']
        verified_hypotheses['logarithm_map'] = {'status':'certified_full_rank', 'rank':int(log_checks[-1][0]), 'precision':int(log_checks[-1][2]), 'evidence':'execution/logarithm_rank_certificate.tsv', 'short':'direct certificate, the known-point logarithms span Lie(J)', 'argument':'The known rational divisor logarithms span Lie(J); together with the researcher-checked rank=g this proves the logarithm map is an isomorphism.'}
    elif module_checks and int(module_checks[-1][3]) > 0 and result.get('source_unchanged') and result.get('input_unchanged'):
        # Indirect certificate: the full-rank masked height-pairing fit forces the
        # Hecke module generated by the training-point logarithms to be all of
        # Lie(J); see the comments of Code/QCMod/xnsplus_checks.m.
        assumptions = [name for name in assumptions if name != 'logarithm_map']
        verified_hypotheses['logarithm_map'] = {'status':'certified_hecke_module', 'genus':int(module_checks[-1][0]),
            'hecke_minpoly_degree':int(module_checks[-1][1]), 'training_points':int(module_checks[-1][2]),
            'conditioning_digits':int(module_checks[-1][3]),
            'evidence':'execution/magma.log (QCI_TENSOR_SELECTION_CERTIFICATE and QCI_LOGARITHM_MODULE_CERTIFICATE)',
            'short':'the Hecke module generated by the training-point logarithms is all of Lie(J), so given rank J(Q) = g the logarithm map is an isomorphism',
            'argument':'The height-pairing fit on the training points with every height value masked has full rank on the space of symmetric Hecke-equivariant pairings. Since the certified Hecke minimal polynomial is squarefree the Hecke module is semisimple, so this forces the Hecke module generated by the training-point logarithms to be all of Lie(J). The Hecke operators are defined over Q, so the logarithm on J(Q) tensor Q_p is surjective and, with rank J(Q) = g, an isomorphism. The direct certificate (logarithms of the known points spanning) is a stronger condition that needs at least g known points.'}
    gaps = []
    if not result.get('passed'): gaps.append('Attempt incomplete or failed; see execution result and preserved log')
    if not target_met: gaps.append('Root accuracy is unproved or below an explicitly requested threshold')
    if counts['finite_bad'] or counts['infinity']: gaps.append('Proper-curve disks omitted')
    if not coverage: gaps.append('Normalized coverage audit did not complete')
    eligible_ids = {row['disk_id'] for row in coverage if row['kind'] == 'good_affine'}
    solved_ids = {row['disk_id'] for row in common_roots if row['status'] in ('isolated', 'certified_empty')}
    if eligible_ids - solved_ids or any(row['status'] == 'unresolved' and row['disk_id'] in eligible_ids for row in common_roots):
        gaps.append('Good affine disk certification incomplete')
    selected = int(fit_receipt[-1][0]) if fit_receipt else None
    dimension = int(fit_receipt[-1][1]) if fit_receipt else None
    lower_bound = math.ceil(dimension / len(config['points']['training'])) if dimension is not None and config['points']['training'] else None
    minimality = 'minimum number proved for the fixed training budget' if selected is not None and selected == lower_bound else 'successful prefix only'
    expected_checks = len(config['points']['reserved']) * (selected or 0)
    checks_ok = selected is not None and len(checks) == expected_checks and all(
        (row[3] == 'Infinity' or float(row[3]) >= int(row[2])) and int(row[2]) >= accuracy_floor for row in checks)
    validation = {'method': 'prescribed_height_residuals',
                  'reserved_whole_points': len(config['points']['reserved']),
                  'equations_tested': len(checks), 'minimum_check_precision': min(check_precisions) if checks else None,
                  'passed': checks_ok, 'checks': checks}
    marginal_targets = read_table(execution / 'marginal_local_height_targets.tsv')
    if config['points'].get('control_policy') == 'blind_root_recovery':
        recovered = read_table(execution / 'qc_control_recovery.tsv')
        reserved = config['points']['reserved']
        by_id = {point['id']: point for point in config['points']['records']}
        valid = len(recovered) == len(reserved) and selected is not None
        for i, row in enumerate(recovered):
            valid = valid and i < len(reserved) and row.get('control_index') == str(i + 1)
            valid = valid and row.get('status') == 'RECOVERED' and int(row.get('precision', 0)) >= accuracy_floor
            if i < len(reserved):
                valid = valid and rational_point_coordinates(row['point']) == [str(Fraction(c)) for c in by_id[reserved[i]]['coordinates']]
            valid = valid and result_data.recovered_height_target(row, marginal_targets, selected) is not None
        checks_ok = bool(valid)
        validation = {'method': 'blind_common_root_recovery', 'reserved_whole_points': len(reserved),
                      'controls_recovered': sum(row.get('status') == 'RECOVERED' for row in recovered),
                      'equations_tested': 0,
                      'minimum_check_precision': min(int(row['precision']) for row in recovered) if recovered else None,
                      'passed': checks_ok, 'checks': recovered,
                      'control_cm_heights_used': False}
    if not checks_ok: gaps.append('Control recovery incomplete or failed' if config['points'].get('control_policy') == 'blind_root_recovery'
                                 else 'Whole-point disk-function validation incomplete or failed')
    if 'remaining candidates' not in text: gaps.append('Final candidate determination unavailable')
    determination = determination_record(config, counts, coverage, gaps, text, chart_known_points(text),
                                         min(root_guarantees) if root_guarantees else None, validation,
                                         verified_hypotheses, result.get('passed'))
    # Keep native detailed roots rather than collapsing an unresolved cluster to zero.
    structured = {'schema': 'qcmod-interactive-result-v1', 'created_at': stamp(), 'execution': result,
                  'memory': memory,
                  'coverage': {'counts': counts, 'total': len(coverage), 'disks': coverage},
                  'fitting': {'selected_prefix': selected, 'dimension': int(fit_receipt[-1][1]) if fit_receipt else None,
                              'coefficient_precision': min(fit_precision) if fit_precision else None,
                              'training_budget': config['points']['training_budget'],
                              'training_points': config['points']['training'], 'actual_training_point_coordinates': actual_training,
                              'lower_bound': lower_bound, 'minimality': minimality},
                  'failure_summary': [line for line in text.splitlines() if re.search(r'(Runtime error|User error|Assertion failed|TARGET_UNMET)', line)],
                  'precision': precision_summary(config['precision']['working'],min(root_guarantees) if root_guarantees else None,requested),
                  'validation': validation,
                  'hypotheses': config['hypotheses'], 'conditional_assumptions': assumptions,
                  'logarithm_certificate': log_checks[-1] if log_checks else None,
                  'logarithm_module_certificate': module_checks[-1] if module_checks else None, 'verified_hypotheses': verified_hypotheses,
                  'common_roots': common_roots, 'known_root_points': known_root_points(text),
                  'local_height_targets': read_table(execution / 'joint_local_height_targets.tsv'),
                  'marginal_local_height_targets': marginal_targets,
                  'correspondence_scales': result_data.correspondence_scales(text),
                  'correspondences': result_data.correspondence_polynomials(text),
                  'point_local_heights': read_table(execution / 'point_local_heights.tsv'),
                  'local_constraint_checks': read_table(execution / 'local_constraints.tsv'),
                  'roots_native_text': roots, 'candidate_output': text[text.rfind('QCI_CHART_RESULT'):].split('V7_PHASE end')[0] if 'QCI_CHART_RESULT' in text else None,
                  'timing': state, 'gaps': gaps, 'determination': determination,
                  'complete_proper_curve_determination': determination['status'] == 'provable'}
    save(run / 'report.json', structured)
    if result or state['status'] == 'incomplete':
        state['conclusion'] = {'coverage': structured['coverage']['counts'], 'precision': structured['precision'],
                               'validation': structured['validation'], 'gaps': gaps, 'determination': determination}
        save(run / 'dashboard.json', state)
    lines = ['# QCMod run report', '', f'Run: {run.name}. Execution: {state["status"]}.', '']
    if determination['status'] == 'provable':
        lines += ['**' + determination['headline'] + '**', '', determination['statement'], '']
    lines += [
             '| Main phase | Recorded exclusive CPU seconds |', '|---|---:|']
    lines += [f'| {row["name"]} | {row["cpu_seconds"]:.2f} |' for row in state['phases']]
    lines += ['', *memory_report_lines(memory)]
    lines += ['', f'Working precision: {config["precision"]["working"]} digits; precision lost: {structured["precision"]["digits_lost"]}; certified root guarantee: {structured["precision"]["root_guarantee"]} digits.',
              f'Coverage: {len(coverage)} normalized disks; {counts["good_affine"]} eligible good affine, '
              f'{counts["finite_bad"]} finite bad and {counts["infinity"]} infinity disks.',
              f'Reserved whole points: {len(config["points"]["reserved"])}; validation: {validation["method"]}; '
              f'minimum check precision: {structured["validation"]["minimum_check_precision"]}.', '',
              ('Determination: ' + determination['statement']) if determination['status'] == 'provable' else
              'Gaps: ' + '; '.join(gaps or ['No claim beyond the certified covered chart']), '',
              'Detailed roots, multiplicities and target indices: execution/roots.txt; structured evidence: report.json.']
    if config['hypotheses']['rank_equals_genus']['answer'] == 'No': lines += ['', RANK_DISCLAIMER]
    (run / 'report.md').write_text('\n'.join(lines) + '\n')
    # Evidence-based, adversarial review. Never infer optimization savings from one run.
    ranked = sorted(state['phases'], key=lambda row: row['cpu_seconds'], reverse=True)
    review = ['# Report for the QCMod coding agent', '',
              f'Run: {run.name}. Frozen source: manifest.json. Prime: {config["prime"]}; '
              f'working precision: {config["precision"]["working"]}; series: {config["precision"]["series"]}.', '',
              'Measured exclusive phase costs:']
    review += [f'- {row["name"]}: {row["cpu_seconds"]:.2f} CPU seconds.' for row in ranked]
    if result:
        review += ['', f'Direct process CPU: {result.get("process_cpu_seconds")} seconds.',
                   f'Achieved root guarantee: {structured["precision"]["root_guarantee"]}; digits lost: {structured["precision"]["digits_lost"]}.']
    review += ['', *memory_report_lines(memory)]
    expensive = sorted(timings, key=lambda row: float(row.get('seconds', 0)), reverse=True)
    review += ['', 'Largest inclusive diagnostic rows (overlap is intentional; do not add):']
    review += [f'- {row["stage"]}, correspondence {row["correspondence"]}: {row["seconds"]} CPU seconds; {row.get("notes", "")}' for row in expensive[:12]]
    review += ['', 'Required review:',
               '- Identify the dominant native subroutines within the expensive phases. Inclusive TSV rows overlap; adding them is invalid.',
               '- Propose the smallest readable change addressing an observed bottleneck. Avoid another automatic backend heuristic without matched evidence.',
               '- Compare with the pinned reference at identical model, prime, precision, point partition, correspondence family and splitting. Account for basis and splitting changes.',
               '- Report direct CPU, peak memory, certification precision and regression cases. A faster stage with weaker precision or coverage is not a speedup.',
               '- Audit documentation and the public interface: explain mathematical contracts, eliminate redundant compatibility layers where safe, and make choices human-adaptable.',
               '- Do not hide failures through point reselection, a precision reduction, a corrected historical polynomial, or a success marker.', '',
               'Concrete unresolved checks: ' + '; '.join(gaps or ['Assess native profile and matched reference before claiming an improvement']), '',
               'No automatic message was sent to another chat. This report is ready for the researcher to share.']
    (run / 'coding_agent_report.md').write_text('\n'.join(review) + '\n')
    return structured


def serve(run, port):
    """Read-only loopback dashboard; the runner owns updates and computation."""
    run = Path(run).resolve()
    class Handler(BaseHTTPRequestHandler):
        def do_GET(self):
            route = self.path.split('?')[0]
            if route == '/': body = (ROOT / 'dashboard.html').read_bytes(); content = 'text/html; charset=utf-8'
            elif route == '/status':
                body = json.dumps(read_json_if_present(run / 'dashboard.json') or snapshot(run)).encode();content='application/json'
            else:
                self.send_error(404);return
            self.send_response(200);self.send_header('Content-Type', content);self.send_header('Cache-Control','no-store');self.end_headers();self.wfile.write(body)
        def log_message(self, *args): pass
    server = ThreadingHTTPServer(('127.0.0.1', port), Handler)
    print(json.dumps({'dashboard_url': f'http://127.0.0.1:{server.server_port}', 'run': str(run)}), flush=True)
    server.serve_forever()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    c = sub.add_parser('catalogue');c.add_argument('--level',type=int,required=True)
    for name in ('preflight','pilot','run'):
        cmd=sub.add_parser(name);cmd.add_argument('--config',required=True);cmd.add_argument('--out',required=True)
        cmd.add_argument('--prepare-only',action='store_true');cmd.add_argument('--detach',action='store_true')
    cmd=sub.add_parser('fingerprint');cmd.add_argument('--config',required=True)
    for name in ('status','report','execute','stop'):
        cmd=sub.add_parser(name);cmd.add_argument('--run',required=True)
    cmd=sub.add_parser('serve');cmd.add_argument('--run',required=True);cmd.add_argument('--port',type=int,default=8765)
    args=parser.parse_args()
    if args.command == 'catalogue': value=catalogue(args.level)
    elif args.command in ('preflight','pilot','run'):
        run=prepare(args.config,args.out,args.command)
        if args.prepare_only: value={'run':str(run),'status':'prepared; not launched'}
        elif args.detach:
            with (run / 'controller.log').open('w') as log:
                child = subprocess.Popen([sys.executable,str(ROOT / 'workflow.py'),'execute','--run',str(run)],
                                         stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
            value={'run':str(run),'controller_pid':child.pid,'status':'dispatched'}
        else: return launch(run,args.command)
    elif args.command == 'execute':return launch(args.run,load(Path(args.run)/'preparation.json')['mode'])
    elif args.command == 'stop':
        execution=Path(args.run)/'execution'
        if not (execution/'process.json').exists() or (execution/'result.json').exists():
            raise ValueError('There is no owned active calculation in this directory')
        (execution/'STOP_REQUEST').write_text('Explicit stop requested through the interactive workflow\n')
        value={'status':'stop_requested','run':args.run}
    elif args.command == 'fingerprint':
        value={'choices_sha256':choices_hash(load(args.config)), 'implementation_sha256':implementation_hash()}
    elif args.command == 'status':value=snapshot(args.run)
    elif args.command == 'report':value=report(args.run)
    else:serve(args.run,args.port);return 0
    print(json.dumps(value,indent=2));return 0


if __name__ == '__main__':
    try: raise SystemExit(main())
    except (ValueError, KeyError, TypeError, OSError) as error:
        print(json.dumps({'status':'blocked','reason':str(error)}), file=sys.stderr);raise SystemExit(2)
