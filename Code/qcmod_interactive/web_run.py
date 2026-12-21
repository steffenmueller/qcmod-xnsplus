"""Submit-to-result controller. Frozen menu choices; fresh validation and QC."""
from pathlib import Path
from fractions import Fraction
import argparse
from contextlib import contextmanager
import fcntl
import re
import subprocess
import sys
import threading
import time
import workflow
import result_data
import result_sections
import cm_components
import control_alerts

ROOT = Path(__file__).resolve().parent
CAMPAIGNS = workflow.PROJECT / 'Code/Data/interactive_runs/web_runs'
LOCAL_SOURCE = workflow.PROJECT / 'Code/LocalHeights_nsplus.m'
THEOREM = workflow.PROJECT / 'Code/local_height_assumptions.txt'
_point_display_cache = {}
_live_timing_logs = {}
_live_timing_lock = threading.Lock()
PAGE_CLOSE_GRACE = 10
ACTIVE_STATUSES = ('running', 'queued')


@contextmanager
def locked_presence(campaign):
    """Serialize page heartbeats and monitor reads across HTTP/controller processes."""
    with (campaign / 'viewers.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        yield campaign / 'viewers.json'


def viewer_presence(identifier, viewer, active=True, sequence=0):
    if not re.fullmatch(r'[0-9a-f]{32}', viewer) or type(active) is not bool or type(sequence) is not int or sequence < 0:
        raise ValueError('Invalid run page identifier')
    campaign = campaign_path(identifier)
    saved = workflow.load(campaign / 'state.json')
    if saved['status'] not in ACTIVE_STATUSES:
        return {'status': saved['status']}
    now = time.time()
    with locked_presence(campaign) as path:
        presence = workflow.read_json_if_present(path) or {'started_at': now, 'pages': {}}
        previous = presence['pages'].get(viewer)
        if active and previous and previous['closed_at'] is not None:
            return {'status': 'page_closed'}
        if previous and sequence <= previous.get('sequence', -1):
            return {'status': 'stale_page_event'}
        if active:
            presence['pages'][viewer] = {'last_seen': now, 'closed_at': None, 'sequence': sequence}
        else:
            presence['pages'][viewer] = {'last_seen': previous['last_seen'] if previous else now,
                                        'closed_at': now, 'sequence': sequence}
        workflow.save(path, presence)
    return {'status': 'connected' if active else 'page_closed'}


def absent_page_reason(campaign, now=None):
    """Only a positive page-close notification authorizes cancellation.

    Sleep, stale heartbeats, a broken socket or an unavailable HTTP server do
    not prove that a window closed. Reloads have a grace period to reconnect.
    """
    now = time.time() if now is None else now
    with locked_presence(campaign) as path:
        if not path.exists():
            return None
        pages = list(workflow.load(path)['pages'].values())
    if not pages or any(page['closed_at'] is None for page in pages):
        return None
    if now - max(page['closed_at'] for page in pages) < PAGE_CLOSE_GRACE:
        return None
    return 'Run stopped automatically because its last page closed.'


def monitor_pages(done, campaign=None):
    """Stop owned runs on validation failure or confirmed window closure.

    A sleeping browser or failed HTTP connection never authorizes cancellation.
    """
    while not done.is_set():
        campaigns = [campaign] if campaign else list(CAMPAIGNS.glob('*/state.json'))
        for item in campaigns:
            current = item if campaign else item.parent
            try:
                if workflow.load(current / 'state.json')['status'] in ACTIVE_STATUSES:
                    alert = record_control_alert(current)
                    if alert:
                        stop(current.name, alert['title'] + ': ' + alert['message'])
                        continue
                    reason = absent_page_reason(current)
                    if reason:
                        stop(current.name, reason)
            except (OSError, ValueError, KeyError) as error:
                # A transient publication/read error must not cancel a computation.
                print(f'Run-page monitor: {current.name}: {error}', file=sys.stderr, flush=True)
        done.wait(2)


def record_control_alert(campaign):
    path = campaign / 'control_alert.json'
    if path.exists():
        return workflow.load(path)
    run = campaign / 'calculation'
    config_path = run / 'configuration.json'
    if not config_path.exists():
        return None
    alert = control_alerts.failed_check(run / 'execution', workflow.load(config_path))
    if alert:
        workflow.save(path, {**alert, 'detected_at': workflow.stamp()})
    return alert


def point_display(campaign, config, profile=None):
    """Freeze geometric point incidences for pictures, never as arithmetic input."""
    path = campaign / 'point_display.json'
    key = str(path)
    if key in _point_display_cache:
        return _point_display_cache[key]
    if path.exists():
        display = workflow.load(path)
    else:
        import menu
        profile = profile or menu.selected_profile(config['curve']['level'], config['model']['id'], config['prime'])
        if profile['model_sha256'] != config['model']['sha256']:
            raise ValueError('Point register does not match the frozen run model')
        display = {'purpose': 'geometric_display_only', 'model_sha256': profile['model_sha256'],
                   'level': config['curve']['level'], 'prime': config['prime'],
                   'points': profile['all_points'], 'disks': profile['coverage']}
        workflow.save(path, display)
    if (display.get('purpose') != 'geometric_display_only' or display['model_sha256'] != config['model']['sha256']
            or display['level'] != config['curve']['level'] or display['prime'] != config['prime']):
        raise ValueError('Geometric display belongs to another model or prime')
    _point_display_cache[key] = display
    return display


def add_known_points(disks, display, config):
    """Computed good disks keep native IDs; skipped disks use the certified register.

    The two normalizations may use different integral bases. Match good disks
    by their unique nonsingular affine reductions. Skipped disks carry no root
    evidence, so use their intrinsic catalogue branch IDs and point incidences
    directly, after checking model/prime and inventory counts.
    """
    kind = lambda value: 'finite_bad' if value == 'finite_bad_boundary' else value
    catalogue = [{**disk, 'kind': kind(disk['kind'])} for disk in display['disks']]
    for name in ('good_affine', 'finite_bad', 'infinity'):
        if sum(d['kind'] == name for d in disks) != sum(d['kind'] == name for d in catalogue):
            raise ValueError('Geometric point register and native disk inventory disagree')
    points = {}
    for point in display['points']:
        points.setdefault(point['disk_id'], []).append({'id': point['id'], 'number': point['number'],
            'role': 'Control' if point['id'] in config['points']['reserved'] else None})
    affine = {(str(d['x']), str(d['y'])): d for d in catalogue if d['kind'] == 'good_affine'}
    if len(affine) != sum(d['kind'] == 'good_affine' for d in catalogue):
        raise ValueError('A good affine reduction must identify one normalized disk')
    result = []
    for disk in disks:
        if disk['kind'] == 'good_affine':
            geometric = affine[(str(disk['x']), str(disk['y']))]
            result.append({**disk, 'known_points': points.get(geometric['disk_id'], []), 'canonical_disk_id': geometric['disk_id']})
    for name in ('finite_bad', 'infinity'):
        for disk in catalogue:
            if disk['kind'] == name:
                result.append({**disk, 'state': 'uncomputed', 'zeroes': [],
                               'known_points': points.get(disk['disk_id'], []), 'geometric_display_only': True,
                               'canonical_disk_id': disk['disk_id']})
    for number, disk in enumerate(result, 1):
        disk['number'] = number
    return result


def evidence(path, claim, location, **extra):
    return {'path': str(path), 'sha256': workflow.digest(path), 'claim': claim, 'location': location, **extra}


def campaign_path(identifier):
    if len(identifier) != 32 or any(c not in '0123456789abcdef' for c in identifier):
        raise ValueError('Unknown run')
    return CAMPAIGNS / identifier



def model_source(identifier):
    """Display a run's exact model, even after its catalogue entry is retired."""
    campaign = campaign_path(identifier)
    for stage in ('calculation', 'preflight'):
        run = campaign / stage
        path = run / 'source/inputs/model.m'
        manifest = workflow.read_json_if_present(run / 'manifest.json')
        expected = manifest.get('files', {}).get(str(path))
        if expected:
            config = workflow.load(run / 'configuration.json')
            if expected != config['model']['sha256']:
                raise ValueError('The frozen model disagrees with the run configuration.')
            return workflow.check_file({'path': str(path), 'sha256': expected})
    # During the first preparation moments, the selected current file is still
    # available. This is a display link only, never a historical run input.
    for name in ('configuration.qc.json', 'configuration.preflight.json'):
        config = workflow.read_json_if_present(campaign / name)
        if config:
            return workflow.check_file(config['model'])
    raise ValueError('The selected model source has not been prepared yet.')


def state(campaign, status, message, stage=None, **extra):
    value = workflow.read_json_if_present(campaign / 'state.json')
    value.update(status=status, message=message, updated_at=workflow.stamp(), **extra)
    if stage is not None: value['stage'] = stage
    workflow.save(campaign / 'state.json', value)


def configuration(campaign, choices):
    import menu
    level = choices['level']
    if level not in cm_components.LEVELS:
        raise ValueError('No verified CM-to-graph adapter is available for this level.')
    profile = menu.selected_profile(choices['level'], choices['model'], choices['prime'])
    dataset = menu.model_database.query(choices['level'], choices['model'], choices['prime'])
    model = dataset['models'][0]
    points = {p['point_id']: p for p in dataset['curve']['points']}
    selection = evidence(campaign / 'choices.json',
        'Researcher selected the base and controls before height computation. Training order is stable point-ID order; rank and conditioning remain runtime checks.',
        'choices.base, choices.controls; exactly two other eligible points are training points; all remaining eligible points are controls', rhs_inspected=False)
    pool = sorted(p['id'] for p in profile['points'] if p['id'] != choices['base'] and p['id'] not in choices['controls'])
    training = pool
    if len(training) != 2:
        raise ValueError('Exactly two non-base fitting points are required; every other eligible point must be a control.')
    records = []
    cm_certificate = evidence(menu.DATASET / model['curve_points']['path'],
        'CM labels from the Models register; exact identification and point transport verified at submission.', 'points.identification')
    for p in profile['points']:
        if p['id'] in choices['controls']:
            # Display CM metadata lives in point_display.json. The arithmetic
            # configuration deliberately cannot prescribe a control's height.
            records.append({'id': p['id'], 'number': p['number'], 'coordinates': p['coordinates']})
            continue
        known = points[p['id']]
        specialization = known['horizontal_specialization']
        if specialization['status'] != 'certified_under_researcher_theorem':
            raise ValueError('Unverified horizontal specialization: ' + p['id'])
        records.append({'id': p['id'], 'number': p['number'], 'coordinates': p['coordinates'], 'cm_discriminant': int(p['cm_discriminant']),
                        'cm_certificate': cm_certificate, 'j_invariant': str(menu.rational(known['identification']['j'])),
                        'horizontal_key': [level, int(specialization['j_reduction']), int(specialization['coarse_quotient']['order'])]})
    menu.check_references([dataset['curve']['cm_table']])
    genus = dataset['curve']['genus']
    adapter, resolver = cm_components.adapter(level)
    unlimited = choices['budget'] == 'unlimited'
    budgets = {'unlimited': unlimited, 'cpu_seconds': None if unlimited else choices['cpu_hours'] * 3600,
               'wall_seconds': None, 'rss_gb': None, 'stage_cpu_seconds': 0,
               'cpu_only': not unlimited, 'scope': 'Researcher menu choice; total CPU limit across preparation and QC, without hidden wall or memory cutoffs.'}
    cfg = {'schema': 'qcmod-interactive-v1', 'curve': {'family': 'xnsplus', 'level': level, 'genus': genus,
        'modularity': evidence(menu.DATASET / 'catalogue.json', f'Researcher selected this catalogue model of X_ns+({level}); the canonical anchor has {genus} coordinates and the fresh normalization must verify that genus.', choices['model'])},
        'model': {'id': choices['model'], 'path': str(menu.DATASET / model['equation']['path']), 'sha256': model['equation']['sha256']},
        'prime': choices['prime'], 'rational_normalization': profile.get('rational_normalization', 'general'),
        'precision': {'requested_achieved': choices.get('minimum_digits'), 'certification_floor': 1, 'working': choices['working'],
        'series': choices['series'], 'justification': 'Working and series precision chosen by the researcher. Achieved accuracy is measured; no requested accuracy threshold unless explicitly recorded. Positive certified precision and all mathematical checks remain mandatory.'},
        'hypotheses': {'rank_equals_genus': {'answer': choices['rank'], 'checked_by': 'researcher' if choices['rank'] == 'Yes' else None},
        'logarithm_map': {'status': 'pending_computation', 'statement': 'The logarithm map J(Q) tensor Q_p -> Lie(J) must have full rank. The run certifies this through the tensor-selection certificate (QCI_LOGARITHM_MODULE_CERTIFICATE): the Hecke module generated by the training-point logarithms is all of Lie(J), so given the rank hypothesis the logarithm map is an isomorphism. The optional direct divisor-logarithm certificate needs at least genus many known points and is off; if neither certificate appears in the log, the isomorphism remains an explicit hypothesis.'},
        'local_height_theorem': {'status': 'adopted', 'statement': 'Use the local-height formula explicitly stipulated by the researcher in the bundled local_height_assumptions.txt: normalized horizontal graph coefficient times log_p(N), in the separately recorded QCMod convention. This records an adopted premise, not an independent proof of a literature theorem. Fresh constraints, component indexing and base normalization are checked in this run.',
            'evidence': evidence(THEOREM, 'The component-wise normalized local-height formula is an adopted premise; its implementation is source-pinned.', 'adopted horizontal specialization and base normalization')}},
        'points': {'records': records, 'base': choices['base'], 'training': training, 'reserved': choices['controls'],
                   'control_policy': 'blind_root_recovery',
                   'training_budget': len(training), 'selection_frozen': True,
                   'transport_certificate': evidence(menu.DATASET / model['point_image_reference']['path'], 'Exact point transport from the common register verified at submission.', 'images and projective equation identity'),
                   'selection_certificate': selection},
        'local_heights': {'source': {'path': str(LOCAL_SOURCE), 'sha256': workflow.digest(LOCAL_SOURCE)},
            'systematic_api': True,
            'master_api': True, 'master_normalization': 'monic_trace_zero',
            'horizontal_specialization_theorem': evidence(THEOREM, 'Researcher-adopted rational-point horizontal specialization theorem.', 'adopted horizontal specialization')},
        'cm_components': {'resolver': resolver},
        'geometric_inputs': [
            {'path': str(menu.DATASET / dataset['curve']['cm_table']['path']), 'sha256': dataset['curve']['cm_table']['sha256'], 'destination': 'CM_points.txt', 'role': 'geometry'},
            {'path': str(adapter), 'sha256': workflow.digest(adapter), 'destination': 'cm_adapter.m', 'role': 'geometry'}],
        'budgets': budgets, 'options': {'lattice_saturation': 'global', 'splitting': choices['splitting'],
        'dense_cohomology_validation': False,
        'direct_logarithm_rank_certificate': False,
        'logarithm': f"Iwasawa, log_{choices['prime']}({choices['prime']})=0"}}
    binding = workflow.freeze_model_record(cfg, campaign / 'selected_model.json')
    cfg['selected_model_record'] = binding
    cfg['curve']['modularity'] = evidence(Path(binding['path']),
        f'Researcher selected this exact model of X_ns+({level}); its canonical anchor has {genus} coordinates and fresh normalization must verify that genus.',
        'curve and model; catalogue_at_selection is provenance, not a live dependency')
    workflow.save(campaign / 'frozen_point_partition.json', cfg['points'])
    point_display(campaign, cfg, profile)
    return cfg


def certify_local(campaign, cfg, preflight):
    report = certify_components(cfg, preflight)
    constraints = report['local_constraints']; heights = report['horizontal_heights']
    zero_family = all(Fraction(r['exact_evaluation']) == 0 for r in constraints) and all(Fraction(r['exact_geometric_coefficient']) == 0 for r in heights)
    if not zero_family:
        convention = sign_convention(cfg['curve']['level'])
        cfg['local_heights'].update(sign=convention['sign'], sign_certificate=convention['certificate'], sign_status=convention['status'])
        return
    certificate = evidence(preflight / 'preflight_result.json',
        'Fresh source-pinned LocalHeights computation has every exact constraint and horizontal graph coefficient zero. Either sign gives zero.',
        'local_constraints and horizontal_heights', reserved_checks_used=False)
    cfg['local_heights'].update(sign=1, sign_certificate=certificate, sign_status='irrelevant_for_exactly_zero_family')


def certify_components(cfg, preflight):
    report = workflow.load(preflight / 'preflight_result.json')
    if not report['execution'].get('passed'): raise ValueError('Fresh preparation failed; inspect the preserved calculation log.')
    constraints = report['local_constraints']; heights = report['horizontal_heights']
    traces = [r for r in constraints if r['row_label'] == 'trace on full H^1']
    if not heights or not traces or any(Fraction(r['exact_evaluation']) != 0 for r in traces):
        raise ValueError('Fresh exact trace-zero family verification failed.')
    rows = report.get('point_components', [])
    height_records = cm_components.height_records(cfg)
    expected = {p['id'] for p in height_records}
    if {r['point_id'] for r in rows} != expected:
        raise ValueError('Fresh component evidence does not cover the frozen known points.')
    family = {r['correspondence'] for r in heights}
    for point in height_records:
        matches = [r for r in rows if r['point_id'] == point['id']]
        if {r['correspondence'] for r in matches} != family or len(matches) != len(family):
            raise ValueError('Incomplete fresh point/component family evidence.')
        identity = {(r['component_id'], int(r['vector_index'])) for r in matches}
        if len(identity) != 1: raise ValueError('Inconsistent fresh horizontal-component indexing.')
        component, index = identity.pop()
        point['component'] = {'id': component, 'vector_index': index,
            'certificate': evidence(preflight / 'preflight_result.json', 'Source-pinned CM resolver matches the intrinsic supersingular j and automorphism weight to the fresh graph.', 'point_components'),
            'calculation': f"Intrinsic key {point['horizontal_key']} is resolved afresh by {cfg['cm_components']['resolver']}; all normalized coefficients are checked against the selected base."}
    return report


def sign_convention(level):
    """Use the package's fixed conversion, independently of the curve level.

    LocalHeights_nsplus.m returns geometric graph coefficients. The existing
    QCMod adapter defines their conversion to its mixed-extension convention;
    a new level does not require a new numerical calibration. This is an
    implementation convention, not a claim of a newly proved sign identity.
    """
    cm_components.adapter(level)
    path = workflow.ENGINE / 'QCMod/height_calculations/nsplus_bad_heights.m'
    match = re.search(r'function QCModNsPlusAwayAtVertex\([^\n]*convention_scale\s*:=\s*(-?1)\)',
                      path.read_text())
    if match is None:
        raise ValueError('The QCMod local-height adapter has no supported fixed convention.')
    return {'sign': int(match[1]), 'status': 'implementation_convention',
            'certificate': evidence(path,
                'Use the fixed conversion in QCModNsPlusAwayAtVertex for the fresh LocalHeights_nsplus.m coefficients after subtraction of the chosen base value. The current run does not select a sign using fitting or control residuals; this records the implementation convention, not a new theoretical sign proof.',
                'QCModNsPlusAwayAtVertex, convention_scale default', reserved_checks_used=False)}


def calibration_record(level):
    """Inspect preserved numerical experiments; never a production prerequisite."""
    path = ROOT / f'reports/local_conventions/N{level}.json'
    # Keep calibration records immutable. A later implementation can use a
    # separately pinned applicability record without relabelling the experiment.
    selector = ROOT / 'reports/local_conventions/active.json'
    if selector.exists():
        reference = workflow.load(selector)['levels'].get(str(level))
        if reference is not None:
            path = workflow.check_file(reference)
    if not path.exists():
        raise ValueError('No archived convention experiment is recorded for this level.')
    record = workflow.load(path)
    if record.get('sign') not in (-1, 1) or record.get('status') not in ('independently_verified', 'experimentally_validated') or record.get('reserved_checks_used') is not False:
        raise ValueError('Invalid graph-to-QCMod convention evidence.')
    for dependency in record['dependencies']: workflow.check_file(dependency)
    for experiment in record.get('experiments', []): workflow.check_file(experiment)
    return {**record, 'certificate': evidence(path, record['claim'], record['location'], reserved_checks_used=False)}


def execution_readiness(level):
    if level not in cm_components.LEVELS:
        return {'status': 'blocked', 'message': 'A verified CM-to-graph adapter is not available for this level.'}
    try:
        cm_components.adapter(level)
    except ValueError as error:
        return {'status': 'blocked', 'message': str(error)}
    try:
        convention = sign_convention(level)
    except (OSError, ValueError) as error:
        return {'status': 'blocked', 'message': str(error)}
    return {'status': 'ready', 'convention_status': convention['status'],
            'message': ''}


def failure_report(campaign, message):
    choices = workflow.load(campaign / 'choices.json')['choices']
    saved = workflow.load(campaign / 'state.json')
    run = campaign / saved.get('stage', 'preflight')
    snap = workflow.snapshot(run) if (run / 'configuration.json').exists() else workflow.phase_snapshot('')
    result = snap.get('result', {})
    stages = []
    memory_results = {}
    phases = workflow.phase_snapshot('')['phases']
    for name in ('preflight', 'calculation'):
        folder = campaign / name
        if (folder / 'configuration.json').exists():
            stage = workflow.snapshot(folder)
            stages.append(stage)
            memory_results[{'preflight': 'Preparation', 'calculation': 'Calculation'}[name]] = stage.get('result', {})
            for total, row in zip(phases, stage['phases']):
                total['cpu_seconds'] += row['cpu_seconds']
    cpu = sum(s.get('result', {}).get('process_cpu_seconds', 0) for s in stages)
    memory = workflow.memory_summary(memory_results)
    log = (run / 'execution/magma.log').read_text(errors='replace') if (run / 'execution/magma.log').exists() else ''
    native = '\n'.join(log.splitlines()[-18:])
    if not log and (run / 'runner.log').exists(): native = (run / 'runner.log').read_text(errors='replace')[-2500:]
    manifest = workflow.read_json_if_present(run / 'manifest.json')
    lines = ['# QCMod incomplete run', '', message, '',
        f"Model {choices['model']}; p={choices['prime']}; working={choices['working']}; series={choices['series']}; requested={choices.get('minimum_digits', 'measured at completion')} digits.",
        f"Direct CPU across preparation and calculation: {cpu} seconds.",
        f"Frozen implementation hash: {manifest.get('implementation_sha256', 'not yet prepared')}.", '',
        '| Phase | Recorded exclusive CPU seconds |', '|---|---:|']
    lines += [f"| {r['name']} | {r['cpu_seconds']:.3f} |" for r in phases]
    lines += ['', *workflow.memory_report_lines(memory)]
    for stage in stages:
        estimate = stage.get('active_estimate')
        if estimate:
            lines += ['', f"Additional OS-measured CPU in the unclosed {estimate['phase']} interval: {estimate['additional_cpu_seconds']:.3f} seconds. This is separate from completed phase totals."]
    lines += ['', 'Open-phase totals are partial. No achieved accuracy or rational-point determination is certified.', '', 'Final native log excerpt:', '', '```', native, '```']
    (campaign / 'report.md').write_text('\n'.join(lines)+'\n')
    critique = ['# Report for the QCMod coding agent', '', 'Incomplete calculation on submitted inputs', '',
        f"{choices['model']}, p={choices['prime']}, working={choices['working']}, series={choices['series']}.",
        f"Implementation: {manifest.get('implementation_sha256')}. Combined preparation/calculation CPU: {cpu}.",
        f"Controller stage: {saved.get('stage')}. Exact failure: {message}", '', native]
    critique += ['', *workflow.memory_report_lines(memory)]
    if saved.get('stage') == 'validation' and not result:
        critique += ['', 'No Magma computation started. This is a controller/preparation integration failure, not an arithmetic or performance result.',
            'The menu must expose the exact execution prerequisite before enabling Submit. Publishing geometric/setup data does not imply a connected complete-QC path.',
            'Remove level-specific execution assumptions using source-pinned factual adapters, then test the submitted point partition through fresh preparation. Use the fixed generic QCMod height conversion; keep final controls out of calibration. No basis optimization or speedup conclusion is justified by this failure.']
    else:
        critique += ['', 'Preserve the exact failing stage and native evidence. Do not silently change the prime, model, precision, frozen training or control points.',
            'Reproduce an arithmetic failure on matched fresh inputs before attributing it to an optimization. Use the fixed source-defined local-height conversion; no new per-level experiment is required and no fitting/control residual may select the sign. Inspect the recorded exclusive timings before proposing a bottleneck remedy.']
    (campaign / 'coding_agent_report.md').write_text('\n'.join(critique)+'\n')
    return native


def check_stop(campaign):
    request = campaign / 'STOP_REQUEST'
    if request.exists():
        raise ValueError(request.read_text().strip() or 'Run stopped by researcher.')


def native_failure(run, fallback):
    """Keep launcher errors distinct from failed geometric/arithmetic checks."""
    for name in ('execution/magma.log', 'runner.log'):
        path = run / name
        if not path.exists():
            continue
        lines = path.read_text(errors='replace').splitlines()
        errors = [line.strip() for line in lines if not line.startswith('EFR_BALANCE fallback=')
                  and re.search(r'Runtime error|User error|Assertion failed|^[A-Za-z]+Error:', line)]
        if errors:
            return fallback + ' ' + errors[-1]
    return fallback


def run_calculation(campaign, cfg, config_path=None):
    """Start a fresh main stage after successful, checked preparation."""
    check_stop(campaign)
    path = config_path or campaign / 'configuration.qc.json'
    workflow.save(path, cfg)
    # The certification mode performs the complete fresh chart calculation.
    # No saved arithmetic objects or checkpoints enter this new process.
    run = workflow.prepare(path, campaign / 'calculation', 'pilot')
    state(campaign, 'running', 'QCMod running with the submitted choices.', 'calculation')
    check_stop(campaign)
    code = workflow.launch(run, 'pilot')
    check_stop(campaign)
    report = workflow.load(run / 'report.json')
    alert = record_control_alert(campaign)
    passed = code == 0 and not alert and report['precision']['target_met'] and report['validation']['passed']
    state(campaign, 'finished' if passed else 'incomplete',
          (('Calculation complete. ' + report['determination']['headline']) if report.get('determination', {}).get('status') == 'provable'
           else 'Calculation complete; chart coverage and remaining proof gaps are shown below.') if passed else (alert['title'] + ': ' + alert['message'] if alert else native_failure(run, 'Calculation incomplete; evidence is preserved.')), 'calculation')
    return 0 if passed else 1


def worker(campaign):
    # Only duplicate controllers for this run conflict. Unrelated Magma work
    # and other isolated submissions do not own or block this campaign.
    with (campaign / 'controller.lock').open('a') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            return 0
        done = threading.Event()
        watcher = threading.Thread(target=monitor_pages, args=(done, campaign), daemon=True)
        watcher.start()
        try:
            check_stop(campaign)
            choices = workflow.load(campaign / 'choices.json')['choices']
            state(campaign, 'running', 'Validating the submitted geometry and frozen point partition.', 'validation')
            cfg = configuration(campaign, choices)
            path = campaign / 'configuration.preflight.json'; workflow.save(path, cfg)
            preflight = workflow.prepare(path, campaign / 'preflight', 'preflight')
            state(campaign, 'running', 'Fresh geometry, local-height graph and exact correspondence checks.', 'preflight')
            check_stop(campaign)
            code = workflow.launch(preflight, 'preflight')
            check_stop(campaign)
            if code: raise ValueError(native_failure(preflight, 'Preparation stopped:'))
            certify_local(campaign, cfg, preflight)
            check_stop(campaign)
            if cfg['budgets'].get('cpu_only'):
                used = workflow.load(preflight / 'execution/result.json')['process_cpu_seconds']
                cfg['budgets']['cpu_seconds'] -= used
                if cfg['budgets']['cpu_seconds'] <= 0: raise ValueError('The submitted CPU budget was consumed during preparation.')
            return run_calculation(campaign, cfg)
        except Exception as error:
            state(campaign, 'incomplete', str(error))
            (campaign / 'failure.txt').write_text(str(error) + '\n')
            failure_report(campaign, str(error))
            return 1
        finally:
            done.set()
            watcher.join()


def dispatch(record, identifier=None):
    identifier = identifier or __import__('uuid').uuid4().hex
    campaign = campaign_path(identifier)
    CAMPAIGNS.mkdir(parents=True, exist_ok=True)
    if campaign.exists():
        if workflow.load(campaign / 'choices.json')['choices'] != record['choices']:
            raise ValueError('Submission identifier already belongs to different choices.')
        return identifier
    campaign.mkdir()
    workflow.save(campaign / 'choices.json', record)
    workflow.save(campaign / 'viewers.json', {'started_at': time.time(), 'pages': {}})
    state(campaign, 'queued', 'Starting fresh validation and QCMod.', 'validation')
    with (campaign / 'controller.log').open('w') as log:
        child = subprocess.Popen([sys.executable, str(ROOT / 'web_run.py'), '--campaign', str(campaign)],
                                 stdout=log, stderr=subprocess.STDOUT, start_new_session=True)
    workflow.save(campaign / 'dispatch.json', {'controller_pid': child.pid, 'created_at': workflow.stamp()})
    return identifier


def disk_results(report, config, recovered_points, horizontal_rows=(), scales=()):
    """Build the result picture solely from this run's coverage and common roots.

    No root row is not a certificate of emptiness. Point identities are resolved
    through QCMod's actual rational-point list, and roles through actual fit rows.
    """
    records = {tuple(str(Fraction(x)) for x in p['coordinates']): p for p in config['points']['records']}
    fitted = {tuple(pair) for value in report.get('fitting', {}).get('actual_training_point_coordinates', [])
              if (pair := workflow.rational_point_coordinates(value)) is not None}
    controls = set(config['points']['reserved'])
    roots = result_data.indexed_roots(report.get('roots_native_text'))
    targets = result_data.local_height_targets(report, config, horizontal_rows,
                    report.get('correspondence_scales', scales), monic=True)
    by_disk = {}
    for row in report.get('common_roots', []):
        by_disk.setdefault(row['disk_id'], []).append(row)
    order = {'good_affine': 0, 'finite_bad': 1, 'infinity': 2}
    disks = sorted(report['coverage']['disks'], key=lambda d: order.get(d['kind'], 3))
    result = []
    for number, disk in enumerate(disks, 1):
        item = {**disk, 'number': number, 'zeroes': [], 'state': 'uncomputed'}
        if disk['kind'] != 'good_affine':
            result.append(item)
            continue
        rows = by_disk.get(disk['disk_id'], [])
        certified = lambda row: str(row.get('certified_precision', '0')).isdigit() and int(row['certified_precision']) > 0
        if len(rows) == 1 and rows[0]['status'] == 'certified_empty' and certified(rows[0]):
            item['state'] = 'empty'
        elif rows:
            item['state'] = 'roots' if all(row['status'] == 'isolated' and certified(row) for row in rows) else 'unresolved'
        for row in rows:
            if row['status'] != 'isolated':
                continue
            zero = {'native': row['point'], 'precision': row['certified_precision'],
                    'multiple': row.get('multiple') == 'true', 'target_indices': row.get('target_indices'), 'role': None}
            zero['parameter'] = result_data.root_parameter(row['point'], disk, roots)
            zero['height_targets'] = [targets.get(index, {'index': index, 'coefficients': None})
                                     for index in result_data.target_indices(row.get('target_indices'))]
            blind = config['points'].get('control_policy') == 'blind_root_recovery'
            if blind:
                target = result_data.recovered_height_target(row, report.get('marginal_local_height_targets', []),
                                                            report.get('fitting', {}).get('selected_prefix'))
                zero['height_targets'] = [target] if target else []
                zero['target_ambiguity'] = target is None
                if target is None:
                    zero['warning'] = 'Local height values are not uniquely resolved at this precision.'
            index = int(row['known_point']) if str(row.get('known_point')).isdigit() else 0
            coordinates = recovered_points[index - 1] if 0 < index <= len(recovered_points) else None
            if blind:
                # This is the FIRST use of a control's identity: match its exact
                # coordinates against a root computed without that point.
                matches = [point['coordinates'] for point in config['points']['records']
                           if (digits := result_data.agreement_precision(row['point'], point['coordinates'],
                               config['prime'], row['certified_precision'])) is not None
                           and digits >= int(row['certified_precision'])]
                coordinates = matches[0] if len(matches) == 1 else None
            if coordinates is not None:
                zero['coordinates'] = coordinates
                zero['agreement_precision'] = result_data.agreement_precision(row['point'], coordinates,
                                                        config['prime'], row['certified_precision']) if config.get('prime') else None
                zero['role'] = 'Tautological' if tuple(coordinates) in fitted else None
                record = records.get(tuple(coordinates))
                if record:
                    zero['id'] = record['id']
                    suffix = re.search(r'-P(\d+)$', record['id'])
                    zero['number'] = record.get('number') or (int(suffix[1]) if suffix else None)
                    if record['id'] in controls:
                        zero['role'] = 'Control'
                    elif record['id'] == config['points'].get('base'):
                        zero['role'] = 'Base'
            elif index:
                zero['warning'] = 'Global point identity unavailable'
                item['state'] = 'unresolved'
            item['zeroes'].append(zero)
        item['zeroes'].sort(key=lambda zero: zero.get('number') or float('inf'))
        result.append(item)
    return result


def live_timing_snapshot(run):
    """Read fresh samples even when an older controller still saves every two seconds.

    Keep only phase events and recent progress, reading new log bytes each time.
    This display reader never changes the running calculation or its saved evidence.
    """
    with _live_timing_lock:
        offset, live = _live_timing_logs.get(run, (0, workflow.LivePhaseLog()))
        log = run / 'execution/magma.log'
        if log.exists():
            with log.open() as reader:
                if log.stat().st_size < offset:
                    offset, live = 0, workflow.LivePhaseLog()
                reader.seek(offset)
                live.append(reader.read())
                offset = reader.tell()
        _live_timing_logs[run] = offset, live
        return workflow.snapshot(run, live.text())


def snapshot(identifier):
    campaign = campaign_path(identifier)
    saved = workflow.load(campaign / 'state.json')
    choices = workflow.load(campaign / 'choices.json')['choices']
    snapshots = []
    for stage in ('preflight', 'calculation'):
        run = campaign / stage
        if (run / 'configuration.json').exists():
            if saved['status'] in ACTIVE_STATUSES and stage == saved.get('stage'):
                current = live_timing_snapshot(run)
            else:
                current = workflow.read_json_if_present(run / 'dashboard.json') or workflow.snapshot(run)
                with _live_timing_lock:
                    _live_timing_logs.pop(run, None)
            snapshots.append((stage, current))
    current = snapshots[-1][1] if snapshots else workflow.phase_snapshot('')
    phases = [{**r, 'cpu_seconds': sum(next(x['cpu_seconds'] for x in s['phases'] if x['id'] == r['id']) for _, s in snapshots),
                   'wall_seconds': sum(next(x['wall_seconds'] for x in s['phases'] if x['id'] == r['id']) for _, s in snapshots)} for r in current['phases']]
    result = {**current, 'phases': phases, 'run': f"X_ns+({choices['level']}), p={choices['prime']}",
              'status': saved['status'], 'generation': f"{saved.get('stage')}:{current.get('generation',0)}",
              'updated_at': saved['updated_at'] if saved['status'] in ('finished','incomplete') else current.get('updated_at',saved['updated_at']),
              'message': saved['message'], 'description': current.get('description',[]) or [saved['message']],
              'report_links': [], 'settings': {'model': choices['model'], 'model_url': f"/model?run={identifier}", 'working': choices['working'], 'series': choices['series'], 'target': choices.get('minimum_digits'), 'level':choices['level'], 'prime':choices['prime']}}
    result['control_alert'] = workflow.read_json_if_present(campaign / 'control_alert.json') or None
    # Complementary-chart linkage (temporary feature, 23 Oct 2026): ids only, no arithmetic.
    result['choices'] = {k: choices.get(k) for k in ('level','model','prime','base','controls','rank','working','series','splitting','budget','cpu_hours')}
    result['links'] = {'complement_of': choices.get('complement_of'),
                       'complemented_by': workflow.read_json_if_present(campaign / 'complemented_by.json').get('runs', [])}
    preparation = workflow.read_json_if_present(campaign / 'preflight/preflight_result.json')
    if preparation.get('execution', {}).get('passed'):
        rows = preparation.get('coverage', [])
        result['preparation'] = {
            'cpu_seconds': preparation['execution']['process_cpu_seconds'],
            'wall_seconds': preparation['execution']['utc_elapsed_seconds'],
            'coverage': {kind: sum(row['kind'] == kind for row in rows)
                         for kind in ('good_affine', 'finite_bad', 'infinity')},
            'minimal_polynomial_degree': preparation.get('minimal_polynomial_degree'),
            'pairing_dimension': preparation.get('pairing_dimension'),
            'height_vectors': len({row['correspondence'] for row in preparation.get('horizontal_heights', [])}),
        }
    if snapshots:
        frozen = workflow.load(campaign / snapshots[-1][0] / 'configuration.json')
        result['settings']['model'] = Path(frozen['model']['path']).name
        result['settings']['correspondences'] = current.get('correspondences', [])
        used = result_data.read_correspondence_usage(campaign / snapshots[-1][0] / 'execution/magma.log')
        result['settings']['correspondences'] = [c for c in result['settings']['correspondences'] if c['index'] <= used]
        for stage, _ in snapshots:
            polynomial = result_data.read_minimal_polynomial(campaign / stage / 'execution/magma.log')
            if polynomial:
                result['settings']['minimal_polynomial'] = polynomial
    report = workflow.read_json_if_present(campaign / 'calculation/report.json')
    if report:
        config = workflow.load(campaign / 'calculation/configuration.json')
        # Historical reports predate the structured point-order field. Read their
        # preserved native log for display only; never promote it to a run input.
        log = campaign / 'calculation/execution/magma.log'
        recovered = report.get('known_root_points')
        native = log.read_text(errors='replace') if log.exists() and (recovered is None or 'correspondence_scales' not in report) else ''
        if recovered is None:
            recovered = workflow.known_root_points(native)
        result['settings']['model'] = Path(config['model']['path']).name
        result['settings']['correspondences'] = report.get('correspondences') or result_data.correspondence_polynomials(native)
        # A separately audited display reconstruction can supply missing old
        # coefficients. It never enters preparation or computation inputs.
        display = workflow.read_json_if_present(campaign / 'display_correspondences.json')
        if not result['settings']['correspondences'] and display:
            if display.get('campaign') != identifier or display.get('purpose') != 'display_only':
                raise ValueError('Correspondence display evidence belongs to another run')
            for dependency in display['dependencies']:
                workflow.check_file(dependency)
            result['settings']['correspondences'] = display['correspondences']
        selected = report.get('fitting', {}).get('selected_prefix')
        if selected is not None:
            result['settings']['correspondences'] = [c for c in result['settings']['correspondences'] if c['index'] <= selected]
        result['conclusion'] = {'coverage': report['coverage']['counts'], 'precision': report['precision'], 'validation': report['validation'], 'gaps': report['gaps'],
                                'disks': disk_results(report, config, recovered,
                                    workflow.read_table(campaign / 'calculation/execution/horizontal_heights.tsv'),
                                    result_data.correspondence_scales(native)),
                                'determination': report.get('determination'), 'candidate_output': report['candidate_output'], 'assumptions': report['conditional_assumptions'], 'working_precision': report['precision'].get('working',choices['working']), 'digits_lost': report['precision'].get('digits_lost',max(0,choices['working']-report['precision']['root_guarantee']) if report['precision']['root_guarantee'] is not None else None)}
        if result['conclusion']['disks']:
            try:
                result['conclusion']['disks'] = add_known_points(result['conclusion']['disks'], point_display(campaign, config), config)
            except ValueError as error:
                # A retired catalogue entry can predate the frozen point picture.
                # Preserve its native results; never rebuild arithmetic from a
                # different/current model to obtain cosmetic point placements.
                result['conclusion']['point_display_note'] = (
                    'Known-point placement on omitted disks is unavailable in this record: ' + str(error))
        conclusion = result['conclusion']
        # Presentation reads the completed run only. Missing graph metadata
        # never changes its inputs, results or launch/readiness decisions.
        try:
            conclusion['local_height_graph'] = result_sections.local_height_graph(
                config, report, workflow.read_table(campaign / 'calculation/execution/horizontal_heights.tsv'),
                report.get('correspondence_scales', result_data.correspondence_scales(native)),
                result_sections.frozen_cm_points(campaign / 'calculation', config))
        except (ValueError, KeyError, StopIteration) as error:
            conclusion['local_height_graph'] = {'status': 'unavailable', 'reason': str(error) if isinstance(error, ValueError)
                else 'This record does not contain the component metadata needed to display its graph.'}
        for number, zero in enumerate((z for d in conclusion['disks'] for z in d['zeroes']), 1):
            zero['display_number'] = number
        conclusion['point_summary'] = result_sections.rational_point_summary(conclusion['disks'], report['validation'])
        result['report_links'] = [{'title': title, 'url': f'/report?run={identifier}&file={name}'} for title,name in
                                  [('Full result report','report.md'),('Report for coding agent','coding_agent_report.md'),('Calculation log','execution/magma.log')]]
    if saved['status'] == 'incomplete':
        logpath = campaign / saved.get('stage','preflight') / 'execution/magma.log'
        log = logpath.read_text(errors='replace') if logpath.exists() else ''
        result['description'] = [saved['message']] + log.splitlines()[-18:]
        result['report_links'] = [{'title':title,'url':f'/report?run={identifier}&file={name}'} for title,name in [('Failure report','report.md'),('Report for coding agent','coding_agent_report.md'),('Calculation log',saved.get('stage','preflight')+'/execution/magma.log')]]
    return result


def stop(identifier, reason='Run stopped by researcher.'):
    campaign = campaign_path(identifier)
    if workflow.load(campaign / 'state.json')['status'] not in ACTIVE_STATUSES:
        return
    if not (campaign / 'STOP_REQUEST').exists():
        (campaign / 'STOP_REQUEST').write_text(reason + '\n')
    message = (campaign / 'STOP_REQUEST').read_text()
    for stage in ('preflight','calculation'):
        execution = campaign / stage / 'execution'
        if execution.exists() and not (execution / 'STOP_REQUEST').exists():
            (execution / 'STOP_REQUEST').write_text(message)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--campaign', required=True, type=Path)
    raise SystemExit(worker(parser.parse_args().campaign))
