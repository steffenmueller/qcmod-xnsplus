"""Read native validation evidence; never use it to select a fit or convention."""
import csv
import re
from fractions import Fraction


def coordinates(value):
    try:
        return tuple(str(Fraction(v.strip())) for v in value.strip(' []').split(','))
    except (ValueError, ZeroDivisionError):
        return None


def failed_check(execution, config):
    """Report the first failed validation as soon as its native line is flushed.

    Height checks print before their TSV is committed. The observation file
    has the same row order and supplies the missing point identity on failure.
    A precision failure is distinguished from a measured nonzero residual.
    """
    path = execution / 'magma.log'
    if not path.exists():
        return None
    with path.open('rb') as stream:
        stream.seek(max(0, path.stat().st_size - 262144))
        text = stream.read().decode(errors='replace')
    # A writer may be midway through a status word. Never mistake a partial
    # passing line for a failed check while polling a live log.
    text = text.rsplit('\n', 1)[0] + '\n' if '\n' in text else ''
    records = {tuple(str(Fraction(v)) for v in p['coordinates']): p
               for p in config['points']['records']}
    reserved = set(config['points']['reserved'])
    for match in re.finditer(r'QC_CONTROL_ROOT_CHECK control=(\d+) status=(\w+) precision=(\d+) point=([^\n]+)', text):
        index, status, digits, point = match.groups()
        if status == 'RECOVERED' and int(digits) > 0:
            continue
        record = records.get(coordinates(point))
        label = 'P_' + str(record.get('number', record['id'])) if record else 'Control ' + index
        missing = status == 'MISSING'
        title = 'CONTROL POINT NOT RECOVERED' if missing else 'CONTROL RECOVERY NOT CERTIFIED'
        return {'severity': 'critical', 'title': title,
                'message': f'{label}: {status.lower()} after the all-target common-root search at {digits} p-adic digits. '
                           'The run has been stopped; no control height was supplied and the fit has not been changed.',
                'point_id': record['id'] if record else None, 'correspondence': None,
                'precision': int(digits), 'residual_valuation': None, 'control': True,
                'nonvanishing': missing, 'row': None, 'phase': 'common_root_recovery',
                'coordinates': coordinates(point), 'native_log': str(path), 'native_evidence': match.group(0)}
    events = []
    pattern = r'QC_WHOLE_POINT_DISK_CHECK corr=(\d+) point=(.*?) precision=(\d+) residual_valuation=(\S+)'
    for match in re.finditer(pattern, text):
        corr, point, digits, valuation = match.groups()
        n = int(digits)
        if n < 1 or (valuation != 'Infinity' and Fraction(valuation) < n):
            events.append((match.start(), int(corr), coordinates(point), n, valuation, n >= 1,
                           None, 'disk_functions', match.group(0)))
    pattern = r'HEIGHT_PAIRING_CHECK row=(\d+) corr=(\d+) fitted=(true|false) precision=(-?\d+) residual_valuation=(\S+) status=(\S+)'
    for match in re.finditer(pattern, text):
        row, corr, fitted, digits, valuation, status = match.groups()
        if status == 'AGREES_AT_WORKING_PRECISION' and int(digits) >= 1:
            continue
        # Read only published observations; failure logs occur after collection.
        prefix = 'qc' if 'QCI_SELECTED_PREFIX' in text[:match.start()] or (execution / 'qc_away_height_observations.tsv').exists() else 'prepare'
        observations = execution / (prefix + '_away_height_observations.tsv')
        point = None
        if observations.exists():
            with observations.open() as stream:
                rows = list(csv.reader(stream, delimiter='\t'))
            if int(row) <= len(rows):
                point = tuple(str(Fraction(v)) for v in rows[int(row)-1][1:3])
        events.append((match.start(), int(corr), point, int(digits), valuation, status == 'INCONSISTENT',
                       int(row), prefix + '_height_fit', match.group(0)))
    if not events:
        return None
    _, corr, point, digits, valuation, nonzero, row, phase, raw = min(events)
    record = records.get(point)
    control = record is not None and record['id'] in reserved
    title = ('CONTROL POINT DOES NOT VANISH' if nonzero else 'CONTROL CHECK NOT CERTIFIED') if control else 'HEIGHT VALIDATION FAILED'
    label = 'P_' + str(record.get('number', record['id'])) if record else str(point or 'unidentified point')
    detail = (f'{label}, correspondence {corr}: residual valuation {valuation}, checked precision {digits}. '
              'The run is invalid and has been stopped. ' +
              ('This control remains excluded from fitting.' if control else 'The frozen fit has not been changed.'))
    return {'severity': 'critical', 'title': title, 'message': detail,
            'point_id': record['id'] if record else None, 'correspondence': corr,
            'precision': digits, 'residual_valuation': valuation, 'control': control,
            'nonvanishing': nonzero, 'row': row, 'phase': phase,
            'coordinates': point, 'native_log': str(path), 'native_evidence': raw}
