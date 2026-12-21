"""Read display evidence from a run; no arithmetic inputs or checkpoints reused."""
from fractions import Fraction
import json
import csv
import io
import re

_minimal_polynomial_logs = {}
_correspondence_usage_logs = {}


def read_root_table(path):
    """Read the native TSV, joining only its explicitly nested target field."""
    lines = path.read_text().splitlines()
    if not lines:
        return []
    header = lines[0].split('\t')
    if header[-1] != 'recovered_target_indices':
        return list(csv.DictReader(io.StringIO('\n'.join(lines)), delimiter='\t'))
    records, pending = [], None
    def unfinished(fields):
        record = dict(zip(header, fields))
        control = header[0] == 'control_index'
        record['status'] = 'UNFINISHED' if control else 'unresolved'
        record['precision' if control else 'certified_precision'] = '0'
        record['recovered_target_indices'] = '[]'
        return record
    for line in lines[1:]:
        if pending is not None:
            if '\t' in line:
                records.append(unfinished(pending))
                pending = None
                fields = line.split('\t')
            else:
                pending[-1] += line.strip()
                fields = pending
        else:
            fields = line.split('\t')
        if len(fields) == len(header) and fields[-1].lstrip().startswith('['):
            try:
                json.loads(fields[-1])
            except ValueError:
                pending = fields
                continue
        records.append(dict(zip(header, fields)))
        pending = None
    if pending is not None:
        records.append(unfinished(pending))
    return records


def read_correspondence_usage(path):
    """Track the actual Hodge/height prefix, rather than the generated family."""
    if not path.exists():
        return 0
    key, size = str(path), path.stat().st_size
    state = _correspondence_usage_logs.setdefault(key, {'offset': 0, 'tail': '', 'used': 0})
    if size < state['offset']:
        state.update(offset=0, tail='', used=0)
    with path.open(errors='replace') as stream:
        stream.seek(state['offset'])
        text = state['tail'] + stream.read()
        state['offset'] = stream.tell()
    complete, _, state['tail'] = text.rpartition('\n')
    indices = [int(value) for value in re.findall(r'Computing Hodge filtration for correspondence (\d+)\.', complete)]
    prefixes = [int(value) for value in re.findall(r'QCI_SELECTED_PREFIX\s+(\d+)\s+dimension', complete)]
    state['used'] = prefixes[-1] if prefixes else max([state['used']] + indices)
    return state['used']


def minimal_polynomial(log):
    """Read the exact monic polynomial printed by the fresh Hecke calculation."""
    matches = re.findall(r'QCI_FRESH_FAMILY\s+(\d+)\s+minimal polynomial\s+(.+?)\s+kernel dimension\s+\d+', log, re.S)
    if not matches:
        return None
    degree, expression = matches[-1]
    degree = int(degree)
    expression = re.sub(r'\s+', '', expression)
    term = re.compile(r'([+-]?)(?:(\d+(?:/[1-9]\d*)?)\*)?x(?:\^(\d+))?|([+-]?\d+(?:/[1-9]\d*)?)')
    coefficients, position = [Fraction(0)] * (degree + 1), 0
    while position < len(expression):
        match = term.match(expression, position)
        if not match or (position and expression[position] not in '+-'):
            return None
        if match[4] is not None:
            power, value = 0, Fraction(match[4])
        else:
            power = int(match[3] or 1)
            value = Fraction(match[2] or 1) * (-1 if match[1] == '-' else 1)
        if power > degree:
            return None
        coefficients[power] += value
        position = match.end()
    if degree < 1 or coefficients[-1] != 1:
        return None
    return {'coefficients': [str(value) for value in coefficients]}


def read_minimal_polynomial(path):
    """Read appended bytes until the polynomial is complete, then keep the result.

    Run directories are fresh and their native output is never reused as input.
    This display reader does not rescan a growing log on every dashboard poll.
    """
    if not path.exists():
        return None
    key, size = str(path), path.stat().st_size
    state = _minimal_polynomial_logs.setdefault(key, {'offset': 0, 'tail': '', 'result': None})
    if size < state['offset']:
        state.update(offset=0, tail='', result=None)
    if state['result'] is not None:
        return state['result']
    with path.open(errors='replace') as stream:
        stream.seek(state['offset'])
        text = state['tail'] + stream.read()
        state['offset'] = stream.tell()
    state['result'] = minimal_polynomial(text)
    start = text.find('QCI_FRESH_FAMILY ')
    state['tail'] = '' if state['result'] else text[start:] if start >= 0 else text.rsplit('\n', 1)[-1]
    return state['result']


def indexed_roots(text):
    """Indexed single-function roots, used only to annotate surviving common roots.

    LOCAL_PARAMETER in QCMod_zeroes_v2 is u=t/p, not the uniformizer t.
    """
    result = []
    correspondence = residue = target_index = None
    for line in (text or '').splitlines():
        fields = line.split('\t')
        if fields[0] == 'CORRESPONDENCE':
            correspondence = int(fields[1])
        elif fields[0] == 'DISK':
            residue = [x.strip() for x in fields[3].strip('[] ').split(',')]
        elif fields[0] == 'TARGET':
            target_index = int(fields[3]) if len(fields) > 3 and fields[2] == 'TARGET_INDEX' else None
        elif fields[0] == 'ZERO' and len(fields) == 8 and fields[2] == 'LOCAL_PARAMETER':
            result.append({'correspondence': correspondence, 'residue': residue,
                           'target_index': target_index, 'parameter': fields[3], 'point': fields[7]})
    return result


def root_parameter(point, disk, roots):
    # The common-root writer preserves its anchor's point exactly. Require that
    # identity and the audited residue, rather than adding individual-function roots.
    compact = lambda value: re.sub(r'\s+', '', value)
    matches = [r for r in roots if r['residue'] == [disk.get('x'), disk.get('y')]
               and compact(r['point']) == compact(point)]
    if not matches:
        return None
    anchor = min(r['correspondence'] for r in matches)
    parameters = {r['parameter'] for r in matches if r['correspondence'] == anchor}
    return next(iter(parameters)) if len(parameters) == 1 else None


def padic_number(text, prime):
    """Read native rational centres with O(p^n), without evaluating source text."""
    match = re.fullmatch(r'\s*(?:(.*?)\s*\+\s*)?O\((\d+)\^([+-]?\d+)\)\s*', text)
    if not match or int(match[2]) != prime:
        return None
    centre = match[1] or '0'
    term = re.compile(r'([+-]?)\s*(\d+(?:/\d+)?)(?:\s*\*\s*(\d+)(?:\^([+-]?\d+))?)?')
    value, position = Fraction(0), 0
    while position < len(centre):
        part = term.match(centre, position)
        if not part or (position and not part[1]):
            return None
        coefficient = Fraction(part[2]) * (-1 if part[1] == '-' else 1)
        if part[3]:
            if int(part[3]) != prime:
                return None
            coefficient *= Fraction(prime) ** int(part[4] or 1)
        value += coefficient
        position = part.end()
        while position < len(centre) and centre[position].isspace():
            position += 1
    return value, int(match[3])


def agreement_precision(point, coordinates, prime, guarantee):
    """Conservative agreement of the actual common root with an exact global point."""
    def valuation(value):
        if not value:
            return float('inf')
        numerator, denominator = abs(value.numerator), value.denominator
        answer = 0
        while numerator % prime == 0:
            numerator //= prime
            answer += 1
        while denominator % prime == 0:
            denominator //= prime
            answer -= 1
        return answer
    parts = point.strip().strip('[]').split(',')
    if len(parts) != 2 or not str(guarantee).isdigit() or int(guarantee) <= 0:
        return None
    digits = int(guarantee)
    for value, rational in zip(parts, coordinates):
        parsed = padic_number(value.strip(), prime)
        if parsed is None:
            return None
        digits = min(digits, parsed[1], valuation(parsed[0] - Fraction(rational)))
    return digits if digits > 0 else None


def correspondence_scales(log):
    lists = re.findall(r'EFR7_CORRESPONDENCE_SCALES\s*\[([\d,\s]+)\]', log)
    return [int(x.strip()) for x in lists[-1].split(',')] if lists else []


def correspondence_polynomials(log):
    """Exact input polynomials emitted by this run, in ascending coefficient order.

    Keep QCMod's integral scaling explicit. Do not derive a family from a
    minimal polynomial, model name or previous arithmetic run.
    """
    records = {}
    for match in re.finditer(r'QCI_CORRESPONDENCE_POLYNOMIAL\s+(\d+)\s+coefficients\s*\[([^\]]+)\]', log):
        values = [value.strip() for value in match[2].split(',')]
        if all(re.fullmatch(r'[+-]?\d+(?:/[1-9]\d*)?', value) for value in values):
            records[int(match[1])] = [str(Fraction(value)) for value in values]
    scales = correspondence_scales(log)
    return [{'index': index, 'coefficients': values,
             'scale': scales[index - 1] if index <= len(scales) else None}
            for index, values in sorted(records.items())]


def local_height_targets(report, config, horizontal_rows=(), scales=(), *, monic=False):
    """Exact joint targets, with a choice of monic or internal normalization.

    New drivers export normalized coefficients. Older results can be displayed
    from their own fresh graph, frozen base component/sign and recorded scales.
    Missing evidence remains missing, including when a filename suggests zero.
    Monic display uses the exact coefficients before denominator clearing;
    internal functions/targets carry the same recorded scale, so their roots
    and the certified point locations are unchanged by this normalization.
    """
    count = report.get('fitting', {}).get('selected_prefix')
    if not count or len(scales) < count:
        return {}
    rows = report.get('local_height_targets')
    if rows is None:
        base = next((p for p in config['points']['records'] if p['id'] == config['points']['base']), None)
        sign = config.get('local_heights', {}).get('sign')
        if not base or 'component' not in base or sign not in (-1, 1):
            return {}
        base_index = str(base['component']['vector_index'])
        potentials = {(r['correspondence'], r['vector_index']): Fraction(r['exact_geometric_coefficient']) for r in horizontal_rows}
        rows = []
        for row in horizontal_rows:
            baseline = potentials.get((row['correspondence'], base_index))
            if baseline is None:
                return {}
            component = row['component_id']
            rows.append({'target_index': component[2:], 'component_id': component, 'correspondence': row['correspondence'],
                         'exact_normalized_coefficient': str(sign * (Fraction(row['exact_geometric_coefficient']) - baseline))})
    grouped = {}
    for row in rows:
        correspondence = int(row['correspondence'])
        if correspondence <= count:
            item = grouped.setdefault(int(row['target_index']), {'component_id': row['component_id'], 'values': {}})
            scale = 1 if monic else scales[correspondence - 1]
            item['values'][correspondence] = str(Fraction(row['exact_normalized_coefficient']) * scale)
    return {index: {'index': index, 'component_id': item['component_id'],
                    'coefficients': [item['values'][c] for c in range(1, count + 1)]}
            for index, item in grouped.items() if len(item['values']) == count}


def target_indices(text):
    match = re.fullmatch(r'\s*\[\s*([\d,\s]*)\]\s*', text or '')
    return [int(x.strip()) for x in match[1].split(',') if x.strip()] if match else []


def recovered_height_target(row, marginal_rows, count):
    """Read targets attached to the computed common root, never a CM label."""
    try:
        indices = json.loads(row.get('recovered_target_indices') or 'null')
    except (TypeError, ValueError):
        return None
    if not isinstance(indices, list) or len(indices) != count:
        return None
    values = {(int(r['correspondence']), int(r['target_index'])):
              str(Fraction(r['exact_normalized_coefficient'])) for r in marginal_rows}
    coefficients = []
    for c, choices in enumerate(indices, 1):
        if not isinstance(choices, list) or len(choices) != 1 or type(choices[0]) is not int:
            return None
        value = values.get((c, choices[0]))
        if value is None:
            return None
        coefficients.append(value)
    return {'coefficients': coefficients, 'recovered': True}
