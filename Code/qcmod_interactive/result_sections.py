"""Read-only presentation of a completed run's graph and joint height targets.

This module never supplies arithmetic inputs. Graph geometry follows
the subsection on semistable models of X_ns^+(N) in Balakrishnan-Mueller-Vonk,
"Local heights on non-split Cartan modular curves"; potentials and component order come from
the recorded run. In particular a residue disk at p is NOT an N-component.
"""
import hashlib
import re
from fractions import Fraction

import result_data


def frozen_cm_points(run, config):
    """Read the run's geometric CM table, including points on omitted charts."""
    reference = next((r for r in config.get('geometric_inputs', [])
                      if r.get('destination') == 'CM_points.txt'), None)
    if reference is None:
        return {}
    path = run / 'source/inputs/CM_points.txt'
    if not path.exists() or hashlib.sha256(path.read_bytes()).hexdigest() != reference['sha256']:
        raise ValueError('The frozen CM table is missing or has changed.')
    text = re.sub(r'//[^\n]*', '', path.read_text())
    level = config['curve']['level']
    if not re.search(rf'CurveCMLevel\s*:=\s*{level}\s*;', text):
        raise ValueError('The frozen CM table has another level.')
    rows = re.findall(r'<\s*"([^"\n]+)"\s*,\s*(-?\d+)\s*,\s*(-?\d+)\s*,\s*<\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*>\s*>', text)
    result = {}
    for name, discriminant, j, n, reduction, weight in rows:
        key = (int(n), int(reduction), int(weight))
        if key[0] != level or int(j) % level != key[1] or name in result:
            raise ValueError('Inconsistent frozen CM keys.')
        result[name] = {'horizontal_key': key, 'cm_discriminant': int(discriminant)}
    if not result:
        raise ValueError('No readable geometric CM keys in the frozen table.')
    return result


def local_height_graph(config, report, horizontal_rows, scales, cm_points=None):
    """Schematic metric graph, with exact signed, base-shifted monic targets.

    Current adapters cover prime levels 13..29, with rational supersingular j.
    No inference by weight alone: repeated weights at N=29 must keep the run's
    actual CM-to-Brandt assignment. An absent mapping is not a zero height.
    """
    level = config['curve']['level']
    if level not in (13, 17, 19, 23, 29):
        raise ValueError('Graph display is not yet available for this level.')
    targets = result_data.local_height_targets(report, config, horizontal_rows, scales, monic=True)
    ids = sorted({r['component_id'] for r in horizontal_rows}, key=lambda s: int(s[2:]))
    if not ids or set(ids) != {t['component_id'] for t in targets.values()}:
        raise ValueError('Complete recorded component heights are unavailable.')
    point_metadata = {name: dict(point) for name, point in (cm_points or {}).items()}
    keys = {name: tuple(point['horizontal_key']) for name, point in point_metadata.items()}
    mapping = {}
    ordinary_count = 2 if level % 4 == 1 else 1
    if (ids != [f'C_{i}' for i in range(1, len(ids) + 1)]
            or any(int(r['vector_index']) != ordinary_count + int(r['component_id'][2:]) for r in horizontal_rows)):
        raise ValueError('Recorded graph indices are inconsistent.')
    for point in config['points']['records']:
        if 'horizontal_key' not in point:
            # Blind-control arithmetic records deliberately omit CM metadata.
            # Its factual label is read only from the display-only frozen table.
            point_metadata.setdefault(point['id'], {}).update(point)
            continue
        key = tuple(point['horizontal_key'])
        if point['id'] in keys and keys[point['id']] != key:
            raise ValueError('Frozen point and CM keys disagree.')
        keys[point['id']] = key
        point_metadata.setdefault(point['id'], {}).update(point)
        component = point.get('component')
        if not component:
            continue
        name = component['id']
        if name not in ids or component['vector_index'] != ordinary_count + int(name[2:]):
            raise ValueError('Recorded component order is inconsistent.')
        if name in mapping and mapping[name] != key:
            raise ValueError('Two intrinsic keys claim the same component.')
        mapping[name] = key
    distinct = set(keys.values())
    # These are certified geometric keys, not roots guessed from a mass sum.
    if (len(distinct) != len(ids) or any(n != level or w not in (1, 2, 3) or not 0 <= j < level
                                       for n, j, w in distinct)
            or sum((Fraction(1, w) for _, _, w in distinct), Fraction()) != Fraction(level - 1, 12)):
        raise ValueError('A complete certified supersingular key set is unavailable.')
    if len(set(mapping.values())) != len(mapping):
        raise ValueError('The component matching is not injective.')
    missing_ids = set(ids) - set(mapping)
    missing_keys = distinct - set(mapping.values())
    if len(missing_ids) == len(missing_keys) == 1:
        mapping[missing_ids.pop()] = missing_keys.pop()
    if set(mapping) != set(ids):
        raise ValueError('Some graph components have no recorded j identification.')
    target_by_component = {t['component_id']: t for t in targets.values()}
    components = []
    for name in ids:
        _, j, weight = mapping[name]
        expected_weight = 3 if j == 0 else 2 if j == 1728 % level else 1
        if weight != expected_weight:
            raise ValueError('Supersingular j and automorphism weight disagree.')
        genus = 0 if j == 1728 % level else (level + 1) // (4 * weight)
        target = target_by_component[name]
        components.append({'id': name, 'j': str(j), 'weight': weight, 'genus': genus,
                           'target_index': target['index'], 'coefficients': target['coefficients'],
                           'base': name == next(p['component']['id'] for p in config['points']['records']
                                               if p['id'] == config['points']['base'])})
    base = next(c for c in components if c['base'])
    if any(Fraction(v) != 0 for v in base['coefficients']):
        raise ValueError('The recorded target is nonzero at the base component.')
    betti = (ordinary_count - 1) * (len(components) - 1)
    ordinary_genus = Fraction(config['curve']['genus'] - sum(c['genus'] for c in components) - betti,
                             ordinary_count)
    if ordinary_genus.denominator != 1 or ordinary_genus < 0:
        raise ValueError('Component genera do not sum to the curve genus.')
    edges = [{'ordinary': i + 1, 'component_id': c['id'],
              'length': str(Fraction((4 if ordinary_count == 2 else 2) * c['weight'], level**2 - 1))}
             for c in components for i in range(ordinary_count)]
    key_to_component = {key: name for name, key in mapping.items()}
    for component in components:
        points = []
        for name, point in point_metadata.items():
            if key_to_component[keys[name]] != component['id']:
                continue
            suffix = re.search(r'-P(\d+)$', name)
            number = point.get('number') or (int(suffix[1]) if suffix else None)
            points.append({'id': name, 'number': number, 'discriminant': point.get('cm_discriminant'),
                           'base': name == config['points']['base']})
        component['cm_points'] = sorted(points, key=lambda point: (point['number'] or float('inf'), point['id']))
    return {'status': 'available', 'components': components, 'ordinary_count': ordinary_count,
            'ordinary_genus': int(ordinary_genus), 'betti': betti, 'edges': edges,
            'point_components': {name: key_to_component[key] for name, key in keys.items()},
            'source': config['local_heights']['source'],
            'geometry_reference': 'Balakrishnan-Mueller-Vonk, Local heights on non-split Cartan modular curves, subsection on semistable models of X_ns^+(N)', 'schematic': True}


def rational_point_summary(disks, validation):
    good = [d for d in disks if d['kind'] == 'good_affine']
    roots = [z for d in good for z in d['zeroes']]
    accounted = bool(good) and validation.get('passed') is True and all(
        d['state'] in ('empty', 'roots') for d in good) and all(
        z.get('coordinates') and z.get('agreement_precision') and not z.get('multiple') and not z.get('target_ambiguity')
        for z in roots)
    return {'at_most': len(roots) if accounted else None,
            'root_count': len(roots), 'all_accounted_for': accounted,
            'fitting_points': sum(z['role'] in ('Tautological', 'Base') for z in roots),
            'includes_base': any(z['role'] == 'Base' for z in roots),
            'independent_checks': sum(z['role'] == 'Control' for z in roots)}
