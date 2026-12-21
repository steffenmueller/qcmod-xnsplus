"""Small, hash-checked geometric menu exports. No arithmetic cache is read."""
from pathlib import Path
from fractions import Fraction
import copy
import hashlib
import json
from exact_geometry import Poly, rational, primitive_point, matvec, reduce_projective
from n13_geometry import projective_points, smooth_certificate, identifier, image, classify, hasse_witt

PROJECT = Path(__file__).resolve().parents[2]
ROOT = PROJECT / 'Models for X_ns+(N)'
MANIFEST = Path('Interface data')


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def file_status(root, reference):
    path = Path(reference['path'])
    if not path.is_absolute():
        path = Path(root) / path
    return {'path': reference['path'], 'status': 'applicable' if path.is_file() and digest(path) == reference['sha256'] else 'invalidated'}


def load(level):
    if level not in (13, 17, 19, 23, 29, 31, 37):
        raise ValueError('No data available')
    path = ROOT / f'Interface data/N{level}.json'
    manifest = json.loads((PROJECT / 'MANIFEST.json').read_text())['files']
    if digest(path) != manifest[str(path.relative_to(PROJECT))]:
        raise ValueError('The portable geometric metadata changed. Restore the original kit.')
    data = json.loads(path.read_text())
    if data['level'] != level or data['schema'] != 'qcmod-portable-menu-geometry-v1':
        raise ValueError('The geometric metadata belongs to another level.')
    for reference in [m['equation'] for m in data['models']] + [data['curve']['cm_table']]:
        if file_status(ROOT, reference)['status'] != 'applicable':
            raise ValueError('A geometric input changed: ' + reference['path'])
    return data


def query(level, model=None, prime=None):
    document = load(level)
    path = Path(f'Interface data/N{level}.json')
    reference = {'path': str(path), 'sha256': digest(ROOT / path)}
    entries = []
    for entry in document['models']:
        if model is not None and model != entry['model_id']:
            continue
        entries.append({**entry, 'point_images': {'images': entry['images']},
                        'curve_points': reference, 'point_image_reference': reference})
    return {'curve': document['curve'], 'models': entries}


def fresh_n13(document, model, prime, profile):
    """Retain the exact smooth-quartic selection checks."""
    entry = next(e for e in document['models'] if e['model_id'] == model)
    anchor = Poly.from_serial(document['anchor']['equations'][0])
    equation = Poly.from_serial(entry['projective_equation'])
    discriminant = Poly.from_serial(entry['discriminant'])
    forward = [[rational(x) for x in row] for row in entry['anchor_to_model_matrix']]
    inverse = [[rational(x) for x in row] for row in entry['model_to_anchor_matrix']]
    sub = anchor.substitute([sum(inverse[i][j] * Poly.var(j, 3) for j in range(3)) for i in range(3)])
    ratio = sub.t[next(iter(equation.t))] / equation.t[next(iter(equation.t))]
    if (sub - ratio * equation).t:
        raise ValueError('The exact N13 chart equation identity failed.')
    images = {p['point_id']: p for p in entry['images']}
    for point in document['curve']['points']:
        vector = list(map(int, point['representation']['coordinates']))
        expected = primitive_point(matvec(forward, vector))
        if (anchor.evaluate(vector) != 0 or equation.evaluate(expected) != 0
                or expected != list(map(int, images[point['point_id']]['plane_projective']))):
            raise ValueError('The exact point transport failed.')
    smooth_certificate(equation, discriminant, prime)
    disks = []
    for vector in projective_points(prime):
        if anchor.evaluate(vector, prime) != 0:
            continue
        plane = image(vector, forward, prime)
        kind, xy = classify(discriminant, plane, prime)
        disks.append({'disk_id': identifier(prime, vector), 'kind': kind,
                      'x': xy[0] if xy else None, 'y': xy[1] if xy else None,
                      'projective': list(map(str, plane))})
    counts = {'proper': len(disks)}
    counts.update({kind: sum(d['kind'] == kind for d in disks)
                   for kind in ('good_affine', 'finite_bad_boundary', 'infinity')})
    if counts != profile['counts'] or hasse_witt(equation, prime) != profile['ordinarity']:
        raise ValueError('The fresh N13 geometry disagrees with its exported menu.')
    if disks != profile['coverage']:
        raise ValueError('The fresh N13 normalized disk inventory changed.')
    lookup = {d['disk_id']: d for d in disks}
    points = {p['point_id']: p for p in document['curve']['points']}
    for point in profile['all_points']:
        vector = reduce_projective(list(map(int, points[point['id']]['representation']['coordinates'])), prime)
        disk_id = identifier(prime, vector)
        if point['disk_id'] != disk_id or point['usable'] != (lookup[disk_id]['kind'] == 'good_affine'):
            raise ValueError('The fresh N13 point incidence changed.')
    profile['fresh'] = True
    return profile
