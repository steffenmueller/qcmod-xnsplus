"""Fresh CM-to-graph checks shared by preparation and the QC calculation.

The factual keys contain j modulo the bad prime and the coarse automorphism
order. They never contain a saved graph index or local-height value.
"""
import json
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
MODELS = ROOT.parents[1] / 'Models for X_ns+(N)'
# These are source-backed adapters, not a promise of fit or root success.
# The large-level adapter resolves equal-weight components by their fresh
# Brandt/2-isogeny action; its resolver is deliberately not named N29CM....
ADAPTERS = {
    13: ('N=13/CM_adapter.m', 'N13CMHorizontalIndex'),
    17: ('N=17/CM_adapter.m', 'N17CMHorizontalIndex'),
    19: ('N=19/CM_adapter.m', 'N19CMHorizontalIndex'),
    23: ('N=23/CM_adapter.m', 'N23CMHorizontalIndex'),
    29: ('CM_adapter_N29_N31.m', 'LargeLevelCMHorizontalIndex'),
}
LEVELS = tuple(ADAPTERS)


def adapter(level):
    """Return the actual native source and entry point for a supported level."""
    if level not in ADAPTERS:
        raise ValueError('No verified CM component resolver for this level.')
    filename, resolver = ADAPTERS[level]
    path = MODELS / filename
    if not path.is_file():
        raise ValueError(f'Missing CM component adapter source: {path}')
    return path, resolver


def height_records(config):
    """Controls have coordinates only; resolve CM heights for base and fit only."""
    points = config['points']
    if points.get('control_policy') == 'blind_root_recovery':
        allowed = {points['base'], *points['training']}
        return [point for point in points['records'] if point['id'] in allowed]
    return points['records']


def driver_checks(config, output):
    metadata = config.get('cm_components')
    if metadata is None:
        return ''
    level = config['curve']['level']
    _, resolver = adapter(level)
    if metadata['resolver'] != resolver:
        raise ValueError('No verified CM component resolver for this level.')
    records = height_records(config)
    expected = []
    coordinates = []
    for point in records:
        key = point['horizontal_key']
        j = Fraction(point['j_invariant'])
        if len(key) != 3 or key[0] != level or j.denominator != 1 or j.numerator % level != key[1]:
            raise ValueError('CM j-invariant and intrinsic horizontal key disagree.')
        expected.append('<' + ','.join([json.dumps(point['id']), str(point['cm_discriminant']), str(j),
                                        '<' + ','.join(map(str,key)) + '>']) + '>')
        coordinates.append('[Rationals()|' + ','.join(str(Fraction(c)) for c in point['coordinates']) + ']')
    return f'''
// Resolve intrinsic CM keys against THIS fresh graph; check the factual table.
load "../inputs/CM_points.txt";load "../inputs/cm_adapter.m";
assert CurveCMLevel eq level;
cm_expected:=[*{','.join(expected)}*];
cm_coordinates:=[{','.join(coordinates)}];
assert &and[Evaluate(Evaluate(Q,P[2]),P[1]) eq 0:P in cm_coordinates];
cm_indices:=[];
for cm in cm_expected do
 matches:=[i:i in [1..#CurveCMPoints]|CurveCMPoints[i][1] eq cm[1]];
 assert #matches eq 1 and CurveCMPoints[matches[1]] eq cm;
 assert Evaluate(HilbertClassPolynomial(cm[2]),cm[3]) eq 0;
 Append(~cm_indices,{metadata['resolver']}(H,cm));
end for;
cm_base:=Index([r[1]:r in cm_expected],{json.dumps(config['points']['base'])});
assert cm_base gt 0;
f:=Open({json.dumps(str(output), ensure_ascii=False)} cat "/point_components.tsv","w");
fprintf f,"point_id\\tcomponent_id\\tvector_index\\tcorrespondence\\texact_normalized_geometric_coefficient\\n";
for j in [1..#cm_expected],c in [1..#polys] do
 a:=H`potentials[c,cm_indices[j]]-H`potentials[c,cm_indices[cm_base]];
 fprintf f,"%o\\tC_%o\\t%o\\t%o\\t%o\\n",cm_expected[j][1],cm_indices[j]-H`ordinary_count,cm_indices[j],c,a;
end for;delete f;
print "QCI_CM_COMPONENTS_PASS",#cm_expected,"intrinsic keys and base normalization checked on fresh graph";
'''
