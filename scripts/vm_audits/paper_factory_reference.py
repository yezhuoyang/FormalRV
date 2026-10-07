"""Evaluate the selected GE2021 factory layout using its original Library functions.

Only the two pure layout functions are loaded; the paper's plotting and parameter sweep
are not run. This is numerical provenance, not a Lean resource certificate.
"""
import ast
import datetime
import hashlib
import math
import warnings
from pathlib import Path
from types import SimpleNamespace
from typing import Tuple

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / 'Library/1905.09749/source/anc/estimate_costs.py'


def ge2021_factory():
    data = SOURCE.read_bytes()
    # Preserve the original paper source, whose unused plotting strings contain
    # historical backslash escapes that newer Python versions warn about.
    with warnings.catch_warnings():
        warnings.simplefilter('ignore', SyntaxWarning)
        tree = ast.parse(data.decode('utf-8'))
    names = {'logical_factory_dimensions', 'board_logical_dimensions'}
    selected = [node for node in tree.body if isinstance(node, ast.FunctionDef)
                and node.name in names]
    if {node.name for node in selected} != names or len(selected) != 2:
        raise ValueError('GE2021 source layout functions changed; inspect the paper source')
    context = {'math': math, 'Tuple': Tuple, 'Parameters': SimpleNamespace}
    exec(compile(ast.Module(body=selected, type_ignores=[]), str(SOURCE), 'exec'), context)
    params = SimpleNamespace(code_distance=27, l1_distance=15, use_t_t_distillation=False,
                             cycle_time=datetime.timedelta(microseconds=1),
                             reaction_time=datetime.timedelta(microseconds=10))
    width, height, depth = context['logical_factory_dimensions'](params)
    # The paper splits 2048-bit additions into two 1024-bit runway pieces.
    pieces = math.ceil(2048 / 1024)
    period = depth * params.cycle_time * params.code_distance
    pair_count = math.ceil(period / params.reaction_time / 2)
    # Check the count against the original board routine's distillation area too.
    _, _, board_area = context['board_logical_dimensions'](params, 1024)
    factories = 2 * pair_count * pieces
    if board_area * pieces != width * height * factories:
        raise ValueError('GE2021 factory count and original board allocation disagree')
    return {
        'source': str(SOURCE.relative_to(ROOT)),
        'sha256': hashlib.sha256(data).hexdigest(),
        'source_lines': {node.name: node.lineno for node in selected},
        'status': 'NUMERICAL_SOURCE_DERIVATION_NOT_RESOURCE_PROOF',
        'parameters': {'bits': 2048, 'runway_sep': 1024, 'data_distance': 27,
                       'first_level_distance': 15},
        'independent_ccz_factories': factories,
        'single_factory_footprint': {'value': width * height * 2 * (27 + 1)**2, 'unit': 'total'},
        'reference_factory_duration': {'value': round(period.total_seconds() * 10**9), 'unit': 'ns'},
        'single_factory_layout_in_logical_patches': [width, height],
        'note': 'Derived patch area is gadget layout data, not a factory_tiles machine parameter. '
                'Duration assumes the paper reference stabilizer period; primitive scheduling '
                'and all service admission obligations remain to be proved.'}


if __name__ == '__main__':
    import json
    print(json.dumps(ge2021_factory(), indent=2))
