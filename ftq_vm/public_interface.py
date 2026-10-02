"""Authored gadget boundaries. This module never infers a declaration from a body."""
import re

FIELDS = {'borrows', 'private', 'returns', 'private_qubits', 'reads', 'controls', 'writes',
          'pending', 'decodes', 'routing'}


def parse(text, fail, line=0):
    match = re.fullmatch(r'resource_interface\s*\{(.*)\}', text)
    if not match:
        fail('GADGET_INTERFACE', 'expected one closed resource_interface clause', line)
    result = {}
    for entry in match[1].split(';'):
        key, separator, value = entry.partition(':')
        key, value = key.strip(), value.strip()
        if not separator or key not in FIELDS or key in result or not value:
            fail('GADGET_INTERFACE', 'unknown, duplicate, or empty interface field', line)
        result[key] = value
    if result.keys() != FIELDS:
        fail('GADGET_INTERFACE', f'missing interface fields: {sorted(FIELDS-result.keys())}', line)
    if not result['private_qubits'].endswith(' total'):
        fail('GADGET_INTERFACE', 'private_qubits requires explicit total unit', line)
    if result['routing'] != 'local':
        fail('GADGET_INTERFACE', 'gadgets must establish their own routes: routing: local', line)
    return result


def resolve(declaration, env, sites, expr, fail, line=0):
    result = {}
    for name in FIELDS - {'private_qubits', 'routing'}:
        text = declaration[name]
        result[name] = set() if text == 'none' else set(sites(
            text, env, line, records=name in {'reads', 'controls', 'writes', 'pending', 'decodes'}))
    result['slots'] = expr(declaration['private_qubits'][:-6].strip(), env, line)
    if result['borrows'] & result['private']:
        fail('GADGET_INTERFACE', 'borrowed and private identities overlap', line)
    if not result['returns'] <= result['private']:
        fail('GADGET_INTERFACE', 'returned qubits must belong to private identities', line)
    if len(result['returns']) > result['slots']:
        fail('GADGET_INTERFACE', 'returned qubits exceed private reservation', line)
    if not result['pending'] <= result['writes'] or any(
            reg != 'syndrome' for reg, _ in result['pending']):
        fail('GADGET_INTERFACE', 'pending records must be written syndrome outputs', line)
    if not result['controls'] <= result['reads']:
        fail('GADGET_INTERFACE', 'decoded control inputs must also be declared as reads', line)
    if not result['decodes'] <= result['reads'] | result['writes']:
        fail('GADGET_INTERFACE', 'decoded records must be declared inputs or outputs', line)
    result['routing'] = 'local'
    return result
