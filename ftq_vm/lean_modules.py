"""Find Lean modules by name, before and after a folder move.

Scripts that build a module path at run time from a bare name (for example
``ROOT / 'FormalRV/QParamSpecSys' / (name + '.lean')``) break when the module moves into a
subfolder, because scripts/codemap/move.py only rewrites exact module names and paths in text.
These two lookups accept the old flat spelling and still find the file after it moved:

* ``module_file('FormalRV.QParamSpecSys.Core.Spec')`` is the ``.lean`` file of a dotted module name;
* ``module_name('FormalRV.QParamSpecSys', 'Spec')`` is the dotted name of the file ``Spec.lean``
  somewhere under ``FormalRV/QParamSpecSys`` (``module_path`` gives it as a slash path).

Both prefer the direct path when it exists; otherwise they search the directory recursively for a
unique file with that basename and raise when there is none or more than one.

Module names are file paths; Lean namespaces are not. A namespace such as
``'FormalRV.QParamSpecSys.' + name`` keeps its spelling after a move and must not go through these
lookups.
"""
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


class ModuleLookupError(FileNotFoundError):
    """No file, or more than one file, matches a module name."""


def _directory(dotted):
    return ROOT.joinpath(*dotted.split('.')) if dotted else ROOT


def _dotted(path):
    return '.'.join(path.relative_to(ROOT).with_suffix('').parts)


def _search(top, basename, module):
    if not top.is_dir():
        raise ModuleLookupError(f'{module}: directory {top.relative_to(ROOT)} does not exist')
    found = sorted(path for path in top.rglob(basename + '.lean') if path.is_file())
    if not found:
        raise ModuleLookupError(f'{module}: no {basename}.lean under {top.relative_to(ROOT)}')
    if len(found) > 1:
        names = ', '.join(str(path.relative_to(ROOT)) for path in found)
        raise ModuleLookupError(f'{module}: {basename}.lean is ambiguous under '
                                f'{top.relative_to(ROOT)}: {names}')
    return found[0]


def module_file(module):
    """The .lean file of a dotted module name, e.g. 'FormalRV.QParamSpecSys.Core.Spec'.

    When the direct path is missing, the module's directory (the dotted name without its last
    component) is searched recursively for a unique file with the same basename.
    """
    parts = module.split('.')
    direct = ROOT.joinpath(*parts[:-1], parts[-1] + '.lean')
    if direct.is_file():
        return direct
    return _search(_directory('.'.join(parts[:-1])), parts[-1], module)


def module_name(top, basename):
    """The dotted module name of the unique file `basename`.lean under the directory of `top`."""
    module = f'{top}.{basename}'
    directory = _directory(top)
    direct = directory / (basename + '.lean')
    if direct.is_file():
        return _dotted(direct)
    return _dotted(_search(directory, basename, module))


def module_path(top, basename):
    """`module_name(top, basename)` as a slash path without suffix, e.g. 'FormalRV/QParamSpecSys/Spec'."""
    return module_name(top, basename).replace('.', '/')
