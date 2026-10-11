"""Entry point of ``python -m ftq_vm``. Usage:

    python -m ftq_vm run-symbolic PATH.sysprog [--json]   the OCaml VM, the evaluator of record
    python -m ftq_vm run-sysprog PATH.sysprog [--json]    the Python VM, a test oracle
    python -m ftq_vm PATH.sysprog [--json]                the same as run-sysprog
"""

import sys

if len(sys.argv) > 1 and sys.argv[1] == 'run-symbolic':
    from ftq_vm.symbolic import main
    del sys.argv[1]
elif len(sys.argv) > 1 and (sys.argv[1] == 'run-sysprog' or sys.argv[1].endswith('.sysprog')):
    from ftq_vm.sysprog import main
    if sys.argv[1] == 'run-sysprog':
        del sys.argv[1]
else:
    def main():
        """Print the usage. No other command exists: the YAML device-program engine was retired on 2026-10-11."""
        asked = sys.argv[1:] in (['-h'], ['--help'])
        print(__doc__.strip(), file=sys.stdout if asked else sys.stderr)
        return 0 if asked else 2

if __name__ == "__main__":
    raise SystemExit(main())
