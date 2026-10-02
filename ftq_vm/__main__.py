"""Entry point so that ``python -m ftq_vm`` works."""

import sys

# The current text VM has no dependency on the legacy YAML engine or its cycle model.
if len(sys.argv) > 1 and sys.argv[1] == 'run-symbolic':
    from ftq_vm.symbolic import main
    del sys.argv[1]
elif len(sys.argv) > 1 and (sys.argv[1] == 'run-sysprog' or sys.argv[1].endswith('.sysprog')):
    from ftq_vm.sysprog import main
    if sys.argv[1] == 'run-sysprog':
        del sys.argv[1]
else:
    from ftq_vm.backend.cli import main

if __name__ == "__main__":
    raise SystemExit(main())
