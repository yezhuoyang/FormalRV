"""Command-line interface.

    python -m ftq_vm run examples/backend_simple.yaml examples/program_buggy.yaml --out out/
    python -m ftq_vm tui examples/backend_simple.yaml examples/program_fixed.yaml
    python -m ftq_vm check-cert out/certificate.json
    python -m ftq_vm examples

``run`` writes ``trace.json``, ``stats.json`` and ``certificate.json`` to the
output directory and prints a colorful Rich summary.  Exit codes: 0 = pass,
1 = constraint violations found, 2 = could not load the inputs,
3 = unexpected internal error (set ``FTQVM_DEBUG=1`` to re-raise the traceback).
"""

from __future__ import annotations

import argparse
import json
import os
import sys
from pathlib import Path

from rich.console import Console

from .loader import LoadError, load_backend, load_program
from .models import RunConfig
from .report import render_report
from .simulator import RunResult, run_simulation

EXAMPLES_DIR = Path(__file__).parent / "examples"
DEFAULT_ERROR_PRINT_LIMIT = 8


def _write_outputs(result: RunResult, out_dir: Path) -> dict[str, Path]:
    try:
        out_dir.mkdir(parents=True, exist_ok=True)
    except (FileExistsError, NotADirectoryError, OSError) as exc:
        raise LoadError(
            f"could not create output directory {out_dir} "
            f"(--out must name a directory, not an existing file): {exc}") from exc
    paths = {
        "trace": out_dir / "trace.json",
        "stats": out_dir / "stats.json",
        "certificate": out_dir / "certificate.json",
    }
    paths["trace"].write_text(
        json.dumps(result.trace_dict(), indent=2), encoding="utf-8")
    paths["stats"].write_text(
        json.dumps(result.stats.model_dump(mode="json"), indent=2), encoding="utf-8")
    paths["certificate"].write_text(
        json.dumps(result.certificate, indent=2), encoding="utf-8")
    return paths


def _load(args: argparse.Namespace):
    backend_path = args.backend_flag or args.backend
    program_path = args.program_flag or args.program
    if not backend_path or not program_path:
        raise LoadError("both a backend and a program file are required, e.g.\n"
                        "  python -m ftq_vm run examples/backend_simple.yaml "
                        "examples/program_fixed.yaml")
    backend = load_backend(backend_path)
    program = load_program(program_path, backend)
    return backend, program


def cmd_run(args: argparse.Namespace) -> int:
    console = Console()
    try:
        backend, program = _load(args)
    except LoadError as exc:
        console.print(f"[bold red]error:[/bold red] {exc}")
        return 2
    cfg = RunConfig(seed=args.seed, factory_mode=args.factory_mode)
    result = run_simulation(backend, program, cfg)
    paths = _write_outputs(result, Path(args.out))
    render_report(result, console, max_errors=args.max_errors)
    console.print(f"[dim]Stats written to {paths['stats']}.[/dim]")
    console.print(f"[dim]Trace written to {paths['trace']}.[/dim]")
    console.print(f"[dim]Certificate written to {paths['certificate']}.[/dim]")
    return 0 if result.ok else 1


def cmd_tui(args: argparse.Namespace) -> int:
    console = Console()
    try:
        backend, program = _load(args)
    except LoadError as exc:
        console.print(f"[bold red]error:[/bold red] {exc}")
        return 2
    cfg = RunConfig(seed=args.seed, factory_mode=args.factory_mode)
    result = run_simulation(backend, program, cfg)
    from .tui import FTQVMApp  # textual import is slow; keep it lazy
    FTQVMApp(result).run()
    return 0 if result.ok else 1


def cmd_check_cert(args: argparse.Namespace) -> int:
    from .check_certificate import main as check_main
    return check_main(args.certificate)


def cmd_examples(_args: argparse.Namespace) -> int:
    for path in sorted(EXAMPLES_DIR.glob("*.yaml")):
        print(path)
    return 0


def _add_run_args(p: argparse.ArgumentParser) -> None:
    p.add_argument("backend", nargs="?", help="backend YAML/JSON file")
    p.add_argument("program", nargs="?", help="program YAML/JSON file")
    p.add_argument("--backend", dest="backend_flag", help=argparse.SUPPRESS)
    p.add_argument("--program", dest="program_flag", help=argparse.SUPPRESS)
    p.add_argument("--seed", type=int, default=0,
                   help="PRNG seed for stochastic factories (default 0)")
    p.add_argument("--factory-mode", choices=["stochastic", "conservative"],
                   default="stochastic",
                   help="stochastic: seeded random factory outcomes; "
                        "conservative: every ceil(1/p)-th attempt succeeds")


def cmd_sysprog(args: argparse.Namespace) -> int:
    """Run a parametric listing at fixed parameters.

    This is the VM as a product rather than a test: it consumes the SAME artifact a human auditor
    reads, binds the parameters on the command line, and either prints the peak resources or names
    the runtime fault.  Nothing here consults a Lean theorem — that independence is what makes a
    disagreement between the two informative."""
    from .diagnose import render as render_diagnosis
    from .parametric import Machine, VMError, free_names, preset, run
    from .parse_listing import parse
    from .summary import Unsupported, summarize

    console = Console()
    try:
        text = Path(args.listing).read_text(encoding="utf-8")
    except OSError as exc:
        raise LoadError(f"could not read listing {args.listing}: {exc}") from exc

    env: dict[str, int] = {}
    for binding in args.param:
        name, sep, value = binding.partition("=")
        if not sep or not value.strip().isdigit():
            raise LoadError(f"bad -P {binding!r}: expected NAME=VALUE with a non-negative integer")
        env[name.strip()] = int(value)

    engine = "?"
    try:
        machine = (Machine.from_dict(json.loads(Path(args.machine).read_text(encoding="utf-8")))
                   if Path(args.machine).is_file() else preset(args.machine))
        prog = parse(text)
        # ⚠ AN UNBOUND PARAMETER IS A FAULT, NOT A ZERO.  `Expr.eval` returns 0 for an unbound
        # name because Lean's `IdxExpr.eval` does, and the two must agree — but a silent 0 in an
        # index collapses a whole band onto offset 0.  That is not hypothetical: this repo's own
        # round-trip test bound `N` and not `A`, and the magic band landed on the work band.
        missing = sorted(free_names(prog) - set(env))
        if missing and not args.allow_unbound:
            raise VMError(
                "UnboundParameter",
                f"the listing reads {', '.join(missing)} but no -P binding was given; each would "
                f"silently evaluate to 0 and collapse its band.  Bind them, or pass "
                f"--allow-unbound to reproduce that behaviour deliberately.")
        # The summarizer is O(program size); the expander is O(events).  Try the fast one, and
        # fall back the moment it refuses — a refusal is never an answer.
        if args.expand:
            engine, report = "expander", run(prog, machine, env)
        else:
            try:
                report = summarize(prog, machine, env)
                engine = "summarizer"
            except Unsupported as why:
                console.print(f"[dim]summarizer refused ({why.detail}); expanding instead[/]")
                engine, report = "expander", run(prog, machine, env)
    except VMError as exc:
        if args.json:
            print(json.dumps({"ok": False, "fault": exc.kind, "detail": exc.detail}, indent=2))
        else:
            console.print(f"[bold red]RUNTIME FAULT[/] {exc.kind}")
            console.print(f"  {exc.detail}")
        return 1

    from .parametric import physical_for
    physical = physical_for(machine, report.distinct_qubits)  # whole blocks
    seconds = report.total_cycles * machine.cycle_ns / 1e9
    if args.json:
        print(json.dumps({"ok": True, "machine": machine.name, "engine": engine, "params": env,
                          "physical_qubits": physical, "seconds": seconds,
                          **report.__dict__}, indent=2))
        return 0

    console.print(f"[bold]{args.listing}[/]  on  [bold]{machine.name}[/]  [dim]({engine})[/]"
                  + (f"  at {', '.join(f'{k}={v}' for k, v in sorted(env.items()))}" if env else ""))
    console.print(f"  events                 {report.events:,}")
    console.print(f"  syscalls               {report.syscalls:,}")
    console.print(f"  peak concurrent sites  {report.peak_qubits:,}")
    console.print(f"  distinct sites         {report.distinct_qubits:,}"
                  f"   [dim]({physical:,} physical)[/]")
    console.print(f"  wall clock             {report.total_cycles:,} cycles"
                  f"   [dim]({seconds:,.3f} s)[/]")
    def _cap(x):
        return f"{x:,}" if x is not None else "not declared"
    console.print(f"  peak syndrome          {report.peak_syndrome_per_cycle:,} checks/cycle"
                  f"   [dim](link {_cap(machine.syndrome_bandwidth)})[/]")
    console.print(f"  decoder service        {_cap(machine.decoder_service)} checks/cycle"
                  f"   [dim](queue {_cap(machine.decoder_queue)})[/]")
    console.print(f"  peak routing corridors {report.peak_routing:,}"
                  f"   [dim](channels {_cap(machine.routing_channels)})[/]")
    console.print("[bold green]OK[/] no resource fault")
    if not args.brief:
        render_diagnosis(report, machine, env, console)
    return 0


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="python -m ftq_vm",
        description="FTQ-VM: discrete-event checker for fault-tolerant "
                    "quantum resource contracts. All times are integer "
                    "microseconds (_us).")
    sub = parser.add_subparsers(dest="command", required=True)

    run_p = sub.add_parser("run", help="check a program against a backend")
    _add_run_args(run_p)
    run_p.add_argument("--out", default="out", help="output directory (default: out/)")
    run_p.add_argument("--max-errors", type=int, default=DEFAULT_ERROR_PRINT_LIMIT,
                       help="max errors to print on the console")
    run_p.set_defaults(func=cmd_run)

    tui_p = sub.add_parser("tui", help="interactive terminal UI for a run")
    _add_run_args(tui_p)
    tui_p.set_defaults(func=cmd_tui)

    cert_p = sub.add_parser("check-cert",
                            help="independently re-verify a certificate.json")
    cert_p.add_argument("certificate", help="path to certificate.json")
    cert_p.set_defaults(func=cmd_check_cert)

    ex_p = sub.add_parser("examples", help="list bundled example files")
    ex_p.set_defaults(func=cmd_examples)

    sp = sub.add_parser(
        "sysprog",
        help="run a PARAMETRIC listing (SysProg.pretty output) and report peak resources",
        description="Execute the printed form of a parametric program at fixed parameters. "
                    "Reports peak resources, or exits 1 naming the runtime fault.")
    sp.add_argument("listing", help="a .sysprog listing (as printed by Lean's SysProg.pretty)")
    sp.add_argument("--machine", default="ge2021-d27",
                    help="named hardware preset, or a path to a machine JSON")
    sp.add_argument("-P", "--param", action="append", default=[], metavar="NAME=VALUE",
                    help="bind a program parameter, e.g. -P T=4095 -P R=8; repeatable")
    sp.add_argument("--json", action="store_true", help="emit the report as JSON")
    sp.add_argument("--allow-unbound", action="store_true",
                    help="permit unbound parameters (they evaluate to 0, as in Lean) instead of "
                         "reporting an UnboundParameter fault")
    sp.add_argument("--brief", action="store_true",
                    help="headline counters only; omit the system-level diagnosis")
    sp.add_argument("--expand", action="store_true",
                    help="force the reference expander (slow; the summarizer is used by default)")
    sp.set_defaults(func=cmd_sysprog)
    return parser


def _force_utf8_output() -> None:
    """Block characters / box drawing must survive legacy Windows codepages
    (e.g. GBK): re-encode stdout/stderr as UTF-8, replacing on failure."""
    for stream in (sys.stdout, sys.stderr):
        try:
            stream.reconfigure(encoding="utf-8", errors="replace")
        except (AttributeError, ValueError):
            pass


def main(argv: list[str] | None = None) -> int:
    _force_utf8_output()
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        return args.func(args)
    except LoadError as exc:
        # Backstop: any command that did not already convert a load failure
        # still honors the documented "could not load the inputs" contract.
        print(f"error: {exc}", file=sys.stderr)
        return 2
    except Exception as exc:  # noqa: BLE001 - never dump a traceback at the CLI boundary
        if os.environ.get("FTQVM_DEBUG"):
            raise
        print(f"internal error: {type(exc).__name__}: {exc}\n"
              f"(set FTQVM_DEBUG=1 to see the full traceback)", file=sys.stderr)
        return 3
