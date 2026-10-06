"""V0_code_sites.py: re-check every code site that V0.md cites.

Phase 0, item V0 of plan_2026_10_06_parallel_surgery.  Read-only.  For each cited (file, line, text) it reads
the file and reports whether the text is still on that line (OK), has moved (MOVED to line n) or is gone
(MISSING).  It also prints the SHA-1 of each file, so a reader can tell which version V0.md describes.
`ftq_vm/ocaml/resource_vm.ml` had uncommitted changes of another session when V0 was written; the line
numbers of V0.md are those of the working-tree file with the SHA-1 printed in V0.md.

usage (from the repository root):  python <this file>
memory: the largest file is 0.4 MB.  time: under a second.
"""
from __future__ import annotations

import hashlib
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[7]
VM = 'ftq_vm/ocaml/resource_vm.ml'
PY = 'ftq_vm/sysprog.py'
EXP = 'compiler/lib/qec_to_sys/sysc_expand.ml'
SCH = 'compiler/lib/qec_to_sys/sysc_schedule.ml'
SYSC = 'compiler/lib/qec_to_sys/sysc.ml'
AST = 'compiler/lib/syntax/sys_ast.ml'

SITES = [
    # the OCaml VM: fields and declarations
    (VM, 172, 'if Hashtbl.mem bounded_tables name then (table_blocked:=Some (name,true); fail line "NONUNIFORM_LOOP"'),
    (VM, 1015, 'let optional_machine_units = ["decoder_bandwidth","bits/us";"classical_memory","bits";"decoder_window_rounds","total"]'),
    (VM, 1113, 'starts "round_body " t'),
    (VM, 1118, 'else if starts "maintenance " text then ('),
    (VM, 1154, 'else if starts "table " text then ('),
    (VM, 2212, '"MAINTENANCE_RETAINED"'),
    (VM, 2367, 'let cm_parity_family line env bounds rest ='),
    (VM, 2476, 'let maintenance_verified='),
    (VM, 2780, 'A block is charged its base contract every round'),
    (VM, 2867, 'let maintenance_patch contracts = match contracts with'),
    (VM, 2872, 'let maintenance_data initial contracts = match contracts with'),
    (VM, 2946, 'belongs to spec maintenance, not spec'),
    (VM, 2948, 'if List.mem_assoc "classical_memory" source.machine || List.mem_assoc "decoder_window_rounds" source.machine'),
    (VM, 2965, '| Some w when w<>n -> fail 0 "DECODER_WINDOW"'),
    (VM, 2969, '| Some b when not (Z.equal (Z.of_int b) (Z.mul (Z.of_int n) (Z.of_int !cm_block_bits))) -> fail 0 "DECODER_WINDOW"'),
    (VM, 2975, '| None,Some _ -> fail 0 "DECODER_WINDOW"'),
    (VM, 3000, '| Some ("explicit"|"none" as m),(name,_)::_ -> fail 0 "MAINTENANCE_MODE"'),
    (VM, 3002, '| Some "background",[] -> fail 0 "MAINTENANCE_MODE"'),
    (VM, 3042, '| Some (_,phase) when List.mem_assoc "decode_batch_rounds" spec ->'),
    (VM, 3051, 'if not (List.mem_assoc "decoder_window_rounds" source.machine) then'),
    (VM, 3054, '| Some w when r>w -> refuse'),
    (VM, 3066, 'if Z.leq need latency then latency else Z.add need latency) in'),
    (VM, 3068, 'if Z.gt job capacity then refuse'),
    (VM, 3102, 'if not (List.mem_assoc name source.round_bodies) then'),
    (VM, 3132, 'if !explicit_round=Some name'),
    (VM, 4569, '| "parity"->"pauli_frame_update_ns"'),
    (VM, 4572, 'find rest " patch "<>None then'),
    (VM, 4660, 'if need>span then fail line "DECODER_THROUGHPUT"'),
    (VM, 4664, 'demand.(3)<-(if traffic=0 || streamed then 0 else rate line traffic (Option.value ~default:duration input));'),
    (VM, 4667, 'if opcode="decode_syndrome" then demand.(2)<-(if streamed then 0 else 1);'),
    (VM, 4693, 'event ~blocks:(sign*blocks) ~q:delta ~qb:delta time (signed_add line delta (sign*blocks*mq)) (Array.map (fun n->sign*blocks*n) load) line)'),
    (VM, 4710, 'if n>4096 || bands=[] then raise Exit;'),
    (VM, 4712, 'if Z.sign (constant_z line "parity mask" (value line env bounds mask))=0 then []'),
    (VM, 4714, 'with Exit | Error _ | Not_found | Failure _ | Invalid_argument _->None) in'),
    (VM, 4715, 'let reads_at=if opcode="parity" then Option.value ~default:read_sites (family ()) else read_sites in'),
    (VM, 4941, 'if not (fixed 0 g) then'),
    (VM, 4975, 'if site.reg<>"data" || not (contains_site l [] {reg="data";base=scalar 0;count=data_extent;top=None} site) then'),
    (VM, 4991, 'if List.length borrowed_sites>1 then'),
    (VM, 5047, 'let mdata=maintenance_data initial (mcontracts 0) in'),
    (VM, 5049, '{s with services=Array.mapi (fun i n->add 0 n (blocks*c.mc_load.(i))) s.services},'),
    (VM, 5051, 'let peak=add 0 (add 0 initial maintained) s.peak in'),
    (VM, 5059, 'let round=Z.add (z maintained_bits) s.cpk.(3) in'),
    (VM, 5060, 'let buffers=Z.mul window round and pauli=Z.mul (z 2) (z peak) in'),
    (VM, 5105, 'let vol=Z.add s.bvol (Z.mul (Z.of_int data_blocks) s.finish) in'),
    (VM, 5145, 'named round gadget on qubits of the data register. (Not checked: that every block gets a round,'),
    # the Python VM
    (PY, 34, "OPTIONAL_UNITS = {'classical_memory': 'bits', 'decoder_window_rounds': 'total'}"),
    (PY, 290, 'machine = fields(match[1], {**UNITS, **OPTIONAL_UNITS}, UNITS, line)'),
    (PY, 305, "SPEC_UNITS if name == 'program' else GADGET_SPEC_UNITS)"),
    (PY, 313, 'accepted, not read here.'),
    (PY, 324, 'this reader has no maintenance rule'),
    (PY, 357, "fail('SYNTAX', f'unknown top-level construct: {text[:100]}', line)"),
    (PY, 372, "if set(specs) - {'program', 'factory'} - gadgets.keys():"),
    (PY, 535, "match = re.fullmatch(key + r'=(.*?)(?="),
    (PY, 557, "arg, rest = expr(match[1], env, node.line), ''"),
    (PY, 599, "loop = re.fullmatch(r'for"),
    (PY, 613, "fail('UNSUPPORTED_CONTROL', f'unsupported statement: {node.text}', node.line)"),
    (PY, 696, "traffic = (op.arg if op.kind == 'parity' else len(op.reads)) + len(op.writes)"),
    (PY, 1039, "error('ROUTE_REQUIRED', 'two-qubit gate has no completed route for both operands')"),
    (PY, 1044, "needs_decode = op.kind in ('pauli_frame_update', 'parity') or ("),
    # the compiler (context for D4; not a VM)
    (AST, 649, 'let extraction_role name ='),
    (EXP, 71, 'let round_helper_info (n : string) : helper_kind option ='),
    (EXP, 991, 'let maintain_register ?phase ?wall (e : env) ~(code : Code.block) ~(count : idx) ~(data_base : idx)'),
    (EXP, 1071, '| _ when not !explicit_maintenance -> Skip'),
    (SCH, 138, 'let maintenance_services (m : M.t) ~(checks : int) ~(round : int) (peaks : int array) : int array ='),
    (SCH, 444, 'let background_reserve : int array option ref = ref None'),
    (SYSC, 823, 'if List.mem "reserve-maintenance" opts && maintain then begin'),
    (SYSC, 1451, '; before = [ "maintenance " ^ (if maintain then "background" else explicit_round ()) ]'),
]


def main() -> int:
    cache: dict[str, list[str]] = {}
    bad = 0
    for rel in dict.fromkeys(s[0] for s in SITES):
        raw = (REPO / rel).read_bytes()
        cache[rel] = raw.decode('utf-8', errors='replace').splitlines()
        print(f'sha1 {hashlib.sha1(raw).hexdigest()}  {rel}  ({len(cache[rel])} lines)')
    for rel, line, text in SITES:
        lines = cache[rel]
        if line <= len(lines) and text in lines[line - 1]:
            status = 'OK'
        else:
            hits = [i + 1 for i, l in enumerate(lines) if text in l]
            status = f'MOVED to {hits}' if hits else 'MISSING'
            bad += 1
        print(f'{status:8} {rel}:{line}  {text[:90]}')
    print(f'sites {len(SITES)}, not on the cited line {bad}')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.stdout.reconfigure(encoding='utf-8')
    raise SystemExit(main())
