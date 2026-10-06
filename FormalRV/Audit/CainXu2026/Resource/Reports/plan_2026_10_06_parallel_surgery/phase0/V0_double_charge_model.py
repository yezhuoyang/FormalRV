"""V0_double_charge_model.py: the size of the double charge of decision D4, and the decode rules, as arithmetic.

Phase 0, item V0 of plan_2026_10_06_parallel_surgery.  Read-only, integers only, no file is read.
Every number this script prints is MODEL: arithmetic on the QUOTED inputs below with the OCaml VM's rules
copied by hand (the rule and its code site are named beside each figure).  Nothing here was compiled or run
through a VM.

usage:  python <this file>
memory: a few integers.  time: under a second.
"""
from __future__ import annotations

# QUOTED inputs -----------------------------------------------------------------------------------------
# notes/REVIEW_compiler-feasibility.md:104 (the installed CainXu2026 listing header, lines 169-170)
BLOCK_QUBITS, MEASURE_QUBITS, ROUND_NS = 5278, 3822, 951_000
# DESIGN_parallel_surgery.md:53-54 and :102-103 (one ZZ window of 64 two-body products on LP24, MODEL there)
BOUND_BLOCKS = 65
ROWS_M1, BITS_M1, ANCILLA_M1, NEW_CHECKS_M1 = 260_775, 6_276_955, 18_355, 12_345
ROWS_M24, BITS_M24, ANCILLA_M24 = 966_875, 23_929_455, 724_455
ROUNDS = 24
# Resource/System/Full/CainXu2026.machine:1 (MACH)
MACH = dict(decoder_latency_ns=1_000_000, classical_data_bandwidth=1_000_000, pauli_frame_update_ns=1_000)
# decoder_bandwidth of the two other papers' machine files, used ONLY as illustrations of the rule:
# Gidney2025/Resource/Inputs/Paper/paper.machine:1 and GidneyEkera2021/.../paper_route100.machine:1
ILLUSTRATION_BW = {'624 bits/us (the Gidney2025 machine value)': 624, '728 bits/us (the GE2021 machine value)': 728}


def ceil_div(a: int, b: int) -> int:
    return -(-a // b)


def rate(count: int, duration_ns: int) -> int:
    """resource_vm.ml:78  `rate line count duration = ceil (1000*count / duration)`  (per us)."""
    return ceil_div(1000 * count, duration_ns)


def decode_job(bits: int, latency: int, bw: int | None) -> int:
    """resource_vm.ml:3061-3066: the duration of a decode of `bits` bits (the maintenance-contract rule)."""
    if bits == 0:
        return 0
    if bw is None:
        return latency
    need = ceil_div(1000 * bits, bw)
    return latency if need <= latency else need + latency


def section(title: str) -> None:
    print()
    print(title)
    print('-' * len(title))


def main() -> None:
    print('All figures below are MODEL (see the module text). Inputs are QUOTED from the files named in the source.')

    section('1. Background mode, OCaml VM: what one window of 65 bound blocks is charged')
    base_mq = BOUND_BLOCKS * MEASURE_QUBITS
    data = BOUND_BLOCKS * BLOCK_QUBITS
    assert base_mq + NEW_CHECKS_M1 == ROWS_M1, 'the design row count is base rows + new checks'
    print(f'data qubits of the bound blocks            {BOUND_BLOCKS} x {BLOCK_QUBITS} = {data}')
    print(f'background measure qubits (kept charged)   {BOUND_BLOCKS} x {MEASURE_QUBITS} = {base_mq}')
    for label, rows, anc in (('m = 1', ROWS_M1, ANCILLA_M1), ('m = 24', ROWS_M24, ANCILLA_M24)):
        once = data + anc + rows
        twice = once + base_mq
        print(f'[{label}] merged round: one check qubit per row {rows}; system ancilla {anc}')
        print(f'[{label}] qubits charged, base reservation kept   {twice}')
        print(f'[{label}] qubits charged, base reservation lifted {once}')
        print(f'[{label}] over-charge {base_mq} qubits = {100 * base_mq / once:.1f}% of the lifted figure '
              f'(factor {twice / once:.3f})')
        print(f'[{label}] rows per round charged {base_mq} (reservation) + {rows} (listed) = {base_mq + rows}: '
              f'factor {(base_mq + rows) / rows:.3f} on the services that follow the row count')
    print(f'base rounds counted and not run, per window  {BOUND_BLOCKS} blocks x {ROUNDS} rounds = {BOUND_BLOCKS * ROUNDS} '
          f'block-rounds (the location counter block_rounds, resource_vm.ml:5105-5116)')
    print(f'least classical rate of one block contract   ceil(1000 x {MEASURE_QUBITS} / {ROUND_NS}) = '
          f'{rate(MEASURE_QUBITS, ROUND_NS)} bits/us (sysc_schedule.ml:138-145: max(rate checks round, measured peak))')
    print('runtime: unchanged in both cases. Neither VM gives background maintenance a duration or a qubit lock.')

    section('2. The decode of the merged band under the OCaml statement rule (resource_vm.ml:4648-4667)')
    lat = MACH['decoder_latency_ns']
    for label, bits in (('m = 1', BITS_M1), ('m = 24', BITS_M24)):
        print(f'[{label}] {bits} bits on MACH (no decoder_bandwidth): duration {lat} ns, 1 decoder, classical '
              f'{rate(bits, lat)} bits/us of {MACH["classical_data_bandwidth"]}')
    print('On MACH the job does not grow with the band: the uniform reaction time of design section 0, by the code.')
    window_ns = ROUNDS * ROUND_NS
    print(f'window at the base round: {ROUNDS} x {ROUND_NS} = {window_ns} ns')
    for name, bw in ILLUSTRATION_BW.items():
        for label, bits in (('m = 1', BITS_M1), ('m = 24', BITS_M24)):
            need = ceil_div(1000 * bits, bw)
            print(f'[illustration, decoder_bandwidth {name}] [{label}] least input_ns {need} ns; '
                  f'job {need + lat} ns = {(need + lat) / window_ns:.2f} windows; without input_ns >= that: DECODER_THROUGHPUT')
    print('The rule is linear in the bits and uses one decoder. A cost that grows faster than linearly is not in either VM.')

    section('3. decode_batch_rounds of the base contract (resource_vm.ml:3041-3077), for reference')
    print('rule: least decoders k, then least batch r, with job(r x measure_qubits) <= k x r x round; r <= decoder_window_rounds')
    for name, bw in [('none (MACH)', None), *ILLUSTRATION_BW.items()]:
        k = 1
        r = next(r for r in range(1, 10_000) if decode_job(r * MEASURE_QUBITS, lat, bw) <= k * r * ROUND_NS)
        print(f'[decoder_bandwidth {name}] k = {k}: least r = {r} (job {decode_job(r * MEASURE_QUBITS, lat, bw)} ns '
              f'<= {k * r * ROUND_NS} ns); the machine must then declare decoder_window_rounds >= {r}')
    print('MACH declares no decoder_window_rounds: a CainXu listing with decode_batch_rounds is refused (MAINTENANCE_DECODE).')

    section('4. A record parity of N bits (resource_vm.ml:4569, :4633-4634, :4664)')
    d = MACH['pauli_frame_update_ns']
    cap = MACH['classical_data_bandwidth'] * d // 1000 - 1
    print(f'duration {d} ns; classical rate ceil(1000 x (N + 1) / {d}) bits/us; largest N alone on MACH: {cap}')
    for n in (124, 1532, 4519):
        print(f'N = {n}: {rate(n + 1, d)} bits/us; 64 such parities at once: {64 * rate(n + 1, d)} bits/us')
    print('N = 124 and 1532 are the least and largest weights of an outcome subset for one LP24 row (notes/REVIEW_compiler-feasibility.md:174, QUOTED);')
    print('4519 is the row count of the Z, t = 64, one-block system (DESIGN_parallel_surgery.md:101, QUOTED).')
    print('A family of more than 4096 terms is timed by its read hull, not by its mask (resource_vm.ml:4710).')


if __name__ == '__main__':
    main()
