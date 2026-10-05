#!/usr/bin/env python3
"""Construct GE2021 lookup data and its source-indexed ANF phase correction.

This is an untrusted data generator, not a quantum correctness certificate. The
QParamSpec contract must check its output. No factors or secret logarithm are
inputs. Exponent bit order is explicit because it must match the circuit's IQFT
convention. Physical lookup addresses always put exponent bits below source bits.
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import json
from pathlib import Path


ORDERS = ("little", "reversed-within-register")


def reverse_bits(value: int, width: int) -> int:
    return sum(((value >> bit) & 1) << (width - 1 - bit) for bit in range(width))


@dataclass(frozen=True)
class Parameters:
    modulus: int
    base: int
    base_inverse: int
    bits: int
    w_exp: int
    w_mul: int
    word_bits: int
    g_sep: int
    piece_len: int
    n_a: int
    num_mults: int
    exponent_order: str = "reversed-within-register"
    exponent_bits: int | None = None
    source_layout: str = "physical-pieces"

    @property
    def n_e(self) -> int:
        """Actual exponent length; the allocated last window may contain padding."""
        return (self.num_mults * self.w_exp if self.exponent_bits is None
                else self.exponent_bits)

    @property
    def pieces(self) -> int:
        return (self.bits + self.g_sep - 1) // self.g_sep

    @property
    def data_width(self) -> int:
        return (self.g_sep + self.piece_len + 1 if self.source_layout == 'folded-two-piece'
                else self.pieces * self.piece_len)

    @property
    def num_win_mul(self) -> int:
        return (self.data_width + self.w_mul - 1) // self.w_mul

    @property
    def address_width(self) -> int:
        return self.w_exp + self.w_mul

    @property
    def table_size(self) -> int:
        return 1 << self.address_width

    @property
    def blocks(self) -> int:
        return 2 * self.num_mults * self.num_win_mul

    def validate(self) -> None:
        positive = (self.bits, self.w_exp, self.w_mul, self.word_bits,
                    self.g_sep, self.piece_len, self.n_a, self.num_mults)
        if any(value <= 0 for value in positive):
            raise ValueError("All geometry and width parameters must be positive")
        if not 1 < self.base < self.modulus:
            raise ValueError("The public base must be a nonidentity residue: 1 < g < N")
        if not 0 < self.base_inverse < self.modulus:
            raise ValueError("The inverse must be a canonical residue: 0 < gInv < N")
        if self.base * self.base_inverse % self.modulus != 1:
            raise ValueError("gInv is not the modular inverse of g")
        if self.modulus > 1 << self.word_bits:
            raise ValueError("The lookup word cannot hold all canonical residues")
        if self.g_sep > self.piece_len:
            raise ValueError("pieceLen must include every gSep data bit")
        if self.word_bits > self.g_sep * self.pieces:
            raise ValueError("The output width exceeds the source segmented addend layout")
        if not self.n_a < self.n_e <= self.num_mults * self.w_exp:
            raise ValueError("The exponent split must have two nonempty registers within storage")
        if self.num_mults != (self.n_e + self.w_exp - 1) // self.w_exp:
            raise ValueError("The allocated exponent windows must cover exactly the actual length")
        if self.exponent_order not in ORDERS:
            raise ValueError(f"exponent_order must be one of {ORDERS}")
        if self.source_layout not in ('physical-pieces','folded-two-piece'):
            raise ValueError('Unknown source layout')
        if self.source_layout == 'folded-two-piece' and not (
                self.bits == 2*self.g_sep and 0 < self.piece_len-self.g_sep <= self.g_sep):
            raise ValueError('Folded layout requires two equal data pieces and a short positive runway')


def source_window_value(params: Parameters, window: int, value: int) -> int:
    """Decode physical piece bits; the final partial window has zero padding.

    Consecutive pieces have radix 2^gSep, while each piece stores pieceLen bits.
    Runway bits can overlap the logical weights of the following piece. Ignoring
    that overlap would generate an incorrect table when pieceLen > gSep.
    """
    result = 0
    for bit in range(params.w_mul):
        physical = window * params.w_mul + bit
        if physical < params.data_width:
            if params.source_layout == 'folded-two-piece':
                logical = physical if physical < params.g_sep+params.piece_len else params.piece_len
            else:
                logical = physical // params.piece_len * params.g_sep
                logical += physical % params.piece_len
            result += ((value >> bit) & 1) << logical
    return result


def multiplier(params: Parameters, multiplication: int, exp_window: int,
               inverse: bool = False) -> int:
    """Multiply both register contributions when a window crosses their split.

    Bit weights belong to each *actual* register, independently of window
    boundaries. Bits beyond n_e are ignored even in unreachable table entries;
    the circuit must initialize and preserve those padding wires at zero.
    """
    if not 0 <= multiplication < params.num_mults:
        raise ValueError("Exponent window index is outside the allocated windows")
    if not 0 <= exp_window < 1 << params.w_exp:
        raise ValueError("Exponent digit does not fit the lookup window")
    exponents = [0, 0]
    for bit in range(params.w_exp):
        physical = multiplication * params.w_exp + bit
        if physical >= params.n_e:
            continue
        register = int(physical >= params.n_a)
        start, end = ((0, params.n_a) if register == 0 else (params.n_a, params.n_e))
        weight = (end - 1 - physical if params.exponent_order == "reversed-within-register"
                  else physical - start)
        exponents[register] += ((exp_window >> bit) & 1) << weight
    first, second = ((params.base_inverse, params.base) if inverse
                     else (params.base, params.base_inverse))
    return (pow(first, exponents[0], params.modulus)
            * pow(second, (params.modulus + 1) * exponents[1], params.modulus)
            % params.modulus)


def block_offset(params: Parameters, multiplication: int, pass_index: int,
                 source_window: int) -> int:
    return ((2 * multiplication + pass_index) * params.num_win_mul
            + source_window) * params.table_size


def build_truth(params: Parameters) -> list[int]:
    params.validate()
    truth: list[int] = []
    exp_mask = (1 << params.w_exp) - 1
    for multiplication in range(params.num_mults):
        for pass_index in range(2):
            for window in range(params.num_win_mul):
                for address in range(params.table_size):
                    exponent = address & exp_mask
                    source = address >> params.w_exp
                    factor = multiplier(params, multiplication, exponent, bool(pass_index))
                    if pass_index:
                        factor = -factor
                    truth.append(factor * source_window_value(params, window, source)
                                 % params.modulus)
    return truth


def build_phase(params: Parameters, truth: list[int]) -> dict[int, int]:
    """Fast Boolean Moebius transform, packed at the actual sparse source offsets."""
    params.validate()
    if len(truth) != params.blocks * params.table_size:
        raise ValueError("Truth table length does not match the lookup block layout")
    if any(value < 0 or value >= 1 << params.word_bits for value in truth):
        raise ValueError("A truth-table word does not fit the lookup output")
    low_count = 1 << (params.address_width // 2)
    high_count = 1 << (params.address_width - params.address_width // 2)
    phase: dict[int, int] = {}
    for block in range(params.blocks):
        offset = block * params.table_size
        for output_bit in range(params.word_bits):
            coefficients = [(truth[offset + a] >> output_bit) & 1
                            for a in range(params.table_size)]
            for bit in range(params.address_width):
                for selector in range(params.table_size):
                    if selector & (1 << bit):
                        coefficients[selector] ^= coefficients[selector ^ (1 << bit)]
            for low in range(low_count):
                index = offset * (params.word_bits * low_count) + output_bit * low_count + low
                phase[index] = sum(coefficients[low + low_count * high] << high
                                   for high in range(high_count))
    return phase


def verify_tables(params: Parameters, truth: list[int], phase: dict[int, int]) -> dict[str, int]:
    """Check arithmetic entries and independently evaluate every phase polynomial."""
    expected = build_truth(params)
    if truth != expected:
        raise ValueError("The truth table disagrees with the modular arithmetic contract")
    low_count = 1 << (params.address_width // 2)
    high_count = 1 << (params.address_width - params.address_width // 2)
    phase_checks = 0
    for block in range(params.blocks):
        offset = block * params.table_size
        for output_bit in range(params.word_bits):
            for low in range(low_count):
                index = offset * (params.word_bits * low_count) + output_bit * low_count + low
                if index not in phase or not 0 <= phase[index] < 1 << high_count:
                    raise ValueError(f"Missing or out-of-range phase word at {index}")
            for address in range(params.table_size):
                parity = 0
                for low in range(low_count):
                    index = offset * (params.word_bits * low_count) + output_bit * low_count + low
                    for high in range(high_count):
                        selector = low + low_count * high
                        if selector & address == selector:
                            parity ^= (phase[index] >> high) & 1
                if parity != (truth[offset + address] >> output_bit) & 1:
                    raise ValueError(f"Wrong phase polynomial in block {block}, bit {output_bit}")
                phase_checks += 1
    return {"truth_words": len(truth), "used_phase_words": len(phase),
            "phase_array_extent": max(phase, default=-1) + 1, "phase_checks": phase_checks}


def fixture(order: str) -> Parameters:
    """N=15, no-wrap coset geometry bits=5/cm=1, one contiguous data piece."""
    return Parameters(15, 2, 8, 5, 1, 1, 5, 5, 5, 5, 6, order)


def budget_fixture() -> Parameters:
    """Historical N=15 padding fixture; its order fails the current noncollision guard."""
    return Parameters(15, 2, 8, 23, 1, 1, 4, 23, 23, 5, 6)


def source_fixture() -> Parameters:
    """N=437 data for the current source's finite arithmetic input guards."""
    return Parameters(437, 2, 219, 28, 1, 1, 9, 28, 28, 7, 8)


def compact_single_bit_factors(params: Parameters, truth: list[int]) -> dict[str, object]:
    """Represent single-bit, one-piece lookup tables using two factors per multiplication."""
    if (params.w_exp, params.w_mul, params.g_sep, params.piece_len) != (
            1, 1, params.bits, params.bits):
        raise ValueError("Compact factors require one-bit windows and one contiguous piece")
    factors = [((-1 if inv else 1) * multiplier(params, m, 1, bool(inv))) % params.modulus
               for m in range(params.num_mults) for inv in range(2)]
    for m in range(params.num_mults):
        for inv in range(2):
            for k in range(params.num_win_mul):
                offset = block_offset(params, m, inv, k)
                for a in range(4):
                    coefficient = factors[2 * m + inv] if a % 2 else (
                        params.modulus - 1 if inv else 1)
                    expected = 0 if a < 2 else coefficient * pow(2, k, params.modulus) % params.modulus
                    assert truth[offset + a] == expected
    return {"e_one_factors_m_major_pass_minor": factors,
            "e_zero_forward_factor": 1, "e_zero_inverse_pass_factor": params.modulus - 1,
            "source_block": "b = i // 4; m = b // (2*numWinMul); pass = (b // numWinMul) % 2; k = b % numWinMul",
            "source_address": "a = i % 4, exponent digit a%2, source digit a//2",
            "T_at": "0 if a < 2 else (coefficient(m,pass,a%2) * 2^k) % N",
            "expanded_truth_words_checked": len(truth)}


def source_fixture_guards() -> dict[str, object]:
    """Check the fixed witness's scalar guards; these computations remain untrusted data."""
    params = source_fixture()
    cm, eh_m, eh_l, eh_d = 19, 6, 1, 42
    span = (1 << params.n_a) + eh_d * ((1 << eh_l) - 1)
    assert 1024 * params.blocks <= 1 << cm
    assert params.modulus * (1 << cm) <= 1 << params.bits
    assert all(pow(params.base, t, params.modulus) != 1 for t in range(1, span))
    assert all(pow(params.base, t, params.modulus) != 1 for t in range(1, 198))
    assert pow(params.base, 198, params.modulus) == 1
    return {"cm": cm, "ehM": eh_m, "ehL": eh_l, "ehD": eh_d,
            "factorization_witness": [19, 23], "noncollision_span": span,
            "nonidentity_powers_checked": span - 1, "multiplicative_order": 198,
            "K": params.blocks, "scaled_additions": 1024 * params.blocks,
            "padding_space": 1 << cm,
            "status": "Scalar computations passed; the parsed Lean precondition must certify them"}


def inverse_setup(params: Parameters) -> dict[str, object]:
    """Keep the coset inverse modulo 2^bits distinct from the base inverse modulo N."""
    params.validate()
    binary_modulus = 1 << params.bits
    source_inverse = pow(params.modulus, -1, binary_modulus) if params.modulus % 2 else None
    if source_inverse is not None:
        assert params.modulus * source_inverse % binary_modulus == 1
    return {"Ninv": source_inverse, "Ninv_modulus": binary_modulus,
            "Ninv_relation": "N*Ninv mod 2^bits = 1",
            "Ninv_status": "available" if source_inverse is not None else "unavailable: N is even",
            "gInv": params.base_inverse, "gInv_modulus": params.modulus,
            "gInv_relation": "g*gInv mod N = 1"}


def compact_budget_templates(params: Parameters, truth: list[int],
                             phase: dict[int, int]) -> dict[str, object]:
    """Compress the fixed N=15 witness and check every expanded source-table word."""
    if params != budget_fixture():
        raise ValueError("The compact templates are specific to the N=15 budget fixture")
    representatives = (0, 3, 4)
    class_by_m = (0, 0, 0, 1, 2, 0)
    truth_template: list[int] = []
    phase_template: list[int] = []
    for multiplication in representatives:
        for pass_index in range(2):
            for window in range(4):
                offset = block_offset(params, multiplication, pass_index, window)
                truth_template.extend(truth[offset:offset + 4])
                phase_template.extend(phase[offset * 8 + index] for index in range(8))
    for multiplication in range(params.num_mults):
        for pass_index in range(2):
            for window in range(params.num_win_mul):
                cls = class_by_m[multiplication]
                template_block = (2 * cls + pass_index) * 4 + window % 4
                offset = block_offset(params, multiplication, pass_index, window)
                assert truth[offset:offset + 4] == truth_template[4 * template_block:
                                                                4 * template_block + 4]
                assert [phase[offset * 8 + index] for index in range(8)] == (
                    phase_template[8 * template_block:8 * template_block + 8])
    return {"class_by_m": list(class_by_m), "class_names": ["identity", "multiply4", "multiply2"],
            "source_window_period": 4, "T": truth_template, "Tbar": phase_template,
            "template_block": "(2 * class_by_m[m] + pass) * 4 + k % 4",
            "T_template_index": "4 * template_block + a",
            "Tbar_template_index": "8 * template_block + 2 * i + lo",
            "Tbar_source_index": "32 * ((2 * m + pass) * 23 + k) + 2 * i + lo",
            "expanded_truth_words_checked": len(truth),
            "expanded_phase_words_checked": len(phase)}


def check_exponent_product(params: Parameters, truth: list[int]) -> int:
    """Compare physical-window tables to an independently decoded whole exponent."""
    assignments = 1 << (params.num_mults * params.w_exp)
    for physical in range(assignments):
        first = physical % (1 << params.n_a)
        second = (physical >> params.n_a) % (1 << (params.n_e - params.n_a))
        if params.exponent_order == "reversed-within-register":
            first = reverse_bits(first, params.n_a)
            second = reverse_bits(second, params.n_e - params.n_a)
        product = 1
        for multiplication in range(params.num_mults):
            digit = physical >> (multiplication * params.w_exp) & ((1 << params.w_exp) - 1)
            index = block_offset(params, multiplication, 0, 0)
            product *= truth[index + digit + (1 << params.w_exp)]
        expected = pow(params.base, first, params.modulus)
        expected *= pow(params.base_inverse, (params.modulus + 1) * second, params.modulus)
        assert product % params.modulus == expected % params.modulus
    return assignments


def self_test() -> dict[str, object]:
    cases = []
    for order in ORDERS:
        params = fixture(order)
        assert inverse_setup(params)["Ninv"] == 15
        truth = build_truth(params)
        phase = build_phase(params, truth)
        stats = verify_tables(params, truth, phase)
        pair_checks = 0
        for multiplication in range(params.num_mults):
            for exponent in range(1 << params.w_exp):
                for initial in range(params.modulus):
                    def apply_pass(value: int, pass_index: int) -> int:
                        return sum(truth[block_offset(params, multiplication, pass_index, k)
                                         + exponent + (1 << params.w_exp)
                                         * ((value >> (k * params.w_mul))
                                            % (1 << params.w_mul))]
                                   for k in range(params.num_win_mul)) % params.modulus
                    result = apply_pass(initial, 0)
                    assert result == initial * multiplier(params, multiplication, exponent) % 15
                    assert (initial + apply_pass(result, 1)) % 15 == 0
                    pair_checks += 1
        assignments = check_exponent_product(params, truth)
        assert truth[1 << params.w_exp] == 1
        least_window = 0 if order == "little" else params.n_a // params.w_exp - 1
        forward = block_offset(params, least_window, 0, 0)
        backward = block_offset(params, least_window, 1, 0)
        assert truth[forward:forward + 4] == [0, 0, 1, 2]
        assert truth[backward:backward + 4] == [0, 0, 14, 7]
        bad_phase = dict(phase)
        bad_phase[0] ^= 1
        try:
            verify_tables(params, truth, bad_phase)
        except ValueError:
            pass
        else:
            raise AssertionError("A phase-table mutation escaped verification")
        for bad_truth in ([0] * len(truth), truth[:backward + 3] + [8]
                          + truth[backward + 4:]):
            try:
                verify_tables(params, bad_truth, phase)
            except ValueError:
                pass
            else:
                raise AssertionError("A wrong arithmetic table escaped verification")
        wide = Parameters(15, 2, 8, 5, 2, 1, 5, 5, 5, 4, 3, order)
        wide_truth = build_truth(wide)
        wide_assignments = check_exponent_product(wide, wide_truth)
        verify_tables(wide, wide_truth, build_phase(wide, wide_truth))
        cases.append({"order": order, **stats, "inverse_pair_checks": pair_checks,
                      "exponent_assignment_checks": assignments,
                      "two_bit_window_assignment_checks": wide_assignments,
                      "corrupted_arithmetic_and_phase_tables": "rejected"})
    runway = Parameters(15, 2, 8, 4, 1, 2, 4, 2, 3, 5, 6, "little")
    assert [source_window_value(runway, 1, y) for y in range(4)] == [0, 4, 4, 8]
    partial = Parameters(15, 2, 8, 5, 1, 2, 5, 5, 5, 5, 6, "little")
    assert [source_window_value(partial, 2, y) for y in range(4)] == [0, 16, 0, 16]
    for params in (runway, partial):
        truth = build_truth(params)
        verify_tables(params, truth, build_phase(params, truth))
    params = budget_fixture()
    assert inverse_setup(params)["Ninv"] == 7270127
    even = Parameters(6, 5, 5, 3, 1, 1, 3, 3, 3, 1, 2)
    assert inverse_setup(even)["Ninv"] is None
    truth = build_truth(params)
    phase = build_phase(params, truth)
    budget_checks = verify_tables(params, truth, phase)
    templates = compact_budget_templates(params, truth, phase)
    assert 1024 * params.blocks <= 1 << 19
    assert params.modulus * (1 << 19) <= 1 << params.bits
    current = source_fixture()
    assert inverse_setup(current)["Ninv"] == 262907037
    current_truth = build_truth(current)
    current_phase = build_phase(current, current_truth)
    current_checks = verify_tables(current, current_truth, current_phase)
    current_factors = compact_single_bit_factors(current, current_truth)
    return {"fixtures": cases, "runway_and_partial_window_checks": "passed",
            "budget_fixture": {**budget_checks, "cm": 19, "lookup_additions": params.blocks,
                               "truth_template_words": len(templates["T"]),
                               "phase_template_words": len(templates["Tbar"]),
                               "source_status": "Historical arithmetic fixture; noncollision guard fails"},
            "current_source_fixture": {**current_checks,
                "factor_count": len(current_factors["e_one_factors_m_major_pass_minor"]),
                "source_guards": source_fixture_guards()}}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("self-test", help="Run finite arithmetic, phase, and layout regressions")
    build = commands.add_parser("build", help="Write source-indexed table data as JSON")
    for name in ("modulus", "base", "base-inverse", "bits", "w-exp", "w-mul", "word-bits",
                 "g-sep", "piece-len", "n-a", "num-mults"):
        build.add_argument("--" + name, type=int, required=True)
    build.add_argument("--exponent-order", choices=ORDERS, default="reversed-within-register",
                       help="Default matches the parsed GE2021 IQFT's input bit order")
    build.add_argument("--exponent-bits", type=int,
                       help="Actual combined exponent length; defaults to complete windows")
    build.add_argument("--source-layout",choices=('physical-pieces','folded-two-piece'),
                       default='physical-pieces',help='Source control-word representation')
    build.add_argument("--output", type=Path, required=True)
    build.add_argument("--compact", action="store_true",
                       help="Write scalar factor data instead of full tables for one-bit single-piece inputs")
    args = parser.parse_args()
    if args.command == "self-test":
        print(json.dumps(self_test(), indent=2))
        return
    params = Parameters(**{key: getattr(args, key) for key in Parameters.__dataclass_fields__})
    truth = build_truth(params)
    phase = build_phase(params, truth)
    checks = verify_tables(params, truth, phase)
    artifact = {"parameters": asdict(params), "derived": {
        "numWinMul": params.num_win_mul, "tSize": params.table_size},
        "T": truth, "Tbar": {str(k): v for k, v in sorted(phase.items())},
        "unused_Tbar_default": 0, "checks": checks,
        "source_inverse_setup": inverse_setup(params),
        "certificate": "Untrusted data; check against the parsed QParamSpec contract"}
    if params == budget_fixture():
        artifact["compact_templates"] = compact_budget_templates(params, truth, phase)
        artifact["padding_budget"] = {"cm": 19, "K": params.blocks,
                                      "scaled_additions": 1024 * params.blocks,
                                      "padding_space": 1 << 19}
        artifact["source_status"] = "Historical arithmetic fixture; current noncollision guard fails"
    elif params in (fixture(order) for order in ORDERS):
        artifact["source_status"] = "Historical table fixture; padding budget and noncollision guard fail"
    if args.compact:
        artifact["compact_factors"] = compact_single_bit_factors(params, truth)
        del artifact["T"]
        del artifact["Tbar"]
        artifact["phase_construction"] = "Source-indexed Boolean ANF, computed from T by build_phase"
    if params == source_fixture():
        artifact["source_guards"] = source_fixture_guards()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(artifact, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(checks, indent=2))


if __name__ == "__main__":
    main()
