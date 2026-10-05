"""Untrusted finite diagnostic of the single-piece GE arithmetic and Fourier event.

This is not the Lean semantics or a proof. It evaluates the classical permutation
specified by the source's single-piece additions using the shared table generator.
It assumes correct coherent lookup/unlookup and traces BOTH final data words. It
does not assume that the old source coset register is cleared after multiplication.
"""

from __future__ import annotations

import importlib.util
import json
import math
from pathlib import Path
import sys

import numpy as np


REPO = Path(__file__).resolve().parents[3]
spec = importlib.util.spec_from_file_location("ge2021_tables", REPO / "scripts/generators/ge2021_tables.py")
tables = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = tables
spec.loader.exec_module(tables)


def diagnose(modulus: int, base: int, cm: int, d: int, ell: int = 1) -> dict[str, object]:
    m = d.bit_length()
    n_a = m + ell
    total = n_a + ell
    bits = modulus.bit_length() + cm
    params = tables.Parameters(modulus, base, pow(base, -1, modulus), bits,
                               1, 1, bits, bits, bits, n_a, total)
    truth = np.asarray(tables.build_truth(params), dtype=np.int64)
    assert modulus * (1 << cm) <= 1 << bits
    modulus2 = 1 << bits
    qa, qb = 1 << n_a, 1 << ell
    cosets = 1 << cm
    initial_x = np.repeat(1 + modulus * np.arange(cosets, dtype=np.int64), cosets)
    initial_y = np.tile(modulus * np.arange(cosets, dtype=np.int64), cosets)
    assert np.all(initial_x < modulus2) and np.all(initial_y < modulus2)
    # A lookup pass preserves its source word, so add its windows in any order.
    add = np.zeros((total, 2, 2, modulus2), dtype=np.int64)
    possible_words = np.arange(modulus2)
    for multiplication in range(total):
        for pass_index in range(2):
            for exponent in range(2):
                for window in range(params.num_win_mul):
                    offset = tables.block_offset(params, multiplication, pass_index, window)
                    add[multiplication, pass_index, exponent] += truth[
                        offset + exponent + 2 * ((possible_words >> window) & 1)]
    keys = []
    for physical in range(qa * qb):
        data = [initial_x.copy(), initial_y.copy()]
        for multiplication in range(total):
            exponent = (physical >> multiplication) & 1
            for pass_index in range(2):
                source = (multiplication + pass_index) % 2
                target = 1 - source
                data[target] = (data[target]
                                + add[multiplication, pass_index, exponent, data[source]]) % modulus2
        key = data[0] + modulus2 * data[1]
        assert np.unique(key).size == cosets * cosets, "A reversible path merged input basis states"
        keys.append(key)
    labels, group = np.unique(np.concatenate(keys), return_inverse=True)
    physical = np.repeat(np.arange(qa * qb), cosets * cosets)
    logical_a = np.asarray([tables.reverse_bits(int(e % qa), n_a) for e in physical])
    logical_b = np.asarray([tables.reverse_bits(int(e // qa), ell) for e in physical])
    probabilities = np.zeros((qa, qb))
    # Bound diagnostic workspace while retaining coherence within each complete data fibre.
    batch = max(1, (1 << 20) // (qa * qb))
    for start in range(0, labels.size, batch):
        end = min(start + batch, labels.size)
        selected = (start <= group) & (group < end)
        amplitudes = np.zeros((end - start, qa, qb), dtype=np.complex128)
        np.add.at(amplitudes, (group[selected] - start, logical_a[selected], logical_b[selected]),
                  1 / math.sqrt(qa * qb * cosets * cosets))
        # FFT has the source IQFT's negative phase sign; inputs were separately reversed above.
        fourier = np.fft.fft2(amplitudes, axes=(1, 2)) / math.sqrt(qa * qb)
        probabilities += np.sum(np.abs(fourier) ** 2, axis=0)
    success = 0.0
    for j in range(1, qa):
        for k in range(qb):
            residue = (d * j + (1 << m) * k) % qa
            if min(residue, qa - residue) <= (1 << (m - 2)):
                success += probabilities[j, k]
    total_mass = float(np.sum(probabilities))
    assert abs(total_mass - 1) < 1e-9
    if (modulus, base, cm, ell) == (21, 2, 1, 3):
        # Independently sum event amplitudes directly, without using an FFT.
        direct = 0.0
        for j in range(1, qa):
            for k in range(qb):
                residue = (d * j + (1 << m) * k) % qa
                if min(residue, qa - residue) > (1 << (m - 2)):
                    continue
                phase = np.exp(-2j * np.pi * (logical_a * j / qa + logical_b * k / qb))
                phase /= qa * qb * cosets
                re = np.bincount(group, weights=phase.real, minlength=labels.size)
                im = np.bincount(group, weights=phase.imag, minlength=labels.size)
                direct += np.sum(re * re + im * im)
        assert abs(direct - success) < 1e-10, (direct, success)
    return {"N": modulus, "g": base, "cm": cm, "bits": bits,
            "ehD": d, "ehM": m, "ehL": ell, "nA": n_a,
            "success": float(success), "zero_first_word": float(probabilities[0].sum()),
            "normalization": total_mass, "final_both_data_labels": int(labels.size),
            "below_eighth": bool(success < 0.125 - 1e-9)}


def ideal_modular_success(modulus: int, base: int, d: int, ell: int) -> float:
    """Control calculation: exact modular oracle, independent of the addition tables."""
    m = d.bit_length()
    qa, qb = 1 << (m + ell), 1 << ell
    amplitudes = np.zeros((modulus, qa, qb), dtype=np.complex128)
    inverse_second = pow(pow(base, -1, modulus), modulus + 1, modulus)
    for a in range(qa):
        for b in range(qb):
            label = pow(base, a, modulus) * pow(inverse_second, b, modulus) % modulus
            amplitudes[label, a, b] = 1 / math.sqrt(qa * qb)
    fourier = np.fft.fft2(amplitudes, axes=(1, 2)) / math.sqrt(qa * qb)
    probabilities = np.sum(np.abs(fourier) ** 2, axis=0)
    return float(sum(probabilities[j, k] for j in range(1, qa) for k in range(qb)
                     if min((d * j + (1 << m) * k) % qa,
                            qa - (d * j + (1 << m) * k) % qa) <= (1 << (m - 2))))


if __name__ == "__main__":
    rows = []
    for modulus, d, cms in [(15, 8, [1, 2, 3, 4]), (21, 10, [1, 2]), (35, 12, [1])]:
        for cm in cms:
            for base in range(2, modulus):
                if math.gcd(base, modulus) == 1:
                    row = diagnose(modulus, base, cm, d)
                    rows.append(row)
                    print(json.dumps(row), flush=True)
    for modulus, base, d in [(15, 2, 8), (21, 2, 10), (21, 4, 10), (35, 2, 12)]:
        for ell in [2, 3, 4]:
            row = diagnose(modulus, base, 1, d, ell)
            row["ideal_modular_success"] = ideal_modular_success(modulus, base, d, ell)
            rows.append(row)
            print(json.dumps(row), flush=True)
    for cm in [2, 3, 4]:
        row = diagnose(21, 2, cm, 10, 3)
        row["ideal_modular_success"] = ideal_modular_success(21, 2, 10, 3)
        rows.append(row)
        print(json.dumps(row), flush=True)
    output = Path(__file__).with_name("ge2021_success_diagnostic.json")
    output.write_text(json.dumps({"status": "UNTRUSTED FINITE DIAGNOSTIC, NOT A PROOF",
                                 "cases": rows}, indent=2) + "\n", encoding="utf-8")
