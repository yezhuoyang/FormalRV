"""Untrusted finite scan of the existing ideal-modular diagnostic control."""

import json
import math
from pathlib import Path
import time

from ge2021_success_diagnostic import ideal_modular_success


def main():
    rows = []
    minima = []
    started = time.monotonic()
    output = Path(__file__).with_suffix(".json")
    for p, q in [(3, 5), (3, 7), (5, 7), (5, 11), (7, 11), (11, 13)]:
        modulus, d = p * q, p + q
        local = []
        for base in range(2, modulus):
            if math.gcd(base, modulus) != 1:
                continue
            order = 1
            residue = base % modulus
            while residue != 1:
                residue = residue * base % modulus
                order += 1
            for ell in range(1, 5):
                success = ideal_modular_success(modulus, base, d, ell)
                row = {"N": modulus, "p": p, "q": q, "g": base,
                       "order": order, "ehD": d, "ehM": d.bit_length(),
                       "ehL": ell, "success": success}
                rows.append(row)
                local.append(row)
                if success < 1 / 16 - 1e-9:
                    result = {"status": "UNTRUSTED FINITE DIAGNOSTIC, NOT A PROOF",
                              "stopped_on_counterexample": True, "counterexample": row,
                              "cases": rows}
                    output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
                    print(json.dumps(result), flush=True)
                    return
        minimum = min(local, key=lambda row: row["success"])
        minima.append({"N": modulus, "case_count": len(local), "minimum": minimum})
        print(json.dumps(minima[-1]), flush=True)
    result = {"status": "UNTRUSTED FINITE DIAGNOSTIC, NOT A PROOF",
              "stopped_on_counterexample": False,
              "elapsed_seconds": time.monotonic() - started,
              "case_count": len(rows), "minimum": min(rows, key=lambda row: row["success"]),
              "modulus_minima": minima, "cases": rows}
    output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({key: value for key, value in result.items() if key != "cases"}), flush=True)


if __name__ == "__main__":
    main()
