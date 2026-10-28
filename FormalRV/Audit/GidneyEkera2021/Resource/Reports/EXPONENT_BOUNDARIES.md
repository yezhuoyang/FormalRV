# Staged GE2021 exponent-window repair

The candidate uses the paper's two exponent registers of **2026 and 1003 bits**,
within **606 five-bit lookup windows**. The last allocated bit stays zero.
It fixes two of the five identified paper-point entry conflicts on top of the
[shared-workspace candidate](WORKSPACE_REUSE.md). Canonical program files remain
unchanged while other tasks build their source-bound proofs. **No full-paper
resource admission or new formal proof is claimed.**

The primary source is the `eh_rsa` function in `anc/estimate_costs.py` of the paper's source
(arXiv:1905.09749):
`ehM=1023`, `ehL=1003`, `nA=ehM+ehL=2026`, and `nE=ehM+2*ehL=3029`.
The audit extracts these values from that function, and records its SHA-256.
The lookup width stays five; this repair does not round either register length.

## Executable changes

- The window starting at bit 2025 contains one bit of the first register and
  four bits of the second. The table factor now multiplies both contributions,
  using the bit weights of each actual register. The inverse pass uses their
  inverse product. Entries ignore bits past `nE`, including otherwise unreachable
  entries where the padding bit is set.
- Preparation applies Hadamards to exactly 3029 bits. The inverse Fourier gadget
  calls the existing one-bit read gadget for each actual bit; its phase ladder
  starts at the correct register boundary. The generic read contract explicitly
  requires its window to stay within one register.
- Measurement, classical readout offsets, output ranges and corresponding
  logical count expressions use 3029 bits. The data layout still reserves 3030
  exponent slots, so this change does not take an extra qubit-saving credit.
- `scripts/generators/ge2021_tables.py` accepts optional `--exponent-bits`. Omitting it
  retains full allocated windows. Previously supported aligned cases preserve
  their table values. This is an untrusted table constructor; output is not a
  certificate of a satisfied paper contract.

These changes use existing loops, arithmetic expressions, calls, gates and
specification definitions. **No new primitive syntax or top-level scalar
parameter was introduced.** `nE` is an ordinary local gadget/definition argument,
bound to the existing `nA + ehL` at the program entry.

The incremental authored-source diff is
[`EXPONENT_BOUNDARIES_SOURCE.patch`](EXPONENT_BOUNDARIES_SOURCE.patch).
It applies after the workspace repair. Review candidates and OCaml-generated
stages live only in `compiler/_scratch/three_paper_pipeline/exponent_boundaries`.
Generated QPPM, QEC and SysProg are never edited by the repair tool.

## Validation scope

The regression suite runs 13 exponent/table methods, the eight existing coherent
workspace methods, and eight generation CLI methods. The exponent tests include:

- Every Fourier matrix column for several small pairs of register lengths,
  compared with an independently computed tensor-product DFT; complex coherence
  and an entangled spectator in the padding position are also checked.
- Negative controls using the actual old crossing-window circuit and a wrong
  Fourier phase sign. These fail the independent numerical oracle.
- Exhaustive small modular table products in both bit orders, inverse factors,
  phase-polynomial checks, and preservation of previously supported values.
- Evaluation of the actual authored table definitions with a restricted test
  evaluator, compared with independent whole-exponent products. This evaluator
  is not the Lean QParamSpec parser or a formal proof.
- Actual OCaml-parsed program calls at the RSA-2048 point: 3029 Hadamards,
  Fourier bits and measurements, 606 multiplications, and the correct advancing
  classical offset. Selected paper-scale Fourier ladders at the split and last
  bit contain no cross-register phase edges. No paper-scale quantum state is
  simulated by these finite tests.

The hash-bound [audit receipt](EXPONENT_BOUNDARIES_AUDIT.json) records compilation,
tests and the native VM outcome. Fresh QPPM and distance-27 QEC must each repeat
byte-for-byte. Full SysProg compilation keeps verified normalization enabled,
using the unchanged fixed machine and system-spec inputs. Resource-audit mode
still defers universal family checks to actual VM body execution.

The recorded run passed: QPPM is 150,923 bytes, QEC is 585,392 bytes, and the
complete SysProg is 81,282,514 bytes, compiled in 868.443 seconds. Both repeated
stages matched exactly. The native VM reported `WITNESS` with nine missing
scalars (`N`, `Ninv`, `w`, `numWin`, `cb`, `ehD`, `g`, `gInv`, `recSlots`).
After those, justified arrays and the remaining source/physical gaps still need
attention. The negative control reported `QUBIT_CAPACITY` for 20,000,115 initial
data qubits against the fixed 20,000,000-qubit machine.

The partial VM input contains paper-derived geometry and exponent lengths.
Missing execution inputs must produce `WITNESS`; a separate over-capacity control
must produce `QUBIT_CAPACITY`. Passing these checks means preflight behaved as
expected. It does **not** mean the body ran or the machine admitted a resource
total. Source-derived initial data remains **13,662,918 physical qubits**; this
excludes temporary allocations, factories and the physical schedule.

## Remaining work and integration boundary

Three previously identified entry conflicts remain in this candidate:
`gSep=1024` versus `bits=2048`; `pieceLen=1062` versus `bits=2048`; and the
2048-bit preparation cannot hold a 2048-bit modulus with 38 coset-padding bits.
The padded preparation, actual runway folding, complete justified lookup and
synthesis data, physical protocol/schedule and resource admission remain open.
Canonical source still has all five original conflicts.

This repairs the existing coherent-IQFT implementation. The paper instead
describes a semiclassical Fourier schedule that recycles exponent-window qubits
(`main.tex`, around lines 529–533). This candidate still allocates the complete
exponent register. Its finite quantum checks therefore do not establish the
paper's recycled physical schedule or headline space/time costs.

No Lean files were edited. Existing proofs and stored program snapshots describe
the canonical source, not this candidate. In particular, table-factor proofs,
Fourier composition/read contracts, program outcome and resource bindings need
rebinding and proof work, in addition to the workspace invariants already listed
in the earlier report. Installing the patch requires coordination with the
ongoing frozen source audit; it must not silently invalidate its inputs.

## Reproduction

The checker that wrote these receipts (`--stage`, `--compile`, `--tests --vm`),
`FormalRV/Audit/GidneyEkera2021/Resource/Tools/check_exponent_boundaries.py`, ran once and is no
longer in the tree; `git show
565dc7fad:FormalRV/Audit/GidneyEkera2021/Resource/Tools/check_exponent_boundaries.py` recovers it;
the table generator `scripts/generators/ge2021_tables.py` is recovered the same way. The layout
check still runs from the repository root:

```powershell
python3 scripts/check_audit_layout.py
```

The tool refuses a changed canonical baseline or a different existing staged
source. VM auditing requires matching generation and test receipts, and writes
the final report only after the required checks pass. It performs no canonical
source installation and no Lean cache mutation.
