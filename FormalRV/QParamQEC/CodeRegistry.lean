/-
  FormalRV.QParamQEC.CodeRegistry
  ───────────────────────────────
  **THE SECOND TIER OF THE `.qec` CODE REGISTRY — A KNOWN LOGICAL BASIS, SUPPLIED BY LEAN.**

  `Parser.codeOfName` is tier ONE: a closed table from a construction NAME to a `CSSCode`.  That is
  enough to check `[[n,k,·]]` and to price a merge, and it is NOT enough to back a register: since
  §0c, `File.resolveRegs` requires a register-backing type to state its stabilizer group and logical
  BASIS, because a parallel seam (C11) reads the PHYSICAL SUPPORT of `P[b][j]` off that basis and
  there is nowhere else to get it.

  ## ⚠ WHY A SECOND TIER HAD TO EXIST AT ALL — THE MEASUREMENT

  For the four Cain–Xu lifted-product codes the basis is not writable:

  | code     | `[[n, k, ·]]`        | inline `.qec` text | `stabOK` on a written block |
  | -------- | -------------------- | ------------------ | --------------------------- |
  | `lp16`   | `[[2610,  744, ≤16]]`| ~6 MB              | hours                       |
  | `lp20`   | `[[4350, 1224, ≤20]]`| ~11 MB             | ~20 h (measured shape)      |
  | `lp24`   | `[[5278, 1480, ≤24]]`| ~13.7 MB           | hours                       |
  | `lpproc` | `[[1122,  148, ≤20]]`| ~0.4 MB            | minutes                     |

  So "write the group down" is not a rule a paper-scale `.qec` can obey.  This module is the
  narrow relaxation: **where the file stays SILENT, the registry may supply the basis.**  A file
  that WRITES a block is still held to `stabOK` and `declMatchesCode` — the relaxation is
  `no block ⇒ ask the registry`, never `known name ⇒ skip the checks`.

  ## ★★ WHAT THE `.qec` LAYER ACTUALLY READS OFF A BASIS, AND WHY THAT IS A BITSET

  Exactly one thing: `suppMask` — the kind-blind support of `logX[j]` / `logZ[j]` as a bitmask over
  the block's physical qubits.  The `BasisImport` modules already store the basis as `Nat` bitsets,
  so on this path the mask IS the stored datum and there is NO decode: `File.registryMasks?` is a
  `zipIdx`, MEASURED at 5 ms for `lp20`'s 1224 logicals.  Decoding the same basis to `PauliW`
  (`List (PKind × Nat)`) costs 16.7 s and 1.37M cons cells and would buy nothing — it is the same
  support, spelled longer.  ⚠ It would also LOSE information: a `PauliW` built by
  `(List.range n).filterMap …` silently drops a bit at index ≥ n, which is exactly the
  "silently shorter operator" failure `parsePauliW`'s docstring warns about.  A mask cannot.

  ## ⚠⚠ WHAT IS TRUSTED HERE THAT A WRITTEN BLOCK IS NOT — STATED, NOT GLOSSED

  `stabOK` has six clauses.  On this path:

  * **(a) every index `< n`** — CHECKED, by the `#guard` below (`m >>> n == 0` for every bitset).
  * **(b) `rank(stabs) = n − k`** — CANNOT RUN: there are no `stabs` here.  Replaced by the
    construction (`Instances.lp20 = liftedProduct 75 A_lp20 3 7`) plus the registry's `k`, which
    the `#guard` below ties to `lxBits.length = lzBits.length`.  ⚠ That is a DIFFERENT claim from
    `n − rank Hx − rank Hz`; `scripts/probes/ProbeRegistryK.lean` is what keeps the two tied, off path.
  * **(c) the index set is exactly `0 … k−1`, each once** — HOLDS BY CONSTRUCTION: the basis is a
    positional list and the index is its position, so a repeat is not expressible.  The `#guard`
    on the length is the whole of it.
  * **(d) generators pairwise commute** — HOLDS BY THEOREM, and this is STRONGER than what a
    written block gets (a proof, not a computation at one point):
    `Codes/LiftedProduct/LPRingCss.lean` proves `lp16_css_condition`, `lp20_css_condition`,
    `lp24_css_condition`, `lpproc_css_condition`.
  * **(e) every logical commutes with every generator** — ⚠ **NOT re-checked here.**
  * **(f) the symplectic δᵢⱼ pairing** — ⚠ **NOT re-checked here.**

  (e) and (f) move from *computed at parse time* to *verified by the external GF(2) solver and
  recorded in the `BasisImport` headers as accepted-not-proved* — which is the owner's ruling of
  2026-08-25, quoted in each of those headers.  `scripts/probes/ProbeRegistryK.lean` converts a BOUNDED
  part of (f) back into a computed fact on demand.

  ⚠ `declMatchesCode` is not "skipped" on this path — it is INAPPLICABLE.  It compares a written
  copy against the construction, and here there is no copy to disagree.

  ## ⚠ SCOPE, AND WHY IT IS NOT WIDER

  `Surface`, `steane`, `lp39` and `bb18` get NO basis entry, deliberately.  `File.declOfCode`
  computes a `Surface` basis in milliseconds at `n = 9`, so an entry is tempting — and it would
  silently relieve every shipped `.qec` and every emitted artifact of its `stab` block, inverting
  the pin at `File.lean` §16 that a CONSTRUCTIBLE type is still refused when the file stays silent.
  The relaxation is scoped to where the 11 MB problem actually is.

  ★ `LPTiny` is here as the PIN FIXTURE, not for the paper: its basis carries a kernel-checked
  theorem (`LPTinyBasisFullCert.lean`), so the MECHANISM can be pinned against a PROVED basis while
  the paper-scale entries reuse it with accepted data.

  ## ⚠ THE TABLE IS SPLIT IN THREE FUNCTIONS AND THAT IS DELIBERATE

  `code?`, `nk?` and `bits?` are three `match`es on the same canonical key, NOT one table of
  records.  A record would force `Instances.lp20` (~15 s) and `lp20Imported_lxBits` (~1.9 s,
  MEASURED) merely to answer "what is this code's `k`?", because Lean is call-by-value and a
  constructor application evaluates its fields.  Splitting them keeps every answer as cheap as the
  question.  The anti-drift device is `names` plus the `#guard`s below, which fail the BUILD if the
  three chains ever disagree about which names exist.
-/
import FormalRV.QEC.Instances
import FormalRV.QEC.FrontendAlgebraic
import FormalRV.QEC.Codes.LiftedProduct.LP16BasisImport
import FormalRV.QEC.Codes.LiftedProduct.LP20BasisImport
import FormalRV.QEC.Codes.LiftedProduct.LP24BasisImport
import FormalRV.QEC.Codes.LiftedProduct.LPProcBasisImport
import FormalRV.QEC.Codes.LiftedProduct.LPTinyBasisImport

-- the bitset lists are 1224–1480 entries long; forcing one in a `#guard` needs headroom
set_option maxRecDepth 4000000

namespace FormalRV.QParamQEC.CodeRegistry

open FormalRV.QEC FormalRV.QEC.Codes.LP

/-- The canonical key for a `codes:` type name.  ★ Spelling aliases, exactly as `codeOfName`
already admits `lp39` and `LP39`: a `.qec` is written by hand and by an emitter, and the two should
not have to agree on capitalisation for the file to mean the same code. -/
def canon : String → Option String
  | "LP16"   | "lp16"                => some "LP16"
  | "LP20"   | "lp20"                => some "LP20"
  | "LP24"   | "lp24"                => some "LP24"
  | "LPProc" | "lpproc" | "LPPROC"   => some "LPProc"
  | "LPTiny" | "lpTiny" | "lptiny"   => some "LPTiny"
  | _                                => none

/-- Every canonical registry name.  ⚠ THE ANTI-DRIFT ANCHOR — the `#guard`s at the foot of this
module quantify over it, so a name added to one chain and forgotten in another fails the build. -/
def names : List String := ["LP16", "LP20", "LP24", "LPProc", "LPTiny"]

/-- The CONSTRUCTION.  ⚠ A `match` arm, not a table field: evaluating a non-taken arm costs
nothing, and `Instances.lp20` costs ~15 s to force. -/
def code? (nm : String) : Option CSSCode :=
  match canon nm with
  | some "LP16"   => some Instances.lp16
  | some "LP20"   => some Instances.lp20
  | some "LP24"   => some Instances.lp24
  | some "LPProc" => some Instances.lpproc
  | some "LPTiny" => some Algebraic.lpTiny
  | _             => none

/-- `(n, k)` — the two numbers `[[n,k,d]]` is checked against.

⚠⚠ **`k` IS THE REGISTRY'S, NOT `derivedK`'s, AND THAT IS A WEAKER CHECK.**  `derivedK c` is
`n − rank Hx − rank Hz`; MEASURED, `rank lp20.hx` ALONE is 222 s, so `derivedK lp20` is ~7.5 min and
would be paid by every parse of every file naming the code.  The number below is `lxBits.length`,
tied to it by the `#guard` on lengths and to `derivedK` by `scripts/probes/ProbeRegistryK.lean` — which is
off path and must actually be RUN when a `BasisImport` is regenerated.  Nothing in the build
enforces that, which is the honest residual risk of this module. -/
def nk? (nm : String) : Option (Nat × Nat) :=
  match canon nm with
  | some "LP16"   => some (2610,  744)
  | some "LP20"   => some (4350, 1224)
  | some "LP24"   => some (5278, 1480)
  | some "LPProc" => some (1122,  148)
  | some "LPTiny" => some (  15,    3)
  | _             => none

/-- `(logX bitsets, logZ bitsets)`, positionally indexed: entry `j` IS logical `j`. -/
def bits? (nm : String) : Option (List Nat × List Nat) :=
  match canon nm with
  | some "LP16"   => some (lp16Imported_lxBits,   lp16Imported_lzBits)
  | some "LP20"   => some (lp20Imported_lxBits,   lp20Imported_lzBits)
  | some "LP24"   => some (lp24Imported_lxBits,   lp24Imported_lzBits)
  | some "LPProc" => some (lpprocImported_lxBits, lpprocImported_lzBits)
  | some "LPTiny" => some (lpTinyImported_lxBits, lpTinyImported_lzBits)
  | _             => none

/-- The names, for a refusal message: a reader who wrote `LP21` learns what WOULD have worked. -/
def nameList : String := String.intercalate ", " names

/-! ## §R.  THE BUILD-TIME OBLIGATIONS.

These are `#guard`s, not runtime checks, on purpose.  A runtime check would run once per
`resolveRegs` call — once per gadget signature plus once for the program — and clause (a) alone is
MEASURED at 1.43 s for `lp20`, so an eight-gadget file would pay ~11 s for data that cannot change
between calls.  A `#guard` pays once, at build, and CANNOT be skipped by a witness point that
never reaches the code. -/

/-! ★ THE THREE CHAINS AGREE ABOUT WHICH NAMES EXIST. -/
#guard names.all (fun nm =>
  (canon nm).isSome && (code? nm).isSome && (nk? nm).isSome && (bits? nm).isSome)

/-! ★ …AND NOTHING ELSE IS IN THE REGISTRY, so `Surface`/`bb18` really do stay out (RISK 1). -/
#guard ["Surface", "steane", "lp39", "bb18", "NotACode", "LP21"].all
  (fun nm => (canon nm).isNone && (nk? nm).isNone && (bits? nm).isNone)

/-! ★★ CLAUSES (b) and (c) — `k` logicals on each axis, positionally indexed.  This is what ties
the registry's `k` to the DATA rather than to a comment. -/
#guard names.all (fun nm =>
  match nk? nm, bits? nm with
  | some (_, k), some (lx, lz) => lx.length == k && lz.length == k
  | _, _ => false)

/-! ★★ CLAUSE (a) — no basis vector names a qubit `≥ n`.

⚠ NOT decoration, and not merely hygiene.  A support bit outside the block is data corruption: the
mask would claim a physical qubit that does not exist, and C11 compares masks with `&&&`, so two
corrupt vectors sharing a phantom bit would REFUSE a legal seam while a single one would inflate a
support the paper's ancilla graph is built on.  MEASURED: 1.43 s for `lp20`'s 2448 vectors. -/
#guard names.all (fun nm =>
  match nk? nm, bits? nm with
  | some (n, _), some (lx, lz) => (lx ++ lz).all (fun m => (m >>> n) == 0)
  | _, _ => false)

/-! ★ AND THE GUARD ABOVE IS NOT VACUOUS — a vector WITH a bit at `n` fails it. -/
#guard !([(1 <<< 15 : Nat)].all (fun m => (m >>> 15) == 0))

/-! ★ `LPTiny`'s basis is the one this tree has a KERNEL-CHECKED certificate for
(`LPTinyBasisFullCert.lean`), so the pin fixture's data is pinned here too, by value. -/
#guard bits? "LPTiny" == some ([0xc, 0x11, 0x22], [0x44, 0x81, 0x102])
#guard nk? "LPTiny" == some (15, 3)
/-! ★ …and `LPTiny` really is constructible at that `n`, so the registry's `n` is not a wish.
⚠ The same check for `lp16`/`lp20`/`lp24`/`lpproc` is OFF PATH (`ProbeRegistryK.lean`): forcing
`Instances.lp20` is ~15 s, which a build should not pay. -/
#guard (code? "LPTiny").map CSSCode.n == some 15

end FormalRV.QParamQEC.CodeRegistry
