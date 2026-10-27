import FormalRV.QEC.Instances
import FormalRV.QEC.FrontendAlgebraic
import FormalRV.QEC.Codes.LiftedProduct.LP16BasisImport
import FormalRV.QEC.Codes.LiftedProduct.LP20BasisImport
import FormalRV.QEC.Codes.LiftedProduct.LP24BasisImport
import FormalRV.QEC.Codes.LiftedProduct.LPProcBasisImport
import FormalRV.QEC.Codes.LiftedProduct.LPTinyBasisImport

/-!
# Registry of lifted-product codes with known logical bases

This module is the second tier of the `.qec` code registry: for the lifted-product codes too large to
write inline (`lp16`, `lp20`, `lp24`, `lpproc`) it supplies the code and its logical basis from Lean.
`code?` and `nk?` give the code and its `[[n, k]]` parameters by name, and `bits?` gives the stored `X`
and `Z` logical bitsets, from which the `.qec` layer reads the support masks. A file that writes a block
is still checked in full; the registry is consulted only where the file is silent.

`Parser.codeOfName` is the first tier, a closed table from a construction name to a `CSSCode`. That
suffices to check `[[n, k]]` and to price a merge but not to back a register: `resolveRegs` requires a
register-backing type to state its logical basis, because a parallel seam (C11) reads the physical
support of `P[b][j]` off that basis. For these codes (`lp16` `[[2610, 744]]`, `lp20` `[[4350, 1224]]`,
`lp24` `[[5278, 1480]]`, `lpproc` `[[1122, 148]]`) the basis cannot be written in the file: the inline
text would be up to about 14 MB, and `stabOK` on it would take up to hours. The relaxation is
"no block, so ask the registry", never "known name, so skip the checks".

The `.qec` layer reads one thing off a basis: the kind-blind support of each logical as a bitmask
(`suppMask`). The basis imports already store `Nat` bitsets, so `registryMasks?` needs no decode.
Decoding to `PauliW` would be slower and could silently drop a bit at an index `≥ n`; a mask cannot.

## What is trusted, by clause of `stabOK`

* (a) every index `< n`: checked by a `#guard`;
* (b) `rank(stabs) = n − k`: cannot run, since there are no stabilizers here; replaced by the
  construction and the registry's `k`, which a `#guard` ties to the lengths of the two bases (not to
  `derivedK`; see `nk?`);
* (c) the logical indices are exactly `0 … k−1`: by construction, since the basis is a positional list;
* (d)-(f) generator commutation, logical-generator commutation and the symplectic pairing: not checked
  here; the external GF(2) solver verified them, and the `BasisImport` headers record them as
  accepted, not proved.

`declMatchesCode` is inapplicable rather than skipped: there is no written copy to compare with the
construction.

## Scope

`Surface`, `steane`, `lp39` and `bb18` deliberately have no entry: an entry would relieve every `.qec`
file of its `stab` block, against the rule that a constructible type is still refused when the file
is silent. `LPTiny` is the pin fixture. `code?`, `nk?` and `bits?` are separate matches on one canonical
key because Lean is call-by-value and a record would force the code (about 15 s for `lp20`) just to
answer `k`; `names` and the `#guard`s keep the three in agreement.
-/

-- the bitset lists are 1224–1480 entries long; forcing one in a `#guard` needs headroom
set_option maxRecDepth 4000000

namespace FormalRV.QParamQEC.CodeRegistry

open FormalRV.QEC FormalRV.QEC.Codes.LP

/-- The canonical key for a `codes:` type name.  Spelling aliases, exactly as `codeOfName`
already admits `lp39` and `LP39`: a `.qec` is written by hand and by an emitter, and the two should
not have to agree on capitalisation for the file to mean the same code. -/
def canon : String → Option String
  | "LP16"   | "lp16"                => some "LP16"
  | "LP20"   | "lp20"                => some "LP20"
  | "LP24"   | "lp24"                => some "LP24"
  | "LPProc" | "lpproc" | "LPPROC"   => some "LPProc"
  | "LPTiny" | "lpTiny" | "lptiny"   => some "LPTiny"
  | _                                => none

/-- Every canonical registry name.  THE ANTI-DRIFT ANCHOR — the `#guard`s at the foot of this
module quantify over it, so a name added to one chain and forgotten in another fails the build. -/
def names : List String := ["LP16", "LP20", "LP24", "LPProc", "LPTiny"]

/-- The CONSTRUCTION.  A `match` arm, not a table field: evaluating a non-taken arm costs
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

**`k` IS THE REGISTRY'S, NOT `derivedK`'s, AND THAT IS A WEAKER CHECK.**  `derivedK c` is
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

/-! THE THREE CHAINS AGREE ABOUT WHICH NAMES EXIST. -/
#guard names.all (fun nm =>
  (canon nm).isSome && (code? nm).isSome && (nk? nm).isSome && (bits? nm).isSome)

/-! …AND NOTHING ELSE IS IN THE REGISTRY, so `Surface`/`bb18` really do stay out (RISK 1). -/
#guard ["Surface", "steane", "lp39", "bb18", "NotACode", "LP21"].all
  (fun nm => (canon nm).isNone && (nk? nm).isNone && (bits? nm).isNone)

/-! CLAUSES (b) and (c) — `k` logicals on each axis, positionally indexed.  This is what ties
the registry's `k` to the DATA rather than to a comment. -/
#guard names.all (fun nm =>
  match nk? nm, bits? nm with
  | some (_, k), some (lx, lz) => lx.length == k && lz.length == k
  | _, _ => false)

/-! CLAUSE (a) — no basis vector names a qubit `≥ n`.

NOT decoration, and not merely hygiene.  A support bit outside the block is data corruption: the
mask would claim a physical qubit that does not exist, and C11 compares masks with `&&&`, so two
corrupt vectors sharing a phantom bit would REFUSE a legal seam while a single one would inflate a
support the paper's ancilla graph is built on.  MEASURED: 1.43 s for `lp20`'s 2448 vectors. -/
#guard names.all (fun nm =>
  match nk? nm, bits? nm with
  | some (n, _), some (lx, lz) => (lx ++ lz).all (fun m => (m >>> n) == 0)
  | _, _ => false)

/-! AND THE GUARD ABOVE IS NOT VACUOUS — a vector WITH a bit at `n` fails it. -/
#guard !([(1 <<< 15 : Nat)].all (fun m => (m >>> 15) == 0))

/-! `LPTiny`'s basis is the one this tree has a KERNEL-CHECKED certificate for
(`LPTinyBasisFullCert.lean`), so the pin fixture's data is pinned here too, by value. -/
#guard bits? "LPTiny" == some ([0xc, 0x11, 0x22], [0x44, 0x81, 0x102])
#guard nk? "LPTiny" == some (15, 3)
/-! …and `LPTiny` really is constructible at that `n`, so the registry's `n` is not a wish.
The same check for `lp16`/`lp20`/`lp24`/`lpproc` is OFF PATH (`ProbeRegistryK.lean`): forcing
`Instances.lp20` is ~15 s, which a build should not pay. -/
#guard (code? "LPTiny").map CSSCode.n == some 15

end FormalRV.QParamQEC.CodeRegistry
