import FormalRV.QParamQEC.File.FileReader

/-!
# The parametric `.qec` reader: pins

`#guard` pins for the typed-register grammar and the registry-supplied basis, the stabilizer
declaration, the seam's width (`obMergedK`) and the parallel seam's non-interference conditions
(physical-support disjointness, independence, and both wired end to end).
-/

namespace FormalRV.QParamQEC.File

open FormalRV.QEC FormalRV.QEC.Parametric FormalRV.QEC.Kernel FormalRV.QParamQEC QecDecl
open FormalRV.PPM.Prog FormalRV.QParamQEC.Parser

/-! ## §16. PINS FOR THE TYPED-REGISTER GRAMMAR (§0b).

These are `#guard`s, not theorems — `/-! … -/`, never `/-- … -/`, because `#guard` is not a
declaration and an orphaned doc comment is a parse error. -/

section TypedRegisterPins

/-! A `codes:` line is a TYPE.  And the NEGATIVE control is the point of the whole change: the
old `P : 2*n x rotatedSurface[[9,1,3]]` form — a global block a gadget could reach into — must be
REFUSED, not silently reinterpreted. -/
#guard (parseCodeType "Surface [[9,1,3]]").toOption.isSome
#guard (parseCodeType "Steane [[7,1,3]]").toOption.isSome
#guard ((parseCodeType "Surface [[9,1,3]]").toOption.map CodeType.tyName) == some "Surface"
#guard ((parseCodeType "Surface [[9,1,3]]").toOption.map CodeType.k) == some 1
-- THE OLD GLOBAL-BLOCK FORM IS REFUSED.
#guard (parseCodeType "P : 2*n x rotatedSurface[[9,1,3]]").toOption.isNone
-- …and a mis-stated [[n,k,d]] still is, so the type check did not get weaker.
#guard (parseCodeType "Surface [[8,1,3]]").toOption.isNone
/-! AN UNKNOWN NAME IS A **DECLARED-ONLY** TYPE, NOT A REFUSAL — a merged block cannot be
constructed, so `mergedSurface [[18,1,3]]` has to be sayable.  What keeps that from becoming a hole
is that a declared-only type may NOT back a REGISTER (`resolveRegs`), and that its `n` IS checked
at the merge site by `obMergedN` against the operands' data qubits. -/
#guard (parseCodeType "NotACode [[9,1,3]]").toOption.isSome
#guard ((parseCodeType "NotACode [[9,1,3]]").toOption.bind (fun t => t.code)).isNone
#guard ((parseCodeType "Surface [[9,1,3]]").toOption.bind (fun t => t.code)).isSome
#guard ((parseCodeType "mergedSurface [[18,1,3]]").toOption.map CodeType.n) == some 18
/-! …and the distance is kept AS WRITTEN, so `lp39 [[39,7,?]]` round-trips its `?`. -/
#guard ((parseCodeType "lp39 [[39,7,?]]").toOption.map CodeType.dStr) == some "?"
/-! **THE ENFORCEMENT, PINNED BOTH WAYS.**

A register-backing type must DECLARE its group.  The two refusals below fail for the same reason —
no block — so on their own they would be a vacuous control; the ACCEPT is what shows the rule can
be satisfied, and that satisfying it is exactly a matter of writing the group down. -/
/-! a type nothing constructs and nothing declares -/
#guard (resolveRegs [⟨"NotACode", 9, 1, "3", none, none⟩] [⟨"NotACode", .lit 1, "P"⟩]).toOption.isNone
/-! AND A CONSTRUCTIBLE TYPE IS REFUSED TOO WHEN THE FILE STAYS SILENT.  `Surface [[9,1,3]]`
is in the registry and used to pass here; the artifact must still say what its group IS. -/
#guard (resolveRegs ((parseCodeType "Surface [[9,1,3]]").toOption.toList)
          [⟨"Surface", .lit 1, "P"⟩]).toOption.isNone
/-! DECLARING IT IS SUFFICIENT — the [[3,1,1]] repetition code, group written out, no registry
entry anywhere.  This is the case that keeps the two refusals above honest. -/
private def repDecl : StabDecl :=
  { stabs := [[(PKind.z, 0), (PKind.z, 1)], [(PKind.z, 1), (PKind.z, 2)]],
    logX  := [(0, [(PKind.x, 0), (PKind.x, 1), (PKind.x, 2)])],
    logZ  := [(0, [(PKind.z, 0)])] }
#guard (resolveRegs [⟨"Rep", 3, 1, "1", some repDecl, none⟩]
          [⟨"Rep", .lit 1, "P"⟩]).toOption.isSome

/-! ### §16d′.  §0d — THE REGISTRY MAY SUPPLY THE BASIS, AND THE SCOPE IS PINNED.

The file-level controls are `scripts/probes/ProbeRegistryBasis.lean` (15/15, message-asserted, with the
DISCRIMINATING pair and the DECLARED-WINS oracle).  These are the unit-level pins, and they exist
mainly to hold the SCOPE: which names the relaxation reaches, and which it must not. -/
/-! THE ACCEPT.  `LPTiny` is `Algebraic.lpTiny [[15,3,·]]`, whose basis is the one entry with a
KERNEL-CHECKED certificate (`LPTinyBasisFullCert.lean`).  No `stab` block, and yet a register. -/
#guard (resolveRegs ((parseCodeType "LPTiny [[15,3,?]]").toOption.toList)
          [⟨"LPTiny", .lit 1, "P"⟩]).toOption.isSome
/-! …AND THE BASIS THAT ARRIVES IS THE IMPORTED ONE, NOT AN EMPTY PLACEHOLDER.  A relaxation
that handed back `⟨[], []⟩` would pass the accept above and make every C11 obligation refuse with
"no operator on that axis" — green here, useless there.  `X̄₀ = {2,3}`, `Z̄₀ = {2,6}`. -/
#guard (registryMasks? "LPTiny").map BasisMasks.x == some [(0, 12), (1, 17), (2, 34)]
#guard (registryMasks? "LPTiny").map BasisMasks.z == some [(0, 68), (1, 129), (2, 258)]
/-! **THE SCOPE, AND RISK 1 OF THE DESIGN.**  `Surface` is CONSTRUCTIBLE and `declOfCode` finds
its basis in milliseconds at `n = 9` — so an entry is tempting.  It must not have one: it would
relieve every shipped `.qec` and every emitted artifact of its `stab` block and invert the pin
above.  Construction alone does NOT lift §0c's rule; only a BASIS does, and these are two tiers. -/
#guard (registryMasks? "Surface").isNone
#guard (registryMasks? "steane").isNone
#guard (registryMasks? "lp39").isNone
#guard (registryMasks? "bb18").isNone
/-! AND `[[n,k,d]]` IS STILL A CLAIM ON A REGISTRY TYPE — the two perturbations die in DIFFERENT
clauses, which is what keeps them from being one control written twice. -/
#guard (parseCodeType "LPTiny [[15,3,?]]").toOption.isSome
#guard (parseCodeType "LPTiny [[15,4,?]]").toOption.isNone     -- the k clause
#guard (parseCodeType "LPTiny [[16,3,?]]").toOption.isNone     -- the n clause
/-! `declOfCode` REPRODUCES the imported `LPTiny` basis exactly — an independent Lean computation
agreeing with the external solver, which is the only registry entry where that comparison is cheap
enough to run at build time. -/
#guard ((declOfCode FormalRV.QEC.Algebraic.lpTiny).map BasisMasks.ofDecl).map BasisMasks.x
        == some [(0, 12), (1, 17), (2, 34)]

/-! A register declaration is `Type[count] Name`, and the count is SYMBOLIC. -/
#guard ((parseRegDecl "Surface[9] Q").toOption.map RegDecl.name) == some "Q"
#guard ((parseRegDecl "Surface[9] Q").toOption.map RegDecl.tyName) == some "Surface"
#guard ((parseRegDecl "Surface[2*n] P").toOption.map (fun r => r.count.eval (fun v => if v == "n" then 5 else 0) []))
        == some 10
-- A declaration with no NAME is refused: `Surface[9]` would be a block nothing can address.
#guard (parseRegDecl "Surface[9]").toOption.isNone
#guard (parseRegDecl "Surface[] Q").toOption.isNone

/-! A signature splits into index formals and register declarations, in order, with no keyword. -/
#guard ((parseParams "a, b, abase, cbase, Surface[2*n] P").toOption.map (fun p => p.1))
        == some ["a", "b", "abase", "cbase"]
#guard ((parseParams "a, b, abase, cbase, Surface[2*n] P").toOption.map (fun p => p.2.map RegDecl.name))
        == some ["P"]
/-! TWO registers, and an index formal AFTER one — order is preserved within each kind and the
two kinds do not have to be segregated. -/
#guard ((parseParams "Surface[n] A, i, LP39[1] B").toOption.map (fun p => p.1)) == some ["i"]
#guard ((parseParams "Surface[n] A, i, LP39[1] B").toOption.map (fun p => p.2.map RegDecl.name))
        == some ["A", "B"]
/-! A NESTED BRACKET IN THE COUNT.  `Surface[tSynth[0]] P` is a register sized by a table entry;
a plain `splitOn "]"` yields THREE pieces and the declaration was refused with a message about its
shape.  This pin is the one that caught it — `parseRegDecl` now finds the closer by DEPTH.
Note the comma case cannot be tested here: no valid `IdxExpr` contains a comma (there is no
function application in the grammar), so `splitTop ','` in `parseParams` is defensive rather than
exercised, and saying so is better than a guard that pretends otherwise. -/
#guard ((parseParams "abase, Surface[tSynth[0]] P").toOption.map (fun p => p.2.length)) == some 1
#guard ((parseParams "abase, Surface[tSynth[0]] P").toOption.map (fun p => p.1)) == some ["abase"]
#guard ((parseRegDecl "Surface[tSynth[0]] P").toOption.map RegDecl.name) == some "P"
/-! An unclosed `[` is refused rather than read as a name. -/
#guard (parseRegDecl "Surface[9 Q").toOption.isNone
#guard (parseRegDecl "[9] Q").toOption.isNone
/-! A signature with no registers at all is legal — that is a gadget over indices only. -/
#guard ((parseParams "a, b").toOption.map (fun p => p.2.length)) == some 0

end TypedRegisterPins

/-! ## §17. PINS FOR THE STABILIZER DECLARATION (§0c). -/

section StabPins

/-! The operator parser: `X[1]Z[2]` is the owner's own example, and it is MIXED. -/
#guard (parsePauliW "X[1]Z[2]") == some [(PKind.x, 1), (PKind.z, 2)]
#guard (parsePauliW "X[0]X[1]X[3]X[4]").map List.length == some 4
#guard (parsePauliW "Y[7]") == some [(PKind.y, 7)]
/-! MALFORMED IS `none`, NEVER A SHORTER OPERATOR — a stabilizer missing a factor still commutes
with plenty, so a truncating parse would produce a group that passes every test below. -/
#guard (parsePauliW "X[1]Z").isNone
#guard (parsePauliW "X[1]Z[").isNone
#guard (parsePauliW "X[]").isNone
#guard (parsePauliW "W[1]").isNone
#guard (parsePauliW "").isNone

/-! COMMUTATION IS THE SYMPLECTIC FORM, so a MIXED pair is a real test and not a formality. -/
#guard commutes [(PKind.x, 0)] [(PKind.z, 1)]            -- disjoint support
#guard commutes [(PKind.x, 0)] [(PKind.x, 0)]            -- same kind, same qubit
#guard !commutes [(PKind.x, 0)] [(PKind.z, 0)]           -- X and Z on ONE qubit anticommute
#guard commutes [(PKind.x, 0), (PKind.x, 1)] [(PKind.z, 0), (PKind.z, 1)]  -- two overlaps: EVEN

/-! **THE CHECK ACCEPTS A REAL CODE.**  Steane-like shape: [[3,1,1]] with two generators. -/
private def good : StabDecl :=
  { stabs := [[(PKind.z, 0), (PKind.z, 1)], [(PKind.z, 1), (PKind.z, 2)]],
    logX  := [(0, [(PKind.x, 0), (PKind.x, 1), (PKind.x, 2)])],
    logZ  := [(0, [(PKind.z, 0)])] }
#guard (stabOK "T" 3 1 good).isNone

/-! AND IT REFUSES, ONE FAILURE MODE AT A TIME. -/
/-! an index past the end -/
#guard (stabOK "T" 2 1 good).isSome
/-! generators that ANTICOMMUTE are not a group -/
#guard (stabOK "T" 3 1 { good with
          stabs := [[(PKind.x, 0)], [(PKind.z, 0)]] }).isSome
/-! a logical that does not commute with a generator -/
#guard (stabOK "T" 3 1 { good with logX := [(0, [(PKind.x, 0)])] }).isSome
/-! THE BASIS CONDITION: `X̄₀` must ANTICOMMUTE with `Z̄₀`.  Here it commutes, so the two are
merely operators in the normaliser — not a basis. -/
#guard (stabOK "T" 3 1 { good with logZ := [(0, [(PKind.z, 1), (PKind.z, 2)])] }).isSome
/-! too FEW generators: rank 1 where n - k = 2 -/
#guard (stabOK "T" 3 1 { good with stabs := [[(PKind.z, 0), (PKind.z, 1)]] }).isSome

/-! **THE RANK TEST, BOTH WAYS — this is the pin the length test would have failed.**

A REDUNDANT generator is legal: `Z₀Z₂ = (Z₀Z₁)(Z₁Z₂)` is already in the group, so three generators
of rank 2 still present a [[3,1,1]].  `LP39` is this case at scale — 36 checks, rank 32 — and the
old `stabs.length == n - k` test refused it. -/
#guard (stabOK "T" 3 1 { good with
          stabs := good.stabs ++ [[(PKind.z, 0), (PKind.z, 2)]] }).isNone
/-! and PADDING does not buy rank: three generators spanning only rank 1 is still refused, so the
test cannot be passed by repeating a row until the count is right. -/
#guard (stabOK "T" 3 1 { good with
          stabs := [[(PKind.z, 0), (PKind.z, 1)], [(PKind.z, 0), (PKind.z, 1)],
                    [(PKind.z, 0), (PKind.z, 1)]] }).isSome
/-! the rank machinery itself, independently of any code -/
#guard gf2Rank [1, 2, 3] == 2          -- 3 = 1 xor 2
#guard gf2Rank [1, 2, 4] == 3
#guard gf2Rank [0, 0] == 0
/-! `symVec` is FAITHFUL: `X₀`, `Z₀` and `Y₀` are three different vectors, and `Y = XZ`. -/
#guard symVec 3 [(PKind.y, 0)] == (symVec 3 [(PKind.x, 0)]) ||| (symVec 3 [(PKind.z, 0)])
#guard symVec 3 [(PKind.x, 0)] != symVec 3 [(PKind.z, 0)]
/-! the wrong number of logicals -/
#guard (stabOK "T" 3 1 { good with logZ := [] }).isSome

end StabPins

/-! ## §16c. PINS FOR THE SEAM'S WIDTH (`obMergedK`'s `Σ k − t`).

Each pin PARSES A WHOLE FILE.  The obligation IS the parse — `runObligs` runs inside
`parseQecSource` — so a pin calling `obMergedK` directly would test a function the reader might not
reach.  BOTH DIRECTIONS AND MORE THAN ONE FAILURE MODE: four ACCEPTS, four refusals on the `k`
arithmetic at three different `t`, one on the `t > Σ k` monus guard.  `F` is the ANTI-REGRESSION
pin: `Σ k − 1` is what the width-blind rule DEMANDED of a 2-target batch, and it is now REFUSED. -/

section BatchWidthPins

/-- A 3-logical operand block (`stabOK`-legal: rank 2 = n − k, three symplectic pairs), a merged
type declaring `K`, and one seam.  `blk` selects the block form (trailing `:`, indented body). -/
private def pinSrc (K : Nat) (seam : String) (blk : Bool) : String :=
  "codes:\n  triv5 [[5,3,?]]:\n    stab    Z[0]Z[1]\n    stab    X[0]X[1]\n" ++
  "    logX[0] X[2]\n    logZ[0] Z[2]\n    logX[1] X[3]\n    logZ[1] Z[3]\n" ++
  "    logX[2] X[4]\n    logZ[2] Z[4]\n  m5 [[5," ++ toString K ++ ",?]]\n\n" ++
  "program[q: 3, c: 2, anc: 1] (triv5[1] R):\n  alloc anc[0,1)\n" ++
  "  m5 T0 = " ++ seam ++ " with anc[0,1)" ++ (if blk then ":" else "") ++ "\n" ++
  (if blk then "    " else "  ") ++ "extract T0[0][0] rounds=1 -> c[0,2)\n" ++
  "  decode rounds=1 c[0,2)\n"

private def pinOK (K : Nat) (seam : String) (blk : Bool) : Bool :=
  (parseQecSource (pinSrc K seam blk)).toOption.isSome

-- t = 1, the FLAT merge: unchanged in both directions.
#guard  pinOK 2 "merge Z[R[0][0]]" false
#guard !pinOK 1 "merge Z[R[0][0]]" false
-- t = 1, a ONE-TARGET batch: a batch of one is a merge.
#guard  pinOK 2 "mergeBatch Z[R[0][0]]" true
#guard !pinOK 1 "mergeBatch Z[R[0][0]]" true
-- t = 2: Σ k − 2 = 1 is the truth …
#guard  pinOK 1 "mergeBatch Z[R[0][0]] & Z[R[0][1]]" true
-- … and Σ k − 1 = 2, what the width-blind rule demanded, is REFUSED.
#guard !pinOK 2 "mergeBatch Z[R[0][0]] & Z[R[0][1]]" true
-- t = 3, both ways.
#guard  pinOK 0 "mergeBatch Z[R[0][0]] & Z[R[0][1]] & Z[R[0][2]]" true
#guard !pinOK 1 "mergeBatch Z[R[0][0]] & Z[R[0][1]] & Z[R[0][2]]" true
-- t = 4 > Σ k = 3: the MONUS guard, a DIFFERENT clause.  Without it `Σ k − t = 0` and this passes.
#guard !pinOK 0 "mergeBatch Z[R[0][0]] & Z[R[0][1]] & Z[R[0][2]] & Z[R[0][0]]" true
-- THE FLAT BATCH READS TOO — the shape the ground reader can also read (§13, Lane 4).
#guard  pinOK 1 "mergeBatch Z[R[0][0]] & Z[R[0][1]]" false

/-! ### `when … merge` PASSES **ONE** PSEUDO-TARGET, AND THIS IS WHAT PINS IT.

NO SHIPPED `.qec` USES `when parity … merge` — grepped, zero files in `Examples` and
`Exercises` — so without this fixture that call site is argued and not tested, and a later reader
"fixing" `[fT ++ fE]` to `[fT, fE]` would silently demand `Σ k − 2` of every conditional merge.

THREE blocks, TRUE branch joining `0,1` and ELSE branch joining `0,2`, so the three candidate
encodings give three DIFFERENT answers and the pin separates them:

| passed to `obMergedK`  | `t` | `tot` | demands `k` |
|---|---|---|---|
| `[fT ++ fE]` (SHIPPED) | 1 | 9 | **8** |
| `[fT]`                 | 1 | 6 | 5 — misses the else branch's patch entirely |
| `[fT, fE]`             | 2 | 9 | 7 — prices ONE branch-choice as TWO products |

A conditional merge measures one branch OR the other, never both — so `t = 1` — while `tot` must
still see every patch either branch joins. -/
private def condSrc (K : Nat) : String :=
  "codes:\n  triv5 [[5,3,?]]:\n    stab    Z[0]Z[1]\n    stab    X[0]X[1]\n" ++
  "    logX[0] X[2]\n    logZ[0] Z[2]\n    logX[1] X[3]\n    logZ[1] Z[3]\n" ++
  "    logX[2] X[4]\n    logZ[2] Z[4]\n  m15 [[15," ++ toString K ++ ",?]]\n\n" ++
  "program[q: 9, c: 6, anc: 1] (triv5[3] R):\n  alloc anc[0,1)\n" ++
  "  m15 T0 = when parity[c[0]] merge Z[R[0][0]] Z[R[1][0]] : Z[R[0][1]] Z[R[2][1]] " ++
  "with anc[0,1):\n" ++
  "    extract T0[0][0] rounds=1 -> c[0,6)\n" ++
  "  decode rounds=1 c[0,6)\n"

private def condOK (K : Nat) : Bool := (parseQecSource (condSrc K)).toOption.isSome

#guard  condOK 8       -- `[fT ++ fE]`, t = 1 over tot = 9 — the shipped encoding
#guard !condOK 5       -- what `[fT]` would demand: the else branch's patch unseen
#guard !condOK 7       -- what `[fT, fE]` would demand: a branch-choice priced as two products
#guard !condOK 9       -- and a merge that consumes no logical qubit at all is still refused

end BatchWidthPins

/-! ## §16d. PINS FOR THE PARALLEL SEAM'S NON-INTERFERENCE CONDITION (§9a).

THE DISCRIMINATING PAIR IS `intra`: one `[[4,2,2]]` block, two logicals, and the ONLY difference
between the accepted file and the refused one is which two operators the seam names — same `n`, same
`k`, same ancilla band, same syndrome width.  That matters because a perturbation that also changes
`n` is caught by `obMergedN` FIRST and proves nothing about disjointness; two of my own controls
died that way before being rebuilt.  Check the MESSAGE, not the `isSome` bit. -/

section BatchDisjointPins

/-- A real `[[4,2,2]]` symplectic basis — `stabOK` accepts it, pinned below, so nothing here passes
on a junk declaration.  `Z̄₀ = Z[1]Z[3]` and `Z̄₁ = Z[2]Z[3]` OVERLAP physically while
`X̄₀ = X[0]X[1]` and `Z̄₁` do not: that is the whole experiment. -/
private def d422 : StabDecl :=
  { stabs := [[(PKind.x,0),(PKind.x,1),(PKind.x,2),(PKind.x,3)],
              [(PKind.z,0),(PKind.z,1),(PKind.z,2),(PKind.z,3)]],
    logX  := [(0, [(PKind.x,0),(PKind.x,1)]), (1, [(PKind.x,0),(PKind.x,2)])],
    logZ  := [(0, [(PKind.z,1),(PKind.z,3)]), (1, [(PKind.z,2),(PKind.z,3)])] }
private def c422 : CSSCode := (cssOfDecl 4 d422).getD ⟨0, [], []⟩
private def fs422 : List FamilyE :=
  [⟨"P", "FourTwoTwo", .lit 2, c422, 2, some (BasisMasks.ofDecl d422)⟩]
private def D422  : QecDecl := ⟨[⟨"P", 2, c422, 2⟩]⟩
private def AA (b l : Nat) : AddrE := ⟨"P", .lit b, .lit l⟩
private def bt (ts : List (List (PKind × AddrE))) : Option String :=
  (obBatchDisjoint 0 [] fs422 ts).test [] D422 [] (fun _ => 0)
private def bi (ts : List (List (PKind × AddrE))) : Option String :=
  (obBatchIndep 0 [] ts).test [] D422 [] (fun _ => 0)

/-! THE FIXTURE IS A REAL CODE. -/
#guard (stabOK "FourTwoTwo" 4 2 d422).isNone

/-! ### C11 — physical-support disjointness. -/
/-! ACCEPT, and it is the INTRA-BLOCK case the paper is about: two logicals of ONE block whose
declared representatives do not share a qubit. -/
#guard (bt [[(.x, AA 0 0)], [(.z, AA 0 1)]]).isNone
/-! ACCEPT, inter-block: the SAME operator on a DIFFERENT block.  This is what proves the block
key discriminates blocks at all — keying by family alone would still pass every other pin. -/
#guard (bt [[(.z, AA 0 0)], [(.z, AA 1 0)]]).isNone
/-! REFUSE — THE FABRICATED SPEEDUP: the same operator twice.  This parsed and reported a width-2
seam before §9a existed. -/
#guard (bt [[(.z, AA 0 0)], [(.z, AA 0 0)]]).isSome
/-! REFUSE — COMMUTING BUT PHYSICALLY OVERLAPPING, and this is the pin that shows
`LPauli.sameSite`'s LOGICAL-ADDRESS equality is the cheap wrong criterion: these are two DIFFERENT
addresses, so `sameSite` calls them parallel, and they share physical qubit 3. -/
#guard (bt [[(.z, AA 0 0)], [(.z, AA 0 1)]]).isSome
/-! ATTRIBUTION.  The refused pair COMMUTES — so it was refused by DISJOINTNESS and by nothing
else — and the accepted pair commutes too, as disjoint supports must.  Together these are why NO
commutation obligation is registered: disjointness is strictly stronger, and it is the GADGET, not
the algebra, that is the binding constraint. -/
#guard commutes [(PKind.z,1),(PKind.z,3)] [(PKind.z,2),(PKind.z,3)] == true
#guard commutes [(PKind.x,0),(PKind.x,1)] [(PKind.z,2),(PKind.z,3)] == true
/-! REFUSE — a logical index outside the declared basis.  REACHABLE FROM A FILE: `stabOK` checks
only `logX.length == k`, never that the written indices are a permutation of `0 … k-1`. -/
#guard (bt [[(.z, AA 0 0)], [(.z, AA 0 5)]]).isSome
/-! REFUSE — no declared group.  UNIT-LEVEL ONLY: `resolveRegs` already refuses a register-backing
type with `stab = none`, so this branch is unreachable through the surface.  It keeps the function
total; do NOT claim a file pin for it. -/
#guard ((obBatchDisjoint 0 [] [⟨"P", "FourTwoTwo", .lit 2, c422, 2, none⟩] [[(.z, AA 0 0)]]).test
          [] D422 [] (fun _ => 0)).isSome
/-! REFUSE — a register this unit does not declare. -/
#guard (bt [[(.z, ⟨"Q", .lit 0, .lit 0⟩)]]).isSome

/-! ### C12 — independence, and WHY IT IS NOT REDUNDANT.
THE PAIR THAT SEPARATES THE TWO OBLIGATIONS.  A target whose factors CANCEL still reports the
union `{1,3}` as its support, so C11 ACCEPTS it — and the seam then claims a bit it never measures,
which is exactly the case for which `obMergedK`'s `Σ k − t` would be false.  Without the first
`#guard` the second could be passing for the wrong reason. -/
#guard (bt [[(.z, AA 0 0), (.z, AA 0 0)], [(.z, AA 1 0)]]).isNone
#guard (bi [[(.z, AA 0 0), (.z, AA 0 0)], [(.z, AA 1 0)]]).isSome
/-! ACCEPT — C12 is not a blanket refusal either. -/
#guard (bi [[(.x, AA 0 0)], [(.z, AA 0 1)]]).isNone
#guard (bi [[(.z, AA 0 0)], [(.z, AA 1 0)], [(.x, AA 0 0)]]).isNone
/-! REFUSE — the same operator twice is rank-deficient as well as overlapping. -/
#guard (bi [[(.z, AA 0 0)], [(.z, AA 0 0)]]).isSome
/-! REFUSE — DISTINCT BUT DEPENDENT, `P₃ = P₁·P₂`.  A `Nodup` check accepts this batch; the rank
does not.  This is the pin that shows de-duplication would have been the wrong fix. -/
#guard (bi [[(.z, AA 0 0)], [(.z, AA 1 0)], [(.z, AA 0 0), (.z, AA 1 0)]]).isSome
/-! the rank arithmetic underneath, independently of any code -/
#guard gf2Rank [2, 4] == 2
#guard gf2Rank [0, 4] == 1

/-! ### END TO END — the obligations must be WIRED, not merely defined.
`intra` holds EVERYTHING fixed but the two operators. -/
private def intra (t0 t1 : String) : String :=
  "codes:\n  FourTwoTwo [[4,2,2]]:\n" ++
  "    stab    X[0]X[1]X[2]X[3]\n    stab    Z[0]Z[1]Z[2]Z[3]\n" ++
  "    logX[0] X[0]X[1]\n    logZ[0] Z[1]Z[3]\n" ++
  "    logX[1] X[0]X[2]\n    logZ[1] Z[2]Z[3]\n" ++
  "  m422 [[4,0,2]]\n\n" ++
  "program[q: 2, c: 2, anc: 2] (FourTwoTwo[1] P):\n  alloc anc[0,2)\n" ++
  "  m422 T0 = mergeBatch " ++ t0 ++ " & " ++ t1 ++ " with anc[0,2)\n" ++
  "  extract T0[0][0] rounds=1 -> c[0,2)\n" ++
  "  " ++ t0 ++ " " ++ t1 ++ " = split T0\n" ++
  "  decode rounds=1 c[0,2)\n"

/-! ACCEPT: `X̄₀` on `{0,1}` beside `Z̄₁` on `{2,3}`. -/
#guard (parseQecSource (intra "X[P[0][0]]" "Z[P[0][1]]")).toOption.isSome
/-! REFUSE: `Z̄₀` on `{1,3}` beside `Z̄₁` on `{2,3}` — one qubit in common, and nothing else changed.
MEASURED before §9a: this file was ACCEPTED and reported a width-2 seam. -/
#guard (parseQecSource (intra "Z[P[0][0]]" "Z[P[0][1]]")).toOption.isNone
/-! REFUSE, on C12 and NOT on C11: a single target whose factors cancel to the identity.  `t = 1`
here, so `k = 2 − 1 = 1` and `obMergedK` is satisfied — this pin can only be dying on independence.
-/
#guard (parseQecSource
          ((intra "Z[P[0][0]]" "Z[P[0][1]]").replace
             "m422 T0 = mergeBatch Z[P[0][0]] & Z[P[0][1]]"
             "m422 T0 = mergeBatch Z[P[0][0]] Z[P[0][0]]" |>.replace
             "m422 [[4,0,2]]" "m422 [[4,1,2]]")).toOption.isNone

end BatchDisjointPins

end FormalRV.QParamQEC.File
