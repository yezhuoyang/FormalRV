import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.HoareWindowValue
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.IdealIQFTRead

/-!
The aligned exponent-window factor (`geExpWord`, `geFactor` with a window never crossing the
register split), evaluated through QParamSpec in any define table that carries those bodies.
Natural subtraction is justified by the window alignment assumptions; it is not silently
substituted for complex subtraction. GE2021's source now uses the straddled factor
(`HoareStraddledExponent`); CainXu2026's source carries these bodies.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

namespace FormalRV.Audit.GidneyEkera2021.HoareModularTableValue

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CorpusShor
open FormalRV.Audit.GidneyEkera2021.SemanticProof
open FormalRV.Audit.GidneyEkera2021.HoareWindowValue

def expWordN (w nA count m e : Nat) : Nat :=
  revN w e * 2 ^ (if m * w < nA then nA - (m + 1) * w else count * w - (m + 1) * w)

def factorN (N g gInv w nA count m e : Nat) : Nat :=
  if m * w < nA then g ^ expWordN w nA count m e % N
  else gInv ^ ((N + 1) * expWordN w nA count m e) % N

def windowStart : SExpr := .mul (.var "m") (.var "wExp")
def windowEnd : SExpr := .mul (.add (.var "m") (.lit 1)) (.var "wExp")
def expWordBody : SExpr :=
  .mul (.app "rev" [.var "e", .var "wExp"])
    (.pow (.lit 2) (.iteCmp .lt windowStart (.var "nA")
      (.sub (.var "nA") windowEnd) (.sub (.mul (.var "numMults") (.var "wExp")) windowEnd)))
def wordCall : SExpr :=
  .app "geExpWord" [.var "wExp", .var "nA", .var "numMults", .var "m", .var "e"]
def factorBody : SExpr :=
  .iteCmp .lt windowStart (.var "nA") (.mod (.pow (.var "g") wordCall) (.var "N"))
    (.mod (.pow (.var "gInv") (.mul (.add (.var "N") (.lit 1)) wordCall)) (.var "N"))

def bitBodyA : SExpr := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2)
def wordParams : List String := ["wExp", "nA", "numMults", "m", "e"]
def factorParams : List String := ["N", "g", "gInv", "wExp", "nA", "numMults", "m", "e"]

/-- the lookups a define table must answer to evaluate the aligned factor -/
structure OldFactorDefs (de : DefEnv) : Prop where
  bit : de.find? (fun p => p.1 == "bit") = some ("bit", { params := ["e", "k"], body := bitBodyA })
  rev : de.find? (fun p => p.1 == "rev") = some ("rev", { params := ["x", "n"], body := geRevBody })
  word : de.find? (fun p ↦ p.1 == "geExpWord") =
    some ("geExpWord", { params := wordParams, body := expWordBody })
  factor : de.find? (fun p ↦ p.1 == "geFactor") =
    some ("geFactor", { params := factorParams, body := factorBody })

/-- `rev`, evaluated in any table carrying it -/
theorem rev_valueD (de : DefEnv) (hd : OldFactorDefs de) (F : Nat) (c : Ctx) (Z W : SExpr)
    (z w : Nat) (hZ : SExpr.evalF de (F+1) c Z = (z : ℂ))
    (hW : SExpr.evalF de (F+1) c W = (w : ℂ)) :
    SExpr.evalF de (F+2) c (SExpr.app "rev" [Z, W]) = ((revN w z : Nat) : ℂ) := by
  have hunf : SExpr.evalF de (F+2) c (SExpr.app "rev" [Z, W])
      = SExpr.evalF de (F+1)
          { c with vars := [("x", SExpr.evalF de (F+1) c Z),
                            ("n", SExpr.evalF de (F+1) c W)] ++ c.vars }
          geRevBody := by
    show SExpr.evalF de ((F+1)+1) c (SExpr.app "rev" [Z, W]) = _
    conv_lhs => rw [SExpr.evalF]
    rw [hd.rev]
    rfl
  rw [hunf, hZ, hW, geRevBody]
  set c' : Ctx := { c with vars := [("x", ((z : Nat) : ℂ)), ("n", ((w : Nat) : ℂ))] ++ c.vars }
    with hc'
  have hn' : c'.lookupVar "n" = ((w : Nat) : ℂ) := by rw [hc']; simp [Ctx.lookupVar]
  have hx' : ∀ (zz : ℂ), (c'.withVar "i" zz).lookupVar "x" = ((z : Nat) : ℂ) := by
    intro zz; rw [hc']; simp [Ctx.withVar, Ctx.lookupVar]
  have hn2 : ∀ (zz : ℂ), (c'.withVar "i" zz).lookupVar "n" = ((w : Nat) : ℂ) := by
    intro zz; rw [hc']; simp [Ctx.withVar, Ctx.lookupVar]
  have hi2 : ∀ (k : Nat), (c'.withVar "i" ((k : Nat) : ℂ)).lookupVar "i" = ((k : Nat) : ℂ) := by
    intro k; simp [Ctx.withVar, Ctx.lookupVar]
  rw [valN_sum de (F+1) c' "i" (.var "n") _ w (fun k => bitN z k * 2 ^ (w - 1 - k))
        (valN_var _ _ _ _ _ hn')
        (fun k hk => by
          refine valN_mul _ _ _ _ _ (bitN z k) (2 ^ (w - 1 - k)) ?_ ?_
          · exact bit_value_gen de hd.bit F (c'.withVar "i" ((k : Nat) : ℂ))
              (.var "x") (.var "i") z k (valN_var _ _ _ _ _ (hx' _))
              (valN_var _ _ _ _ _ (hi2 k))
          · refine valN_pow _ _ _ _ _ 2 (w - 1 - k) (valN_lit _ _ _ _) ?_
            refine valN_sub _ _ _ _ _ (w - 1) k ?_ (valN_var _ _ _ _ _ (hi2 k)) (by omega)
            exact valN_sub _ _ _ _ _ w 1 (valN_var _ _ _ _ _ (hn2 _))
              (valN_lit _ _ _ _) (by omega))]
  rw [revN, ge_revBitsN_foldl]

private theorem valN_if_lt (de : DefEnv) (fuel : Nat) (c : Ctx)
    (l r a b : SExpr) (x y n : Nat)
    (hl : SExpr.evalF de fuel c l = (x : ℂ)) (hr : SExpr.evalF de fuel c r = (y : ℂ))
    (ha : x < y → SExpr.evalF de fuel c a = (n : ℂ))
    (hb : ¬ x < y → SExpr.evalF de fuel c b = (n : ℂ)) :
    SExpr.evalF de fuel c (.iteCmp .lt l r a b) = (n : ℂ) := by
  conv_lhs => rw [SExpr.evalF]
  rw [hl, hr]
  have hc : cmpHolds .lt (x : ℂ) (y : ℂ) = decide (x < y) := by
    simp [cmpHolds]
  rw [hc]
  by_cases h : x < y
  · rw [if_pos (by simp [h])]; exact ha h
  · rw [if_neg (by simp [h])]; exact hb h

/-- The exponent-register split never cuts a window under the parsed divisibility guard. -/
theorem aligned_window_end (w nA m : Nat) (hw : 0 < w) (halign : nA % w = 0)
    (hm : m * w < nA) : (m + 1) * w ≤ nA := by
  have he : nA / w * w = nA := by
    simpa [Nat.mul_comm, halign] using Nat.div_add_mod nA w
  have hlt : m < nA / w := (Nat.mul_lt_mul_right hw).mp (by simpa [he] using hm)
  calc
    (m + 1) * w ≤ (nA / w) * w := Nat.mul_le_mul_right w (by omega)
    _ = nA := he

theorem exp_word_value (de : DefEnv) (hd : OldFactorDefs de) (F : Nat) (c : Ctx)
    (args : List SExpr)
    (w nA count m e : Nat) (hw : 0 < w) (halign : nA % w = 0) (hm : m < count)
    (hargs : args.map (SExpr.evalF de (F + 2) c) =
      [(w : ℂ), (nA : ℂ), (count : ℂ), (m : ℂ), (e : ℂ)]) :
    SExpr.evalF de (F + 3) c (.app "geExpWord" args) = (expWordN w nA count m e : ℂ) := by
  rw [evalF_app_any de (F + 2) c _ _ _ _ hd.word, hargs]
  let c' : Ctx := { c with vars := [("wExp", (w : ℂ)), ("nA", (nA : ℂ)),
    ("numMults", (count : ℂ)), ("m", (m : ℂ)), ("e", (e : ℂ))] ++ c.vars }
  change SExpr.evalF de (F + 2) c' expWordBody = _
  have hv (name : String) (n : Nat) (hn : c'.lookupVar name = (n : ℂ)) :
      SExpr.evalF de (F + 2) c' (.var name) = (n : ℂ) := valN_var _ _ _ _ _ hn
  have hend : SExpr.evalF de (F + 2) c' windowEnd = ((m + 1) * w : ℕ) :=
    valN_mul _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (hv "m" m rfl) (valN_lit _ _ _ _))
      (hv "wExp" w rfl)
  unfold expWordBody expWordN
  apply valN_mul _ _ _ _ _ _ _
  · exact rev_valueD de hd F c' (.var "e") (.var "wExp") e w
      (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)
  · apply valN_pow _ _ _ _ _ 2 _ (valN_lit _ _ _ _)
    apply valN_if_lt _ _ _ _ _ _ _ (m * w) nA _
      (valN_mul _ _ _ _ _ _ _ (hv "m" m rfl) (hv "wExp" w rfl)) (hv "nA" nA rfl)
    · intro h
      rw [if_pos h]
      exact valN_sub _ _ _ _ _ _ _ (hv "nA" nA rfl) hend (aligned_window_end w nA m hw halign h)
    · intro h
      rw [if_neg h]
      exact valN_sub _ _ _ _ _ _ _
        (valN_mul _ _ _ _ _ _ _ (hv "numMults" count rfl) (hv "wExp" w rfl)) hend
        (Nat.mul_le_mul_right w (by omega))

theorem factor_value (de : DefEnv) (hd : OldFactorDefs de) (F : Nat) (c : Ctx)
    (args : List SExpr)
    (N g gInv w nA count m e : Nat) (hN : 0 < N) (hw : 0 < w)
    (halign : nA % w = 0) (hm : m < count)
    (hargs : args.map (SExpr.evalF de (F + 3) c) =
      [(N : ℂ), (g : ℂ), (gInv : ℂ), (w : ℂ), (nA : ℂ), (count : ℂ), (m : ℂ), (e : ℂ)]) :
    SExpr.evalF de (F + 4) c (.app "geFactor" args) = (factorN N g gInv w nA count m e : ℂ) := by
  rw [evalF_app_any de (F + 3) c _ _ _ _ hd.factor, hargs]
  let c' : Ctx := { c with vars := [("N", (N : ℂ)), ("g", (g : ℂ)), ("gInv", (gInv : ℂ)),
    ("wExp", (w : ℂ)), ("nA", (nA : ℂ)), ("numMults", (count : ℂ)),
    ("m", (m : ℂ)), ("e", (e : ℂ))] ++ c.vars }
  change SExpr.evalF de (F + 3) c' factorBody = _
  have hv (name : String) (n : Nat) (hn : c'.lookupVar name = (n : ℂ)) :
      SExpr.evalF de (F + 3) c' (.var name) = (n : ℂ) := valN_var _ _ _ _ _ hn
  have hexp : SExpr.evalF de (F + 3) c' wordCall = (expWordN w nA count m e : ℂ) :=
    exp_word_value de hd F c' _ w nA count m e hw halign hm
      (by simp [c', SExpr.evalF, Ctx.lookupVar])
  unfold factorBody factorN
  apply valN_if_lt _ _ _ _ _ _ _ (m * w) nA _
    (valN_mul _ _ _ _ _ _ _ (hv "m" m rfl) (hv "wExp" w rfl)) (hv "nA" nA rfl)
  · intro h
    rw [if_pos h]
    exact valN_mod _ _ _ _ _ _ _
      (valN_pow _ _ _ _ _ _ _ (hv "g" g rfl) hexp) (hv "N" N rfl) hN
  · intro h
    rw [if_neg h]
    exact valN_mod _ _ _ _ _ _ _
      (valN_pow _ _ _ _ _ _ _ (hv "gInv" gInv rfl)
        (valN_mul _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (hv "N" N rfl) (valN_lit _ _ _ _)) hexp))
      (hv "N" N rfl) hN

theorem factor_lt (N g gInv w nA count m e : Nat) (hN : 0 < N) :
    factorN N g gInv w nA count m e < N := by
  unfold factorN
  split <;> exact Nat.mod_lt _ hN

/-- Swapping the public multiplier and its inverse really inverts either exponent branch. -/
theorem factor_inverse (N g gInv w nA count m e : Nat)
    (hInv : (g * gInv) % N = 1 % N) :
    (factorN N g gInv w nA count m e * factorN N gInv g w nA count m e) % N = 1 % N := by
  have hp (k : Nat) : (g ^ k % N * (gInv ^ k % N)) % N = 1 % N := by
    have h := Nat.ModEq.pow k hInv
    rw [← Nat.mul_mod]
    simpa only [Nat.ModEq, mul_pow, one_pow] using h
  unfold factorN
  split
  · exact hp _
  · simpa only [Nat.mul_comm] using hp ((N + 1) * expWordN w nA count m e)

def tableValueN (bits N g gInv wExp wMul gSep pieceLen nA count m pass k a : Nat) : Nat :=
  ((if pass = 0 then factorN N g gInv wExp nA count m (a % 2 ^ wExp)
    else N - factorN N gInv g wExp nA count m (a % 2 ^ wExp)) *
    sourceWindowN bits gSep pieceLen wMul k (a / 2 ^ wExp)) % N

/-- The low address bits select the exponent; the high bits select the source window. -/
theorem table_packed_address (bits N g gInv wExp wMul gSep pieceLen nA count m pass k e y : Nat)
    (he : e < 2 ^ wExp) :
    tableValueN bits N g gInv wExp wMul gSep pieceLen nA count m pass k (e + 2 ^ wExp * y) =
      ((if pass = 0 then factorN N g gInv wExp nA count m e
        else N - factorN N gInv g wExp nA count m e) *
        sourceWindowN bits gSep pieceLen wMul k y) % N := by
  have hmod : (e + 2 ^ wExp * y) % 2 ^ wExp = e := by
    simp [Nat.add_mod, Nat.mod_eq_of_lt he]
  have hdiv : (e + 2 ^ wExp * y) / 2 ^ wExp = y := by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt he, zero_add]
  simp only [tableValueN, hmod, hdiv]

/-- Summing the actual source table entries implements either multiplication pass. -/
theorem table_window_sum_correct (n N g gInv wExp wMul nA count m pass windows e y : Nat)
    (hn : 0 < n) (he : e < 2 ^ wExp) (hy : y < 2 ^ n) (hfit : n ≤ wMul * windows) :
    (∑ k ∈ Finset.range windows,
      tableValueN n N g gInv wExp wMul n n nA count m pass k
        (e + 2 ^ wExp * FormalRV.Shor.WindowedArith.window wMul y k)) % N =
      (if pass = 0 then factorN N g gInv wExp nA count m e
        else N - factorN N gInv g wExp nA count m e) * y % N := by
  simp_rw [table_packed_address _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he]
  exact window_table_sum_correct n wMul windows _ N y hn hy hfit

/-- The second source pass clears the old logical value because it adds the negative inverse. -/
theorem second_pass_clears (N g gInv w nA count m e x : Nat) (hN : 0 < N)
    (hInv : (g * gInv) % N = 1 % N) :
    (x + (N - factorN N gInv g w nA count m e) *
      (factorN N g gInv w nA count m e * x % N)) % N = 0 := by
  have hinv : (factorN N g gInv w nA count m e : ZMod N) *
      (factorN N gInv g w nA count m e : ZMod N) = 1 := by
    simpa only [Nat.cast_mul, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff' _ _ N).mpr (factor_inverse N g gInv w nA count m e hInv)
  have hz : ((x + (N - factorN N gInv g w nA count m e) *
      (factorN N g gInv w nA count m e * x % N) : Nat) : ZMod N) = 0 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (factor_lt _ _ _ _ _ _ _ _ hN).le,
      ZMod.natCast_self, ZMod.natCast_mod, Nat.cast_mul, zero_sub]
    calc
      (x : ZMod N) + -(factorN N gInv g w nA count m e : ZMod N) *
          ((factorN N g gInv w nA count m e : ZMod N) * x) =
          x - ((factorN N g gInv w nA count m e : ZMod N) *
            (factorN N gInv g w nA count m e : ZMod N)) * x := by ring
      _ = 0 := by rw [hinv, one_mul, sub_self]
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ N).mp hz)

#verify_clean rev_valueD
#verify_clean aligned_window_end
#verify_clean exp_word_value
#verify_clean factor_value
#verify_clean factor_lt
#verify_clean factor_inverse
#verify_clean table_packed_address
#verify_clean table_window_sum_correct
#verify_clean second_pass_clears

end FormalRV.Audit.GidneyEkera2021.HoareModularTableValue
