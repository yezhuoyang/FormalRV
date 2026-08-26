/-
  scripts/ProbeG25OnePrimeDev.lean — SCRATCH DEV MODULE for §31 (`gOnePrime`).
  ⚠ NOT A DELIVERABLE.  Everything here is moved into
  `FormalRV/Audit/Gidney2025/ResourceProof.lean` once it builds.
-/
import FormalRV.Audit.Gidney2025.ResourceProof

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParam (elabAt)

/-! ⚠ DEV-ONLY SHIM.  These four are `private` in `ResourceProof.lean` and therefore invisible
here; they are re-derived verbatim so the dev module type-checks.  DELETED ON MERGE. -/

theorem evalF_sum_fin (f : Nat) (c : Ctx) (v : String) (bd bo : SExpr)
    (n : Nat) (g : Nat → Nat) (hn : toN (SExpr.evalF gDefs f c bd) = n)
    (hpt : ∀ j, j < n → SExpr.evalF gDefs f (c.withVar v ((j : ℕ) : ℂ)) bo = ((g j : ℕ) : ℂ)) :
    SExpr.evalF gDefs f c (.sum v bd bo) = ((∑ j ∈ Finset.range n, g j : ℕ) : ℂ) := by
  rw [evalF_sum_nat gDefs f c v bd bo n g hn hpt, Meaning.sum_map_range_eq_finset_sum]

theorem l3Trip_toff' (w3 e W3b tv md : Nat) (tb : Nat → Nat) (u : Nat) :
    (l3Trip w3 e W3b tv md tb u).toff
      = W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 2 * (e + 1)) := by
  show (∑ _v ∈ Finset.range W3b, (2 ^ (2 * w3) - 2 * w3 - 1 + 2 * (e + 1))) = _
  simp

theorem l3Trip_meas' (w3 e W3b tv md : Nat) (tb : Nat → Nat) (u : Nat) :
    (l3Trip w3 e W3b tv md tb u).meas
      = W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2) + (e + 2) := by
  show (∑ _v ∈ Finset.range W3b, (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2)) + (e + 2) = _
  simp

theorem l3Total_toff (w3 W3a W3b e tv md : Nat) (tb : Nat → Nat) :
    (l3Total w3 W3a W3b e tv md tb).toff
      = 2 ^ (2 * w3) - 2 * w3 - 1
        + (W3a - 2) * W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 2 * (e + 1)) := by
  show (lookupPPCost (2 * w3) (e + 2) tv tb).toff
      + ∑ u ∈ Finset.range (W3a - 2), (l3Trip w3 e W3b tv md tb u).toff = _
  rw [Finset.sum_congr rfl (fun u _ => l3Trip_toff' w3 e W3b tv md tb u)]
  simp only [lookupPPCost, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

theorem l3Total_meas (w3 W3a W3b e tv md : Nat) (tb : Nat → Nat) :
    (l3Total w3 W3a W3b e tv md tb).meas
      = 2 ^ (2 * w3) - 2 * w3 - 1
        + (W3a - 2) * (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2) + (e + 1) + 1)
        + (e + 1) + 1 := by
  show (lookupPPCost (2 * w3) (e + 2) tv tb).meas
      + (∑ u ∈ Finset.range (W3a - 2), (l3Trip w3 e W3b tv md tb u).meas) + (e + 2) = _
  rw [Finset.sum_congr rfl (fun u _ => l3Trip_meas' w3 e W3b tv md tb u)]
  simp only [lookupPPCost, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

theorem l3Total_cliff (w3 W3a W3b e tv md : Nat) (tb : Nat → Nat) :
    (l3Total w3 W3a W3b e tv md tb).cliff
      = 4 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff
        + (∑ u ∈ Finset.range (W3a - 2), ∑ v ∈ Finset.range W3b,
             (l3Inner w3 e W3b tv md tb u v).cliff)
        + (W3a - 2) * 5 * (e + 1 + 1) + (e + 1) + 1 := by
  show 2 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff + 2 * w3
      + (∑ u ∈ Finset.range (W3a - 2), (l3Trip w3 e W3b tv md tb u).cliff) + (e + 2) = _
  rw [Finset.sum_congr rfl (fun u _ => show (l3Trip w3 e W3b tv md tb u).cliff
        = (∑ v ∈ Finset.range W3b, (l3Inner w3 e W3b tv md tb u v).cliff) + 5 * (e + 2) from by
      show (∑ v ∈ Finset.range W3b, (l3Inner w3 e W3b tv md tb u v).cliff)
          + 3 * (e + 2) + 2 * (e + 2) = _
      ring),
      Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-! ### §31a THE PARSE — `gOnePrime`'s body, off the `repr` dump, with its TWO parameters
abstracted. -/

def onePrimeBody (i cb : GExpr) : Circ :=
  Circ.seq
    (Circ.call
      "gLoop1"
      [GExpr.var "W1",
       GExpr.var "w1",
       GExpr.var "m",
       GExpr.var "D",
       GExpr.var "expBase",
       GExpr.var "dlogBase",
       GExpr.var "addrBase",
       GExpr.var "ppBase",
       GExpr.add
         (GExpr.mul
           (i)
           (GExpr.var "primeStride"))
         (GExpr.var "offL1"),
       cb]
      (MapExpr.idM))
    (Circ.seq
      (Circ.call
        "gLoop2"
        [GExpr.var "D",
         GExpr.var "cl",
         GExpr.idx "Pm1" (i),
         GExpr.var "dlogBase",
         GExpr.add
           (cb)
           (GExpr.mul
             (GExpr.var "W1")
             (GExpr.sub
               (GExpr.add
                 (GExpr.sub
                   (GExpr.pow
                     (GExpr.lit 2)
                     (GExpr.var "w1"))
                   (GExpr.var "w1"))
                 (GExpr.mul
                   (GExpr.lit 2)
                   (GExpr.var "D")))
               (GExpr.lit 2)))]
        (MapExpr.idM))
      (Circ.seq
        (Circ.call
          "gLoop3"
          [GExpr.var "w3",
           GExpr.var "W3a",
           GExpr.var "W3b",
           GExpr.var "ell",
           GExpr.idx "Pmod" (i),
           GExpr.var "dlogBase",
           GExpr.var "resBase",
           GExpr.var "addrBase",
           GExpr.var "ppBase",
           GExpr.var "helpBase",
           GExpr.add
             (GExpr.mul
               (i)
               (GExpr.var "primeStride"))
             (GExpr.var "offL3c"),
           GExpr.var "recBase",
           GExpr.add
             (GExpr.add
               (cb)
               (GExpr.mul
                 (GExpr.var "W1")
                 (GExpr.sub
                   (GExpr.add
                     (GExpr.sub
                       (GExpr.pow
                         (GExpr.lit 2)
                         (GExpr.var "w1"))
                       (GExpr.var "w1"))
                     (GExpr.mul
                       (GExpr.lit 2)
                       (GExpr.var "D")))
                   (GExpr.lit 2))))
             (GExpr.mul
               (GExpr.sub
                 (GExpr.var "D")
                 (GExpr.var "cl"))
               (GExpr.sub
                 (GExpr.add
                   (GExpr.var "D")
                   (GExpr.var "cl"))
                 (GExpr.lit 2)))]
          (MapExpr.idM))
        (Circ.seq
          (Circ.call
            "gLoop4"
            [GExpr.var "w4",
             GExpr.var "W4",
             GExpr.var "f",
             GExpr.var "trunc",
             GExpr.var "resBase",
             GExpr.var "accBase",
             GExpr.var "addrBase",
             GExpr.var "ppBase",
             GExpr.add
               (GExpr.mul
                 (i)
                 (GExpr.var "primeStride"))
               (GExpr.var "offL4"),
             GExpr.add
               (GExpr.add
                 (GExpr.add
                   (cb)
                   (GExpr.mul
                     (GExpr.var "W1")
                     (GExpr.sub
                       (GExpr.add
                         (GExpr.sub
                           (GExpr.pow
                             (GExpr.lit 2)
                             (GExpr.var "w1"))
                           (GExpr.var "w1"))
                         (GExpr.mul
                           (GExpr.lit 2)
                           (GExpr.var "D")))
                       (GExpr.lit 2))))
                 (GExpr.mul
                   (GExpr.sub
                     (GExpr.var "D")
                     (GExpr.var "cl"))
                   (GExpr.sub
                     (GExpr.add
                       (GExpr.var "D")
                       (GExpr.var "cl"))
                     (GExpr.lit 2))))
               (GExpr.add
                 (GExpr.add
                   (GExpr.add
                     (GExpr.sub
                       (GExpr.sub
                         (GExpr.pow
                           (GExpr.lit 2)
                           (GExpr.mul
                             (GExpr.lit 2)
                             (GExpr.var "w3")))
                         (GExpr.mul
                           (GExpr.lit 2)
                           (GExpr.var "w3")))
                       (GExpr.lit 1))
                     (GExpr.mul
                       (GExpr.sub
                         (GExpr.var "W3a")
                         (GExpr.lit 2))
                       (GExpr.add
                         (GExpr.add
                           (GExpr.mul
                             (GExpr.var "W3b")
                             (GExpr.add
                               (GExpr.sub
                                 (GExpr.pow
                                   (GExpr.lit 2)
                                   (GExpr.mul
                                     (GExpr.lit 2)
                                     (GExpr.var "w3")))
                                 (GExpr.mul
                                   (GExpr.lit 2)
                                   (GExpr.var "w3")))
                               (GExpr.mul
                                 (GExpr.lit 3)
                                 (GExpr.var "ell"))))
                           (GExpr.var "ell"))
                         (GExpr.lit 1))))
                   (GExpr.var "ell"))
                 (GExpr.lit 1))]
            (MapExpr.idM))
          (Circ.seq
            (Circ.call
              "gUnloop3"
              [GExpr.var "w3",
               GExpr.var "W3a",
               GExpr.var "W3b",
               GExpr.var "ell",
               GExpr.idx "Pmod" (i),
               GExpr.var "dlogBase",
               GExpr.var "resBase",
               GExpr.var "addrBase",
               GExpr.var "ppBase",
               GExpr.var "helpBase",
               GExpr.add
                 (GExpr.mul
                   (i)
                   (GExpr.var "primeStride"))
                 (GExpr.var "offL3b"),
               GExpr.add
                 (GExpr.mul
                   (i)
                   (GExpr.var "primeStride"))
                 (GExpr.var "offL3c"),
               GExpr.add
                 (GExpr.mul
                   (i)
                   (GExpr.var "primeStride"))
                 (GExpr.var "offL3a"),
               GExpr.var "recBase",
               GExpr.add
                 (GExpr.add
                   (GExpr.add
                     (GExpr.add
                       (cb)
                       (GExpr.mul
                         (GExpr.var "W1")
                         (GExpr.sub
                           (GExpr.add
                             (GExpr.sub
                               (GExpr.pow
                                 (GExpr.lit 2)
                                 (GExpr.var "w1"))
                               (GExpr.var "w1"))
                             (GExpr.mul
                               (GExpr.lit 2)
                               (GExpr.var "D")))
                           (GExpr.lit 2))))
                     (GExpr.mul
                       (GExpr.sub
                         (GExpr.var "D")
                         (GExpr.var "cl"))
                       (GExpr.sub
                         (GExpr.add
                           (GExpr.var "D")
                           (GExpr.var "cl"))
                         (GExpr.lit 2))))
                   (GExpr.add
                     (GExpr.add
                       (GExpr.add
                         (GExpr.sub
                           (GExpr.sub
                             (GExpr.pow
                               (GExpr.lit 2)
                               (GExpr.mul
                                 (GExpr.lit 2)
                                 (GExpr.var "w3")))
                             (GExpr.mul
                               (GExpr.lit 2)
                               (GExpr.var "w3")))
                           (GExpr.lit 1))
                         (GExpr.mul
                           (GExpr.sub
                             (GExpr.var "W3a")
                             (GExpr.lit 2))
                           (GExpr.add
                             (GExpr.add
                               (GExpr.mul
                                 (GExpr.var "W3b")
                                 (GExpr.add
                                   (GExpr.sub
                                     (GExpr.pow
                                       (GExpr.lit 2)
                                       (GExpr.mul
                                         (GExpr.lit 2)
                                         (GExpr.var "w3")))
                                     (GExpr.mul
                                       (GExpr.lit 2)
                                       (GExpr.var "w3")))
                                   (GExpr.mul
                                     (GExpr.lit 3)
                                     (GExpr.var "ell"))))
                               (GExpr.var "ell"))
                             (GExpr.lit 1))))
                       (GExpr.var "ell"))
                     (GExpr.lit 1)))
                 (GExpr.mul
                   (GExpr.var "W4")
                   (GExpr.sub
                     (GExpr.add
                       (GExpr.add
                         (GExpr.add
                           (GExpr.mul
                             (GExpr.lit 2)
                             (GExpr.sub
                               (GExpr.pow
                                 (GExpr.lit 2)
                                 (GExpr.var "w4"))
                               (GExpr.var "w4")))
                           (GExpr.mul
                             (GExpr.lit 5)
                             (GExpr.var "f")))
                         (GExpr.pow
                           (GExpr.lit 2)
                           (GExpr.div
                             (GExpr.var "w4")
                             (GExpr.lit 2))))
                       (GExpr.pow
                         (GExpr.lit 2)
                         (GExpr.sub
                           (GExpr.var "w4")
                           (GExpr.div
                             (GExpr.var "w4")
                             (GExpr.lit 2)))))
                     (GExpr.var "w4")))]
              (MapExpr.idM))
            (Circ.call
              "gUnloop2"
              [GExpr.var "D",
               GExpr.var "cl",
               GExpr.idx "Pm1" (i),
               GExpr.var "dlogBase",
               GExpr.add
                 (GExpr.add
                   (GExpr.add
                     (GExpr.add
                       (GExpr.add
                         (cb)
                         (GExpr.mul
                           (GExpr.var "W1")
                           (GExpr.sub
                             (GExpr.add
                               (GExpr.sub
                                 (GExpr.pow
                                   (GExpr.lit 2)
                                   (GExpr.var "w1"))
                                 (GExpr.var "w1"))
                               (GExpr.mul
                                 (GExpr.lit 2)
                                 (GExpr.var "D")))
                             (GExpr.lit 2))))
                       (GExpr.mul
                         (GExpr.sub
                           (GExpr.var "D")
                           (GExpr.var "cl"))
                         (GExpr.sub
                           (GExpr.add
                             (GExpr.var "D")
                             (GExpr.var "cl"))
                           (GExpr.lit 2))))
                     (GExpr.add
                       (GExpr.add
                         (GExpr.add
                           (GExpr.sub
                             (GExpr.sub
                               (GExpr.pow
                                 (GExpr.lit 2)
                                 (GExpr.mul
                                   (GExpr.lit 2)
                                   (GExpr.var "w3")))
                               (GExpr.mul
                                 (GExpr.lit 2)
                                 (GExpr.var "w3")))
                             (GExpr.lit 1))
                           (GExpr.mul
                             (GExpr.sub
                               (GExpr.var "W3a")
                               (GExpr.lit 2))
                             (GExpr.add
                               (GExpr.add
                                 (GExpr.mul
                                   (GExpr.var "W3b")
                                   (GExpr.add
                                     (GExpr.sub
                                       (GExpr.pow
                                         (GExpr.lit 2)
                                         (GExpr.mul
                                           (GExpr.lit 2)
                                           (GExpr.var "w3")))
                                       (GExpr.mul
                                         (GExpr.lit 2)
                                         (GExpr.var "w3")))
                                     (GExpr.mul
                                       (GExpr.lit 3)
                                       (GExpr.var "ell"))))
                                 (GExpr.var "ell"))
                               (GExpr.lit 1))))
                         (GExpr.var "ell"))
                       (GExpr.lit 1)))
                   (GExpr.mul
                     (GExpr.var "W4")
                     (GExpr.sub
                       (GExpr.add
                         (GExpr.add
                           (GExpr.add
                             (GExpr.mul
                               (GExpr.lit 2)
                               (GExpr.sub
                                 (GExpr.pow
                                   (GExpr.lit 2)
                                   (GExpr.var "w4"))
                                 (GExpr.var "w4")))
                             (GExpr.mul
                               (GExpr.lit 5)
                               (GExpr.var "f")))
                           (GExpr.pow
                             (GExpr.lit 2)
                             (GExpr.div
                               (GExpr.var "w4")
                               (GExpr.lit 2))))
                         (GExpr.pow
                           (GExpr.lit 2)
                           (GExpr.sub
                             (GExpr.var "w4")
                             (GExpr.div
                               (GExpr.var "w4")
                               (GExpr.lit 2)))))
                       (GExpr.var "w4"))))
                 (GExpr.add
                   (GExpr.add
                     (GExpr.add
                       (GExpr.mul
                         (GExpr.sub
                           (GExpr.var "W3a")
                           (GExpr.lit 2))
                         (GExpr.mul
                           (GExpr.mul
                             (GExpr.lit 2)
                             (GExpr.var "W3b"))
                           (GExpr.add
                             (GExpr.add
                               (GExpr.add
                                 (GExpr.mul
                                   (GExpr.lit 2)
                                   (GExpr.sub
                                     (GExpr.sub
                                       (GExpr.pow
                                         (GExpr.lit 2)
                                         (GExpr.mul
                                           (GExpr.lit 2)
                                           (GExpr.var "w3")))
                                       (GExpr.mul
                                         (GExpr.lit 2)
                                         (GExpr.var "w3")))
                                     (GExpr.lit 1)))
                                 (GExpr.mul
                                   (GExpr.lit 5)
                                   (GExpr.var "ell")))
                               (GExpr.lit 5))
                             (GExpr.mul
                               (GExpr.lit 2)
                               (GExpr.sub
                                 (GExpr.sub
                                   (GExpr.pow
                                     (GExpr.lit 2)
                                     (GExpr.var "w3"))
                                   (GExpr.var "w3"))
                                 (GExpr.lit 1))))))
                       (GExpr.mul
                         (GExpr.lit 2)
                         (GExpr.var "ell")))
                     (GExpr.lit 2))
                   (GExpr.mul
                     (GExpr.lit 2)
                     (GExpr.sub
                       (GExpr.sub
                         (GExpr.pow
                           (GExpr.lit 2)
                           (GExpr.var "w3"))
                         (GExpr.var "w3"))
                       (GExpr.lit 1))))]
              (MapExpr.idM))))))


theorem gOnePrime_defines :
    ∃ d : GadgetDef, GadgetEnv.find gGadgets "gOnePrime" = some d
      ∧ d.params = ["i", "cb"] ∧ d.body = onePrimeBody (.var "i") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

theorem onePrimeBody_substE (x y : GExpr) :
    (onePrimeBody (.var "i") (.var "cb")).substE [("i", x), ("cb", y)] = onePrimeBody x y := rfl

/-! ### §31b THE TEN SPEC LEMMAS, RE-STATED `Ctx`-GENERAL, AND `pAt` -/

theorem evalF_iteCmp_any (de : DefEnv) (f : Nat) (c : Ctx) (op : CmpOp) (l r a b : SExpr) :
    SExpr.evalF de f c (.iteCmp op l r a b)
      = (if cmpHolds op (SExpr.evalF de f c l) (SExpr.evalF de f c r)
         then SExpr.evalF de f c a else SExpr.evalF de f c b) := by
  simp [SExpr.evalF]

def pAtN (i : Nat) : Nat :=
  if i % 6 = 0 then 35597 else if i % 6 = 1 then 44071 else if i % 6 = 2 then 46103
  else if i % 6 = 3 then 53719 else if i % 6 = 4 then 55819 else 65171

theorem gPAt_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "pAt") = some ("pAt", d)
      ∧ d.params = ["i"]
      ∧ d.body =
          SExpr.iteCmp .eq (SExpr.mod (.var "i") (.lit 6)) (.lit 0) (.lit 35597)
            (SExpr.iteCmp .eq (SExpr.mod (.var "i") (.lit 6)) (.lit 1) (.lit 44071)
              (SExpr.iteCmp .eq (SExpr.mod (.var "i") (.lit 6)) (.lit 2) (.lit 46103)
                (SExpr.iteCmp .eq (SExpr.mod (.var "i") (.lit 6)) (.lit 3) (.lit 53719)
                  (SExpr.iteCmp .eq (SExpr.mod (.var "i") (.lit 6)) (.lit 4) (.lit 55819)
                    (.lit 65171))))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem pAt_app_value (F : Nat) (c : Ctx) (iE : SExpr) (iv : Nat)
    (hi : SExpr.evalF gDefs (F + 1) c iE = ((iv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 2) c (SExpr.app "pAt" [iE]) = ((pAtN iv : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gPAt_lookup
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app_any gDefs (F + 1) c "pAt" "pAt" [iE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["i"].zip ([iE].map (fun a => SExpr.evalF gDefs (F + 1) c a))) ++ c.vars } with hc1
  have hiv : c1.lookupVar "i" = ((iv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hi]
  have hmod : SExpr.evalF gDefs (F + 1) c1 (SExpr.mod (.var "i") (.lit 6))
      = (((iv % 6 : ℕ)) : ℂ) :=
    evalF_mod_nat gDefs (F + 1) c1 _ _ iv 6 (by norm_num)
      (by rw [evalF_var_any, hiv]) (evalF_lit_any _ _ _ _)
  simp only [evalF_iteCmp_any, hmod, evalF_lit_any, cmpHolds, Nat.cast_inj, decide_eq_true_eq,
    pAtN]
  split_ifs <;> norm_num

/-! §31b-i `toffL2` / `toffU2` / `cliffL2` / `cliffU2` at an ARBITRARY `Ctx` and ARBITRARY
argument `SExpr`s.  §16d's four are pinned to `gCtxD`, which `gOnePrime`'s callee context is not. -/

theorem toffL2_app_value (F : Nat) (c : Ctx) (DE clE : SExpr) (Dv clv mdv : Nat)
    (hD : SExpr.evalF gDefs (F + 1) c DE = ((Dv : ℕ) : ℂ))
    (hcl : SExpr.evalF gDefs (F + 1) c clE = ((clv : ℕ) : ℂ))
    (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) :
    SExpr.evalF gDefs (F + 2) c (.app "toffL2" [DE, clE])
      = ((∑ k ∈ Finset.range (Dv - clv), (l2Trip Dv clv mdv k).toff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffL2_lookup
  have hDW : (calleeCtx gDefs (F + 1) c d [DE, clE]).lookupVar "DW" = ((Dv : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, hD]
  have hclW : (calleeCtx gDefs (F + 1) c d [DE, clE]).lookupVar "clW" = ((clv : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, hcl]
  refine evalF_app_sum_nat gDefs (F + 1) c "toffL2" "toffL2" _ d "u" _ _
    (Dv - clv) (fun k => (l2Trip Dv clv mdv k).toff) hfind hbody ?_ ?_
  · rw [evalF_sub_nat gDefs (F + 1) _ _ _ Dv clv hclD (by rw [evalF_var_any, hDW])
      (by rw [evalF_var_any, hclW])]
    simp [toN]
  · intro i hi
    have hu : ((calleeCtx gDefs (F + 1) c d [DE, clE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "u" = ((i : ℕ) : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
    have hDW' : ((calleeCtx gDefs (F + 1) c d [DE, clE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "DW" = ((Dv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hDW]; simp [Ctx.lookupVar]
    have hval : (fun k => (l2Trip Dv clv mdv k).toff) i = 2 * (Dv - 1 - i) - 1 := by
      simp only [l2Trip, l2j, loop2StepCost]; omega
    rw [hval]
    exact evalF_sub_nat gDefs (F + 1) _ _ _ (2 * (Dv - 1 - i)) 1 (by omega)
      (evalF_mul_nat gDefs (F + 1) _ _ _ 2 _ (evalF_lit_any _ _ _ _)
        (evalF_sub_nat gDefs (F + 1) _ _ _ (Dv - 1) i (by omega)
          (evalF_sub_nat gDefs (F + 1) _ _ _ Dv 1 (by omega)
            (by rw [evalF_var_any, hDW']) (evalF_lit_any _ _ _ _))
          (by rw [evalF_var_any, hu])))
      (evalF_lit_any _ _ _ _)

theorem toffU2_app_value (F : Nat) (c : Ctx) (DE clE : SExpr) (Dv clv mdv : Nat)
    (hD : SExpr.evalF gDefs (F + 1) c DE = ((Dv : ℕ) : ℂ))
    (hcl : SExpr.evalF gDefs (F + 1) c clE = ((clv : ℕ) : ℂ))
    (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) :
    SExpr.evalF gDefs (F + 2) c (.app "toffU2" [DE, clE])
      = ((∑ k ∈ Finset.range (Dv - clv), (u2Trip clv mdv k).toff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffU2_lookup
  have hDW : (calleeCtx gDefs (F + 1) c d [DE, clE]).lookupVar "DW" = ((Dv : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, hD]
  have hclW : (calleeCtx gDefs (F + 1) c d [DE, clE]).lookupVar "clW" = ((clv : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, hcl]
  refine evalF_app_sum_nat gDefs (F + 1) c "toffU2" "toffU2" _ d "u" _ _
    (Dv - clv) (fun k => (u2Trip clv mdv k).toff) hfind hbody ?_ ?_
  · rw [evalF_sub_nat gDefs (F + 1) _ _ _ Dv clv hclD (by rw [evalF_var_any, hDW])
      (by rw [evalF_var_any, hclW])]
    simp [toN]
  · intro i hi
    have hu : ((calleeCtx gDefs (F + 1) c d [DE, clE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "u" = ((i : ℕ) : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
    have hclW' : ((calleeCtx gDefs (F + 1) c d [DE, clE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "clW" = ((clv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hclW]; simp [Ctx.lookupVar]
    have hval : (fun k => (u2Trip clv mdv k).toff) i = 2 * (clv + i) - 1 := by
      simp only [u2Trip, u2j, loop2StepCost]; omega
    rw [hval]
    exact evalF_sub_nat gDefs (F + 1) _ _ _ (2 * (clv + i)) 1 (by omega)
      (evalF_mul_nat gDefs (F + 1) _ _ _ 2 _ (evalF_lit_any _ _ _ _)
        (evalF_add_nat gDefs (F + 1) _ _ _ clv i
          (by rw [evalF_var_any, hclW']) (by rw [evalF_var_any, hu])))
      (evalF_lit_any _ _ _ _)

set_option maxHeartbeats 1000000 in
theorem cliffL2_app_value (F : Nat) (c : Ctx) (DE clE mdE : SExpr) (Dv clv mdv : Nat)
    (hD : SExpr.evalF gDefs (F + 4) c DE = ((Dv : ℕ) : ℂ))
    (hcl : SExpr.evalF gDefs (F + 4) c clE = ((clv : ℕ) : ℂ))
    (hmd : SExpr.evalF gDefs (F + 4) c mdE = ((mdv : ℕ) : ℂ))
    (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) (hmdlt : mdv < 2 ^ clv) :
    SExpr.evalF gDefs (F + 5) c (.app "cliffL2" [DE, clE, mdE])
      = ((∑ k ∈ Finset.range (Dv - clv), (l2Trip Dv clv mdv k).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffL2_lookup
  have hDW : (calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).lookupVar "DW" = ((Dv : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, hD]
  have hclW : (calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).lookupVar "clW" = ((clv : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, hcl]
  have hmdW : (calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).lookupVar "md" = ((mdv : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, hmd]
  refine evalF_app_sum_nat gDefs (F + 4) c "cliffL2" "cliffL2" _ d "u" _ _
    (Dv - clv) (fun k => (l2Trip Dv clv mdv k).cliff) hfind hbody ?_ ?_
  · rw [evalF_sub_nat gDefs (F + 4) _ _ _ Dv clv hclD (by rw [evalF_var_any, hDW])
      (by rw [evalF_var_any, hclW])]
    simp [toN]
  · intro i hi
    have hu : ((calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "u" = ((i : ℕ) : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
    have hDW' : ((calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "DW" = ((Dv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hDW]; simp [Ctx.lookupVar]
    have hclW' : ((calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "clW" = ((clv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hclW]; simp [Ctx.lookupVar]
    have hmdW' : ((calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "md" = ((mdv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hmdW]; simp [Ctx.lookupVar]
    rw [cliffL2Step_app_value F _ _ _ _ (Dv - 1 - i) clv mdv
          (evalF_sub_nat gDefs (F + 3) _ _ _ (Dv - 1) i (by omega)
            (evalF_sub_nat gDefs (F + 3) _ _ _ Dv 1 (by omega)
              (by rw [evalF_var_any, hDW']) (evalF_lit_any _ _ _ _))
            (by rw [evalF_var_any, hu]))
          (by rw [evalF_var_any, hclW']) (by rw [evalF_var_any, hmdW'])
          (by omega) (by omega) (g_d2_lt mdv clv (Dv - 1 - i) hmdlt (by omega))]
    congr 1
    simp only [l2Trip, l2j, loop2StepCost]
    rw [show Dv - 3 - i + 3 = Dv - 1 - i + 1 from by omega,
        show Dv - 3 - i + 2 = Dv - 1 - i from by omega]
    omega

set_option maxHeartbeats 1000000 in
theorem cliffU2_app_value (F : Nat) (c : Ctx) (DE clE mdE : SExpr) (Dv clv mdv : Nat)
    (hD : SExpr.evalF gDefs (F + 4) c DE = ((Dv : ℕ) : ℂ))
    (hcl : SExpr.evalF gDefs (F + 4) c clE = ((clv : ℕ) : ℂ))
    (hmd : SExpr.evalF gDefs (F + 4) c mdE = ((mdv : ℕ) : ℂ))
    (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) (hmdlt : mdv < 2 ^ clv) :
    SExpr.evalF gDefs (F + 5) c (.app "cliffU2" [DE, clE, mdE])
      = ((∑ k ∈ Finset.range (Dv - clv), (u2Trip clv mdv k).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffU2_lookup
  have hDW : (calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).lookupVar "DW" = ((Dv : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, hD]
  have hclW : (calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).lookupVar "clW" = ((clv : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, hcl]
  have hmdW : (calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).lookupVar "md" = ((mdv : ℕ) : ℂ) := by
    simp [calleeCtx, hparams, Ctx.lookupVar, hmd]
  refine evalF_app_sum_nat gDefs (F + 4) c "cliffU2" "cliffU2" _ d "u" _ _
    (Dv - clv) (fun k => (u2Trip clv mdv k).cliff) hfind hbody ?_ ?_
  · rw [evalF_sub_nat gDefs (F + 4) _ _ _ Dv clv hclD (by rw [evalF_var_any, hDW])
      (by rw [evalF_var_any, hclW])]
    simp [toN]
  · intro i hi
    have hu : ((calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "u" = ((i : ℕ) : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
    have hclW' : ((calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "clW" = ((clv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hclW]; simp [Ctx.lookupVar]
    have hmdW' : ((calleeCtx gDefs (F + 4) c d [DE, clE, mdE]).withVar "u"
        ((i : ℕ) : ℂ)).lookupVar "md" = ((mdv : ℕ) : ℂ) := by
      rw [Ctx.withVar]; rw [← hmdW]; simp [Ctx.lookupVar]
    rw [cliffU2Step_app_value F _ _ _ _ (clv + i) clv mdv
          (evalF_add_nat gDefs (F + 3) _ _ _ clv i
            (by rw [evalF_var_any, hclW']) (by rw [evalF_var_any, hu]))
          (by rw [evalF_var_any, hclW']) (by rw [evalF_var_any, hmdW'])
          (by omega) (by omega) (g_d2_lt mdv clv (clv + i) hmdlt (by omega))]
    congr 1
    simp only [u2Trip, u2j, loop2StepCost]
    rw [show clv + i - 2 + 2 = clv + i from by omega,
        show clv + i - 2 + 3 = clv + i + 1 from by omega]
    omega

/-! §31b-ii `toffL3` / `measL3` / `cliffL3` at an ARBITRARY `Ctx`.  §23f's three are pinned to
`gCtxL3`. -/

set_option maxHeartbeats 1000000 in
theorem toffL3_app_value (F : Nat) (c : Ctx) (wE WAE WBE ellE : SExpr)
    (w3 W3a W3b e : Nat) (tv md : Nat) (tb : Nat → Nat)
    (hw : SExpr.evalF gDefs (F + 2) c wE = ((w3 : ℕ) : ℂ))
    (hWA : SExpr.evalF gDefs (F + 2) c WAE = ((W3a : ℕ) : ℂ))
    (hWB : SExpr.evalF gDefs (F + 2) c WBE = ((W3b : ℕ) : ℂ))
    (hell : SExpr.evalF gDefs (F + 2) c ellE = (((e + 1 : ℕ)) : ℂ))
    (hWa : 2 ≤ W3a) :
    SExpr.evalF gDefs (F + 3) c (.app "toffL3" [wE, WAE, WBE, ellE])
      = (((l3Total w3 W3a W3b e tv md tb).toff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffL3_lookup
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app_any gDefs (F + 2) c "toffL3" "toffL3" [wE, WAE, WBE, ellE] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "WA", "WB", "ellW"].zip
        ([wE, WAE, WBE, ellE].map (fun a => SExpr.evalF gDefs (F + 2) c a))) ++ c.vars } with hc1
  have hw' : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hWA' : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWA]
  have hWB' : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWB]
  have hell' : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hell]
  rw [evalF_add_nat gDefs (F + 2) c1 _ _ (2 ^ (2 * w3) - 2 * w3 - 1)
      ((W3a - 2) * W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 2 * (e + 1)))
      (toffLk_app_value (F + 1) c1 _ (2 * w3)
        (evalF_mul_nat gDefs (F + 1) c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw'])))
      (evalF_mul_nat gDefs (F + 2) c1 _ _ ((W3a - 2) * W3b)
        (2 ^ (2 * w3) - 2 * w3 - 1 + 2 * (e + 1))
        (evalF_mul_nat gDefs (F + 2) c1 _ _ (W3a - 2) W3b
          (evalF_sub_nat gDefs (F + 2) c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA'])
            (evalF_lit_any _ _ _ _))
          (by rw [evalF_var_any, hWB']))
        (toffL3Step_app_value F c1 _ _ w3 (e + 1) (by rw [evalF_var_any, hw'])
          (by rw [evalF_var_any, hell'])))]
  rw [l3Total_toff]

set_option maxHeartbeats 1000000 in
theorem measL3_app_value (F : Nat) (c : Ctx) (wE WAE WBE ellE : SExpr)
    (w3 W3a W3b e : Nat) (tv md : Nat) (tb : Nat → Nat)
    (hw : SExpr.evalF gDefs (F + 2) c wE = ((w3 : ℕ) : ℂ))
    (hWA : SExpr.evalF gDefs (F + 2) c WAE = ((W3a : ℕ) : ℂ))
    (hWB : SExpr.evalF gDefs (F + 2) c WBE = ((W3b : ℕ) : ℂ))
    (hell : SExpr.evalF gDefs (F + 2) c ellE = (((e + 1 : ℕ)) : ℂ))
    (hWa : 2 ≤ W3a) :
    SExpr.evalF gDefs (F + 3) c (.app "measL3" [wE, WAE, WBE, ellE])
      = (((l3Total w3 W3a W3b e tv md tb).meas : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasL3_lookup
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app_any gDefs (F + 2) c "measL3" "measL3" [wE, WAE, WBE, ellE] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "WA", "WB", "ellW"].zip
        ([wE, WAE, WBE, ellE].map (fun a => SExpr.evalF gDefs (F + 2) c a))) ++ c.vars } with hc1
  have hw' : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hWA' : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWA]
  have hWB' : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWB]
  have hell' : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hell]
  rw [evalF_add_nat gDefs (F + 2) c1 _ _
      (2 ^ (2 * w3) - 2 * w3 - 1
        + (W3a - 2) * (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2) + (e + 1) + 1)
        + (e + 1)) 1
      (evalF_add_nat gDefs (F + 2) c1 _ _
        (2 ^ (2 * w3) - 2 * w3 - 1
          + (W3a - 2) * (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2) + (e + 1) + 1))
        (e + 1)
        (evalF_add_nat gDefs (F + 2) c1 _ _ (2 ^ (2 * w3) - 2 * w3 - 1)
          ((W3a - 2) * (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2) + (e + 1) + 1))
          (toffLk_app_value (F + 1) c1 _ (2 * w3)
            (evalF_mul_nat gDefs (F + 1) c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
              (by rw [evalF_var_any, hw'])))
          (evalF_mul_nat gDefs (F + 2) c1 _ _ (W3a - 2)
            (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2) + (e + 1) + 1)
            (evalF_sub_nat gDefs (F + 2) c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA'])
              (evalF_lit_any _ _ _ _))
            (evalF_add_nat gDefs (F + 2) c1 _ _
              (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2) + (e + 1)) 1
              (evalF_add_nat gDefs (F + 2) c1 _ _
                (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2)) (e + 1)
                (evalF_mul_nat gDefs (F + 2) c1 _ _ W3b
                  (2 ^ (2 * w3) - 2 * w3 - 1 + 3 * (e + 1) + 2)
                  (by rw [evalF_var_any, hWB'])
                  (measL3Step_app_value F c1 _ _ w3 (e + 1) (by rw [evalF_var_any, hw'])
                    (by rw [evalF_var_any, hell'])))
                (by rw [evalF_var_any, hell']))
              (evalF_lit_any _ _ _ _))))
        (by rw [evalF_var_any, hell']))
      (evalF_lit_any _ _ _ _)]
  rw [l3Total_meas]

set_option maxHeartbeats 4000000 in
theorem cliffL3_app_value (F : Nat) (c : Ctx) (wE WAE WBE ellE mdE tE : SExpr)
    (w3 W3a W3b e md tv : Nat) (tb : Nat → Nat)
    (harr : ∀ j, c.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ))
    (hw : SExpr.evalF gDefs (F + 5) c wE = ((w3 : ℕ) : ℂ))
    (hWA : SExpr.evalF gDefs (F + 5) c WAE = ((W3a : ℕ) : ℂ))
    (hWB : SExpr.evalF gDefs (F + 5) c WBE = ((W3b : ℕ) : ℂ))
    (hell : SExpr.evalF gDefs (F + 5) c ellE = (((e + 1 : ℕ)) : ℂ))
    (hmd : SExpr.evalF gDefs (F + 5) c mdE = ((md : ℕ) : ℂ))
    (ht : SExpr.evalF gDefs (F + 5) c tE = ((tv : ℕ) : ℂ))
    (hWa : 2 ≤ W3a) :
    SExpr.evalF gDefs (F + 6) c (.app "cliffL3" [wE, WAE, WBE, ellE, mdE, tE])
      = (((l3Total w3 W3a W3b e tv md tb).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffL3_lookup
  rw [show F + 6 = (F + 5) + 1 from rfl,
      evalF_app_any gDefs (F + 5) c "cliffL3" "cliffL3" [wE, WAE, WBE, ellE, mdE, tE] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "WA", "WB", "ellW", "md", "tOff"].zip
        ([wE, WAE, WBE, ellE, mdE, tE].map
          (fun a => SExpr.evalF gDefs (F + 5) c a))) ++ c.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hWA1 : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWA]
  have hWB1 : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWB]
  have hell1 : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hell]
  have hmd1 : c1.lookupVar "md" = ((md : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hmd]
  have ht1 : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, ht]
  have harr1 : ∀ j, c1.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := by rw [hc1]; exact harr
  have hsum : SExpr.evalF gDefs (F + 5) c1
      (SExpr.sum "j" (SExpr.sub (.var "WA") (.lit 2))
        (SExpr.sum "k" (.var "WB")
          (SExpr.app "cliffL3Step"
            [.var "wW", .var "ellW", .var "md",
             SExpr.add
               (SExpr.add (.var "tOff") (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW"))))
               (SExpr.mul
                 (SExpr.add (SExpr.mul (SExpr.add (.var "j") (.lit 2)) (.var "WB")) (.var "k"))
                 (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW"))))])))
      = ((∑ u ∈ Finset.range (W3a - 2), ∑ v ∈ Finset.range W3b,
            (l3Inner w3 e W3b tv md tb u v).cliff : ℕ) : ℂ) := by
    refine evalF_sum_fin (F + 5) c1 "j" _ _ (W3a - 2)
      (fun u => ∑ v ∈ Finset.range W3b, (l3Inner w3 e W3b tv md tb u v).cliff) ?_ ?_
    · rw [evalF_sub_nat gDefs (F + 5) c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA1])
        (evalF_lit_any _ _ _ _)]
      exact toN_of_natCast _
    · intro u _
      set c2 : Ctx := c1.withVar "j" ((u : ℕ) : ℂ) with hc2
      have hw2 : c2.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
        rw [hc2, Ctx.withVar]; rw [← hw1]; simp [Ctx.lookupVar]
      have hWB2 : c2.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by
        rw [hc2, Ctx.withVar]; rw [← hWB1]; simp [Ctx.lookupVar]
      have hell2 : c2.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
        rw [hc2, Ctx.withVar]; rw [← hell1]; simp [Ctx.lookupVar]
      have hmd2 : c2.lookupVar "md" = ((md : ℕ) : ℂ) := by
        rw [hc2, Ctx.withVar]; rw [← hmd1]; simp [Ctx.lookupVar]
      have ht2 : c2.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
        rw [hc2, Ctx.withVar]; rw [← ht1]; simp [Ctx.lookupVar]
      have hj2 : c2.lookupVar "j" = ((u : ℕ) : ℂ) := by
        rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
      have harr2 : ∀ j, c2.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := fun j => harr1 j
      refine evalF_sum_fin (F + 5) c2 "k" _ _ W3b
        (fun v => (l3Inner w3 e W3b tv md tb u v).cliff) ?_ ?_
      · rw [evalF_var_any, hWB2]; exact toN_of_natCast _
      · intro v _
        set c3 : Ctx := c2.withVar "k" ((v : ℕ) : ℂ) with hc3
        have hw3 : c3.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
          rw [hc3, Ctx.withVar]; rw [← hw2]; simp [Ctx.lookupVar]
        have hWB3 : c3.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by
          rw [hc3, Ctx.withVar]; rw [← hWB2]; simp [Ctx.lookupVar]
        have hell3 : c3.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
          rw [hc3, Ctx.withVar]; rw [← hell2]; simp [Ctx.lookupVar]
        have hmd3 : c3.lookupVar "md" = ((md : ℕ) : ℂ) := by
          rw [hc3, Ctx.withVar]; rw [← hmd2]; simp [Ctx.lookupVar]
        have ht3 : c3.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
          rw [hc3, Ctx.withVar]; rw [← ht2]; simp [Ctx.lookupVar]
        have hj3 : c3.lookupVar "j" = ((u : ℕ) : ℂ) := by
          rw [hc3, Ctx.withVar]; rw [← hj2]; simp [Ctx.lookupVar]
        have hk3 : c3.lookupVar "k" = ((v : ℕ) : ℂ) := by
          rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
        have harr3 : ∀ j, c3.lookupArr "Tanf" j = ((tb j : ℕ) : ℂ) := fun j => harr2 j
        have hpow : SExpr.evalF gDefs (F + 4) c3
            (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW")))
            = ((2 ^ (2 * w3) : ℕ) : ℂ) :=
          evalF_pow_nat gDefs (F + 4) c3 _ _ 2 (2 * w3) (evalF_lit_any _ _ _ _)
            (evalF_mul_nat gDefs (F + 4) c3 _ _ 2 w3 (evalF_lit_any _ _ _ _)
              (by rw [evalF_var_any, hw3]))
        exact cliffL3Step_app_value F c3 _ _ _ _ w3 e md (l3InnerT w3 W3b tv u v) tb harr3
          (by rw [evalF_var_any, hw3]) (by rw [evalF_var_any, hell3])
          (by rw [evalF_var_any, hmd3])
          (evalF_add_nat gDefs (F + 4) c3 _ _ (tv + 2 ^ (2 * w3))
            (((u + 2) * W3b + v) * 2 ^ (2 * w3))
            (evalF_add_nat gDefs (F + 4) c3 _ _ tv (2 ^ (2 * w3))
              (by rw [evalF_var_any, ht3]) hpow)
            (evalF_mul_nat gDefs (F + 4) c3 _ _ ((u + 2) * W3b + v) (2 ^ (2 * w3))
              (evalF_add_nat gDefs (F + 4) c3 _ _ ((u + 2) * W3b) v
                (evalF_mul_nat gDefs (F + 4) c3 _ _ (u + 2) W3b
                  (evalF_add_nat gDefs (F + 4) c3 _ _ u 2 (by rw [evalF_var_any, hj3])
                    (evalF_lit_any _ _ _ _))
                  (by rw [evalF_var_any, hWB3]))
                (by rw [evalF_var_any, hk3]))
              hpow))
  rw [evalF_add_nat gDefs (F + 5) c1 _ _
      (4 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff
        + (∑ u ∈ Finset.range (W3a - 2), ∑ v ∈ Finset.range W3b,
             (l3Inner w3 e W3b tv md tb u v).cliff)
        + (W3a - 2) * 5 * (e + 1 + 1) + (e + 1)) 1
      (evalF_add_nat gDefs (F + 5) c1 _ _
        (4 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff
          + (∑ u ∈ Finset.range (W3a - 2), ∑ v ∈ Finset.range W3b,
               (l3Inner w3 e W3b tv md tb u v).cliff)
          + (W3a - 2) * 5 * (e + 1 + 1)) (e + 1)
        (evalF_add_nat gDefs (F + 5) c1 _ _
          (4 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff
            + (∑ u ∈ Finset.range (W3a - 2), ∑ v ∈ Finset.range W3b,
                 (l3Inner w3 e W3b tv md tb u v).cliff))
          ((W3a - 2) * 5 * (e + 1 + 1))
          (evalF_add_nat gDefs (F + 5) c1 _ _
            (4 * w3 + (lookupPPCost (2 * w3) (e + 2) tv tb).cliff)
            (∑ u ∈ Finset.range (W3a - 2), ∑ v ∈ Finset.range W3b,
               (l3Inner w3 e W3b tv md tb u v).cliff)
            (evalF_add_nat gDefs (F + 5) c1 _ _ (4 * w3)
              ((lookupPPCost (2 * w3) (e + 2) tv tb).cliff)
              (evalF_mul_nat gDefs (F + 5) c1 _ _ 4 w3 (evalF_lit_any _ _ _ _)
                (by rw [evalF_var_any, hw1]))
              (cliffLk_app_value (F + 1) c1 _ _ _ (2 * w3) (e + 2) tv tb harr1
                (evalF_mul_nat gDefs (F + 4) c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
                  (by rw [evalF_var_any, hw1]))
                (evalF_add_nat gDefs (F + 4) c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell1])
                  (evalF_lit_any _ _ _ _))
                (by rw [evalF_var_any, ht1])))
            hsum)
          (evalF_mul_nat gDefs (F + 5) c1 _ _ ((W3a - 2) * 5) (e + 1 + 1)
            (evalF_mul_nat gDefs (F + 5) c1 _ _ (W3a - 2) 5
              (evalF_sub_nat gDefs (F + 5) c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA1])
                (evalF_lit_any _ _ _ _))
              (evalF_lit_any _ _ _ _))
            (evalF_add_nat gDefs (F + 5) c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell1])
              (evalF_lit_any _ _ _ _))))
        (by rw [evalF_var_any, hell1]))
      (evalF_lit_any _ _ _ _)]
  rw [l3Total_cliff]


/-! §31b-iii `toffU3` / `measU3` / `cliffU3` at an ARBITRARY `Ctx`.  §30h's three are pinned to
`gCtxU3`. -/

set_option maxHeartbeats 1000000 in
theorem toffU3_app_value (F : Nat) (c : Ctx) (wE WAE WBE ellE : SExpr)
    (w3 W3a W3b e md tv vC : Nat) (tanf tbar : Nat → Nat)
    (hw : SExpr.evalF gDefs (F + 3) c wE = ((w3 : ℕ) : ℂ))
    (hWA : SExpr.evalF gDefs (F + 3) c WAE = ((W3a : ℕ) : ℂ))
    (hWB : SExpr.evalF gDefs (F + 3) c WBE = ((W3b : ℕ) : ℂ))
    (hell : SExpr.evalF gDefs (F + 3) c ellE = (((e + 1 : ℕ)) : ℂ))
    (hWa : 2 ≤ W3a) :
    SExpr.evalF gDefs (F + 4) c (.app "toffU3" [wE, WAE, WBE, ellE])
      = (((u3Total w3 W3a W3b e md tv vC tanf tbar).toff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffU3_lookup
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app_any gDefs (F + 3) c "toffU3" "toffU3" [wE, WAE, WBE, ellE] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "WA", "WB", "ellW"].zip
        ([wE, WAE, WBE, ellE].map (fun a => SExpr.evalF gDefs (F + 3) c a))) ++ c.vars } with hc1
  have hw' : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hWA' : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWA]
  have hWB' : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWB]
  have hell' : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hell]
  rw [evalF_add_nat gDefs (F + 3) c1 _ _
      ((W3a - 2) * 2 * W3b
        * (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 3 * (e + 1) + 1 + 2 * (2 ^ w3 - w3 - 1)))
      (toffVentN (2 * w3))
      (evalF_mul_nat gDefs (F + 3) c1 _ _ ((W3a - 2) * 2 * W3b)
        (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 3 * (e + 1) + 1 + 2 * (2 ^ w3 - w3 - 1))
        (evalF_mul_nat gDefs (F + 3) c1 _ _ ((W3a - 2) * 2) W3b
          (evalF_mul_nat gDefs (F + 3) c1 _ _ (W3a - 2) 2
            (evalF_sub_nat gDefs (F + 3) c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA'])
              (evalF_lit_any _ _ _ _))
            (evalF_lit_any _ _ _ _))
          (by rw [evalF_var_any, hWB']))
        (toffU3Step_app_value F c1 _ _ w3 (e + 1) (by rw [evalF_var_any, hw'])
          (by rw [evalF_var_any, hell'])))
      (toffVent_app_value (F + 1) c1 _ (2 * w3)
        (evalF_mul_nat gDefs (F + 2) c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw'])))]
  rw [toffVentN_two_mul, u3Total_toff_eq]

set_option maxHeartbeats 1000000 in
theorem measU3_app_value (F : Nat) (c : Ctx) (wE WAE WBE ellE : SExpr)
    (w3 W3a W3b e md tv vC : Nat) (tanf tbar : Nat → Nat)
    (hw : SExpr.evalF gDefs (F + 3) c wE = ((w3 : ℕ) : ℂ))
    (hWA : SExpr.evalF gDefs (F + 3) c WAE = ((W3a : ℕ) : ℂ))
    (hWB : SExpr.evalF gDefs (F + 3) c WBE = ((W3b : ℕ) : ℂ))
    (hell : SExpr.evalF gDefs (F + 3) c ellE = (((e + 1 : ℕ)) : ℂ))
    (hWa : 2 ≤ W3a) :
    SExpr.evalF gDefs (F + 4) c (.app "measU3" [wE, WAE, WBE, ellE])
      = (((u3Total w3 W3a W3b e md tv vC tanf tbar).meas : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasU3_lookup
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app_any gDefs (F + 3) c "measU3" "measU3" [wE, WAE, WBE, ellE] d hfind,
      hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "WA", "WB", "ellW"].zip
        ([wE, WAE, WBE, ellE].map (fun a => SExpr.evalF gDefs (F + 3) c a))) ++ c.vars } with hc1
  have hw' : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hWA' : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWA]
  have hWB' : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWB]
  have hell' : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hell]
  rw [evalF_add_nat gDefs (F + 3) c1 _ _
      ((W3a - 2) * 2 * W3b
         * (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 5 * (e + 1) + 5 + 2 * (2 ^ w3 - w3 - 1))
       + 2 * (e + 1 + 1))
      (toffVentN (2 * w3))
      (evalF_add_nat gDefs (F + 3) c1 _ _
        ((W3a - 2) * 2 * W3b
          * (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 5 * (e + 1) + 5 + 2 * (2 ^ w3 - w3 - 1)))
        (2 * (e + 1 + 1))
        (evalF_mul_nat gDefs (F + 3) c1 _ _ ((W3a - 2) * 2 * W3b)
          (2 * (2 ^ (2 * w3) - 2 * w3 - 1) + 5 * (e + 1) + 5 + 2 * (2 ^ w3 - w3 - 1))
          (evalF_mul_nat gDefs (F + 3) c1 _ _ ((W3a - 2) * 2) W3b
            (evalF_mul_nat gDefs (F + 3) c1 _ _ (W3a - 2) 2
              (evalF_sub_nat gDefs (F + 3) c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA'])
                (evalF_lit_any _ _ _ _))
              (evalF_lit_any _ _ _ _))
            (by rw [evalF_var_any, hWB']))
          (measU3Step_app_value F c1 _ _ w3 (e + 1) (by rw [evalF_var_any, hw'])
            (by rw [evalF_var_any, hell'])))
        (evalF_mul_nat gDefs (F + 3) c1 _ _ 2 (e + 1 + 1) (evalF_lit_any _ _ _ _)
          (evalF_add_nat gDefs (F + 3) c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell'])
            (evalF_lit_any _ _ _ _))))
      (toffVent_app_value (F + 1) c1 _ (2 * w3)
        (evalF_mul_nat gDefs (F + 2) c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw'])))]
  rw [toffVentN_two_mul, u3Total_meas_eq]

set_option maxHeartbeats 2000000 in
/-- ★ ONE WORKER FOR BOTH DOUBLE Σs, fuel-general.  §30h's `u3_double_sum_evalF` is the same
    argument pinned to fuel `63`. -/
theorem u3_double_sum_app (F : Nat) (w3 W3a W3b e md tv : Nat) (tanf tbar : Nat → Nat)
    (c1 : Ctx) (midE : SExpr) (xtra : Nat)
    (hw1 : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ))
    (hWA1 : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ))
    (hWB1 : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ))
    (hell1 : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ))
    (hmd1 : c1.lookupVar "md" = ((md : ℕ) : ℂ))
    (ht1 : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ))
    (hanf1 : ∀ j, c1.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ))
    (hbar1 : ∀ j, c1.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ))
    (hWa : 2 ≤ W3a)
    (hmid : ∀ u k : Nat,
      SExpr.evalF gDefs (F + 4) ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ)) midE
        = (((u + 2) * (2 * W3b) + xtra : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 5) c1
        (SExpr.sum "u" (SExpr.sub (.var "WA") (.lit 2))
          (SExpr.sum "k" (.var "WB")
            (SExpr.app "cliffU3Step"
              [.var "wW", .var "ellW", .var "md",
               SExpr.add (.var "tOff")
                 (SExpr.mul (SExpr.mul (.lit 2) (SExpr.add midE (.var "k")))
                   (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW"))))])))
      = ((∑ u ∈ Finset.range (W3a - 2), ∑ k ∈ Finset.range W3b,
            (u3StepCost w3 e md
              (tv + 2 * ((u + 2) * (2 * W3b) + xtra + k) * 2 ^ (2 * w3)) tanf tbar).cliff : ℕ)
          : ℂ) := by
  refine evalF_sum_fin (F + 5) c1 "u" _ _ (W3a - 2)
    (fun u => ∑ k ∈ Finset.range W3b,
      (u3StepCost w3 e md (tv + 2 * ((u + 2) * (2 * W3b) + xtra + k) * 2 ^ (2 * w3))
        tanf tbar).cliff) ?_ ?_
  · rw [evalF_sub_nat gDefs (F + 5) c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA1])
      (evalF_lit_any _ _ _ _)]
    exact toN_of_natCast _
  · intro u _
    set c2 : Ctx := c1.withVar "u" ((u : ℕ) : ℂ) with hc2
    have hw2 : c2.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← hw1]; simp [Ctx.lookupVar]
    have hWB2 : c2.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← hWB1]; simp [Ctx.lookupVar]
    have hell2 : c2.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← hell1]; simp [Ctx.lookupVar]
    have hmd2 : c2.lookupVar "md" = ((md : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← hmd1]; simp [Ctx.lookupVar]
    have ht2 : c2.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
      rw [hc2, Ctx.withVar]; rw [← ht1]; simp [Ctx.lookupVar]
    refine evalF_sum_fin (F + 5) c2 "k" _ _ W3b
      (fun k => (u3StepCost w3 e md
        (tv + 2 * ((u + 2) * (2 * W3b) + xtra + k) * 2 ^ (2 * w3)) tanf tbar).cliff) ?_ ?_
    · rw [evalF_var_any, hWB2]; exact toN_of_natCast _
    · intro k _
      set c3 : Ctx := c2.withVar "k" ((k : ℕ) : ℂ) with hc3
      have hw3 : c3.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by
        rw [hc3, Ctx.withVar]; rw [← hw2]; simp [Ctx.lookupVar]
      have hell3 : c3.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
        rw [hc3, Ctx.withVar]; rw [← hell2]; simp [Ctx.lookupVar]
      have hmd3 : c3.lookupVar "md" = ((md : ℕ) : ℂ) := by
        rw [hc3, Ctx.withVar]; rw [← hmd2]; simp [Ctx.lookupVar]
      have ht3 : c3.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by
        rw [hc3, Ctx.withVar]; rw [← ht2]; simp [Ctx.lookupVar]
      have hk3 : c3.lookupVar "k" = ((k : ℕ) : ℂ) := by
        rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
      have hanf3 : ∀ j, c3.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := fun j => hanf1 j
      have hbar3 : ∀ j, c3.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := fun j => hbar1 j
      have hpow : SExpr.evalF gDefs (F + 4) c3
          (SExpr.pow (.lit 2) (SExpr.mul (.lit 2) (.var "wW")))
          = ((2 ^ (2 * w3) : ℕ) : ℂ) :=
        evalF_pow_nat gDefs (F + 4) c3 _ _ 2 (2 * w3) (evalF_lit_any _ _ _ _)
          (evalF_mul_nat gDefs (F + 4) c3 _ _ 2 w3 (evalF_lit_any _ _ _ _)
            (by rw [evalF_var_any, hw3]))
      exact cliffU3Step_app_value F c3 _ _ _ _ w3 e md
        (tv + 2 * ((u + 2) * (2 * W3b) + xtra + k) * 2 ^ (2 * w3)) tanf tbar hanf3 hbar3
        (by rw [evalF_var_any, hw3]) (by rw [evalF_var_any, hell3])
        (by rw [evalF_var_any, hmd3])
        (evalF_add_nat gDefs (F + 4) c3 _ _ tv
          (2 * ((u + 2) * (2 * W3b) + xtra + k) * 2 ^ (2 * w3))
          (by rw [evalF_var_any, ht3])
          (evalF_mul_nat gDefs (F + 4) c3 _ _
            (2 * ((u + 2) * (2 * W3b) + xtra + k)) (2 ^ (2 * w3))
            (evalF_mul_nat gDefs (F + 4) c3 _ _ 2 ((u + 2) * (2 * W3b) + xtra + k)
              (evalF_lit_any _ _ _ _)
              (evalF_add_nat gDefs (F + 4) c3 _ _ ((u + 2) * (2 * W3b) + xtra) k
                (hmid u k) (by rw [evalF_var_any, hk3])))
            hpow))

set_option maxHeartbeats 4000000 in
theorem cliffU3_app_value (F : Nat) (c : Ctx) (wE WAE WBE ellE mdE tE vAE vCE : SExpr)
    (w3 W3a W3b e md tv vA vC : Nat) (tanf tbar : Nat → Nat)
    (hanf : ∀ j, c.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ))
    (hbar : ∀ j, c.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ))
    (hw : SExpr.evalF gDefs (F + 5) c wE = ((w3 : ℕ) : ℂ))
    (hWA : SExpr.evalF gDefs (F + 5) c WAE = ((W3a : ℕ) : ℂ))
    (hWB : SExpr.evalF gDefs (F + 5) c WBE = ((W3b : ℕ) : ℂ))
    (hell : SExpr.evalF gDefs (F + 5) c ellE = (((e + 1 : ℕ)) : ℂ))
    (hmd : SExpr.evalF gDefs (F + 5) c mdE = ((md : ℕ) : ℂ))
    (ht : SExpr.evalF gDefs (F + 5) c tE = ((tv : ℕ) : ℂ))
    (hvA : SExpr.evalF gDefs (F + 5) c vAE = ((vA : ℕ) : ℂ))
    (hvC : SExpr.evalF gDefs (F + 5) c vCE = ((vC : ℕ) : ℂ))
    (hWa : 2 ≤ W3a) (hWb : 1 ≤ W3b) :
    SExpr.evalF gDefs (F + 6) c (.app "cliffU3" [wE, WAE, WBE, ellE, mdE, tE, vAE, vCE])
      = (((u3Total w3 W3a W3b e md tv vC tanf tbar).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffU3_lookup
  rw [show F + 6 = (F + 5) + 1 from rfl,
      evalF_app_any gDefs (F + 5) c "cliffU3" "cliffU3"
        [wE, WAE, WBE, ellE, mdE, tE, vAE, vCE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "WA", "WB", "ellW", "md", "tOff", "vA", "vC"].zip
        ([wE, WAE, WBE, ellE, mdE, tE, vAE, vCE].map
          (fun a => SExpr.evalF gDefs (F + 5) c a))) ++ c.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((w3 : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hWA1 : c1.lookupVar "WA" = ((W3a : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWA]
  have hWB1 : c1.lookupVar "WB" = ((W3b : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hWB]
  have hell1 : c1.lookupVar "ellW" = (((e + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simp [Ctx.lookupVar, hell]
  have hmd1 : c1.lookupVar "md" = ((md : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hmd]
  have ht1 : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, ht]
  have hvC1 : c1.lookupVar "vC" = ((vC : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hvC]
  have hanf1 : ∀ j, c1.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := by rw [hc1]; exact hanf
  have hbar1 : ∀ j, c1.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by rw [hc1]; exact hbar
  have hmidA : ∀ u k : Nat,
      SExpr.evalF gDefs (F + 4) ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ))
          (SExpr.mul (SExpr.add (.var "u") (.lit 2)) (SExpr.mul (.lit 2) (.var "WB")))
        = (((u + 2) * (2 * W3b) + 0 : ℕ) : ℂ) := by
    intro u k
    have hu : ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ)).lookupVar "u"
        = ((u : ℕ) : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
    have hWB : ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ)).lookupVar "WB"
        = ((W3b : ℕ) : ℂ) := by rw [← hWB1]; simp [Ctx.withVar, Ctx.lookupVar]
    simpa using
      evalF_mul_nat gDefs (F + 4) _ _ _ (u + 2) (2 * W3b)
        (evalF_add_nat gDefs (F + 4) _ _ _ u 2 (by rw [evalF_var_any, hu])
          (evalF_lit_any _ _ _ _))
        (evalF_mul_nat gDefs (F + 4) _ _ _ 2 W3b (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hWB]))
  have hmidB : ∀ u k : Nat,
      SExpr.evalF gDefs (F + 4) ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ))
          (SExpr.add
            (SExpr.mul (SExpr.add (.var "u") (.lit 2)) (SExpr.mul (.lit 2) (.var "WB")))
            (.var "WB"))
        = (((u + 2) * (2 * W3b) + W3b : ℕ) : ℂ) := by
    intro u k
    have hWB : ((c1.withVar "u" ((u : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ)).lookupVar "WB"
        = ((W3b : ℕ) : ℂ) := by rw [← hWB1]; simp [Ctx.withVar, Ctx.lookupVar]
    exact evalF_add_nat gDefs (F + 4) _ _ _ ((u + 2) * (2 * W3b)) W3b
      (by simpa using hmidA u k) (by rw [evalF_var_any, hWB])
  have hSA := u3_double_sum_app F w3 W3a W3b e md tv tanf tbar c1 _ 0
    hw1 hWA1 hWB1 hell1 hmd1 ht1 hanf1 hbar1 hWa hmidA
  have hSB := u3_double_sum_app F w3 W3a W3b e md tv tanf tbar c1 _ W3b
    hw1 hWA1 hWB1 hell1 hmd1 ht1 hanf1 hbar1 hWa hmidB
  simp only [Nat.add_zero] at hSA
  have hvent : SExpr.evalF gDefs (F + 5) c1
      (SExpr.app "cliffVent"
        [SExpr.mul (.lit 2) (.var "wW"), SExpr.add (.var "ellW") (.lit 1),
         SExpr.mul (.var "vC") (.lit 4096)])
      = ((cliffPPTotalN w3 + cliffPPTotalN w3
            + 3 * czVentN w3 w3 (e + 1 + 1) (vC * 4096) tbar : ℕ) : ℂ) := by
    have hdiv : 2 * w3 / 2 = w3 := by omega
    have hsub2 : 2 * w3 - w3 = w3 := by omega
    simpa only [hdiv, hsub2] using
      cliffVent_app_value (F + 1) c1 _ _ _ (2 * w3) (e + 1 + 1) (vC * 4096) tbar hbar1
        (evalF_mul_nat gDefs (F + 4) c1 _ _ 2 w3 (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw1]))
        (evalF_add_nat gDefs (F + 4) c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell1])
          (evalF_lit_any _ _ _ _))
        (evalF_mul_nat gDefs (F + 4) c1 _ _ vC 4096 (by rw [evalF_var_any, hvC1])
          (evalF_lit_any _ _ _ _))
  rw [evalF_add_nat gDefs (F + 5) c1 _ _ _
      (cliffPPTotalN w3 + cliffPPTotalN w3
        + 3 * czVentN w3 w3 (e + 1 + 1) (vC * 4096) tbar)
      (evalF_add_nat gDefs (F + 5) c1 _ _ _ (4 * w3)
        (evalF_add_nat gDefs (F + 5) c1 _ _ _ (3 * (e + 1 + 1))
          (evalF_add_nat gDefs (F + 5) c1 _ _ _ ((W3a - 2) * 4 * (e + 1 + 1))
            (evalF_add_nat gDefs (F + 5) c1 _ _ _ _ hSA hSB)
            (evalF_mul_nat gDefs (F + 5) c1 _ _ ((W3a - 2) * 4) (e + 1 + 1)
              (evalF_mul_nat gDefs (F + 5) c1 _ _ (W3a - 2) 4
                (evalF_sub_nat gDefs (F + 5) c1 _ _ W3a 2 hWa (by rw [evalF_var_any, hWA1])
                  (evalF_lit_any _ _ _ _))
                (evalF_lit_any _ _ _ _))
              (evalF_add_nat gDefs (F + 5) c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell1])
                (evalF_lit_any _ _ _ _))))
          (evalF_mul_nat gDefs (F + 5) c1 _ _ 3 (e + 1 + 1) (evalF_lit_any _ _ _ _)
            (evalF_add_nat gDefs (F + 5) c1 _ _ (e + 1) 1 (by rw [evalF_var_any, hell1])
              (evalF_lit_any _ _ _ _))))
        (evalF_mul_nat gDefs (F + 5) c1 _ _ 4 w3 (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hw1])))
      hvent]
  rw [u3Total_cliff_eq w3 W3a W3b e md tv vC tanf tbar hWa hWb]

/-! ### §31c THE LEDGER, THE TWO `.lit`-PINNED COLUMNS RE-OPENED, AND THE CIRCUIT HALF -/

/-- ★ `gOnePrime` IS SIX CALLS AND NOTHING ELSE.  The ledger is the six welded columns added in
    the order the `⨾` spine runs them, in exactly the nesting `Grover.cost_seq` produces, so the
    last step of the circuit half is `rfl` and not an associativity rewrite. -/
def onePrimeCost (W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                  pm1v pmodv t1v t3cv t3bv t4v : Nat) (tanf tbar : Nat → Nat) : Cost :=
  l1Total W1v w1v mv Dv t1v tanf
    + (l2Total Dv clv pm1v
      + (l3Total w3v W3av W3bv eLv t3cv pmodv tanf
        + (l4Total w4v W4v eFv trv t4v tanf tbar
          + (u3Total w3v W3av W3bv eLv pmodv t3bv t3cv tanf tbar
            + u2Total Dv clv pm1v))))

/-- ★★ **AN ARGUMENT LIST MAY BE REPLACED BY ITS OWN LITERALISATION.**  `Circ.instantiate`'s
    `.call` arm reads `args` only through `args.map (fun e => .lit (e.eval env aenv))`, so a call
    whose arguments are `.var`s elaborates to the same term as the call whose arguments are the
    `.lit`s of their values.  ⚠ THE `find` HYPOTHESIS IS LOAD-BEARING: on the `none` branch the
    arm hands the call BACK unchanged, arguments and all, and the two sides differ. -/
theorem elab_call_lit_args {n : String} {d : GadgetDef} {aenv : ArrEnv} {f : Nat} {env : VarEnv}
    (h : GadgetEnv.find gGadgets n = some d) (args : List GExpr) {m : MapExpr}
    (hm : m.isId = true) (hr : isRev n = false := by rfl) :
    elabAt gGadgets aenv (f + 1) env (.call n args m)
      = elabAt gGadgets aenv (f + 1) env
          (.call n (args.map (fun e => GExpr.lit (e.eval env aenv))) m) := by
  rw [FormalRV.QParam.elab_call_idM (genv := gGadgets) (aenv := aenv) (f := f) (env := env)
        h args hm hr,
      FormalRV.QParam.elab_call_idM (genv := gGadgets) (aenv := aenv) (f := f) (env := env)
        h (args.map (fun e => GExpr.lit (e.eval env aenv))) hm hr]
  have hff : ((fun e => GExpr.lit (GExpr.eval env aenv e)) ∘
              (fun e : GExpr => GExpr.lit (GExpr.eval env aenv e)))
           = (fun e : GExpr => GExpr.lit (GExpr.eval env aenv e)) := by
    funext e; rfl
  simp only [List.map_map, hff]

/-- ★ §23d's DELIBERATE NARROWING, RE-OPENED.  `gLoop3_elab_cost` is stated at `.lit` arguments;
    `gOnePrime` calls it at `.var`s and at an array read.  `elab_call_lit_args` is exactly the
    bridge, and only the SIX arguments that move a key carry a value hypothesis. -/
theorem gLoop3_elab_cost_gen {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (w3v W3av W3bv e mdv tv : Nat) (tb : Nat → Nat)
    (haenv : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tb)) (hw : 1 ≤ w3v)
    (h0 : a0.eval eenv aenv = w3v) (h1 : a1.eval eenv aenv = W3av)
    (h2 : a2.eval eenv aenv = W3bv) (h3 : a3.eval eenv aenv = e + 1)
    (h4 : a4.eval eenv aenv = mdv) (h10 : a10.eval eenv aenv = tv) :
    (elabAt gGadgets aenv (f + 40) eenv
        (Circ.call "gLoop3" [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12] mm)).costN?
          0 lenv aenv
      = some (l3Total w3v W3av W3bv e tv mdv tb) := by
  obtain ⟨d, hfind, _⟩ := gLoop3_defines
  rw [show f + 40 = (f + 39) + 1 from rfl, elab_call_lit_args hfind _ hm]
  simp only [List.map_cons, List.map_nil, h0, h1, h2, h3, h4, h10]
  exact gLoop3_elab_cost eenv lenv f mm hm w3v W3av W3bv e mdv _ _ _ _ _ tv _ _ tb haenv hw

/-- ★ §30d's DELIBERATE NARROWING, RE-OPENED — same bridge, fifteen arguments, six of them
    load-bearing (`w3`, `W3a`, `W3b`, `ell`, `Pmod[i]`, and the `offL3b` and `offL3c` offsets). -/
theorem gUnloop3_elab_cost_gen {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : GExpr)
    (mm : MapExpr) (hm : mm.isId = true)
    (w3v W3av W3bv e mdv tv vCv : Nat) (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar)) (hw : 1 ≤ w3v)
    (h0 : a0.eval eenv aenv = w3v) (h1 : a1.eval eenv aenv = W3av)
    (h2 : a2.eval eenv aenv = W3bv) (h3 : a3.eval eenv aenv = e + 1)
    (h4 : a4.eval eenv aenv = mdv) (h10 : a10.eval eenv aenv = tv)
    (h11 : a11.eval eenv aenv = vCv) :
    (elabAt gGadgets aenv (f + 47) eenv
        (Circ.call "gUnloop3"
          [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14] mm)).costN?
            0 lenv aenv
      = some (u3Total w3v W3av W3bv e mdv tv vCv tanf tbar) := by
  obtain ⟨d, hfind, _⟩ := gUnloop3_defines
  rw [show f + 47 = (f + 46) + 1 from rfl, elab_call_lit_args hfind _ hm]
  simp only [List.map_cons, List.map_nil, h0, h1, h2, h3, h4, h10, h11]
  exact gUnloop3_elab_cost eenv lenv f mm hm w3v W3av W3bv e mdv _ _ _ _ _ tv vCv _ _ _
    tanf tbar hanf hbar hw

set_option maxHeartbeats 2000000 in
/-- ★★★★★★ **`gOnePrime`'s CIRCUIT HALF** — six calls, six welded columns, at ABSTRACT widths and
    two real tables.

⚠ THE FUEL FLOOR IS COMPUTED FROM THE PARSE.  Writing `F₀` for the fuel at the call, the call peel
puts the body at `F₀−1`; the body is a right-nested six-statement `⨾` spine, so `Circ.instantiate`'s
`.seq` arm puts `gLoop1` at `F₀−2`, `gLoop2` at `F₀−3`, `gLoop3` at `F₀−4`, `gLoop4` at `F₀−5`, and
the LAST TWO — `gUnloop3` and `gUnloop2` — BOTH at `F₀−6` (they are the two children of the same
innermost `.seq`).  The six demands are `23`, `25`, `40`, `34`, `47`, `25`, so the six floors are
`25`, `28`, `44`, `39`, **`53`**, `31`.  The maximum is `gUnloop3`'s — NOT the first statement's
and NOT the last's — and `F₀ = 53` is that maximum. -/
theorem gOnePrime_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (iE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv : Nat)
    (pm1v pmodv t1v t3cv t3bv t4v : Nat) (tanf tbar : Nat → Nat)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hW1 : (GExpr.var "W1").eval eenv aenv = W1v)
    (hw1 : (GExpr.var "w1").eval eenv aenv = w1v)
    (hmv : (GExpr.var "m").eval eenv aenv = mv)
    (hDv : (GExpr.var "D").eval eenv aenv = Dv)
    (hcl : (GExpr.var "cl").eval eenv aenv = clv)
    (hw3 : (GExpr.var "w3").eval eenv aenv = w3v)
    (hWA : (GExpr.var "W3a").eval eenv aenv = W3av)
    (hWB : (GExpr.var "W3b").eval eenv aenv = W3bv)
    (hell : (GExpr.var "ell").eval eenv aenv = eLv + 1)
    (hw4 : (GExpr.var "w4").eval eenv aenv = w4v)
    (hW4 : (GExpr.var "W4").eval eenv aenv = W4v)
    (hfv : (GExpr.var "f").eval eenv aenv = eFv + 1)
    (htr : (GExpr.var "trunc").eval eenv aenv = trv)
    (hpm1 : (GExpr.idx "Pm1" iE).eval eenv aenv = pm1v)
    (hpmod : (GExpr.idx "Pmod" iE).eval eenv aenv = pmodv)
    (ht1 : (GExpr.add (GExpr.mul iE (GExpr.var "primeStride")) (GExpr.var "offL1")).eval
             eenv aenv = t1v)
    (ht3c : (GExpr.add (GExpr.mul iE (GExpr.var "primeStride")) (GExpr.var "offL3c")).eval
             eenv aenv = t3cv)
    (ht3b : (GExpr.add (GExpr.mul iE (GExpr.var "primeStride")) (GExpr.var "offL3b")).eval
             eenv aenv = t3bv)
    (ht4 : (GExpr.add (GExpr.mul iE (GExpr.var "primeStride")) (GExpr.var "offL4")).eval
             eenv aenv = t4v)
    (hw1p : 1 ≤ w1v) (hD2 : 2 ≤ Dv) (hcl2 : 2 ≤ clv) (hw3p : 1 ≤ w3v) (hw4p : 2 ≤ w4v) :
    (elabAt gGadgets aenv (f + 53) eenv
        (Circ.call "gOnePrime" [iE, cbE] mm)).costN? 0 lenv aenv
      = some (onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                pm1v pmodv t1v t3cv t3bv t4v tanf tbar) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gOnePrime_defines
  have hsub : d.body.substE
      (d.params.zip ([iE, cbE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = onePrimeBody (.lit (iE.eval eenv aenv)) (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; exact onePrimeBody_substE _ _
  rw [show f + 53 = (f + 52) + 1 from rfl,
      FormalRV.QParam.elab_call_idM gGadgets aenv (f + 52) eenv hfind [iE, cbE] hm, hsub]
  simp only [onePrimeBody]
  exact FormalRV.QParamSpec.Grover.cost_seq
    (gLoop1_elab_cost eenv lenv (f + 28) _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
      W1v w1v mv Dv t1v tanf hanf hW1 hw1 hmv hDv (by simpa [GExpr.eval] using ht1) hw1p hD2)
    (FormalRV.QParamSpec.Grover.cost_seq
      (gLoop2_elab_cost eenv lenv (f + 25) _ _ _ _ _ MapExpr.idM rfl Dv clv pm1v
        hDv hcl (by simpa [GExpr.eval] using hpm1) hcl2)
      (FormalRV.QParamSpec.Grover.cost_seq
        (gLoop3_elab_cost_gen eenv lenv (f + 9) _ _ _ _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
          w3v W3av W3bv eLv pmodv t3cv tanf hanf hw3p hw3 hWA hWB hell
          (by simpa [GExpr.eval] using hpmod) (by simpa [GExpr.eval] using ht3c))
        (FormalRV.QParamSpec.Grover.cost_seq
          (gLoop4_elab_cost eenv lenv (f + 14) _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
            w4v W4v eFv trv t4v tanf tbar hanf hbar hw4 hW4 hfv htr
            (by simpa [GExpr.eval] using ht4) hw4p)
          (FormalRV.QParamSpec.Grover.cost_seq
            (gUnloop3_elab_cost_gen eenv lenv f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MapExpr.idM rfl
              w3v W3av W3bv eLv pmodv t3bv t3cv tanf tbar hanf hbar hw3p hw3 hWA hWB hell
              (by simpa [GExpr.eval] using hpmod) (by simpa [GExpr.eval] using ht3b)
              (by simpa [GExpr.eval] using ht3c))
            (gUnloop2_elab_cost eenv lenv (f + 22) _ _ _ _ _ MapExpr.idM rfl Dv clv pm1v
              hDv hcl (by simpa [GExpr.eval] using hpm1) hcl2)))))

/-! ### §31d THE THREE `OnePrime` LINES, OFF THE PARSE -/

theorem gToffOnePrime_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffOnePrime") = some ("toffOnePrime", d)
      ∧ d.params = ["i"]
      ∧ d.body =
          SExpr.add
            (SExpr.add
              (SExpr.add
                (SExpr.add
                  (SExpr.add
                    (SExpr.app "toffL1" [.var "W1", .var "w1", .var "D"])
                    (SExpr.app "toffL2" [.var "D", .var "cl"]))
                  (SExpr.app "toffL3" [.var "w3", .var "W3a", .var "W3b", .var "ell"]))
                (SExpr.app "toffL4" [.var "w4", .var "W4", .var "f"]))
              (SExpr.app "toffU3" [.var "w3", .var "W3a", .var "W3b", .var "ell"]))
            (SExpr.app "toffU2" [.var "D", .var "cl"]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gMeasOnePrime_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "measOnePrime") = some ("measOnePrime", d)
      ∧ d.params = ["i"]
      ∧ d.body =
          SExpr.add
            (SExpr.add
              (SExpr.add
                (SExpr.add
                  (SExpr.add
                    (SExpr.app "measL1" [.var "W1", .var "w1", .var "D"])
                    (SExpr.app "toffL2" [.var "D", .var "cl"]))
                  (SExpr.app "measL3" [.var "w3", .var "W3a", .var "W3b", .var "ell"]))
                (SExpr.app "measL4" [.var "w4", .var "W4", .var "f"]))
              (SExpr.app "measU3" [.var "w3", .var "W3a", .var "W3b", .var "ell"]))
            (SExpr.app "toffU2" [.var "D", .var "cl"]) :=
  ⟨_, rfl, rfl, rfl⟩

/-- ⚠ **THE SPEC READS `pAt(i)`; THE CIRCUIT READS `Pmod[i]` AND `Pm1[i]`.**  The `define` below
    names `pAt(i)` in FOUR places and never touches either array.  What ties the two together is
    `gOnePrime`'s own `requires`, conjuncts 4 and 5 (`Pmod[i] = pAt(i)`, `Pm1[i] = pAt(i) - 1`) —
    which is why those two arrive as hypotheses of the weld and not as a definition of ours. -/
theorem gCliffOnePrime_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffOnePrime") = some ("cliffOnePrime", d)
      ∧ d.params = ["i"]
      ∧ d.body =
          SExpr.add
            (SExpr.add
              (SExpr.add
                (SExpr.add
                  (SExpr.add
                    (SExpr.app "cliffL1"
                      [.var "W1", .var "w1", .var "m", .var "D",
                       SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL1")])
                    (SExpr.app "cliffL2"
                      [.var "D", .var "cl",
                       SExpr.sub (SExpr.app "pAt" [.var "i"]) (.lit 1)]))
                  (SExpr.app "cliffL3"
                    [.var "w3", .var "W3a", .var "W3b", .var "ell",
                     SExpr.app "pAt" [.var "i"],
                     SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL3c")]))
                (SExpr.app "cliffL4"
                  [.var "w4", .var "W4", .var "f", .var "trunc",
                   SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL4")]))
              (SExpr.app "cliffU3"
                [.var "w3", .var "W3a", .var "W3b", .var "ell",
                 SExpr.app "pAt" [.var "i"],
                 SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL3b"),
                 SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL3a"),
                 SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL3c")]))
            (SExpr.app "cliffU2"
              [.var "D", .var "cl", SExpr.sub (SExpr.app "pAt" [.var "i"]) (.lit 1)]) :=
  ⟨_, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- ★ `toffOnePrime(i)` DOES NOT READ `i`.  Six `define` calls, all of them at PROGRAM `param`s,
    so this line is the same number for every prime — which is exactly what makes `toffApprox`'s
    `Σ i < nP` collapse to a product later. -/
theorem toffOnePrime_app_value (F : Nat) (c : Ctx) (iE : SExpr)
    (W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv : Nat)
    (pm1v pmodv t1v t3cv t3bv t4v : Nat) (tanf tbar : Nat → Nat)
    (hW1 : c.lookupVar "W1" = ((W1v : ℕ) : ℂ))
    (hw1 : c.lookupVar "w1" = ((w1v : ℕ) : ℂ))
    (hDv : c.lookupVar "D" = ((Dv : ℕ) : ℂ))
    (hcl : c.lookupVar "cl" = ((clv : ℕ) : ℂ))
    (hw3 : c.lookupVar "w3" = ((w3v : ℕ) : ℂ))
    (hWA : c.lookupVar "W3a" = ((W3av : ℕ) : ℂ))
    (hWB : c.lookupVar "W3b" = ((W3bv : ℕ) : ℂ))
    (hell : c.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ))
    (hw4 : c.lookupVar "w4" = ((w4v : ℕ) : ℂ))
    (hW4 : c.lookupVar "W4" = ((W4v : ℕ) : ℂ))
    (hfv : c.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ))
    (hD1 : 1 ≤ Dv) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) (hWa : 2 ≤ W3av) :
    SExpr.evalF gDefs (F + 5) c (SExpr.app "toffOnePrime" [iE])
      = (((onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
             pm1v pmodv t1v t3cv t3bv t4v tanf tbar).toff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffOnePrime_lookup
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app_any gDefs (F + 4) c "toffOnePrime" "toffOnePrime" [iE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["i"].zip ([iE].map (fun a => SExpr.evalF gDefs (F + 4) c a))) ++ c.vars } with hc1
  have hW1' : c1.lookupVar "W1" = ((W1v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hW1
  have hw1' : c1.lookupVar "w1" = ((w1v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw1
  have hDv' : c1.lookupVar "D" = ((Dv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hDv
  have hcl' : c1.lookupVar "cl" = ((clv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hcl
  have hw3' : c1.lookupVar "w3" = ((w3v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw3
  have hWA' : c1.lookupVar "W3a" = ((W3av : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hWA
  have hWB' : c1.lookupVar "W3b" = ((W3bv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hWB
  have hell' : c1.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hell
  have hw4' : c1.lookupVar "w4" = ((w4v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw4
  have hW4' : c1.lookupVar "W4" = ((W4v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hW4
  have hfv' : c1.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hfv
  have e1 : SExpr.evalF gDefs (F + 4) c1 (SExpr.app "toffL1" [.var "W1", .var "w1", .var "D"])
      = (((l1Total W1v w1v mv Dv t1v tanf).toff : ℕ) : ℂ) := by
    rw [l1Total_toff_eq W1v w1v mv Dv t1v tanf hD1]
    exact toffL1_app_value (F + 2) c1 _ _ _ W1v w1v Dv (by rw [evalF_var_any, hW1'])
      (by rw [evalF_var_any, hw1']) (by rw [evalF_var_any, hDv']) hD1
  have e2 : SExpr.evalF gDefs (F + 4) c1 (SExpr.app "toffL2" [.var "D", .var "cl"])
      = (((l2Total Dv clv pm1v).toff : ℕ) : ℂ) :=
    toffL2_app_value (F + 2) c1 _ _ Dv clv pm1v (by rw [evalF_var_any, hDv'])
      (by rw [evalF_var_any, hcl']) hcl2 hclD
  have e3 : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "toffL3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      = (((l3Total w3v W3av W3bv eLv t3cv pmodv tanf).toff : ℕ) : ℂ) :=
    toffL3_app_value (F + 1) c1 _ _ _ _ w3v W3av W3bv eLv t3cv pmodv tanf
      (by rw [evalF_var_any, hw3']) (by rw [evalF_var_any, hWA'])
      (by rw [evalF_var_any, hWB']) (by rw [evalF_var_any, hell']) hWa
  have e4 : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "toffL4" [.var "w4", .var "W4", .var "f"])
      = (((l4Total w4v W4v eFv trv t4v tanf tbar).toff : ℕ) : ℂ) := by
    rw [l4Total_toff_eq w4v W4v eFv trv t4v tanf tbar]
    exact toffL4_app_value F c1 _ _ _ w4v W4v (eFv + 1) (by rw [evalF_var_any, hw4'])
      (by rw [evalF_var_any, hW4']) (by rw [evalF_var_any, hfv'])
  have e5 : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "toffU3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      = (((u3Total w3v W3av W3bv eLv pmodv t3bv t3cv tanf tbar).toff : ℕ) : ℂ) :=
    toffU3_app_value F c1 _ _ _ _ w3v W3av W3bv eLv pmodv t3bv t3cv tanf tbar
      (by rw [evalF_var_any, hw3']) (by rw [evalF_var_any, hWA'])
      (by rw [evalF_var_any, hWB']) (by rw [evalF_var_any, hell']) hWa
  have e6 : SExpr.evalF gDefs (F + 4) c1 (SExpr.app "toffU2" [.var "D", .var "cl"])
      = (((u2Total Dv clv pm1v).toff : ℕ) : ℂ) :=
    toffU2_app_value (F + 2) c1 _ _ Dv clv pm1v (by rw [evalF_var_any, hDv'])
      (by rw [evalF_var_any, hcl']) hcl2 hclD
  rw [evalF_add_nat gDefs (F + 4) c1 _ _ _ _
      (evalF_add_nat gDefs (F + 4) c1 _ _ _ _
        (evalF_add_nat gDefs (F + 4) c1 _ _ _ _
          (evalF_add_nat gDefs (F + 4) c1 _ _ _ _
            (evalF_add_nat gDefs (F + 4) c1 _ _ _ _ e1 e2) e3) e4) e5) e6]
  congr 1
  simp only [onePrimeCost, FormalRV.QParamSpec.Grover.cost_add_eq]
  omega

set_option maxHeartbeats 1000000 in
/-- ★ `measOnePrime(i)` — the SAME shape, and ⚠ the `gLoop2`/`gUnloop2` slots read `toffL2`/
    `toffU2`, not a `measL2`.  That is the artifact's own line: both blocks measure exactly once
    per Toffoli, so `70_Gidney2025.prog:587` and `:591` already write their `meas:` as `toffL2` /
    `toffU2`, and `l2Total`'s `.meas` field is definitionally the same `Σ`. -/
theorem measOnePrime_app_value (F : Nat) (c : Ctx) (iE : SExpr)
    (W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv : Nat)
    (pm1v pmodv t1v t3cv t3bv t4v : Nat) (tanf tbar : Nat → Nat)
    (hW1 : c.lookupVar "W1" = ((W1v : ℕ) : ℂ))
    (hw1 : c.lookupVar "w1" = ((w1v : ℕ) : ℂ))
    (hDv : c.lookupVar "D" = ((Dv : ℕ) : ℂ))
    (hcl : c.lookupVar "cl" = ((clv : ℕ) : ℂ))
    (hw3 : c.lookupVar "w3" = ((w3v : ℕ) : ℂ))
    (hWA : c.lookupVar "W3a" = ((W3av : ℕ) : ℂ))
    (hWB : c.lookupVar "W3b" = ((W3bv : ℕ) : ℂ))
    (hell : c.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ))
    (hw4 : c.lookupVar "w4" = ((w4v : ℕ) : ℂ))
    (hW4 : c.lookupVar "W4" = ((W4v : ℕ) : ℂ))
    (hfv : c.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ))
    (hD1 : 1 ≤ Dv) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) (hWa : 2 ≤ W3av) :
    SExpr.evalF gDefs (F + 5) c (SExpr.app "measOnePrime" [iE])
      = (((onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
             pm1v pmodv t1v t3cv t3bv t4v tanf tbar).meas : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasOnePrime_lookup
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app_any gDefs (F + 4) c "measOnePrime" "measOnePrime" [iE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["i"].zip ([iE].map (fun a => SExpr.evalF gDefs (F + 4) c a))) ++ c.vars } with hc1
  have hW1' : c1.lookupVar "W1" = ((W1v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hW1
  have hw1' : c1.lookupVar "w1" = ((w1v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw1
  have hDv' : c1.lookupVar "D" = ((Dv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hDv
  have hcl' : c1.lookupVar "cl" = ((clv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hcl
  have hw3' : c1.lookupVar "w3" = ((w3v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw3
  have hWA' : c1.lookupVar "W3a" = ((W3av : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hWA
  have hWB' : c1.lookupVar "W3b" = ((W3bv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hWB
  have hell' : c1.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hell
  have hw4' : c1.lookupVar "w4" = ((w4v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw4
  have hW4' : c1.lookupVar "W4" = ((W4v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hW4
  have hfv' : c1.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hfv
  have e1 : SExpr.evalF gDefs (F + 4) c1 (SExpr.app "measL1" [.var "W1", .var "w1", .var "D"])
      = (((l1Total W1v w1v mv Dv t1v tanf).meas : ℕ) : ℂ) := by
    rw [l1Total_meas_eq W1v w1v mv Dv t1v tanf hD1]
    exact measL1_app_value (F + 2) c1 _ _ _ W1v w1v Dv (by rw [evalF_var_any, hW1'])
      (by rw [evalF_var_any, hw1']) (by rw [evalF_var_any, hDv']) hD1
  have e2 : SExpr.evalF gDefs (F + 4) c1 (SExpr.app "toffL2" [.var "D", .var "cl"])
      = (((l2Total Dv clv pm1v).meas : ℕ) : ℂ) :=
    toffL2_app_value (F + 2) c1 _ _ Dv clv pm1v (by rw [evalF_var_any, hDv'])
      (by rw [evalF_var_any, hcl']) hcl2 hclD
  have e3 : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "measL3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      = (((l3Total w3v W3av W3bv eLv t3cv pmodv tanf).meas : ℕ) : ℂ) :=
    measL3_app_value (F + 1) c1 _ _ _ _ w3v W3av W3bv eLv t3cv pmodv tanf
      (by rw [evalF_var_any, hw3']) (by rw [evalF_var_any, hWA'])
      (by rw [evalF_var_any, hWB']) (by rw [evalF_var_any, hell']) hWa
  have e4 : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "measL4" [.var "w4", .var "W4", .var "f"])
      = (((l4Total w4v W4v eFv trv t4v tanf tbar).meas : ℕ) : ℂ) := by
    rw [l4Total_meas_eq w4v W4v eFv trv t4v tanf tbar]
    exact measL4_app_value F c1 _ _ _ w4v W4v (eFv + 1) (by rw [evalF_var_any, hw4'])
      (by rw [evalF_var_any, hW4']) (by rw [evalF_var_any, hfv'])
  have e5 : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "measU3" [.var "w3", .var "W3a", .var "W3b", .var "ell"])
      = (((u3Total w3v W3av W3bv eLv pmodv t3bv t3cv tanf tbar).meas : ℕ) : ℂ) :=
    measU3_app_value F c1 _ _ _ _ w3v W3av W3bv eLv pmodv t3bv t3cv tanf tbar
      (by rw [evalF_var_any, hw3']) (by rw [evalF_var_any, hWA'])
      (by rw [evalF_var_any, hWB']) (by rw [evalF_var_any, hell']) hWa
  have e6 : SExpr.evalF gDefs (F + 4) c1 (SExpr.app "toffU2" [.var "D", .var "cl"])
      = (((u2Total Dv clv pm1v).meas : ℕ) : ℂ) :=
    toffU2_app_value (F + 2) c1 _ _ Dv clv pm1v (by rw [evalF_var_any, hDv'])
      (by rw [evalF_var_any, hcl']) hcl2 hclD
  rw [evalF_add_nat gDefs (F + 4) c1 _ _ _ _
      (evalF_add_nat gDefs (F + 4) c1 _ _ _ _
        (evalF_add_nat gDefs (F + 4) c1 _ _ _ _
          (evalF_add_nat gDefs (F + 4) c1 _ _ _ _
            (evalF_add_nat gDefs (F + 4) c1 _ _ _ _ e1 e2) e3) e4) e5) e6]
  congr 1
  simp only [onePrimeCost, FormalRV.QParamSpec.Grover.cost_add_eq]
  omega

theorem pAtN_ge_two (i : Nat) : 2 ≤ pAtN i := by
  simp only [pAtN]; split_ifs <;> norm_num

set_option maxHeartbeats 4000000 in
/-- ★★★★★★ `cliffOnePrime(i)` — the ONLY one of the three that reads `i`, and it reads it SEVEN
    times: four `pAt(i)`s and three `i*primeStride + off…` cube offsets.

⚠⚠ **THE TWO ARRAY VALUES ARRIVE AS EQUATIONS AGAINST `pAt(i)`, NOT AS DEFINITIONS.**  `hpm1` and
`hpmod` are `gOnePrime`'s own `requires` conjuncts 5 and 4 written out.  Without them this line
would be about `pAt(i)` and the circuit half about `Pm1[i]`/`Pmod[i]`, and the two would never
meet — which is precisely the gap the artifact's `requires` exists to close. -/
theorem cliffOnePrime_app_value (F : Nat) (c : Ctx) (iE : SExpr)
    (iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv : Nat)
    (psv o1v o3av o3bv o3cv o4v pm1v pmodv : Nat) (tanf tbar : Nat → Nat)
    (hanf : ∀ j, c.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ))
    (hbar : ∀ j, c.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ))
    (hi : SExpr.evalF gDefs (F + 6) c iE = ((iv : ℕ) : ℂ))
    (hW1 : c.lookupVar "W1" = ((W1v : ℕ) : ℂ))
    (hw1 : c.lookupVar "w1" = ((w1v : ℕ) : ℂ))
    (hmv : c.lookupVar "m" = ((mv : ℕ) : ℂ))
    (hDv : c.lookupVar "D" = ((Dv : ℕ) : ℂ))
    (hcl : c.lookupVar "cl" = ((clv : ℕ) : ℂ))
    (hw3 : c.lookupVar "w3" = ((w3v : ℕ) : ℂ))
    (hWA : c.lookupVar "W3a" = ((W3av : ℕ) : ℂ))
    (hWB : c.lookupVar "W3b" = ((W3bv : ℕ) : ℂ))
    (hell : c.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ))
    (hw4 : c.lookupVar "w4" = ((w4v : ℕ) : ℂ))
    (hW4 : c.lookupVar "W4" = ((W4v : ℕ) : ℂ))
    (hfv : c.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ))
    (htr : c.lookupVar "trunc" = ((trv : ℕ) : ℂ))
    (hps : c.lookupVar "primeStride" = ((psv : ℕ) : ℂ))
    (ho1 : c.lookupVar "offL1" = ((o1v : ℕ) : ℂ))
    (ho3a : c.lookupVar "offL3a" = ((o3av : ℕ) : ℂ))
    (ho3b : c.lookupVar "offL3b" = ((o3bv : ℕ) : ℂ))
    (ho3c : c.lookupVar "offL3c" = ((o3cv : ℕ) : ℂ))
    (ho4 : c.lookupVar "offL4" = ((o4v : ℕ) : ℂ))
    (hpm1 : pm1v = pAtN iv - 1) (hpmod : pmodv = pAtN iv)
    (hD2 : 2 ≤ Dv) (hm2 : W1v * w1v < mv + w1v) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv)
    (hmdlt : pm1v < 2 ^ clv) (hWa : 2 ≤ W3av) (hWb : 1 ≤ W3bv) :
    SExpr.evalF gDefs (F + 7) c (SExpr.app "cliffOnePrime" [iE])
      = (((onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
             pm1v pmodv (iv * psv + o1v) (iv * psv + o3cv) (iv * psv + o3bv)
             (iv * psv + o4v) tanf tbar).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffOnePrime_lookup
  rw [show F + 7 = (F + 6) + 1 from rfl,
      evalF_app_any gDefs (F + 6) c "cliffOnePrime" "cliffOnePrime" [iE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["i"].zip ([iE].map (fun a => SExpr.evalF gDefs (F + 6) c a))) ++ c.vars } with hc1
  have hi' : c1.lookupVar "i" = ((iv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hi]
  have hW1' : c1.lookupVar "W1" = ((W1v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hW1
  have hw1' : c1.lookupVar "w1" = ((w1v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw1
  have hmv' : c1.lookupVar "m" = ((mv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hmv
  have hDv' : c1.lookupVar "D" = ((Dv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hDv
  have hcl' : c1.lookupVar "cl" = ((clv : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hcl
  have hw3' : c1.lookupVar "w3" = ((w3v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw3
  have hWA' : c1.lookupVar "W3a" = ((W3av : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hWA
  have hWB' : c1.lookupVar "W3b" = ((W3bv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hWB
  have hell' : c1.lookupVar "ell" = (((eLv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hell
  have hw4' : c1.lookupVar "w4" = ((w4v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hw4
  have hW4' : c1.lookupVar "W4" = ((W4v : ℕ) : ℂ) := by rw [hc1]; simpa [Ctx.lookupVar] using hW4
  have hfv' : c1.lookupVar "f" = (((eFv + 1 : ℕ)) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hfv
  have htr' : c1.lookupVar "trunc" = ((trv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using htr
  have hps' : c1.lookupVar "primeStride" = ((psv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using hps
  have ho1' : c1.lookupVar "offL1" = ((o1v : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using ho1
  have ho3a' : c1.lookupVar "offL3a" = ((o3av : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using ho3a
  have ho3b' : c1.lookupVar "offL3b" = ((o3bv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using ho3b
  have ho3c' : c1.lookupVar "offL3c" = ((o3cv : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using ho3c
  have ho4' : c1.lookupVar "offL4" = ((o4v : ℕ) : ℂ) := by
    rw [hc1]; simpa [Ctx.lookupVar] using ho4
  have hanf1 : ∀ j, c1.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := by rw [hc1]; exact hanf
  have hbar1 : ∀ j, c1.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by rw [hc1]; exact hbar
  -- ★ the four `pAt(i)` reads and the four cube offsets, each once
  have hpat : SExpr.evalF gDefs (F + 5) c1 (SExpr.app "pAt" [.var "i"])
      = ((pAtN iv : ℕ) : ℂ) :=
    pAt_app_value (F + 3) c1 _ iv (by rw [evalF_var_any, hi'])
  have hpatm1 : SExpr.evalF gDefs (F + 5) c1
      (SExpr.sub (SExpr.app "pAt" [.var "i"]) (.lit 1)) = ((pm1v : ℕ) : ℂ) := by
    rw [hpm1]
    exact evalF_sub_nat gDefs (F + 5) c1 _ _ (pAtN iv) 1 (by have := pAtN_ge_two iv; omega)
      hpat (evalF_lit_any _ _ _ _)
  have hoff : ∀ (nm : String) (ov : Nat), c1.lookupVar nm = ((ov : ℕ) : ℂ) →
      SExpr.evalF gDefs (F + 5) c1
        (SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var nm))
        = ((iv * psv + ov : ℕ) : ℂ) := by
    intro nm ov hov
    exact evalF_add_nat gDefs (F + 5) c1 _ _ (iv * psv) ov
      (evalF_mul_nat gDefs (F + 5) c1 _ _ iv psv (by rw [evalF_var_any, hi'])
        (by rw [evalF_var_any, hps']))
      (by rw [evalF_var_any, hov])
  have e1 : SExpr.evalF gDefs (F + 6) c1
      (SExpr.app "cliffL1"
        [.var "W1", .var "w1", .var "m", .var "D",
         SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL1")])
      = (((l1Total W1v w1v mv Dv (iv * psv + o1v) tanf).cliff : ℕ) : ℂ) :=
    cliffL1_app_value (F + 1) c1 _ _ _ _ _ W1v w1v mv Dv (iv * psv + o1v) tanf hanf1
      (by rw [evalF_var_any, hW1']) (by rw [evalF_var_any, hw1'])
      (by rw [evalF_var_any, hmv']) (by rw [evalF_var_any, hDv'])
      (hoff "offL1" o1v ho1') hD2 hm2
  have e2 : SExpr.evalF gDefs (F + 6) c1
      (SExpr.app "cliffL2"
        [.var "D", .var "cl", SExpr.sub (SExpr.app "pAt" [.var "i"]) (.lit 1)])
      = (((l2Total Dv clv pm1v).cliff : ℕ) : ℂ) :=
    cliffL2_app_value (F + 1) c1 _ _ _ Dv clv pm1v (by rw [evalF_var_any, hDv'])
      (by rw [evalF_var_any, hcl']) hpatm1 hcl2 hclD hmdlt
  have e3 : SExpr.evalF gDefs (F + 6) c1
      (SExpr.app "cliffL3"
        [.var "w3", .var "W3a", .var "W3b", .var "ell", SExpr.app "pAt" [.var "i"],
         SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL3c")])
      = (((l3Total w3v W3av W3bv eLv (iv * psv + o3cv) pmodv tanf).cliff : ℕ) : ℂ) := by
    refine cliffL3_app_value F c1 _ _ _ _ _ _ w3v W3av W3bv eLv pmodv (iv * psv + o3cv) tanf
      hanf1 (by rw [evalF_var_any, hw3']) (by rw [evalF_var_any, hWA'])
      (by rw [evalF_var_any, hWB']) (by rw [evalF_var_any, hell']) ?_
      (hoff "offL3c" o3cv ho3c') hWa
    rw [hpmod]; exact hpat
  have e4 : SExpr.evalF gDefs (F + 6) c1
      (SExpr.app "cliffL4"
        [.var "w4", .var "W4", .var "f", .var "trunc",
         SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL4")])
      = (((l4Total w4v W4v eFv trv (iv * psv + o4v) tanf tbar).cliff : ℕ) : ℂ) :=
    cliffL4_app_value F c1 _ _ _ _ _ w4v W4v eFv trv (iv * psv + o4v) tanf tbar hanf1 hbar1
      (by rw [evalF_var_any, hw4']) (by rw [evalF_var_any, hW4'])
      (by rw [evalF_var_any, hfv']) (by rw [evalF_var_any, htr'])
      (hoff "offL4" o4v ho4')
  have e5 : SExpr.evalF gDefs (F + 6) c1
      (SExpr.app "cliffU3"
        [.var "w3", .var "W3a", .var "W3b", .var "ell", SExpr.app "pAt" [.var "i"],
         SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL3b"),
         SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL3a"),
         SExpr.add (SExpr.mul (.var "i") (.var "primeStride")) (.var "offL3c")])
      = (((u3Total w3v W3av W3bv eLv pmodv (iv * psv + o3bv) (iv * psv + o3cv)
             tanf tbar).cliff : ℕ) : ℂ) := by
    refine cliffU3_app_value F c1 _ _ _ _ _ _ _ _ w3v W3av W3bv eLv pmodv (iv * psv + o3bv)
      (iv * psv + o3av) (iv * psv + o3cv) tanf tbar hanf1 hbar1
      (by rw [evalF_var_any, hw3']) (by rw [evalF_var_any, hWA'])
      (by rw [evalF_var_any, hWB']) (by rw [evalF_var_any, hell']) ?_
      (hoff "offL3b" o3bv ho3b') (hoff "offL3a" o3av ho3a') (hoff "offL3c" o3cv ho3c') hWa hWb
    rw [hpmod]; exact hpat
  have e6 : SExpr.evalF gDefs (F + 6) c1
      (SExpr.app "cliffU2"
        [.var "D", .var "cl", SExpr.sub (SExpr.app "pAt" [.var "i"]) (.lit 1)])
      = (((u2Total Dv clv pm1v).cliff : ℕ) : ℂ) :=
    cliffU2_app_value (F + 1) c1 _ _ _ Dv clv pm1v (by rw [evalF_var_any, hDv'])
      (by rw [evalF_var_any, hcl']) hpatm1 hcl2 hclD hmdlt
  rw [evalF_add_nat gDefs (F + 6) c1 _ _ _ _
      (evalF_add_nat gDefs (F + 6) c1 _ _ _ _
        (evalF_add_nat gDefs (F + 6) c1 _ _ _ _
          (evalF_add_nat gDefs (F + 6) c1 _ _ _ _
            (evalF_add_nat gDefs (F + 6) c1 _ _ _ _ e1 e2) e3) e4) e5) e6]
  congr 1
  simp only [onePrimeCost, FormalRV.QParamSpec.Grover.cost_add_eq]
  omega


/-! ### §31e ★★★★★★ **`gOnePrime` — THE TWENTY-THIRD COLUMN, WELDED**

⚠ THE FOUR RE-DERIVED SHIMS BELOW ARE `private` IN `ResourceProof.lean` AND THEREFORE INVISIBLE
HERE.  `l2_t_is_seven_toff`, `u2_t_is_seven_toff`, `l3Total_t` and the three `rot` lemmas are
re-derived verbatim so this dev module type-checks; ON MERGE they are DELETED and the originals
are used, because `private` is module-scoped and the merge puts this text in that module. -/

theorem l2_t_seven' (D cl md : Nat) : (l2Total D cl md).t = 7 * (l2Total D cl md).toff := by
  show (∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).t) = _
  rw [show (7 : Nat) * (l2Total D cl md).toff
        = ∑ k ∈ Finset.range (D - cl), 7 * (l2Trip D cl md k).toff from by
      show _ = ∑ k ∈ Finset.range (D - cl), 7 * (l2Trip D cl md k).toff
      rw [← Finset.mul_sum]; rfl]
  exact Finset.sum_congr rfl (fun k _ => by simp [l2Trip, loop2StepCost]; ring)

theorem u2_t_seven' (D cl md : Nat) : (u2Total D cl md).t = 7 * (u2Total D cl md).toff := by
  show (∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).t) = _
  rw [show (7 : Nat) * (u2Total D cl md).toff
        = ∑ k ∈ Finset.range (D - cl), 7 * (u2Trip cl md k).toff from by
      show _ = ∑ k ∈ Finset.range (D - cl), 7 * (u2Trip cl md k).toff
      rw [← Finset.mul_sum]; rfl]
  exact Finset.sum_congr rfl (fun k _ => by simp [u2Trip, loop2StepCost]; ring)

theorem l2_rot_zero' (D cl md : Nat) : (l2Total D cl md).rot = 0 := by
  show (∑ k ∈ Finset.range (D - cl), (l2Trip D cl md k).rot) = 0
  simp [l2Trip, loop2StepCost]

theorem u2_rot_zero' (D cl md : Nat) : (u2Total D cl md).rot = 0 := by
  show (∑ k ∈ Finset.range (D - cl), (u2Trip cl md k).rot) = 0
  simp [u2Trip, loop2StepCost]

theorem l3Total_t' (w3 W3a W3b e tv md : Nat) (tb : Nat → Nat) :
    (l3Total w3 W3a W3b e tv md tb).t = 7 * (l3Total w3 W3a W3b e tv md tb).toff := by
  show (lookupPPCost (2 * w3) (e + 2) tv tb).t
      + ∑ u ∈ Finset.range (W3a - 2), (l3Trip w3 e W3b tv md tb u).t = _
  rw [Finset.sum_congr rfl (fun u _ => show (l3Trip w3 e W3b tv md tb u).t
        = 7 * (W3b * (2 ^ (2 * w3) - 2 * w3 - 1 + 2 * (e + 1))) from by
      show (∑ _v ∈ Finset.range W3b, (7 * (2 ^ (2 * w3) - 2 * w3 - 1 + 2 * (e + 1)))) = _
      simp; ring), l3Total_toff]
  simp only [lookupPPCost, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

theorem l3Total_rot' (w3 W3a W3b e tv md : Nat) (tb : Nat → Nat) :
    (l3Total w3 W3a W3b e tv md tb).rot = 0 := by
  show (∑ u ∈ Finset.range (W3a - 2), (l3Trip w3 e W3b tv md tb u).rot) = 0
  rw [Finset.sum_congr rfl (fun u _ => show (l3Trip w3 e W3b tv md tb u).rot = 0 from by
      show (∑ _v ∈ Finset.range W3b, (0 : Nat)) = 0
      simp)]
  simp

/-- ★ `t` IS SEVEN TOFFOLIS ON EVERY ONE OF THE SIX, SO IT IS SEVEN ON THE SUM. -/
theorem onePrimeCost_t_eq (W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    pm1v pmodv t1v t3cv t3bv t4v : Nat) (tanf tbar : Nat → Nat) :
    (onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       pm1v pmodv t1v t3cv t3bv t4v tanf tbar).t
      = 7 * (onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
               pm1v pmodv t1v t3cv t3bv t4v tanf tbar).toff := by
  simp only [onePrimeCost, FormalRV.QParamSpec.Grover.cost_add_eq]
  rw [l1Total_t_eq, l2_t_seven', l3Total_t', l4Total_t_eq, u3Total_t_eq, u2_t_seven']
  ring

/-- ★ AND `rot` IS ZERO ON EVERY ONE OF THE SIX.  ⚠ THE VENTS ARE PHASE-ONLY CZs, NOT ROTATIONS —
    a `rot` key that was not identically `0` here would mean the vent ledger had leaked into the
    rotation column. -/
theorem onePrimeCost_rot_eq (W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    pm1v pmodv t1v t3cv t3bv t4v : Nat) (tanf tbar : Nat → Nat) :
    (onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       pm1v pmodv t1v t3cv t3bv t4v tanf tbar).rot = 0 := by
  simp only [onePrimeCost, FormalRV.QParamSpec.Grover.cost_add_eq]
  rw [l1Total_rot_eq, l2_rot_zero', l3Total_rot', l4Total_rot_eq, u3Total_rot_eq, u2_rot_zero']

/-! #### §31e-i THE PARSED `resource` LINE, AND THE CONTEXT IT IS READ IN -/

qparmspec_def gOnePrimeReq from "FormalRV/Audit/Gidney2025/70_Gidney2025.prog" for "gOnePrime"

/-- ★ PINNED OFF THE PARSE, `rfl`, so a drifting `.prog` moves this line rather than quietly
    certifying a stale one. -/
theorem gOnePrime_resource_is_the_parse :
    gOnePrimeReq.resource =
      [ (ResKey.toffoli, .app "toffOnePrime" [.var "i"])
      , (ResKey.t, .mul (.lit 7) (.app "toffOnePrime" [.var "i"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measOnePrime" [.var "i"])
      , (ResKey.clifford, .app "cliffOnePrime" [.var "i"]) ] := rfl

/-- ★★ TWENTY VARIABLES AND TWO ARRAY CHANNELS — every name the three `OnePrime` lines reach for,
    and nothing else.  ⚠ `i` IS AMONG THEM AND IS LIVE: `cliffOnePrime` reads it SEVEN times (four
    `pAt(i)` and three `i*primeStride + off…` cube offsets), which is what makes this the first
    column in the file whose `clifford` key varies with the loop index. -/
noncomputable def gCtxOP (dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim
      [ ("i", iv), ("W1", W1v), ("w1", w1v), ("m", mv), ("D", Dv), ("cl", clv)
      , ("w3", w3v), ("W3a", W3av), ("W3b", W3bv), ("ell", eLv + 1), ("w4", w4v)
      , ("W4", W4v), ("f", eFv + 1), ("trunc", trv), ("primeStride", psv)
      , ("offL1", o1v), ("offL3a", o3av), ("offL3b", o3bv), ("offL3c", o3cv)
      , ("offL4", o4v) ] with
    arrs := [ ("Tanf", fun j => ((tanf j : ℕ) : ℂ))
            , ("Tbar", fun j => ((tbar j : ℕ) : ℂ)) ] }

theorem gCtxOP_vars (dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) :
    (gCtxOP dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3av o3bv o3cv o4v tanf tbar).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("i", ((iv : ℕ) : ℂ)), ("W1", ((W1v : ℕ) : ℂ))
      , ("w1", ((w1v : ℕ) : ℂ)), ("m", ((mv : ℕ) : ℂ)), ("D", ((Dv : ℕ) : ℂ))
      , ("cl", ((clv : ℕ) : ℂ)), ("w3", ((w3v : ℕ) : ℂ)), ("W3a", ((W3av : ℕ) : ℂ))
      , ("W3b", ((W3bv : ℕ) : ℂ)), ("ell", (((eLv + 1 : ℕ)) : ℂ)), ("w4", ((w4v : ℕ) : ℂ))
      , ("W4", ((W4v : ℕ) : ℂ)), ("f", (((eFv + 1 : ℕ)) : ℂ)), ("trunc", ((trv : ℕ) : ℂ))
      , ("primeStride", ((psv : ℕ) : ℂ)), ("offL1", ((o1v : ℕ) : ℂ))
      , ("offL3a", ((o3av : ℕ) : ℂ)), ("offL3b", ((o3bv : ℕ) : ℂ))
      , ("offL3c", ((o3cv : ℕ) : ℂ)), ("offL4", ((o4v : ℕ) : ℂ)) ] := rfl

theorem gCtxOP_arrs (dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat) (j : Nat) :
    (gCtxOP dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3av o3bv o3cv o4v tanf tbar).lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ)
  ∧ (gCtxOP dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
       psv o1v o3av o3bv o3cv o4v tanf tbar).lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by
  constructor <;> simp [Ctx.lookupArr, gCtxOP]

/-! #### §31e-ii THE THREE LINES, EVALUATED AT `gCtxOP` AND AT `specCostOK`'s OWN FUEL `64`

⚠ THE FUEL IS NOT A CHOICE HERE.  `specCostOK … 64 …` fixes it, so each wrapper instantiates its
`Ctx`-general `*_app_value` at exactly the `F` that makes `F + k = 64`: `59 + 5` for `toff` and
`meas`, `57 + 7` for `clifford` (which is two peels deeper — `cliffOnePrime` reaches through
`pAt`). -/

theorem toffOnePrime_evalF (dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat)
    (hD1 : 1 ≤ Dv) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) (hWa : 2 ≤ W3av) :
    SExpr.evalF gDefs 64
        (gCtxOP dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
           psv o1v o3av o3bv o3cv o4v tanf tbar)
        (.app "toffOnePrime" [.var "i"])
      = (((onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
             (pAtN iv - 1) (pAtN iv) (iv * psv + o1v) (iv * psv + o3cv) (iv * psv + o3bv)
             (iv * psv + o4v) tanf tbar).toff : ℕ) : ℂ) :=
  toffOnePrime_app_value 59 _ _ W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    (pAtN iv - 1) (pAtN iv) (iv * psv + o1v) (iv * psv + o3cv) (iv * psv + o3bv)
    (iv * psv + o4v) tanf tbar
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) hD1 hcl2 hclD hWa

theorem measOnePrime_evalF (dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat)
    (hD1 : 1 ≤ Dv) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv) (hWa : 2 ≤ W3av) :
    SExpr.evalF gDefs 64
        (gCtxOP dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
           psv o1v o3av o3bv o3cv o4v tanf tbar)
        (.app "measOnePrime" [.var "i"])
      = (((onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
             (pAtN iv - 1) (pAtN iv) (iv * psv + o1v) (iv * psv + o3cv) (iv * psv + o3bv)
             (iv * psv + o4v) tanf tbar).meas : ℕ) : ℂ) :=
  measOnePrime_app_value 59 _ _ W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    (pAtN iv - 1) (pAtN iv) (iv * psv + o1v) (iv * psv + o3cv) (iv * psv + o3bv)
    (iv * psv + o4v) tanf tbar
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) hD1 hcl2 hclD hWa

set_option maxHeartbeats 1000000 in
/-- ⚠⚠ **THE ONLY LINE THAT READS THE PRIME, AND IT READS IT AS `pAt(i)` — NEVER AS `Pmod[i]`.**
    The two array reads live on the CIRCUIT side; `hpm1`/`hpmod` below are supplied as `rfl`
    against `pAtN iv`, which is `gOnePrime`'s own `requires` conjuncts 4 and 5 discharged at the
    Lean mirror of the `pAt` `define` rather than assumed. -/
theorem cliffOnePrime_evalF (dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat)
    (hD2 : 2 ≤ Dv) (hm2 : W1v * w1v < mv + w1v) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv)
    (hmdlt : pAtN iv - 1 < 2 ^ clv) (hWa : 2 ≤ W3av) (hWb : 1 ≤ W3bv) :
    SExpr.evalF gDefs 64
        (gCtxOP dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
           psv o1v o3av o3bv o3cv o4v tanf tbar)
        (.app "cliffOnePrime" [.var "i"])
      = (((onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
             (pAtN iv - 1) (pAtN iv) (iv * psv + o1v) (iv * psv + o3cv) (iv * psv + o3bv)
             (iv * psv + o4v) tanf tbar).cliff : ℕ) : ℂ) :=
  cliffOnePrime_app_value 57 _ _ iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v (pAtN iv - 1) (pAtN iv) tanf tbar
    (fun j => (gCtxOP_arrs dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                 psv o1v o3av o3bv o3cv o4v tanf tbar j).1)
    (fun j => (gCtxOP_arrs dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
                 psv o1v o3av o3bv o3cv o4v tanf tbar j).2)
    (by rw [evalF_var_any]; simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars]) (by simp [Ctx.lookupVar, gCtxOP_vars])
    (by simp [Ctx.lookupVar, gCtxOP_vars])
    rfl rfl hD2 hm2 hcl2 hclD hmdlt hWa hWb

/-! #### §31e-iii THE BLOCK HOLDS OF THE LEDGER -/

/-- ★ FIVE KEYS, ALL FIVE `specCostOK`-CONSTRAINED.

⚠ **THE SEVEN HYPOTHESES ARE THE BLOCK'S OWN `requires`, WRITTEN OUT** — and one of them,
`hmdlt`, IS conjunct 2 (`pAt(i) - 1 < 2^cl`) with `pAtN` in place of the `define`.  Saying "no
hypothesis" would be false; `gOnePrime_column_is_satisfiable` evaluates all seven, and the other
seventeen conjuncts of the block, numerically at the witness.

⚠ `hm2` (`W1*w1 < m + w1`) is NOT in `spec gOnePrime`'s own `requires` — it is in `spec gLoop1`'s
and in `spec gApproxModexp`'s, and `cliffL1` needs it to keep `min(w1, m − j·w1)` from clamping.
It is carried here as a hypothesis rather than smuggled in, and it holds at the witness
(`1·2 = 2 < 2 + 2`). -/
theorem gOnePrime_R_count_parsed (dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v : Nat) (tanf tbar : Nat → Nat)
    (hD2 : 2 ≤ Dv) (hm2 : W1v * w1v < mv + w1v) (hcl2 : 2 ≤ clv) (hclD : clv ≤ Dv)
    (hmdlt : pAtN iv - 1 < 2 ^ clv) (hWa : 2 ≤ W3av) (hWb : 1 ≤ W3bv) :
    specCostOK gOnePrimeReq gDefs 64
      (gCtxOP dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
         psv o1v o3av o3bv o3cv o4v tanf tbar)
      (onePrimeCost W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
         (pAtN iv - 1) (pAtN iv) (iv * psv + o1v) (iv * psv + o3cv) (iv * psv + o3bv)
         (iv * psv + o4v) tanf tbar) := by
  intro key val hmem
  rw [gOnePrime_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have htoff := toffOnePrime_evalF dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
    psv o1v o3av o3bv o3cv o4v tanf tbar (le_trans (by norm_num) hD2) hcl2 hclD hWa
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq htoff
  · refine toI_of_natCast_eq ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _) htoff]
    exact congrArg _ (onePrimeCost_t_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  · refine toI_of_natCast_eq ?_
    rw [evalF_lit_any]
    exact congrArg _ (onePrimeCost_rot_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  · exact toI_of_natCast_eq
      (measOnePrime_evalF dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
        psv o1v o3av o3bv o3cv o4v tanf tbar (le_trans (by norm_num) hD2) hcl2 hclD hWa)
  · exact toI_of_natCast_eq
      (cliffOnePrime_evalF dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
        psv o1v o3av o3bv o3cv o4v tanf tbar hD2 hm2 hcl2 hclD hmdlt hWa hWb)

/-! #### §31e-iv ★★★★★★ **`gOnePrime` — THE COLUMN, WELDED** -/

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **`gOnePrime`'s COLUMN HOLDS** — `toffoli`, `t`, `clifford`, `rot`, `meas`, on the
    ELABORATED call, at ABSTRACT widths, against a REAL `Tanf` AND a REAL `Tbar`, over SIX welded
    callees.

⚠⚠ **THE TWO ARRAY READS ARE THE JOINT.**  The circuit reads `Pm1[i]` and `Pmod[i]` out of `aenv`;
the `resource` line reads `pAt(i)`.  `hpm1`/`hpmod` below are exactly `spec gOnePrime`'s `requires`
conjuncts 5 and 4, and they are the ONLY thing that makes the two sides the same number.  Drop
them and this theorem is unprovable — not harder, unprovable.

★ FAITHFULNESS: `clifford`, `t` and `meas` are INTERNAL CONSISTENCY only.  Gidney 2025 publishes
Toffolis and qubits, and no Clifford, T or measurement column exists in the paper. -/
theorem gOnePrime_R_count_parsed_holds
    (dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
     psv o1v o3av o3bv o3cv o4v cbv : Nat) (tanf tbar : Nat → Nat)
    (env : VarEnv) (off : Nat) (aenv : ArrEnv) (mm : MapExpr) (hm : mm.isId = true)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hW1 : (GExpr.var "W1").eval env aenv = W1v)
    (hw1 : (GExpr.var "w1").eval env aenv = w1v)
    (hmv : (GExpr.var "m").eval env aenv = mv)
    (hDv : (GExpr.var "D").eval env aenv = Dv)
    (hcl : (GExpr.var "cl").eval env aenv = clv)
    (hw3 : (GExpr.var "w3").eval env aenv = w3v)
    (hWA : (GExpr.var "W3a").eval env aenv = W3av)
    (hWB : (GExpr.var "W3b").eval env aenv = W3bv)
    (hell : (GExpr.var "ell").eval env aenv = eLv + 1)
    (hw4 : (GExpr.var "w4").eval env aenv = w4v)
    (hW4 : (GExpr.var "W4").eval env aenv = W4v)
    (hfv : (GExpr.var "f").eval env aenv = eFv + 1)
    (htr : (GExpr.var "trunc").eval env aenv = trv)
    (hps : (GExpr.var "primeStride").eval env aenv = psv)
    (ho1 : (GExpr.var "offL1").eval env aenv = o1v)
    (ho3b : (GExpr.var "offL3b").eval env aenv = o3bv)
    (ho3c : (GExpr.var "offL3c").eval env aenv = o3cv)
    (ho4 : (GExpr.var "offL4").eval env aenv = o4v)
    (hpm1 : (GExpr.idx "Pm1" (.lit iv)).eval env aenv = pAtN iv - 1)
    (hpmod : (GExpr.idx "Pmod" (.lit iv)).eval env aenv = pAtN iv)
    (hw1p : 1 ≤ w1v) (hD2 : 2 ≤ Dv) (hcl2 : 2 ≤ clv) (hw3p : 1 ≤ w3v) (hw4p : 2 ≤ w4v)
    (hm2 : W1v * w1v < mv + w1v) (hclD : clv ≤ Dv) (hmdlt : pAtN iv - 1 < 2 ^ clv)
    (hWa : 2 ≤ W3av) (hWb : 1 ≤ W3bv) :
    SpecCost env aenv
      (elabAt gGadgets aenv (off + 53) env
        (Circ.call "gOnePrime" [.lit iv, .lit cbv] mm))
      gOnePrimeReq gDefs 64
      (gCtxOP dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
         psv o1v o3av o3bv o3cv o4v tanf tbar) :=
  Meaning.SpecCost.intro
    (gOnePrime_elab_cost env env off (.lit iv) (.lit cbv) mm hm
      W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      (pAtN iv - 1) (pAtN iv) (iv * psv + o1v) (iv * psv + o3cv) (iv * psv + o3bv)
      (iv * psv + o4v) tanf tbar hanf hbar hW1 hw1 hmv hDv hcl hw3 hWA hWB hell hw4 hW4 hfv htr
      hpm1 hpmod
      (by rw [show (GExpr.add (GExpr.mul (GExpr.lit iv) (GExpr.var "primeStride"))
                  (GExpr.var "offL1")).eval env aenv
                = iv * (GExpr.var "primeStride").eval env aenv
                    + (GExpr.var "offL1").eval env aenv from rfl, hps, ho1])
      (by rw [show (GExpr.add (GExpr.mul (GExpr.lit iv) (GExpr.var "primeStride"))
                  (GExpr.var "offL3c")).eval env aenv
                = iv * (GExpr.var "primeStride").eval env aenv
                    + (GExpr.var "offL3c").eval env aenv from rfl, hps, ho3c])
      (by rw [show (GExpr.add (GExpr.mul (GExpr.lit iv) (GExpr.var "primeStride"))
                  (GExpr.var "offL3b")).eval env aenv
                = iv * (GExpr.var "primeStride").eval env aenv
                    + (GExpr.var "offL3b").eval env aenv from rfl, hps, ho3b])
      (by rw [show (GExpr.add (GExpr.mul (GExpr.lit iv) (GExpr.var "primeStride"))
                  (GExpr.var "offL4")).eval env aenv
                = iv * (GExpr.var "primeStride").eval env aenv
                    + (GExpr.var "offL4").eval env aenv from rfl, hps, ho4])
      hw1p hD2 hcl2 hw3p hw4p)
    (gOnePrime_R_count_parsed dim iv W1v w1v mv Dv clv w3v W3av W3bv eLv w4v W4v eFv trv
      psv o1v o3av o3bv o3cv o4v tanf tbar hD2 hm2 hcl2 hclD hmdlt hWa hWb)

/-! #### §31e-v ⚠⚠ THE CONTROLS, AND THE ONE THAT COULD NOT COME FROM THE PRE-FLIGHT -/

/-- ★ THE WITNESS ENVIRONMENT, NAMED ONCE.  `primeStride` and the four `off…` are given DISTINCT
    values on purpose: three of them index `Tanf`/`Tbar` cubes in `cliffOnePrime`, and equal
    offsets would make three different table windows coincide. -/
def gOPEnv : VarEnv :=
  [ ("W1", 1), ("w1", 2), ("m", 2), ("D", 17), ("cl", 16)
  , ("w3", 2), ("W3a", 8), ("W3b", 8), ("ell", 16), ("w4", 2), ("W4", 1), ("f", 2)
  , ("trunc", 4), ("primeStride", 8192)
  , ("offL1", 0), ("offL3a", 1024), ("offL3b", 2048), ("offL3c", 3072), ("offL4", 4096) ]

/-- ⚠ FOUR ARRAY CHANNELS, NOT TWO.  `Tanf`/`Tbar` are the tables; `Pmod`/`Pm1` are the RNS prime
    and its predecessor, and they carry `pAt(0) = 35597` — a FIVE-DIGIT value that
    `ProbeSpecPreflight.arrFn` (`fun j => (7j + 3 + 5k) % 8`, range `[0,8)`) cannot produce.  That
    is the whole reason the pre-flight discards this block at every one of its 12000 points. -/
def gOPArr : ArrEnv :=
  [ ("Tanf", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (7 * j + 8) % 8)
  , ("Pmod", fun _ => 35597), ("Pm1", fun _ => 35596) ]

/-- ⚠⚠⚠ **ANTI-VACUITY, AT A POINT WHERE `spec gOnePrime`'s `requires` IS TRUE — AND THE POINT
    COULD NOT BE FOUND BY THE PRE-FLIGHT.**

`ProbeSpecPreflight --only gOnePrime` reports `12000 tried / 12000 DISCARDED`, refused most often
by `pAt(i)−1 < 2^cl` (7810×), `pAt(i) ≤ 2^ell` (2910×) and **`Pmod[i] = pAt(i)` (1280×)**.  The
third is not a search-budget problem: `arrFn` produces values in `[0,8)` and `pAt(i)` is one of six
five-digit primes.  So this witness was built by hand and CHECKED by
`scripts/ProbeG25OnePrimeAdmissible.py`, which evaluates every conjunct at

    i = 0   D = 17   cl = 16   ell = 16   w3 = 2   W3a = 8   W3b = 8
    w1 = 2  W1 = 1   m = 2     w4 = 2     W4 = 1   f = 2
    expBase 0  dlogBase 2  accBase 59  resBase 71  helpBase 125  addrBase 179
    ppBase 187  top 203  cb 0  recBase 13622  recTop 13672  dim 13672

and reports **24 of 24 conjuncts TRUE — VERDICT ADMISSIBLE**, with BOTH `∀`-conjuncts run over
their full `(pAt(0)−1)·2^(D−cl) = 71192` points, not a window.

★ **`spec gOnePrime` HAS NO BINDER PREFIX** — no `∀ y < 2^W .`, no `∀ u < 2 .`; the block opens
straight into `requires`.  That is checked here and not assumed, because a peer lost a column to a
witness that met every conjunct under the WRONG prefix.

⚠ **`D = 17 > cl = 16` AND `W3a = 8 > 2` ARE THE POINT, NOT ROUNDING.**  At `D = cl` the `gLoop2`
and `gUnloop2` columns run `for u < D − cl = 0` — ZERO trips — and two of the six callees would be
exercised by nothing.  At `W3a = 2` the `gLoop3` and `gUnloop3` round loops are both empty and two
more would be.  Every conjunct would still hold and the witness would test a third of the gadget.

⚠⚠ **AND THE CHECKER WAS VERIFIED BEFORE ITS GREEN WAS BELIEVED.**  `--controls` runs four
perturbed transcriptions; all four go RED.  One of them (`pyLoop2 := identity`) is SILENT at a
4000-point window and fires only at `x0 = 65536 = 2^(W3a·w3)` — a control window shorter than the
property's own modulus proves nothing. -/
theorem gOnePrime_column_is_satisfiable :
    SpecCost gOPEnv gOPArr
      (elabAt gGadgets gOPArr (0 + 53) gOPEnv
        (Circ.call "gOnePrime" [.lit 0, .lit 0] MapExpr.idM))
      gOnePrimeReq gDefs 64
      (gCtxOP 13672 0 1 2 2 17 16 2 8 8 15 2 1 1 4 8192 0 1024 2048 3072 4096
        (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)) :=
  gOnePrime_R_count_parsed_holds 13672 0 1 2 2 17 16 2 8 8 15 2 1 1 4
    8192 0 1024 2048 3072 4096 0
    (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8) gOPEnv 0 gOPArr MapExpr.idM rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by rfl) (by rfl)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [pAtN]) (by norm_num) (by norm_num)

/-- ⚠⚠ **THE ELABORATED CALL IS THE ONLY THING THAT PRICES.**  `Circ.cost?` is `none` on a
    surviving `.call`, so the `∃` in `SpecCost` is load-bearing: a `∀`-shaped wrapper would be
    satisfied by a program that REFUSES TO PRICE.  Checked on this column's own subject term. -/
theorem gOnePrime_unelaborated_call_refuses_to_price (env : VarEnv) (aenv : ArrEnv) :
    Circ.cost? env aenv (Circ.call "gOnePrime" [.lit 0, .lit 0] MapExpr.idM) = none :=
  rfl

set_option maxHeartbeats 8000000 in
/-- ★★★ **THE WITNESS PRICES SOMETHING, AND HERE IS WHAT.**  Measured off this ledger at the
    admissible point, then written down — never the other way round.

⚠ `t = 7 · toff` is not decoration here: `64211 = 7 · 9173` is the arithmetic identity
`onePrimeCost_t_eq` proves symbolically, checked once numerically so that a ledger whose `t` key
had drifted on ONE of the six callees would fail here even though the symbolic proof still went
through on the other five. -/
theorem gOnePrime_witness_cost :
    (onePrimeCost 1 2 2 17 16 2 8 8 15 2 1 1 4 35596 35597 0 3072 2048 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).toff = 9173
  ∧ (onePrimeCost 1 2 2 17 16 2 8 8 15 2 1 1 4 35596 35597 0 3072 2048 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).t = 64211
  ∧ (onePrimeCost 1 2 2 17 16 2 8 8 15 2 1 1 4 35596 35597 0 3072 2048 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).meas = 13670
  ∧ (onePrimeCost 1 2 2 17 16 2 8 8 15 2 1 1 4 35596 35597 0 3072 2048 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).rot = 0
  ∧ (onePrimeCost 1 2 2 17 16 2 8 8 15 2 1 1 4 35596 35597 0 3072 2048 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).cliff = 182813 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [onePrimeCost, FormalRV.QParamSpec.Grover.cost_add_eq]
      decide

set_option maxHeartbeats 8000000 in
/-- ★★★★★★ **THE `c:` BAND THIS UNIT DECLARES IS ITS OWN `meas:` KEY, MINUS THE PERSISTENT
    FIXUP SLOTS — AND THE TWO WERE COMPUTED BY DIFFERENT PROGRAMS.**

`70_Gidney2025.prog`'s `gadget gOnePrime[…, c: cb + <six bands>]` is a twelve-line expression in
`W1 w1 D cl w3 W3a W3b ell w4 W4 f`.  `ProbeG25OnePrimeAdmissible.py` evaluates it by hand at the
witness and gets **13622**.  `onePrimeCost … .meas`, built here out of six `Finset.sum` ledgers,
gives **13670**.  The difference is **48 = (W3a − 2)·W3b**, which is EXACTLY the count of
`gLoop3`'s PERSISTENT fixup slots — the ones the artifact's own comment says live in the separate
`recBase` band and are therefore not in `cb`'s.

⚠ THIS IS THE CHECK THAT TIES THE RECORD DECLARATION TO THE PRICED COLUMN.  A record band wider or
narrower than the measurements it holds is a collision or a leak, and `specCostOK` cannot see it —
it reads `b.resource` and never `b.qWidth`/the `c:` line.  Two independent evaluators agreeing to
within a term whose value is named in the artifact is the strongest statement available here. -/
theorem gOnePrime_declared_band_is_meas_minus_persistent_fixups :
    (onePrimeCost 1 2 2 17 16 2 8 8 15 2 1 1 4 35596 35597 0 3072 2048 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).meas
      = 13622 + (8 - 2) * 8 := by
  simp only [onePrimeCost, FormalRV.QParamSpec.Grover.cost_add_eq]
  decide

set_option maxHeartbeats 8000000 in
/-- ⚠⚠⚠ **BOTH TABLE CHANNELS ARE LOAD-BEARING, SEPARATELY, AND THE TWO DEFICITS ARE DIFFERENT
    NUMBERS THAT ADD.**

Zeroing `Tanf` alone drops `clifford` by **5800**; zeroing `Tbar` alone drops it by **59673**;
zeroing both drops it by **65473 = 5800 + 59673**.  So the two channels enter ADDITIVELY, as they
must, and a column that read one table through the other's channel would not survive this check.

★ `59673 ≫ 5800` because the `Tbar` channel is the vent ledger, which this witness runs at
`(W3a − 2)·2·W3b = 96` `gUnloop3Step` bodies plus `(W3a − 2)·W3b = 48` `gLoop3` inner cubes, while
`Tanf` is read only by the `lookupPP` cascades.  `gadget-slot-base-is-added-twice`'s sibling
failure — a column that is TRUE and BLIND because its context carries one table and
`Ctx.lookupArr` returns `fun _ => 0` for the missing one — is exactly what these four numbers
exclude. -/
theorem gOnePrime_column_is_not_table_blind :
    (onePrimeCost 1 2 2 17 16 2 8 8 15 2 1 1 4 35596 35597 0 3072 2048 4096
       (fun j => (7 * j + 3) % 8) (fun j => (7 * j + 8) % 8)).cliff = 182813
  ∧ (onePrimeCost 1 2 2 17 16 2 8 8 15 2 1 1 4 35596 35597 0 3072 2048 4096
       (fun _ => 0) (fun j => (7 * j + 8) % 8)).cliff = 177013
  ∧ (onePrimeCost 1 2 2 17 16 2 8 8 15 2 1 1 4 35596 35597 0 3072 2048 4096
       (fun j => (7 * j + 3) % 8) (fun _ => 0)).cliff = 123140
  ∧ (onePrimeCost 1 2 2 17 16 2 8 8 15 2 1 1 4 35596 35597 0 3072 2048 4096
       (fun _ => 0) (fun _ => 0)).cliff = 117340 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [onePrimeCost, FormalRV.QParamSpec.Grover.cost_add_eq]
      decide

end FormalRV.Audit.Gidney2025.ResourceProof
