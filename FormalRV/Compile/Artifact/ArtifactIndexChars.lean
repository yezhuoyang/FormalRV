import FormalRV.Compile.Artifact.ArtifactSurface

/-!
# Character-list index printer

This module gives a proved character-list implementation `fmt` of the existing index printer, so
artifact checking can avoid intermediate UTF-8 strings without changing any printed parameter
expression. `correct` shows `(IdxExpr.fmt prec e).toList = fmt prec e`, and `index_correct` /
`pretty_correct` transfer it to the artifact surface's `index` printer.
-/

namespace FormalRV.Compile.ArtifactIndexChars
open FormalRV.QEC.Parametric

def wrap (b : Bool) (cs : List Char) : List Char :=
  if b then "(".toList ++ cs ++ ")".toList else cs

theorem wrap_correct (b : Bool) (s : String) :
    (IdxExpr.wrapP b s).toList = wrap b s.toList := by
  cases b <;> simp [IdxExpr.wrapP, wrap, String.toList_append]

def fmt (prec : Nat) : IdxExpr → List Char
  | .lit n => (toString n).toList
  | .var s => s.toList
  | .add a b => wrap (prec > 10) (fmt 10 a ++ " + ".toList ++ fmt 11 b)
  | .sub a b => wrap (prec > 10) (fmt 10 a ++ " - ".toList ++ fmt 11 b)
  | .mul a b => wrap (prec > 20) (fmt 20 a ++ "*".toList ++ fmt 21 b)
  | .pow a b => wrap (prec > 30) (fmt 31 a ++ "^".toList ++ fmt 31 b)
  | .arr nm i => nm.toList ++ "[".toList ++ fmt 0 i ++ "]".toList
  | .tableMax nm bound => "tablemax(".toList ++ nm.toList ++ ", ".toList ++
      fmt 0 bound ++ ")".toList
  | .div a b => wrap (prec > 20) (fmt 20 a ++ "/".toList ++ fmt 21 b)
  | .mod a b => wrap (prec > 20) (fmt 20 a ++ "%".toList ++ fmt 21 b)
  -- the one carrier's two other constructors, spelled as `IdxExpr.fmt` spells them
  | .ifLt x y a b =>
      "(if ".toList ++ fmt 0 x ++ " < ".toList ++ fmt 0 y ++ " then ".toList ++ fmt 0 a ++
        " else ".toList ++ fmt 0 b ++ ")".toList
  | .recBand lo hi st =>
      "c[".toList ++ fmt 0 lo ++ ", ".toList ++ fmt 0 hi ++ " : ".toList ++ fmt 0 st ++ ")".toList

theorem correct (prec : Nat) (e : IdxExpr) : (IdxExpr.fmt prec e).toList = fmt prec e := by
  induction e generalizing prec <;>
    simp_all only [IdxExpr.fmt, fmt, wrap_correct, String.toList_append]

theorem pretty_correct (e : IdxExpr) : e.pretty.toList = fmt 0 e := correct 0 e

theorem index_correct (e : IdxExpr) :
    (ArtifactSurface.index e).toList =
      fmt 0 (IndexNormalization.normalize (ArtifactSurface.foldIndex e)) :=
  correct 0 _

#verify_clean wrap_correct
#verify_clean correct
#verify_clean pretty_correct
#verify_clean index_correct
end FormalRV.Compile.ArtifactIndexChars
