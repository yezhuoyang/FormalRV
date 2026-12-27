/-!
# Delimiter handling for the QEC and system surface readers

This module gives the delimiter handling shared by the QEC and system surface readers. Index expressions
contain nested table brackets and the comma in `tablemax(table, bound)`, so `splitTop` splits only at
bracket depth zero (keeping the half-open range spelling `[lo, hi)`), and `bracketPrefix` reads the first
complete square-bracket group together with the unconsumed suffix.
-/

namespace FormalRV.QParamQEC.DelimitedText

/-- Split only at depth zero. Both bracket kinds contribute to the depth so the QEC
half-open range spelling `[lo, hi)` remains supported. Expression readers check syntax. -/
def splitTop (sep : Char) (s : String) : List String :=
  let st := s.toList.foldl
    (fun (acc : List String × String × Nat) c =>
      let out := acc.1
      let cur := acc.2.1
      let d := acc.2.2
      if c == '[' || c == '(' then (out, cur.push c, d + 1)
      else if c == ']' || c == ')' then (out, cur.push c, d - 1)
      else if c == sep && d == 0 then (out ++ [cur], "", d)
      else (out, cur.push c, d))
    ([], "", 0)
  (st.1 ++ [st.2.1]).map (·.trimAscii.copy)

/-- Read the first complete square-bracket group, retaining the unconsumed suffix.
Nested table reads belong to the group, rather than ending a resource header. -/
def bracketPrefix (s : String) : Option (String × String) :=
  let rec close : List Char → Nat → List Char → Option (String × String)
    | [], _, _ => none
    | c :: rest, depth, acc =>
        if c == '[' then close rest (depth + 1) (c :: acc)
        else if c == ']' then
          if depth == 0 then some (String.ofList acc.reverse, String.ofList rest)
          else close rest (depth - 1) (c :: acc)
        else close rest depth (c :: acc)
  match s.toList with
  | '[' :: rest => close rest 0 []
  | _ => none

end FormalRV.QParamQEC.DelimitedText
