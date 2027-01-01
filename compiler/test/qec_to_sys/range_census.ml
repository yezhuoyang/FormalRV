(* `Work_census.listing_census` on the loops `call-ranges` prints: consecutive ranges of one
   loop, meeting at bounds min(H, literal), are counted as the loop (`range_pair`), whichever way
   the sequence nests, so that the listing's count has the form of the demand's one sum.

   Controls, each left as the sum of its parts: ranges that do not meet, ranges that meet at a
   bound of another form, ranges whose bodies do different work, different indices.  For each,
   the count is still right at every sampled valuation (the rule only changes the form). *)
open Formalrv_compile
open Gexpr
module S = Sys_ast

let check label ok = if not ok then failwith ("range census: " ^ label)
let n = Var "n"
let clip b = fold (Sub (n, Sub (n, Lit b))) (* min n b *)
let call g = S.Call (g, [ Var "p" ], Lit 0)
let range ?(v = "p") ?(body = call "g") lo hi = S.ForRange (v, lo, hi, Lit 0, body)
let census p = Work_census.listing_census ~invented:(fun _ _ -> false) p
let count key p = Option.value ~default:(Lit 0) (List.assoc_opt key (census p))

(* equal at every sampled valuation, both ways *)
let same_number (a : idx) (b : idx) =
  Sysc_prove.sample_violation a b = None && Sysc_prove.sample_violation b a = None

let () =
  let r1 = range (Lit 0) (clip 3) and r2 = range (clip 3) (clip 7) and r3 = range (clip 7) n in
  let whole = range (Lit 0) n in
  let want = count "call:g" whole in
  check "the one loop counts n calls" (Sysc_prove.equal want n);
  (* the three ranges, nested to the right and to the left *)
  List.iter
    (fun (label, p) -> check (label ^ ": counted as the loop") (count "call:g" p = want))
    [
      ("right-nested", S.Seq (r1, S.Seq (r2, r3)));
      ("left-nested", S.Seq (S.Seq (r1, r2), r3));
      ("with a statement after", S.Seq (r1, S.Seq (r2, S.Seq (r3, S.Skip))));
    ];
  (* statements around the ranges keep their own counts *)
  let around = S.Seq (call "h", S.Seq (r1, S.Seq (r2, S.Seq (r3, call "h")))) in
  check "statements around the ranges are counted beside the loop"
    (count "call:g" around = want && Sysc_prove.equal (count "call:h" around) (Lit 2));
  (* controls: not merged, and still the right number *)
  let unmerged label p =
    check (label ^ ": left as the sum of its parts") (count "call:g" p <> want);
    check
      (label ^ ": the count is what the statements run")
      (same_number (count "call:g" p)
         (match label with "a gap" -> fold (Add (Sub (clip 3, Lit 0), Sub (n, clip 7))) | _ -> n))
  in
  unmerged "a gap" (S.Seq (r1, r3));
  unmerged "a meeting bound of another form"
    (S.Seq (range (Lit 0) (Sub (n, Sub (n, Var "m"))), range (Sub (n, Sub (n, Var "m"))) n));
  let other = S.Seq (r1, S.Seq (range ~body:(call "h") (clip 3) (clip 7), r3)) in
  check "ranges that do different work are not one loop"
    (count "call:g" other <> want && same_number (count "call:h" other) (fold (Sub (clip 7, clip 3))));
  let renamed =
    S.Seq (r1, S.Seq (range ~v:"q" ~body:(S.Call ("g", [ Var "q" ], Lit 0)) (clip 3) (clip 7), r3))
  in
  check "ranges over different indices are left alone, and count n all the same"
    (count "call:g" renamed <> want && same_number (count "call:g" renamed) n);
  print_endline
    "ok   range census: consecutive ranges meeting at min(H, literal) are counted as the loop, either \
     nesting; four controls keep the sum of their parts"
