(* S-ACCX routing pairs in an emitted `.qec`, put in the shape the staged `.sysprog` compiler takes.
   Both `.qppm -> .qec` lowerings apply it: R1 (`Rules1`) to every lowered unit, the pass chain
   (`Lower_passes.compile_prepared`) to every gadget and the program body.  It lives here
   so that the two share one copy. *)

open Qec_ast

(* S-ACCX routing pairs in the emitted `.qec`: `when s { readouts; frames }` followed by
   `when ¬s { readouts of the same ports; frames }` becomes per-readout complementary pairs, then each
   positive frame under `when s`, then each negative frame under `when ¬s` (the `.qec` passes
   expand negated frames themselves).  Each branch keeps its own order and the branches are exclusive, so
   the channel is the same; it is the shape R1's own |AutoCCZ> lowering emits and the staged
   `.sysprog` complementary-readout rule takes.  A program with no such pair is returned unchanged. *)
let split_qec_pairs (p : prog) : prog =
  let rec flat = function Seq (a, b) -> flat a @ flat b | Skip -> [] | x -> [ x ] in
  let rec reads acc = function
    | Stmt (MeasLogical (f, bd)) :: Stmt (Decode (r, Some (rg, bd'))) :: rest when bd = bd' ->
        reads ((f, [ Stmt (MeasLogical (f, bd)); Stmt (Decode (r, Some (rg, bd'))) ]) :: acc) rest
    | rest -> (List.rev acc, rest)
  in
  let frame = function Stmt (CondFrame _) -> true | _ -> false in
  let same_port (a : lfactor) (b : lfactor) = { a with lkind = b.lkind } = b in
  let split s s' b1 b2 =
    let r1, f1 = reads [] (flat b1) and r2, f2 = reads [] (flat b2) in
    if
      r1 <> []
      && List.length r1 = List.length r2
      && (List.length r1 > 1 || f1 <> [] || f2 <> [])
      && List.for_all2 (fun (a, _) (b, _) -> same_port a b) r1 r2
      && List.for_all frame f1 && List.for_all frame f2
    then
      Some
        (List.concat
           (List.map2 (fun (_, x) (_, y) -> [ Guard ([ s ], seq_all x); Guard ([ s' ], seq_all y) ]) r1 r2)
        @ List.map (fun f -> Guard ([ s ], f)) f1
        @ List.map (fun f -> Guard ([ s' ], f)) f2)
    else None
  in
  let changed = ref false in
  let rec go = function
    | (Guard ([ s ], b1) as g1) :: (Guard ([ s' ], b2) as g2) :: rest when s' = negate s -> (
        match split s s' b1 b2 with
        | Some items ->
            changed := true;
            items @ go rest
        | None -> descend g1 :: go (g2 :: rest))
    | x :: rest -> descend x :: go rest
    | [] -> []
  and descend = function
    | Guard (sl, b) -> Guard (sl, seq_all (go (flat b)))
    | ForRange (v, lo, hi, b) -> ForRange (v, lo, hi, seq_all (go (flat b)))
    | x -> x
  in
  let q = seq_all (go (flat p)) in
  if !changed then q else p
