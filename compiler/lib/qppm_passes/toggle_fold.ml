(* `toggle-fold` (.qppm -> .qppm, optional): a CNOT right before an X readout of its target folds into a
   Pauli frame.

     CX(c -> t); H t; M(Z_t) -> s; when s: body, frame X_t
       becomes
     H t; M(Z_t) -> s; when s: frame Z_c, body, frame X_t

   H t; M(Z_t) measures X_t, which commutes with CX(c -> t); with t in that X eigenstate, CX(c -> t) acts
   as Z_c^s on the rest and t stays a product.  The readout's own frame resets t as before, so nothing
   after the readout can tell.  This is the unary-iteration lookup's second toggle: the node's measured
   uncompute (GE21 F08, J26 F05, and every lookup written the same way).

   Both windows are recognised by the lowering's own matchers (`Fused_two_qubit.match_fused`,
   `Measurement_lowering.match_reset_read`), so what is folded is exactly what they would fuse.  Test:
   compiler/test/qppm_to_qec/toggle_fold_tests.ml. *)
open Qppm_ast

let enabled () = !(Optional_passes.toggle_fold.cell)

(* The first [k] items and the rest, when there are that many. *)
let rec split_at k l =
  if k = 0 then Some ([], l)
  else match l with [] -> None | x :: t -> Option.map (fun (a, b) -> (x :: a, b)) (split_at (k - 1) t)

let rec last_and_front = function
  | [] -> None
  | [ x ] -> Some ([], x)
  | x :: t -> Option.map (fun (front, l) -> (x :: front, l)) (last_and_front t)

(* The window at the head of [items]: the readout with the frame, and what follows. *)
let fold_head (items : ast list) : (ast list * ast list) option =
  Option.bind (split_at 17 items) (fun (cx, after) ->
      match Fused_two_qubit.match_fused cx with
      | Some (Fused_two_qubit.FusedCX, ctrl, targ) when ctrl.reg = Q && targ.reg = Q ->
          Option.bind (split_at 17 after) (fun (read, rest) ->
              match Measurement_lowering.match_reset_read read with
              | Some (q, _, _, _)
                when q.reg = Q
                     && Gexpr.normal_form q.qubit = Gexpr.normal_form targ.qubit
                     && Gexpr.normal_form ctrl.qubit <> Gexpr.normal_form targ.qubit ->
                  Option.bind (last_and_front read) (function
                    | front, Cond (s, body) ->
                        let frame = FrameP [ { ctrl with kind = Z; sel = None } ] in
                        Some (front @ [ Cond (s, App (frame, body)) ], rest)
                    | _ -> None)
              | _ -> None)
      | _ -> None)

let rec list_of = function App (a, b) -> list_of a @ list_of b | Nop -> [] | x -> [ x ]
let count = ref 0

let rec rewrite (p : ast) : ast = seq_all (block (list_of p))

and block (items : ast list) : ast list =
  match fold_head items with
  | Some (folded, rest) ->
      incr count;
      folded @ block rest
  | None -> ( match items with [] -> [] | x :: rest -> inner x :: block rest)

and inner = function
  | ForRange (v, a, b, p) -> ForRange (v, a, b, rewrite p)
  | ForRangeH (v, a, b, p) -> ForRangeH (v, a, b, rewrite p)
  | ForRangeDown (v, a, p) -> ForRangeDown (v, a, rewrite p)
  | Ite (g, a, b) -> Ite (g, rewrite a, rewrite b)
  | Cond (s, p) -> Cond (s, rewrite p)
  | Embed (e, p) -> Embed (e, rewrite p)
  | x -> x

(* The program with every window folded, and how many there were. *)
let apply (f : qppm_file) : qppm_file * int =
  count := 0;
  let gadgets = List.map (fun (g : gadget) -> { g with gbody = rewrite g.gbody }) f.gadgets in
  let prog_body = Option.map rewrite f.prog_body in
  ({ f with gadgets; prog_body }, !count)
