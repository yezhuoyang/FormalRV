(* The gates of a run of a `.prog` file that the compiler's reader has read, one after another.  A record slot that
   a program writes as `c[k]` is slot `k` here. *)
open Formalrv_compile
open Gexpr
open Prog
open Prog_model

let holds env = function
  | PIsZero e -> eval_e env e = 0
  | PNonzero e -> eval_e env e <> 0
  | PTestBit (a, i) -> (eval_e env a lsr eval_e env i) land 1 = 1

let unroll (file : prog_file) (params : env) : guarded list =
  let within width i = if i >= 0 && i < width then i else raise (Invalid "a wire outside its register") in
  let rec run env wire guards controls circuit =
    let go = run env wire guards controls in
    let at e = wire (eval_e env e) in
    let gate gate angle wires =
      if not (distinct (controls @ wires)) then raise (Invalid "two equal wires");
      [ { guards; step = Unitary { gate; angle; dagger = false; controls; wires } } ]
    in
    let trips v values body =
      List.concat_map (fun k -> run ((v, k) :: env) wire guards controls body) values
    in
    let range lo hi = List.init (max 0 (eval_e env hi - eval_e env lo)) (fun k -> eval_e env lo + k) in
    match circuit with
    | CSkip -> []
    | CX_ t -> gate X 0 [ at t ]
    | CCXg (a, t) -> gate CX 0 [ at a; at t ]
    | CCCX (a, b, t) -> gate CCX 0 [ at a; at b; at t ]
    | CH t -> gate H 0 [ at t ]
    | CRz (t, k) -> gate (Rz (lit 0)) (eval_e env k) [ at t ]
    | CSeq (a, b) ->
        let a = go a in
        a @ go b
    | CIte (p, a, b) -> go (if holds env p then a else b)
    | CForRange (v, lo, hi, b) | CForRangeH (v, lo, hi, b) -> trips v (range lo hi) b
    | CForRangeDown (v, hi, b) -> trips v (List.rev (range (Lit 0) hi)) b
    | CCtrl (q, b) -> run env wire guards (at q :: controls) b
    | CEmbed (o, b) -> run env (fun i -> wire (eval_e env o + i)) guards controls b
    | CMeasure (q, slot) ->
        if guards <> [] || controls <> [] then raise (Invalid "a measurement under a condition");
        [ { guards; step = Read { wire = at q; slot = eval_e env slot } } ]
    | CCif (slot, b) -> run env wire ([ eval_e env slot ] :: guards) controls b
    | CCifPar (v, count, slot, p, b) ->
        let chosen =
          List.filter_map
            (fun k ->
              let env = (v, k) :: env in
              if holds env p then Some (eval_e env slot) else None)
            (range (Lit 0) count)
        in
        run env wire (chosen :: guards) controls b
    | CCall (name, arguments, map) ->
        let g = List.find (fun (g : gadget_decl) -> g.dname = callee_of name) file.fgadgets in
        let env' = List.combine g.dparams (List.map (eval_e env) arguments) @ ((rec_base_var, 0) :: params) in
        let width = eval_e env' g.dwidth in
        let place i =
          match map with
          | MGen e -> eval_e ((idx_var, i) :: env) e
          | MTable entries -> eval_e env (List.nth entries i)
        in
        let steps = run env' (fun i -> wire (place (within width i))) guards controls g.dbody in
        if not (is_reversed name) then steps
        else
          List.rev_map
            (fun s ->
              match s.step with
              | Read _ -> raise (Invalid "the inverse of a measurement")
              | Unitary u -> { s with step = Unitary { u with dagger = not u.dagger } })
            steps
  in
  let main = List.hd file.fprograms in
  run ((rec_base_var, 0) :: params) (within (eval_e params main.pqubits)) [] [] main.pbody
