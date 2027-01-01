(* `defer-fixups` (.qppm -> .qppm, optional, with --point): an in-place phase fix-up of a measured uncomputation is
   deferred into a later phaseup grid that has a cell on the same two wires (G25 F14: "a pass deferring each fix-up
   into a later phaseup; the adder's contract exports the pending correction, applied once").

     measure Z q[t] -> c[s]
     when c[s]: CZ(q[a], q[b])              -- three quarter-turn merges (Fused_two_qubit.match_fused)
     ...                                    -- nothing here has an X factor on q[a] or q[b]
     grid: for mL: for mH: parity r <- ...; when r: CZ(q[row + mL], q[col + mH])
       becomes
     measure Z q[t] -> c[s]
     ...
     grid, with cell (a - row, b - col) also reading c[s]

   CZ is diagonal: it commutes with everything that has no X factor on its wires, and CZ^x CZ^y = CZ^(x xor y), so
   the grid's cell applies it with its own table (Phase_grid.widen).  A fix-up whose wires are no cell of a later
   grid, or that a CNOT or an X read reaches first, has no table that absorbs it and stays in place, logged.  The
   wires and the cell are read at --point (an interval check, as `pending-release` reads its windows); a wire that
   has no value there is no rewrite.  Within a gadget body, at its top level.  Test: compiler/test/qppm_to_qec/phase_tables.ml. *)
open Gexpr
open Qppm_ast

let enabled () = !(Optional_passes.defer_fixups.cell)

type report = { mutable deferred : int; mutable kept : (string * string) list }

let exact env e = match Pending_release.range env e with lo, Some hi when lo = hi -> Some lo | _ -> None

(* An in-place fix-up: a Z read of q[t] and its guarded CZ, as the adder writes it: maybe conjugated by X on one of
   its wires (X_w CZ(a, b) X_w = CZ(a, b) Z on the other wire) and followed by the read wire's reset (X on q[t]).
   What stays under the guard: the Pauli frames, which cost nothing. *)
let fixup = function
  | MeasP ([ { reg = Q; kind = Z; qubit = t; _ } ], site) :: Cond (guard, body) :: rest
    when guard.creg = site.creg && Phase_grid.same_expr guard.cidx site.cidx -> (
      let x_on = function FrameP [ { reg = Q; kind = X; qubit; _ } ] -> Some qubit | _ -> None in
      let items = Phase_grid.list_of body in
      let items, reset =
        match List.rev items with
        | last :: front when match x_on last with Some q -> Phase_grid.same_expr q t | None -> false ->
            (List.rev front, [ last ])
        | _ -> (items, [])
      in
      let core, conj =
        match items with
        | first :: more -> (
            match (x_on first, List.rev more) with
            | Some w, last :: mid
              when match x_on last with Some w' -> Phase_grid.same_expr w w' | None -> false ->
                (List.rev mid, Some w)
            | _ -> (items, None))
        | [] -> (items, None)
      in
      match Fused_two_qubit.match_fused core with
      | Some (Fused_two_qubit.FusedCZ, a, b) when a.reg = Q && b.reg = Q ->
          let other =
            match conj with
            | None -> Some []
            | Some w when Phase_grid.same_expr w b.qubit ->
                Some [ FrameP [ { a with kind = Z; sel = None } ] ]
            | Some w when Phase_grid.same_expr w a.qubit ->
                Some [ FrameP [ { b with kind = Z; sel = None } ] ]
            | Some _ -> None
          in
          Option.map
            (fun pauli -> (site, a.qubit, b.qubit, Cond (guard, seq_all (pauli @ reset)), rest))
            other
      | _ -> None)
  | _ -> None

let apply ~(point : (string * int) list) (f : qppm_file) : qppm_file * report =
  let rep = { deferred = 0; kept = [] } in
  let frame = Pending_release.frame_values f point in
  let rewrite (g : gadget) =
    let env = List.map (fun (n, v) -> (n, (v, Some v))) (frame g) in
    let keep why = rep.kept <- (g.gname, why) :: rep.kept in
    let rec go before = function
      | [] -> List.rev before
      | (MeasP _ as read) :: (Cond _ as cnd) :: rest as here -> (
          match fixup here with
          | None -> go (read :: before) (cnd :: rest)
          | Some (site, qa, qb, residue, rest) -> (
              match (exact env qa, exact env qb) with
              | Some va, Some vb -> (
                  let x_free x =
                    try
                      Pending_release.no_x_on f 16 env (va, va + 1) (Lit 0) x;
                      Pending_release.no_x_on f 16 env (vb, vb + 1) (Lit 0) x;
                      true
                    with Pending_release.Not_proved -> false
                  in
                  let rec find between = function
                    | [] ->
                        keep "no later phaseup grid with a cell on its wires";
                        None
                    | x :: more -> (
                        match Phase_grid.of_ast x with
                        | Some grid -> (
                            let at e w =
                              Option.bind
                                (exact env (Stream_accesses.subst_g [ (w, Lit 0) ] e))
                                (fun base -> Some base)
                            in
                            match
                              ( at grid.a.qubit grid.row,
                                at grid.b.qubit grid.col,
                                exact env grid.row_lo,
                                exact env grid.row_hi,
                                exact env grid.col_lo,
                                exact env grid.col_hi )
                            with
                            | Some ra, Some cb, Some rlo, Some rhi, Some clo, Some chi -> (
                                let cell u v =
                                  u - ra >= rlo && u - ra < rhi && v - cb >= clo && v - cb < chi
                                in
                                let pick =
                                  if cell va vb then Some (va - ra, vb - cb)
                                  else if cell vb va then Some (vb - ra, va - cb)
                                  else None
                                in
                                match pick with
                                | Some (r0, c0) -> (
                                    let is v w =
                                      IfLt (Var v, Lit w, Lit 0, IfLt (Lit w, Var v, Lit 0, Lit 1))
                                    in
                                    let mask = PNonzero (Mul (is grid.row r0, is grid.col c0)) in
                                    match
                                      Phase_grid.widen grid ~binder:"rv_fixup" ~count:(Lit 1) ~source:site
                                        ~mask
                                    with
                                    | Some wide -> Some (List.rev between, Phase_grid.to_ast wide, more)
                                    | None ->
                                        keep "the grid's family is in another register";
                                        None)
                                | None ->
                                    if x_free x then find (x :: between) more
                                    else (
                                      keep "a grid on its wires has no cell for them";
                                      None))
                            | _ ->
                                if x_free x then find (x :: between) more
                                else (
                                  keep "a grid with no value at --point";
                                  None))
                        | None ->
                            if x_free x then find (x :: between) more
                            else (
                              keep "an operation with an X factor on its wires comes first";
                              None))
                  in
                  match find [] rest with
                  | Some (between, grid, tail) ->
                      rep.deferred <- rep.deferred + 1;
                      go (List.rev_append ((read :: residue :: between) @ [ grid ]) before) tail
                  | None -> go (cnd :: read :: before) rest)
              | _ ->
                  keep "its wires have no value at --point";
                  go (cnd :: read :: before) rest))
      | x :: rest -> go (x :: before) rest
    in
    { g with gbody = seq_all (go [] (Phase_grid.list_of g.gbody)) }
  in
  ({ f with gadgets = List.map rewrite f.gadgets }, rep)
