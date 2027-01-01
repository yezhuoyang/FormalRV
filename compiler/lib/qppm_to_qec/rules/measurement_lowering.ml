(* R1, Pauli-product measurements: the surgery protocol, the readout of a port, and the reset read. *)

open Gexpr
open Qppm_ast
open Qec_ast
open Lowering_context
open Record_exports
open Operand_lowering

(* R1.9: every nonempty Pauli-product measurement uses the nondestructive
   eight-instruction surgery protocol: allocate and prepare the helper in |+>,
   allocate the two checks per round, merge, extract the distinct parent checks,
   decode parent syndromes, decode merge outcomes, and split to the same operands.
   Singleton measurements use this protocol too, preserving other logical qubits
   in a multi-logical code block. All allocations are fresh virtual resources. *)

(** Check the pairwise-commuting Pauli-factor contract shared by measurement and rotation. Symbolic separation
    is retained as an explicit obligation. *)
let check_pauli_factors (operation : string) (p : pfactor list) : bool =
  if p = [] then refuse "a `%s` with no Pauli factor has no .qec image" operation;
  (* Distinct logical wires commute, even inside one multi-logical block.
     Different axes on an aliased wire violate this factorwise contract. Do not
     guess whether an unresolved symbolic alias gives a Hermitian generator. *)
  let commuting = ref true in
  let rec check_axes = function
    | [] -> ()
    | a :: rest ->
        List.iter
          (fun b ->
            if a.reg = b.reg && a.kind <> b.kind then begin
              let x = norm (fold (of_gexpr a.qubit)) in
              let y = norm (fold (of_gexpr b.qubit)) in
              let positive = function Lit n -> n > 0 | _ -> false in
              (* docs/design/SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md, addition A: an unselected
               factor and a record-selected one of another letter on one wire measure, for every record
               value, the XOR of their letters (X, or Y = X.Z^1 with sign +), which is Hermitian. *)
              if x = y && operation = "measurement" && a.sel = None <> (b.sel = None) then ()
              else if x = y then
                refuse
                  "mixed-axis Pauli factors alias at %s; the commuting-factor contract for a Hermitian Pauli \
                   %s is violated"
                  (pp x) operation
              else if not (positive (fold (Sub (x, y))) || positive (fold (Sub (y, x)))) then
                commuting := false
            end)
          rest;
        check_axes rest
  in
  check_axes p;
  !commuting

(* Under FORMALRV_DEAD_PORT_READ=1: a one-factor X or Z measurement of a
   prepared ancilla port is lowered as the destructive transversal readout of
   that block, and the port is marked consumed.  In ppmc's output every port is
   prepared once and read once, so this is its final use; any later reference is
   refused by `anc_lookup` instead of being misread.  The outcome distribution and
   the effect on every other qubit equal those of the nondestructive protocol.
   Only a port prepared in the same loop trip is read out: a port prepared before
   an enclosing loop is measured again by the next trip, which would read a
   consumed block. *)

(** Every source Pauli measurement, including Meas and singleton MeasP, is nondestructive. A destructive
    transversal physical readout is a separate QEC operation and is never substituted for these source
    measurements. *)
let dead_port_read = Optional_passes.dead_port_read.cell

(* A fused gadget's own block is read out transversally: `Optional_passes.own_block_read`. *)
let own_block_read (c : ctx) = Optional_passes.own_block_read ~layout:c.layout

(* The destructive readout of a port in X or Z into [dst], consuming the port, or None when the
   port's code has no positive uniform representative of that kind. *)
let port_readout (c : ctx) (f : pfactor) (dst : csite) : prog option =
  (* Under a layout too: a port is a `LogicalAncilla` block of [c.code] (`Lower_readout.enabled`). *)
  if f.reg <> Anc || (not (f.kind = X || f.kind = Z)) || snd (anc_lookup c (of_gexpr f.qubit)) <> c.depth then
    None
  else
    let pauli = if f.kind = X then Code.PX else Code.PZ in
    match Code.logical_row c.code pauli 0 with
    | Some row
      when (c.code.Code.k = 1 || !(Optional_passes.port_read_any_k.cell))
           && Code.uniform_kind row = Some pauli
           && not row.Code.negative ->
        let port = of_factor c f in
        let at = resource_cursors c in
        let width = List.length (Code.support row) in
        let bits = { lo = at.records; hi = fold (Add (at.records, Lit width)) } in
        set_resource_cursors c { at with records = bits.hi };
        bind_slot c dst (SelBits (CRec, bits, c.depth));
        c.anc_env <-
          UncertainPort (Some (norm (fold (of_gexpr f.qubit))), "consumed by a destructive readout")
          :: c.anc_env;
        (* A kept register's cell takes the outcome, as after every other write of it. *)
        Some
          (store_after dst
             (SelBits (CRec, bits, c.depth))
             (seq_all [ Stmt (MeasLogical (port, bits)); Stmt (Decode (Lit 1, Some (CRec, bits))) ]))
    | _ -> None

let dead_port_readout (c : ctx) (f : pfactor) (dst : csite) : prog option =
  if not !dead_port_read then None else port_readout c f dst

(* Under FORMALRV_RESET_READ=1, `reset`: ppmc's
     R(Z_q) R(X_q) R(Z_q); measure Z q -> c; when c: [body; frame X q]
   (three |Y+> quarter rotations, each a port, M(P Z_y), M(X_y) and two
   conditional P frames, all with the same sign) is H, a Z readout and a flip to
   |0>.  R(Z)R(X)R(Z) conjugates Z to X for either uniform sign, so c has the
   distribution of an X readout, and q ends in |0> on both outcomes.  Lowered as
   the destructive transversal X read of q bound to c, `reset Z[q]`, the decode,
   and `when c: body`; the body must not mention q. The Clifford-transported
   spelling `measure X q; when c: [body; Z q]; H q` (`reset-read-transported`) has the same instrument
   and reset, so it uses the same protocol and source-record store. *)
let reset_read_enabled = Optional_passes.reset_read.cell

(* `reset-read-linear`: the rule also tells two records apart by a nonzero constant difference of
   their index polynomials (`const_diff`), as `match_fused` does; without it only a folded difference
   that is a positive literal counts, and `m[6·i]` beside `m[6·i + 1]` is not told apart, so a
   canonical `.qppm`'s loop of H, readout and flip keeps its three |Y+> quarter rotations.
   Off by default: it changes R1's output wherever the rule then applies. *)
let reset_read_linear = Optional_passes.reset_read_linear.cell
let reset_read_count = ref 0

(* The Q-register wires a guard body names, or None for a node it cannot see
   through (then the rule is not applied). *)
let rec q_keys ?(record_ok = fun (_ : csite) -> true) (p : ast) : idx list option =
  let factors_ok pl = List.for_all (fun f -> Option.fold ~none:true ~some:record_ok f.sel) pl in
  match p with
  | Nop | PrepMagic _ -> Some []
  | App (a, b) -> (
      match (q_keys ~record_ok a, q_keys ~record_ok b) with Some x, Some y -> Some (x @ y) | _ -> None)
  | (Cond (s, b) | CondNot (s, b)) when record_ok s -> q_keys ~record_ok b
  | MeasP (pl, dst) when record_ok dst && factors_ok pl ->
      Some
        (List.filter_map
           (fun (f : pfactor) -> if f.reg = Q then Some (norm (fold (of_gexpr f.qubit))) else None)
           pl)
  | FrameP pl when factors_ok pl ->
      Some
        (List.filter_map
           (fun (f : pfactor) -> if f.reg = Q then Some (norm (fold (of_gexpr f.qubit))) else None)
           pl)
  | Meas (q, dst) when record_ok { creg = C; cidx = dst } -> Some [ norm (fold (of_gexpr q)) ]
  | _ -> None

let reset_read_obligations = ref 0

(* The code of the block that holds the qubit a reset read reads: the file's code, or under a family
   layout the code of the qubit's family.  None when
   the qubit's family cannot be named (the rule is then not applied). *)
let reset_read_code (c : ctx) (family : unit -> string) : Code.block option =
  match c.layout with
  | None -> Some c.code
  | Some fs -> (
      try Some (Code_layout.code_for fs ~ancilla:c.code (family ()))
      with Refuse1 _ | Code_layout.Invalid _ | Gexpr.Refused _ -> None)

let rec flatten_items = function
  | App (a, rest) -> flatten_items a @ flatten_items rest
  | Nop -> []
  | x -> [ x ]

(* Exact polynomial expansion over atoms; a monomial is its sorted atom list. *)
let rec poly_of (e : Gexpr.expr) : (string list * int) list =
  let add a b =
    List.fold_left
      (fun acc (m, c) ->
        let c0 = try List.assoc m acc with Not_found -> 0 in
        (m, c0 + c) :: List.remove_assoc m acc)
      a b
    |> List.filter (fun (_, c) -> c <> 0)
  in
  match e with
  | Gexpr.Lit n -> if n = 0 then [] else [ ([], n) ]
  | Gexpr.Var v -> [ ([ v ], 1) ]
  | Gexpr.Add (a, b) -> add (poly_of a) (poly_of b)
  | Gexpr.Mul (a, b) ->
      List.fold_left
        (fun acc (ma, ca) ->
          add acc (List.map (fun (mb, cb) -> (List.sort compare (ma @ mb), ca * cb)) (poly_of b)))
        [] (poly_of a)
  | other -> [ ([ "#" ^ Gexpr.pp (norm (fold other)) ], 1) ]

let const_diff (a : Gexpr.expr) (b : Gexpr.expr) : int option =
  let pa = poly_of a and pb = poly_of b in
  let neg = List.map (fun (m, c) -> (m, -c)) pb in
  let d =
    List.fold_left
      (fun acc (m, c) ->
        let c0 = try List.assoc m acc with Not_found -> 0 in
        (m, c0 + c) :: List.remove_assoc m acc)
      pa neg
    |> List.filter (fun (_, c) -> c <> 0)
  in
  match d with [] -> Some 0 | [ ([], c) ] -> Some c | _ -> None

let match_reset_read (items : ast list) : (pfactor * csite * csite * ast) option =
  let key e = norm (fold (of_gexpr e)) in
  let same_q f g = f.reg = g.reg && key f.qubit = key g.qubit in
  let port k a f = f.reg = Anc && f.kind = k && f.sel = None && key f.qubit = key a in
  let record r r' = r.creg = r'.creg && key r.cidx = key r'.cidx in
  let separated x y =
    let positive = function Lit n -> n > 0 | _ -> false in
    x.creg <> y.creg
    || (!reset_read_linear
       && match const_diff (key x.cidx) (key y.cidx) with Some c -> c <> 0 | None -> false)
    || positive (fold (Sub (key x.cidx, key y.cidx)))
    || positive (fold (Sub (key y.cidx, key x.cidx)))
  in
  let rec distinct = function [] -> true | r :: rest -> List.for_all (separated r) rest && distinct rest in
  let rot kind = function
    | [
        PrepMagic (YPlus, a);
        MeasP ([ p; za ], r);
        MeasP ([ xa ], r');
        Cond (s, FrameP [ p1 ]);
        Cond (s', FrameP [ p2 ]);
      ] ->
        if
          p.reg = Q && p.kind = kind && p.sel = None
          && List.for_all (fun f -> same_q p f && f.kind = kind && f.sel = None) [ p1; p2 ]
          && port Z a za && port X a xa && record r s && record r' s' && r.creg = M && r'.creg = M
        then Some (p, [ r; r' ])
        else None
    | _ -> None
  in
  let orientation =
    match items with
    | [
     i0;
     i1;
     i2;
     i3;
     i4;
     i5;
     i6;
     i7;
     i8;
     i9;
     i10;
     i11;
     i12;
     i13;
     i14;
     ((MeasP _ | Meas _) as meas);
     Cond (sc, body);
    ] ->
        Some (Z, X, [ i0; i1; i2; i3; i4; i5; i6; i7; i8; i9; i10; i11; i12; i13; i14 ], meas, sc, body)
    | meas :: Cond (sc, body) :: h when !(Optional_passes.reset_read_transported.cell) ->
        Some (X, Z, h, meas, sc, body)
    | _ -> None
  in
  match orientation with
  | Some
      ( measured_kind,
        correction_kind,
        [ i0; i1; i2; i3; i4; i5; i6; i7; i8; i9; i10; i11; i12; i13; i14 ],
        meas,
        sc,
        body ) -> (
      let measured =
        match meas with
        | MeasP ([ z ], rc) when z.reg = Q && z.kind = measured_kind && z.sel = None -> Some (z, rc)
        | Meas (qq, dst) when measured_kind = Z ->
            Some ({ Qppm_ast.reg = Q; kind = Z; qubit = qq; sel = None }, { Qppm_ast.creg = C; cidx = dst })
        | _ -> None
      in
      match
        ( rot Z [ i0; i1; i2; i3; i4 ],
          rot X [ i5; i6; i7; i8; i9 ],
          rot Z [ i10; i11; i12; i13; i14 ],
          measured )
      with
      | Some (z1, ra), Some (x1, rb), Some (z3, rc3), Some (zm, rc) -> (
          let parts = List.rev (flatten_items body) in
          match parts with
          | FrameP [ fx ] :: rest_rev
            when fx.kind = correction_kind && fx.sel = None
                 && List.for_all (same_q z1) [ x1; z3; zm; fx ]
                 && record rc sc
                 && distinct (ra @ rb @ rc3 @ [ rc ]) -> (
              let body' = List.fold_right (fun x acc -> App (x, acc)) (List.rev rest_rev) Nop in
              match q_keys ~record_ok:(fun r -> List.for_all (separated r) (ra @ rb @ rc3)) body' with
              | None -> None
              | Some ks ->
                  let k = key z1.qubit in
                  let positive = function Lit n -> n > 0 | _ -> false in
                  if List.mem k ks then None
                  else begin
                    (* The body runs after the reset; a wire it names that is
                          not provably another wire is kept as an obligation. *)
                    if
                      List.exists
                        (fun k' -> not (positive (fold (Sub (k, k'))) || positive (fold (Sub (k', k)))))
                        ks
                    then incr reset_read_obligations;
                    Some (z1, rc, sc, body')
                  end)
          | _ -> None)
      | _ -> None)
  | _ -> None

let lower_measp (c : ctx) (p : pfactor list) (dst : csite) : prog * drops =
  match match p with [ f ] -> dead_port_readout c f dst | _ -> None with
  | Some prog -> (prog, drops_zero)
  | None ->
      let commuting = check_pauli_factors "measurement" p in
      let tgt = List.map (of_factor c) p in
      let dr = if is_mixed_axis p then { drops_zero with mixed_axis = 1 } else drops_zero in
      let protocol =
        match c.layout with
        | None -> Local_plan.measurement_protocol ~code:c.code ~commuting tgt
        | Some fs ->
            Local_plan.measurement_protocol_for_families
              ~code_of:(Code_layout.code_for fs ~ancilla:c.code)
              ~commuting tgt
      in
      let plan =
        Local_plan.place_measurement ~source_store:(List.mem dst.creg !store_regs) ~start:(resource_cursors c)
          ~block_name:(Printf.sprintf "LogicDataMerged%d" c.blk_next)
          ~destination:dst protocol
      in
      set_resource_cursors c (Local_plan.measurement_finish plan);
      let destination, selector = Local_plan.measurement_binding ~depth:c.depth plan in
      bind_slot c destination selector;
      c.blk_next <- c.blk_next + 1;
      (store_after destination selector (Local_plan.measurement_body ~depth:c.depth plan), dr)
