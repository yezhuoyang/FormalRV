(* `half-lookup` (.qppm -> .qppm, optional): a lookup over one power product of a address bits runs over two half
   products (G25 F10: two 3-bit products, 57 ANDs in all, 16 wires and one wandering AND instead of 64 wires).

     powerProduct(a, addr, pp)                       -- 2^a wires, P_S(addr) on wire S
     for S: for j: if T[S] bit j: CX(q[S + pp], target j)
     powerProductRelease(a, addr, pp, cb)
       becomes, for a >= 3,
     powerProduct(wL, addr, pp) ; powerProduct(wH, addr + wL, pH)
     for S, with S = mL + mH * 2^wL:
       if mL != 0 and mH != 0: AND(q[pp + mL], q[pH + mH]) into the wandering wire
       for j: if T[S] bit j: CX(the wire that holds P_S, target j)
       if mL != 0 and mH != 0: release the wandering wire by an X read and a CZ when it reads 1
     powerProductRelease(wL, addr, pp, cb) ; powerProductRelease(wH, addr + wL, pH, cb + ...)

   P_S = P_mL(low) * P_mH(high), so the same table is written; the wire that holds P_S is a half product's when
   one half of S is empty and the wandering wire's otherwise.  The AND count is unchanged, (2^wL - 1)(2^wH - 1)
   plus those of the halves, and so is the number of record slots, one per AND; the wandering wire and the halves
   fit in the wires the full product used when a >= 3.  Both templates are taken from the two gadgets themselves,
   so the AND and the release stay the program's own.  Test: compiler/test/qppm_to_qec/phase_tables.ml. *)
open Gexpr
open Qppm_ast

let enabled () = !(Optional_passes.half_lookup.cell)
let same = Phase_grid.same_expr
let list_of = Phase_grid.list_of
let and_name = "halfLookupAnd"
let release_name = "halfLookupRelease"

(* Every wire in [wires] replaced, every other expression with the loop indices of the template fixed. *)
let rec recast (wires : (gexpr * gexpr) list) (fix : gexpr -> gexpr) (p : ast) : ast =
  let go = recast wires fix in
  let site (s : csite) = { s with cidx = fix s.cidx } in
  let factor (f : pfactor) =
    if f.reg = Anc then { f with qubit = fix f.qubit }
    else
      match List.find_opt (fun (from, _) -> same f.qubit from) wires with
      | Some (_, into) -> { f with qubit = into }
      | None -> failwith "half-lookup: a template names another wire"
  in
  match p with
  | Nop -> Nop
  | App (a, b) -> App (go a, go b)
  | Cond (s, b) -> Cond (site s, go b)
  | CondNot (s, b) -> CondNot (site s, go b)
  | MeasP (fs, d) -> MeasP (List.map factor fs, site d)
  | FrameP fs -> FrameP (List.map factor fs)
  | PrepMagic (sp, q) -> PrepMagic (sp, fix q)
  | _ -> failwith "half-lookup: an unexpected item in a template"

(* The AND inside the product gadget, as a gadget of its three wires. *)
let and_template (g : gadget) : gadget option =
  match g.gparams with
  | [ k; addr; pp ] ->
      List.find_map
        (function
          | ForRange (i, Lit 1, _, inner) -> (
              match List.rev (list_of inner) with
              | ForRange (s, Lit 1, _, cell) :: _ -> (
                  let sv = Add (Var s, Var pp) in
                  let wires =
                    [
                      (Add (sv, Pow (Lit 2, Var i)), Var "t"); (sv, Var "x"); (Add (Var addr, Var i), Var "y");
                    ]
                  in
                  let fix e = Stream_accesses.subst_g [ (s, Lit 1); (i, Lit 1); (k, Lit 2) ] e in
                  try Some { gname = and_name; gparams = [ "x"; "y"; "t" ]; gbody = recast wires fix cell }
                  with Failure _ -> None)
              | _ -> None)
          | _ -> None)
        (list_of g.gbody)
  | _ -> None

(* The release of one wire inside the release gadget, as a gadget of its three wires and its slot. *)
let release_template (g : gadget) : gadget option =
  match (g.gparams, list_of g.gbody) with
  | [ k; addr; pp; cb ], ForRange (i, Lit 0, _, ForRange (s, Lit 1, _, wire)) :: _ -> (
      let t = Sub (Var k, Add (Var i, Lit 1)) in
      let sv = Add (Var s, Var pp) in
      let wires =
        [
          (Add (sv, Pow (Lit 2, t)), Var "t"); (sv, Var "x"); (Pending_release.address_bit addr k i, Var "y");
        ]
      in
      let fix e = Stream_accesses.subst_g [ (s, Lit 1); (i, Lit 0); (k, Lit 1) ] e in
      try
        let body = recast wires fix wire in
        Some { gname = release_name; gparams = [ "x"; "y"; "t"; cb ]; gbody = body }
      with Failure _ -> None)
  | _ -> None

let count = ref 0

(* The lookup's parts, when a gadget is one. *)
let lookup_parts (g : gadget) =
  match list_of g.gbody with
  | [
   Call (product, [ a; addr; pp ], MapId);
   ForRange (s, Lit 0, entries, ForRange (j, Lit 0, width, Ite (pred, write, Nop)));
   Call (release, [ a2; addr2; pp2; cb ], MapId);
  ]
    when String.equal product Pending_release.product_name
         && String.equal release Pending_release.release_name
         && same a a2 && same addr addr2 && same pp pp2
         && same entries (Pow (Lit 2, a)) ->
      Some (a, addr, pp, cb, s, entries, j, width, pred, write)
  | _ -> None

let tree_slots w = Sub (Pow (Lit 2, w), Add (w, Lit 1))

(* The entry's writes by the wire that holds P_S, one guarded copy per case on the loop index: the high half's wire
   when the low half of S is empty, the low half's when the high half is, the wandering wire otherwise.  A wire
   address chosen by a conditional (`IfLt`) has no image in the index language, so prepare_qec refused the
   rewritten lookup before (Gidney2025's own program). *)
let by_holder ~ml ~mh ~high ~pp ~wander (k : gexpr -> ast) : ast =
  seq_all
    [
      Ite (PNonzero (Sub (Lit 1, ml)), k (Add (high, mh)), Nop);
      Ite (PNonzero (Mul (ml, Sub (Lit 1, mh))), k (Add (pp, ml)), Nop);
      Ite (PNonzero (Mul (ml, mh)), k wander, Nop);
    ]

(* The wandering wire's slot for a cell *)
let wander_slot ~cb ~w_low ~w_high ~ml ~mh =
  Add
    ( Add (Add (cb, tree_slots w_low), tree_slots w_high),
      Add (Mul (Sub (ml, Lit 1), Sub (Pow (Lit 2, w_high), Lit 1)), Sub (mh, Lit 1)) )

let rec rewrite (g : gadget) : gadget =
  match lookup_parts g with
  | Some (a, addr, pp, cb, s, entries, j, width, pred, write) ->
      incr count;
      let product = Pending_release.product_name and release = Pending_release.release_name in
      let w_low = Div (a, Lit 2) in
      let w_high = Sub (a, w_low) in
      let low_size = Pow (Lit 2, w_low) and high_size = Pow (Lit 2, w_high) in
      let high = Add (pp, low_size) in
      let wander = Add (Add (pp, low_size), high_size) in
      let ml = Mod (Var s, low_size) and mh = Div (Var s, low_size) in
      let writes =
        by_holder ~ml ~mh ~high ~pp ~wander (fun h ->
            ForRange (j, Lit 0, width, Ite (pred, recast_write h (Add (Var s, pp)) write, Nop)))
      in
      let both = PNonzero (Mul (ml, mh)) in
      let slot = wander_slot ~cb ~w_low ~w_high ~ml ~mh in
      let entry =
        seq_all
          [
            Ite (both, Call (and_name, [ Add (pp, ml); Add (high, mh); wander ], MapId), Nop);
            writes;
            Ite (both, Call (release_name, [ Add (pp, ml); Add (high, mh); wander; slot ], MapId), Nop);
          ]
      in
      let halved =
        seq_all
          [
            Call (product, [ w_low; addr; pp ], MapId);
            Call (product, [ w_high; Add (addr, w_low); high ], MapId);
            ForRange (s, Lit 0, entries, entry);
            Call (release, [ w_low; addr; pp; cb ], MapId);
            Call (release, [ w_high; Add (addr, w_low); high; Add (cb, tree_slots w_low) ], MapId);
          ]
      in
      (* below three bits the halves and the wandering wire would not fit: the full product stays *)
      { g with gbody = Ite (PNonzero (Sub (a, Lit 2)), halved, g.gbody) }
  | None -> g

and recast_write holder from p =
  let factor (f : pfactor) = if f.reg = Q && same f.qubit from then { f with qubit = holder } else f in
  let rec go = function
    | App (a, b) -> App (go a, go b)
    | Cond (s, b) -> Cond (s, go b)
    | MeasP (fs, d) -> MeasP (List.map factor fs, d)
    | FrameP fs -> FrameP (List.map factor fs)
    | x -> x
  in
  go p

(* With `pending-release`: nothing of the lookup's release stays in place. *)

let pending_of_release = release_name ^ "__pending"

(* The release of the wandering wire with its CZ gone; its read and its reset stay. *)
let strip_release (cell : gadget) : gadget option =
  let rec strip = function
    | (MeasP ([ { reg = Q; _ } ], site) as read) :: Cond (guard, body) :: rest
      when guard.creg = site.creg && same guard.cidx site.cidx -> (
        match List.rev (list_of body) with
        | (FrameP [ { reg = Q; kind = X; _ } ] as frame) :: front
          when match Fused_two_qubit.match_fused (List.rev front) with
               | Some (Fused_two_qubit.FusedCZ, _, _) -> true
               | _ -> false ->
            Some (read :: Cond (guard, frame) :: rest)
        | _ -> None)
    | x :: rest -> Option.map (fun t -> x :: t) (strip rest)
    | [] -> None
  in
  Option.map
    (fun items -> { cell with gname = pending_of_release; gbody = seq_all items })
    (strip (list_of cell.gbody))

let apply_pending ~(point : (string * int) list) (f : qppm_file) : qppm_file * int =
  Pending_release.count := 0;
  match
    ( Option.bind (find_gadget f Pending_release.product_name) and_template,
      Option.bind (find_gadget f Pending_release.release_name) release_template,
      Option.bind (find_gadget f Pending_release.release_name) Pending_release.shape_of )
  with
  | Some cell, Some freed, Some (shape, stripped) -> (
      match strip_release freed with
      | None -> (f, 0)
      | Some freed_pending ->
          let copies = Hashtbl.create 4 in
          let release_gadget = Option.get (find_gadget f Pending_release.release_name) in
          let tree_slot ~k ~addr ~pp ~cb =
            Pending_release.subst_all (List.combine release_gadget.gparams [ k; addr; pp; cb ]) shape.slot
          in
          let exporter env name args map =
            match (find_gadget f name, map) with
            | Some g, MapId -> (
                match lookup_parts g with
                | Some (a, addr, pp, cb, s, entries, j, width, pred, write) ->
                    let into e = Pending_release.subst_all (List.combine g.gparams args) e in
                    let ranges = List.map (fun (n, v) -> (n, (v, Some v))) env in
                    if fst (Pending_release.range ranges (into a)) < 3 then None
                    else
                      Some
                        {
                          Pending_release.tree_k = into a;
                          tree_addr = into addr;
                          tree_pp = into pp;
                          instead =
                            (fun w1 ->
                              let copy = name ^ "__halfPending" in
                              if not (Hashtbl.mem copies copy) then begin
                                let w_low = Var "halfLow" in
                                let w_high = Sub (a, w_low) in
                                let low_size = Pow (Lit 2, w_low) and high_size = Pow (Lit 2, w_high) in
                                let high = Add (pp, low_size) in
                                let wander = Add (high, high_size) in
                                let ml = Mod (Var s, low_size) and mh = Div (Var s, low_size) in
                                let writes =
                                  by_holder ~ml ~mh ~high ~pp ~wander (fun h ->
                                      ForRange
                                        ( j,
                                          Lit 0,
                                          width,
                                          Ite (pred, recast_write h (Add (Var s, pp)) write, Nop) ))
                                in
                                let both = PNonzero (Mul (ml, mh)) in
                                let pending_tree =
                                  Pending_release.pending_name Pending_release.release_name
                                in
                                let body =
                                  seq_all
                                    [
                                      Call (Pending_release.product_name, [ w_low; addr; pp ], MapId);
                                      Call
                                        ( Pending_release.product_name,
                                          [ w_high; Add (addr, w_low); high ],
                                          MapId );
                                      ForRange
                                        ( s,
                                          Lit 0,
                                          entries,
                                          seq_all
                                            [
                                              Ite
                                                ( both,
                                                  Call
                                                    (and_name, [ Add (pp, ml); Add (high, mh); wander ], MapId),
                                                  Nop );
                                              writes;
                                              Ite
                                                ( both,
                                                  Call
                                                    ( pending_of_release,
                                                      [
                                                        Add (pp, ml);
                                                        Add (high, mh);
                                                        wander;
                                                        wander_slot ~cb ~w_low ~w_high ~ml ~mh;
                                                      ],
                                                      MapId ),
                                                  Nop );
                                            ] );
                                      Call (pending_tree, [ w_low; addr; pp; cb ], MapId);
                                      Call
                                        ( pending_tree,
                                          [ w_high; Add (addr, w_low); high; Add (cb, tree_slots w_low) ],
                                          MapId );
                                    ]
                                in
                                Hashtbl.replace copies copy
                                  { gname = copy; gparams = g.gparams @ [ "halfLow" ]; gbody = body }
                              end;
                              Call (copy, args @ [ w1 ], MapId));
                          families =
                            (fun ~w1 ~row ~col ->
                              let k = into a and aa = into addr and p = into pp and c = into cb in
                              let w2 = Sub (k, w1) in
                              let is_zero e = IfLt (e, Lit 1, Lit 1, Lit 0) in
                              [
                                Pending_release.tree_family shape ~k:w1 ~s:row ~also:(is_zero col)
                                  ~slot:(tree_slot ~k:w1 ~addr:aa ~pp:p ~cb:c);
                                Pending_release.tree_family shape ~k:w2 ~s:col ~also:(is_zero row)
                                  ~slot:
                                    (tree_slot ~k:w2
                                       ~addr:(Add (aa, w1))
                                       ~pp:(Add (p, Pow (Lit 2, w1)))
                                       ~cb:(Add (c, tree_slots w1)));
                                ( "rv_wander",
                                  Lit 1,
                                  {
                                    creg = C;
                                    cidx =
                                      Add
                                        ( Var "rv_wander",
                                          wander_slot ~cb:c ~w_low:w1 ~w_high:w2
                                            ~ml:(IfLt (row, Lit 1, Lit 1, row))
                                            ~mh:(IfLt (col, Lit 1, Lit 1, col)) );
                                  },
                                  PNonzero (Mul (row, col)) );
                              ]);
                        }
                | None -> None)
            | _ -> None
          in
          let gadgets = Pending_release.rewrite_windows ~point f ~exporter in
          let n = !Pending_release.count in
          if n = 0 then (f, 0)
          else
            ( {
                f with
                gadgets =
                  gadgets
                  @ Hashtbl.fold (fun _ g acc -> g :: acc) copies []
                  @ [
                      cell;
                      freed_pending;
                      {
                        release_gadget with
                        gname = Pending_release.pending_name Pending_release.release_name;
                        gbody = stripped;
                      };
                    ];
              },
              n ))
  | _ -> (f, 0)

(* The precondition the wandering wire's release gadgets carry into the `.qec` (prepare_qec --requires): the read
   wire t is neither half's wire, which `reset-read` needs to read t destructively.  Every call passes
   x = pp + mL, y = pp + 2^wL + mH and t = pp + 2^wL + 2^wH with mL < 2^wL and mH < 2^wH, so x < t and y < t;
   check_qec_requires evaluates it at each call.  The text is a `gadget` header and a `spec` with only its
   `requires`, appended to the source the preconditions are read from (Qec_requires.attach). *)
let release_requires = "x + 1 ≤ t ∧ y + 1 ≤ t"

let spec_text (f : qppm_file) : string =
  String.concat ""
    (List.filter_map
       (fun name ->
         Option.map
           (fun (g : gadget) ->
             Printf.sprintf "\ngadget %s(%s):\n\nspec %s:\n  requires   %s\n" name
               (String.concat ", " g.gparams) name release_requires)
           (find_gadget f name))
       [ release_name; pending_of_release ])

(* The program with every such lookup over half products, and how many. *)
let apply (f : qppm_file) : qppm_file * int =
  count := 0;
  match
    ( Option.bind (find_gadget f Pending_release.product_name) and_template,
      Option.bind (find_gadget f Pending_release.release_name) release_template )
  with
  | Some cell, Some freed ->
      let gadgets = List.map rewrite f.gadgets in
      let added = List.filter (fun (x : gadget) -> find_gadget f x.gname = None) [ cell; freed ] in
      if !count = 0 then (f, 0) else ({ f with gadgets = gadgets @ added }, !count)
  | _ -> (f, 0)
