(* P2 expand: each .qec statement becomes one template instance over virtual
   qubits (design section 4.2).  No index of the ancilla register, no time and
   no system call is chosen here.

   Physical data qubits are `data[block * n + i]` for the single declared code.
   Every other physical qubit belongs to a named group:
   - a `.qec` `alloc ancilla[..)` or `alloc LogicalAncilla[..)` is a GPhys group;
   - an extraction's `using ancilla[..)` band, and the workspace of every
     re-encoding, is a GFrame group: address space handed to the round helper,
     which requests and releases its own check ancillas inside it;
   - a factory workspace is a GWork group.
   A group's base address, needed only as a call argument, is the variable
   `base_var g`, which P5 substitutes.

   Records keep their `.qec` band in the unit's `.qec` frame (BQ).  Records the
   `.qec` does not declare (split outcomes, re-encoding syndromes, reset bits)
   are invented record groups (IDef/BI). *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_checks
open Round_helpers
open Expand_maintenance
open Expand_rotations
open Window_slots
open Window_parities
open Expand_extractor
open Expand_stmt
open Expand_prog

(* Files *)

let rec names_of_prog acc = function
  | Qec_ast.Skip | Qec_ast.Stmt _ -> acc
  | Qec_ast.Seq (a, b) -> names_of_prog (names_of_prog acc a) b
  | Qec_ast.ForRange (v, _, _, b) -> names_of_prog (v :: acc) b
  | Qec_ast.Guard (_, b) -> names_of_prog acc b
  | Qec_ast.Call (n, _) -> n :: acc

type expanded = {
  units : unit_ list (* helpers first, then gadgets in declaration order, then program *);
  data_blocks : idx; (* the program's data register, in blocks *)
}

let expand_file ?families ~(code : Code.block) ~(machine : Sysc_machine.t) ~(data_family : string)
    ~(data_blocks : idx) (f : Qec_ast.qec_file) : expanded =
  (* a multi-code file: its codes name its helpers (P2-sys) *)
  file_codes := if families = None then [] else f.Qec_ast.codes;
  Hashtbl.reset uniform_syndrome;
  merge_certs := [];
  unverified := [];
  port_groups := [];
  Hashtbl.reset dispatch_units;
  Hashtbl.reset port_group_n;
  file_surgery := f.Qec_ast.fsurgery;
  Hashtbl.reset windows;
  window_certs := [];
  Hashtbl.reset window_unit_guards;
  Hashtbl.reset window_units;
  Hashtbl.reset window_calls;
  Hashtbl.reset deformed_checks;
  Hashtbl.reset logical_products;
  Hashtbl.reset table_by_content;
  Hashtbl.reset extractor_merges;
  extractor_certs := [];
  extractor_emitted := [];
  Hashtbl.reset extractor_unit_records;
  Hashtbl.reset extractor_tables;
  cadence_certs := [];
  Hashtbl.reset unit_requires;
  List.iter
    (fun (g : Qec_ast.gadget) -> if g.grequires <> [] then Hashtbl.replace unit_requires g.gname g.grequires)
    f.gadgets;
  Hashtbl.reset magic_inputs;
  List.iter
    (fun (g : Qec_ast.gadget) ->
      if g.Qec_ast.gmagic_in <> [] then Hashtbl.replace magic_inputs g.gname g.Qec_ast.gmagic_in)
    f.gadgets;
  walk_requests := [];
  let qec_gadgets = List.map (fun (g : Qec_ast.gadget) -> (g.gname, g.gformals)) f.gadgets in
  let helpers = ref [] in
  (* a unit's data family is the whole register, from block 0 also in a gadget that a call shifts; where no
     call does, the base formal is 0 *)
  let unshifted = Surgery_windows_pass.db_zero f in
  let one ~program name formals body =
    let reserved =
      names_of_prog (List.map (function Qec_ast.FIdx v | Qec_ast.FFam (_, _, v) -> v) formals) body
    in
    let e =
      {
        code;
        machine;
        data_family;
        unit_name = name;
        program;
        reserved;
        formals = Qec_call_arguments.scalar_names formals;
        counter = 0;
        anc = [];
        port = [];
        port_bands = [];
        loops = [];
        seam = None;
        helpers = [];
        qec_gadgets;
        pending = [];
        held = [];
        data_count =
          List.find_map (function Qec_ast.FFam (_, c, v) when v = data_family -> Some c | _ -> None) formals;
        data_base =
          (if unshifted && List.mem Qec_shift.data_base_formal (Qec_call_arguments.scalar_names formals) then
             Var Qec_shift.data_base_formal
           else Lit 0);
        families;
        family_counts =
          (if families = None then []
           else
             List.filter_map
               (function Qec_ast.FFam (_, c, v) when v <> "LogicalAncilla" -> Some (v, c) | _ -> None)
               formals);
      }
    in
    enter_magic_inputs e name;
    let b = expand_prog e body in
    let b = seq (seq b (release_held e)) (flush_pending e) in
    let clauses = match Hashtbl.find_opt magic_inputs name with Some c -> c | None -> [] in
    (* the clause blocks' qubits become absolute, and their base address (passed to the round
       helpers) the address formal *)
    let b =
      if clauses = [] then b
      else
        let subs = List.mapi (fun i _ -> (base_var (magic_in_group i), Var (magic_in_formal i))) clauses in
        Sysc_ir.map_idx_prog (fun x -> fold (subst_idx subs x)) (rewrite_magic_in b)
    in
    List.iter (fun h -> if not (List.mem h !helpers) then helpers := !helpers @ [ h ]) e.helpers;
    {
      uname = name;
      uformals =
        List.map rename_formal (Qec_call_arguments.scalar_names formals)
        @ List.mapi (fun i _ -> magic_in_formal i) clauses;
      ubody = b;
      uprogram = program;
    }
  in
  let gadgets =
    List.map
      (fun (g : Qec_ast.gadget) ->
        if is_round_helper g.gname then refuse "gadget `%s` shadows a compiler round helper" g.gname;
        Sysc_ir.timed_hook ("P2 " ^ g.gname) (fun () -> one ~program:false g.gname g.gformals g.gbody))
      f.gadgets
  in
  let program = one ~program:true "program" f.prog_formals f.body in
  let helper_units = List.map (round_helper_named code) !helpers in
  let dispatch =
    Hashtbl.fold (fun _ u acc -> u :: acc) dispatch_units [] |> List.sort (fun a b -> compare a.uname b.uname)
  in
  List.iter
    (fun (g : Qec_ast.gadget) ->
      if is_derived_helper g.gname then refuse "gadget `%s` shadows a compiler helper" g.gname)
    f.gadgets;
  { units = helper_units @ dispatch @ gadgets @ [ program ]; data_blocks }

(* The .qec record extent of each unit, per register

   The unit's .qec header does not bound its syndrome register (a program may
   declare `c: 0` and write `syndrome[0,8)`), so the extent is computed from
   every band the unit writes or reads, relative to the unit's own .qec frame.
   A loop takes a binder-free bound of its body's extent; a call contributes its
   frame argument plus the callee's extent at its arguments.

   An extent is kept as the list of candidate ends no other candidate provably
   dominates (Polynomial_forms.geq); its value is their maximum, bounded above by their
   sum when more than one remains.

   A self-recursive gadget of rank `r` (every self call passes `r - 1` and runs
   only under the presence `1 - (1 - r)`) is bounded by induction on `r`:
   with M(r) the extent of one level (its own bands and the frame bases it
   passes, self calls contributing nothing further) and M nondecreasing in r,
     E(0) <= M(0),   E(r) <= max(M(r), M(r) + E(r - 1)) <= (r + 1) * M(r).
   M is first bounded by replacing each 0/1 presence under sums and products by 1. *)
let add_end (ends : idx list) (e : idx) : idx list =
  let e = fold e in
  if e = Lit 0 || List.exists (fun x -> Polynomial_forms.geq x e) ends then ends
  else e :: List.filter (fun x -> not (Polynomial_forms.geq e x)) ends

let ends_bound (ends : idx list) : idx =
  match ends with [] -> Lit 0 | x :: xs -> fold (List.fold_left (fun a b -> Add (a, b)) x xs)

(* `e` is nondecreasing in `v` at every natural valuation (syntactically). *)
let rec monotone_in ?(pos = true) (v : string) (e : idx) : bool =
  match e with
  | Lit _ -> true
  | Var x -> x <> v || pos
  | _ when not (List.mem v (expr_vars e)) -> true
  | Add (a, b) | Mul (a, b) -> monotone_in ~pos v a && monotone_in ~pos v b
  | Sub (a, b) -> monotone_in ~pos v a && monotone_in ~pos:(not pos) v b
  | Pow (Lit k, b) when k >= 1 -> monotone_in ~pos v b
  | Pow (a, Lit _) -> monotone_in ~pos v a
  | Div (a, Lit k) when k > 0 -> monotone_in ~pos v a
  | _ -> false

let qec_extents (f : Qec_ast.qec_file) : (string * (idx * idx)) list =
  let tbl = Hashtbl.create 16 in
  let active = Hashtbl.create 16 in
  let find name =
    match List.find_opt (fun (g : Qec_ast.gadget) -> g.Qec_ast.gname = name) f.Qec_ast.gadgets with
    | Some g -> g
    | None -> refuse "call to undeclared gadget `%s`" name
  in
  let stmt_ends (s : Qec_ast.stmt) : (ckind * idx) list =
    let b k (x : Qec_ast.band) = [ (k, x.Qec_ast.hi) ] in
    let sels ss =
      List.concat_map
        (function
          | Qec_ast.SelBits (Qec_ast.CSyn, x, _) | Qec_ast.SelNot (Qec_ast.SelBits (Qec_ast.CSyn, x, _)) ->
              b Syn x
          | Qec_ast.SelBits (Qec_ast.CRec, x, _) | Qec_ast.SelNot (Qec_ast.SelBits (Qec_ast.CRec, x, _)) ->
              b Rec x
          | _ -> [])
        ss
    in
    match s with
    | Qec_ast.MergeOp (_, Some m) | Qec_ast.MergeBatch (_, Some m) -> b Rec m.Qec_ast.mout
    | Qec_ast.Extract (_, Some st) -> b Syn st.Qec_ast.edst
    | Qec_ast.MeasLogical (_, x) -> b Rec x
    | Qec_ast.ParityRec (v, n, _, ss, x) ->
        (* a family's band ends are taken at their largest over the binder's range *)
        let over (k, e) =
          if not (List.mem v (expr_vars e)) then (k, e)
          else
            match Gexpr.extremes ~v ~lo:(Lit 0) ~hi:n e with
            | Some (_, h) -> (k, fold h)
            | None -> refuse "a record parity family's band end `%s` has no bound over `%s`" (pp e) v
        in
        b Rec x @ List.map over (sels ss)
    | Qec_ast.Decode (_, Some (Qec_ast.CSyn, x)) -> b Syn x
    | Qec_ast.Decode (_, Some (Qec_ast.CRec, x)) -> b Rec x
    | Qec_ast.CondFrame (ss, _) | Qec_ast.CondMerge (ss, _, _) -> sels ss
    | Qec_ast.StoreSrc (_, _, sel) -> sels [ sel ]
    | Qec_ast.Surgery { sout; _ } -> b Rec sout
    | Qec_ast.CatMeasure { cmout; _ } -> b Rec cmout
    | Qec_ast.ExtractSurgery (_, _, _, s) -> b Syn s
    | Qec_ast.SplitSurgery (_, _, _, x) -> b Rec x
    | _ -> []
  in
  (* self: the gadget being solved and its self calls; guards: the enclosing presences *)
  let rec walk ~self ~(guards : idx list) (p : Qec_ast.prog) : idx list * idx list =
    let join (a1, a2) (b1, b2) = (List.fold_left add_end a1 b1, List.fold_left add_end a2 b2) in
    match p with
    | Qec_ast.Skip -> ([], [])
    | Qec_ast.Stmt s ->
        List.fold_left
          (fun (sy, rc) (k, e) -> match k with Syn -> (add_end sy e, rc) | Rec -> (sy, add_end rc e))
          ([], []) (stmt_ends s)
    | Qec_ast.Seq (a, b) -> join (walk ~self ~guards a) (walk ~self ~guards b)
    | Qec_ast.Guard (ss, body) ->
        join (walk ~self ~guards (Qec_ast.Stmt (Qec_ast.CondFrame (ss, [])))) (walk ~self ~guards body)
    | Qec_ast.ForRange (v, lo, hi, body) ->
        let guards = if fold lo = Lit 0 then fold hi :: guards else guards in
        let b1, b2 = walk ~self ~guards body in
        let over e =
          if not (List.mem v (expr_vars e)) then e
          else
            match Gexpr.bound_over ~v ~lo ~hi e with
            | Some x when not (List.mem v (expr_vars x)) -> fold x
            | _ -> refuse "loop `%s`: record extent `%s` has no binder-free bound" v (pp e)
        in
        (List.fold_left add_end [] (List.map over b1), List.fold_left add_end [] (List.map over b2))
    | Qec_ast.Call (name, args) ->
        let g = find name in
        let bindings =
          match Qec_call_arguments.project_identity g.Qec_ast.gformals args with
          | Ok b -> b
          | Error m -> refuse "call `%s`: %s" name m
        in
        let frame formal = match List.assoc_opt formal bindings with Some a -> a | None -> Lit 0 in
        let cs, cr =
          match self with
          | Some (me, calls) when me = name ->
              (* a self call: its bindings and guards are kept for the induction *)
              calls := (bindings, guards) :: !calls;
              (Lit 0, Lit 0)
          | _ ->
              if Hashtbl.mem active name then
                refuse "gadget `%s`: mutual recursion has no record-extent bound" name;
              unit_extent g
        in
        let inst e = fold (subst_idx bindings e) in
        ( [ fold (Add (frame Qec_shift.syn_base_formal, inst cs)) ],
          [ fold (Add (frame Qec_shift.rec_base_formal, inst cr)) ] )
  and unit_extent (g : Qec_ast.gadget) : idx * idx =
    match Hashtbl.find_opt tbl g.Qec_ast.gname with
    | Some x -> x
    | None ->
        Hashtbl.replace active g.Qec_ast.gname ();
        let calls = ref [] in
        let m1, m2 = walk ~self:(Some (g.Qec_ast.gname, calls)) ~guards:[] g.Qec_ast.gbody in
        let m1 = ends_bound m1 and m2 = ends_bound m2 in
        let x =
          match !calls with
          | [] -> (m1, m2)
          | calls ->
              (* Every 0/1 presence in a monotone position (the rank's guard, a
                 block-aliasing indicator) bounded by 1: M' >= M, and the induction
                 below holds for M'. *)
              let m1 = fold (bound_all_presence m1) and m2 = fold (bound_all_presence m2) in
              (* the rank: a formal every self call passes as `r - 1`, under the presence of r *)
              let presence r = fold (Sub (Lit 1, Sub (Lit 1, Var r))) in
              let decrements r (bindings, guards) =
                (match List.assoc_opt r bindings with
                | Some a -> fold a = fold (Sub (Var r, Lit 1))
                | None -> false)
                && List.exists (fun h -> h = presence r) guards
              in
              let rank =
                match
                  List.find_opt (fun (r, _) -> List.for_all (decrements r) calls) (fst (List.hd calls))
                with
                | Some (r, _) -> r
                | None ->
                    refuse
                      "gadget `%s`: a self call does not pass a guarded `rank - 1`; its record extent has no \
                       bound"
                      g.Qec_ast.gname
              in
              if not (monotone_in rank m1 && monotone_in rank m2) then
                refuse "gadget `%s`: its per-level record extent (%s; %s) is not nondecreasing in `%s`"
                  g.Qec_ast.gname (pp m1) (pp m2) rank;
              (* M(r - 1) is read at the self call's arguments: every other
                 parameter of M must be passed unchanged. *)
              List.iter
                (fun v ->
                  if v <> rank then
                    List.iter
                      (fun (bindings, _) ->
                        match List.assoc_opt v bindings with
                        | Some a when fold a <> Var v ->
                            refuse
                              "gadget `%s`: a self call changes `%s`, on which its per-level record extent \
                               depends"
                              g.Qec_ast.gname v
                        | _ -> ())
                      calls)
                (expr_vars m1 @ expr_vars m2);
              let levels = Add (Var rank, Lit 1) in
              (fold (Mul (levels, m1)), fold (Mul (levels, m2)))
        in
        Hashtbl.remove active g.Qec_ast.gname;
        Hashtbl.replace tbl g.Qec_ast.gname x;
        x
  in
  let gadgets = List.map (fun g -> (g.Qec_ast.gname, unit_extent g)) f.Qec_ast.gadgets in
  let p1, p2 = walk ~self:None ~guards:[] f.Qec_ast.body in
  gadgets @ [ ("program", (ends_bound p1, ends_bound p2)) ]

(* The word walk of each synthesized rotation's sign and shape: for each position of the word
   of depth `e`, its item in order.  Tables (listing data): the words' codes, each depth's
   first position and length; depth tables cover 65536 depths (empty past the certified words,
   as the policy truncates).  Each position gets fresh record groups sized for the widest item;
   ancillas are placed by P5 per trip, as for any loop. *)
let synth_depths = 65536

let walk_units (f : Qec_ast.qec_file) : unit_ list =
  if !walk_requests = [] then []
  else
    let extents = qec_extents f in
    List.map
      (fun (name, neg, kinds, fam) ->
        let shape = Rotation_synthesis.shape kinds in
        let codes = Rotation_synthesis.codes neg in
        let item code =
          let n =
            match fam with
            | None -> Rotation_synthesis.item_name shape code
            | Some fam -> Rotation_synthesis.family_item_name shape code fam
          in
          match List.find_opt (fun (g : Qec_ast.gadget) -> g.Qec_ast.gname = n) f.Qec_ast.gadgets with
          | Some g -> g
          | None -> refuse "synthesized rotation `%s`: the .qec has no item gadget `%s`" name n
        in
        let items = List.map (fun c -> (c, item c)) codes in
        (* An item's extent may test whether two wires share a block (the number of parents an
       extraction counts); a position reserves the larger case (each 0/1 presence bounded by 1). *)
        let lit what (e : idx) =
          match fold (bound_all_presence (fold e)) with
          | Lit k -> k
          | e -> refuse "synthesized rotation `%s`: %s `%s` is not literal" name what (pp e)
        in
        let s =
          List.fold_left
            (fun a (_, (g : Qec_ast.gadget)) ->
              max a (lit "item syndrome extent" (fst (List.assoc g.Qec_ast.gname extents))))
            0 items
        and r =
          List.fold_left
            (fun a (_, (g : Qec_ast.gadget)) ->
              max a (lit "item record extent" (snd (List.assoc g.Qec_ast.gname extents))))
            0 items
        in
        let words = Array.init (Rotation_synthesis.max_depth + 1) (fun d -> Rotation_synthesis.word d neg) in
        let longest = Array.fold_left (fun a w -> max a (Array.length w)) 1 words in
        let starts = Array.make (Rotation_synthesis.max_depth + 1) 0 in
        Array.iteri (fun d _ -> if d > 0 then starts.(d) <- starts.(d - 1) + Array.length words.(d - 1)) words;
        let flat = Array.concat (Array.to_list words) in
        let pad a = Array.append a (Array.make longest 0) in
        let depth g =
          Array.init synth_depths (fun d -> if d <= Rotation_synthesis.max_depth then g d else 0)
        in
        let table what = "synth" ^ what ^ (if neg then "n" else "p") ^ shape in
        let t_code = table "Code" and t_start = table "Start" and t_len = table "Len" in
        Sys_ast.register_table t_code (pad flat);
        Sys_ast.register_table t_start (depth (fun d -> starts.(d)));
        Sys_ast.register_table t_len (depth (fun d -> Array.length words.(d)));
        let wires = List.mapi (fun k _ -> Printf.sprintf "w%d" k) kinds in
        let db = Qec_shift.data_base_formal in
        List.iter
          (fun (_, (g : Qec_ast.gadget)) ->
            if g.Qec_ast.gmagic_in <> [] then
              refuse "synthesized rotation item `%s` declares `magic_in`: the word walk delivers no state"
                g.Qec_ast.gname)
          items;
        let args (g : Qec_ast.gadget) =
          List.map
            (fun fm ->
              if List.mem fm wires || fm = db then Var fm
              else if fm = Qec_shift.anc_base_formal || fm = Qec_shift.lanc_base_formal then Lit 0
                (* an item of no syndrome (or record) extent, as under cat measurements, has no group: base 0 *)
              else if fm = Qec_shift.syn_base_formal then if s > 0 then Var (base_var "wsyn") else Lit 0
              else if fm = Qec_shift.rec_base_formal then if r > 0 then Var (base_var "wrec") else Lit 0
              else refuse "synthesized rotation item `%s`: unexpected formal `%s`" g.Qec_ast.gname fm)
            (Qec_call_arguments.scalar_names g.Qec_ast.gformals)
        in
        let pos = Add (Arr (t_start, Var "e"), Var "rv_word") in
        let arms = List.map (fun (c, (g : Qec_ast.gadget)) -> (c, Call (g.Qec_ast.gname, args g))) items in
        let body =
          For
            ( "rv_word",
              Lit 0,
              Arr (t_len, Var "e"),
              seq_all
                [
                  (if s > 0 then IDef ("wsyn", Lit s, Syn) else Skip);
                  (if r > 0 then IDef ("wrec", Lit r, Rec) else Skip);
                  Cases (Arr (t_code, pos), arms);
                ] )
        in
        { uname = name; uformals = [ "e" ] @ wires @ [ db ]; ubody = body; uprogram = false })
      (List.rev !walk_requests)

(* Every counter, table and memo of this module, as a fresh process has them.  A compile pass starts
   from these (Sysc.compile_once calls every module's `reset`), so a pass's output does not depend
   on a pass before it: the second pass of `local-rounds` is the compile that `keep-routes` names. *)
let reset () =
  Expand_checks.reset ();
  Expand_env.reset ();
  Expand_extractor.reset ();
  Expand_ladders.reset ();
  Lattice_templates.reset ();
  Expand_maintenance.reset ();
  Expand_operands.reset ();
  Expand_premise.reset ();
  Expand_prog.reset ();
  Expand_rotations.reset ();
  Expand_states.reset ();
  Expand_stmt.reset ();
  Window_slots.reset ();
  Window_parities.reset ()
