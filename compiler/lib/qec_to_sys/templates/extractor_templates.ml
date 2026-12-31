(* C2, the round units and the merges of the canonical extractor. *)

open Gexpr
open Sysc_ir
module T = Sysc_stab
open Fragment_simulation
open Window_templates

(* `extractors`: the round units and the merges of `Expand_extractor`

   A round unit (Expand_extractor.ext_cert).  Every guard of its body is one two-qubit gate under one of the unit's
   guard cells.  At a valuation of the cells the body with its guards decided is a window's layered round unit, and
   is read as one (`check_window`): every operation on one row's check qubit, the rows' operations of different
   Paulis in an order of the rows on every qubit, each row's circuit measuring the row's connected sites.  Read at
   no cell, at every cell and at sampled valuations: a guarded gate is one gate of its row's ladder, so the sites
   of a row are connected one by one.

   A merge as emitted (Expand_extractor.ext_emitted) is run on a stabilizer state, at four patterns of its source
   cells, its first slots when it has more than four.  The slots' blocks start in the +1 eigenstate of every
   logical and check of the other letter, the product's letter's checks measured.  The statements are run as
   written: the guards' parities on the source cells, one round (each call measuring its unit's rows at the
   operands the call passes, connected by the cells the call names), the round's outcome parity, the readout of
   the edges, the corrections under their records and cells.  Then:
   - the outcome bit is the value of the product (times X on the bridge to the first slot left out);
   - every logical's conjugate row is as it was: +1 when it commutes with the product, and the product of two
     that do not;
   - a check of the product's letter has its first value, a check of the other letter the parity of the readouts
     of its connected edges. *)
let extractor_rows = ref 0
let extractor_merges = ref 0

(* the merges of more than four slots, run at their first three *)
let extractor_first_slots = ref 0

(* SYSC_EXTRACTOR_PLANT (the controls of test/qec_to_sys/extractor_merge.ml): 1 a guarded gate under the wrong cell in the
   unit read, 2 the merge run with one guard cell flipped, 3 the merge run without the split's corrections *)
let extractor_plant () =
  match Sys.getenv_opt "SYSC_EXTRACTOR_PLANT" with Some "1" -> 1 | Some "2" -> 2 | Some "3" -> 3 | _ -> 0

let check_extractor_unit (units : unit_ list) (c : Expand_extractor.ext_cert) : int =
  let u =
    match List.find_opt (fun (u : unit_) -> u.uname = c.Expand_extractor.xc_unit) units with
    | Some u -> u
    | None -> mismatch "%s: the extractor's round unit is not among the units" c.Expand_extractor.xc_unit
  in
  let ng = Array.length c.Expand_extractor.xc_ext.Lp_extractor.guards in
  let guard_of = Hashtbl.create 256 in
  for g = 0 to ng - 1 do
    Hashtbl.replace guard_of (c.Expand_extractor.xc_cell g) g
  done;
  let planted = ref (extractor_plant () = 1) in
  let decide (value : bool array) (it : prog) : prog =
    match it with
    | Guard ([ b ], (Op (G2 _) as op)) -> (
        match Hashtbl.find_opt guard_of b with
        | Some g ->
            let g =
              if !planted then (
                planted := false;
                (g + 1) mod ng)
              else g
            in
            if value.(g) then op else Skip
        | None -> mismatch "%s: a gate under a record that is no guard cell of the unit" u.uname)
    | Guard _ | GuardNot _ | Cases _ | Call _ | For _ ->
        mismatch "%s: a guard that is not one gate under one cell, a loop, a call or a case" u.uname
    | it -> it
  in
  let guards = List.length (List.filter (function Guard _ -> true | _ -> false) (Sysc_ir.items u.ubody)) in
  if c.Expand_extractor.xc_baked <> None && guards > 0 then
    mismatch "%s: a guard in the unit of a slot of fixed factors" u.uname;
  let cert (value : bool array) =
    {
      Expand_windows.wc_unit = u.uname;
      wc_name = "extractor";
      wc_layered = true;
      wc_rows =
        Array.to_list
          (Array.map
             (fun (anc, sites, guarded, _) ->
               ( Skip,
                 anc,
                 List.filter
                   (fun (q, _) -> match List.assoc_opt q guarded with Some g -> value.(g) | None -> true)
                   sites,
                 false ))
             c.Expand_extractor.xc_rows);
    }
  in
  let st = Random.State.make [| 20261113 |] in
  let valuations =
    if guards = 0 then [ Array.make ng true ]
    else
      Array.make ng false :: Array.make ng true
      :: List.init 4 (fun _ -> Array.init ng (fun _ -> Random.State.bool st))
  in
  List.fold_left
    (fun a value ->
      let was = !planted in
      let body = seq_all (List.map (decide value) (Sysc_ir.items u.ubody)) in
      planted := was;
      a + check_window ~body (cert value))
    0 valuations

let check_extractor_merge (m : Expand_extractor.ext_emitted) : unit =
  let xm = m.Expand_extractor.xe_merge in
  let x = xm.Expand_extractor.xm_ext in
  let what = Printf.sprintf "%s: the merge `%s`" m.Expand_extractor.xe_unit m.Expand_extractor.xe_name in
  let code = x.Lp_extractor.code in
  let n = code.Code.n and ne = Array.length x.Lp_extractor.edges and nv = Lp_extractor.vertices x in
  let ns = Array.length xm.Expand_extractor.xm_slots in
  let k = if ns <= 4 then ns else 3 in
  if k < ns then incr extractor_first_slots;
  let letter = Surgery_algebra.code_pauli x.Lp_extractor.letter in
  let other = if letter = Code.PX then Code.PZ else Code.PX in
  let rec resolve (e : idx) : idx =
    match e with
    | Arr (t, i) -> (
        match (fold (resolve i), Hashtbl.find_opt Sys_ast.listing_tables t) with
        | Lit j, Some a when j >= 0 && j < Array.length a -> Lit a.(j)
        | j, _ -> Arr (t, j))
    | Add (a, b) -> Add (resolve a, resolve b)
    | Sub (a, b) -> Sub (resolve a, resolve b)
    | Mul (a, b) -> Mul (resolve a, resolve b)
    | Div (a, b) -> Div (resolve a, resolve b)
    | Mod (a, b) -> Mod (resolve a, resolve b)
    | e -> e
  in
  let close sub e = fold (resolve (fold (subst_idx sub e))) in
  let akey sub e = Polynomial_forms.canon_key (close sub e) in
  let lit sub e =
    match close sub e with Lit j -> j | e -> mismatch "%s: `%s` is not a number" what (pp e)
  in
  let qkey sub = function
    | QD e -> "D:" ^ akey sub e
    | QG (g, e) -> "A:" ^ akey sub (Add (Var (Expand_env.base_var g), e))
    | QA e | QP e -> "A:" ^ akey sub e
  in
  (* a record cell: an invented group's, or one a unit names by an absolute index; a source cell; the merge's own
     outcome band in the unit's `.qec` frame *)
  let cell ?(absolute = false) sub (b : band) (i : int) =
    match b with
    | BI (g, lo, _) -> "R:" ^ akey sub (Add (Var (Expand_env.base_var g), Add (lo, Lit i)))
    | BS (_, e) -> "S:" ^ akey sub (Add (e, Lit i))
    | BQ (Rec, lo, _) -> (if absolute then "R:" else "Q:") ^ akey sub (Add (lo, Lit i))
    | BQ (Syn, lo, _) | BA (_, lo, _) -> "Y:" ^ akey sub (Add (lo, Lit i))
  in
  let width sub (b : band) =
    match b with BS _ -> 1 | BQ (_, _, w) | BI (_, _, w) | BA (_, _, w) -> lit sub w
  in
  (* the calls of a round, by slot: the slot is read from the edges the call names *)
  let calls = Hashtbl.create 8 in
  let rec find_calls sub (p : prog) =
    match p with
    | Seq _ -> List.iter (find_calls sub) (Sysc_ir.items p)
    | For (v, lo, _, b) -> find_calls ((v, lo) :: sub) b
    | Call (name, args)
      when List.exists
             (fun (c : Expand_extractor.ext_cert) -> c.Expand_extractor.xc_unit = name)
             !Expand_extractor.extractor_certs -> (
        let u = Hashtbl.find Expand_env.dispatch_units name in
        let bind =
          try List.combine u.uformals (List.map (close sub) args)
          with Invalid_argument _ ->
            mismatch "%s: a call of `%s` with the wrong number of operands" what name
        in
        let pbase = akey [] (List.assoc "pbase" bind) in
        let slot =
          List.find_opt
            (fun s ->
              akey [] (Add (Var (Expand_env.base_var xm.Expand_extractor.xm_group), Lit (s * ne))) = pbase)
            (List.init ns Fun.id)
        in
        match slot with
        | Some s when not (Hashtbl.mem calls s) -> Hashtbl.replace calls s (name, bind)
        | _ ->
            mismatch "%s: a call of `%s` on edges that are no slot's, or a slot called twice in a round" what
              name)
    | _ -> ()
  in
  find_calls [] m.Expand_extractor.xe_rounds;
  if Hashtbl.length calls <> ns then
    mismatch "%s: %d of its %d slots are called in a round" what (Hashtbl.length calls) ns;
  Array.iteri
    (fun s (sl : Expand_extractor.ext_slot) ->
      let name, _ = Hashtbl.find calls s in
      if name <> sl.Expand_extractor.xs_unit then
        mismatch "%s: slot %d calls `%s`, its unit is `%s`" what s name sl.Expand_extractor.xs_unit)
    xm.Expand_extractor.xm_slots;
  let port s = Expand_operands.is_port xm.Expand_extractor.xm_slots.(s).Expand_extractor.xs_factor in
  let data_key s i =
    let _, bind = Hashtbl.find calls s in
    (if port s then "A:" else "D:") ^ akey [] (Add (List.assoc "dbase" bind, Lit i))
  in
  let edge_key s e =
    "A:" ^ akey [] (Add (Var (Expand_env.base_var xm.Expand_extractor.xm_group), Lit ((s * ne) + e)))
  in
  let bridge_key b =
    "A:" ^ akey [] (Add (Var (Expand_env.base_var xm.Expand_extractor.xm_group), Lit ((ns * ne) + b)))
  in
  let bridges = if k < ns then k else ns - 1 in
  let lrow = Array.of_list (if letter = Code.PX then code.Code.log_x else code.Code.log_z)
  and conj = Array.of_list (if letter = Code.PX then code.Code.log_z else code.Code.log_x) in
  let conj_sites = Lp_extractor.conjugate_sites x in
  let stabs = Array.of_list code.Code.stabs in
  let pattern (mode : int) =
    let st = Random.State.make [| 20261113; mode |] in
    let qidx : (string, int) Hashtbl.t = Hashtbl.create 4096 in
    let add key =
      if Hashtbl.mem qidx key then mismatch "%s: two of its qubits are one (%s)" what key
      else Hashtbl.replace qidx key (Hashtbl.length qidx)
    in
    for s = 0 to k - 1 do
      for i = 0 to n - 1 do
        add (data_key s i)
      done;
      for e = 0 to ne - 1 do
        add (edge_key s e)
      done
    done;
    for b = 0 to bridges - 1 do
      add (bridge_key b)
    done;
    let t = T.create (Hashtbl.length qidx) in
    let q key = Hashtbl.find qidx key in
    (* the slots' blocks: +1 on every operator of the other letter, the product's letter's checks measured *)
    let first = Hashtbl.create 1024 in
    for s = 0 to k - 1 do
      if other = Code.PX then
        for i = 0 to n - 1 do
          T.h t (q (data_key s i))
        done;
      Array.iteri
        (fun ci (h : Code.oper) ->
          if Code.uniform_kind h = Some letter then
            Hashtbl.replace first (s, ci)
              (T.measure t ~negative:h.Code.negative
                 (List.map (fun (i, p) -> (q (data_key s i), p)) h.Code.sites)))
        stabs
    done;
    (* the source cells of the slots run, and each slot's selected labels *)
    let bools : (string, bool) Hashtbl.t = Hashtbl.create 1024
    and affs : (string, T.aff) Hashtbl.t = Hashtbl.create 4096 in
    let selected =
      Array.init k (fun s ->
          let sl = xm.Expand_extractor.xm_slots.(s) in
          let mask = Array.make x.Lp_extractor.labels false in
          List.iter
            (fun (j, c) ->
              match c with
              | None -> mask.(j) <- true
              | Some b ->
                  let v = match mode with 0 -> false | 1 -> true | _ -> Random.State.bool st in
                  Hashtbl.replace bools (cell [] b 0) v;
                  mask.(j) <- v)
            sl.Expand_extractor.xs_labels;
          mask)
    in
    let planted = ref (extractor_plant () = 2) in
    (* the guard cells of the slots left out are not computed (a wide product has thousands) *)
    let left_out = Hashtbl.create 1024 in
    for s = k to ns - 1 do
      let sl = xm.Expand_extractor.xm_slots.(s) in
      if sl.Expand_extractor.xs_block <> None then
        for g = 0 to Array.length x.Lp_extractor.guards - 1 do
          Hashtbl.replace left_out
            (cell [] (BI (xm.Expand_extractor.xm_cells, Lit (sl.Expand_extractor.xs_guards + g), Lit 1)) 0)
            ()
        done
    done;
    let readout : (string, T.aff) Hashtbl.t = Hashtbl.create 1024 in
    let skipped = ref 0 in
    let value ?absolute sub (b : band) (i : int) : [ `B of bool | `A of T.aff | `None ] =
      let key = cell ?absolute sub b i in
      match Hashtbl.find_opt bools key with
      | Some v -> `B v
      | None -> ( match Hashtbl.find_opt affs key with Some a -> `A a | None -> `None)
    in
    let product =
      List.concat
        (List.init k (fun s ->
             List.concat
               (List.filteri
                  (fun j _ -> selected.(s).(j))
                  (Array.to_list
                     (Array.map
                        (fun (r : Code.oper) -> List.map (fun (i, pl) -> (q (data_key s i), pl)) r.Code.sites)
                        (Array.sub lrow 0 x.Lp_extractor.labels))))))
      @ if k < ns then [ (q (bridge_key (k - 1)), Code.PX) ] else []
    in
    (* a qubit in two selected rows of a slot cancels *)
    let product =
      List.filter_map
        (fun (i, pl) ->
          if List.length (List.filter (fun (i', _) -> i' = i) product) mod 2 = 1 then Some (i, pl) else None)
        (List.sort_uniq compare product)
    in
    (* the product's value in the round's state: read before the first edge is read out (the readout follows the
       last round; with slots left out the product holds the bridge to the first of them) *)
    let measured : T.aff option option ref = ref None in
    let frame_names =
      [
        (Expand_ladders.frame_name ?tag:(Expand_env.code_tag code) x.Lp_extractor.letter ~port:false [], false);
        (Expand_ladders.frame_name ?tag:(Expand_env.code_tag code) x.Lp_extractor.letter ~port:true [], true);
      ]
    in
    let rec exec ?(cond : T.aff option) sub (p : prog) : unit =
      match p with
      | Skip | Def _ | IDef _ -> ()
      | Seq _ -> List.iter (exec ?cond sub) (Sysc_ir.items p)
      | For (v, lo, hi, b) ->
          let lo = lit sub lo and hi = lit sub hi in
          let hi = if List.mem v m.Expand_extractor.xe_binders then min hi (lo + 1) else hi in
          for i = lo to hi - 1 do
            exec ?cond ((v, Lit i) :: sub) b
          done
      | Op (G1 _ | G2 _ | Decode _) -> ()
      | Op (Meas (basis, qb, dst)) -> (
          match Hashtbl.find_opt qidx (qkey sub qb) with
          | Some i ->
              if !measured = None then measured := Some (T.sign_of t product);
              let a = T.measure t [ (i, match basis with Sys_ast.BX -> Code.PX | Sys_ast.BZ -> Code.PZ) ] in
              Hashtbl.replace affs (cell sub dst 0) a;
              Hashtbl.replace readout (qkey sub qb) a
          | None -> ())
      | Op (Parity (_, _, _, [ BS _ ], dst, _)) when Hashtbl.mem left_out (cell sub dst 0) -> ()
      | Op (Parity (v, count, mask, [ b ], dst, _)) ->
          let count = lit sub count in
          let all_bool = ref true
          and acc_b = ref false
          and acc_a = ref (T.aconst false)
          and missing = ref 0 in
          for tt = 0 to count - 1 do
            let sub = (v, Lit tt) :: sub in
            if lit sub mask mod 2 = 1 then
              for i = 0 to width sub b - 1 do
                match value sub b i with
                | `B x -> acc_b := !acc_b <> x
                | `A a ->
                    all_bool := false;
                    acc_a := T.axor !acc_a a
                | `None -> incr missing
              done
          done;
          if !missing > 0 then begin
            (* cells of the slots left out: a parity of theirs alone is left out, the outcome's is read without them *)
            if k = ns then mismatch "%s: a parity reads %d records that nothing wrote" what !missing;
            if cell sub dst 0 = "Q:" ^ akey [] xm.Expand_extractor.xm_out.Qec_ast.lo then skipped := !missing;
            if !all_bool then ()
            else Hashtbl.replace affs (cell sub dst 0) (if !acc_b then T.aflip !acc_a else !acc_a)
          end
          else if !all_bool then begin
            let v =
              if !planted then (
                planted := false;
                not !acc_b)
              else !acc_b
            in
            Hashtbl.replace bools (cell sub dst 0) v
          end
          else Hashtbl.replace affs (cell sub dst 0) (if !acc_b then T.aflip !acc_a else !acc_a)
      | Op _ -> mismatch "%s: an operation its statements are not read to hold" what
      | Guard (bands, body) ->
          let run = ref true and c = ref cond in
          List.iter
            (fun b ->
              if width sub b <> 1 then mismatch "%s: a guard on a band of several records" what;
              match value sub b 0 with
              | `B v -> if not v then run := false
              | `A a -> (
                  match !c with
                  | None -> c := Some a
                  | Some _ -> mismatch "%s: a guard on two measured records" what)
              | `None ->
                  if k = ns then mismatch "%s: a guard reads a record that nothing wrote" what
                  else run := false)
            bands;
          if !run then exec ?cond:!c sub body
      | Call (name, args) when Hashtbl.mem Expand_windows.extractor_unit_records name ->
          let u = Hashtbl.find Expand_env.dispatch_units name in
          let bind = List.combine u.uformals (List.map (close sub) args) in
          let c =
            List.find
              (fun (c : Expand_extractor.ext_cert) -> c.Expand_extractor.xc_unit = name)
              !Expand_extractor.extractor_certs
          in
          let pbase = akey [] (List.assoc "pbase" bind) in
          let s =
            List.find
              (fun s ->
                akey [] (Add (Var (Expand_env.base_var xm.Expand_extractor.xm_group), Lit (s * ne))) = pbase)
              (List.init ns Fun.id)
          in
          if s < k then
            Array.iter
              (fun (_, sites, guarded, out) ->
                let sites =
                  List.filter_map
                    (fun (qb, pl) ->
                      let on =
                        match List.assoc_opt qb guarded with
                        | None -> true
                        | Some g -> (
                            match value ~absolute:true bind (c.Expand_extractor.xc_cell g) 0 with
                            | `B v -> v
                            | _ ->
                                mismatch "%s: slot %d reads a guard cell that no parity of source cells wrote"
                                  what s)
                      in
                      if not on then None
                      else
                        match Hashtbl.find_opt qidx (qkey bind qb) with
                        | Some i -> Some (i, pl)
                        | None ->
                            mismatch
                              "%s: slot %d names a qubit outside its block, its edges and its bridges (%s)"
                              what s (qkey bind qb))
                    sites
                in
                Hashtbl.replace affs (cell ~absolute:true bind out 0) (T.measure t sites))
              c.Expand_extractor.xc_rows
      | Call (name, [ label; base ]) when List.mem_assoc name frame_names -> (
          let prefix = if List.assoc name frame_names then "A:" else "D:" in
          let label = lit sub label in
          match Hashtbl.find_opt qidx (prefix ^ akey sub base) with
          | None -> if k = ns then mismatch "%s: a correction on a block that is no slot's" what
          | Some _ when extractor_plant () = 3 -> ()
          | Some _ ->
              let a = match cond with Some a -> a | None -> T.aconst true in
              List.iter
                (fun (i, pl) ->
                  T.apply_pauli_if t (Hashtbl.find qidx (prefix ^ akey sub (Add (base, Lit i)))) pl a)
                lrow.(label).Code.sites)
      | Call (name, _) when Expand_env.is_round_helper name -> ()
      | Call (name, _) -> mismatch "%s: a call of `%s`" what name
      | GuardNot _ | Cases _ -> mismatch "%s: a negated guard or a case" what
    in
    exec [] m.Expand_extractor.xe_open;
    exec [] m.Expand_extractor.xe_rounds;
    (* the outcome of the round run *)
    let outcome =
      match Hashtbl.find_opt affs ("Q:" ^ akey [] xm.Expand_extractor.xm_out.Qec_ast.lo) with
      | Some a -> a
      | None -> mismatch "%s: the first round writes no outcome" what
    in
    if k < ns && !skipped <> (ns - k) * nv then
      mismatch "%s: the outcome's parity reads %d records of the slots left out, their vertex checks are %d"
        what !skipped
        ((ns - k) * nv);
    (match match !measured with Some m -> m | None -> T.sign_of t product with
    | Some a when a = outcome -> ()
    | Some _ -> mismatch "%s: the outcome is not the product's value (pattern %d)" what mode
    | None -> mismatch "%s: the product is not measured (pattern %d)" what mode);
    exec [] m.Expand_extractor.xe_split;
    (* the conjugates, after the corrections *)
    let zero = T.aconst false in
    let odd = ref [] in
    for s = 0 to k - 1 do
      let value = Lp_extractor.guard_values x selected.(s) in
      Array.iteri
        (fun i (r : Code.oper) ->
          let sites = List.map (fun (qd, pl) -> (q (data_key s qd), pl)) r.Code.sites in
          let connected = List.length (List.filter (fun (_, g) -> value.(g)) conj_sites.(i)) in
          if connected mod 2 = 1 then odd := (s, i, sites) :: !odd
          else if T.sign_of t sites <> Some zero then
            mismatch "%s: the conjugate of logical %d of slot %d is not kept (pattern %d)" what i s mode)
        conj
    done;
    (match List.rev !odd with
    | [] -> ()
    | (_, _, first) :: rest ->
        List.iter
          (fun (s, i, sites) ->
            if T.sign_of t (first @ sites) <> Some zero then
              mismatch
                "%s: the product of two conjugates (logical %d of slot %d with the first) is not kept \
                 (pattern %d)"
                what i s mode)
          rest);
    (* the checks: the product's letter's as first measured, the other letter's the parity of the readouts of
       their connected edges *)
    for s = 0 to k - 1 do
      let value = Lp_extractor.guard_values x selected.(s) in
      let edges = Hashtbl.create 256 in
      Array.iter
        (fun (c : Lp_extractor.check) ->
          Array.iteri
            (fun j g ->
              if g >= 0 && value.(g) then Hashtbl.add edges c.Lp_extractor.cindex c.Lp_extractor.cedges.(j))
            c.Lp_extractor.cguards)
        x.Lp_extractor.checks;
      Array.iteri
        (fun ci (h : Code.oper) ->
          let sites = List.map (fun (i, pl) -> (q (data_key s i), pl)) h.Code.sites in
          let want =
            match Hashtbl.find_opt first (s, ci) with
            | Some a -> a
            | None ->
                List.fold_left
                  (fun a e ->
                    match Hashtbl.find_opt readout (edge_key s e) with
                    | Some r -> T.axor a r
                    | None -> mismatch "%s: an edge of slot %d is not read" what s)
                  zero (Hashtbl.find_all edges ci)
          in
          if T.sign_of t ~negative:h.Code.negative sites <> Some want then
            mismatch "%s: check %d of slot %d is not as the readouts leave it (pattern %d)" what ci s mode)
        stabs
    done
  in
  List.iter pattern [ 0; 1; 2; 3 ]

let reset () =
  extractor_rows := 0;
  extractor_merges := 0;
  extractor_first_slots := 0
