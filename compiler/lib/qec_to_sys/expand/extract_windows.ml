(* The extraction rounds of an open window, and the census of the windows of a program. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Expand_checks
open Window_slots

let extract_window (e : env) (wname : string) (rounds : idx) (u : Qec_ast.band) (s : Qec_ast.band) : prog =
  let w = find_window e wname in
  if w.w_syn <> None then refuse "%s: surgery window `%s` extracted twice" e.unit_name wname;
  (* the outcomes read the last round *)
  (match fold rounds with
  | Lit r when r >= 1 -> ()
  | r ->
      refuse "%s: window `%s` is extracted over %s rounds; a literal count of at least 1 is required"
        e.unit_name wname (pp r));
  (* The check-band width is the existing serialized protocol selector: baseline rows retain
     legacy split frames; the exact larger width selects the admitted graph cycles and physical
     recovery.  Admission and lowering use one descriptor, never code-name/provider state. *)
  let check_rows =
    match fold (width_of u) with
    | Lit n -> n
    | n -> refuse "%s: window `%s`: symbolic check-band width %s" e.unit_name wname (pp n)
  in
  let parts = Array.to_list (Array.map (fun x -> x.ws_part) w.w_slots) in
  let codes = Array.to_list (Array.map (fun x -> factor_code e x.ws_factor) w.w_slots) in
  let graph =
    try Surgery_parts.select_graph_protocol ~codes ~parts ~system:w.w_sys ~check_rows ()
    with Surgery_parts.Invalid m -> refuse "%s: window `%s`: %s" e.unit_name wname m
  in
  (match graph with
  | None -> ()
  | Some g ->
      let x = w.w_slots.(0) in
      let news = Array.append g.Surgery_parts.gd_new g.gd_cycles in
      let unit = x.ws_unit ^ "_graph" in
      register_window_unit e wname x.ws_part ~n:x.ws_n ~base:g.gd_base ~news ~unit ~nb:0
        ~port:(is_port x.ws_factor);
      w.w_slots <- [| { x with ws_base = g.gd_base; ws_news = news; ws_roff = 0; ws_unit = unit } |];
      w.w_rows <- Array.length g.gd_base + Array.length news;
      w.w_graph <- Some g);
  require_width "surgery check band" u (Lit w.w_rows);
  require_width "surgery syndrome band" s (fold (Mul (rounds, Lit w.w_rows)));
  w.w_syn <- Some (rounds, s);
  (* Each round calls every slot's round unit (one generated unit per slot shape, see `window_unit`).
     A round written inline makes C6's trip check compare every two operations of consecutive rounds
     on a common qubit (LP24 window0: over 2,000 s); a call is compared by its footprint. *)
  Array.iter
    (fun (sl : window_slot) ->
      if List.mem_assoc sl.ws_unit e.qec_gadgets then
        refuse "gadget `%s` shadows a surgery round unit" sl.ws_unit;
      let u = Hashtbl.find window_units sl.ws_unit in
      if not (Hashtbl.mem dispatch_units sl.ws_unit) then begin
        let qubit i =
          if i < sl.ws_n then
            let a = fold (Add (Var "dbase", Lit i)) in
            if u.wu_port then QP a else QD a
          else if i < sl.ws_n + u.wu_pancilla then QP (fold (Add (Var "pbase", Lit (i - sl.ws_n))))
          else
            match u.wu_bqbase with
            | Some off -> QP (fold (Add (Var "bqbase", Lit off.(i - sl.ws_n - u.wu_pancilla))))
            | None -> QP (Var (bq_formal (i - sl.ws_n - u.wu_pancilla)))
        in
        let wk = "sw" in
        let rows =
          List.mapi
            (fun j (h : Code.oper) ->
              let chunk =
                check_circuit
                  ~anc:(QG (wk, Lit j))
                  ~dq:qubit
                  ~out:(BQ (Syn, fold (Add (Var "cbase", Lit j)), Lit 1))
                  h
              in
              (chunk, QG (wk, Lit j), List.map (fun (i, p) -> (qubit i, p)) h.Code.sites, h.Code.negative))
            (slot_rows_list sl)
        in
        (* products under selectors: a new check that holds bridge site j is the information vertex of a factor
           of the product that bridge joins, and each of its gates runs under that product's record `gq<j>` *)
        let masked = Array.length sl.ws_masks > 0 in
        let nbase = Array.length sl.ws_base in
        let guard_of j =
          if (not masked) || j < nbase then None
          else
            List.find_map
              (fun (i, _) ->
                if i >= sl.ws_n + u.wu_pancilla then
                  let g = Var (gq_formal (i - sl.ws_n - u.wu_pancilla)) in
                  Some (match sl.ws_source with Some r -> BS (r, g) | None -> BQ (Rec, g, Lit 1))
                else None)
              (slot_row sl j).Code.sites
        in
        let guards =
          List.filter_map (fun j -> Option.map (fun g -> (j, g)) (guard_of j)) (List.init u.wu_rows Fun.id)
        in
        if masked && not !layered_windows then
          refuse "%s: window `%s`: products under selectors need `layered-windows`" e.unit_name wname;
        if guards <> [] then Hashtbl.replace window_unit_guards sl.ws_unit guards;
        window_certs :=
          { wc_unit = sl.ws_unit; wc_name = wname; wc_rows = rows; wc_layered = !layered_windows }
          :: !window_certs;
        (* `layered-windows`: preparations, the ladders by step, measurements (the round helper's
           layered form; the candidate orders are its own, on the window's rows) *)
        let layered () =
          let hs = Array.of_list (slot_rows_list sl) in
          let parts =
            Array.mapi
              (fun j h ->
                check_parts
                  ~anc:(QG (wk, Lit j))
                  ~dq:qubit
                  ~out:(BQ (Syn, fold (Add (Var "cbase", Lit j)), Lit 1))
                  h)
              hs
          in
          let index = Hashtbl.create 1024 in
          for i = 0 to sl.ws_n + u.wu_pancilla + u.wu_bridges - 1 do
            Hashtbl.replace index (qubit i) i
          done;
          let site q =
            match Hashtbl.find_opt index q with
            | Some i -> i
            | None ->
                refuse "%s: a window round ladder names %s, outside its slot" sl.ws_unit (qubit_pretty q)
          in
          let ladder j =
            let _, l, _ = parts.(j) in
            List.map
              (fun op ->
                match op with
                | Op (G2 (g, a, b)) when a = QG (wk, Lit j) ->
                    (site b, (match g with "CNOT" -> 'X' | "CY" -> 'Y' | _ -> 'Z'), op)
                | Op (G2 (_, a, _)) -> (site a, 'Z', op)
                | _ -> refuse "%s: a window round ladder holds a non-gate operation" sl.ws_unit)
              l
          in
          let n = Array.length hs in
          let support_key j = match Code.support hs.(j) with [] -> 0 | l -> List.fold_left min max_int l in
          let by f = List.stable_sort (fun a b -> compare (f a) (f b)) (List.init n Fun.id) in
          let candidates =
            [
              List.init n Fun.id;
              List.rev (List.init n Fun.id);
              by support_key;
              by (fun j -> -support_key j);
              by (fun j -> (Code.uniform_kind hs.(j) = Some Code.PZ, support_key j));
              by (fun j -> (Code.uniform_kind hs.(j) = Some Code.PX, support_key j));
            ]
          in
          (* A row under a record: its check qubit is the control of every gate of its ladder (`check_parts`:
             a row with an X or a Y on a site, as a new check with its ancilla is), prepared by one H.  That H
             alone is under the record: without it the check qubit stays |0>, every gate it controls is the
             identity, and its readout is a bit of no row.  The ladders stay in the round's one run. *)
          let prep j =
            let p, l, _ = parts.(j) in
            match (List.assoc_opt j guards, p) with
            | None, _ -> p
            | Some g, (Op (G1 ("H", a)) as h) :: rest
              when List.for_all (function Op (G2 (("CNOT" | "CY" | "CZ"), c, _)) -> c = a | _ -> false) l ->
                Guard ([ g ], h) :: rest
            | Some _, _ ->
                refuse
                  "%s: window `%s`: row %d under a record is not a check qubit in |+> that controls its \
                   ladder"
                  e.unit_name wname j
          in
          let order, placed = layer_ladders hs candidates ladder in
          List.concat_map prep order
          @ List.map (fun (_, _, op) -> op) placed
          @ List.concat_map
              (fun j ->
                let _, _, m = parts.(j) in
                m)
              order
        in
        let bqs = if u.wu_bqbase <> None then [ "bqbase" ] else List.init u.wu_bridges bq_formal in
        let gqs = if masked then List.init u.wu_bridges gq_formal else [] in
        if masked && sl.ws_source = None then
          Hashtbl.replace extractor_unit_records sl.ws_unit (List.map (fun g -> (g, 1)) gqs);
        let bqspan = match u.wu_bqbase with Some off -> off.(Array.length off - 1) + 1 | None -> 0 in
        (* the facts every call must establish inside the band (proved after P5); the frame's facts
           and a port block's order against the band are added there (Sysc.compile) *)
        u.wu_facts <-
          ("wtop", "pbase", Lit u.wu_pancilla)
          ::
          (if u.wu_bqbase <> None then
             [ ("wtop", "bqbase", Lit bqspan); ("bqbase", "pbase", Lit u.wu_pancilla) ]
           else List.concat_map (fun q -> [ ("wtop", q, Lit 1); (q, "pbase", Lit u.wu_pancilla) ]) bqs);
        Hashtbl.replace dispatch_units sl.ws_unit
          {
            uname = sl.ws_unit;
            uformals = [ "dbase"; "pbase"; "cbase"; "wtop" ] @ bqs @ gqs;
            ubody =
              seq_all
                (Def (wk, Lit u.wu_rows, GPhys)
                :: (if !layered_windows then layered () else List.map (fun (c, _, _, _) -> c) rows));
            uprogram = false;
          }
      end)
    w.w_slots;
  let counts = Hashtbl.create 4 in
  Array.iter
    (fun sl ->
      Hashtbl.replace counts sl.ws_unit (1 + Option.value ~default:0 (Hashtbl.find_opt counts sl.ws_unit)))
    w.w_slots;
  Hashtbl.replace window_calls (e.unit_name, wname) (Hashtbl.fold (fun k v acc -> (k, v) :: acc) counts []);
  let band = fold (Add (Var (base_var w.w_group), w.w_off)) in
  let rr = fresh e "rv_r" in
  let lit_rounds = match fold rounds with Lit r -> r | _ -> 0 in
  let args (sl : window_slot) =
    [
      block_base e sl.ws_factor;
      fold (Add (band, Lit sl.ws_aoff));
      (if slot_major_windows (Array.length w.w_slots) rounds then
         let nrows = Array.length sl.ws_base + Array.length sl.ws_news in
         fold
           (Add
              (qframe e Syn, Add (s.Qec_ast.lo, Add (Lit (sl.ws_roff * lit_rounds), Mul (Var rr, Lit nrows)))))
       else fold (Add (qframe e Syn, Add (s.Qec_ast.lo, Add (Mul (Var rr, Lit w.w_rows), Lit sl.ws_roff)))));
      fold (Add (band, Lit w.w_anc));
    ]
    @ (if (Hashtbl.find window_units sl.ws_unit).wu_bqbase <> None then
         [ fold (Add (band, Lit (w.w_parts + sl.ws_bsites.(0)))) ]
       else Array.to_list (Array.map (fun b -> fold (Add (band, Lit (w.w_parts + b)))) sl.ws_bsites))
    @ Array.to_list sl.ws_masks
  in
  (* A run of consecutive slots of one round unit whose arguments advance by one literal step (a
     family `ALL v . LogicalAncilla[f(v)]`, f affine) is one loop over the run: a window of 1,456
     ports is one call line a round, not 1,456.  Its trips may run together (`family_binders`)
     when every argument that names qubits or outcomes advances by at least what one call covers
     there (a block, the part ancilla, the rows, every bridge site of the unit) and `wtop` does not move:
     disjoint trips, from literals. *)
  (* b - a when it is a literal: equal linear terms (Exact_forms.exact), the constants' difference *)
  let step a b =
    let ta, ca = Exact_forms.exact (fold a) and tb, cb = Exact_forms.exact (fold b) in
    if List.sort compare ta = List.sort compare tb then Some (cb - ca) else None
  in
  (* the runs, in slot order: (first slot, its arguments, length, common step) *)
  let rec runs acc = function
    | [] -> List.rev acc
    | sl :: rest ->
        let a0 = args sl in
        let rec extend len prev ds = function
          | (sl' : window_slot) :: more when sl'.ws_unit = sl.ws_unit -> (
              let a' = args sl' in
              let d' = List.map2 step prev a' in
              if List.mem None d' then (len, ds)
              else match ds with Some d when d <> d' -> (len, ds) | _ -> extend (len + 1) a' (Some d') more)
          | _ -> (len, ds)
        in
        let len, ds = extend 1 a0 None rest in
        runs ((sl, a0, len, ds) :: acc) (List.filteri (fun i _ -> i >= len - 1) rest)
  in
  let emit (sl, a0, len, ds) =
    match ds with
    | Some ds when len >= 3 ->
        let d = List.map Option.get ds in
        let u = Hashtbl.find window_units sl.ws_unit in
        let v = fresh e "rv_slot" in
        (* a record a unit's gates are under is read, not written: no step is asked of it *)
        let cover =
          u.wu_n :: u.wu_pancilla :: u.wu_rows :: 0
          ::
          (match u.wu_bqbase with
          | Some off -> [ off.(Array.length off - 1) + 1 ]
          | None -> List.init u.wu_bridges (fun _ -> u.wu_bridges))
          @ List.map (fun _ -> 0) (Array.to_list sl.ws_masks)
        in
        if List.nth d 3 = 0 && List.for_all2 (fun d c -> c = 0 || abs d >= c) d cover then
          Hashtbl.replace family_binders v ();
        [
          For
            ( v,
              Lit 0,
              Lit len,
              Call (sl.ws_unit, List.map2 (fun a d -> fold (Add (a, Mul (Lit d, Var v)))) a0 d) );
        ]
    | Some ds ->
        (* two slots: the second at the first's arguments plus the step *)
        let d = List.map Option.get ds in
        List.init len (fun k -> Call (sl.ws_unit, List.map2 (fun a d -> fold (Add (a, Lit (k * d)))) a0 d))
    | None -> [ Call (sl.ws_unit, a0) ]
  in
  For (rr, Lit 0, rounds, seq_all (List.concat_map emit (runs [] (Array.to_list w.w_slots))))

(* SYSC_WINDOW_CENSUS=1 (diagnostic): a window phase's emitted size (statements, frame sites, parities,
   loops, calls) and, after a full major GC, the live heap *)
let window_census = Sys.getenv_opt "SYSC_WINDOW_CENSUS" = Some "1"

let census_of (p : prog) : int * int * int * int * int =
  let ops = ref 0 and sites = ref 0 and par = ref 0 and loops = ref 0 and calls = ref 0 in
  let stack = Stack.create () in
  Stack.push p stack;
  while not (Stack.is_empty stack) do
    match Stack.pop stack with
    | Skip | Def _ | IDef _ -> ()
    | Op o -> (
        incr ops;
        match o with Frame (_, l) -> sites := !sites + List.length l | Parity _ -> incr par | _ -> ())
    | Seq (a, b) ->
        Stack.push a stack;
        Stack.push b stack
    | For (_, _, _, b) ->
        incr loops;
        Stack.push b stack
    | Guard (_, b) | GuardNot (_, b) -> Stack.push b stack
    | Call _ -> incr calls
    | Cases (_, arms) -> List.iter (fun (_, b) -> Stack.push b stack) arms
  done;
  (!ops, !sites, !par, !loops, !calls)

let census (what : string) (p : prog) : prog =
  if window_census then begin
    let ops, sites, par, loops, calls = census_of p in
    Gc.full_major ();
    let live = (Gc.stat ()).Gc.live_words * (Sys.word_size / 8) / 1048576 in
    Printf.eprintf "[window] %s: %d ops, %d frame sites, %d parities, %d loops, %d calls; live heap %d MB\n%!"
      what ops sites par loops calls live
  end;
  p
