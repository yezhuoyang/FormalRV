(* P2 expand, merges measured by the canonical extractor of a code. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Expand_ladders
open Expand_checks
open Round_helpers
open Expand_merge
open Window_slots
open Window_parities
open Lattice_templates

(* The canonical extractor (`extractors`, with `layered-windows`; off unless named)

   A `mask=input` family merge whose members are literal blocks and labels (the table write of a lookup: X on an
   ancilla and on the bits of a word that a table's entry selects) is measured by the merged code of its code's
   canonical extractor (Lp_extractor; Zheng, Zheng, Jiang and Xu, arXiv:2607.28605v2), not through a cat state.
   Every block of the product is a slot: its copy of the extractor's graph on edge qubits, joined to the next
   slot's by one bridge qubit on the two bridging vertices (the product of two bridged gadgets' operators is
   measured: the paper's Section on bridging, its reference's adapter at one edge).
   - The merge: the edge and bridge qubits (a group of this unit, in |0>); for a slot of members the guards'
     cells, each the parity of the source cells of its labels (a slot of fixed factors has its rows resolved in
     its round unit); the helper's own X check a round, which is outcome bit 1 of the round.
   - Its extraction: in each round every slot's round unit, one call a slot: the block's checks, the deformed ones
     with their connected edges, at the block's place of the declared syndrome band; the vertex checks and the flux
     rows at an invented band.  Then that band's decode, a slot a job, and the outcome bit 0 of each round: the
     parity of the round's vertex checks of every slot.
   - Its split: every edge and bridge qubit read in Z and decoded, then the corrections (Lp_extractor, "what the
     readout of the edges corrects"): for each logical of a slot and each site its conjugate meets, the logical's
     row of the product's letter under that site's guard and the parity of the readouts on the path from the first
     slot's bridging vertex, which is the bridges before the slot and the path inside it.
   What checks it: Lp_extractor.certify on the rows (once per code and letter); C2 on each round unit
   (Sysc_templates.check_extractor: every row's circuit as emitted, at every value of its guards) and on the
   merge as emitted (the guards' parities against the labels' source cells, the calls' operands, the outcome's
   bits; a product of few blocks simulated whole at sampled masks). *)
let extractors = ref false

(* the vertex of a slot's graph that carries its bridges *)
let extractor_bridge_vertex = 0

type ext_slot = {
  xs_factor : Qec_ast.lfactor; (* its block; logical 0 *)
  xs_labels : (int * band option) list (* its labels in the product: always, or under a source cell *);
  xs_block : int option (* a slot of members: its block *);
  xs_unit : string;
  xs_guards : int; (* a slot of members: its guards' cells start here *)
}

type ext_merge = {
  xm_ext : Lp_extractor.t;
  xm_slots : ext_slot array;
  xm_group : string; (* the edges, slot by slot, then the bridges *)
  xm_cells : string; (* the guards' cells *)
  xm_rounds : int;
  xm_out : Qec_ast.band; (* the merge's outcome band, two bits a round *)
  xm_binder : string; (* the rounds' binder of the outcome parities *)
  xm_runs : (int * int * int) list;
      (* the slots of members in runs (first slot, length, step): consecutive blocks with one set of labels, each
         label's source cell moving by the step from a slot to the next; a slot alone is a run of one *)
  mutable xm_syn : string option (* the vertex and flux rows' outcomes, once extracted *);
}

let extractor_merges : (string * string, ext_merge) Hashtbl.t = Hashtbl.create 4

(* a round unit of an extractor: what C2 reads (Sysc_templates.check_extractor) *)
type ext_cert = {
  xc_unit : string;
  xc_ext : Lp_extractor.t;
  xc_baked : int list option (* a slot of fixed factors: its labels *);
  xc_rows : (qubit * (qubit * Code.pauli) list * (qubit * int) list * band) array;
      (* a row: its check qubit, its sites, those under a guard, its outcome *)
  xc_cell : int -> band (* a guard's cell in the unit *);
}

let extractor_certs : ext_cert list ref = ref []

(* a merge as emitted: its unit, the slots, the statements of the merge, of the extraction and of the split, and
   the binders of its loops over the rounds *)
type ext_emitted = {
  xe_unit : string;
  xe_name : string;
  xe_merge : ext_merge;
  xe_open : prog;
  mutable xe_rounds : prog;
  mutable xe_split : prog;
  mutable xe_binders : string list;
}

let extractor_emitted : ext_emitted list ref = ref []
let extractor_tables : (string * Qppm_ast.pkind, Lp_extractor.t option) Hashtbl.t = Hashtbl.create 2

let extractor_for (e : env) (letter : Qppm_ast.pkind) : Lp_extractor.t option =
  let code = e.code in
  match Hashtbl.find_opt extractor_tables (code.Code.name, letter) with
  | Some x -> x
  | None ->
      let x =
        match
          List.find_map
            (function Qec_ast.SSym y when y.Qec_ast.ycode = code.Code.name -> Some y | _ -> None)
            !file_surgery
        with
        | None -> None
        | Some y -> (
            match
              Lp_extractor.build ~lift:y.Qec_ast.yorder
                ~labels:(y.Qec_ast.ystride * y.Qec_ast.yorder)
                code letter
            with
            | exception Lp_extractor.Refused _ -> None
            | x -> (
                match Lp_extractor.certify x with
                | Ok () -> Some x
                | Error m ->
                    refuse "the extractor of `%s` for %s products is refused by its certificate: %s"
                      code.Code.name (Qppm_ast.pkind_pretty letter) m))
      in
      Hashtbl.replace extractor_tables (code.Code.name, letter) x;
      x

(* The round unit of a slot: the block's checks (deformed), the vertex checks, the flux rows, as one layered round
   (a window's round unit, `layered-windows`).  [baked]: the labels of a slot of fixed factors, its rows resolved;
   else a connected site's gate runs under its guard's cell `c[gbase + g]`.  [left], [right]: the bridges on the
   bridging vertex's check (`bq0`, then `bq1`). *)
let extractor_unit (x : Lp_extractor.t) ~(port : bool) ~(baked : int list option) ~(left : bool)
    ~(right : bool) : string =
  let code = x.Lp_extractor.code in
  let n = code.Code.n and ne = Array.length x.Lp_extractor.edges in
  let nb = (if left then 1 else 0) + if right then 1 else 0 in
  let name =
    Printf.sprintf "extractorRound%s%s%s%s%s"
      (Qppm_ast.pkind_pretty x.Lp_extractor.letter)
      (match code_tag code with Some t -> "_" ^ t | None -> "")
      (if port then "_port" else "")
      (match baked with None -> "" | Some ls -> "_l" ^ String.concat "l" (List.map string_of_int ls))
      (match (left, right) with
      | false, false -> ""
      | true, false -> "_bl"
      | false, true -> "_br"
      | true, true -> "_blr")
  in
  if not (Hashtbl.mem dispatch_units name) then begin
    let base, vertex, flux = Lp_extractor.rows x in
    let nbase = Array.length base in
    let rows = Array.concat [ base; vertex; flux ] in
    let rows =
      match baked with
      | None -> rows
      | Some ls ->
          let mask = Array.init x.Lp_extractor.labels (fun i -> List.mem i ls) in
          Array.map
            (fun r -> { Lp_extractor.sites = (Lp_extractor.resolved x mask r).Code.sites; guarded = [] })
            rows
    in
    let u = nbase + extractor_bridge_vertex in
    rows.(u) <-
      {
        (rows.(u)) with
        Lp_extractor.sites = rows.(u).Lp_extractor.sites @ List.init nb (fun j -> (n + ne + j, Code.PX));
      };
    let nrows = Array.length rows in
    let qubit i =
      if i < n then
        let a = fold (Add (Var "dbase", Lit i)) in
        if port then QP a else QD a
      else if i < n + ne then QP (fold (Add (Var "pbase", Lit (i - n))))
      else QP (Var (bq_formal (i - n - ne)))
    in
    let wk = "sw" in
    let out j =
      if j < nbase then BQ (Syn, fold (Add (Var "cbase", Lit j)), Lit 1)
      else BQ (Rec, fold (Add (Var "xbase", Lit (j - nbase))), Lit 1)
    in
    let cell g = BQ (Rec, fold (Add (Var "gbase", Lit g)), Lit 1) in
    let opers =
      Array.map (fun (r : Lp_extractor.row) -> { Code.negative = false; sites = r.Lp_extractor.sites }) rows
    in
    let parts = Array.mapi (fun j h -> check_parts ~anc:(QG (wk, Lit j)) ~dq:qubit ~out:(out j) h) opers in
    let index = Hashtbl.create 2048 in
    for i = 0 to n + ne + nb - 1 do
      Hashtbl.replace index (qubit i) i
    done;
    let site q =
      match Hashtbl.find_opt index q with
      | Some i -> i
      | None -> refuse "%s: a ladder names %s, outside its slot" name (qubit_pretty q)
    in
    (* a row's ladder: each gate with its site, the Pauli it applies there and its guard *)
    let ladder j =
      let _, l, _ = parts.(j) in
      List.map
        (fun op ->
          let i, c =
            match op with
            | Op (G2 (g, a, b)) when a = QG (wk, Lit j) ->
                (site b, match g with "CNOT" -> 'X' | "CY" -> 'Y' | _ -> 'Z')
            | Op (G2 (_, a, _)) -> (site a, 'Z')
            | _ -> refuse "%s: a ladder holds a non-gate operation" name
          in
          (i, c, op, List.assoc_opt i rows.(j).Lp_extractor.guarded))
        l
    in
    (* A guard ends a route (P4, C4, the VM's protocol rule), so a gate under a guard is routed on its own and is
       kept out of the round's one run: the vertex checks' data gates come before the run and the deformed
       checks' edge gates after it.  The round is then its rows one after another with the vertex checks first:
       on a data site its vertex check precedes every check of the other letter, on an edge the two vertex
       checks precede the flux rows and the deformed checks; the run's order (`layer_ladders`) places the
       vertex checks first.  C2 reads the order from the body. *)
    let vertex_row j = j >= nbase && j < nbase + Array.length vertex in
    let guarded_of pred =
      List.concat_map
        (fun j ->
          if not (pred j) then []
          else
            List.filter_map (fun (_, _, op, g) -> Option.map (fun g -> Guard ([ cell g ], op)) g) (ladder j))
        (List.init nrows Fun.id)
    in
    Array.iteri
      (fun j (r : Lp_extractor.row) ->
        if r.Lp_extractor.guarded <> [] && (not (vertex_row j)) && j >= nbase then
          refuse "%s: a flux row under a guard" name)
      rows;
    let before = guarded_of vertex_row and after = guarded_of (fun j -> j < nbase) in
    let free j =
      List.filter_map (fun (i, c, op, g) -> if g = None then Some (i, c, op) else None) (ladder j)
    in
    let support_key j = match Code.support opers.(j) with [] -> 0 | l -> List.fold_left min max_int l in
    let first = List.filter vertex_row (List.init nrows Fun.id)
    and rest = List.filter (fun j -> not (vertex_row j)) (List.init nrows Fun.id) in
    let by f = List.stable_sort (fun a b -> compare (f a) (f b)) rest in
    let candidates =
      List.map
        (fun l -> first @ l)
        [
          rest;
          List.rev rest;
          by support_key;
          by (fun j -> -support_key j);
          by (fun j -> (Code.uniform_kind opers.(j) = Some Code.PZ, support_key j));
          by (fun j -> (Code.uniform_kind opers.(j) = Some Code.PX, support_key j));
        ]
    in
    let order, placed = layer_ladders opers candidates free in
    let body =
      seq_all
        (Def (wk, Lit nrows, GPhys)
         :: List.concat_map
              (fun j ->
                let p, _, _ = parts.(j) in
                p)
              order
        @ before
        @ List.map (fun (_, _, op) -> op) placed
        @ after
        @ List.concat_map
            (fun j ->
              let _, _, m = parts.(j) in
              m)
            order)
    in
    let bqs = List.init nb bq_formal in
    Hashtbl.replace window_units name
      {
        wu_rows = nrows;
        wu_n = n;
        wu_more = 0;
        wu_pancilla = ne;
        wu_bridges = nb;
        wu_port = port;
        wu_bqbase = None;
        wu_bands = [ ("cbase", nbase) ];
        wu_facts =
          ("wtop", "pbase", Lit ne)
          :: List.concat_map (fun q -> [ ("wtop", q, Lit 1); (q, "pbase", Lit ne) ]) bqs;
        wu_optional = [];
      };
    Hashtbl.replace extractor_unit_records name
      (("xbase", nrows - nbase)
      :: (if baked = None then [ ("gbase", Array.length x.Lp_extractor.guards) ] else []));
    (* a call is a round of its block, for the listing's demand (L2), as a lattice unit's of its blocks *)
    Hashtbl.replace lattice_block_units name [ port ];
    Hashtbl.replace dispatch_units name
      {
        uname = name;
        uformals =
          ([ "dbase"; "pbase"; "cbase"; "wtop" ]
          @ bqs @ [ "xbase" ]
          @ if baked = None then [ "gbase" ] else []);
        ubody = body;
        uprogram = false;
      };
    extractor_certs :=
      {
        xc_unit = name;
        xc_ext = x;
        xc_baked = baked;
        xc_rows =
          Array.mapi
            (fun j (r : Lp_extractor.row) ->
              ( QG (wk, Lit j),
                List.map (fun (i, p) -> (qubit i, p)) r.Lp_extractor.sites,
                List.map (fun (i, g) -> (qubit i, g)) r.Lp_extractor.guarded,
                out j ))
            rows;
        xc_cell = cell;
      }
      :: !extractor_certs
  end;
  name

(* The XOR of source cells at the given offsets of [base], into [dst]: one parity over the offsets, read from a
   listing table unless they are one run.  No offset: the cell is written 0, as the parity of one cell under the
   mask 0 ([any]: a source cell of the slot).  [at]: the least offset as an index (in a loop over a run of
   slots it moves with the slot). *)
let source_parity ?(at : int -> idx = fun o -> Lit o) (e : env) ~(base : idx) ~(any : int)
    (offsets : int list) (dst : band) : prog =
  let v = fresh e "rv_parity" in
  match List.sort_uniq compare offsets with
  | [] -> Op (Parity (v, Lit 1, Lit 0, [ BS (Qppm_ast.C, fold (Add (base, at any))) ], dst, Lit 1))
  | lo :: _ as offs ->
      let k = List.length offs and hi = List.fold_left max lo offs in
      if k = 1 then Op (Parity (v, Lit 1, Lit 1, [ BS (Qppm_ast.C, fold (Add (base, at lo))) ], dst, Lit 1))
      else if hi - lo + 1 = k then
        Op (Parity (v, Lit k, Lit 1, [ BS (Qppm_ast.C, fold (Add (base, Add (at lo, Var v)))) ], dst, Lit k))
      else
        let name = content_table "extractorOffs" (Array.of_list (List.map (fun o -> o - lo) offs)) in
        Op
          (Parity
             ( v,
               Lit k,
               Lit 1,
               [ BS (Qppm_ast.C, fold (Add (base, Add (at lo, Arr (name, Var v))))) ],
               dst,
               Lit k ))

let expand_extractor_merge (e : env) (tgt : Qec_ast.ltarget) (m : Qec_ast.merged_blk) : prog option =
  if (not (!extractors && !layered_windows)) || e.families <> None then None
  else
    match m.Qec_ast.mfan with
    | Some fn when fn.Qec_ast.finput && fn.Qec_ast.frec = None && not (is_port fn.Qec_ast.ffactor) -> (
        let letter = fn.Qec_ast.ffactor.Qec_ast.lkind in
        let fixed =
          List.map
            (fun (f : Qec_ast.lfactor) ->
              match fold f.Qec_ast.logical with Lit j -> Some (f, j) | _ -> None)
            tgt
        in
        match (labelled_members fn, fn.Qec_ast.fsrc, fold fn.Qec_ast.flo) with
        | Some members, Some src, Lit flo
          when letter <> Qppm_ast.Y
               && List.for_all
                    (fun (f : Qec_ast.lfactor) ->
                      f.Qec_ast.lkind = letter && f.Qec_ast.lsel = None && is_port f)
                    tgt
               && List.for_all (fun x -> x <> None) fixed -> (
            match extractor_for e letter with
            | Some x
              when List.for_all (fun (_, _, j) -> j < x.Lp_extractor.labels) members
                   && List.for_all (function Some (_, j) -> j < x.Lp_extractor.labels | None -> false) fixed
              ->
                let fixed = List.filter_map Fun.id fixed in
                let r = rounds_of e in
                require_width "canonical surgery ancilla" m.manc (Lit 1);
                require_width "canonical surgery check workspace" m.mcheck_anc (Lit (2 * r));
                require_width "canonical surgery outcomes" m.mout (Lit (2 * r));
                let ne = Array.length x.Lp_extractor.edges and ng = Array.length x.Lp_extractor.guards in
                (* the slots: the fixed factors' blocks in the product's order, then the members' blocks upwards *)
                let fixed_blocks =
                  List.fold_left
                    (fun acc ((f : Qec_ast.lfactor), j) ->
                      let k = Polynomial_forms.canon_key f.Qec_ast.patch in
                      if List.mem_assoc k acc then
                        List.map
                          (fun (k', (f', js)) -> if k' = k then (k', (f', js @ [ j ])) else (k', (f', js)))
                          acc
                      else acc @ [ (k, (f, [ j ])) ])
                    [] fixed
                in
                let blocks = List.sort_uniq compare (List.map (fun (_, b, _) -> b) members) in
                let nfixed = List.length fixed_blocks in
                let ns = nfixed + List.length blocks in
                let cell v = BS (Qppm_ast.C, fold (Add (src, Lit (v - flo)))) in
                let slots =
                  Array.of_list
                    (List.mapi
                       (fun s (_, ((f : Qec_ast.lfactor), js)) ->
                         let js = List.sort_uniq compare js in
                         {
                           xs_factor = { f with Qec_ast.logical = Lit 0 };
                           xs_labels = List.map (fun j -> (j, None)) js;
                           xs_block = None;
                           xs_unit =
                             extractor_unit x ~port:true ~baked:(Some js) ~left:(s > 0) ~right:(s < ns - 1);
                           xs_guards = 0;
                         })
                       fixed_blocks
                    @ List.mapi
                        (fun i b ->
                          let s = nfixed + i in
                          {
                            xs_factor = { fn.Qec_ast.ffactor with Qec_ast.patch = Lit b; logical = Lit 0 };
                            xs_labels =
                              List.filter_map
                                (fun (v, b', j) -> if b' = b then Some (j, Some (cell v)) else None)
                                members;
                            xs_block = Some b;
                            xs_unit =
                              extractor_unit x ~port:false ~baked:None ~left:(s > 0) ~right:(s < ns - 1);
                            xs_guards = i * ng;
                          })
                        blocks)
                in
                Array.iter
                  (fun sl ->
                    if List.mem_assoc sl.xs_unit e.qec_gadgets then
                      refuse "gadget `%s` shadows an extractor's round unit" sl.xs_unit)
                  slots;
                let xg = fresh e "ext" and cells = fresh e "extg" and s = fresh e "rv_s" in
                (* the guards' cells of a slot of members: each the parity of its labels' source cells.  A run of
                   slots is one loop, a trip a slot: a trip writes its slot's cells, which lie together, and reads
                   source cells (a loop a guard would write every slot's cell of one guard, cells a slot's width
                   apart, which the scheduler and the VM read as one range) *)
                let per =
                  Array.of_list
                    (List.map
                       (fun b ->
                         List.sort compare
                           (List.filter_map
                              (fun (v, b', j) -> if b' = b then Some (j, v - flo) else None)
                              members))
                       blocks)
                in
                let barr = Array.of_list blocks in
                let nm = Array.length barr in
                let step i =
                  if barr.(i + 1) <> barr.(i) + 1 || List.map fst per.(i) <> List.map fst per.(i + 1) then
                    None
                  else
                    match
                      List.sort_uniq compare (List.map2 (fun (_, a) (_, b) -> b - a) per.(i) per.(i + 1))
                    with
                    | [ d ] -> Some d
                    | _ -> None
                in
                let rec runs_from i acc =
                  if i >= nm then List.rev acc
                  else
                    let rec extend j d =
                      if j + 1 >= nm then (j, d)
                      else
                        match (step j, d) with
                        | Some d', None -> extend (j + 1) (Some d')
                        | Some d', Some d0 when d' = d0 -> extend (j + 1) d
                        | _ -> (j, d)
                    in
                    (* the first slot of the product is no part of a run: no bridge comes before it *)
                    let j, d = if nfixed + i = 0 then (i, None) else extend i None in
                    runs_from (j + 1) ((i, j - i + 1, Option.value ~default:0 d) :: acc)
                in
                let member_runs = runs_from 0 [] in
                let guards =
                  List.concat_map
                    (fun (i0, len, d) ->
                      let any = match per.(i0) with (_, o) :: _ -> o | [] -> 0 in
                      let offsets ls = List.filter_map (fun j -> List.assoc_opt j per.(i0)) ls in
                      if len = 1 then
                        Array.to_list
                          (Array.mapi
                             (fun g ls ->
                               source_parity e ~base:src ~any (offsets ls)
                                 (BI (cells, Lit ((i0 * ng) + g), Lit 1)))
                             x.Lp_extractor.guards)
                      else begin
                        let t = fresh e "rv_slot" in
                        Hashtbl.replace independent_binders t ();
                        let at o =
                          if d >= 0 then Add (Lit o, Mul (Lit d, Var t))
                          else Sub (Lit o, Mul (Lit (-d), Var t))
                        in
                        [
                          For
                            ( t,
                              Lit 0,
                              Lit len,
                              seq_all
                                (Array.to_list
                                   (Array.mapi
                                      (fun g ls ->
                                        source_parity ~at e ~base:src ~any (offsets ls)
                                          (BI
                                             ( cells,
                                               fold (Add (Lit ((i0 * ng) + g), Mul (Lit ng, Var t))),
                                               Lit 1 )))
                                      x.Lp_extractor.guards)) );
                        ]
                      end)
                    member_runs
                in
                (* the helper's own check, a round: outcome bit 1 *)
                let gh, oh = anc_group e m.manc and gc, oc = anc_group e m.mcheck_anc in
                let helper = QG (gh, oh) in
                let c1 = QG (gc, fold (Add (oc, Add (Mul (Var s, Lit 2), Lit 1)))) in
                let out j = BQ (Rec, fold (Add (m.mout.lo, Add (Mul (Var s, Lit 2), Lit j))), Lit 1) in
                let helper_rounds =
                  For
                    ( s,
                      Lit 0,
                      Lit r,
                      seq_all
                        [ Op (G1 ("H", c1)); Op (G2 ("CNOT", c1, helper)); Op (Meas (Sys_ast.BX, c1, out 1)) ]
                    )
                in
                e.seam <-
                  Some
                    {
                      helper;
                      parity = BQ (Rec, fold (Add (m.mout.lo, Lit (2 * (r - 1)))), Lit 2);
                      target = tgt;
                      mname = Some m.mname;
                      fan = m.Qec_ast.mfan;
                      more_helpers = [];
                      lattice = None;
                    };
                let xm =
                  {
                    xm_ext = x;
                    xm_slots = slots;
                    xm_group = xg;
                    xm_cells = cells;
                    xm_rounds = r;
                    xm_out = m.mout;
                    xm_binder = s;
                    xm_runs = List.map (fun (i0, len, d) -> (nfixed + i0, len, d)) member_runs;
                    xm_syn = None;
                  }
                in
                Hashtbl.replace extractor_merges (e.unit_name, m.mname) xm;
                let opened =
                  seq_all
                    (Def (xg, Lit ((ns * ne) + ns - 1), GPhys)
                     :: (if blocks = [] then [] else [ IDef (cells, Lit (List.length blocks * ng), Rec) ])
                    @ guards @ [ helper_rounds ])
                in
                extractor_emitted :=
                  {
                    xe_unit = e.unit_name;
                    xe_name = m.mname;
                    xe_merge = xm;
                    xe_open = opened;
                    xe_rounds = Skip;
                    xe_split = Skip;
                    xe_binders = [ s ];
                  }
                  :: !extractor_emitted;
                Some opened
            | _ -> None)
        | _ -> None)
    | _ -> None

(* the statements of the merge [name] of this unit, as emitted *)
let extractor_record (e : env) (name : string) : ext_emitted =
  List.find (fun x -> x.xe_unit = e.unit_name && x.xe_name = name) !extractor_emitted

let expand_extractor_extract (e : env) (rounds : idx) (st : Qec_ast.extract_site) : prog option =
  match e.seam with
  | Some { mname = Some name; fan = Some fn; target; _ }
    when st.Qec_ast.eblk.Qec_ast.fam = name && Hashtbl.mem extractor_merges (e.unit_name, name) ->
      let xm = Hashtbl.find extractor_merges (e.unit_name, name) in
      let x = xm.xm_ext in
      if xm.xm_syn <> None then refuse "%s: the merge `%s` is extracted twice" e.unit_name name;
      let r =
        match fold rounds with
        | Lit r when r = xm.xm_rounds -> r
        | r ->
            refuse "%s: the merge `%s` is extracted over %s rounds, measured over %d" e.unit_name name (pp r)
              xm.xm_rounds
      in
      if st.Qec_ast.ephase <> None then
        refuse "%s: a check phase on the extraction of a merge measured by an extractor" e.unit_name;
      let plan =
        match
          Qec_extraction_targets.resolve ~data_family:e.data_family ~last_name:(Some name)
            ~last_parents:(Some target) (Some st)
        with
        | Ok p -> p
        | Error m -> refuse "%s" m
      in
      let parents, nparents = Qec_extraction_targets.slots plan in
      let plo, nb =
        match st.Qec_ast.erange with
        | Some (fam, b) when fam = fn.Qec_ast.ffactor.Qec_ast.lfam -> (
            match (fold b.Qec_ast.lo, fold b.Qec_ast.hi) with
            | Lit lo, Lit hi when hi > lo -> (lo, hi - lo)
            | _ ->
                refuse
                  "%s: the extraction of a merge measured by an extractor names its members' blocks by a \
                   literal range"
                  e.unit_name)
        | _ ->
            refuse "%s: the extraction of a merge measured by an extractor is `over` its members' blocks"
              e.unit_name
      in
      let per = per_round e in
      let nparents =
        match fold nparents with
        | Lit k -> k
        | _ -> refuse "%s: the extraction's parent blocks are not a literal count" e.unit_name
      in
      require_width "extraction syndrome band" st.Qec_ast.edst (Lit ((nparents + nb) * r * per));
      let work = fresh e "w" in
      let wdef =
        match st.Qec_ast.eanc with
        | Some b ->
            require_width "extraction workspace band" b (Lit ((nparents + nb) * r * per));
            Def (work, width_of b, GFrame)
        | None -> Def (work, Lit ((nparents + nb) * r * per), GFrame)
      in
      let cbase = fold (Add (qframe e Syn, st.Qec_ast.edst.Qec_ast.lo)) in
      (* a slot's place among the blocks of the declared band *)
      let prefix_of (sl : ext_slot) =
        match sl.xs_block with
        | Some b ->
            if b < plo || b >= plo + nb then
              refuse "%s: block %d of the product is outside the extraction's range" e.unit_name b;
            nparents + (b - plo)
        | None -> (
            match
              List.find_opt
                (fun ((f : Qec_ast.lfactor), _, _) ->
                  is_port f = is_port sl.xs_factor
                  && Polynomial_forms.canon_key f.Qec_ast.patch
                     = Polynomial_forms.canon_key sl.xs_factor.Qec_ast.patch)
                parents
            with
            | Some (_, first, prefix) -> (
                match (fold first, fold prefix) with
                | Lit 1, Lit p -> p
                | _ ->
                    refuse "%s: a fixed factor's block is not a present parent of the extraction" e.unit_name)
            | None -> refuse "%s: a fixed factor's block is no parent of the extraction" e.unit_name)
      in
      let ns = Array.length xm.xm_slots in
      let ne = Array.length x.Lp_extractor.edges in
      let extra = Lp_extractor.vertices x + Array.length x.Lp_extractor.flux in
      let syn = fresh e "exts" and rr = fresh e "rv_r" in
      xm.xm_syn <- Some syn;
      let band = Var (base_var xm.xm_group) in
      let call s (sl : ext_slot) =
        let p = prefix_of sl in
        Call
          ( sl.xs_unit,
            [
              block_base e sl.xs_factor;
              fold (Add (band, Lit (s * ne)));
              fold (Add (cbase, Add (Lit (p * r * per), Mul (Var rr, Lit per))));
              fold (Add (band, Lit ((ns * ne) + ns - 1)));
            ]
            @ (if s > 0 then [ fold (Add (band, Lit ((ns * ne) + s - 1))) ] else [])
            @ (if s < ns - 1 then [ fold (Add (band, Lit ((ns * ne) + s))) ] else [])
            @ [ fold (Add (Var (base_var syn), Add (Lit (s * r * extra), Mul (Var rr, Lit extra)))) ]
            @
            if sl.xs_block <> None then [ fold (Add (Var (base_var xm.xm_cells), Lit sl.xs_guards)) ] else []
          )
      in
      (* the blocks of the range that hold no member, and the parents that are no slot: their own rounds *)
      let taken = Array.to_list (Array.map prefix_of xm.xm_slots) in
      let helper_of f = round_helper_name ~port:(is_port f) None in
      let plain f p =
        let helper = helper_of f in
        use_helper e helper;
        Call
          ( helper,
            [
              block_base e f;
              fold (Add (Var (base_var work), Mul (Add (Mul (Var rr, Lit (nparents + nb)), Lit p), Lit per)));
              fold (Add (cbase, Add (Lit (p * r * per), Mul (Var rr, Lit per))));
            ] )
      in
      let others =
        List.filter_map
          (fun ((f : Qec_ast.lfactor), first, prefix) ->
            match (fold first, fold prefix) with
            | Lit 1, Lit p when not (List.mem p taken) -> Some (plain f p)
            | Lit 1, Lit _ | Lit 0, _ -> None
            | _ -> refuse "%s: a parent block of the extraction is present under a condition" e.unit_name)
          parents
        @ List.filter_map
            (fun i ->
              let p = nparents + i in
              if List.mem p taken then None
              else Some (plain { fn.Qec_ast.ffactor with Qec_ast.patch = Lit (plo + i); logical = Lit 0 } p))
            (List.init nb Fun.id)
      in
      (* Two neighbouring slots' units both hold their bridge in the round's route, so one follows the other; the
         even slots are called first and the odd ones after them, and no slot waits for more than its neighbours *)
      let calls = Array.to_list (Array.mapi call xm.xm_slots) in
      let alternate =
        List.filteri (fun s _ -> s mod 2 = 0) calls @ List.filteri (fun s _ -> s mod 2 = 1) calls
      in
      let rounds_loop = For (rr, Lit 0, Lit r, seq_all (alternate @ others)) in
      (* the invented band's decode, a slot a job, then each round's outcome: the parity of its vertex checks *)
      let nv = Lp_extractor.vertices x in
      let pv = fresh e "rv_extp" in
      let tail =
        seq_all
          (List.init ns (fun s ->
               Op (Decode (Lit r, [ BI (syn, Lit (s * r * extra), Lit (r * extra)) ], None)))
          @ [
              For
                ( xm.xm_binder,
                  Lit 0,
                  Lit r,
                  Op
                    (Parity
                       ( pv,
                         Lit ns,
                         Lit 1,
                         [
                           BI
                             ( syn,
                               fold (Add (Mul (Var pv, Lit (r * extra)), Mul (Var xm.xm_binder, Lit extra))),
                               Lit nv );
                         ],
                         BQ (Rec, fold (Add (xm.xm_out.Qec_ast.lo, Mul (Var xm.xm_binder, Lit 2))), Lit 1),
                         Lit (ns * nv) )) );
            ])
      in
      let emitted = seq_all [ wdef; IDef (syn, Lit (ns * r * extra), Rec); rounds_loop; tail ] in
      let record = extractor_record e name in
      record.xe_rounds <- emitted;
      record.xe_binders <- rr :: record.xe_binders;
      Some emitted
  | _ -> None

let expand_extractor_split (e : env) (name : string option) : prog =
  match
    Option.bind name (fun n ->
        Option.map (fun xm -> (n, xm)) (Hashtbl.find_opt extractor_merges (e.unit_name, n)))
  with
  | None -> Skip
  | Some (name, xm) ->
      Hashtbl.remove extractor_merges (e.unit_name, name);
      if xm.xm_syn = None then refuse "%s: the merge `%s` is split before its extraction" e.unit_name name;
      let x = xm.xm_ext in
      let ns = Array.length xm.xm_slots and ne = Array.length x.Lp_extractor.edges in
      let width = (ns * ne) + ns - 1 in
      let ro = fresh e "extr" and bg = fresh e "extb" and tg = fresh e "extt" and v = fresh e "rv_read" in
      let reads =
        For (v, Lit 0, Lit width, Op (Meas (Sys_ast.BZ, QG (xm.xm_group, Var v), BI (ro, Var v, Lit 1))))
      in
      let decode = Op (Decode (Lit 1, [ BI (ro, Lit 0, Lit width) ], None)) in
      let paths = Lp_extractor.paths x ~root:extractor_bridge_vertex in
      let sites = Lp_extractor.conjugate_sites x in
      let letter = x.Lp_extractor.letter in
      let ng = Array.length x.Lp_extractor.guards in
      (* The corrections.  The path from the first slot's bridging vertex to a vertex of slot s is the bridges
         before s, then the path inside s: a record a slot for the parity of the first (`bg`), a record a slot
         and vertex for the second (`tg`), and for each logical and each site its conjugate meets the logical's
         row twice, under the site's guard and each of the two records.  A run of slots is one loop, a trip a
         slot: its trips are on different blocks and write records that lie together. *)
      let vs =
        List.sort_uniq compare
          (List.filter (fun v -> paths.(v) <> []) (List.concat_map (List.map fst) (Array.to_list sites)))
      in
      let nvt = max 1 (List.length vs) in
      let vi v =
        let rec go i = function [] -> assert false | w :: r -> if w = v then i else go (i + 1) r in
        go 0 vs
      in
      let before =
        if ns < 2 then []
        else begin
          let sv = fresh e "rv_slot" in
          Hashtbl.replace independent_binders sv ();
          [
            For
              ( sv,
                Lit 1,
                Lit ns,
                Op
                  (Parity
                     ( fresh e "rv_parity",
                       Lit 1,
                       Lit 1,
                       [ BI (ro, Lit (ns * ne), Var sv) ],
                       BI (bg, Var sv, Lit 1),
                       Var sv )) );
          ]
        end
      in
      (* the statements of the slots [s0, s0 + len): [slot] the slot as an index, [guard] a guard's cell or its
         value, [factor] a logical's row on the slot's block *)
      let group ~(slot : idx) ~(guard : int -> [ `Cell of band | `Value of bool ])
          ~(factor : int -> Qec_ast.lfactor) : prog list =
        let wrap p = p in
        let inside =
          List.map
            (fun v ->
              wrap
                (parity_of_bits ~sparse:true e
                   ~at:(fun k len -> BI (ro, fold (Add (Mul (slot, Lit ne), k)), len))
                   paths.(v)
                   (BI (tg, fold (Add (Mul (slot, Lit nvt), Lit (vi v))), Lit 1))))
            vs
        in
        let frame i (records : band list) =
          let f = factor i in
          check_family e f;
          let port = is_port f in
          let code = factor_code e f in
          let helper = frame_name ?tag:(code_tag code) letter ~port [] in
          need_helper (lazy (frame_helper code letter ~port [])) helper;
          wrap (Guard (records, Call (helper, [ Lit i; block_base e f ])))
        in
        let frames =
          List.concat
            (Array.to_list
               (Array.mapi
                  (fun i l ->
                    List.concat_map
                      (fun (v, g) ->
                        match guard g with
                        | `Value false -> []
                        | c ->
                            let cell = match c with `Cell b -> [ b ] | `Value _ -> [] in
                            (if paths.(v) = [] then []
                             else
                               [
                                 frame i (BI (tg, fold (Add (Mul (slot, Lit nvt), Lit (vi v))), Lit 1) :: cell);
                               ])
                            @ if fold slot = Lit 0 then [] else [ frame i (BI (bg, slot, Lit 1) :: cell) ])
                      l)
                  sites))
        in
        inside @ frames
      in
      let fixed_groups =
        List.concat
          (Array.to_list
             (Array.mapi
                (fun s (sl : ext_slot) ->
                  match sl.xs_block with
                  | Some _ -> []
                  | None ->
                      let value =
                        Lp_extractor.guard_values x
                          (Array.init x.Lp_extractor.labels (fun i -> List.mem_assoc i sl.xs_labels))
                      in
                      group ~slot:(Lit s)
                        ~guard:(fun g -> `Value value.(g))
                        ~factor:(fun i -> { sl.xs_factor with Qec_ast.logical = Lit i; lkind = letter }))
                xm.xm_slots))
      in
      let run_groups =
        List.concat_map
          (fun (s0, len, _) ->
            let sl = xm.xm_slots.(s0) in
            if len = 1 then
              group ~slot:(Lit s0)
                ~guard:(fun g -> `Cell (BI (xm.xm_cells, Lit (sl.xs_guards + g), Lit 1)))
                ~factor:(fun i -> { sl.xs_factor with Qec_ast.logical = Lit i; lkind = letter })
            else begin
              let t = fresh e "rv_slot" in
              Hashtbl.replace independent_binders t ();
              let outer = e.loops in
              e.loops <- (t, Lit 0, Lit len) :: outer;
              Fun.protect
                ~finally:(fun () -> e.loops <- outer)
                (fun () ->
                  [
                    For
                      ( t,
                        Lit 0,
                        Lit len,
                        seq_all
                          (group
                             ~slot:(Add (Lit s0, Var t))
                             ~guard:(fun g ->
                               `Cell
                                 (BI
                                    ( xm.xm_cells,
                                      fold (Add (Lit (sl.xs_guards + g), Mul (Lit ng, Var t))),
                                      Lit 1 )))
                             ~factor:(fun i ->
                               {
                                 sl.xs_factor with
                                 Qec_ast.patch = fold (Add (sl.xs_factor.Qec_ast.patch, Var t));
                                 logical = Lit i;
                                 lkind = letter;
                               })) );
                  ])
            end)
          xm.xm_runs
      in
      (* The two groups of parities are defined before the readout band, so that they lie below it: a parity over
         a path reads the band by offsets of a listing table, a read whose upper end the scheduler does not
         evaluate, and it would follow every write above the band's base *)
      let groups = (if ns < 2 then [] else [ IDef (bg, Lit ns, Rec) ]) @ [ IDef (tg, Lit (ns * nvt), Rec) ] in
      let emitted =
        seq_all (groups @ (IDef (ro, Lit width, Rec) :: reads :: decode :: before) @ fixed_groups @ run_groups)
      in
      (extractor_record e name).xe_split <- emitted;
      emitted

let () =
  extractor_merge := expand_extractor_merge;
  extractor_extract := expand_extractor_extract;
  extractor_split := expand_extractor_split

let reset () =
  extractors := false;
  Hashtbl.reset extractor_merges;
  extractor_certs := [];
  extractor_emitted := [];
  Hashtbl.reset extractor_tables
