(* S6 — resolution, VQEC → VQECᴿ.  docs/design/QPPM_TO_QEC_PASSES.md §8.4.

   One job: def-use.  Every record read and port operand is resolved to the definition that
   reaches it; every defining leaf gets a label.  No cursor, band or block exists here.

     Δ ⊢ Measure ō → s  ⇒  Measure@ℓ ō' [store]  ⊣ Δ[s ↦ ℓ]                 [R-Measure]
     lookup s Δ = d      ⟹  CondFrame s ō ⇒ CondFrame d ō'                    [R-Read]
     s.reg kept          ⟹  CondFrame s ō ⇒ CondFrame (src s) ō'              [R-ReadSrc]
     when, for, fordown, if, call: R1's last-writer discipline, with every band replaced by the
     definition it would name (`Lift`, `At`, `Rename`, `Via`).

   The rules are R1's resolution (`Record_exports.match_export`, `lift_exports`, `of_csite`,
   `anc_lookup`, `loop_entry`, `lift_loop_anc`), which never read a band: a band is only payload
   the lookup carries.  Two differences are invisible in the output:

   - a loop export's binder is renamed at every call, to a name no other definition uses (R1
     renames only when a caller expression mentions it, which needs the caller's cursor);
   - nothing raises.  A refusal is data at its position (`Lower_ssa`), raised by S7 in its walk,
     and a read needing a register that is not kept is `Need`, so S7 requests the register only
     for reads R1's walk would reach. *)

open Gexpr
module L = Lower_ssa
module V = Lower_ir

(** Resolution state. A sub-context is a copy ([{ st with ... }]); what flows back to the enclosing context is
    written back explicitly, as in R1. *)
type state = {
  mutable slots : (string * L.def) list (* R1 [c_slots], last writer first *);
  mutable exports : L.export list (* R1 [c_exports], last writer first *);
  binders : (string * idx * idx) list (* R1 [c_binders] *);
  mutable ports : L.port_export list (* R1 [anc_env], last writer first *);
  kept : Qppm_ast.creg list (* registers kept in the source record register *);
  effects : Qppm_effects.table;
  labels : int ref (* leaf, loop, call and preparation labels *);
}

let label (st : state) =
  let l = !(st.labels) in
  incr st.labels;
  l

(** What resolution needs from a lowered callee. *)
type callee = { parameters : string list; exports : L.export list; ports : L.port_export list }

(* Renamed export binders: unique within one compilation, and reserved, so no source name and
   no other definition's binder can capture them. *)
let renamed = ref 0

let fresh_binder () =
  let n = !renamed in
  incr renamed;
  Printf.sprintf "rv_export%d" n

let attempt f =
  match f () with
  | x -> Ok x
  | exception (Lowering_context.Refuse1 _ as e) -> Error e
  | exception (Gexpr.Refused _ as e) -> Error e

(* Records *)

(** R-Measure's binding: the slot now holds leaf [l]'s value (R1 [bind_slot]). A slot that does not convert
    binds nothing; S7 raises its refusal where R1 binds. *)
let bind (st : state) (s : Qppm_ast.csite) (d : L.def) : L.slot =
  match attempt (fun () -> (Record_exports.slot_key s, fold (of_gexpr s.cidx))) with
  | Error e -> Error e
  | Ok (key, esrc) ->
      st.slots <- (key, d) :: st.slots;
      st.exports <-
        {
          L.esrc;
          esrc_reg = s.creg;
          emaybe_written = false;
          eopaque = false;
          eunsupported_escape = None;
          ebnd = None;
          edef = d;
          eouter = [];
        }
        :: st.exports;
      Ok esrc

(* the extremes of an index range over a loop *)
let close bounds (v, lo, hi) =
  match bounds with
  | None -> None
  | Some (l, h) -> (
      match (Gexpr.extremes ~v ~lo ~hi l, Gexpr.extremes ~v ~lo ~hi h) with
      | Some (l', _), Some (_, h') -> Some (l', h')
      | _ -> None)

(* an export's slot as a writer: over its loop, then the loops it left, innermost first, then the
   reader's *)
let source_range (binders : (string * idx * idx) list) (e : L.export) =
  let source =
    match e.ebnd with None -> Some (e.esrc, e.esrc) | Some b -> close (Some (e.esrc, e.esrc)) b
  in
  let source = List.fold_left close source (List.rev e.eouter) in
  List.fold_left close source binders

(* a read's slot over the reader's loops *)
let target_range (binders : (string * idx * idx) list) (read : idx) =
  List.fold_left close (Some (read, read)) binders

(* [a] as a symbolic base plus a number: comparisons of two such with one base are numbers *)
let based (a : idx) : idx * int =
  match fold a with Lit n -> (Lit 0, n) | Add (b, Lit n) | Add (Lit n, b) -> (b, n) | b -> (b, 0)

let after a b =
  let ba, na = based a and bb, nb = based b in
  if ba = bb then nb + 1 <= na else Nat_inequality.le (Add (b, Lit 1)) a

(* the decision of [may_alias] from the two ranges *)
let ranges_alias source target =
  match (source, target) with Some (sl, sh), Some (tl, th) -> not (after sl th || after tl sh) | _ -> true

(** R1 [export_may_alias]: an uncertain newest writer blocks an older binding unless range separation is
    proven. *)
let may_alias (binders : (string * idx * idx) list) (read : idx) (e : L.export) : bool =
  if e.eopaque then true
  else
    let separated = e.ebnd = None && (after e.esrc read || after read e.esrc) in
    if separated then false else ranges_alias (source_range binders e) (target_range binders read)

(** R1 [export_selector]: the definition an export gives a read, if it names that slot. *)
let selector (binders : (string * idx * idx) list) (reg : Qppm_ast.creg) (read : idx) (e : L.export) :
    L.def option =
  let n x = norm (fold x) in
  if reg <> e.esrc_reg || e.eopaque || Option.is_some e.eunsupported_escape then None
  else
    match e.ebnd with
    | None -> if n read = n e.esrc then Some e.edef else None
    | Some (v, lo, hi) -> (
        let at k = n (subst_idx [ (v, k) ] e.esrc) in
        let s0 = at (Lit 0) in
        match Record_exports.export_step v e.esrc with
        | Some st ->
            let kv = fold (Div (fold (Sub (read, s0)), Lit st)) in
            let checked candidate =
              if at candidate = n read && Record_exports.idx_in_range binders candidate lo hi then
                Some candidate
              else None
            in
            let selected =
              match checked kv with
              | Some _ as found -> found
              | None -> List.find_map (fun (name, _, _) -> checked (Var name)) binders
            in
            Option.map (fun chosen -> L.At ([ (v, chosen) ], e.edef)) selected
        | None -> None)

(** R1 [source_register_read]: the cell of a kept register, else a request for it. *)
let source_register (st : state) (reg : Qppm_ast.creg) (read : idx) (why : string) : L.read =
  if List.mem reg st.kept then L.Src (reg, read)
  else L.Need (reg, Printf.sprintf "%s; the read needs the source record register" why)

(** R1 [match_export]. *)
let match_export (st : state) (reg : Qppm_ast.creg) (read : idx) (e : L.export) : L.read option =
  let result = selector st.binders reg read e in
  if reg = e.esrc_reg && result = None && may_alias st.binders read e then
    Some
      (source_register st reg read
         (Printf.sprintf
            "source outcome %s[%s] may alias a newer write (%s); selecting its latest value requires proven \
             index separation or last-writer/SSA phi resolution"
            (Qppm_ast.creg_pretty reg) (pp read)
            (match e.eunsupported_escape with
            | Some why -> (
                why ^ "; writer " ^ pp e.esrc
                ^
                match e.ebnd with
                | None -> ""
                | Some (v, lo, hi) -> " with " ^ pp lo ^ " <= " ^ v ^ " < " ^ pp hi)
            | None -> (
                if e.ebnd = None then "source index " ^ pp e.esrc
                else
                  "trip membership or source-index inversion is unproved for writer " ^ pp e.esrc
                  ^
                  match e.ebnd with
                  | None -> ""
                  | Some (v, lo, hi) -> " with " ^ pp lo ^ " <= " ^ v ^ " < " ^ pp hi))))
  else if Option.is_some result && e.emaybe_written then
    Some
      (source_register st reg read
         (Printf.sprintf
            "source outcome %s[%s] may be unwritten because its latest producer is runtime-guarded; reading \
             it outside that guard requires SSA phi/old-value selection"
            (Qppm_ast.creg_pretty reg) (pp read)))
  else Option.map (fun d -> L.Def d) result

(** R1 [of_csite]: the last writer among the exports, else this unit's slot table, else the register. *)
let of_csite (st : state) (s : Qppm_ast.csite) : L.read =
  match attempt (fun () -> fold (of_gexpr s.cidx)) with
  | Error e -> L.Fail e
  | Ok read -> (
      if Local_plan.uses_source_bindings () && List.mem s.creg st.kept then L.Src (s.creg, read)
      else
        match List.find_map (fun e -> match_export st s.creg read e) st.exports with
        | Some r -> r
        | None -> (
            match List.assoc_opt (Record_exports.slot_key s) st.slots with
            | Some d -> L.Def d
            | None ->
                if List.mem s.creg st.kept then L.Src (s.creg, read)
                else
                  L.Need
                    ( s.creg,
                      Printf.sprintf
                        "%s[%s] is read but no statement of this unit writes it before the read; %s"
                        (Qppm_ast.creg_pretty s.creg) (pp read) "the read needs the source record register" ))
      )

(** R1 [read_record]: a conditional frame's or guard's read. *)
let read_record (st : state) (s : Qppm_ast.csite) : L.read =
  if List.mem s.creg st.kept then
    match attempt (fun () -> fold (of_gexpr s.cidx)) with
    | Ok read -> L.Src (s.creg, read)
    | Error e -> L.Fail e
  else of_csite st s

(** R1 [lift_exports]: carry a loop body's exports [sub] up to [st], each now defined as its trip's definition
    lifted out of loop [l] (or its final trip's). *)
let lift_exports ?unsupported ?(last = false) (st : state) (sub : state) l v lo hi =
  let fresh =
    let n = List.length sub.exports - List.length st.exports in
    if n <= 0 then [] else List.filteri (fun i _ -> i < n) sub.exports
  in
  let fresh = if fold (Sub (hi, lo)) = Lit 0 then [] else fresh in
  let fixed_footprint (e : L.export) =
    (not e.emaybe_written) && (not e.eopaque) && e.eunsupported_escape = None
    && (not (mentions v e.esrc))
    &&
    match e.ebnd with
    | None -> true
    | Some (inner, lower, upper) -> inner <> v && (not (mentions v lower)) && not (mentions v upper)
  in
  let final_iteration =
    (unsupported = None || last)
    && Record_exports.idx_in_range st.binders lo lo hi
    && List.for_all fixed_footprint fresh
  in
  let range_binders = (v, lo, hi) :: st.binders in
  let multiple_trips = match fold (Sub (hi, lo)) with Lit n -> n > 1 | _ -> true in
  (* each export's normal form and ranges once (a loop of many exports compares every pair: the
     program body of IonQ's whole program), then every pair from them, as [may_alias] decides it *)
  let keyed =
    List.map
      (fun (e : L.export) ->
        let as_writer = { e with ebnd = Some (v, lo, hi) } in
        let key = norm (fold e.esrc) in
        ( e,
          (Hashtbl.hash key, key),
          lazy (if e.eopaque then None else source_range range_binders as_writer),
          lazy (target_range range_binders e.esrc) ))
      fresh
  in
  (* two keys differ when their hashes do, else when they are not equal *)
  let differ (h, k) (h', k') = h <> h' || k <> k' in
  let rec order_safe = function
    | [] -> []
    | (e, key, source, _) :: older ->
        let cross_trip_alias =
          multiple_trips
          && List.exists
               (fun ((earlier : L.export), key', _, target) ->
                 e.L.esrc_reg = earlier.esrc_reg && differ key key'
                 && (e.eopaque || ranges_alias (Lazy.force source) (Lazy.force target)))
               older
        in
        let e =
          if cross_trip_alias then
            {
              e with
              eunsupported_escape =
                Some "overlapping loop exports require iteration-before-body last-writer selection";
            }
          else e
        in
        e :: order_safe older
  in
  let fresh = if final_iteration then fresh else order_safe keyed in
  st.exports <-
    List.map
      (fun (e : L.export) ->
        if final_iteration then { e with edef = L.Lift (l, true, e.edef) }
        else
          {
            e with
            edef = L.Lift (l, false, e.edef);
            eunsupported_escape =
              (match (unsupported, e.eunsupported_escape, e.ebnd) with
              | Some why, _, _ | _, Some why, _ -> Some why
              | _, _, Some _ -> Some "nested loop output has no single-trip export"
              | _, _, None ->
                  if Record_exports.export_step v e.esrc = None then Some "constant or non-affine source slot"
                  else None);
            ebnd = (match e.ebnd with Some _ -> e.ebnd | None -> Some (v, lo, hi));
            eouter = (match e.ebnd with Some _ -> (v, lo, hi) :: e.eouter | None -> e.eouter);
          })
      fresh
    @ st.exports

(* Ports *)

(** R1 [lift_loop_anc]: a loop's or branch's preparations leave it as barriers. *)
let lift_ports ?entry (st : state) (sub : state) lo hi =
  let entry = match entry with None -> st | Some snapshot -> snapshot in
  if fold (Sub (hi, lo)) <> Lit 0 then begin
    let fresh_count = List.length sub.ports - List.length entry.ports in
    let fresh = List.filteri (fun i _ -> i < fresh_count) sub.ports in
    let uncertain = function
      | L.PreparedPort (e, _) | L.UncertainPort (Some e, _) ->
          L.UncertainPort
            ( (match fold e with Lit _ as e -> Some e | _ -> None),
              "escaping loop/branch preparation requires last-iteration or guarded state selection" )
      | L.UncertainPort (None, why) -> L.UncertainPort (None, why)
    in
    st.ports <- List.map uncertain fresh @ st.ports
  end

(** R1 [anc_lookup]: the block the slot's latest preparation defines. *)
let port_lookup (st : state) (e : idx) : (L.pdef, exn) result =
  let e = norm (fold e) in
  (* or a common term plus two different numbers, the terms equal as natural arithmetic with
     commutative sums and products (`37*i` and `i*37 + 2` are two ports of one preparation) *)
  let split = function Add (a, Lit k) -> (a, k) | Lit k -> (Lit 0, k) | a -> (a, 0) in
  let disjoint x y =
    let positive = function Lit n -> n > 0 | _ -> false in
    positive (fold (Sub (x, y)))
    || positive (fold (Sub (y, x)))
    ||
    let (a, k), (b, l) = (split x, split y) in
    k <> l && try Index_equivalence.equal a b with Refused _ -> false
  in
  let refuse fmt = Printf.ksprintf (fun s -> Error (Lowering_context.Refuse1 s)) fmt in
  let rec lookup = function
    | [] ->
        refuse
          "source ancilla anc[%s] has no prepared logical port in this scope; importing a caller's \
           preparation requires an explicit port binding"
          (pp e)
    | L.PreparedPort (source, pd) :: rest ->
        let source = norm (fold source) in
        if source = e then Ok pd
        else if disjoint source e then lookup rest
        else
          refuse
            "source ancilla anc[%s] may alias a newer preparation anc[%s]; selecting its latest logical port \
             requires an explicit alias/state selection"
            (pp e) (pp source)
    | L.UncertainPort (source, why) :: rest -> (
        match source with
        | Some source when disjoint (norm (fold source)) e -> lookup rest
        | _ -> refuse "source ancilla anc[%s]: %s" (pp e) why)
  in
  lookup st.ports

(** One operand, in R1 [of_factor]'s order: the record selector, then the port. *)
let operand (st : state) : V.operand -> L.operand = function
  | V.Bad m -> L.Bad (L.Fail (Lowering_context.Refuse1 m))
  | V.Data (f, sel) -> (
      match Option.map (of_csite st) sel with
      | Some ((L.Need _ | L.Fail _) as r) -> L.Bad r
      | r -> L.Data (f, r))
  | V.Unmapped (m, sel) -> (
      match Option.map (of_csite st) sel with
      | Some ((L.Need _ | L.Fail _) as r) -> L.Bad r
      | _ -> L.Bad (L.Fail (Lowering_context.Refuse1 m)))
  | V.Port (e, kind, sel) -> (
      match Option.map (of_csite st) sel with
      | Some ((L.Need _ | L.Fail _) as r) -> L.Bad r
      | r -> ( match port_lookup st e with Ok pd -> L.Port (pd, kind, r) | Error x -> L.Bad (L.Fail x)))

let operands (st : state) ops = List.map (operand st) ops

(* Loops, branches, guards *)

(** R1 [loop_entry]: a trip may find a record or port the previous trip overwrote, so every binding the body
    may write escapes. *)
let loop_entry (st : state) lo hi body : state =
  match fold (Sub (hi, lo)) with
  | Lit n when n <= 1 -> st
  | _ ->
      let writes = Qppm_effects.body (Qppm_effects.lookup st.effects) body in
      let anc, creg, mreg = (writes.ports, writes.c, writes.m) in
      let why = "loop-carried overwrite requires previous-iteration state selection" in
      {
        st with
        ports =
          (if not anc then st.ports
           else
             List.map
               (function
                 | L.PreparedPort (source, _) as entry ->
                     if (Qppm_effects.body ~port:source (Qppm_effects.lookup st.effects) body).ports then
                       L.UncertainPort (Some source, why)
                     else entry
                 | L.UncertainPort _ as e -> e)
               st.ports);
        exports =
          List.map
            (fun (e : L.export) ->
              if (e.esrc_reg = C && creg) || (e.esrc_reg = M && mreg) then
                { e with eunsupported_escape = Some why }
              else e)
            st.exports;
      }

(** A guard's body: its writes are valid inside, uncertain after (R1's guard arm). *)
let guarded (st : state) (body : unit -> 'a) : 'a =
  let exports_before = List.length st.exports in
  let ports_before = List.length st.ports in
  let result = body () in
  let new_exports = List.length st.exports - exports_before in
  st.exports <-
    List.mapi
      (fun i (e : L.export) -> if i >= new_exports then e else { e with emaybe_written = true })
      st.exports;
  let new_ports = List.length st.ports - ports_before in
  st.ports <-
    List.mapi
      (fun i port ->
        if i >= new_ports then port
        else
          match port with
          | L.PreparedPort (source, _) ->
              L.UncertainPort
                (Some source, "runtime-guarded preparation requires guarded lifetime/state selection")
          | L.UncertainPort _ -> port)
      st.ports;
  result

(* Calls *)

(** A callee export in the caller's names, through call [k] (R1's call arm): the binder renamed, the source
    index instantiated at the actuals, the definition routed through [k]. *)
let instantiate_export (cenv : (string * idx) list) (k : int) (e : L.export) : L.export =
  let e =
    match e.ebnd with
    | Some (binder, lo, hi) ->
        let fresh = fresh_binder () in
        let rho = [ (binder, Var fresh) ] in
        {
          e with
          esrc = fold (subst_idx rho e.esrc);
          edef = L.Rename (rho, e.edef);
          ebnd = Some (fresh, lo, hi);
        }
    | None -> e
  in
  (* the loops it left, renamed like [ebnd]'s so that none is a binder of the caller *)
  let e =
    if e.eouter = [] then e
    else
      let rho = List.map (fun (b, _, _) -> (b, Var (fresh_binder ()))) e.eouter in
      let ren w = fold (subst_idx rho w) in
      {
        e with
        esrc = ren e.esrc;
        edef = L.Rename (rho, e.edef);
        ebnd = Option.map (fun (v, lo, hi) -> (v, ren lo, ren hi)) e.ebnd;
        eouter =
          List.map
            (fun (b, lo, hi) -> ((match List.assoc b rho with Var n -> n | _ -> b), ren lo, ren hi))
            e.eouter;
      }
  in
  let inst (w : idx) : idx = fold (subst_idx cenv w) in
  {
    L.esrc = inst e.esrc;
    esrc_reg = e.esrc_reg;
    emaybe_written = e.emaybe_written;
    eopaque = e.eopaque;
    eunsupported_escape = e.eunsupported_escape;
    ebnd = (match e.ebnd with Some (v, lo, hi) -> Some (v, inst lo, inst hi) | None -> None);
    edef = L.Via (k, e.edef);
    eouter = List.map (fun (b, lo, hi) -> (b, inst lo, inst hi)) e.eouter;
  }

let call (st : state) ~(find : string -> callee option) ~(declared : string list) name args data_base : L.prog
    =
  match find name with
  | Some g ->
      if List.length args <> List.length g.parameters then
        L.Stop
          (Lowering_context.Refuse1
             (Printf.sprintf "call `%s`: call interface: %d actual arguments for %d source formals" name
                (List.length args) (List.length g.parameters)))
      else
        let k = label st in
        let cenv = List.combine g.parameters args in
        let inst (w : idx) : idx = fold (subst_idx cenv w) in
        st.exports <- List.map (instantiate_export cenv k) g.exports @ st.exports;
        st.ports <-
          List.map
            (function
              | L.PreparedPort (source, pd) -> L.PreparedPort (inst source, L.PVia (k, pd))
              | L.UncertainPort (source, why) -> L.UncertainPort (Option.map inst source, why))
            g.ports
          @ st.ports;
        L.Call { label = k; name; args; data_base }
  | None ->
      let refuse fmt = Printf.ksprintf (fun s -> L.Stop (Lowering_context.Refuse1 s)) fmt in
      if List.mem name declared then
        match Gadget_table.failure_of name with
        | Some why -> refuse "%s" (Lowering_context.refused_callee name why)
        | None -> refuse "%s" (Lowering_context.cyclic_gadget name)
      else refuse "%s" (Lowering_context.undeclared_gadget name)

(* Complementary arms *)

let consumed = "consumed by a destructive readout"

(** One arm of a complementary pair `when s: A` / `when !s: B` (S-ACCX's routing pairs, read out by
    `dead-port-read`). The arms are exclusive, so a port one arm consumes by a destructive readout is still
    live in the other, as R1 reads out both arms. A consumption inside an arm is tagged with its arm, and the
    opposite arm of the same selector does not see it; after both arms each consumption stands, so a later
    reference is still refused. *)
let arm (st : state) ~(pos : bool) (s : Qppm_ast.csite) (k : unit -> 'a) : 'a =
  let key = Digest.to_hex (Digest.string (Marshal.to_string s [ Marshal.No_sharing ])) in
  let tag p = Printf.sprintf "%s in the `when%s` arm of selector %s" consumed (if p then "" else " !") key in
  let hidden, kept =
    List.partition (function L.UncertainPort (_, why) -> why = tag (not pos) | _ -> false) st.ports
  in
  st.ports <- kept;
  let before = List.length st.ports in
  let result = k () in
  let fresh = List.length st.ports - before in
  st.ports <-
    List.mapi
      (fun i p ->
        match p with
        | L.UncertainPort (src, why) when i < fresh && why = consumed -> L.UncertainPort (src, tag pos)
        | p -> p)
      st.ports
    @ hidden;
  result

(* The walk *)

let rec resolve (st : state) ~find ~declared (p : V.prog) : L.prog =
  let go st p = resolve st ~find ~declared p in
  match p with
  | V.Skip -> L.Skip
  | V.Dead -> L.Dead
  | V.Stop m -> L.Stop (Lowering_context.Refuse1 m)
  | V.Seq (a, b) ->
      (* R-Seq *)
      let a' = go st a in
      let b' = go st b in
      L.Seq (a', b')
  | V.For (v, lo, hi, b, source) ->
      (* R-For *)
      let l = label st in
      let entry = loop_entry st lo hi source in
      let sub = { entry with binders = (v, lo, hi) :: st.binders } in
      let body = go sub b in
      lift_exports st sub l v lo hi;
      lift_ports st sub lo hi;
      L.For { label = l; v; lo; hi; body }
  | V.ForDown (v, hi, b, source) ->
      (* R-ForDown *)
      let l = label st in
      let entry = loop_entry st (Lit 0) hi source in
      let sub = { entry with binders = (v, Lit 0, hi) :: st.binders } in
      let body = go sub b in
      lift_exports ~unsupported:"descending-loop last-writer mapping" ~last:true st sub l v (Lit 0) hi;
      lift_ports st sub (Lit 0) hi;
      L.ForDown { label = l; v; hi; body }
  | V.If (g, x, y) -> (
      (* R-If *)
      match g with
      | Lit 0 -> L.If (g, L.Dead, go st y)
      | Lit 1 -> L.If (g, go st x, L.Dead)
      | _ ->
          let entry = { st with exports = st.exports } in
          let cx = { entry with exports = entry.exports } in
          let x' = go cx x in
          let cy = { entry with exports = entry.exports } in
          let y' = go cy y in
          let exports (sub : state) =
            let count = List.length sub.exports - List.length entry.exports in
            List.filteri (fun i _ -> i < count) sub.exports
            |> List.map (fun (e : L.export) ->
                   {
                     e with
                     eunsupported_escape =
                       (match e.eunsupported_escape with
                       | Some _ as reason -> reason
                       | None -> Some "parameter conditional output requires a phi");
                   })
          in
          st.exports <- exports cx @ exports cy @ entry.exports;
          lift_ports ~entry st cx (Lit 0) (Lit 1);
          lift_ports ~entry st cy (Lit 0) (Lit 1);
          L.If (g, x', y'))
  | V.Call (name, args, data_base) -> call st ~find ~declared name args data_base (* R-Call *)
  | V.Leaf (V.CondFrame (s, ops)) ->
      (* R-Read *)
      let r = read_record st s in
      guarded st (fun () -> L.Leaf (L.CondFrame (r, operands st ops)))
  | V.When (s, body) ->
      (* R-When *)
      let r = read_record st s in
      guarded st (fun () -> L.When (r, arm st ~pos:true s (fun () -> go st body)))
  (* `when !r`: the same reads, writes and bindings as R-Read and R-When; only the polarity
     of the selector differs, and allocation prints it. *)
  | V.Leaf (V.CondFrameNot (s, ops)) ->
      (* R-ReadNot *)
      let r = read_record st s in
      guarded st (fun () -> L.Leaf (L.CondFrameNot (r, operands st ops)))
  | V.WhenNot (s, body) ->
      (* R-WhenNot *)
      let r = read_record st s in
      guarded st (fun () -> L.WhenNot (r, arm st ~pos:false s (fun () -> go st body)))
  | V.Leaf (V.RowFan { ctrl; binder = v; lo; hi; targ; parity; copy }) -> (
      (* R-RowFan *)
      (* R1's `record-fanout` rule: the parities first (the loop of the row's parity, or the copied
         record read with the binder in scope), then the fan-out's operands *)
      let parity = Option.map (go st) parity in
      let copy =
        Option.map
          (fun (s, p) ->
            ( read_record { st with binders = (v, lo, hi) :: st.binders } s,
              attempt (fun () -> fold (of_gpred p)) ))
          copy
      in
      match operands st [ ctrl; targ ] with
      | [ c; t ] -> L.Leaf (L.RowFan { ctrl = c; binder = v; lo; hi; targ = t; parity; copy })
      | _ -> assert false)
  | V.Leaf leaf -> leaf_rule st leaf

and leaf_rule (st : state) : V.leaf -> L.prog = function
  | V.Refused { message; after } -> L.Leaf (L.Refused (Lowering_context.Refuse1 message, operands st after))
  | V.Measure { operands = ops; dst; commuting; mixed } ->
      (* R-Measure *)
      let ops = operands st ops in
      let l = label st in
      let slot = bind st dst (L.Leaf l) in
      L.Leaf
        (L.Measure
           { label = l; operands = ops; dst; slot; store = List.mem dst.creg st.kept; commuting; mixed })
  | V.Prepare { species; slot } ->
      (* R-Prepare *)
      let l = label st in
      let width = match species with Qppm_ast.CczState -> 3 | AutoCczState -> 9 | TState | YPlus -> 1 in
      List.iter
        (fun i ->
          let source = if i = 0 then fold slot else fold (Add (slot, Lit i)) in
          st.ports <- L.PreparedPort (source, L.PLeaf (l, i)) :: st.ports)
        (List.init width Fun.id);
      L.Leaf (L.Prepare { label = l; species; slot })
  | V.Rotate r ->
      (* R-Rotate *)
      L.Leaf
        (L.Rotate
           {
             neg = r.neg;
             axis = operands st r.axis;
             commuting = r.commuting;
             exp = r.exp;
             magic = r.magic;
             anc_lo = r.anc_lo;
             anc_hi = r.anc_hi;
             c_lo = r.c_lo;
             c_hi = r.c_hi;
           })
  | V.Frame ops -> L.Leaf (L.Frame (operands st ops)) (* R-Frame *)
  | V.BlockFrame { neg; axis; _ } ->
      (* R-BlockFrame *)
      (* as R-Fused: none of the quarter's record slots and ports is bound *)
      L.Leaf (L.BlockFrame (neg, operands st axis))
  | V.Readout { operand = op; dst; width; reset } ->
      (* R-Readout *)
      let resolved = match operands st [ op ] with [ o ] -> o | _ -> assert false in
      let l = label st in
      let slot = bind st dst (L.Leaf l) in
      (* R1 [dead_port_readout]: the port is consumed; a later reference is refused. *)
      (match op with
      | V.Port (e, _, _) -> st.ports <- L.UncertainPort (Some (norm (fold e)), consumed) :: st.ports
      | _ -> ());
      L.Leaf
        (L.Readout
           { label = l; operand = resolved; dst; slot; store = List.mem dst.creg st.kept; width; reset })
  | V.Fused { gate; ctrl; targ; _ } -> (
      (* R-Fused *)
      (* R1 [lower_fused] binds none of the pattern's record slots and ports. *)
      match operands st [ ctrl; targ ] with
      | [ c; t ] -> L.Leaf (L.Fused { gate; ctrl = c; targs = [ t ] })
      | _ -> assert false)
  | V.Had { targ; _ } -> (
      (* R-Had *)
      match operands st [ targ ] with
      | [ t ] -> L.Leaf (L.Had { targ = t })
      | _ -> assert false)
  | V.FusedPair { ctrl; targ; targ2; _ } -> (
      (* R-FusedPair *)
      match operands st [ ctrl; targ; targ2 ] with
      | [ c; t; u ] -> L.Leaf (L.Fused { gate = V.CX; ctrl = c; targs = [ t; u ] })
      | _ -> assert false)
  | V.Ccz { za; zb; zc; _ } -> (
      (* R-Ccz *)
      (* R1 [lower_ccz] binds none of the pattern's record slots and ports. *)
      match operands st [ za; zb; zc ] with
      | [ a; b; c ] -> L.Leaf (L.Ccz { za = a; zb = b; zc = c })
      | _ -> assert false)
  | V.Fan { ctrl; binder; lo; hi; mask; targ } -> (
      (* R-Fan *)
      (* R1 [lower_fanout] binds none of the loop's record slots and ports. *)
      match operands st [ ctrl; targ ] with
      | [ c; t ] -> L.Leaf (L.Fan { ctrl = c; binder; lo; hi; mask; targ = t })
      | _ -> assert false)
  | V.Parity { binder = v; count; src; mask; dst } -> (
      (* R-Parity *)
      match attempt (fun () -> of_gexpr count) with
      | Error e -> L.Leaf (L.Refused (e, []))
      | Ok n' ->
          if List.exists (fun (b, _, _) -> String.equal b v) st.binders then
            L.Leaf
              (L.Refused
                 ( Lowering_context.Refuse1
                     (Printf.sprintf "record-parity binder `%s` shadows an enclosing loop binder" v),
                   [] ))
          else
            let scoped = { st with binders = (v, Lit 0, n') :: st.binders } in
            let r = of_csite scoped src in
            let l = label st in
            let slot = bind st dst (L.Leaf l) in
            let mask = attempt (fun () -> fold (of_gpred mask)) in
            L.Leaf
              (L.Parity
                 {
                   label = l;
                   binder = v;
                   count = n';
                   src = r;
                   src_site = src;
                   mask;
                   dst;
                   slot;
                   store = List.mem dst.creg st.kept;
                 }))
  | V.CondFrame _ | V.CondFrameNot _ | V.RowFan _ -> assert false (* handled in [resolve] *)

(** R1 [compact_record_exports] / [compact_port_exports]: a gadget's summary keeps only the latest definite
    writer of each literal slot; with `rank-copies`, the latest writer, definite or not
    (`Gadget_lowering.shadowing_writer`). *)
let compact_exports (exports : L.export list) : L.export list =
  let covered = Hashtbl.create 16 in
  List.filter
    (fun (e : L.export) ->
      match e.esrc with
      | Lit n when e.ebnd = None && (not e.eopaque) && e.eunsupported_escape = None ->
          let key = (e.esrc_reg, n) in
          if Hashtbl.mem covered key then false
          else (
            if Gadget_lowering.shadowing_writer e.emaybe_written then Hashtbl.replace covered key ();
            true)
      | _ -> true)
    exports

let compact_ports (ports : L.port_export list) : L.port_export list =
  let covered = Hashtbl.create 16 in
  List.filter
    (function
      | L.PreparedPort (Lit n, _) ->
          if Hashtbl.mem covered n then false
          else (
            Hashtbl.add covered n ();
            true)
      | L.UncertainPort (Some (Lit n), _) -> not (Hashtbl.mem covered n)
      | _ -> true)
    ports

(** A self-recursive gadget's own interface while its body is resolved (R1 [recursive_stub]): opaque barriers
    over every register and port it may write. *)
let recursive_callee (contract : Recursive_contract.t) (effects : Qppm_effects.flags) : callee =
  {
    parameters = Recursive_contract.formals contract;
    exports =
      List.filter_map
        (fun (reg, written) ->
          if not written then None
          else
            Some
              {
                L.esrc = Lit 0;
                esrc_reg = reg;
                emaybe_written = true;
                eopaque = true;
                eunsupported_escape =
                  Some "recursive call source record writes require a fixed-point record-binding analysis";
                ebnd = None;
                edef = L.Leaf (-1);
                eouter = [];
              })
        [ (Qppm_ast.C, effects.c); (Qppm_ast.M, effects.m) ];
    ports =
      (if effects.ports then
         [
           L.UncertainPort
             (None, "recursive call source ancilla writes require a fixed-point port-binding analysis");
         ]
       else []);
  }

(** Resolve one unit from an empty state. *)
let unit ~kept ~effects ~find ~declared (body : V.prog) : L.prog * state =
  let st = { slots = []; exports = []; binders = []; ports = []; kept; effects; labels = ref 0 } in
  let r = resolve st ~find ~declared body in
  (r, st)
