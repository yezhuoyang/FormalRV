(* The .sysprog tree, what a listing uses: its counts, and the extent of every register. *)

open Gexpr
open Sys_ast

(* The resource census — B8a's home. *)

type counts = {
  gate1q : int;
  gate2q : int;
  measures : int;
  allocs : int;
  routes : int;
  decodes : int;
  magic : int;
  frames : int;
  idles : int;
  calls : int;
  loops : int;
  nodes_ : int;
  releases : int;
  frees : int;
  injects : int;
  rots : int;
  requests : int;
  merge_reads : int;
  cond_frames : int;
      (* Runtime-guarded blocks the listing keeps.  Its companion one layer up is
     `drops.cond_flattened` — the blocks that could not be kept — which is 0. *)
  guards : int;
}

let counts_zero =
  {
    gate1q = 0;
    gate2q = 0;
    measures = 0;
    allocs = 0;
    routes = 0;
    decodes = 0;
    magic = 0;
    frames = 0;
    idles = 0;
    calls = 0;
    loops = 0;
    nodes_ = 0;
    releases = 0;
    frees = 0;
    injects = 0;
    rots = 0;
    requests = 0;
    merge_reads = 0;
    cond_frames = 0;
    guards = 0;
  }

let rec count (a : counts) (p : prog) : counts =
  let a = { a with nodes_ = a.nodes_ + 1 } in
  match p with
  | Skip -> a
  | Call _ -> { a with calls = a.calls + 1 }
  | Seq (x, y) -> count (count a x) y
  | ForRange (_, _, _, _, b) -> count { a with loops = a.loops + 1 } b
  | Guard (_, b) | GuardNot (_, b) -> count { a with guards = a.guards + 1 } b
  | Case (_, arms) -> List.fold_left (fun a (_, b) -> count a b) a arms
  | Op o -> (
      match o.kind with
      | Gate1q _ -> { a with gate1q = a.gate1q + 1 }
      | Gate2q _ -> { a with gate2q = a.gate2q + 1 }
      | Measure b ->
          (* An X-basis measurement of an ancilla that writes a band is a merge
             readout.  Counted separately so the "compiler-invented bits" note
             has a number behind it. *)
          let is_merge =
            b = BX && o.writes <> [] && List.exists (fun (st : site) -> st.sreg = RAnc) o.sites
          in
          { a with measures = a.measures + 1; merge_reads = (a.merge_reads + if is_merge then 1 else 0) }
      | Route -> { a with routes = a.routes + 1 }
      | DecodeSyndrome _ | DecodeSyndromeInput _ | DecodeSyndromeStreamed _ ->
          { a with decodes = a.decodes + 1 }
      | RequestMagic _ -> { a with magic = a.magic + 1 }
      | PauliFrameUpdate | PauliFrameTable ->
          (* A frame update that reads a record band is outcome-conditioned — the
             split fixup.  One that reads nothing is an unconditional frame
             commutation.  Counted apart so the split guard has a number. *)
          { a with frames = a.frames + 1; cond_frames = (a.cond_frames + if o.reads <> [] then 1 else 0) }
      | IdleExtract _ -> { a with idles = a.idles + 1 }
      | RequestAncilla _ -> { a with requests = a.requests + 1; allocs = a.allocs + 1 }
      (* `releases` counts this. *)
      | ReleaseAncilla _ -> { a with releases = a.releases + 1 }
      | PpmRotate _ -> { a with rots = a.rots + 1 }
      | ParityRecord _ | Premise _ -> a)

(* Declared register extents bound every named address plus one, including reads,
   writes, operands and factory workspace. They are not simultaneous physical
   resource counts; the lifetime ledger establishes those separately. *)
(* Discharge one lexical loop with the shared interval analysis. The temporary
   binder keeps an endpoint's reference to an outer, equally named parameter
   distinct from the newly bound body variable. No witness or trip enumeration. *)
let loop_ceiling v lo hi expression =
  if not (mentions v expression) then expression
  else
    let rec fresh n =
      let name = "rv_declaration_bound" ^ string_of_int n in
      if name = v || List.exists (mentions name) [ lo; hi; expression ] then fresh (n + 1) else name
    in
    let binder = fresh 0 in
    let renamed = subst_idx [ (v, Var binder) ] expression in
    match bound_over ~v:binder ~lo ~hi renamed with
    | Some upper -> upper
    | None ->
        raise
          (Gexpr.Refused
             (Printf.sprintf "system declaration: cannot bound `%s` across loop `%s` in [%s,%s)"
                (pp expression) v (pp lo) (pp hi)))

let gadget_totals_for_export (g : gadget) : totals =
  let base name = if List.mem name g.gformals then Var name else Lit 0 in
  let pa = base "rv_pabase"
  and syn = base Qec_shift.syn_base_formal
  and recs = base Qec_shift.rec_base_formal in
  {
    g.gtotals with
    t_anc = fold (Add (pa, g.gtotals.t_anc));
    t_syn = fold (Add (syn, g.gtotals.t_syn));
    t_c = fold (Add (Qec_totals.max_idx syn recs, g.gtotals.t_c));
  }

(* Use the same public declaration as the emitted callee, with simultaneous
   argument substitution. Hidden frames have names, not guessed positions. *)
let call_totals (g : gadget) args =
  if List.length g.gformals <> List.length args then
    raise (Gexpr.Refused ("system declaration: wrong argument count for " ^ g.gname));
  if List.length (List.sort_uniq String.compare g.gformals) <> List.length g.gformals then
    raise (Gexpr.Refused ("system declaration: duplicate formals in " ^ g.gname));
  let bindings = List.combine g.gformals args in
  let apply e = fold (subst_idx bindings e) in
  let t = gadget_totals_for_export g in
  { t_data = apply t.t_data; t_anc = apply t.t_anc; t_c = apply t.t_c; t_syn = apply t.t_syn }

let rec totals_env (gs : gadget list) (p : prog) : totals =
  (* Each is a conservative register ceiling N, so every addressed index is below N.
     Symbolic joins and interval bounds need not produce the smallest such N. *)
  let dat = ref (Lit 0) and anc = ref (Lit 0) and cc = ref (Lit 0) and syn = ref (Lit 0) in
  (* A conservative upper bound on two non-negative indices.  The same helper, for the
     same reason, as `Qec_totals.max_idx`: with a plain assignment `bits := ...` the declared
     classical total is whichever band happens to be written last.  `gadget probe`
     would declare `c: 9` for a body writing 267 bits - the header understating its own
     footprint by a factor of thirty, and a declaration that exists to bound indices
     bounding nothing.  `check_declared` catches that. *)
  let max_idx (a : idx) (b : idx) : idx =
    match (fold a, fold b) with
    | Lit x, Lit y -> Lit (max x y)
    | a', b' when a' = b' -> a'
    (* Symbolic: no order to appeal to, and both are non-negative, so their sum is an
       upper bound on their max.  Loose, never wrong, and never silently 0. *)
    | a', b' -> fold (Add (a', b'))
  in
  (* Each lexical body's totals are bounded before joining its parent. Merely
     substituting hi-1 misses decreasing addresses and interior table peaks. *)
  let maxb (b : rec_band) =
    let hi = fold (Add (b.rbase, b.rlen)) in
    match b.rreg with CRec -> cc := max_idx !cc hi | CSyn -> syn := max_idx !syn hi | CSrc _ -> ()
  in
  (* Inclusive runs reach their stated endpoint. Bare counted allocations use the
     instruction count, while ordinary operands and factory work use width one. *)
  let maxs fallback (st : site) =
    let endpoint = match st.shi with Some hi -> Add (hi, Lit 1) | None -> Add (st.sidx, fallback) in
    let hi = fold endpoint in
    match st.sreg with
    | RData -> dat := max_idx !dat hi
    | RAnc | RAncPatch -> anc := max_idx !anc hi
    | RSyn -> syn := max_idx !syn hi
  in
  let rec go (mult : idx) (q : prog) : unit =
    match q with
    | Skip -> ()
    (* A call contributes its callee's totals — without this a program made of
       calls declares nothing, which defeats the purpose of declaring. *)
    | Call (nm, args, _) -> (
        match List.filter (fun (g : gadget) -> String.equal g.gname nm) gs with
        | [] -> raise (Gexpr.Refused ("system declaration: undeclared callee " ^ nm))
        | [ g ] ->
            let t = call_totals g args in
            syn := max_idx !syn t.t_syn;
            cc := max_idx !cc t.t_c;
            anc := max_idx !anc t.t_anc;
            dat := max_idx !dat t.t_data
        | _ -> raise (Gexpr.Refused ("system declaration: ambiguous callee " ^ nm)))
    | Seq (a, b) ->
        go mult a;
        go mult b
    (* A declaration is a ceiling: a guarded block's sites are declared whether
       or not the outcome asks for them. *)
    | Guard (_, b) | GuardNot (_, b) -> go mult b
    (* A declaration is a ceiling over every arm. *)
    | Case (_, arms) -> List.iter (fun (_, b) -> go mult b) arms
    | ForRange (v, lo, hi, _, b) ->
        if fold (Sub (hi, lo)) <> Lit 0 then begin
          let saved = (!dat, !anc, !cc, !syn) in
          dat := Lit 0;
          anc := Lit 0;
          cc := Lit 0;
          syn := Lit 0;
          go mult b;
          let d, a, c, s = saved in
          dat := max_idx d (loop_ceiling v lo hi !dat);
          anc := max_idx a (loop_ceiling v lo hi !anc);
          cc := max_idx c (loop_ceiling v lo hi !cc);
          syn := max_idx s (loop_ceiling v lo hi !syn)
        end
    | Op o ->
        ignore mult;
        (* Every band, read or written, and every site, named or consumed.  Counting
           only `writes` and only three of the six site registers would
           compute a count of what the unit allocates.  A bound is about what
           the unit addresses: a decoder reading `syndrome[54:48]` needs bit 101 to be
           inside the declared bound just as much as the measurement that wrote it, and
           a `measure ... consumes ancilla[7]` addresses qubit 7 whether or not this
           unit is the one that requested it. *)
        List.iter maxb (o.writes @ o.reads);
        let fallback =
          match o.kind with RequestAncilla count | ReleaseAncilla count -> count | _ -> Lit 1
        in
        List.iter (maxs fallback) o.sites;
        List.iter (maxs (Lit 1)) (o.work @ o.consumes)
  in
  go (Lit 1) p;
  { t_data = !dat; t_anc = !anc; t_c = !cc; t_syn = !syn }

let count_file (f : sys_file) : counts =
  List.fold_left (fun a (g : gadget) -> count a g.gbody) (count counts_zero f.body) f.gadgets

let counts_pretty (c : counts) : string =
  Printf.sprintf
    "resource { gate1q: %d, gate2q: %d, measures: %d, allocs: %d, routes: %d, decodes: %d, magic: %d, \
     frame_updates: %d, idle_extracts: %d, call_sites: %d, loops: %d, guards: %d, nodes: %d }"
    c.gate1q c.gate2q c.measures c.allocs c.routes c.decodes c.magic c.frames c.idles c.calls c.loops c.guards
    c.nodes_

(* The extraction builders use local-zero frames for the OCaml SSA walks.
   SysProg calls, however, substitute their declared scalar arguments; the text
   has no implicit address-frame metadata. Export the existing bases explicitly
   before RAnc/RAncPatch both become the spelling "ancilla". The maintained
   logical patch already names dbase and must not receive abase a second time. *)
let extraction_body_for_export (g : gadget) : prog =
  if
    extraction_role g.gname <> None
    && (g.gformals = [ "dbase"; "abase"; "cbase" ] || g.gformals = [ "dbase"; "abase"; "cbase"; "kbase" ])
  then
    let site (s : site) =
      match s.sreg with
      | RAnc ->
          { s with sidx = Add (Var "abase", s.sidx); shi = Option.map (fun h -> Add (Var "abase", h)) s.shi }
      | _ -> s
    in
    let band (r : rec_band) =
      match r.rreg with CSyn -> { r with rbase = Add (Var "cbase", r.rbase) } | _ -> r
    in
    let rec go = function
      | Skip -> Skip
      | Op o ->
          Op
            {
              o with
              sites = List.map site o.sites;
              consumes = List.map site o.consumes;
              work = List.map site o.work;
              kind = map_parity_band band o.kind;
              reads = List.map band o.reads;
              writes = List.map band o.writes;
            }
      | Seq (a, b) -> Seq (go a, go b)
      | ForRange (v, lo, hi, period, b) -> ForRange (v, lo, hi, period, go b)
      | Guard (rs, b) -> Guard (List.map band rs, go b)
      | GuardNot (rs, b) -> GuardNot (List.map band rs, go b)
      | Case (sel, arms) -> Case (sel, List.map (fun (k, b) -> (k, go b)) arms)
      | Call _ -> invalid_arg "extraction export requires a gate-level body"
    in
    go g.gbody
  else g.gbody

(* The executable text must expose all frames that the OCaml SSA walk applies
   implicitly. In particular, repeated calls cannot all write c[0], syndrome[0],
   or allocate ancilla[0]. Nested call bases are relative to this same frame. *)
let gadget_body_for_export ?(gadgets = []) (g : gadget) : prog =
  let body = extraction_body_for_export g in
  let base name = if List.mem name g.gformals then Var name else Lit 0 in
  let pa = base "rv_pabase"
  and syn = base Qec_shift.syn_base_formal
  and recs = base Qec_shift.rec_base_formal in
  let add b value = fold (Add (b, value)) in
  let site (s : site) =
    match s.sreg with
    | RAnc | RAncPatch -> { s with sidx = add pa s.sidx; shi = Option.map (add pa) s.shi }
    | _ -> s
  in
  let band (r : rec_band) =
    match r.rreg with
    | CSyn -> { r with rbase = add syn r.rbase }
    | CRec -> { r with rbase = add recs r.rbase }
    | CSrc _ -> r
  in
  let call name args =
    let intrinsic = extraction_role name <> None in
    let preparation = name = "prepareYReturn" in
    let canonical = [ "dbase"; "abase"; "cbase" ] in
    let formals =
      match List.filter (fun child -> child.gname = name) gadgets with
      | [ child ] -> child.gformals
      (* Gate-level inspection tools may omit the table for these two fixed helpers only. *)
      | [] when intrinsic && gadgets = [] -> canonical
      | [] -> invalid_arg ("gadget export needs callee declarations for " ^ name)
      | _ -> invalid_arg ("gadget export: ambiguous callee " ^ name)
    in
    (* a contact round (`contact-rounds`): the base signature and its cat qubits' ancilla base *)
    if intrinsic && formals <> canonical && formals <> canonical @ [ "kbase" ] then
      invalid_arg ("gadget export: reserved extraction signature for " ^ name);
    if preparation && formals <> [ "prep_abase"; "prep_sbase" ] then
      invalid_arg ("gadget export: reserved preparation signature for " ^ name);
    if List.length formals <> List.length args then invalid_arg ("gadget export: argument count for " ^ name);
    if List.length (List.sort_uniq String.compare formals) <> List.length formals then
      invalid_arg ("gadget export: duplicate formals for " ^ name);
    List.map2
      (fun formal value ->
        if
          formal = "rv_pabase"
          || (intrinsic && (formal = "abase" || formal = "kbase"))
          || (preparation && formal = "prep_abase")
          || (extraction_role name = Some RAncPatch && formal = "dbase")
        then add pa value
        else if
          formal = Qec_shift.syn_base_formal
          || (intrinsic && formal = "cbase")
          || (preparation && formal = "prep_sbase")
        then add syn value
        else if formal = Qec_shift.rec_base_formal then add recs value
        else value)
      formals args
  in
  let rec go = function
    | Skip -> Skip
    | Op o ->
        Op
          {
            o with
            reads = List.map band o.reads;
            writes = List.map band o.writes;
            kind = map_parity_band band o.kind;
            sites = List.map site o.sites;
            consumes = List.map site o.consumes;
            work = List.map site o.work;
          }
    | Seq (a, b) -> Seq (go a, go b)
    | ForRange (v, lo, hi, period, b) -> ForRange (v, lo, hi, period, go b)
    | Guard (rs, b) -> Guard (List.map band rs, go b)
    | GuardNot (rs, b) -> GuardNot (List.map band rs, go b)
    | Case (sel, arms) -> Case (sel, List.map (fun (k, b) -> (k, go b)) arms)
    | Call (name, args, time) -> Call (name, call name args, time)
  in
  go body
