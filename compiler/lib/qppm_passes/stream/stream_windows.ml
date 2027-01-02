(* `stream-z`, the scratch range, and the reads that one window serves. *)

open Gexpr
open Qppm_ast
open Stream_accesses

(* The scratch range and the pass state. *)

type scratch = { sfam : Code_layout.family; slo : gexpr; shi : gexpr; mutable checked : bool }

type setup = {
  fs : Code_layout.t;
  scratch : (string * scratch list) list (* cold family name -> its scratch ranges, one per hot family *);
  sm : sums;
  report : report;
  mutable next : gexpr; (* the next free record slot *)
  mutable added : gexpr; (* records added so far *)
  mutable fresh : int;
  file : qppm_file;
  mutable generated : ast list (* the transfer statements the pass wrote: never candidates *);
  noted : (string, unit) Hashtbl.t;
  memo : ((string * gexpr * gexpr) list * gexpr, (string, string) result) Hashtbl.t;
}

let is_cold st name = List.mem_assoc name st.scratch

type loop = { v : string; lo : gexpr; hi : gexpr; par : bool }

let note st fmt = Printf.ksprintf (fun s -> st.report.log <- s :: st.report.log) fmt

let pp_loops loops =
  if loops = [] then ""
  else
    " in "
    ^ String.concat ", "
        (List.rev_map (fun l -> Printf.sprintf "for %s in [%s, %s)" l.v (pp l.lo) (pp l.hi)) loops)

let binders_of loops = List.map (fun l -> (l.v, l.lo, l.hi)) loops

(* The family of a data wire expression under the loop binders (innermost first), if the layout
   places it in exactly one. *)
let family_of st binders wire =
  let key = (binders, wire) in
  match Hashtbl.find_opt st.memo key with
  | Some r -> r
  | None ->
      let r =
        match Code_layout.resolve st.fs ~binders wire with
        | name, _, _ -> Ok name
        | exception Code_layout.Invalid m -> Error m
        | exception Refused m -> Error m
      in
      Hashtbl.add st.memo key r;
      r

(* Facts the compiler cannot prove are carried as `requires`. *)

(* The clause "for every trip of the enclosing loops, a <= b". *)
let le_clause (loops : loop list) a b =
  let outer = List.rev loops in
  {
    Requires.qvars = List.map (fun l -> (l.v, l.hi)) outer;
    premise =
      List.filter_map
        (fun l ->
          if folded l.lo = Lit 0 then None else Some { Requires.rel = Requires.Le; lhs = l.lo; rhs = Var l.v })
        outer;
    disj = [ { Requires.rel = Requires.Le; lhs = folded a; rhs = folded b } ];
  }

(* [need st ~home loops a b] : a <= b, proved or carried. *)
let need st ~home loops a b =
  (* a conditional on the small side is replaced by an upper bound (a minimum by its first
     argument): proving the bound proves the fact *)
  let a = if has_cond a then folded (upper a) else a in
  if try Code_layout.le_facts a b with _ -> false then ()
  else begin
    let text = Printf.sprintf "%s <= %s" (pp (folded a)) (pp (folded b)) in
    if not (List.mem text st.report.obligations) then begin
      st.report.obligations <- text :: st.report.obligations;
      (* a fact with a conditional cannot be printed as a requires clause: it stays a listed
         obligation of the log *)
      try Code_layout.carry home (le_clause loops a b)
      with _ ->
        if not (List.mem text !Code_layout.unreadable) then
          Code_layout.unreadable := !Code_layout.unreadable @ [ text ]
    end
  end

(* The scratch range is inside its family, and nonempty: proved, or carried once. *)
let check_scratch st ~home (s : scratch) =
  if not s.checked then begin
    s.checked <- true;
    need st ~home [] s.sfam.Code_layout.lo s.slo;
    need st ~home [] s.shi s.sfam.Code_layout.hi;
    need st ~home [] (Add (s.slo, Lit 1)) s.shi
  end

(* Windows of leaves. *)

type touch = {
  cold : (string * gexpr) list (* cold family, wire expression: the distinct ones *);
  cold_not_z : bool;
  hot : bool;
  unplaced : string option;
}

let touch st loops stmt =
  let binders = binders_of loops in
  let t = ref { cold = []; cold_not_z = false; hot = false; unplaced = None } in
  List.iter
    (fun (f : pfactor) ->
      match family_of st binders f.qubit with
      | Error m -> t := { !t with unplaced = Some m }
      | Ok name when is_cold st name ->
          let w = folded f.qubit in
          if f.kind <> Z then t := { !t with cold_not_z = true };
          if not (List.mem (name, w) !t.cold) then t := { !t with cold = !t.cold @ [ (name, w) ] }
      | Ok _ -> t := { !t with hot = true })
    (factors stmt);
  !t

let rec map_stmt (f : pfactor -> pfactor) (g : gexpr -> gexpr) = function
  | MeasP (fs, d) -> MeasP (List.map f fs, d)
  | FrameP fs -> FrameP (List.map f fs)
  | PpmRot r -> PpmRot { r with paxis = List.map f r.paxis }
  | Meas (q, d) -> Meas (g q, d)
  | App (a, b) -> App (map_stmt f g a, map_stmt f g b)
  | Cond (s, b) -> Cond (s, map_stmt f g b)
  | p -> p

let reroute ~cold ~scratch p =
  let same e = folded e = cold in
  map_stmt
    (fun (f : pfactor) -> if f.reg = Q && same f.qubit then { f with qubit = scratch } else f)
    (fun q -> if same q then scratch else q)
    p

(* The slots a read takes: the trip index of the enclosing loops, row-major. *)
let trips (loops : loop list) =
  let outer_first = List.rev loops in
  let extents = List.map (fun l -> folded (Sub (l.hi, l.lo))) outer_first in
  let count = List.fold_left (fun a e -> folded (Mul (a, e))) (Lit 1) extents in
  let rec index = function
    | l :: ls, _ :: es ->
        let stride = List.fold_left (fun a e -> folded (Mul (a, e))) (Lit 1) es in
        folded (Add (folded (Mul (Sub (Var l.v, l.lo), stride)), index (ls, es)))
    | _ -> Lit 0
  in
  (count, index (outer_first, extents))

(* Why a read may not be rewritten inside these loops, if so. *)
let loop_problem (loops : loop list) =
  let outer_first = List.rev loops in
  let rec go seen = function
    | [] -> None
    | l :: rest -> (
        let used = free_vars_g (free_vars_g [] l.lo) l.hi in
        if l.par then
          Some
            (Printf.sprintf
               "loop `%s` runs its trips in parallel (`__par`), they would share the scratch wire" l.v)
        else
          match List.find_opt (fun v -> List.mem v seen) used with
          | Some v -> Some (Printf.sprintf "the bounds of loop `%s` mention the enclosing binder `%s`" l.v v)
          | None -> go (l.v :: seen) rest)
  in
  go [] outer_first

(* Calls. *)

type call_result =
  | Not_a_candidate
  | Kept of string (* the log line *)
  | Rewritten of ast list * string (* statements, the log line *)

exception Stop of string

let stop fmt = Printf.ksprintf (fun m -> raise (Stop m)) fmt

let fresh_name st base =
  st.fresh <- st.fresh + 1;
  Printf.sprintf "%s_sz%d" base st.fresh

(* The family of an access: provably; else by its first wire; else by the family whose first wire
   is the last one provably at or below the access's first wire (a floor).  The two fallbacks only
   choose which accesses are cold; the upper end of the window is left to the layout, which checks
   every wire of the printed program again. *)
let classify st (a : access) loops =
  let binders = a.binders @ binders_of loops in
  match family_of st binders a.wire with
  | Ok n -> Ok n
  | Error m -> (
      let first =
        List.fold_left (fun w (v, lo, _) -> folded (subst_g [ (v, lo) ] w)) a.wire (List.rev a.binders)
      in
      let outer = binders_of loops in
      match family_of st outer first with
      | Ok n -> Ok n
      | Error _ -> (
          match try Code_layout.term_of ~binders:outer first with _ -> None with
          | None -> Error m
          | Some t -> (
              let floor =
                List.fold_left
                  (fun acc (f : Code_layout.family) ->
                    if try Code_layout.le_facts_monus f.Code_layout.lo t.Code_layout.tlo with _ -> false
                    then Some f.Code_layout.name
                    else acc)
                  None st.fs
              in
              match floor with Some n -> Ok n | None -> Error m)))

let call_window st ~home ~mode where loops (g : gadget) args : call_result =
  (* the callee's precondition at the actuals; an actual with a conditional cannot be substituted
     into a precondition (the index language has no conditional): no callee facts then *)
  let callee_facts =
    try Code_layout.callee_facts ~callee:g.gname ~formals:g.gparams ~actuals:args with _ -> []
  in
  Code_layout.with_facts callee_facts @@ fun () ->
  Hashtbl.reset st.memo;
  (* the memo holds decisions made under other facts *)
  match summary st.sm [] g.gname with
  | exception Unsummarizable m ->
      if not (Hashtbl.mem st.noted g.gname) then begin
        Hashtbl.add st.noted g.gname ();
        note st "callee `%s` is not analysed: %s" g.gname m
      end;
      Not_a_candidate
  | accs -> (
      let env = List.combine g.gparams args in
      let inst (a : access) =
        {
          a with
          wire = folded (subst_g env a.wire);
          binders =
            List.map (fun (v, lo, hi) -> (v, folded (subst_g env lo), folded (subst_g env hi))) a.binders;
        }
      in
      let acts = List.map inst accs in
      let cls = List.map2 (fun a act -> (a, act, classify st act loops)) accs acts in
      let cold_res = function Ok n -> is_cold st n | Error _ -> false in
      let cold = List.filter (fun (_, _, c) -> cold_res c) cls
      and others = List.filter (fun (_, _, c) -> not (cold_res c)) cls in
      (* a callee whose cold wires depend on none of its formals has absolute wires: its own body is
     scanned for windows, there is nothing to relocate at the call *)
      let uses_formal (a, _, _) = List.exists (fun p -> mentions p a.wire) g.gparams in
      if cold = [] || others = [] || not (List.exists uses_formal cold) then Not_a_candidate
      else
        let what = Printf.sprintf "%s%s: call `%s`" where (pp_loops loops) g.gname in
        match
          (* The checks; each failure keeps the call *)
          let hot_fams =
            List.sort_uniq compare
              (List.map
                 (fun (_, _, c) ->
                   match c with
                   | Ok n -> n
                   | Error m -> stop "a wire of the callee is not placed in one family: %s" m)
                 others)
          in
          let hot_fam =
            match hot_fams with
            | [ f ] -> f
            | l -> stop "the hot wires lie in several families (%s)" (String.concat ", " l)
          in
          let cold_fams =
            List.sort_uniq compare (List.map (fun (_, _, c) -> match c with Ok n -> n | Error _ -> "") cold)
          in
          let cold_fam =
            match cold_fams with
            | [ f ] -> f
            | l -> stop "the cold wires lie in several cold families (%s)" (String.concat ", " l)
          in
          let sc =
            match
              List.find_opt
                (fun (x : scratch) -> x.sfam.Code_layout.name = hot_fam)
                (List.assoc cold_fam st.scratch)
            with
            | Some x -> x
            | None ->
                stop
                  "no scratch range of %s lies in %s, the family of the call's hot wires (scratch ranges: %s)"
                  cold_fam hot_fam
                  (String.concat ", "
                     (List.map
                        (fun (x : scratch) -> x.sfam.Code_layout.name)
                        (List.assoc cold_fam st.scratch)))
          in
          List.iter
            (fun (a, _, _) ->
              if a.kind <> Z then
                stop "the callee uses a cold wire as %s, not only as Z"
                  (match a.kind with X -> "X" | Y -> "Y" | Z -> "Z"))
            cold;
          (match loop_problem loops with Some why -> stop "%s" why | None -> ());
          let delta = folded (List.find (fun f -> f.Code_layout.name = hot_fam) st.fs).Code_layout.lo in
          if delta = Lit 0 then
            stop
              "the hot family %s starts at wire 0: a shift by 0 is an unshifted call, whose callee stays \
               Global"
              hot_fam;
          (* the base formals: occur in an access wire, and nowhere but as additive bases *)
          let bases =
            List.filter
              (fun p ->
                List.exists (fun (a : access) -> mentions p a.wire) accs && base_only st.sm [] g.gname p)
              g.gparams
          in
          let base_of (a : access) =
            match List.filter (fun p -> mentions p a.wire) bases with
            | [ p ] -> p
            | [] -> stop "a wire of the callee (%s) is not relative to a base parameter" (pp a.wire)
            | l ->
                stop "a wire of the callee (%s) is relative to several base parameters (%s)" (pp a.wire)
                  (String.concat ", " l)
          in
          List.iter (fun (a, _, _) -> ignore (base_of a)) cls;
          let pc =
            match List.sort_uniq compare (List.map (fun (a, _, _) -> base_of a) cold) with
            | [ p ] -> p
            | l -> stop "the cold wires are relative to several base parameters (%s)" (String.concat ", " l)
          in
          if List.exists (fun (a, _, _) -> base_of a = pc) others then
            stop "a hot wire of the callee depends on the cold base parameter `%s`" pc;
          (* one cold access pattern *)
          let pattern (_, (act : access), _) =
            let dep = List.filter (fun (v, _, _) -> mentions v act.wire) act.binders in
            match dep with
            | [] -> (act.wire, None)
            | [ (v, lo, hi) ] ->
                if List.exists (fun (u, _, _) -> u <> v && (mentions u lo || mentions u hi)) act.binders then
                  stop "the loop over the cold wires has bounds that mention an enclosing loop of the callee";
                (act.wire, Some (v, lo, hi))
            | _ -> stop "two loop binders of the callee index the cold wires"
          in
          let canon (w, b) =
            match b with
            | None -> (w, None)
            | Some (v, lo, hi) -> (folded (subst_g [ (v, Var "rv_pat") ] w), Some (lo, hi))
          in
          let pats = List.map pattern cold in
          (match List.sort_uniq compare (List.map canon pats) with
          | [ _ ] -> ()
          | _ -> stop "the callee reads several different cold wire patterns");
          let w, binder = List.hd pats in
          let c0, cmax, pcount =
            match binder with
            | None -> (w, w, Lit 1)
            | Some (v, lo, hi) ->
                if not (Nat_inequality.le (Add (w, Lit 1)) (folded (subst_g [ (v, Add (Var v, Lit 1)) ] w)))
                then
                  stop
                    "the cold wires are not provably strictly increasing in the loop binder `%s` (a stride \
                     of 0 would split a wire twice)"
                    v;
                ( folded (subst_g [ (v, lo) ] w),
                  folded (subst_g [ (v, Sub (hi, Lit 1)) ] w),
                  folded (Sub (hi, lo)) )
          in
          (* the slots of one trip are 3 * pcount; pcount may depend on the enclosing loops (a
       conditional bound), so the stride is an upper bound of it over their ranges *)
          let pbound =
            let binder_names = List.map (fun l -> l.v) loops in
            let depends e = List.exists (fun v -> mentions v e) binder_names in
            if not (depends pcount) then pcount
            else
              let u = folded (upper pcount) in
              if not (depends u) then u
              else
                match try Code_layout.term_of ~binders:(binders_of loops) u with _ -> None with
                | Some t -> folded (Code_layout.plain t)
                | None ->
                    stop "the number of cold wires of the call depends on a loop binder and has no bound"
          in
          (c0, cmax, pcount, pbound, binder, w, pc, bases, delta, sc, hot_fam)
        with
        | exception Stop why -> Kept (Printf.sprintf "candidate %s: kept: %s" what why)
        | c0, cmax, pcount, pbound, binder, w, pc, bases, delta, sc, hot_fam -> (
            match mode with
            | Some why -> Kept (Printf.sprintf "candidate %s: kept: %s" what why)
            | None ->
                check_scratch st ~home sc;
                (* the facts the relocation and the scratch window rest on *)
                need st ~home loops (Add (Add (cmax, sc.slo), Lit 1)) (Add (c0, sc.shi));
                let actual p = List.assoc p env in
                List.iter
                  (fun b ->
                    if b = pc then need st ~home loops (Add (c0, delta)) (Add (actual b, sc.slo))
                    else need st ~home loops delta (actual b))
                  bases;
                let args' =
                  List.map
                    (fun p ->
                      if p = pc then folded (Sub (Add (actual p, sc.slo), Add (c0, delta)))
                      else if List.mem p bases then folded (Sub (actual p, delta))
                      else actual p)
                    g.gparams
                in
                let count, trip = trips loops in
                let base_call = idx (Add (st.next, Mul (Lit 3, Mul (trip, pbound)))) in
                let nest make =
                  match binder with
                  | None -> make w (Lit 0)
                  | Some (v, lo, hi) ->
                      let vv = fresh_name st "z" in
                      ForRange (vv, lo, hi, make (folded (subst_g [ (v, Var vv) ] w)) (Sub (Var vv, lo)))
                in
                let dst point = folded (Add (Sub (point, c0), sc.slo)) in
                let record at = idx (Add (base_call, Mul (Lit 3, at))) in
                let splits =
                  nest (fun point at ->
                      Ppm_transfer.split_z_at ~source:point ~destination:(dst point) ~record:(record at))
                in
                let erases =
                  nest (fun point at ->
                      Ppm_transfer.erase_z_branch_at ~source:point ~destination:(dst point)
                        ~record:(idx (Add (record at, Lit 2))))
                in
                let added = idx (Mul (Lit 3, Mul (count, pbound))) in
                st.next <- idx (Add (st.next, added));
                st.added <- idx (Add (st.added, added));
                st.report.records <- st.report.records @ [ added ];
                let line =
                  Printf.sprintf
                    "candidate %s: rewritten: cold wires %s (%s each), scratch from %s, shifted call at %s, \
                     records c[%s .. +%s)"
                    what (pp w)
                    (match binder with
                    | None -> "1 wire"
                    | Some (_, lo, hi) -> pp (folded (Sub (hi, lo))) ^ " wires")
                    (pp sc.slo) (pp delta) (pp base_call)
                    (pp (folded (Mul (Lit 3, pcount))))
                in
                ignore hot_fam;
                Rewritten ([ splits; Call (g.gname, args', MapShift delta); erases ], line)))
