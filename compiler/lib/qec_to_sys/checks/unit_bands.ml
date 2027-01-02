(* The record bands a unit names before allocation: its own, those of the units the compiler added and it calls,
   and the `.qec` frames it hands to gadgets. What C4c (Frame_extents) says of them is stated there.

   A unit the compiler added (a round helper, a surgery window's round unit, a dispatch or frame helper, a word
   walk) has no `.qec` extent. Its bands are taken over its formals, through its calls: the bands at one formal
   plus numbers as their hull (a round helper's thousands of outcomes), any other as its start and end. *)

open Sysc_ir

(* A band from [start] to an end that each of [ends] bounds: a form less its slack (Loop_bounds.upper). *)
type band = { kind : ckind; what : string; start : Gexpr.idx; ends : (Gexpr.idx * int) list }

(* How a unit comes to name a band: itself, through the formals of a unit the compiler added, or as the frame it
   hands to a gadget of the `.qec`. *)
type source = Own | Through | Handed

(* The bands of a compiler-added unit over its formals. *)
type summary =
  | At_formal of ckind * string * int * int  (** the hull of the bands at one formal plus numbers *)
  | Over_formals of ckind * Gexpr.idx * (Gexpr.idx * int) list

type context = {
  units : (string, unit_) Hashtbl.t;
  extents : (string * (Gexpr.idx * Gexpr.idx)) list;
      (** the `.qec` record extents of the `.qec`'s units, syndrome and c *)
  frame_name : ckind -> string;  (** the formal that holds a unit's `.qec` frame *)
  base_var : string -> string option;  (** the invented group a base variable belongs to *)
  round_helper : string -> bool;
  summaries : (string, summary list) Hashtbl.t;
  active : (string, unit) Hashtbl.t;  (** the units being summarized, to refuse a recursion *)
  compared : (string * string, bool) Hashtbl.t;
      (** one answer per pair of forms and unit (the facts in force are the unit's) *)
  mutable hosted : int;  (** the bands inside an invented group of their unit *)
  mutable unproved : string list;
}

let fail context where fmt =
  Printf.ksprintf (fun why -> context.unproved <- (where ^ ": " ^ why) :: context.unproved) fmt

(* A unit the compiler added. *)
let added context name = not (List.mem_assoc name context.extents)

let extent context name kind =
  let syndrome, c = List.assoc name context.extents in
  match kind with Syn -> syndrome | Rec -> c

let at_least context big small =
  let key = (Gexpr.pp (Gexpr.fold big), Gexpr.pp (Gexpr.fold small)) in
  match Hashtbl.find_opt context.compared key with
  | Some known -> known
  | None ->
      let known = Loop_bounds.at_least big small in
      Hashtbl.replace context.compared key known;
      known

(* The bounds of a band's end over [loops], any of which bounds it: by the loops' ranges throughout, and by the
   linear rule where a loop allows it. *)
let ends_over loops ends =
  List.concat_map
    (fun (e, slack) ->
      let by ~linear = Loop_bounds.upper ~linear loops (Gexpr.fold e, slack) in
      match (by ~linear:false, by ~linear:true) with
      | a, b when a = b -> Option.to_list a
      | a, b -> Option.to_list a @ Option.to_list b)
    ends

let show e = Gexpr.pp (Gexpr.fold e)
let no_bound = "(no bound over a loop)"

let show_ends = function
  | [] -> no_bound
  | ends ->
      let one (e, slack) = if slack = 0 then show e else Printf.sprintf "%s less %d" (show e) slack in
      String.concat ", or " (List.map one ends)

(* The record groups a unit invents, with their registers. *)
let invented_groups (u : unit_) =
  fold_prog (fun groups -> function IDef (g, _, kind) -> (g, kind) :: groups | _ -> groups) [] u.ubody

let base_vars context e = List.filter (fun v -> context.base_var v <> None) (expr_vars e)

(* Whether a band whose start reads the base of an invented group stands inside that group: one group, of the
   band's register, at or above its base. It is counted, or said not to be proved. *)
let hosted context ~where ~groups loops band =
  let refuse fmt =
    Printf.ksprintf
      (fun why ->
        fail context where "%s" why;
        false)
      fmt
  in
  match base_vars context band.start with
  | [ base ] -> (
      let group = Option.get (context.base_var base) in
      if List.mem (context.frame_name band.kind) (expr_vars band.start) then
        refuse "%s reads a `.qec` frame and an invented group" band.what
      else if List.assoc_opt group groups <> Some band.kind then
        refuse "%s is a %s band in the group `%s` of another register" band.what (ckind_pretty band.kind)
          group
      else
        match Loop_bounds.lower loops band.start with
        | Some low when at_least context low (Gexpr.Var base) ->
            context.hosted <- context.hosted + 1;
            true
        | low ->
            refuse "%s (start %s) is not proved at or above the base of `%s`" band.what
              (Option.fold ~none:no_bound ~some:show low)
              group)
  | _ -> refuse "%s reads two invented groups" band.what

(* The summary of a unit in the making: the hulls, and the other bands by what they print. *)
type summarized = {
  mutable hulls : (ckind * string * int * int) list;
  mutable others : ((ckind * string * string) * summary) list;
}

(* [e] as a formal of the unit plus a number. *)
let at_formal (u : unit_) e =
  match Exact_forms.exact (Gexpr.fold e) with
  | [ (f, 1) ], c when List.mem f u.uformals -> Some (f, c)
  | _ -> None
  | exception _ -> None

let add_hull s ((kind, f, _, _) as hull) =
  let same, rest = List.partition (fun (k, f', _, _) -> k = kind && f' = f) s.hulls in
  let join (k, f, lo, hi) (_, _, lo', hi') = (k, f, min lo lo', max hi hi') in
  s.hulls <- List.fold_left join hull same :: rest

(* Add a band to the summary of the unit that names it. *)
let summarize context (u : unit_) ~groups summary loops band =
  if base_vars context band.start <> [] then ignore (hosted context ~where:u.uname ~groups loops band)
  else
    match (Loop_bounds.lower loops band.start, ends_over loops band.ends) with
    | None, _ | _, [] -> fail context u.uname "%s has no bound over a loop" band.what
    | Some low, ends -> (
        let ends_at f =
          List.filter_map
            (fun (e, slack) ->
              match at_formal u e with Some (f', c) when f' = f -> Some (c - slack) | _ -> None)
            ends
        in
        match at_formal u low with
        | Some (f, first) when ends_at f <> [] ->
            add_hull summary (band.kind, f, first, List.fold_left min max_int (ends_at f))
        | _ ->
            let closed e = List.for_all (fun v -> List.mem v u.uformals) (expr_vars e) in
            let ends = List.filter (fun (e, _) -> closed e) ends in
            if closed low && ends <> [] then begin
              let key = (band.kind, show low, show_ends ends) in
              if not (List.mem_assoc key summary.others) then
                summary.others <- (key, Over_formals (band.kind, low, ends)) :: summary.others
            end
            else
              fail context u.uname "%s [%s, %s) is not over the unit's formals" band.what (show low)
                (show_ends ends))

(* A summarized band of `callee` at the arguments of one call. *)
let at_call callee env = function
  | At_formal (kind, f, first, last) ->
      let at n = Gexpr.Add (List.assoc f env, Gexpr.Lit n) in
      let what = Printf.sprintf "the %s band of `%s` at `%s`" (ckind_pretty kind) callee f in
      { kind; what; start = at first; ends = [ (at last, 0) ] }
  | Over_formals (kind, low, ends) ->
      let what = Printf.sprintf "a %s band of `%s`" (ckind_pretty kind) callee in
      let subst = Gexpr.subst_idx env in
      { kind; what; start = subst low; ends = List.map (fun (e, slack) -> (subst e, slack)) ends }

(* The records an operation reads and writes, with the loops they move over; the bands of a parity's family move
   with the family's binder over [0, n). *)
let op_bands loops = function
  | Parity (v, n, _, family, written, _) ->
      (loops, written) :: List.map (fun b -> ((v, Gexpr.Lit 0, n) :: loops, b)) family
  | Meas (_, _, outcome) -> [ (loops, outcome) ]
  | Premise (_, _, bands) -> List.map (fun b -> (loops, b)) bands
  | o -> List.map (fun b -> (loops, b)) (op_reads o)

(* [visit loops source band] for every band the unit [u] names, in the order of its statements; [where] names
   the unit in a message. *)
let rec iter context ~where (u : unit_) visit =
  let own loops band =
    let visit kind start finish =
      visit loops Own { kind; what = band_pretty band; start; ends = [ (finish, 0) ] }
    in
    match band with
    | BQ (kind, start, length) -> visit kind start (Gexpr.Add (start, length))
    (* a round helper is built frame-local: its syndrome bits are at `cbase` plus the band's base
       (Footprints.round_frame) *)
    | BA (Syn, start, length) when context.round_helper u.uname ->
        let at e = Gexpr.Add (Var "cbase", e) in
        visit Syn (at start) (at (Add (start, length)))
    | BA _ -> fail context where "an absolute band %s before allocation" (band_pretty band)
    | BI _ | BS _ -> ()
  in
  let handed loops callee env kind =
    match List.assoc_opt (context.frame_name kind) env with
    | None -> ()
    | Some start ->
        let length = Gexpr.subst_idx env (extent context callee kind) in
        let what = Printf.sprintf "the %s frame handed to `%s`" (ckind_pretty kind) callee in
        visit loops Handed { kind; what; start; ends = [ (Add (start, length), 0) ] }
  in
  let rec go loops (p : prog) =
    match p with
    | Skip | Def _ | IDef _ -> ()
    | Seq _ -> List.iter (go loops) (items p)
    | For (v, lo, hi, body) -> go ((v, lo, hi) :: loops) body
    | Guard (read, body) | GuardNot (read, body) ->
        List.iter (own loops) read;
        go loops body
    | Cases (_, arms) -> List.iter (fun (_, arm) -> go loops arm) arms
    | Op o -> List.iter (fun (loops, band) -> own loops band) (op_bands loops o)
    | Call (callee, arguments) -> (
        match Hashtbl.find_opt context.units callee with
        | Some c when List.length c.uformals = List.length arguments ->
            let env = List.combine c.uformals arguments in
            if added context callee then
              List.iter (fun s -> visit loops Through (at_call callee env s)) (summary context callee)
            else List.iter (handed loops callee env) [ Syn; Rec ]
        | _ -> fail context where "the call of `%s` does not match a unit's formals" callee)
  in
  go [] u.ubody

(* The bands of the compiler-added unit [name] over its formals. *)
and summary context name =
  match Hashtbl.find_opt context.summaries name with
  | Some summary -> summary
  | None when Hashtbl.mem context.active name ->
      fail context name "the unit is recursive";
      []
  | None ->
      Hashtbl.replace context.active name ();
      let found = { hulls = []; others = [] } in
      (match Hashtbl.find_opt context.units name with
      | None -> fail context name "the unit is not among the units"
      | Some u ->
          let groups = invented_groups u in
          iter context ~where:name u (fun loops _ band -> summarize context u ~groups found loops band));
      Hashtbl.remove context.active name;
      let hulls = List.map (fun (kind, f, lo, hi) -> At_formal (kind, f, lo, hi)) found.hulls in
      let summary = hulls @ List.rev_map snd found.others in
      Hashtbl.replace context.summaries name summary;
      summary
