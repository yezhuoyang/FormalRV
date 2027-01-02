(* The ancillas an operation, or a call, may give back, as the round-block check (L2b) reads them from the listing. *)

open Gexpr
open Block_env
open Unit_facts
module S = Sys_ast

type range = idx * idx

let anc (s : S.site) = match s.S.sreg with S.RAnc | S.RAncPatch -> true | _ -> false

(* the listing's declaration of an encoded block: a request or release of one site that
   carries the patch tag (printed `patch`, Sys_lines.op_line) *)
let tagged (o : S.op) = match o.S.sites with [ { S.spauli = Some _; _ } ] -> true | _ -> false

(* the ancilla ranges [lo, lo + len) an operation gives back: a release's site and count,
   and the sites of a `consumes` list *)
let gives_back (o : S.op) : range list =
  let width (s : S.site) =
    match s.S.shi with None -> Lit 1 | Some h -> fold (Add (Sub (h, s.S.sidx), Lit 1))
  in
  (match o.S.kind with
  | S.ReleaseAncilla count ->
      List.concat_map
        (fun (s : S.site) ->
          if not (anc s) then []
          else
            (s.S.sidx, count)
            ::
            (match s.S.shi with
            | Some h when Exact_forms.lit_diff (Add (h, Lit 1)) (Add (s.S.sidx, count)) <> Some 0 ->
                [ (s.S.sidx, width s) ]
            | _ -> []))
        o.S.sites
  | _ -> [])
  @ List.filter_map
      (fun (s : S.site) -> if anc s then Some (s.S.sidx, width s) else None)
      (o.S.consumes @ o.S.work)

(* a release that prints no ancilla site: which ancillas it gives back is not read *)
let gives_anything (o : S.op) : bool =
  match o.S.kind with S.ReleaseAncilla _ -> not (List.exists anc o.S.sites) | _ -> false

(* the printed site [sidx : shi] is exactly [count] qubits wide (N3) *)
let site_is (s : S.site) (count : idx) : bool =
  match s.S.shi with
  | Some h -> Block_goals.same (Add (h, Lit 1)) (Add (s.S.sidx, count))
  | None -> Block_goals.same count (Lit 1)

let hull (per : (string, int * int) Hashtbl.t) : range list =
  Hashtbl.fold (fun fm (a, z) acc -> (fold (Add (Var fm, Lit a)), fold (Add (Var fm, Lit z))) :: acc) per []

let summary_text = function
  | None -> "not summarized"
  | Some hs -> "[" ^ String.concat "; " (List.map (fun (lo, hi) -> pp lo ^ " .. " ^ pp hi) hs) ^ "]"

(* What a call may give back: per unit, ranges [lo, hi) over its formals.
   Every range the unit's body gives back (its releases and `consumes`, and its callees'
   ranges at their arguments) is either `f + k .. f + k'` for a formal f and literals, kept
   per formal, or is proved inside the unit's own ancilla frame [rv_anc, its header's
   ancilla extent).  A unit that calls itself gives back inside its frame alone, by
   induction on the depth of its calls: every range of its body, and the frame of every
   self call at its arguments, is proved inside the frame.  None: not summarized (a unit
   without a frame that needs one, a range not proved inside it, a cycle of several units,
   a rebound name). *)
let rec summary ?(stack = []) (env : t) (name : string) : range list option =
  match Hashtbl.find_opt env.summaries name with
  | Some s -> s
  | None when List.mem name stack -> None
  | None ->
      let result = summarize env stack name in
      if env.trace then Printf.eprintf "[l2b] what `%s` may give back: %s\n%!" name (summary_text result);
      Hashtbl.replace env.summaries name result;
      result

and summarize env stack name =
  let g = gadget env name in
  let formals = g.S.gformals in
  let frame =
    if List.mem Sysc_alloc.frame_anc formals then Some (Var Sysc_alloc.frame_anc, g.S.gtotals.S.t_anc)
    else None
  in
  let unknown = ref false and self = ref false in
  let need : ((idx * idx) list * idx * idx) list ref = ref [] in
  let rec walk scope facts = function
    | S.Skip -> ()
    | S.Seq (a, b) ->
        walk scope facts a;
        walk scope facts b
    | S.Op o ->
        if gives_anything o then unknown := true;
        List.iter (fun (lo, len) -> need := (facts, lo, fold (Add (lo, len))) :: !need) (gives_back o)
    | S.ForRange (v, lo, hi, _, b) ->
        if List.mem v scope then unknown := true;
        walk (v :: scope) (loop_facts v lo hi @ facts) b
    | S.Guard (_, b) | S.GuardNot (_, b) -> walk scope facts b
    | S.Case (sel, arms) -> List.iter (fun (k, b) -> walk scope (arm_facts sel k @ facts) b) arms
    | S.Call (h, args, _) when h = name -> (
        self := true;
        match frame with
        | Some (lo, hi) ->
            let at = bind g args in
            need := (facts, subst_idx at lo, subst_idx at hi) :: !need
        | None -> unknown := true)
    | S.Call (h, args, _) -> (
        match summary ~stack:(name :: stack) env h with
        | None -> unknown := true
        | Some hs ->
            let at = bind (gadget env h) args in
            List.iter (fun (lo, hi) -> need := (facts, subst_idx at lo, subst_idx at hi) :: !need) hs)
  in
  walk (formals @ env.f.S.params) [] (body_of env g);
  if !unknown then None
  else begin
    let per : (string, int * int) Hashtbl.t = Hashtbl.create 4 in
    let direct (_, lo, hi) =
      if !self then false
      else
        match
          List.find_map
            (fun fm ->
              match (Exact_forms.lit_diff lo (Var fm), Exact_forms.lit_diff hi (Var fm)) with
              | Some a, Some z -> Some (fm, a, z)
              | _ -> None)
            formals
        with
        | Some (fm, a, z) ->
            let a0, z0 = Option.value ~default:(a, z) (Hashtbl.find_opt per fm) in
            Hashtbl.replace per fm (min a a0, max z z0);
            true
        | None -> false
    in
    let rest = List.filter (fun x -> not (direct x)) !need in
    let hulls = hull per in
    if rest = [] then Some hulls
    else
      match frame with
      | None -> None
      | Some (flo, fhi) ->
          let requires = requires_of env name in
          let contexts : (facts * Sysc_prove.ctx) list ref = ref [] in
          let context_of facts =
            match List.find_opt (fun (k, _) -> k == facts) !contexts with
            | Some (_, c) -> c
            | None ->
                let c = Block_goals.context env.goals (facts @ requires) in
                contexts := (facts, c) :: !contexts;
                c
          in
          let inside (facts, lo, hi) =
            let c = context_of facts in
            Block_goals.geq env.goals c lo flo && Block_goals.geq env.goals c fhi hi
          in
          if List.for_all inside rest then Some ((flo, fhi) :: hulls) else None
  end
