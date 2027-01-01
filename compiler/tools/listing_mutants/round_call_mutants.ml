(* `--routes`, the calls of round helpers.  Only a helper whose listing body uses the route exemption
   (Round_blocks.uses_exemption) is asked about, and no call inside a loop of no trip (it never runs).

   The block argument of a call is shifted by +1, by +n/2, by -1 and onto the residue of every other ancilla range (or data
   family) of the unit: the round then straddles two blocks (L2b).  It is also shifted by +n, and set just past the end of
   the range or family that holds it; with K6 dropped these are tallied apart, for such a window may be another block, which
   only K6 sees.  For a logical-ancilla round on a block that the unit requests as a patch: an extra release of the block
   right after its request (with fresh nodes; sharing the nodes of the block's own release; in a loop of one trip; in a
   dispatch arm that always runs), a release after the call inside the call's own loop (a later trip then runs after an
   earlier trip's release), the request without its patch tag, and the call moved onto a held range that is not a declared
   block. *)

open Formalrv_compile
open Gexpr
open Mutant_faults
open Mutant_session
module S = Sys_ast

(* a unit's nodes, each with the loops around it *)
type scope = {
  name : string;
  body : S.prog;
  nodes : S.prog array;
  loops : (string * idx * idx * idx) list array;
}

let trips (_, lo, hi, _) = Listing_walk.lit_diff hi lo

let runs scope k =
  not (List.exists (fun l -> match trips l with Some d -> d <= 0 | None -> false) scope.loops.(k))

let find_node scope f = List.find_map f (List.init (Array.length scope.nodes) (fun k -> (k, scope.nodes.(k))))

let uses_exemption session callee =
  let { Listing_report.lcode; lmachine; _ } = session.checked in
  match List.find_opt (fun (g : S.gadget) -> g.S.gname = callee) session.file.S.gadgets with
  | Some g -> Round_blocks.uses_exemption ~machine:lmachine ~code:lcode session.file g
  | None -> false

(* (start, count) of each ancilla range that the unit requests or releases *)
let ancilla_ranges scope =
  List.filter_map
    (function
      | S.Op { S.kind = S.RequestAncilla c | S.ReleaseAncilla c; S.sites = s :: _; _ }
        when s.S.sreg = S.RAnc || s.S.sreg = S.RAncPatch ->
          Some (fold s.S.sidx, fold c)
      | _ -> None)
    (Array.to_list scope.nodes)

(* (start, count) of each data family of the program *)
let data_families session =
  let qec = session.checked.Listing_report.lqec in
  let size ty =
    Option.map
      (fun (c : Code.block) -> c.Code.n)
      (List.find_opt (fun (c : Code.block) -> c.Code.name = ty) qec.Qec_ast.codes)
  in
  let _, families =
    List.fold_left
      (fun (start, families) formal ->
        match formal with
        | Qec_ast.FFam (ty, blocks, name) when name <> "LogicalAncilla" -> (
            match size ty with
            | Some n ->
                let count = Mul (blocks, Lit n) in
                (fold (Add (start, count)), (start, fold count) :: families)
            | None -> (start, families))
        | _ -> (start, families))
      (Lit 0, []) qec.Qec_ast.prog_formals
  in
  List.rev families

(* the block argument [b] of a round on [n] qubits, moved: (can only K6 see it?, the move, the argument) *)
let moved_blocks ~n ~ranges b =
  let onto_residue (start, _) =
    match Listing_walk.lit_diff start b with
    | Some d when ((d mod n) + n) mod n <> 0 -> Some (((d mod n) + n) mod n)
    | _ -> None
  and past_the_end (start, count) =
    let end_ = Add (start, count) in
    match (Listing_walk.lit_diff b start, Listing_walk.lit_diff end_ b) with
    | Some d, Some e when d >= 0 && e >= n -> Some (fold end_)
    | _ -> None
  in
  let each f = List.sort_uniq compare (List.filter_map f ranges) and by d = fold (Add (b, Lit d)) in
  List.filter
    (fun (_, _, b') -> b' <> b)
    ([
       (false, "shifted by +1", by 1);
       (false, "shifted by +n/2", by (n / 2));
       (false, "shifted by -1", fold (Sub (b, Lit 1)));
       (true, "shifted by +n", by n);
     ]
    @ List.map (fun d -> (false, "shifted onto another range's residue", by d)) (each onto_residue)
    @ List.map (fun b' -> (true, "set just past the end of its range or family", b')) (each past_the_end))

(* the request, as a patch, of the block that holds [b, b + n), in a scope around node [k] *)
let patch_request scope k ~n b =
  let encloses j =
    let outer = scope.loops.(j) and inner = scope.loops.(k) in
    let extra = List.length inner - List.length outer in
    extra >= 0 && List.filteri (fun i _ -> i >= extra) inner = outer
  in
  find_node scope (function
    | j, S.Op ({ S.kind = S.RequestAncilla c; S.sites = [ ({ S.spauli = Some _; _ } as s) ]; _ } as o)
      when encloses j -> (
        match
          (Listing_walk.lit_diff b s.S.sidx, Listing_walk.lit_diff (Add (s.S.sidx, c)) (Add (b, Lit n)))
        with
        | Some d, Some e when d >= 0 && e >= 0 -> Some (j, o, s, c)
        | _ -> None)
    | _ -> None)

(* a range of at least [n] ancillas that the unit requests without the patch tag *)
let plain_range scope ~n b =
  find_node scope (function
    | _, S.Op { S.kind = S.RequestAncilla c; S.sites = [ ({ S.spauli = None; _ } as s) ]; _ } -> (
        match fold c with Lit m when m >= n && fold s.S.sidx <> b -> Some (fold s.S.sidx) | _ -> None)
    | _ -> None)

let mutate_patch session tally scope k callee ~at (j, (o : S.op), (s : S.site), c) =
  let plant ?(at_call = false) kind repl =
    let node, where = if at_call then (k, "") else (j, Printf.sprintf " (block requested at node %d)" j) in
    count tally
      ~what:(Printf.sprintf "%s node %d%s" scope.name k where)
      ~kind:("listing: " ^ kind)
      (refusal session (with_body session scope.name (at_node node repl scope.body)))
  in
  let plain = { s with S.spauli = None } in
  let released_at at = S.Op (unshared (S.mk ~at ~sites:[ plain ] (S.ReleaseAncilla c))) in
  let soon = fold (Add (o.S.at, Lit session.checked.Listing_report.lmachine.Sysc_machine.reset_ns)) in
  (* the block's own release (else the request's record), at the new time *)
  let own_release =
    find_node scope (function
      | _, S.Op ({ S.kind = S.ReleaseAncilla c'; S.sites = [ s' ]; _ } as r)
        when Listing_walk.lit_diff s'.S.sidx s.S.sidx = Some 0 && Listing_walk.lit_diff c' c = Some 0 ->
          Some r
      | _ -> None)
  in
  let shared =
    match own_release with
    | Some r -> S.Op { r with S.at = soon }
    | None -> S.Op { o with S.kind = S.ReleaseAncilla c; S.at = soon }
  in
  let after_request kind extra = plant kind (S.Seq (scope.nodes.(j), extra)) in
  let extra = "an extra release of the block after its request" in
  after_request extra (released_at soon);
  after_request (extra ^ ", sharing the nodes of its own release") shared;
  after_request (extra ^ ", in a loop of one trip")
    (S.ForRange ("rv_mut_once", Lit 0, Lit 1, Lit 0, released_at soon));
  after_request (extra ^ ", in a dispatch arm that always runs") (S.Case (Lit 0, [ (0, released_at soon) ]));
  (* the call's own loop, the request outside it, two trips or more *)
  (match scope.loops.(k) with
  | loop :: _
    when List.length scope.loops.(k) > List.length scope.loops.(j)
         && match trips loop with Some d -> d >= 2 | None -> false ->
      let span =
        match List.find_opt (fun (g : S.gadget) -> g.S.gname = callee) session.file.S.gadgets with
        | Some g -> g.S.gspan
        | None -> Lit 0
      in
      plant ~at_call:true
        "a release of the block after the call inside the call's loop (an earlier trip's release)"
        (S.Seq (scope.nodes.(k), released_at (fold (Add (at, span)))))
  | _ -> ());
  plant "the block's request without its patch tag (a held range that is not a declared block)"
    (S.Op { o with S.sites = [ plain ] })

let mutate session tally block_moves name body =
  let scope = { name; body; nodes = Array.of_list (nodes_of body); loops = scopes_of body } in
  let calls =
    List.filter_map Fun.id
      (List.mapi
         (fun k node ->
           match node with
           | S.Call (callee, b :: rest, at) when runs scope k && uses_exemption session callee ->
               Some (k, callee, fold b, rest, at)
           | _ -> None)
         (Array.to_list scope.nodes))
  in
  let ranges = ancilla_ranges scope and families = data_families session in
  List.iter
    (fun (k, callee, b, rest, at) ->
      let n = (Expand_env.helper_code session.checked.Listing_report.lcode callee).Code.n in
      let on_port =
        match Expand_env.round_helper_info callee with Some h -> h.Expand_env.hport | None -> false
      in
      let what = Printf.sprintf "%s node %d" name k in
      let on block =
        refusal session (with_body session name (at_node k (S.Call (callee, block :: rest, at)) body))
      in
      List.iter
        (fun (only_k6, move, block) ->
          let verdict = on block in
          if only_k6 && not (has_k6 session) then begin
            if verdict = None then Printf.printf "block move accepted without K6: %s: %s\n%!" what move;
            let accepted, planted = Option.value ~default:(0, 0) (Hashtbl.find_opt block_moves move) in
            Hashtbl.replace block_moves move ((if verdict = None then accepted + 1 else accepted), planted + 1)
          end
          else count tally ~what ~kind:("listing: round call's block argument " ^ move) verdict)
        (moved_blocks ~n ~ranges:(if on_port then ranges else families) b);
      if on_port then begin
        Option.iter (mutate_patch session tally scope k callee ~at) (patch_request scope k ~n b);
        match plain_range scope ~n b with
        | Some block ->
            count tally ~what
              ~kind:"listing: round call moved onto a requested range that is not a declared block"
              (on block)
        | None -> ()
      end)
    (sample session.limit calls)
