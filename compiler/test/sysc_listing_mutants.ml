(* Mutation controls for the listing-level checkers (Sysc_listing; design §7, F16-F18).

     sysc_listing_mutants input.qec --machine M --system-spec K [--maintenance m] [--opt a,b]
                          [--limit N] [--gaps]

   The example is compiled without the listing checks.  The clean listing must pass them.
   Then one fault at a time is planted in the listing (at most N sites per kind and unit,
   spread over the unit) and every mutant must be refused.  An accepted mutant is printed
   and the exit code is 1: either a checker misses a fault, or the mutant is the same
   program and the generator must not produce it.

   Faults in a compiler helper (round, representative, encoder): every kind of operation.
   Faults in an authored unit: the work the .qec demands (a call, the last trip of a loop, a
   decode, the last bit of a decode, a magic request).
   `--gaps` also plants, in authored units, dropped gates, measurements, routes, requests and
   frame updates.  The listing checkers L1-L3 do not read those; K6 (Sysc_keep), which
   compares the listing with the allocated program, does, except for requests.  Their
   verdicts are printed and do not fail the control.
   `--spans` instead plants faults for the span check (C6, `Sysc_keep.c6_spans`): an operation
   or a call delayed by its unit's declared span, and a call of a self-recursive unit that
   passes its span plus one.  Each must be refused.
   `--fan` instead plants the faults of the fan-out ladders (`--opt fan-ladders`, design 4.6b):
   in three arms of each fan helper (the first fanned, the longest, a negative one) an unfan
   CNOT dropped, a fan CNOT reversed, a chunk gate moved before its copy, a site dropped, a
   site doubled, the sign moved to the workspace; at each fan call the workspace aliased to the
   check qubit or moved one cell, its request narrowed by one cell, and an operation of the
   caller retargeted onto it.  Each must be refused.
   `--clocks` instead plants the faults of declared trip clocks (`trip-clocks`, `dyadic-clocks`;
   design 4.6a, S3): in each declared-step loop, the step halved, the step one nanosecond longer
   (its unit's declared span unchanged), and the body's first item delayed by the step.  Each
   must be refused (C6 spans: the fit, the loop's end).
   `--family` instead plants the faults of family merges with dispatched members (design 4.6a,
   S1): in each loop whose body calls a representative helper, the call dropped, its selector
   moved to the next representative, and the loop's period cut to 1 ns (members on one block
   then overlap in time).  Each must be refused, the last one refused or listed as
   `C6 trips unverified` (C6 refuses a definite conflict only; design 4.6a, `fuse-fanout` over shared blocks). *)

open Formalrv_compile
open Gexpr
module S = Sys_ast

(* The nodes a fault can replace, in listing order: operations, calls and loops. *)
let nodes_of (p : S.prog) : S.prog list =
  let rec go acc = function
    | S.Skip -> acc
    | (S.Op _ | S.Call _) as n -> n :: acc
    | S.Seq (a, b) -> go (go acc a) b
    | S.ForRange (_, _, _, _, b) as n -> go (n :: acc) b
    | S.Guard (_, b) -> go acc b
    | S.Case (_, arms) -> List.fold_left (fun acc (_, b) -> go acc b) acc arms in
  List.rev (go [] p)

(* Per node of `nodes_of`: the dispatch arm it lies in (0 outside any; nested arms numbered in
   order) and whether it lies in a loop of no trip (dead: a fault there changes nothing). *)
let node_info (p : S.prog) : (int * bool) array =
  let acc = ref [] and arms = ref 0 in
  let rec go arm dead = function
    | S.Skip -> ()
    | (S.Op _ | S.Call _) -> acc := (arm, dead) :: !acc
    | S.Seq (a, b) -> go arm dead a; go arm dead b
    | S.ForRange (_, lo, hi, _, b) ->
        acc := (arm, dead) :: !acc;
        let empty = match fold lo, fold hi with Lit l, Lit h -> h <= l | _ -> false in
        go arm (dead || empty) b
    | S.Guard (_, b) -> go arm dead b
    | S.Case (_, cases) -> List.iter (fun (_, b) -> incr arms; go !arms dead b) cases in
  go 0 false p;
  Array.of_list (List.rev !acc)

(* Replace node number k by `repl`. *)
let at_node (k : int) (repl : S.prog) (p : S.prog) : S.prog =
  let n = ref (-1) in
  let rec go = function
    | S.Skip -> S.Skip
    | (S.Op _ | S.Call _) as x -> incr n; if !n = k then repl else x
    | S.Seq (a, b) -> let a = go a in let b = go b in S.Seq (a, b)
    | S.ForRange (v, lo, hi, per, b) ->
        incr n;
        if !n = k then repl else S.ForRange (v, lo, hi, per, go b)
    | S.Guard (bs, b) -> S.Guard (bs, go b)
    | S.Case (sel, arms) -> S.Case (sel, List.map (fun (j, b) -> (j, go b)) arms) in
  go p

let shift_index (s : S.site) : S.site = { s with S.sidx = fold (Add (s.S.sidx, Lit 1)) }

(* The single faults of operation k of a helper: (name, replacement). *)
let helper_faults ?(arm : int array option) (ops : S.prog array) (k : int) : (string * S.prog) list =
  match ops.(k) with
  | S.Op o ->
      (* Two operations on one qubit at once: this one starts when the latest earlier
         operation naming one of its operands starts.  A release takes no time, so it is not
         such a predecessor. *)
      let plain (s : S.site) = { s with S.spauli = None } in
      let overlap =
        let mine = List.map plain o.S.sites in
        let best = ref None in
        Array.iteri (fun i n ->
          match n with
          | S.Op p when i <> k && (match arm with Some a -> a.(i) = a.(k) | None -> true) ->
              (match fold p.S.at, fold o.S.at, p.S.kind with
               | _, _, S.ReleaseAncilla _ -> ()
               | Lit tp, Lit t, _ when tp < t && List.exists (fun s -> List.mem (plain s) mine) p.S.sites ->
                   (match !best with Some b when b >= tp -> () | _ -> best := Some tp)
               | _ -> ())
          | _ -> ()) ops;
        match !best with
        | Some tp -> [ ("starts with the previous operation on one of its qubits", S.Op { o with S.at = Lit tp }) ]
        | None -> [] in
      [ ("dropped", S.Skip) ]
      @ (match o.S.kind, o.S.sites with
         | S.Gate2q g, [ a; b ] ->
             (if g = "CZ" then [] else [ ("operands swapped", S.Op { o with S.sites = [ b; a ] }) ])
             @ [ ("second operand moved to the next qubit", S.Op { o with S.sites = [ a; shift_index b ] })
               ; ("first operand moved to the next qubit", S.Op { o with S.sites = [ shift_index a; b ] })
               ; ("gate changed", S.Op { o with S.kind = S.Gate2q (if g = "CZ" then "CNOT" else "CZ") }) ]
             @ overlap
         | S.Gate1q g, _ ->
             [ ("gate changed", S.Op { o with S.kind = S.Gate1q (if g = "H" then "S" else "H") }) ] @ overlap
         | S.Measure b, _ ->
             [ ("basis flipped", S.Op { o with S.kind = S.Measure (if b = S.BX then S.BZ else S.BX) })
             ; ("outcome written one bit further", S.Op { o with S.writes =
                  List.map (fun (w : S.rec_band) -> { w with S.rbase = fold (Add (w.S.rbase, Lit 1)) }) o.S.writes }) ]
             @ overlap
         | (S.Route | S.ReleaseAncilla _ | S.RequestAncilla _), _ -> overlap
         | S.PauliFrameUpdate, s :: rest ->
             [ ("first site moved to the next qubit", S.Op { o with S.sites = shift_index s :: rest })
             ; ("axis of the first site changed", S.Op { o with S.sites =
                  { s with S.spauli = Some (if s.S.spauli = Some S.PaX then S.PaZ else S.PaX) } :: rest })
             ; ("condition moved one bit further", S.Op { o with S.reads =
                  List.map (fun (r : S.rec_band) -> { r with S.rbase = fold (Add (r.S.rbase, Lit 1)) }) o.S.reads })
             ; ("condition dropped", S.Op { o with S.reads = [] }) ]
         | _ -> [])
  | _ -> []

let is_decode (o : S.op) = match o.S.kind with
  | S.DecodeSyndrome _ | S.DecodeSyndromeInput _ -> true | _ -> false

(* Does the body hold work the .qec demands (a call, a decode, a magic request)? *)
let rec demanded (p : S.prog) : bool = match p with
  | S.Skip -> false
  | S.Call (n, _, _) -> not (Sysc_expand.is_derived_helper n)
  | S.Op o -> is_decode o || (match o.S.kind with S.RequestMagic _ -> true | _ -> false)
  | S.Seq (a, b) -> demanded a || demanded b
  | S.ForRange (_, _, _, _, b) | S.Guard (_, b) -> demanded b
  | S.Case (_, arms) -> List.exists (fun (_, b) -> demanded b) arms

(* The faults of a node of an authored unit against the demand: (name, replacement). *)
let demand_faults (node : S.prog) : (string * S.prog) list =
  (* the node run only when a record bit is set: demanded work moved under a guard *)
  let guarded = ("moved under a guard", S.Guard ([ { S.rreg = S.CRec; rbase = Lit 0; rlen = Lit 1 } ], node)) in
  match node with
  | S.Call (n, _, _) when not (Sysc_expand.is_derived_helper n) -> [ ("call dropped", S.Skip); guarded ]
  | S.ForRange (v, lo, hi, per, b) when demanded b && fold (Sub (hi, lo)) <> Lit 0 ->
      [ ("loop one trip short", S.ForRange (v, lo, fold (Sub (hi, Lit 1)), per, b)) ]
  | S.Op o when is_decode o ->
      [ ("decode dropped", S.Skip); guarded
      ; ("decode one bit short", S.Op { o with S.reads =
           List.mapi (fun i (r : S.rec_band) ->
             if i = 0 then { r with S.rlen = fold (Sub (r.S.rlen, Lit 1)) } else r) o.S.reads }) ]
  | S.Op ({ S.kind = S.RequestMagic _; _ }) -> [ ("magic request dropped", S.Skip); guarded ]
  | _ -> []

(* The faults of a node of an authored unit against the record discipline. *)
let record_faults (node : S.prog) : (string * S.prog) list =
  let further (r : S.rec_band) = { r with S.rbase = fold (Add (r.S.rbase, Lit 1)) } in
  match node with
  | S.Op o when is_decode o ->
      [ ("decode band moved one bit further", S.Op { o with S.reads = List.map further o.S.reads })
      ; ("decode starts at time 0", S.Op { o with S.at = Lit 0 }) ]
  | S.Op ({ S.kind = S.Measure _; _ } as o)
    when List.exists (fun (w : S.rec_band) -> w.S.rreg = S.CSyn || w.S.rreg = S.CSeam) o.S.writes ->
      [ ("syndrome measurement dropped", S.Skip)
      ; ("syndrome outcome written one bit further", S.Op { o with S.writes = List.map further o.S.writes }) ]
  | S.Call (n, args, at) when Sysc_expand.is_round_helper n ->
      (match args with
       | [ d; a; c ] -> [ ("round writes its syndrome one bit further", S.Call (n, [ d; a; fold (Add (c, Lit 1)) ], at)) ]
       | _ -> [])
  | _ -> []

(* Faults outside what the listing checkers claim so far. *)
let gap_faults (node : S.prog) : (string * S.prog) list =
  match node with
  | S.Op ({ S.kind = S.Gate1q _ | S.Gate2q _; _ }) -> [ ("gate dropped (authored unit)", S.Skip) ]
  | S.Op ({ S.kind = S.Measure _; _ }) -> [ ("measurement dropped (authored unit)", S.Skip) ]
  | S.Op ({ S.kind = S.Route; _ }) -> [ ("route dropped (authored unit)", S.Skip) ]
  | S.Op ({ S.kind = S.RequestAncilla _; _ }) -> [ ("request dropped (authored unit)", S.Skip) ]
  | S.Op ({ S.kind = S.PauliFrameUpdate; _ }) -> [ ("frame update dropped (authored unit)", S.Skip) ]
  | _ -> []

let () =
  let args = Array.to_list Sys.argv in
  let get flag = let rec go = function
      | f :: v :: _ when f = flag -> Some v | _ :: rest -> go rest | [] -> None in go args in
  let need flag = match get flag with Some v -> v | None -> failwith (flag ^ " is required") in
  let limit = match get "--limit" with Some n -> int_of_string n | None -> 3 in
  let gaps = List.mem "--gaps" args in
  (* `--dump path`: a listing dumped by SYSC_DUMP_LISTING, instead of compiling one *)
  let checked, file = match get "--dump" with
    | Some path ->
        Canon_emit.enable ();
        let ic = open_in_bin path in
        let (checked, file, tables, explicit) :
          Sysc.listing_inputs * S.sys_file * (string * int array) list * bool = Marshal.from_channel ic in
        close_in ic;
        List.iter (fun (k, v) -> S.register_table k v) tables;
        Sysc_expand.explicit_maintenance := explicit;
        Gexpr.tight_division := true;
        (checked, file)
    | None ->
        let source = match List.filter (fun a -> Filename.check_suffix a ".qec") args with
          | [ s ] -> s | _ -> failwith "usage: sysc_listing_mutants input.qec --machine M --system-spec K" in
        Canon_emit.enable ();
        let newline = String.make 1 (Char.chr 10) in
        let text = Artifact_io.read_file source |> String.split_on_char (Char.chr 10)
          |> List.filter (fun l -> not (String.starts_with ~prefix:"resource {" (String.trim l)))
          |> String.concat newline in
        let input = Qec_text_input.parse text in
        let machine = Sysc_machine.of_text (Artifact_io.read_file (need "--machine")) in
        let spec_text = Artifact_io.read_file (need "--system-spec") in
        let maintain = match get "--maintenance" with
          | None | Some "background" -> true | Some "none" -> false
          | Some "explicit" -> Sysc_expand.explicit_maintenance := true; false
          | Some m -> failwith ("--maintenance: " ^ m) in
        let opts = match get "--opt" with
          | None -> [] | Some s -> List.filter (( <> ) "") (String.split_on_char ',' s) in
        let out = try Sysc.compile ~maintain ~opts ~listing_checks:false ~machine ~spec_text input
          with Sysc_ir.Refused m -> Printf.eprintf "compilation refused: %s\n" m; exit 2 in
        (out.Sysc.checked, out.Sysc.file) in
  (* `--no-k6`: the listing checks alone, so that a fault K6 would catch shows what L1-L3 see *)
  let checked = if List.mem "--no-k6" args then { checked with Sysc.lasc = [] } else checked in
  (* the durations the dependence check of K6 needs (C6, first part) *)
  Sysc_keep.c6_durations := Some (Sysc_keep.durations_of checked.Sysc.lmachine);
  let run (f : S.sys_file) : string option =
    try Sysc_keep.c6_report.Sysc_keep.c6_open <- [];
        ignore (Gexpr.with_physical_fold_cache (fun () -> Sysc.listing_report checked f)); None
    with Sysc_ir.Refused m -> Some m in
  (match run file with
   | Some m -> Printf.printf "the clean listing is refused: %s\n" m; exit 1
   | None -> Printf.printf "clean listing: accepted\n");
  let total = ref 0 and accepted = ref 0 and gap_total = ref 0 and gap_accepted = ref 0 in
  let reasons : (string, int) Hashtbl.t = Hashtbl.create 16 in
  let gap_kinds : (string, int * int) Hashtbl.t = Hashtbl.create 16 in
  let with_body name body =
    if name = "program" then { file with S.body = body }
    else { file with S.gadgets = List.map (fun (h : S.gadget) ->
      if h.S.gname = name then { h with S.gbody = body } else h) file.S.gadgets } in
  let unit_ name (body : S.prog) =
    let nodes = Array.of_list (nodes_of body) in
    let info = node_info body in
    let arm = Array.map fst info in
    let helper = Sysc_expand.is_local_helper name in
    (* per fault kind, at most `limit` sites, spread over the unit *)
    let sites : (string * bool, (int * S.prog) list) Hashtbl.t = Hashtbl.create 32 in
    let note gap k (fault, repl) =
      let what = match nodes.(k) with
        | S.Op o -> List.hd (String.split_on_char ' ' (S.opkind_pretty o.S.kind)) ^ " "
        | _ -> "" in
      let key = (what ^ fault, gap) in
      Hashtbl.replace sites key ((k, repl) :: Option.value ~default:[] (Hashtbl.find_opt sites key)) in
    Array.iteri (fun k node ->
      if snd info.(k) then ()
      else if helper then List.iter (note false k) (helper_faults ~arm nodes k)
      else begin
        List.iter (note false k) (demand_faults node);
        List.iter (note false k) (record_faults node);
        (* an operation started with the previous operation on one of its qubits *)
        List.iter (fun (name, repl) -> if name = "starts with the previous operation on one of its qubits" then
          note false k ("(authored unit) " ^ name, repl)) (helper_faults ~arm nodes k);
        if gaps then List.iter (note true k) (gap_faults node)
      end) nodes;
    Hashtbl.iter (fun (key, gap) l ->
      let l = Array.of_list (List.rev l) in
      let n = Array.length l in
      let count = min limit n in
      let picks = List.sort_uniq compare (List.init count (fun i ->
        if count = 1 then 0 else i * (n - 1) / (count - 1))) in
      List.iter (fun i ->
        let k, repl = l.(i) in
        let mutant = with_body name (at_node k repl body) in
        let verdict = run mutant in
        if gap then begin
          incr gap_total;
          let a, t = Option.value ~default:(0, 0) (Hashtbl.find_opt gap_kinds key) in
          Hashtbl.replace gap_kinds key ((if verdict = None then a + 1 else a), t + 1);
          if verdict = None then incr gap_accepted
        end else begin
          incr total;
          match verdict with
          | Some m ->
              (* the reason, without its site-specific numbers *)
              let b = Buffer.create 128 in
              String.iter (fun c -> if not (c >= '0' && c <= '9') then Buffer.add_char b c) m;
              let r = Buffer.contents b in
              let r = if String.length r > 110 then String.sub r 0 110 else r in
              let key = key ^ " -> " ^ r in
              Hashtbl.replace reasons key (1 + Option.value ~default:0 (Hashtbl.find_opt reasons key))
          | None ->
              incr accepted;
              Printf.printf "ACCEPTED: %s, node %d (%s): %s\n" name k
                (match nodes.(k) with
                 | S.Op o -> S.op_line o
                 | S.Call (n, _, _) -> "call " ^ n
                 | S.ForRange (v, _, hi, _, _) -> Printf.sprintf "for %s < %s" v (pp hi)
                 | _ -> "?") key;
              flush stdout
        end) picks) sites in
  (* `--units a,b`: only these units (a paper listing has dozens) *)
  let only = Option.map (String.split_on_char ',') (get "--units") in
  let wanted name = match only with None -> true | Some l -> List.mem name l in
  if List.mem "--clocks" args then begin
    let total = ref 0 and accepted = ref 0 in
    let try_ what mutant =
      incr total;
      match run mutant with
      | Some m -> Printf.printf "refused   %s: %s
%!" what (if String.length m > 170 then String.sub m 0 170 else m)
      | None -> incr accepted; Printf.printf "ACCEPTED  %s
%!" what in
    let units = ("program", file.S.body) :: List.map (fun (h : S.gadget) -> (h.S.gname, h.S.gbody)) file.S.gadgets in
    List.iter (fun (name, body) -> if wanted name then begin
      let nodes = Array.of_list (nodes_of body) in
      let seen = ref 0 in
      Array.iteri (fun k node -> match node with
        | S.ForRange (v, lo, hi, per, b) when S.declared_step v per && !seen < limit ->
            incr seen;
            let what m = Printf.sprintf "%s, loop over %s: %s" name v m in
            let put per' b' = with_body name (at_node k (S.ForRange (v, lo, hi, per', b')) body) in
            try_ (what "step halved") (put (Div (per, Lit 2)) b);
            try_ (what "step one nanosecond longer") (put (fold (Add (per, Lit 1))) b);
            (* the first operation or call of the body, one step later *)
            let first = ref true in
            let rec delay (p : S.prog) : S.prog = match p with
              | S.Op o when !first -> first := false; S.Op { o with S.at = fold (Add (o.S.at, per)) }
              | S.Call (n, args, at) when !first -> first := false; S.Call (n, args, fold (Add (at, per)))
              | S.Seq (a, c) -> let a = delay a in S.Seq (a, delay c)
              | S.ForRange (w, l, h, q, x) -> S.ForRange (w, l, h, q, delay x)
              | S.Guard (bs, x) -> S.Guard (bs, delay x)
              | S.Case (sel, arms) -> S.Case (sel, List.map (fun (j, x) -> (j, delay x)) arms)
              | p -> p in
            try_ (what "first item delayed by the step") (put per (delay b))
        | _ -> ()) nodes
    end) units;
    Printf.printf "clock controls: %d mutants, %d refused, %d accepted
" !total (!total - !accepted) !accepted;
    exit (if !accepted = 0 && !total > 0 then 0 else 1)
  end;
  if List.mem "--family" args then begin
    let total = ref 0 and accepted = ref 0 in
    let report (f : S.sys_file) =
      try Sysc_keep.c6_report.Sysc_keep.c6_open <- [];
          `Lines (Gexpr.with_physical_fold_cache (fun () -> Sysc.listing_report checked f))
      with Sysc_ir.Refused m -> `Refused m in
    let try_ ?(listed = "") what mutant =
      incr total;
      match report mutant with
      | `Refused m -> Printf.printf "refused   %s: %s\n%!" what (if String.length m > 160 then String.sub m 0 160 else m)
      | `Lines lines ->
          let hits = if listed = "" then [] else
              List.filter (fun l -> String.length l >= String.length listed
                                    && String.sub l 0 (String.length listed) = listed) lines in
          if hits <> [] then Printf.printf "listed    %s: %s\n%!" what (List.hd hits)
          else begin incr accepted; Printf.printf "ACCEPTED  %s\n%!" what end in
    let is_dispatch n = Sysc_expand.is_dispatch_helper n && not (Sysc_expand.has_prefix Sysc_expand.frame_prefix n) in
    let rec calls_dispatch (p : S.prog) = match p with
      | S.Call (n, _, _) -> is_dispatch n
      | S.Seq (a, b) -> calls_dispatch a || calls_dispatch b
      | S.ForRange (_, _, _, _, b) | S.Guard (_, b) -> calls_dispatch b
      | S.Case (_, arms) -> List.exists (fun (_, b) -> calls_dispatch b) arms
      | _ -> false in
    let units = ("program", file.S.body) :: List.filter_map (fun (h : S.gadget) ->
      if Sysc_expand.is_local_helper h.S.gname then None else Some (h.S.gname, h.S.gbody)) file.S.gadgets in
    List.iter (fun (name, body) -> if wanted name then begin
      let nodes = Array.of_list (nodes_of body) in
      Array.iteri (fun k node -> match node with
        (* a loop that calls a representative helper (a member loop, the rounds around it), not a
           presence (at most one trip) *)
        | S.ForRange (v, lo, hi, per, b) when calls_dispatch b
                                           && (match fold hi with Mod (_, Lit 2) | Sub (Lit 1, _) -> false | _ -> true) ->
            let what m = Printf.sprintf "%s, loop over %s: %s" name v m in
            ignore per;
            try_ ~listed:"C6 trips unverified" (what "period cut to 1 ns")
              (with_body name (at_node k (S.ForRange (v, lo, hi, Lit 1, b)) body))
        | S.Call (n, args, at) when is_dispatch n ->
            let what m = Printf.sprintf "%s, call of %s: %s" name n m in
            try_ (what "dropped") (with_body name (at_node k S.Skip body));
            (match args with
             | sel :: rest -> try_ (what "selector moved to the next representative")
                                (with_body name (at_node k (S.Call (n, fold (Add (sel, Lit 1)) :: rest, at)) body))
             | [] -> ())
        | _ -> ()) nodes
    end) units;
    Printf.printf "family controls: %d mutants, %d refused or listed, %d accepted\n" !total (!total - !accepted) !accepted;
    exit (if !accepted = 0 && !total > 0 then 0 else 1)
  end;
  if List.mem "--fan" args then begin
    let total = ref 0 and accepted = ref 0 in
    (* the arm rule itself (Sysc_templates.fan_arm), on operation lists independent of timing:
       the correct arm is accepted, each fault refused *)
    (let open Sysc_templates in
     let row = [ (5, Code.PX); (6, Code.PX); (7, Code.PZ) ] in
     let good = [ FCopy (FCq, FCw 0); FCopy (FCw 0, FCw 1); FCtrl (FCw 0, (5, Code.PX)); FCtrl (FCw 1, (6, Code.PX));
                  FCtrl (FCw 1, (7, Code.PZ)); FCopy (FCw 0, FCw 1); FCopy (FCq, FCw 0) ] in
     let rec drop k = function [] -> [] | x :: r -> if k = 0 then r else x :: drop (k - 1) r in
     let rec insert k y l = if k = 0 then y :: l else match l with [] -> [ y ] | x :: r -> x :: insert (k - 1) y r in
     let judge what ?(negative = false) ops expect =
       incr total;
       let verdict = try ignore (fan_arm what row negative ops); true with Mismatch _ -> false in
       if verdict = expect then Printf.printf "arm rule  %s: %s as expected
" what (if expect then "accepted" else "refused")
       else begin incr accepted; Printf.printf "ARM RULE WRONG  %s: %s
" what (if verdict then "accepted" else "refused") end in
     judge "the correct arm" good true;
     judge "the plain ladder from cq" [ FCtrl (FCq, (7, Code.PZ)); FCtrl (FCq, (5, Code.PX)); FCtrl (FCq, (6, Code.PX)) ] true;
     judge "the correct arm of a negative row" ~negative:true (good @ [ FSign FCq ]) true;
     judge "a chunk gate before its copy (in place)" [ FCopy (FCq, FCw 0); FCtrl (FCw 1, (6, Code.PX)); FCopy (FCw 0, FCw 1);
       FCtrl (FCw 0, (5, Code.PX)); FCtrl (FCw 1, (7, Code.PZ)); FCopy (FCw 0, FCw 1); FCopy (FCq, FCw 0) ] false;
     judge "the unfan CNOT dropped" (drop 5 good) false;
     judge "the last CNOT from cq dropped" (drop 6 good) false;
     judge "a site dropped" (drop 2 good) false;
     judge "a site doubled" (insert 3 (FCtrl (FCw 0, (5, Code.PX))) good) false;
     judge "a site with the wrong Pauli" (List.map (function FCtrl (c, (7, _)) -> FCtrl (c, (7, Code.PX)) | x -> x) good) false;
     judge "the copy made twice (the cell back to 0)" (insert 2 (FCopy (FCw 0, FCw 1)) good) false;
     judge "the sign on the workspace" ~negative:true (good @ [ FSign (FCw 0) ]) false;
     judge "the sign on a cell holding cq (equal, refused: the rule is conservative)" ~negative:true (insert 1 (FSign (FCw 0)) good) false;
     judge "a negative row without its sign" ~negative:true good false;
     judge "a CNOT onto cq" (good @ [ FCopy (FCw 0, FCq) ]) false;
     judge "a CNOT from a cell onto itself" (insert 1 (FCopy (FCw 0, FCw 0)) good) false;
     judge "a fan CNOT reversed" (List.mapi (fun i x -> if i = 1 then FCopy (FCw 1, FCw 0) else x) good) false);
    (* an independent semantic check of the arms P2 emits for the declared code: a stabilizer
       simulation of H cq; arm; measure cq in X must measure the signed row on the block, with no
       ancilla left entangled (C2's `simulate`/`against`); for each kind, row 0, the heaviest row
       and a negative row; and a control with the last unfan CNOT dropped *)
    (let code = checked.Sysc.lcode in
     let open Sysc_ir in
     let key _ q = qubit_pretty q in
     let is_data k = String.length k > 4 && String.sub k 0 4 = "data" in
     let cq = QP (Var "cq") and cw i = QP (fold (Add (Var "cw", Lit i))) in
     List.iter (fun kind ->
       let rows = List.init code.Code.k (fun j -> (j, Sysc_expand.factor_row code kind j)) in
       let weight (_, r) = List.length r.Code.sites in
       let heaviest = List.fold_left (fun a r -> if weight r > weight a then r else a) (List.hd rows) rows in
       let picks = List.sort_uniq compare (fst (List.hd rows) :: fst heaviest
         :: (match List.find_opt (fun (_, r) -> r.Code.negative) rows with Some (j, _) -> [ j ] | None -> [])) in
       List.iter (fun j ->
         let row = List.assoc j rows in
         let arm = List.map (function Op o -> o | _ -> assert false)
             (items (Sysc_expand.fan_alt code kind ~port:false ~cq ~cw j)) in
         let m = Sysc_expand.fan_size (List.length row.Code.sites) in
         let run_sim what arm expect =
           incr total;
           let ops = List.map (fun o -> (o, [])) ([ G1 ("H", cq) ] @ arm @ [ Meas (Sys_ast.BX, cq, BI ("out", Lit 0, Lit 1)) ]) in
           let verdict = try
               let sim = Sysc_templates.simulate ~key ~is_data ops in
               let out = match List.of_seq (Hashtbl.to_seq_values sim.Sysc_templates.outs) with [ o ] -> o | _ -> assert false in
               Sysc_templates.against ~what sim
                 (List.map (fun (q, p) -> (qubit_pretty (QD (fold (Add (Var "dbase", Lit q)))), p)) row.Code.sites)
                 row.Code.negative out;
               true
             with Sysc_templates.Mismatch _ -> false in
           if verdict = expect then Printf.printf "simulated %s: %s as expected
%!" what (if expect then "controlled row" else "refused")
           else begin incr accepted; Printf.printf "SIMULATION WRONG  %s
%!" what end in
         let what = Printf.sprintf "%s arm %d (weight %d, m = %d%s)" (Qppm_ast.pkind_pretty kind) j
             (List.length row.Code.sites) m (if row.Code.negative then ", negative" else "") in
         run_sim what arm true;
         if m > 1 then begin
           let last_copy = List.fold_left (fun (i, best) o -> (i + 1, match o with
             | G2 ("CNOT", QP a, QP b) when a <> Var "cq" && b <> Var "cq" -> i | _ -> best)) (0, -1) arm |> snd in
           run_sim (what ^ " with its last unfan CNOT dropped") (List.filteri (fun i _ -> i <> last_copy) arm) false
         end) picks) [ Qppm_ast.X; Qppm_ast.Y; Qppm_ast.Z ]);
    let try_ what mutant =
      incr total;
      match run mutant with
      | Some m -> Printf.printf "refused   %s: %s\n%!" what (if String.length m > 150 then String.sub m 0 150 else m)
      | None -> incr accepted; Printf.printf "ACCEPTED  %s\n%!" what in
    let cell (st : S.site) = match st.S.sreg with
      | S.RAnc | S.RAncPatch | S.RSurg -> Sysc_listing.lit_diff st.S.sidx (Var "cw") | _ -> None in
    let is_cw st = cell st <> None in
    let ops_of b = List.filter_map (function S.Op o -> Some o | _ -> None) (nodes_of b) in
    let index_of b pred = (* the node index of the first operation satisfying pred *)
      let nodes = Array.of_list (nodes_of b) in
      let r = ref None in
      Array.iteri (fun k n -> match n, !r with S.Op o, None when pred o -> r := Some k | _ -> ()) nodes; !r in
    let last_index_of b pred =
      let nodes = Array.of_list (nodes_of b) in
      let r = ref None in
      Array.iteri (fun k n -> match n with S.Op o when pred o -> r := Some k | _ -> ()) nodes; !r in
    let copy (o : S.op) = match o.S.kind, o.S.sites with S.Gate2q "CNOT", [ a; b ] -> is_cw a && is_cw b | _ -> false in
    let chunk (o : S.op) = match o.S.kind, o.S.sites with S.Gate2q _, [ a; b ] -> is_cw a && not (is_cw b) | _ -> false in
    let start b = List.fold_left (fun acc (o : S.op) -> match fold o.S.at with Lit t -> min acc t | _ -> acc) max_int (ops_of b) in
    List.iter (fun (g : S.gadget) ->
      if Sysc_expand.has_prefix Sysc_expand.fan_prefix g.S.gname && wanted g.S.gname then
      match g.S.gbody with
      | S.Case (sel, arms) ->
          let fanned = List.filter (fun (_, b) -> List.exists copy (ops_of b)) arms in
          let size (_, b) = List.length (ops_of b) in
          let negative (_, b) = List.exists (fun (o : S.op) -> o.S.kind = S.Gate1q "Z") (ops_of b) in
          let longest = List.fold_left (fun acc a -> if size a > size acc then a else acc) (List.hd fanned) fanned in
          let picks = List.sort_uniq compare
            ([ fst (List.hd fanned); fst longest ]
             @ (match List.find_opt negative fanned with Some (j, _) -> [ j ] | None -> [])) in
          List.iter (fun j ->
            let b = List.assoc j arms in
            let arm b' = { file with S.gadgets = List.map (fun (h : S.gadget) ->
              if h.S.gname = g.S.gname then { h with S.gbody = S.Case (sel, List.map (fun (i, x) ->
                if i = j then (i, b') else (i, x)) arms) } else h) file.S.gadgets } in
            let what k = Printf.sprintf "%s arm %d: %s" g.S.gname j k in
            let node k = match (Array.of_list (nodes_of b)).(k) with S.Op o -> o | _ -> assert false in
            (match last_index_of b copy with
             | Some k -> try_ (what "unfan CNOT dropped") (arm (at_node k S.Skip b)) | None -> ());
            (match index_of b copy with
             | Some k -> let o = node k in
                 try_ (what "fan CNOT reversed") (arm (at_node k (S.Op { o with S.sites = List.rev o.S.sites }) b))
             | None -> ());
            (match index_of b (fun o -> chunk o && (match o.S.sites with a :: _ -> cell a <> Some 0 | _ -> false)) with
             | Some k -> let o = node k in
                 try_ (what "chunk gate before its copy") (arm (at_node k (S.Op { o with S.at = Lit (start b) }) b))
             | None -> ());
            (match index_of b chunk with
             | Some k -> let o = node k in
                 try_ (what "site dropped") (arm (at_node k S.Skip b));
                 let late = match fold o.S.at with Lit t -> Lit (t + 1) | e -> e in
                 try_ (what "site doubled") (arm (at_node k (S.Seq (S.Op o, S.Op { o with S.at = late })) b))
             | None -> ());
            (match index_of b (fun o -> o.S.kind = S.Gate1q "Z") with
             | Some k -> let o = node k in
                 try_ (what "sign moved to the workspace")
                   (arm (at_node k (S.Op { o with S.sites = List.map (fun (st : S.site) -> { st with S.sidx = Var "cw" }) o.S.sites }) b))
             | None -> ())) picks
      | _ -> ()) file.S.gadgets;
    (* the callers *)
    let callers = ("program", file.S.body) :: List.filter_map (fun (h : S.gadget) ->
      if Sysc_expand.is_local_helper h.S.gname then None else Some (h.S.gname, h.S.gbody)) file.S.gadgets in
    List.iter (fun (name, body) -> if wanted name then begin
      let nodes = Array.of_list (nodes_of body) in
      let fan_call = ref None in
      Array.iteri (fun k n -> match n, !fan_call with
        | S.Call (c, [ _; _; _; _ ], _), None when Sysc_expand.has_prefix Sysc_expand.fan_prefix c -> fan_call := Some k
        | _ -> ()) nodes;
      match !fan_call with
      | None -> ()
      | Some k ->
          let n, args, at = match nodes.(k) with S.Call (n, a, t) -> (n, a, t) | _ -> assert false in
          let sel, cq, db, cw = match args with [ a; b; c; d ] -> (a, b, c, d) | _ -> assert false in
          let what m = Printf.sprintf "%s, call of %s: %s" name n m in
          let mutate k' repl = with_body name (at_node k' repl body) in
          try_ (what "workspace aliased to the check qubit") (mutate k (S.Call (n, [ sel; cq; db; cq ], at)));
          try_ (what "workspace moved one cell") (mutate k (S.Call (n, [ sel; cq; db; fold (Add (cw, Lit 1)) ], at)));
          (* the request and release of the workspace narrowed by one cell *)
          let narrow (p : S.prog) = match p with
            | S.Op ({ S.kind = (S.RequestAncilla c | S.ReleaseAncilla c) as kind; S.sites = [ st ]; _ } as o)
              when fold st.S.sidx = fold cw ->
                let c' = fold (Sub (c, Lit 1)) in
                S.Op { o with S.kind = (match kind with S.RequestAncilla _ -> S.RequestAncilla c' | _ -> S.ReleaseAncilla c')
                            ; S.sites = [ { st with S.shi = Option.map (fun h -> fold (Sub (h, Lit 1))) st.S.shi } ] }
            | p -> p in
          let narrowed = ref body in
          Array.iteri (fun k' n -> let n' = narrow n in if n' != n then narrowed := at_node k' n' !narrowed) nodes;
          try_ (what "workspace request narrowed by one cell") (with_body name !narrowed);
          (match Array.to_list (Array.mapi (fun k' n -> (k', n)) nodes) |> List.find_opt (fun (_, n) -> match n with
             | S.Op { S.kind = S.Gate1q _; _ } -> true | _ -> false) with
           | Some (k', S.Op o) ->
               try_ (what "an operation of the caller retargeted onto the workspace")
                 (mutate k' (S.Op { o with S.sites = List.map (fun (st : S.site) ->
                    { st with S.sreg = S.RAnc; S.sidx = fold (Add (cw, Lit 1)) }) o.S.sites }))
           | _ -> ())
    end) callers;
    Printf.printf "fan controls: %d mutants, %d refused, %d accepted\n" !total (!total - !accepted) !accepted;
    exit (if !accepted = 0 && !total > 0 then 0 else 1)
  end;
  if List.mem "--spans" args then begin
    let dur = Option.get !Sysc_keep.c6_durations in
    (* the open obligations, and the scopes not compared (a fault there escapes the check) *)
    let spans_run gs names =
      let r = { Sysc_keep.span_proved = 0; span_not_compared = 0; span_open = [] } in
      Sysc_keep.c6_spans ~dur ~only:names ~program:file.S.body r gs; r in
    let base_nc = Hashtbl.create 16 in
    let spans_open gs names =
      let r = spans_run gs names in
      let key = String.concat "," names in
      let nc = match Hashtbl.find_opt base_nc key with
        | Some n -> n
        | None -> let n = (spans_run file.S.gadgets names).Sysc_keep.span_not_compared in Hashtbl.replace base_nc key n; n in
      if r.Sysc_keep.span_not_compared > nc then "a scope not compared" :: r.Sysc_keep.span_open
      else r.Sysc_keep.span_open in
    let names = List.filter wanted (List.map (fun (g : S.gadget) -> g.S.gname) file.S.gadgets) in
    (match spans_open file.S.gadgets names with
     | [] -> Printf.printf "clean listing: every span proved\n"
     | m :: _ -> Printf.printf "the clean listing has open spans (%s); controls skipped\n" m; exit 1);
    let total = ref 0 and accepted = ref 0 in
    List.iter (fun (g : S.gadget) -> if wanted g.S.gname then begin
      let nodes = Array.of_list (nodes_of g.S.gbody) in
      let recursive n = match List.find_opt (fun (h : S.gadget) -> h.S.gname = n) file.S.gadgets with
        | Some h -> h.S.gformals <> [] && List.nth h.S.gformals (List.length h.S.gformals - 1) = Sysc_keep.span_formal
        | None -> false in
      let faults = List.concat (List.mapi (fun k node -> match node with
        | S.Op o -> [ ("operation delayed by the span", k, S.Op { o with S.at = fold (Add (o.S.at, g.S.gspan)) }) ]
        | S.Call (n, args, at) ->
            [ ("call delayed by the span", k, S.Call (n, args, fold (Add (at, g.S.gspan)))) ]
            @ (if recursive n then
                 let last = List.length args - 1 in
                 [ ("recursive call passes its span + 1", k,
                    S.Call (n, List.mapi (fun i a -> if i = last then fold (Add (a, Lit 1)) else a) args, at)) ]
               else [])
        | _ -> []) (Array.to_list nodes)) in
      let kinds = List.sort_uniq compare (List.map (fun (w, _, _) -> w) faults) in
      List.iter (fun kind ->
        let l = Array.of_list (List.filter (fun (w, _, _) -> w = kind) faults) in
        let n = Array.length l in
        let count = min limit n in
        List.iter (fun i ->
          let _, k, repl = l.(i) in
          let gs = List.map (fun (h : S.gadget) ->
            if h.S.gname = g.S.gname then { h with S.gbody = at_node k repl h.S.gbody } else h) file.S.gadgets in
          incr total;
          if spans_open gs [ g.S.gname ] = [] then begin
            incr accepted; Printf.printf "ACCEPTED: %s, node %d: %s\n%!" g.S.gname k kind end)
          (List.sort_uniq compare (List.init count (fun i -> if count = 1 then 0 else i * (n - 1) / (count - 1))))) kinds
    end) file.S.gadgets;
    Printf.printf "span controls: %d mutants, %d refused, %d accepted\n" !total (!total - !accepted) !accepted;
    exit (if !accepted = 0 then 0 else 1)
  end;
  List.iter (fun (g : S.gadget) -> if wanted g.S.gname then begin
    unit_ g.S.gname g.S.gbody;
    Printf.printf "%s: %d mutants so far, %d accepted\n%!" g.S.gname !total !accepted end) file.S.gadgets;
  if wanted "program" then unit_ "program" file.S.body;
  Printf.printf "%d mutants, %d refused, %d accepted\n" !total (!total - !accepted) !accepted;
  List.iter (fun (r, n) -> Printf.printf "  %4d  %s\n" n r)
    (List.sort compare (Hashtbl.fold (fun r n acc -> (r, n) :: acc) reasons []));
  if gaps then begin
    Printf.printf "outside the listing checks so far: %d faults planted, %d accepted\n" !gap_total !gap_accepted;
    List.iter (fun (k, (a, t)) -> Printf.printf "  %4d of %4d accepted  %s\n" a t k)
      (List.sort compare (Hashtbl.fold (fun k v acc -> (k, v) :: acc) gap_kinds []))
  end;
  exit (if !accepted = 0 then 0 else 1)
