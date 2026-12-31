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
   frame updates.  The listing checkers L1-L3 do not read those (but a dropped route, which
   L1r refuses when no other route in the scope covers the gate); K6 (Sysc_keep), which
   compares the listing with the allocated program, does, except for requests.  Their
   verdicts are printed and do not fail the control.
   `--spans` instead plants faults for the span check (C6, `Declared_spans.c6_spans`): an operation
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
   `C6 trips unverified` (C6 refuses a definite conflict only; design 4.6a, `fuse-fanout` over shared blocks).
   A member loop with inline ladders (a family of one-block members) gets one member more and
   its mask dropped; each must be refused.
   `--routes` instead plants faults for the route rule (`local-rounds`, Expand_checks.local_rounds):
   in the listing, every route dropped (at most N per unit; in a round helper of a code that is
   not one planar patch, Expand_checks.planar_patch, its routes stay required), in a round helper
   a two-qubit gate moved out of its patch extraction (its block operand to `dbase + n`, or its
   ancilla operand to an ancilla the helper does not request), and a call of a round helper of a
   planar-patch code whose block argument is shifted by +1, by +n/2, by -1 and onto the residue
   of every other ancilla range (or data family) of the unit (the round then straddles two
   blocks; L2b), and by +n or to just past the end of the range or family that holds it (with
   K6 dropped these are tallied apart: such a window may be another block, which only K6
   sees).  Only calls of a helper whose listing body uses the exemption
   (Round_blocks.uses_exemption), and not calls inside a loop of no trip (they never run).
   For a logical-ancilla round call on a block the unit requests as a patch: an extra release
   of the block right after its request (with fresh nodes; sharing the nodes of the block's
   own release; inside a loop of one trip; inside a dispatch arm that always runs), a release
   after the call inside the call's own loop (every later trip then runs after an earlier
   trip's release), the request without its patch tag, and the call moved onto a held range
   that is not a declared block.  When the example is compiled here (not `--dump`), the same route
   drops and moves on the VSC, against C4 with the rule in force.  Each must be refused. *)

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
    | S.Guard (_, b) | S.GuardNot (_, b) -> go acc b
    | S.Case (_, arms) -> List.fold_left (fun acc (_, b) -> go acc b) acc arms
  in
  List.rev (go [] p)

(* Per node of `nodes_of`: the dispatch arm it lies in (0 outside any; nested arms numbered in
   order) and whether it lies in a loop of no trip (dead: a fault there changes nothing). *)
let node_info (p : S.prog) : (int * bool) array =
  let acc = ref [] and arms = ref 0 in
  let rec go arm dead = function
    | S.Skip -> ()
    | S.Op _ | S.Call _ -> acc := (arm, dead) :: !acc
    | S.Seq (a, b) ->
        go arm dead a;
        go arm dead b
    | S.ForRange (_, lo, hi, _, b) ->
        acc := (arm, dead) :: !acc;
        let empty = match (fold lo, fold hi) with Lit l, Lit h -> h <= l | _ -> false in
        go arm (dead || empty) b
    | S.Guard (_, b) | S.GuardNot (_, b) -> go arm dead b
    | S.Case (_, cases) ->
        List.iter
          (fun (_, b) ->
            incr arms;
            go !arms dead b)
          cases
  in
  go 0 false p;
  Array.of_list (List.rev !acc)

(* Replace node number k by `repl`. *)
let at_node (k : int) (repl : S.prog) (p : S.prog) : S.prog =
  let n = ref (-1) in
  let rec go = function
    | S.Skip -> S.Skip
    | (S.Op _ | S.Call _) as x ->
        incr n;
        if !n = k then repl else x
    | S.Seq (a, b) ->
        let a = go a in
        let b = go b in
        S.Seq (a, b)
    | S.ForRange (v, lo, hi, per, b) ->
        incr n;
        if !n = k then repl else S.ForRange (v, lo, hi, per, go b)
    | S.Guard (bs, b) -> S.Guard (bs, go b)
    | S.GuardNot (bs, b) -> S.GuardNot (bs, go b)
    | S.Case (sel, arms) -> S.Case (sel, List.map (fun (j, b) -> (j, go b)) arms)
  in
  go p

let shift_index (s : S.site) : S.site = { s with S.sidx = fold (Add (s.S.sidx, Lit 1)) }

(* The single faults of operation k of a helper: (name, replacement). *)
let helper_faults ?(arm : int array option) (ops : S.prog array) (k : int) : (string * S.prog) list =
  match ops.(k) with
  | S.Op o -> (
      (* Two operations on one qubit at once: this one starts when the latest earlier
         operation naming one of its operands starts.  A release takes no time, so it is not
         such a predecessor. *)
      let plain (s : S.site) = { s with S.spauli = None } in
      let overlap =
        let mine = List.map plain o.S.sites in
        let best = ref None in
        Array.iteri
          (fun i n ->
            match n with
            | S.Op p when i <> k && match arm with Some a -> a.(i) = a.(k) | None -> true -> (
                match (fold p.S.at, fold o.S.at, p.S.kind) with
                | _, _, S.ReleaseAncilla _ -> ()
                | Lit tp, Lit t, _ when tp < t && List.exists (fun s -> List.mem (plain s) mine) p.S.sites
                  -> (
                    match !best with Some b when b >= tp -> () | _ -> best := Some tp)
                | _ -> ())
            | _ -> ())
          ops;
        match !best with
        | Some tp ->
            [ ("starts with the previous operation on one of its qubits", S.Op { o with S.at = Lit tp }) ]
        | None -> []
      in
      [ ("dropped", S.Skip) ]
      @
      match (o.S.kind, o.S.sites) with
      | S.Gate2q g, [ a; b ] ->
          (if g = "CZ" then [] else [ ("operands swapped", S.Op { o with S.sites = [ b; a ] }) ])
          @ [
              ("second operand moved to the next qubit", S.Op { o with S.sites = [ a; shift_index b ] });
              ("first operand moved to the next qubit", S.Op { o with S.sites = [ shift_index a; b ] });
              ("gate changed", S.Op { o with S.kind = S.Gate2q (if g = "CZ" then "CNOT" else "CZ") });
            ]
          @ overlap
      | S.Gate1q g, _ ->
          [ ("gate changed", S.Op { o with S.kind = S.Gate1q (if g = "H" then "S" else "H") }) ] @ overlap
      | S.Measure b, _ ->
          [
            ("basis flipped", S.Op { o with S.kind = S.Measure (if b = S.BX then S.BZ else S.BX) });
            ( "outcome written one bit further",
              S.Op
                {
                  o with
                  S.writes =
                    List.map
                      (fun (w : S.rec_band) -> { w with S.rbase = fold (Add (w.S.rbase, Lit 1)) })
                      o.S.writes;
                } );
          ]
          @ overlap
      | (S.Route | S.ReleaseAncilla _ | S.RequestAncilla _), _ -> overlap
      | S.PauliFrameUpdate, s :: rest ->
          [
            ("first site moved to the next qubit", S.Op { o with S.sites = shift_index s :: rest });
            ( "axis of the first site changed",
              S.Op
                {
                  o with
                  S.sites =
                    { s with S.spauli = Some (if s.S.spauli = Some S.PaX then S.PaZ else S.PaX) } :: rest;
                } );
            ( "condition moved one bit further",
              S.Op
                {
                  o with
                  S.reads =
                    List.map
                      (fun (r : S.rec_band) -> { r with S.rbase = fold (Add (r.S.rbase, Lit 1)) })
                      o.S.reads;
                } );
            ("condition dropped", S.Op { o with S.reads = [] });
          ]
      | _ -> [])
  | _ -> []

let is_decode (o : S.op) =
  match o.S.kind with S.DecodeSyndrome _ | S.DecodeSyndromeInput _ -> true | _ -> false

(* Does the body hold work the .qec demands (a call, a decode, a magic request)? *)
let rec demanded (p : S.prog) : bool =
  match p with
  | S.Skip -> false
  | S.Call (n, _, _) -> not (Expand_env.is_derived_helper n)
  | S.Op o -> ( is_decode o || match o.S.kind with S.RequestMagic _ -> true | _ -> false)
  | S.Seq (a, b) -> demanded a || demanded b
  | S.ForRange (_, _, _, _, b) | S.Guard (_, b) | S.GuardNot (_, b) -> demanded b
  | S.Case (_, arms) -> List.exists (fun (_, b) -> demanded b) arms

(* The faults of a node of an authored unit against the demand: (name, replacement). *)
let demand_faults (node : S.prog) : (string * S.prog) list =
  (* the node run only when a record bit is set: demanded work moved under a guard *)
  let guarded =
    ("moved under a guard", S.Guard ([ { S.rreg = S.CRec; rbase = Lit 0; rlen = Lit 1 } ], node))
  in
  match node with
  | S.Call (n, _, _) when not (Expand_env.is_derived_helper n) -> [ ("call dropped", S.Skip); guarded ]
  | S.ForRange (v, lo, hi, per, b) when demanded b && fold (Sub (hi, lo)) <> Lit 0 ->
      [ ("loop one trip short", S.ForRange (v, lo, fold (Sub (hi, Lit 1)), per, b)) ]
  | S.Op o when is_decode o ->
      [
        ("decode dropped", S.Skip);
        guarded;
        ( "decode one bit short",
          S.Op
            {
              o with
              S.reads =
                List.mapi
                  (fun i (r : S.rec_band) ->
                    if i = 0 then { r with S.rlen = fold (Sub (r.S.rlen, Lit 1)) } else r)
                  o.S.reads;
            } );
      ]
  | S.Op { S.kind = S.RequestMagic _; _ } -> [ ("magic request dropped", S.Skip); guarded ]
  | _ -> []

(* The faults of a node of an authored unit against the record discipline. *)
let record_faults (node : S.prog) : (string * S.prog) list =
  let further (r : S.rec_band) = { r with S.rbase = fold (Add (r.S.rbase, Lit 1)) } in
  match node with
  | S.Op o when is_decode o ->
      [
        ("decode band moved one bit further", S.Op { o with S.reads = List.map further o.S.reads });
        ("decode starts at time 0", S.Op { o with S.at = Lit 0 });
      ]
  | S.Op ({ S.kind = S.Measure _; _ } as o)
    when List.exists (fun (w : S.rec_band) -> w.S.rreg = S.CSyn) o.S.writes ->
      [
        ("syndrome measurement dropped", S.Skip);
        ("syndrome outcome written one bit further", S.Op { o with S.writes = List.map further o.S.writes });
      ]
  | S.Call (n, args, at) when Expand_env.is_round_helper n -> (
      match args with
      | [ d; a; c ] ->
          [ ("round writes its syndrome one bit further", S.Call (n, [ d; a; fold (Add (c, Lit 1)) ], at)) ]
      | _ -> [])
  | _ -> []

(* Faults outside what the listing checkers claim so far. *)
let gap_faults (node : S.prog) : (string * S.prog) list =
  match node with
  | S.Op { S.kind = S.Gate1q _ | S.Gate2q _; _ } -> [ ("gate dropped (authored unit)", S.Skip) ]
  | S.Op { S.kind = S.Measure _; _ } -> [ ("measurement dropped (authored unit)", S.Skip) ]
  | S.Op { S.kind = S.Route; _ } -> [ ("route dropped (authored unit)", S.Skip) ]
  | S.Op { S.kind = S.RequestAncilla _; _ } -> [ ("request dropped (authored unit)", S.Skip) ]
  | S.Op { S.kind = S.PauliFrameUpdate; _ } -> [ ("frame update dropped (authored unit)", S.Skip) ]
  | _ -> []

(* The loops around each node of `nodes_of`, innermost first: (binder, lo, hi, period). *)
let scopes_of (p : S.prog) : (string * idx * idx * idx) list array =
  let acc = ref [] in
  let rec go loops = function
    | S.Skip -> ()
    | S.Op _ | S.Call _ -> acc := loops :: !acc
    | S.Seq (a, b) ->
        go loops a;
        go loops b
    | S.ForRange (v, lo, hi, per, b) ->
        acc := loops :: !acc;
        go ((v, lo, hi, per) :: loops) b
    | S.Guard (_, b) | S.GuardNot (_, b) -> go loops b
    | S.Case (_, arms) -> List.iter (fun (_, b) -> go loops b) arms
  in
  go [] p;
  Array.of_list (List.rev !acc)

(* a copy that shares no node with its original *)
let unshared (x : 'a) : 'a = Marshal.from_string (Marshal.to_string x []) 0

(* the VSC of an example compiled here with `--routes` (C4's input) *)
let vsc_kept : Sysc_ir.unit_ list ref = ref []

(* Operation k of a VSC body (in walk order) replaced by `f k op`. *)
let ir_map_ops (f : int -> Sysc_ir.op -> Sysc_ir.prog) (p : Sysc_ir.prog) : Sysc_ir.prog =
  let n = ref (-1) in
  let rec go = function
    | Sysc_ir.Op o ->
        incr n;
        f !n o
    | Sysc_ir.Seq (a, b) ->
        let a = go a in
        let b = go b in
        Sysc_ir.Seq (a, b)
    | Sysc_ir.For (v, lo, hi, b) -> Sysc_ir.For (v, lo, hi, go b)
    | Sysc_ir.Guard (bs, b) -> Sysc_ir.Guard (bs, go b)
    | Sysc_ir.Cases (sel, alts) -> Sysc_ir.Cases (sel, List.map (fun (j, b) -> (j, go b)) alts)
    | x -> x
  in
  go p

(* `limit` sites spread over n *)
let spread limit n =
  let count = min limit n in
  List.sort_uniq compare (List.init count (fun i -> if count = 1 then 0 else i * (n - 1) / (count - 1)))

let () =
  let args = Array.to_list Sys.argv in
  let get flag =
    let rec go = function f :: v :: _ when f = flag -> Some v | _ :: rest -> go rest | [] -> None in
    go args
  in
  let need flag = match get flag with Some v -> v | None -> failwith (flag ^ " is required") in
  let limit = match get "--limit" with Some n -> int_of_string n | None -> 3 in
  let gaps = List.mem "--gaps" args in
  (* `--dump path`: a listing dumped by SYSC_DUMP_LISTING, instead of compiling one *)
  let checked, file =
    match get "--dump" with
    | Some path ->
        Canon_emit.enable ();
        let ic = open_in_bin path in
        let (checked, file, tables, explicit) :
            Listing_report.listing_inputs * S.sys_file * (string * int array) list * bool =
          Marshal.from_channel ic
        in
        close_in ic;
        List.iter (fun (k, v) -> S.register_table k v) tables;
        Expand_maintenance.explicit_maintenance := explicit;
        Gexpr.tight_division := true;
        (checked, file)
    | None ->
        let source =
          match List.filter (fun a -> Filename.check_suffix a ".qec") args with
          | [ s ] -> s
          | _ -> failwith "usage: sysc_listing_mutants input.qec --machine M --system-spec K"
        in
        Canon_emit.enable ();
        let newline = String.make 1 (Char.chr 10) in
        let text =
          Artifact_io.read_file source
          |> String.split_on_char (Char.chr 10)
          |> List.filter (fun l -> not (String.starts_with ~prefix:"resource {" (String.trim l)))
          |> String.concat newline
        in
        let input = Qec_text_input.parse text in
        let machine = Sysc_machine.of_text (Artifact_io.read_file (need "--machine")) in
        let spec_text = Artifact_io.read_file (need "--system-spec") in
        let maintain =
          match get "--maintenance" with
          | None | Some "background" -> true
          | Some "none" -> false
          | Some "explicit" ->
              Expand_maintenance.explicit_maintenance := true;
              false
          | Some m -> failwith ("--maintenance: " ^ m)
        in
        let opts =
          match get "--opt" with None -> [] | Some s -> List.filter (( <> ) "") (String.split_on_char ',' s)
        in
        let keep_ir = List.mem "--routes" args in
        (* `--point FILE`: the parameter point, as `qec_sys_staged --point` reads it *)
        (match get "--point" with
        | Some path ->
            Parameter_point.point :=
              Some
                (List.filter_map
                   (fun l ->
                     match String.split_on_char '=' (String.trim l) with
                     | [ k; v ] ->
                         Option.map (fun n -> (String.trim k, n)) (int_of_string_opt (String.trim v))
                     | _ -> None)
                   (String.split_on_char (Char.chr 10) (Artifact_io.read_file path)))
        | None -> ());
        let out =
          try Sysc.compile ~maintain ~keep_ir ~opts ~listing_checks:false ~machine ~spec_text input
          with Sysc_ir.Refused m ->
            Printf.eprintf "compilation refused: %s\n" m;
            exit 2
        in
        vsc_kept := out.Compile_output.vsc;
        (out.Compile_output.checked, out.Compile_output.file)
  in
  (* `--no-k6`: the listing checks alone, so that a fault K6 would catch shows what L1-L3 see *)
  let checked = if List.mem "--no-k6" args then { checked with Listing_report.lasc = [] } else checked in
  (* the durations the dependence check of K6 needs (C6, first part) *)
  Scope_order.c6_durations := Some (Scope_order.durations_of checked.Listing_report.lmachine);
  let run (f : S.sys_file) : string option =
    try
      Kept_schedule.c6_report.Scope_order.c6_open <- [];
      ignore (Gexpr.with_physical_fold_cache (fun () -> Listing_report.listing_report checked f));
      None
    with Sysc_ir.Refused m -> Some m
  in
  (match run file with
  | Some m ->
      Printf.printf "the clean listing is refused: %s\n" m;
      exit 1
  | None -> Printf.printf "clean listing: accepted\n");
  let total = ref 0 and accepted = ref 0 and gap_total = ref 0 and gap_accepted = ref 0 in
  let reasons : (string, int) Hashtbl.t = Hashtbl.create 16 in
  let gap_kinds : (string, int * int) Hashtbl.t = Hashtbl.create 16 in
  let with_body name body =
    if name = "program" then { file with S.body }
    else
      {
        file with
        S.gadgets =
          List.map
            (fun (h : S.gadget) -> if h.S.gname = name then { h with S.gbody = body } else h)
            file.S.gadgets;
      }
  in
  let unit_ name (body : S.prog) =
    let nodes = Array.of_list (nodes_of body) in
    let info = node_info body in
    let arm = Array.map fst info in
    let helper = Expand_env.is_local_helper name in
    (* per fault kind, at most `limit` sites, spread over the unit *)
    let sites : (string * bool, (int * S.prog) list) Hashtbl.t = Hashtbl.create 32 in
    let note gap k (fault, repl) =
      let what =
        match nodes.(k) with
        | S.Op o -> List.hd (String.split_on_char ' ' (S.opkind_pretty o.S.kind)) ^ " "
        | _ -> ""
      in
      let key = (what ^ fault, gap) in
      Hashtbl.replace sites key ((k, repl) :: Option.value ~default:[] (Hashtbl.find_opt sites key))
    in
    Array.iteri
      (fun k node ->
        if snd info.(k) then ()
        else if helper then List.iter (note false k) (helper_faults ~arm nodes k)
        else begin
          List.iter (note false k) (demand_faults node);
          List.iter (note false k) (record_faults node);
          (* an operation started with the previous operation on one of its qubits *)
          List.iter
            (fun (name, repl) ->
              if name = "starts with the previous operation on one of its qubits" then
                note false k ("(authored unit) " ^ name, repl))
            (helper_faults ~arm nodes k);
          if gaps then List.iter (note true k) (gap_faults node)
        end)
      nodes;
    Hashtbl.iter
      (fun (key, gap) l ->
        let l = Array.of_list (List.rev l) in
        let n = Array.length l in
        let count = min limit n in
        let picks =
          List.sort_uniq compare
            (List.init count (fun i -> if count = 1 then 0 else i * (n - 1) / (count - 1)))
        in
        List.iter
          (fun i ->
            let k, repl = l.(i) in
            let mutant = with_body name (at_node k repl body) in
            let verdict = run mutant in
            if gap then begin
              incr gap_total;
              let a, t = Option.value ~default:(0, 0) (Hashtbl.find_opt gap_kinds key) in
              Hashtbl.replace gap_kinds key ((if verdict = None then a + 1 else a), t + 1);
              if verdict = None then incr gap_accepted
            end
            else begin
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
                    | S.Op o -> Sys_lines.op_line o
                    | S.Call (n, _, _) -> "call " ^ n
                    | S.ForRange (v, _, hi, _, _) -> Printf.sprintf "for %s < %s" v (pp hi)
                    | _ -> "?")
                    key;
                  flush stdout
            end)
          picks)
      sites
  in
  (* `--units a,b`: only these units (a paper listing has dozens) *)
  let only = Option.map (String.split_on_char ',') (get "--units") in
  let wanted name = match only with None -> true | Some l -> List.mem name l in
  if List.mem "--clocks" args then begin
    let total = ref 0 and accepted = ref 0 in
    let try_ what mutant =
      incr total;
      match run mutant with
      | Some m ->
          Printf.printf "refused   %s: %s\n%!" what (if String.length m > 170 then String.sub m 0 170 else m)
      | None ->
          incr accepted;
          Printf.printf "ACCEPTED  %s\n%!" what
    in
    let units =
      ("program", file.S.body) :: List.map (fun (h : S.gadget) -> (h.S.gname, h.S.gbody)) file.S.gadgets
    in
    List.iter
      (fun (name, body) ->
        if wanted name then begin
          let nodes = Array.of_list (nodes_of body) in
          let seen = ref 0 in
          Array.iteri
            (fun k node ->
              match node with
              | S.ForRange (v, lo, hi, per, b) when S.declared_step v per && !seen < limit ->
                  incr seen;
                  let what m = Printf.sprintf "%s, loop over %s: %s" name v m in
                  let put per' b' = with_body name (at_node k (S.ForRange (v, lo, hi, per', b')) body) in
                  try_ (what "step halved") (put (Div (per, Lit 2)) b);
                  try_ (what "step one nanosecond longer") (put (fold (Add (per, Lit 1))) b);
                  (* the first operation or call of the body, one step later *)
                  let first = ref true in
                  let rec delay (p : S.prog) : S.prog =
                    match p with
                    | S.Op o when !first ->
                        first := false;
                        S.Op { o with S.at = fold (Add (o.S.at, per)) }
                    | S.Call (n, args, at) when !first ->
                        first := false;
                        S.Call (n, args, fold (Add (at, per)))
                    | S.Seq (a, c) ->
                        let a = delay a in
                        S.Seq (a, delay c)
                    | S.ForRange (w, l, h, q, x) -> S.ForRange (w, l, h, q, delay x)
                    | S.Guard (bs, x) -> S.Guard (bs, delay x)
                    | S.Case (sel, arms) -> S.Case (sel, List.map (fun (j, x) -> (j, delay x)) arms)
                    | p -> p
                  in
                  try_ (what "first item delayed by the step") (put per (delay b))
              | _ -> ())
            nodes
        end)
      units;
    Printf.printf "clock controls: %d mutants, %d refused, %d accepted\n" !total (!total - !accepted)
      !accepted;
    exit (if !accepted = 0 && !total > 0 then 0 else 1)
  end;
  if List.mem "--family" args then begin
    let total = ref 0 and accepted = ref 0 in
    let report (f : S.sys_file) =
      try
        Kept_schedule.c6_report.Scope_order.c6_open <- [];
        `Lines (Gexpr.with_physical_fold_cache (fun () -> Listing_report.listing_report checked f))
      with Sysc_ir.Refused m -> `Refused m
    in
    let try_ ?(listed = "") what mutant =
      incr total;
      match report mutant with
      | `Refused m ->
          Printf.printf "refused   %s: %s\n%!" what (if String.length m > 160 then String.sub m 0 160 else m)
      | `Lines lines ->
          let hits =
            if listed = "" then []
            else
              List.filter
                (fun l ->
                  String.length l >= String.length listed && String.sub l 0 (String.length listed) = listed)
                lines
          in
          if hits <> [] then Printf.printf "listed    %s: %s\n%!" what (List.hd hits)
          else begin
            incr accepted;
            Printf.printf "ACCEPTED  %s\n%!" what
          end
    in
    let is_dispatch n =
      Expand_env.is_dispatch_helper n && not (Expand_env.has_prefix Expand_env.frame_prefix n)
    in
    let rec calls_dispatch (p : S.prog) =
      match p with
      | S.Call (n, _, _) -> is_dispatch n
      | S.Seq (a, b) -> calls_dispatch a || calls_dispatch b
      | S.ForRange (_, _, _, _, b) | S.Guard (_, b) -> calls_dispatch b
      | S.Case (_, arms) -> List.exists (fun (_, b) -> calls_dispatch b) arms
      | _ -> false
    in
    let units =
      ("program", file.S.body)
      :: List.filter_map
           (fun (h : S.gadget) ->
             if Expand_env.is_local_helper h.S.gname then None else Some (h.S.gname, h.S.gbody))
           file.S.gadgets
    in
    List.iter
      (fun (name, body) ->
        if wanted name then begin
          let nodes = Array.of_list (nodes_of body) in
          Array.iteri
            (fun k node ->
              match node with
              (* a loop that calls a representative helper (a member loop, the rounds around it), not a
           presence (at most one trip) *)
              | S.ForRange (v, lo, hi, per, b)
                when calls_dispatch b
                     && match fold hi with Mod (_, Lit 2) | Sub (Lit 1, _) -> false | _ -> true ->
                  let what m = Printf.sprintf "%s, loop over %s: %s" name v m in
                  ignore per;
                  try_ ~listed:"C6 trips unverified" (what "period cut to 1 ns")
                    (with_body name (at_node k (S.ForRange (v, lo, hi, Lit 1, b)) body))
              (* a member loop with its ladders inline (binder `rv_fan...`): one member more, and the
           mask dropped (every member present).  Each must be refused. *)
              | S.ForRange (v, lo, hi, per, b)
                when String.length v >= 6 && String.sub v 0 6 = "rv_fan" && not (calls_dispatch b) -> (
                  let what m = Printf.sprintf "%s, member loop over %s: %s" name v m in
                  try_ (what "one member more")
                    (with_body name (at_node k (S.ForRange (v, lo, fold (Add (hi, Lit 1)), per, b)) body));
                  match b with
                  | S.ForRange (c, clo, chi, cper, cb) when fold clo = Lit 0 && fold chi <> Lit 1 ->
                      try_ (what "mask dropped")
                        (with_body name
                           (at_node k
                              (S.ForRange (v, lo, hi, per, S.ForRange (c, clo, Lit 1, cper, cb)))
                              body))
                  | _ -> ())
              | S.Call (n, args, at) when is_dispatch n -> (
                  let what m = Printf.sprintf "%s, call of %s: %s" name n m in
                  try_ (what "dropped") (with_body name (at_node k S.Skip body));
                  match args with
                  | sel :: rest ->
                      try_
                        (what "selector moved to the next representative")
                        (with_body name (at_node k (S.Call (n, fold (Add (sel, Lit 1)) :: rest, at)) body))
                  | [] -> ())
              | _ -> ())
            nodes
        end)
      units;
    Printf.printf "family controls: %d mutants, %d refused or listed, %d accepted\n" !total
      (!total - !accepted) !accepted;
    exit (if !accepted = 0 && !total > 0 then 0 else 1)
  end;
  if List.mem "--fan" args then begin
    let total = ref 0 and accepted = ref 0 in
    (* the arm rule itself (Dispatch_templates.fan_arm), on operation lists independent of timing:
       the correct arm is accepted, each fault refused *)
    (let open Dispatch_templates in
     let row = [ (5, Code.PX); (6, Code.PX); (7, Code.PZ) ] in
     let good =
       [
         FCopy (FCq, FCw 0);
         FCopy (FCw 0, FCw 1);
         FCtrl (FCw 0, (5, Code.PX));
         FCtrl (FCw 1, (6, Code.PX));
         FCtrl (FCw 1, (7, Code.PZ));
         FCopy (FCw 0, FCw 1);
         FCopy (FCq, FCw 0);
       ]
     in
     let rec drop k = function [] -> [] | x :: r -> if k = 0 then r else x :: drop (k - 1) r in
     let rec insert k y l =
       if k = 0 then y :: l else match l with [] -> [ y ] | x :: r -> x :: insert (k - 1) y r
     in
     let judge what ?(negative = false) ops expect =
       incr total;
       let verdict =
         try
           ignore (fan_arm what row negative ops);
           true
         with Fragment_simulation.Mismatch _ -> false
       in
       if verdict = expect then
         Printf.printf "arm rule  %s: %s as expected\n" what (if expect then "accepted" else "refused")
       else begin
         incr accepted;
         Printf.printf "ARM RULE WRONG  %s: %s\n" what (if verdict then "accepted" else "refused")
       end
     in
     judge "the correct arm" good true;
     judge "the plain ladder from cq"
       [ FCtrl (FCq, (7, Code.PZ)); FCtrl (FCq, (5, Code.PX)); FCtrl (FCq, (6, Code.PX)) ]
       true;
     judge "the correct arm of a negative row" ~negative:true (good @ [ FSign FCq ]) true;
     judge "a chunk gate before its copy (in place)"
       [
         FCopy (FCq, FCw 0);
         FCtrl (FCw 1, (6, Code.PX));
         FCopy (FCw 0, FCw 1);
         FCtrl (FCw 0, (5, Code.PX));
         FCtrl (FCw 1, (7, Code.PZ));
         FCopy (FCw 0, FCw 1);
         FCopy (FCq, FCw 0);
       ]
       false;
     judge "the unfan CNOT dropped" (drop 5 good) false;
     judge "the last CNOT from cq dropped" (drop 6 good) false;
     judge "a site dropped" (drop 2 good) false;
     judge "a site doubled" (insert 3 (FCtrl (FCw 0, (5, Code.PX))) good) false;
     judge "a site with the wrong Pauli"
       (List.map (function FCtrl (c, (7, _)) -> FCtrl (c, (7, Code.PX)) | x -> x) good)
       false;
     judge "the copy made twice (the cell back to 0)" (insert 2 (FCopy (FCw 0, FCw 1)) good) false;
     judge "the sign on the workspace" ~negative:true (good @ [ FSign (FCw 0) ]) false;
     judge "the sign on a cell holding cq (equal, refused: the rule is conservative)" ~negative:true
       (insert 1 (FSign (FCw 0)) good) false;
     judge "a negative row without its sign" ~negative:true good false;
     judge "a CNOT onto cq" (good @ [ FCopy (FCw 0, FCq) ]) false;
     judge "a CNOT from a cell onto itself" (insert 1 (FCopy (FCw 0, FCw 0)) good) false;
     judge "a fan CNOT reversed" (List.mapi (fun i x -> if i = 1 then FCopy (FCw 1, FCw 0) else x) good) false);
    (* an independent semantic check of the arms P2 emits for the declared code: a stabilizer
       simulation of H cq; arm; measure cq in X must measure the signed row on the block, with no
       ancilla left entangled (C2's `simulate`/`against`); for each kind, row 0, the heaviest row
       and a negative row; and a control with the last unfan CNOT dropped *)
    (let code = checked.Listing_report.lcode in
     let open Sysc_ir in
     let key _ q = qubit_pretty q in
     let is_data k = String.length k > 4 && String.sub k 0 4 = "data" in
     let cq = QP (Var "cq") and cw i = QP (fold (Add (Var "cw", Lit i))) in
     List.iter
       (fun kind ->
         let rows = List.init code.Code.k (fun j -> (j, Expand_operands.factor_row code kind j)) in
         let weight (_, r) = List.length r.Code.sites in
         let heaviest =
           List.fold_left (fun a r -> if weight r > weight a then r else a) (List.hd rows) rows
         in
         let picks =
           List.sort_uniq compare
             (fst (List.hd rows)
             :: fst heaviest
             ::
             (match List.find_opt (fun (_, r) -> r.Code.negative) rows with
             | Some (j, _) -> [ j ]
             | None -> []))
         in
         List.iter
           (fun j ->
             let row = List.assoc j rows in
             let arm =
               List.map
                 (function Op o -> o | _ -> assert false)
                 (items (Expand_ladders.fan_alt code kind ~port:false ~cq ~cw j))
             in
             let m = Expand_ladders.fan_size (List.length row.Code.sites) in
             let run_sim what arm expect =
               incr total;
               let ops =
                 List.map
                   (fun o -> (o, []))
                   ([ G1 ("H", cq) ] @ arm @ [ Meas (Sys_ast.BX, cq, BI ("out", Lit 0, Lit 1)) ])
               in
               let verdict =
                 try
                   let sim = Fragment_simulation.simulate ~key ~is_data ops in
                   let out =
                     match List.of_seq (Hashtbl.to_seq_values sim.Fragment_simulation.outs) with
                     | [ o ] -> o
                     | _ -> assert false
                   in
                   Fragment_simulation.against ~what sim
                     (List.map
                        (fun (q, p) -> (qubit_pretty (QD (fold (Add (Var "dbase", Lit q)))), p))
                        row.Code.sites)
                     row.Code.negative out;
                   true
                 with Fragment_simulation.Mismatch _ -> false
               in
               if verdict = expect then
                 Printf.printf "simulated %s: %s as expected\n%!" what
                   (if expect then "controlled row" else "refused")
               else begin
                 incr accepted;
                 Printf.printf "SIMULATION WRONG  %s\n%!" what
               end
             in
             let what =
               Printf.sprintf "%s arm %d (weight %d, m = %d%s)" (Qppm_ast.pkind_pretty kind) j
                 (List.length row.Code.sites) m
                 (if row.Code.negative then ", negative" else "")
             in
             run_sim what arm true;
             if m > 1 then begin
               let last_copy =
                 List.fold_left
                   (fun (i, best) o ->
                     ( i + 1,
                       match o with
                       | G2 ("CNOT", QP a, QP b) when a <> Var "cq" && b <> Var "cq" -> i
                       | _ -> best ))
                   (0, -1) arm
                 |> snd
               in
               run_sim
                 (what ^ " with its last unfan CNOT dropped")
                 (List.filteri (fun i _ -> i <> last_copy) arm)
                 false
             end)
           picks)
       [ Qppm_ast.X; Qppm_ast.Y; Qppm_ast.Z ]);
    let try_ what mutant =
      incr total;
      match run mutant with
      | Some m ->
          Printf.printf "refused   %s: %s\n%!" what (if String.length m > 150 then String.sub m 0 150 else m)
      | None ->
          incr accepted;
          Printf.printf "ACCEPTED  %s\n%!" what
    in
    let cell (st : S.site) =
      match st.S.sreg with S.RAnc | S.RAncPatch -> Listing_walk.lit_diff st.S.sidx (Var "cw") | _ -> None
    in
    let is_cw st = cell st <> None in
    let ops_of b = List.filter_map (function S.Op o -> Some o | _ -> None) (nodes_of b) in
    let index_of b pred =
      (* the node index of the first operation satisfying pred *)
      let nodes = Array.of_list (nodes_of b) in
      let r = ref None in
      Array.iteri (fun k n -> match (n, !r) with S.Op o, None when pred o -> r := Some k | _ -> ()) nodes;
      !r
    in
    let last_index_of b pred =
      let nodes = Array.of_list (nodes_of b) in
      let r = ref None in
      Array.iteri (fun k n -> match n with S.Op o when pred o -> r := Some k | _ -> ()) nodes;
      !r
    in
    let copy (o : S.op) =
      match (o.S.kind, o.S.sites) with S.Gate2q "CNOT", [ a; b ] -> is_cw a && is_cw b | _ -> false
    in
    let chunk (o : S.op) =
      match (o.S.kind, o.S.sites) with S.Gate2q _, [ a; b ] -> is_cw a && not (is_cw b) | _ -> false
    in
    let start b =
      List.fold_left
        (fun acc (o : S.op) -> match fold o.S.at with Lit t -> min acc t | _ -> acc)
        max_int (ops_of b)
    in
    List.iter
      (fun (g : S.gadget) ->
        if Expand_env.has_prefix Expand_env.fan_prefix g.S.gname && wanted g.S.gname then
          match g.S.gbody with
          | S.Case (sel, arms) ->
              let fanned = List.filter (fun (_, b) -> List.exists copy (ops_of b)) arms in
              let size (_, b) = List.length (ops_of b) in
              let negative (_, b) = List.exists (fun (o : S.op) -> o.S.kind = S.Gate1q "Z") (ops_of b) in
              let longest =
                List.fold_left (fun acc a -> if size a > size acc then a else acc) (List.hd fanned) fanned
              in
              let picks =
                List.sort_uniq compare
                  ([ fst (List.hd fanned); fst longest ]
                  @ match List.find_opt negative fanned with Some (j, _) -> [ j ] | None -> [])
              in
              List.iter
                (fun j ->
                  let b = List.assoc j arms in
                  let arm b' =
                    {
                      file with
                      S.gadgets =
                        List.map
                          (fun (h : S.gadget) ->
                            if h.S.gname = g.S.gname then
                              {
                                h with
                                S.gbody =
                                  S.Case (sel, List.map (fun (i, x) -> if i = j then (i, b') else (i, x)) arms);
                              }
                            else h)
                          file.S.gadgets;
                    }
                  in
                  let what k = Printf.sprintf "%s arm %d: %s" g.S.gname j k in
                  let node k =
                    match (Array.of_list (nodes_of b)).(k) with S.Op o -> o | _ -> assert false
                  in
                  (match last_index_of b copy with
                  | Some k -> try_ (what "unfan CNOT dropped") (arm (at_node k S.Skip b))
                  | None -> ());
                  (match index_of b copy with
                  | Some k ->
                      let o = node k in
                      try_ (what "fan CNOT reversed")
                        (arm (at_node k (S.Op { o with S.sites = List.rev o.S.sites }) b))
                  | None -> ());
                  (match
                     index_of b (fun o ->
                         chunk o && match o.S.sites with a :: _ -> cell a <> Some 0 | _ -> false)
                   with
                  | Some k ->
                      let o = node k in
                      try_ (what "chunk gate before its copy")
                        (arm (at_node k (S.Op { o with S.at = Lit (start b) }) b))
                  | None -> ());
                  (match index_of b chunk with
                  | Some k ->
                      let o = node k in
                      try_ (what "site dropped") (arm (at_node k S.Skip b));
                      let late = match fold o.S.at with Lit t -> Lit (t + 1) | e -> e in
                      try_ (what "site doubled")
                        (arm (at_node k (S.Seq (S.Op o, S.Op { o with S.at = late })) b))
                  | None -> ());
                  match index_of b (fun o -> o.S.kind = S.Gate1q "Z") with
                  | Some k ->
                      let o = node k in
                      try_ (what "sign moved to the workspace")
                        (arm
                           (at_node k
                              (S.Op
                                 {
                                   o with
                                   S.sites =
                                     List.map (fun (st : S.site) -> { st with S.sidx = Var "cw" }) o.S.sites;
                                 })
                              b))
                  | None -> ())
                picks
          | _ -> ())
      file.S.gadgets;
    (* the callers *)
    let callers =
      ("program", file.S.body)
      :: List.filter_map
           (fun (h : S.gadget) ->
             if Expand_env.is_local_helper h.S.gname then None else Some (h.S.gname, h.S.gbody))
           file.S.gadgets
    in
    List.iter
      (fun (name, body) ->
        if wanted name then begin
          let nodes = Array.of_list (nodes_of body) in
          let fan_call = ref None in
          Array.iteri
            (fun k n ->
              match (n, !fan_call) with
              | S.Call (c, [ _; _; _; _ ], _), None when Expand_env.has_prefix Expand_env.fan_prefix c ->
                  fan_call := Some k
              | _ -> ())
            nodes;
          match !fan_call with
          | None -> ()
          | Some k -> (
              let n, args, at = match nodes.(k) with S.Call (n, a, t) -> (n, a, t) | _ -> assert false in
              let sel, cq, db, cw = match args with [ a; b; c; d ] -> (a, b, c, d) | _ -> assert false in
              let what m = Printf.sprintf "%s, call of %s: %s" name n m in
              let mutate k' repl = with_body name (at_node k' repl body) in
              try_
                (what "workspace aliased to the check qubit")
                (mutate k (S.Call (n, [ sel; cq; db; cq ], at)));
              try_ (what "workspace moved one cell")
                (mutate k (S.Call (n, [ sel; cq; db; fold (Add (cw, Lit 1)) ], at)));
              (* the request and release of the workspace narrowed by one cell *)
              let narrow (p : S.prog) =
                match p with
                | S.Op
                    ({ S.kind = (S.RequestAncilla c | S.ReleaseAncilla c) as kind; S.sites = [ st ]; _ } as o)
                  when fold st.S.sidx = fold cw ->
                    let c' = fold (Sub (c, Lit 1)) in
                    S.Op
                      {
                        o with
                        S.kind =
                          (match kind with
                          | S.RequestAncilla _ -> S.RequestAncilla c'
                          | _ -> S.ReleaseAncilla c');
                        S.sites = [ { st with S.shi = Option.map (fun h -> fold (Sub (h, Lit 1))) st.S.shi } ];
                      }
                | p -> p
              in
              let narrowed = ref body in
              Array.iteri
                (fun k' n ->
                  let n' = narrow n in
                  if n' != n then narrowed := at_node k' n' !narrowed)
                nodes;
              try_ (what "workspace request narrowed by one cell") (with_body name !narrowed);
              match
                Array.to_list (Array.mapi (fun k' n -> (k', n)) nodes)
                |> List.find_opt (fun (_, n) ->
                       match n with S.Op { S.kind = S.Gate1q _; _ } -> true | _ -> false)
              with
              | Some (k', S.Op o) ->
                  try_
                    (what "an operation of the caller retargeted onto the workspace")
                    (mutate k'
                       (S.Op
                          {
                            o with
                            S.sites =
                              List.map
                                (fun (st : S.site) ->
                                  { st with S.sreg = S.RAnc; S.sidx = fold (Add (cw, Lit 1)) })
                                o.S.sites;
                          }))
              | _ -> ())
        end)
      callers;
    Printf.printf "fan controls: %d mutants, %d refused, %d accepted\n" !total (!total - !accepted) !accepted;
    exit (if !accepted = 0 && !total > 0 then 0 else 1)
  end;
  if List.mem "--routes" args then begin
    let code = checked.Listing_report.lcode in
    let total = ref 0 and accepted = ref 0 in
    let reasons : (string, int) Hashtbl.t = Hashtbl.create 16 in
    let verdict what kind (r : string option) =
      incr total;
      match r with
      | Some m ->
          let b = Buffer.create 128 in
          String.iter (fun c -> if not (c >= '0' && c <= '9') then Buffer.add_char b c) m;
          let r = Buffer.contents b in
          let r = if String.length r > 100 then String.sub r 0 100 else r in
          let key = kind ^ " -> " ^ r in
          Hashtbl.replace reasons key (1 + Option.value ~default:0 (Hashtbl.find_opt reasons key))
      | None ->
          incr accepted;
          Printf.printf "ACCEPTED: %s: %s\n%!" what kind
    in
    (* a call moved by whole blocks: with K6 dropped, L2b refuses it only when the window leaves
       every block (it may name another block of a held range or family, which only K6 sees) *)
    let no_k6 = List.mem "--no-k6" args in
    let blocks : (string, int * int) Hashtbl.t = Hashtbl.create 4 in
    let block_verdict what kind (r : string option) =
      if r = None then Printf.printf "block move accepted without K6: %s: %s\n%!" what kind;
      let a, t = Option.value ~default:(0, 0) (Hashtbl.find_opt blocks kind) in
      Hashtbl.replace blocks kind ((if r = None then a + 1 else a), t + 1)
    in
    let size name = (Expand_env.helper_code code name).Code.n in
    let where name =
      if Expand_env.is_round_helper name then "round helper"
      else if Expand_env.is_local_helper name then "helper"
      else "authored unit"
    in
    (* the round helpers whose listing body uses the exemption (L2b reads their calls) *)
    let exempt_memo : (string, bool) Hashtbl.t = Hashtbl.create 8 in
    let exempt callee =
      match Hashtbl.find_opt exempt_memo callee with
      | Some r -> r
      | None ->
          let r =
            match List.find_opt (fun (g : S.gadget) -> g.S.gname = callee) file.S.gadgets with
            | Some g -> Round_blocks.uses_exemption ~machine:checked.Listing_report.lmachine ~code file g
            | None -> false
          in
          Hashtbl.replace exempt_memo callee r;
          r
    in
    (* the listing *)
    let listing name body =
      let nodes = Array.of_list (nodes_of body) in
      let all = List.init (Array.length nodes) Fun.id in
      let rl =
        Array.of_list
          (List.filter
             (fun k -> match nodes.(k) with S.Op { S.kind = S.Route; _ } -> true | _ -> false)
             all)
      in
      List.iter
        (fun i ->
          let k = rl.(i) in
          verdict (Printf.sprintf "%s node %d" name k)
            ("listing: route dropped (" ^ where name ^ ")")
            (run (with_body name (at_node k S.Skip body))))
        (spread limit (Array.length rl));
      if Expand_env.is_round_helper name && checked.Listing_report.llocal_rounds then begin
        let gl =
          Array.of_list
            (List.filter
               (fun k -> match nodes.(k) with S.Op { S.kind = S.Gate2q _; _ } -> true | _ -> false)
               all)
        in
        List.iter
          (fun i ->
            let k = gl.(i) in
            match nodes.(k) with
            | S.Op o ->
                let block (s : S.site) = Listing_walk.lit_diff s.S.sidx (Var "dbase") <> None in
                let out_block =
                  List.map
                    (fun (s : S.site) ->
                      if block s then { s with S.sidx = fold (Add (Var "dbase", Lit (size name))) } else s)
                    o.S.sites
                in
                let out_anc =
                  List.map
                    (fun (s : S.site) ->
                      if block s then s else { s with S.sidx = fold (Add (s.S.sidx, Lit 1000000)) })
                    o.S.sites
                in
                (* a site list the move leaves as it was is no mutant *)
                let plant kind sites =
                  if sites <> o.S.sites then
                    verdict (Printf.sprintf "%s node %d" name k) kind
                      (run (with_body name (at_node k (S.Op { o with S.sites }) body)))
                in
                plant "listing: round gate's block operand moved out of the patch" out_block;
                plant "listing: round gate's ancilla operand moved to an unrequested ancilla" out_anc
            | _ -> ())
          (spread limit (Array.length gl))
      end;
      (* a call of a round helper that uses the exemption whose block argument does not name one
         block; a call inside a loop of no trip never runs and is skipped *)
      if checked.Listing_report.llocal_rounds then begin
        let scopes = scopes_of body in
        let runs k =
          not
            (List.exists
               (fun (_, lo, hi, _) ->
                 match Listing_walk.lit_diff hi lo with Some d -> d <= 0 | None -> false)
               scopes.(k))
        in
        let cl =
          Array.of_list
            (List.filter
               (fun k ->
                 match nodes.(k) with S.Call (callee, _ :: _, _) -> exempt callee && runs k | _ -> false)
               all)
        in
        (* the ancilla ranges the unit requests or releases, and the program's data families:
           (start, count) *)
        let ranges =
          List.filter_map
            (fun k ->
              match nodes.(k) with
              | S.Op { S.kind = S.RequestAncilla c | S.ReleaseAncilla c; S.sites = s :: _; _ }
                when s.S.sreg = S.RAnc || s.S.sreg = S.RAncPatch ->
                  Some (fold s.S.sidx, fold c)
              | _ -> None)
            all
        in
        let families =
          let offset = ref (Lit 0) in
          List.filter_map
            (function
              | Qec_ast.FFam (ty, count, nm) when nm <> "LogicalAncilla" -> (
                  match
                    List.find_opt
                      (fun (c : Code.block) -> c.Code.name = ty)
                      checked.Listing_report.lqec.Qec_ast.codes
                  with
                  | Some c ->
                      let base = !offset in
                      offset := fold (Add (base, Mul (count, Lit c.Code.n)));
                      Some (base, fold (Mul (count, Lit c.Code.n)))
                  | None -> None)
              | _ -> None)
            checked.Listing_report.lqec.Qec_ast.prog_formals
        in
        List.iter
          (fun i ->
            let k = cl.(i) in
            match nodes.(k) with
            | S.Call (callee, b :: rest, at) ->
                let n = size callee in
                let b = fold b in
                let port =
                  match Expand_env.round_helper_info callee with
                  | Some h -> h.Expand_env.hport
                  | None -> false
                in
                let starts = if port then ranges else families in
                (* onto the residue of another range of the unit (a window over two blocks) *)
                let residues =
                  List.sort_uniq compare
                    (List.filter_map
                       (fun (r, _) ->
                         match Listing_walk.lit_diff r b with
                         | Some d when ((d mod n) + n) mod n <> 0 -> Some (((d mod n) + n) mod n)
                         | _ -> None)
                       starts)
                in
                (* just past the end of the range that holds the window: aligned, another block or
                 none (L2b refuses it unless it is a block of another held range or family) *)
                let past =
                  List.sort_uniq compare
                    (List.filter_map
                       (fun (r, c) ->
                         match (Listing_walk.lit_diff b r, Listing_walk.lit_diff (Add (r, c)) b) with
                         | Some d, Some e when d >= 0 && e >= n -> Some (fold (Add (r, c)))
                         | _ -> None)
                       starts)
                in
                List.iter
                  (fun (strict, kind, b') ->
                    if b' <> b then begin
                      let r = run (with_body name (at_node k (S.Call (callee, b' :: rest, at)) body)) in
                      if strict || not no_k6 then
                        verdict (Printf.sprintf "%s node %d" name k)
                          ("listing: round call's block argument " ^ kind)
                          r
                      else block_verdict (Printf.sprintf "%s node %d" name k) kind r
                    end)
                  ([
                     (true, "shifted by +1", fold (Add (b, Lit 1)));
                     (true, "shifted by +n/2", fold (Add (b, Lit (n / 2))));
                     (true, "shifted by -1", fold (Sub (b, Lit 1)));
                     (false, "shifted by +n", fold (Add (b, Lit n)));
                   ]
                  @ List.map
                      (fun d -> (true, "shifted onto another range's residue", fold (Add (b, Lit d))))
                      residues
                  @ List.map (fun b' -> (false, "set just past the end of its range or family", b')) past);
                (* structural faults of a logical-ancilla round call on a block the unit requests
                 as a patch (the request: one tagged site, in a scope around the call) *)
                if port then begin
                  let reset = checked.Listing_report.lmachine.Sysc_machine.reset_ns in
                  let around j =
                    let a = scopes.(j) and c = scopes.(k) in
                    let la = List.length a and lc = List.length c in
                    la <= lc && List.filteri (fun i _ -> i >= lc - la) c = a
                  in
                  let holder =
                    List.find_opt
                      (fun j ->
                        match nodes.(j) with
                        | S.Op
                            { S.kind = S.RequestAncilla c; S.sites = [ ({ S.spauli = Some _; _ } as s) ]; _ }
                          -> (
                            around j
                            &&
                            match
                              ( Listing_walk.lit_diff b s.S.sidx,
                                Listing_walk.lit_diff (Add (s.S.sidx, c)) (Add (b, Lit n)) )
                            with
                            | Some d, Some e -> d >= 0 && e >= 0
                            | _ -> false)
                        | _ -> false)
                      all
                  in
                  (match holder with
                  | Some j -> (
                      match nodes.(j) with
                      | S.Op ({ S.kind = S.RequestAncilla c; S.sites = [ s ]; _ } as o) ->
                          let at' = fold (Add (o.S.at, Lit reset)) in
                          let plain = { s with S.spauli = None } in
                          (* fresh nodes: nothing shared with the listing *)
                          let fresh () =
                            S.Op (unshared (S.mk ~at:at' ~sites:[ plain ] (S.ReleaseAncilla c)))
                          in
                          (* the block's own release (else the request's record), at the new time *)
                          let shared =
                            match
                              List.find_map
                                (fun i ->
                                  match nodes.(i) with
                                  | S.Op ({ S.kind = S.ReleaseAncilla c'; S.sites = [ s' ]; _ } as r)
                                    when Listing_walk.lit_diff s'.S.sidx s.S.sidx = Some 0
                                         && Listing_walk.lit_diff c' c = Some 0 ->
                                      Some r
                                  | _ -> None)
                                all
                            with
                            | Some r -> S.Op { r with S.at = at' }
                            | None -> S.Op { o with S.kind = S.ReleaseAncilla c; S.at = at' }
                          in
                          let plant kind extra =
                            verdict
                              (Printf.sprintf "%s node %d (block requested at node %d)" name k j)
                              ("listing: " ^ kind)
                              (run (with_body name (at_node j (S.Seq (nodes.(j), extra)) body)))
                          in
                          plant "an extra release of the block after its request" (fresh ());
                          plant
                            "an extra release of the block after its request, sharing the nodes of its own \
                             release"
                            shared;
                          plant "an extra release of the block after its request, in a loop of one trip"
                            (S.ForRange ("rv_mut_once", Lit 0, Lit 1, Lit 0, fresh ()));
                          plant
                            "an extra release of the block after its request, in a dispatch arm that always \
                             runs"
                            (S.Case (Lit 0, [ (0, fresh ()) ]));
                          (* the call's own loop (the request outside it, two trips or more): a
                             release after each call, so a later trip runs after an earlier one's release *)
                          (match scopes.(k) with
                          | (_, lo, hi, _) :: _
                            when List.length scopes.(k) > List.length scopes.(j)
                                 && match Listing_walk.lit_diff hi lo with Some d -> d >= 2 | None -> false ->
                              let span =
                                match
                                  List.find_opt (fun (g : S.gadget) -> g.S.gname = callee) file.S.gadgets
                                with
                                | Some g -> g.S.gspan
                                | None -> Lit 0
                              in
                              let late =
                                S.Op
                                  (unshared
                                     (S.mk ~at:(fold (Add (at, span))) ~sites:[ plain ] (S.ReleaseAncilla c)))
                              in
                              verdict (Printf.sprintf "%s node %d" name k)
                                "listing: a release of the block after the call inside the call's loop (an \
                                 earlier trip's release)"
                                (run (with_body name (at_node k (S.Seq (nodes.(k), late)) body)))
                          | _ -> ());
                          verdict
                            (Printf.sprintf "%s node %d (block requested at node %d)" name k j)
                            "listing: the block's request without its patch tag (a held range that is not a \
                             declared block)"
                            (run (with_body name (at_node j (S.Op { o with S.sites = [ plain ] }) body)))
                      | _ -> ())
                  | None -> ());
                  (* onto a range the unit requests without the tag, of at least n ancillas *)
                  match
                    List.find_map
                      (fun j ->
                        match nodes.(j) with
                        | S.Op { S.kind = S.RequestAncilla c; S.sites = [ ({ S.spauli = None; _ } as s) ]; _ }
                          -> (
                            match fold c with
                            | Lit m when m >= n && fold s.S.sidx <> b -> Some (fold s.S.sidx)
                            | _ -> None)
                        | _ -> None)
                      all
                  with
                  | Some b' ->
                      verdict (Printf.sprintf "%s node %d" name k)
                        "listing: round call moved onto a requested range that is not a declared block"
                        (run (with_body name (at_node k (S.Call (callee, b' :: rest, at)) body)))
                  | None -> ()
                end
            | _ -> ())
          (spread limit (Array.length cl))
      end
    in
    List.iter (fun (g : S.gadget) -> if wanted g.S.gname then listing g.S.gname g.S.gbody) file.S.gadgets;
    if wanted "program" then listing "program" file.S.body;
    (* C4 on the VSC *)
    (* the compile's own rule: none for a round helper that keeps its routes *)
    let c4 (u : Sysc_ir.unit_) =
      let local_rounds =
        if checked.Listing_report.llocal_rounds then Expand_checks.c4_local_rounds code u.Sysc_ir.uname
        else None
      in
      try
        Sysc_check.syscalls ?local_rounds u;
        None
      with Sysc_check.Violation m -> Some m
    in
    List.iter
      (fun (u : Sysc_ir.unit_) ->
        let name = u.Sysc_ir.uname in
        if wanted name then begin
          (match c4 u with
          | Some m ->
              Printf.printf "C4 refuses the clean VSC of %s: %s\n" name m;
              exit 1
          | None -> ());
          let ops = ref [] in
          ignore
            (ir_map_ops
               (fun k o ->
                 ops := (k, o) :: !ops;
                 Sysc_ir.Op o)
               u.Sysc_ir.ubody);
          let ops = List.rev !ops in
          let pick p = Array.of_list (List.filter (fun (_, o) -> p o) ops) in
          let replace k f =
            {
              u with
              Sysc_ir.ubody = ir_map_ops (fun j o -> if j = k then f o else Sysc_ir.Op o) u.Sysc_ir.ubody;
            }
          in
          let routes = pick (function Sysc_ir.Route _ -> true | _ -> false) in
          List.iter
            (fun i ->
              let k, _ = routes.(i) in
              verdict
                (Printf.sprintf "%s VSC op %d" name k)
                ("C4: route dropped (" ^ where name ^ ")")
                (c4 (replace k (fun _ -> Sysc_ir.Skip))))
            (spread limit (Array.length routes));
          if Expand_env.is_round_helper name && checked.Listing_report.llocal_rounds then begin
            let gates = pick (function Sysc_ir.G2 _ -> true | _ -> false) in
            let n = size name in
            let move f = function
              | Sysc_ir.QD e -> Sysc_ir.QD (f e)
              | Sysc_ir.QP e -> Sysc_ir.QP (f e)
              | q -> q
            in
            let mutate k f =
              c4
                (replace k (function
                  | Sysc_ir.G2 (g, a, b) -> Sysc_ir.Op (Sysc_ir.G2 (g, move f a, move f b))
                  | o -> Sysc_ir.Op o))
            in
            List.iter
              (fun i ->
                let k, _ = gates.(i) in
                verdict
                  (Printf.sprintf "%s VSC op %d" name k)
                  "C4: round gate's block operand moved out of the patch"
                  (mutate k (fun _ -> fold (Add (Var "dbase", Lit n))));
                verdict
                  (Printf.sprintf "%s VSC op %d" name k)
                  "C4: round gate's block operand moved to another block"
                  (mutate k (fun e -> fold (Add (e, Var "rv_otherBlock")))))
              (spread limit (Array.length gates))
          end
        end)
      !vsc_kept;
    Printf.printf "route controls: %d mutants, %d refused, %d accepted%s\n" !total (!total - !accepted)
      !accepted
      (if !vsc_kept = [] then " (no VSC: the C4 controls need a compile, not --dump)" else "");
    List.iter
      (fun (r, n) -> Printf.printf "  %4d  %s\n" n r)
      (List.sort compare (Hashtbl.fold (fun r n acc -> (r, n) :: acc) reasons []));
    Hashtbl.iter
      (fun kind (a, t) ->
        Printf.printf "block moves without K6 (not counted above): %s: %d, %d refused, %d accepted\n" kind t
          (t - a) a)
      blocks;
    exit (if !accepted = 0 then 0 else 1)
  end;
  if List.mem "--spans" args then begin
    let dur = Option.get !Scope_order.c6_durations in
    (* the open obligations, and the scopes not compared (a fault there escapes the check) *)
    let spans_run gs names =
      let r = { Presence_bounds.span_proved = 0; span_not_compared = 0; span_open = [] } in
      Declared_spans.c6_spans ~dur ~only:names ~program:file.S.body r gs;
      r
    in
    let base_nc = Hashtbl.create 16 in
    let spans_open gs names =
      let r = spans_run gs names in
      let key = String.concat "," names in
      let nc =
        match Hashtbl.find_opt base_nc key with
        | Some n -> n
        | None ->
            let n = (spans_run file.S.gadgets names).Presence_bounds.span_not_compared in
            Hashtbl.replace base_nc key n;
            n
      in
      if r.Presence_bounds.span_not_compared > nc then "a scope not compared" :: r.Presence_bounds.span_open
      else r.Presence_bounds.span_open
    in
    let names = List.filter wanted (List.map (fun (g : S.gadget) -> g.S.gname) file.S.gadgets) in
    (match spans_open file.S.gadgets names with
    | [] -> Printf.printf "clean listing: every span proved\n"
    | m :: _ ->
        Printf.printf "the clean listing has open spans (%s); controls skipped\n" m;
        exit 1);
    let total = ref 0 and accepted = ref 0 in
    List.iter
      (fun (g : S.gadget) ->
        if wanted g.S.gname then begin
          let nodes = Array.of_list (nodes_of g.S.gbody) in
          let recursive n =
            match List.find_opt (fun (h : S.gadget) -> h.S.gname = n) file.S.gadgets with
            | Some h ->
                h.S.gformals <> []
                && List.nth h.S.gformals (List.length h.S.gformals - 1) = Declared_spans.span_formal
            | None -> false
          in
          let faults =
            List.concat
              (List.mapi
                 (fun k node ->
                   match node with
                   | S.Op o ->
                       [
                         ( "operation delayed by the span",
                           k,
                           S.Op { o with S.at = fold (Add (o.S.at, g.S.gspan)) } );
                       ]
                   | S.Call (n, args, at) ->
                       [ ("call delayed by the span", k, S.Call (n, args, fold (Add (at, g.S.gspan)))) ]
                       @
                       if recursive n then
                         let last = List.length args - 1 in
                         [
                           ( "recursive call passes its span + 1",
                             k,
                             S.Call
                               ( n,
                                 List.mapi (fun i a -> if i = last then fold (Add (a, Lit 1)) else a) args,
                                 at ) );
                         ]
                       else []
                   | _ -> [])
                 (Array.to_list nodes))
          in
          let kinds = List.sort_uniq compare (List.map (fun (w, _, _) -> w) faults) in
          List.iter
            (fun kind ->
              let l = Array.of_list (List.filter (fun (w, _, _) -> w = kind) faults) in
              let n = Array.length l in
              let count = min limit n in
              List.iter
                (fun i ->
                  let _, k, repl = l.(i) in
                  let gs =
                    List.map
                      (fun (h : S.gadget) ->
                        if h.S.gname = g.S.gname then { h with S.gbody = at_node k repl h.S.gbody } else h)
                      file.S.gadgets
                  in
                  incr total;
                  if spans_open gs [ g.S.gname ] = [] then begin
                    incr accepted;
                    Printf.printf "ACCEPTED: %s, node %d: %s\n%!" g.S.gname k kind
                  end)
                (List.sort_uniq compare
                   (List.init count (fun i -> if count = 1 then 0 else i * (n - 1) / (count - 1)))))
            kinds
        end)
      file.S.gadgets;
    Printf.printf "span controls: %d mutants, %d refused, %d accepted\n" !total (!total - !accepted) !accepted;
    exit (if !accepted = 0 then 0 else 1)
  end;
  List.iter
    (fun (g : S.gadget) ->
      if wanted g.S.gname then begin
        unit_ g.S.gname g.S.gbody;
        Printf.printf "%s: %d mutants so far, %d accepted\n%!" g.S.gname !total !accepted
      end)
    file.S.gadgets;
  if wanted "program" then unit_ "program" file.S.body;
  Printf.printf "%d mutants, %d refused, %d accepted\n" !total (!total - !accepted) !accepted;
  List.iter
    (fun (r, n) -> Printf.printf "  %4d  %s\n" n r)
    (List.sort compare (Hashtbl.fold (fun r n acc -> (r, n) :: acc) reasons []));
  if gaps then begin
    Printf.printf "outside the listing checks so far: %d faults planted, %d accepted\n" !gap_total
      !gap_accepted;
    List.iter
      (fun (k, (a, t)) -> Printf.printf "  %4d of %4d accepted  %s\n" a t k)
      (List.sort compare (Hashtbl.fold (fun k v acc -> (k, v) :: acc) gap_kinds []))
  end;
  exit (if !accepted = 0 then 0 else 1)
