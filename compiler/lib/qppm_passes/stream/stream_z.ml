(* The streaming pass (`--opt stream-z`), a .qppm -> .qppm rewrite before the lowering
   (docs/design/YOKED_COLD_STORAGE_PROPOSAL.md §3 P4 and §5).

   What it does.  A logical qubit c in a cold family is read only as a Z-type control or factor
   by a run of leaves, or by a gadget call, that also touches hot wires.  It is rewritten to

       split_z c -> h ;  the read with Z_c replaced by Z_h ;  erase_z_branch c <- h

   where h is a wire of the cold family's scratch range.  The cold qubit is then touched by two
   joint measurements, never by the read's own operations, and the read executes on the hot scratch
   copy.  The two compositions are `Ppm_transfer.split_z_at` and `erase_z_branch_at`: only existing
   PPM statements, no new language constructor.

   Which wires.  A layout line may end with `stream-to=T` (`Code_layout.streams`), repeated for
   several hot families: its family is cold storage, and each T names a scratch range: a family
   (`stream-to=Scr`: all its wires), or a range of wires of one family (`stream-to=Hot2[LO, HI)`,
   endpoints expressions over the program's parameters).  A call is streamed through the range in
   the family of its hot wires; a window of leaves through the first range.  Nothing else marks a family cold, so the pass is general in the codes:
   a phased yoked code, a Steane memory beside a surface processor, anything the layout can place.
   Without the attribute the pass has nothing to stream and says so.  The scratch range must be
   untouched by the source (`scratch_untouched`: every data access of the program, its calls
   expanded through the callees' own accesses, is provably outside it).

   Two kinds of read.

   1. A window of leaves.  Within one statement sequence (a loop body, a branch, a conditional
      body, a body), never across control flow, a window is a maximal run of consecutive leaves
        - each a measurement (`MeasP`, `Meas`), a frame (`FrameP`), a rotation (`PpmRot`), a magic
          preparation (`PrepMagic`) or a `when` of such leaves,
        - touching every cold wire only as Z, and exactly one cold wire expression c in the run,
        - with at least one leaf touching a non-cold family,
      trimmed to start and end at a leaf that touches c.  The leaves between split and erase use
      the scratch wire slo, the first wire of the scratch range.

   2. A call `g(args) @ id()` whose data wires straddle a cold family and one hot family, where
      every cold wire is used only as Z, from one access pattern (one wire expression, at most one
      loop binder, strictly increasing in it), and every access of the callee is `base + offset`
      for exactly one of g's base formals: a formal that occurs in g's body only as the additive
      base of data wires, directly or as the argument of a nested call's base formal.  The call
      becomes
          for each cold wire c of the pattern:  split_z c -> c - c0 + slo
          g(args') @ shift(F.lo)
          for each cold wire c of the pattern:  erase_z_branch c <- c - c0 + slo
      with F the hot family, c0 the pattern's first wire, args' = args with every base formal b
      replaced by b - F.lo, and the cold base formal by (b + slo) - (c0 + F.lo).  The shifted call
      places the callee in one family, which the layout needs (`Data_footprint`: an unshifted call
      keeps absolute wires, and a callee whose wires depend on its formals cannot be placed).  The
      scratch range lies in F, so every wire of the shifted call lies in F.  Several accesses to
      different cold patterns, an X or Y read, a write (any non-Z factor, a circuit gate), a base
      formal that also occurs elsewhere (a loop bound, a record index), or a hot wire that depends
      on the cold base formal keep the call as it is: the layout then refuses it, as before.

   Why it is sound (FormalRV/Compile/Passes/StreamZ.lean, `stream_sound`, `stream_sound_call`).
   After `split_z` the state is supported on Z_c Z_h = +1, where Z_c and Z_h are the same
   operator; every leaf of the read commutes with Z_c Z_h, so it acts the same through either
   wire; `erase_z_branch` measures X_h, fixes the phase with Z_c Z_h, and leaves h in |+>.  The
   scratch wire must be untouched by the source otherwise, and the fresh records are read by
   nothing but the pair.  The relocation of a call moves no wire except the cold ones, because
   every wire of the callee is `base + offset` in one base formal (the truncated subtractions are
   carried as `requires` facts when the compiler cannot prove them).

   Records.  Each cold wire takes three fresh `c` slots, two for `split_z`, one for
   `erase_z_branch`.  Records of the program are one global register (`Instrument.eval`), so a
   gadget body takes slots from the same register as the program body: above the program
   header's count, which grows.  Inside loops the slot is `base + 3 * trip`, with trip the
   row-major index of the enclosing loops' binders (and the pattern's), whose bounds must mention
   no enclosing binder.  A read in a loop whose binder ends in `__par` is kept: its trips are
   scheduled in parallel and would share the scratch wire.

   The log.  `report.log` has one line per candidate, rewritten or kept, with the reason; the
   driver prints it on stderr.  Nothing is written into an artifact.  A fact the compiler cannot
   prove (the scratch range fits, a base is at least F.lo) is carried through
   `Code_layout.carry` as a `requires` conjunct of the program or the gadget, listed in
   `report.obligations`. *)

open Gexpr
open Qppm_ast
open Stream_accesses
open Stream_windows
open Stream_moves

(* The scan. *)

(* [scan ~mode st home where loops body] returns the body with its reads rewritten when [mode] is
   [None]; with [Some reason] every candidate is reported and kept, for that reason. *)
let rec scan ~mode st ~home where loops (body : ast) : ast =
  match body with
  | App _ | Nop -> sequence ~mode st ~home where loops body
  | ForRange (v, lo, hi, b) ->
      let b' = scan ~mode st ~home where ({ v; lo; hi; par = Qppm_parse.ends_with "__par" v } :: loops) b in
      if b' == b then body else ForRange (v, lo, hi, b')
  | ForRangeDown (v, hi, b) ->
      let b' =
        scan ~mode st ~home where ({ v; lo = Lit 0; hi; par = Qppm_parse.ends_with "__par" v } :: loops) b
      in
      if b' == b then body else ForRangeDown (v, hi, b')
  | ForRangeH _ ->
      note st "%s%s: a headfirst loop is not scanned" where (pp_loops loops);
      body
  | Ite (p, x, y) ->
      let x' = scan ~mode st ~home where loops x and y' = scan ~mode st ~home where loops y in
      if x' == x && y' == y then body else Ite (p, x', y')
  | Embed _ ->
      note st "%s%s: an embedding is not scanned: its wires are relative" where (pp_loops loops);
      body
  | _ -> sequence ~mode st ~home where loops body

and sequence ~mode st ~home where loops body : ast =
  let stmts = Array.of_list (flatten body) in
  (* general-basis moves first: a cold wire used in arbitrary bases by a span of this sequence *)
  let moved = ref false in
  let stmts =
    let rec go a k =
      if k = 0 then a
      else
        let a', progressed = move_sequence ~mode st ~home where loops a in
        if progressed then (
          moved := true;
          go a' (k - 1))
        else a
    in
    go stmts 20
  in
  let out = ref [] and changed = ref !moved in
  let emit p = out := p :: !out in
  (* the open run: its first and last cold-touching leaf, its cold wire, whether a hot leaf is in it *)
  let run = ref None in
  (* the neutral leaves after the run's last cold-touching leaf: they join the run if another
     cold-touching leaf follows, else they come after it *)
  let pending = ref [] and pending_hot = ref false in
  let flush () =
    List.iter emit (List.rev !pending);
    pending := [];
    pending_hot := false
  in
  let close () =
    (match !run with
    | None -> ()
    | Some (first, last, (fam, cold), hot) -> (
        let leaves = last - first + 1 in
        let what =
          Printf.sprintf "%s%s: cold %s wire %s, %d leaves" where (pp_loops loops) fam (pp cold) leaves
        in
        let keep why =
          st.report.kept <- st.report.kept + 1;
          note st "candidate %s: kept: %s" what why;
          for i = first to last do
            emit stmts.(i)
          done
        in
        (* A cold wire that depends on a formal of the gadget is its calls' matter, as in
            call_window: the call that streams it is relocated into the hot family, which would
            move this window's cold wire into the scratch range. *)
        let of_formal =
          match home with
          | Some h -> (
              match Hashtbl.find_opt st.sm.table h with
              | Some (g : gadget) -> List.exists (fun p -> mentions p cold) g.gparams
              | None -> false)
          | None -> false
        in
        if of_formal then begin
          note st "%s: not a candidate: the cold wire depends on a formal of the gadget; its calls stream it"
            what;
          for i = first to last do
            emit stmts.(i)
          done
        end
        else if not hot then keep "no hot operand in the run"
        else
          match (mode, loop_problem loops) with
          | Some why, _ -> keep why
          | None, Some why -> keep why
          | None, None ->
              let sc = List.hd (List.assoc fam st.scratch) in
              check_scratch st ~home sc;
              let scratch = fold sc.slo in
              let count, trip = trips loops in
              let base = idx (Add (st.next, Mul (Lit 3, trip))) in
              let window = seq_all (Array.to_list (Array.sub stmts first leaves)) in
              emit (Ppm_transfer.split_z_at ~source:cold ~destination:scratch ~record:base);
              emit (reroute ~cold ~scratch window);
              emit
                (Ppm_transfer.erase_z_branch_at ~source:cold ~destination:scratch
                   ~record:(idx (Add (base, Lit 2))));
              let added = idx (Mul (Lit 3, count)) in
              st.next <- idx (Add (st.next, added));
              st.added <- idx (Add (st.added, added));
              st.report.rewritten <- st.report.rewritten + 1;
              st.report.records <- st.report.records @ [ added ];
              changed := true;
              note st "candidate %s: rewritten: scratch wire %s, records c[%s .. +3)%s" what (pp scratch)
                (pp base)
                (if loops = [] then "" else " per trip")));
    run := None;
    flush ()
  in
  Array.iteri
    (fun i s ->
      if List.memq s st.generated then begin
        close ();
        emit s
      end
      else if not (pure s) then begin
        close ();
        let s' =
          match s with
          | ForRange _ | ForRangeDown _ | ForRangeH _ | Ite _ | Embed _ ->
              [ scan ~mode st ~home where loops s ]
          | Cond (c, b) ->
              let b' = scan ~mode st ~home where loops b in
              [ (if b' == b then s else Cond (c, b')) ]
          | Call (h, args, MapId) -> (
              match Hashtbl.find_opt st.sm.table h with
              | Some g when List.length g.gparams = List.length args -> (
                  match call_window st ~home ~mode where loops g args with
                  | Not_a_candidate -> [ s ]
                  | Kept line ->
                      st.report.kept <- st.report.kept + 1;
                      note st "%s" line;
                      [ s ]
                  | Rewritten (stmts, line) ->
                      st.report.rewritten <- st.report.rewritten + 1;
                      st.report.calls <- st.report.calls + 1;
                      note st "%s" line;
                      stmts)
              | _ -> [ s ])
          | _ -> [ s ]
        in
        (match s' with [ x ] when x == s -> () | _ -> changed := true);
        List.iter emit s'
      end
      else begin
        let t = touch st loops s in
        if t.cold = [] then begin
          match (!run, t.unplaced) with
          | _, Some _ ->
              close ();
              emit s (* a wire the layout cannot place: not a candidate *)
          | Some _, None ->
              pending := s :: !pending;
              if t.hot then pending_hot := true
          | None, None -> emit s
        end
        else begin
          let bad =
            match (t.cold, t.cold_not_z, t.unplaced) with
            | [ _ ], false, None -> None
            | _, true, _ -> Some "a cold wire is read as X or Y, not only as Z"
            | _ :: _ :: _, _, _ -> Some "the leaf reads two cold wires"
            | _, _, Some m -> Some ("a wire is not placed in one family: " ^ m)
            | _ -> Some "unclassified"
          in
          match bad with
          | Some why ->
              close ();
              st.report.kept <- st.report.kept + 1;
              note st "candidate %s%s: cold wire %s: kept: %s" where (pp_loops loops)
                (String.concat ", " (List.map (fun (_, w) -> pp w) t.cold))
                why;
              emit s
          | None -> (
              let key = List.hd t.cold in
              match !run with
              | Some (first, _, k, hot) when k = key ->
                  pending := [];
                  (* inside the window now: it is sliced from [stmts] *)
                  run := Some (first, i, k, hot || !pending_hot || t.hot);
                  pending_hot := false
              | Some _ ->
                  close ();
                  run := Some (i, i, key, t.hot)
              | None -> run := Some (i, i, key, t.hot))
        end
      end)
    stmts;
  close ();
  if not !changed then body else seq_all (List.rev !out)

(* The scratch range must be untouched by the source. *)

(* Disjointness of a wire term from a scratch range: the term lies wholly below or above it. *)
let disjoint (s : scratch) (t : Code_layout.term) =
  (try Code_layout.discharge t.Code_layout.eqs (Add (t.thi, Lit 1)) s.slo with _ -> false)
  || try Code_layout.le_facts s.shi t.tlo with _ -> false

(* Whether the program may touch scratch range [s]: a data access, the calls of the program
   expanded through the callees' own accesses, that the layout cannot show disjoint from it. *)
let scratch_untouched sm (file : qppm_file) (s : scratch) : (unit, string) result =
  Code_layout.with_facts (Code_layout.facts_of_unit None) @@ fun () ->
  match file.prog_body with
  | None -> Ok ()
  | Some body -> (
      let out = ref [] in
      match collect sm [] (Lit 0) [] body out with
      | exception Unsummarizable m -> Error ("an access cannot be summarised: " ^ m)
      | () -> (
          (* many accesses repeat (a gadget called from several sites): decide each once *)
          let seen = Hashtbl.create 1024 in
          match
            List.find_map
              (fun (a : access) ->
                let key = (a.wire, a.binders) in
                match Hashtbl.find_opt seen key with
                | Some r -> r
                | None ->
                    let r =
                      (* a loop bound with a conditional is replaced by an upper bound: the range of the
                wire only grows, so a disjointness proved for it holds for the loop *)
                      let binders =
                        List.map
                          (fun (v, lo, hi) ->
                            ( v,
                              (if has_cond lo then Lit 0 else lo),
                              if has_cond hi then fold (upper hi) else hi ))
                          a.binders
                      in
                      (* path-sensitive: the binders kept as variables under their trip facts, a conditional
                split into its branches (`Code_layout.outside_by_facts`) *)
                      let by_facts () =
                        Code_layout.outside_by_facts ~binders:a.binders a.wire ~lo:s.slo ~hi:s.shi
                      in
                      if has_cond a.wire then
                        if try by_facts () with _ -> false then None
                        else Some (Printf.sprintf "the wire %s has a conditional" (pp a.wire))
                      else
                        match Code_layout.term_of ~binders a.wire with
                        | Some t when disjoint s t -> None
                        | Some t ->
                            if try by_facts () with _ -> false then None
                            else
                              Some
                                (Printf.sprintf "the wires %s may lie in the scratch range"
                                   (Code_layout.pp_term t))
                        | None ->
                            if try by_facts () with _ -> false then None
                            else
                              Some
                                (Printf.sprintf "the wire %s has no bound over its loop binders" (pp a.wire))
                    in
                    Hashtbl.add seen key r;
                    r)
              !out
          with
          | None -> Ok ()
          | Some why -> Error why))

(* The pass. *)

let empty_report () = { rewritten = 0; calls = 0; kept = 0; records = []; obligations = []; log = [] }

(* The gadgets a nonzero shift or an embedding places. *)
let shifted_targets (file : qppm_file) : string list =
  let out = ref [] in
  let rec walk shifted = function
    | App (a, b) ->
        walk shifted a;
        walk shifted b
    | ForRange (_, _, _, b) | ForRangeH (_, _, _, b) | ForRangeDown (_, _, b) | Cond (_, b) -> walk shifted b
    | Ite (_, a, b) ->
        walk shifted a;
        walk shifted b
    | Embed (e, b) -> walk (shifted || fold e <> Lit 0) b
    | Call (g, _, m) ->
        let by_map = match m with MapId -> false | MapShift e -> fold e <> Lit 0 in
        if (shifted || by_map) && not (List.mem g !out) then out := g :: !out
    | _ -> ()
  in
  List.iter (fun g -> walk false g.gbody) file.gadgets;
  Option.iter (walk false) file.prog_body;
  !out

(* `stream-to=` T: a family name, or `FAM[LO, HI)`. *)
let parse_target fs target =
  let target = String.trim target in
  let family name =
    match List.find_opt (fun f -> f.Code_layout.name = name) fs with
    | Some f -> f
    | None -> fail "the layout has no family `%s`" name
  in
  match String.index_opt target '[' with
  | None ->
      let f = family target in
      (f, f.Code_layout.lo, f.Code_layout.hi)
  | Some i -> (
      let f = family (String.trim (String.sub target 0 i)) in
      let span = String.sub target (i + 1) (String.length target - i - 1) in
      if not (Qppm_parse.ends_with ")" span) then fail "expected stream-to=FAM[LO, HI): `%s`" target;
      match Code_layout.split_endpoints (String.sub span 0 (String.length span - 1)) with
      | Some (a, b) -> (f, Code_layout.endpoint a, Code_layout.endpoint b)
      | None -> fail "expected two endpoints in `%s`" target)

(** [apply ?bindings ~layout ~streams file]: [layout] is the parsed layout, [streams] the `stream-to=`
    attributes of its text (`Code_layout.streams`), [bindings] the `--specialize` scalars the scratch
    endpoints follow. Returns the rewritten file and the report. A layout error (a named family that does not
    exist, a family streaming to itself) is a failure; a scratch range the source may touch, or a missing
    record count, keeps every candidate and says why. *)
let apply ?(bindings = []) ~(layout : Code_layout.t option) ~(streams : (string * string) list)
    (file : qppm_file) : qppm_file * report =
  let report = empty_report () in
  let say fmt = Printf.ksprintf (fun s -> report.log <- s :: report.log) fmt in
  let finish file =
    (file, { report with log = List.rev report.log; obligations = List.rev report.obligations })
  in
  match layout with
  | None ->
      say "no layout: nothing to stream";
      finish file
  | Some fs when streams = [] ->
      ignore fs;
      say "no family declares `stream-to=`: nothing to stream";
      finish file
  | Some fs ->
      let family name =
        match List.find_opt (fun f -> f.Code_layout.name = name) fs with
        | Some f -> f
        | None -> fail "the layout has no family `%s`" name
      in
      let scratch_pairs =
        List.map
          (fun (cold, target) ->
            let c = family cold in
            let sfam, slo, shi = parse_target fs target in
            if c.Code_layout.name = sfam.Code_layout.name then fail "family `%s` streams to itself" cold;
            if List.mem_assoc sfam.name streams then
              fail "scratch family `%s` is itself cold (stream-to=%s)" sfam.name
                (List.assoc sfam.name streams);
            (* the scratch endpoints follow `--specialize` like the layout's *)
            let env = List.map (fun (n, v) -> (n, Lit v)) bindings in
            let bound e = if env = [] then fold e else fold (subst_idx env e) in
            (cold, { sfam; slo = bound slo; shi = bound shi; checked = false }))
          streams
      in
      let scratch =
        List.fold_left
          (fun acc (cold, sc) ->
            match List.assoc_opt cold acc with
            | Some l -> (cold, l @ [ sc ]) :: List.remove_assoc cold acc
            | None -> acc @ [ (cold, [ sc ]) ])
          [] scratch_pairs
      in
      let sm = sums_of file.gadgets in
      Site_facts.compute fs file;
      let untouched = List.map (fun (cold, s) -> (cold, scratch_untouched sm file s)) scratch_pairs in
      (match List.find_opt (fun (_, r) -> Result.is_error r) untouched with
      | Some (cold, Error why) ->
          say "a scratch range of cold family %s may be touched by the source (%s): every candidate is kept"
            cold why
      | _ -> ());
      let usable = List.for_all (fun (_, r) -> Result.is_ok r) untouched in
      let st =
        {
          fs;
          scratch;
          sm;
          report;
          next = Lit 0;
          added = Lit 0;
          fresh = 0;
          file;
          generated = [];
          noted = Hashtbl.create 8;
          memo = Hashtbl.create 1024;
        }
      in
      let bits =
        match file.prog_bits with
        | Some b ->
            st.next <- fold b;
            Some b
        | None -> None
      in
      if usable && bits = None then
        say "the program declares no record count: reads are reported, not rewritten";
      let mode =
        if not usable then Some "the scratch range may be touched by the source"
        else if bits = None then Some "the program declares no record count"
        else None
      in
      (* Gadget placement: a gadget called at a nonzero shift (or under an embedding) is placed in
         one family by the layout and its wires are relative to its database: it has no
         cold-and-hot read.  Every other gadget keeps absolute wires. *)
      let placed = shifted_targets file in
      let gadgets =
        List.map
          (fun g ->
            if List.mem g.gname placed then begin
              note st "gadget %s is called at a shift: its wires are relative, not scanned" g.gname;
              g
            end
            else begin
              let t0 = Sys.time () in
              let b =
                Code_layout.with_facts (Code_layout.facts_of_unit (Some g.gname)) (fun () ->
                    Hashtbl.reset st.memo;
                    scan ~mode st ~home:(Some g.gname) ("gadget " ^ g.gname) [] g.gbody)
              in
              if Sys.getenv_opt "FORMALRV_STREAM_Z_TIMING" = Some "1" then
                Printf.eprintf "stream-z: gadget %s scanned in %.1f s\n%!" g.gname (Sys.time () -. t0);
              if b == g.gbody then g else { g with gbody = b }
            end)
          file.gadgets
      in
      let body =
        Option.map
          (fun b ->
            Code_layout.with_facts (Code_layout.facts_of_unit None) (fun () ->
                Hashtbl.reset st.memo;
                scan ~mode st ~home:None "program body" [] b))
          file.prog_body
      in
      let prog_bits =
        match bits with Some b when report.rewritten > 0 -> Some (idx (Add (b, st.added))) | b -> b
      in
      finish { file with gadgets; prog_body = body; prog_bits }
