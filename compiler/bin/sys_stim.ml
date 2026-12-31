(* sys_stim (installed as `formalrv-noise`): a noisy Stim circuit from a `.sysprog` gadget under a `.noise`
   profile (docs/design/STIM_LER_EXPORT.md), and the fault locations of a `.qppm`.

     sys_stim memory LISTING --gadget NAME --code CODE --distance D --rounds R --basis Z|X
                     --noise PROFILE [--period NS] [--bind NAME=VALUE]... [--drop TAG]...
                     [--codes-from FILE.qec] [-o OUT.stim] [--summary OUT.json]
     sys_stim program LISTING --block BASE:CODE:D:Z|X... [--logical K,K...]... [--outcome REG[I],REG[J]...]...
                     [--call 'GADGET(ARG,...)'] --noise PROFILE
                     [--bind NAME=VALUE]... [--drop TAG]... [-o OUT.stim] [--summary OUT.json]
     sys_stim logical FILE.qppm [--bind NAME=VALUE]... [--summary OUT.json]
     sys_stim distance MODEL.dem
     sys_stim census LISTING [--units NAME,NAME...]
     sys_stim fit STATS.csv [--confidence C] [--target-distance D] [--circuit-distance DC] [--volume V]
                     [--term NAME:VOLUME:KEY=VALUE,...]... [--premise A,LAMBDA]

   `memory` builds the memory experiment of a round gadget: the data block prepared in the basis, R
   calls at the cadence (default: the gadget's span), every data qubit measured. The circuit is
   checked without noise: every detector is deterministic and the observable is constant, or the
   command fails. `--drop TAG` leaves out the noise of one origin (idle, busy, gate, measure, reset,
   route, spectator, erase), for attribution. The summary records the inputs' digests, the circuit's
   size and the noise instructions per origin. The command fails when the declared detectors do not
   span the detector space, unless --allow-incomplete-detectors.

   `--codes-from FILE.qec` resolves --code and the codes of --block against that `.qec`'s declared codes
   (`codes:`, the listing's stage above), for codes the registry does not hold (LP24, BB18).

   `program` runs the listing's program body (a merge, a product measurement), or with --call one call of
   a gadget with literal arguments, between the preparation and the readout of the listed blocks (data[BASE + i], code CODE at distance D, in basis Z or X):
   each block's logical is an observable, or with --logical K,K the product of the listed blocks'
   logicals (blocks numbered from 0 in the order given), and each --outcome (the record cells of one
   product measurement) is one; every observable must be constant up to the blocks' hidden bits, and
   the summary says which bits each reads (Program_harness). The same checks, refusals and summary as `memory`.

   `logical` lists the statements of a `.qppm` that the logical noise model charges, how often each runs at
   the sizes given, and what every Pauli fault at each of them does to the later outcomes and to the
   final state (Fault_locations, docs/design/LOGICAL_NOISE_LOCATIONS.md).

   `distance` reads `stim analyze_errors --decompose_errors` output and prints its graph-like
   distance.

   `census` lists, per round gadget, the intervals at which the listing calls it again on the same
   block, with the call sites of each, and the longest numeric interval per gadget: the worst context,
   which `memory --period` then simulates (Context_census). The gadgets are the round helpers, or
   those named by --units.

   `fit` reads sinter's CSV (circuit files named `d=..,r=..[,lam=..][,b=..].stim`, collected with
   `--metadata_func auto`) and prints each point's per-round rate with its Clopper-Pearson upper bound
   (default confidence 0.999), per basis and noise scale the distance fit extrapolated to
   --target-distance, per basis at the target distance the bound with the exponent pinned to
   --circuit-distance, and with --volume V (block-rounds, from the VM) the location bound's term
   V * eps for each (Ler_fit). Each --term charges one volume of the run, counted in its experiment's
   rounds, the upper-fit rate at the target distance of the contexts the selector names (the largest of
   them), and the terms' sum is the location bound by context. --premise A,LAMBDA is the paper's law
   A / LAMBDA^((d+1)/2); each fit then reports its rate at the target over the law's. *)

open Formalrv_compile

let usage () =
  prerr_endline
    "usage: sys_stim memory LISTING --gadget NAME --code CODE --distance D --rounds R --basis Z|X --noise \
     PROFILE [--period NS] [--bind NAME=VALUE]... [--drop TAG]... [-o OUT.stim] [--summary OUT.json]";
  exit 2

let json_string = Json_text.quoted
let () = Refusal.report_uncaught "sys_stim"

let () =
  let args = Array.to_list Sys.argv in
  let mode, listing, rest =
    match args with _ :: mode :: listing :: rest -> (mode, listing, rest) | _ -> usage ()
  in
  if mode = "logical" then begin
    let rec parse values out = function
      | "--bind" :: v :: r -> (
          match String.split_on_char '=' v with
          | [ k; x ] when int_of_string_opt (String.trim x) <> None ->
              parse ((String.trim k, int_of_string (String.trim x)) :: values) out r
          | _ -> usage ())
      | "--summary" :: path :: r -> parse values (Some path) r
      | [] -> (List.rev values, out)
      | _ -> usage ()
    in
    let values, out = parse [] None rest in
    let json = Fault_locations.json (Qppm_parse.parse_file (Artifact_io.read_file listing)) values in
    (match out with
    | Some path -> Out_channel.with_open_bin path (fun oc -> output_string oc json)
    | None -> print_string json);
    exit 0
  end;
  if mode = "distance" then begin
    (* sys_stim distance MODEL.dem: the graph-like distance of `stim analyze_errors --decompose_errors` *)
    match Dem_distance.parse (Artifact_io.read_file listing) with
    | m ->
        Printf.printf
          "{\"detectors\": %d, \"observables\": %d, \"components\": %d, \"hyperedges\": %d, \
           \"graphlike_distance\": %s}\n"
          m.detectors m.observables (List.length m.components) m.hyperedges
          (match Dem_distance.distance m with Some d -> string_of_int d | None -> "null");
        exit 0
    | exception Dem_distance.Dem_error e ->
        Printf.eprintf "sys_stim: %s\n" e;
        exit 1
  end;
  if mode = "fit" then begin
    let conf = ref 0.999
    and target = ref None
    and dc = ref None
    and volume = ref None
    and cterms = ref []
    and premise = ref None in
    let pairs s =
      List.filter_map
        (fun kv ->
          match String.index_opt kv '=' with
          | Some i -> Some (String.sub kv 0 i, String.sub kv (i + 1) (String.length kv - i - 1))
          | None ->
              if kv = "" then None
              else (
                Printf.eprintf "sys_stim: a selector is KEY=VALUE,..., not %s\n" kv;
                exit 2))
        (String.split_on_char ',' s)
    in
    let rec parse = function
      | "--confidence" :: v :: r ->
          conf := float_of_string v;
          parse r
      | "--target-distance" :: v :: r ->
          target := Some (int_of_string v);
          parse r
      | "--circuit-distance" :: v :: r ->
          dc := Some (int_of_string v);
          parse r
      | "--volume" :: v :: r ->
          volume := Some (float_of_string v);
          parse r
      | "--term" :: v :: r ->
          (match String.split_on_char ':' v with
          | [ name; vol; sel ] ->
              cterms := { Ler_fit.tname = name; volume = float_of_string vol; select = pairs sel } :: !cterms
          | _ ->
              Printf.eprintf "sys_stim: --term NAME:VOLUME:KEY=VALUE,..., not %s\n" v;
              exit 2);
          parse r
      | "--premise" :: v :: r ->
          (match String.split_on_char ',' v with
          | [ a; l ] -> premise := Some (float_of_string a, float_of_string l)
          | _ ->
              Printf.eprintf "sys_stim: --premise A,LAMBDA, not %s\n" v;
              exit 2);
          parse r
      | [] -> ()
      | a :: _ ->
          Printf.eprintf "sys_stim: unknown argument %s\n" a;
          usage ()
    in
    parse rest;
    try
      let pts =
        List.map (Ler_fit.rate ~conf:!conf) (Ler_fit.read_sinter_csv (Artifact_io.read_file listing))
      in
      let ctx_string c = String.concat "," (List.map (fun (k, v) -> k ^ "=" ^ v) c) in
      let basis (r : Ler_fit.rated) = ctx_string (Ler_fit.context r.pt) in
      let num x = if Float.is_nan x then "null" else Printf.sprintf "%.6g" x in
      (* the paper's law A / LAMBDA^((d+1)/2), when given *)
      let law d = Option.map (fun (a, l) -> a *. (l ** -.(float (d + 1) /. 2.))) !premise in
      let point (r : Ler_fit.rated) =
        Printf.sprintf
          "    {\"d\": %d, \"rounds\": %d, \"lam\": %s, \"context\": %s, \"shots\": %d, \"errors\": %d, \
           \"eps\": %s, \"eps_upper\": %s}"
          r.pt.d r.pt.rounds (num r.pt.lam)
          (json_string (basis r))
          r.pt.shots r.pt.errors (num r.eps) (num r.eps_upper)
      in
      let groups key = List.sort_uniq compare (List.map key pts) in
      let terms = ref [] in
      let charge what eps =
        match !volume with
        | Some v ->
            terms :=
              Printf.sprintf "    {\"from\": %s, \"eps\": %s, \"L\": %s}" (json_string what) (num eps)
                (num (v *. eps))
              :: !terms
        | None -> ()
      in
      let fitted = Ler_fit.fits pts in
      let fits =
        List.map
          (fun (x : Ler_fit.fitted) ->
            let b = ctx_string x.ctx and f = x.fit and fu = x.fit_upper in
            let at =
              match !target with
              | Some d ->
                  charge (Printf.sprintf "distance fit, %s, lam %s" b (num x.at_lam)) (fu.predict d);
                  Printf.sprintf ", \"target\": %d, \"eps_target\": %s, \"eps_target_upper_fit\": %s%s" d
                    (num (f.predict d))
                    (num (fu.predict d))
                    (match law d with
                    | Some p ->
                        Printf.sprintf ", \"premise_target\": %s, \"eps_target_over_premise\": %s" (num p)
                          (num (f.predict d /. p))
                    | None -> "")
              | None -> ""
            in
            Printf.sprintf
              "    {\"context\": %s, \"lam\": %s, \"points\": %d, \"Lambda\": %s, \"A\": %s, \
               \"Lambda_upper_fit\": %s%s}"
              (json_string b) (num x.at_lam) f.used (num f.lambda) (num f.prefactor) (num fu.lambda) at)
          fitted
      in
      let by_context =
        match (!target, List.rev !cterms) with
        | _, [] -> []
        | None, _ ->
            Printf.eprintf "sys_stim: --term needs --target-distance\n";
            exit 2
        | Some d, ts ->
            let cs = List.map (Ler_fit.charge ~target:d fitted) ts in
            let total = List.fold_left (fun a (c : Ler_fit.charged) -> a +. c.l) 0. cs in
            List.map
              (fun (c : Ler_fit.charged) ->
                Printf.sprintf
                  "    {\"term\": %s, \"volume\": %s, \"select\": %s, \"from\": %s, \"eps\": %s, \
                   \"eps_estimate\": %s, \"L\": %s}"
                  (json_string c.term.tname) (num c.term.volume)
                  (json_string (ctx_string c.term.select))
                  (json_string (ctx_string c.from))
                  (num c.rate) (num c.rate_estimate) (num c.l))
              cs
            @ [
                Printf.sprintf "    {\"term\": \"total\", \"L\": %s, \"exp_minus_L\": %s}" (num total)
                  (num (exp (-.total)));
              ]
      in
      let pinned =
        match (!dc, !target) with
        | Some dc, Some d ->
            List.filter_map
              (fun b ->
                let mine = List.filter (fun r -> basis r = b && r.Ler_fit.pt.d = d) pts in
                match
                  Ler_fit.pinned_bound ~circuit_distance:dc
                    (List.map (fun r -> (r.Ler_fit.pt.lam, r.Ler_fit.eps, r.Ler_fit.eps_upper)) mine)
                with
                | pb ->
                    charge (Printf.sprintf "pinned bound, %s" b) pb.bound;
                    Some
                      (Printf.sprintf
                         "    {\"context\": %s, \"distance\": %d, \"t\": %d, \"eps_bound\": %s, \
                          \"from_lam\": %s, \"premise_holds_on_samples\": %b}"
                         (json_string b) d pb.t (num pb.bound) (num pb.from_lambda) pb.monotone)
                | exception Ler_fit.Fit_error _ -> None)
              (groups basis)
        | _ -> []
      in
      let block name rows = Printf.sprintf "  %s: [\n%s\n  ]" (json_string name) (String.concat ",\n" rows) in
      Printf.printf "{\n  \"stats\": %s,\n  \"confidence\": %s,\n%s\n}\n" (json_string listing) (num !conf)
        (String.concat ",\n"
           [
             block "points" (List.map point pts);
             block "distance_fits" fits;
             block "pinned_bounds" pinned;
             block "location_terms" (List.rev !terms);
             block "context_terms" by_context;
           ]);
      exit 0
    with Ler_fit.Fit_error m ->
      Printf.eprintf "sys_stim: %s\n" m;
      exit 1
  end;
  if mode = "census" then begin
    let raw = Artifact_io.read_file listing in
    let parsed =
      try Sys_text_input.parse raw
      with Sys_text_input.Parse_error (l, m) ->
        Printf.eprintf "sys_stim: %s:%d: %s\n" listing l m;
        exit 1
    in
    let units =
      match rest with
      | [ "--units"; names ] ->
          let l = String.split_on_char ',' names in
          fun n -> List.mem n l
      | [] -> Expand_env.is_round_helper
      | _ -> usage ()
    in
    let cs = Context_census.census ~env:parsed.file.witness parsed.file ~raw ~units in
    let interval = function
      | Context_census.Every n -> string_of_int n
      | Context_census.Symbolic e -> json_string e
      | Context_census.Single -> "null"
    in
    let row (c : Context_census.context) =
      Printf.sprintf
        "    {\"gadget\": %s, \"span_ns\": %s, \"interval_ns\": %s, \"idle_ns\": %s, \"caller\": %s, \
         \"sites\": %d}"
        (json_string c.gadget)
        (match c.span_ns with Some n -> string_of_int n | None -> "null")
        (interval c.interval)
        (match (c.interval, c.span_ns) with
        | Context_census.Every n, Some s -> string_of_int (n - s)
        | _ -> "null")
        (json_string c.caller) c.sites
    in
    let worst =
      List.map (fun (g, n) -> Printf.sprintf "    %s: %d" (json_string g) n) (Context_census.worst cs)
    in
    Printf.printf
      "{\n\
      \  \"listing\": %s,\n\
      \  \"listing_md5\": %s,\n\
      \  \"contexts\": [\n\
       %s\n\
      \  ],\n\
      \  \"worst_interval_ns\": {\n\
       %s\n\
      \  }\n\
       }\n"
      (json_string listing)
      (json_string (Digest.to_hex (Digest.string raw)))
      (String.concat ",\n" (List.map row cs))
      (String.concat ",\n" worst);
    exit 0
  end;
  if mode <> "memory" && mode <> "program" then usage ();
  let gadget = ref None
  and code = ref None
  and distance = ref 0
  and rounds = ref 0
  and basis = ref None
  and noise = ref None
  and period = ref None
  and bindings = ref []
  and drop = ref []
  and out = ref None
  and summary = ref None
  and allow_incomplete = ref false
  and blocks = ref []
  and outcomes = ref []
  and logicals = ref []
  and call = ref None
  and maintenance = ref None
  and maintain_with = ref None in
  let cell_key k =
    match String.index_opt k '[' with
    | Some i when k.[String.length k - 1] = ']' ->
        (String.sub k 0 i, int_of_string (String.sub k (i + 1) (String.length k - i - 2)))
    | _ ->
        Printf.eprintf "sys_stim: an outcome cell is REG[INDEX], not %s\n" k;
        exit 2
  in
  (* a code the registry does not hold is resolved against a `.qec`'s declared codes (--codes-from) *)
  let declared =
    let rec find = function "--codes-from" :: v :: _ -> Some v | _ :: r -> find r | [] -> None in
    match find rest with
    | Some path -> (
        try (Qec_text_input.parse (Artifact_io.read_file path)).codes
        with e ->
          Printf.eprintf "sys_stim: %s: %s\n" path (Refusal.message e);
          exit 1)
    | None -> []
  in
  let code_of c d =
    try Code.resolve ~declared c d
    with Failure m ->
      Printf.eprintf "sys_stim: %s\n" m;
      exit 2
  in
  let rec parse = function
    | [] -> ()
    | "--codes-from" :: _ :: r -> parse r
    | "--block" :: v :: r ->
        (match String.split_on_char ':' v with
        | [ b; c; d; (("Z" | "X") as x) ] ->
            blocks :=
              {
                Program_harness.base = int_of_string b;
                code = code_of c (int_of_string d);
                basis = (if x = "X" then Memory_harness.X else Memory_harness.Z);
              }
              :: !blocks
        | _ ->
            Printf.eprintf "sys_stim: a block is BASE:CODE:DISTANCE:Z|X, not %s\n" v;
            exit 2);
        parse r
    | "--outcome" :: v :: r ->
        outcomes := List.map cell_key (String.split_on_char ',' v) :: !outcomes;
        parse r
    | "--logical" :: v :: r ->
        logicals := List.map int_of_string (String.split_on_char ',' v) :: !logicals;
        parse r
    | "--call" :: v :: r ->
        (match String.index_opt v '(' with
        | Some i when v.[String.length v - 1] = ')' ->
            let inner = String.sub v (i + 1) (String.length v - i - 2) in
            call :=
              Some
                ( String.sub v 0 i,
                  if String.trim inner = "" then []
                  else List.map (fun a -> int_of_string (String.trim a)) (String.split_on_char ',' inner) )
        | _ ->
            Printf.eprintf "sys_stim: --call is GADGET(ARG,...), not %s\n" v;
            exit 2);
        parse r
    | "--no-maintenance" :: r ->
        maintenance := Some false;
        parse r
    | "--maintain" :: r ->
        maintenance := Some true;
        parse r
    | "--maintain-with" :: v :: r ->
        maintain_with := Some v;
        parse r
    | "--gadget" :: v :: r ->
        gadget := Some v;
        parse r
    | "--code" :: v :: r ->
        code := Some v;
        parse r
    | "--distance" :: v :: r ->
        distance := int_of_string v;
        parse r
    | "--rounds" :: v :: r ->
        rounds := int_of_string v;
        parse r
    | "--basis" :: "Z" :: r ->
        basis := Some Memory_harness.Z;
        parse r
    | "--basis" :: "X" :: r ->
        basis := Some Memory_harness.X;
        parse r
    | "--noise" :: v :: r ->
        noise := Some v;
        parse r
    | "--period" :: v :: r ->
        period := Some (int_of_string v);
        parse r
    | "--bind" :: v :: r ->
        (match String.split_on_char '=' v with
        | [ k; x ] -> bindings := (String.trim k, int_of_string (String.trim x)) :: !bindings
        | _ -> usage ());
        parse r
    | "--drop" :: v :: r ->
        if not (List.mem v Noisy_circuit.tag_names) then (
          Printf.eprintf "sys_stim: unknown tag %s (%s)\n" v (String.concat ", " Noisy_circuit.tag_names);
          exit 2);
        drop := v :: !drop;
        parse r
    | "-o" :: v :: r ->
        out := Some v;
        parse r
    | "--allow-incomplete-detectors" :: r ->
        allow_incomplete := true;
        parse r
    | "--summary" :: v :: r ->
        summary := Some v;
        parse r
    | a :: _ ->
        Printf.eprintf "sys_stim: unknown argument %s\n" a;
        usage ()
  in
  parse rest;
  let need name = function
    | Some v -> v
    | None ->
        Printf.eprintf "sys_stim: %s is required\n" name;
        exit 2
  in
  let noise_path = need "--noise" !noise in
  if mode = "memory" && !rounds <= 0 then (
    prerr_endline "sys_stim: --rounds must be positive";
    exit 2);
  if mode = "program" && !blocks = [] then (
    prerr_endline "sys_stim: program needs a --block";
    exit 2);
  try
    let listing_text = Artifact_io.read_file listing in
    let parsed = Sys_text_input.parse listing_text in
    let profile_text = Artifact_io.read_file noise_path in
    let profile = Noise_profile.parse profile_text in
    let bound = Noise_profile.bind profile ~machine:parsed.machine in
    let expanded, observables, role_of, experiment =
      if mode = "memory" then begin
        let gadget = need "--gadget" !gadget
        and code_name = need "--code" !code
        and basis = need "--basis" !basis in
        let code = code_of code_name !distance in
        let spec = { Memory_harness.gadget; rounds = !rounds; period_ns = !period; code; basis } in
        let built =
          Memory_harness.build parsed.file ~machine:parsed.machine ~tables:parsed.tables
            ~bindings:(List.rev !bindings) spec
        in
        ( built.expanded,
          built.observables,
          built.role_of,
          [
            ("gadget", json_string gadget);
            ("code", json_string code.name);
            ("distance", string_of_int code.d);
            ("rounds", string_of_int !rounds);
            ("basis", json_string (if basis = Memory_harness.Z then "Z" else "X"));
            ("span_ns", string_of_int built.span_ns);
            ("period_ns", string_of_int built.period_ns);
          ] )
      end
      else begin
        (* background maintenance as the listing declares it (--maintain, --no-maintenance: as told); a
           listing that prints no round helper of the data register borrows one compiled for the same code
           and machine (--maintain-with) *)
        let background = List.mem "maintenance background" (List.map String.trim parsed.directives) in
        let file =
          match !maintain_with with
          | None -> parsed.file
          | Some other ->
              let o = Sys_text_input.parse (Artifact_io.read_file other) in
              let have = List.map (fun (g : Sys_ast.gadget) -> g.gname) parsed.file.gadgets in
              {
                parsed.file with
                gadgets =
                  parsed.file.gadgets
                  @ List.filter
                      (fun (g : Sys_ast.gadget) ->
                        g.gformals = [ "dbase"; "abase"; "cbase" ] && not (List.mem g.gname have))
                      o.file.gadgets;
              }
        in
        let spec =
          {
            Program_harness.call = !call;
            blocks = List.rev !blocks;
            logicals = List.rev !logicals;
            outcomes = List.rev !outcomes;
            maintain = Option.value ~default:background !maintenance;
          }
        in
        let built =
          Program_harness.build file ~machine:parsed.machine ~tables:parsed.tables
            ~bindings:(List.rev !bindings) spec
        in
        let block (b : Program_harness.block) =
          Printf.sprintf "{\"base\": %d, \"code\": %s, \"distance\": %d, \"basis\": %s}" b.base
            (json_string b.code.name) b.code.d
            (json_string (if b.basis = Memory_harness.Z then "Z" else "X"))
        in
        ( built.expanded,
          built.observables,
          built.role_of,
          [
            ("blocks", "[" ^ String.concat ", " (List.map block spec.blocks) ^ "]");
            ("span_ns", string_of_int built.span_ns);
            ( "maintenance",
              if not spec.maintain then "null"
              else
                "{"
                ^ String.concat ", "
                    (List.map (fun (b, n) -> Printf.sprintf "%s: %d" (json_string b) n) built.maintained)
                ^ "}" );
          ] )
      end
    in
    let text, s = Noisy_circuit.build ~drop:!drop bound expanded ~observables ~role_of in
    if s.detectors <> s.detector_space && not !allow_incomplete then begin
      Printf.eprintf
        "sys_stim: %d detectors declared, the detector space has dimension %d; a decoder given fewer \
         detectors overstates the logical error rate (--allow-incomplete-detectors to write it anyway)\n"
        s.detectors s.detector_space;
      List.iter
        (fun w -> Printf.eprintf "  a deterministic record no declared detector ends on: %s\n" w)
        s.uncovered;
      exit 1
    end;
    (match !out with
    | Some path -> Out_channel.with_open_bin path (fun oc -> output_string oc text)
    | None -> print_string text);
    let fields =
      [
        ("listing", json_string listing);
        ("listing_md5", json_string (Digest.to_hex (Digest.string listing_text)));
        ("profile", json_string profile.name);
        ("profile_md5", json_string (Digest.to_hex (Digest.string profile_text)));
        ("experiment", json_string mode);
      ]
      @ experiment
      @ [
          ("qubits", string_of_int s.qubits);
          ("operations", string_of_int s.operations);
          ("detectors", string_of_int s.detectors);
          ("detector_space", string_of_int s.detector_space);
          ("records", string_of_int s.records);
          ( "observables_read",
            "["
            ^ String.concat ", "
                (List.map
                   (fun ks -> "[" ^ String.concat ", " (List.map string_of_int ks) ^ "]")
                   s.observable_reads)
            ^ "]" );
          ("duration_ns", string_of_int s.duration_ns);
          ("moments_ns", Json_text.(list number s.moments_ns));
          ("idle_fraction", Printf.sprintf "%.6f" s.idle_fraction);
          ("dropped", "[" ^ String.concat ", " (List.map json_string (List.rev !drop)) ^ "]");
          ( "noise_instructions",
            "{"
            ^ String.concat ", " (List.map (fun (t, n) -> json_string t ^ ": " ^ string_of_int n) s.channels)
            ^ "}" );
          (* Stim qubit k: the listing qubits it stood for, in order (a released qubit's slot is reused) *)
          ( "stim_qubits",
            "["
            ^ String.concat ", "
                (List.init expanded.Sys_expand.slots (fun k ->
                     json_string
                       (String.concat " "
                          (List.map
                             (fun (r, i) -> Printf.sprintf "%s[%d]" r i)
                             (Option.value ~default:[] (Hashtbl.find_opt expanded.Sys_expand.slot_names k))))))
            ^ "]" );
        ]
    in
    let json =
      "{\n" ^ String.concat ",\n" (List.map (fun (k, v) -> "  " ^ json_string k ^ ": " ^ v) fields) ^ "\n}\n"
    in
    match !summary with
    | Some path -> Out_channel.with_open_bin path (fun oc -> output_string oc json)
    | None -> prerr_string json
  with
  | Sys_expand.Unsupported m ->
      Printf.eprintf "sys_stim: unsupported: %s\n" m;
      exit 1
  | Noise_profile.Profile_error (l, m) ->
      Printf.eprintf "sys_stim: %s:%d: %s\n" noise_path l m;
      exit 1
  | Record_tracker.Not_deterministic m ->
      Printf.eprintf "sys_stim: observable not deterministic: %s\n" m;
      exit 1
  | Failure m ->
      Printf.eprintf "sys_stim: %s\n" m;
      exit 1
