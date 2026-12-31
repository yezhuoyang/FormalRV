open Formalrv_compile
open Gexpr
module S = Qppm_ast
module T = Qec_ast

let require message condition = if not condition then failwith message
let enter env bindings name = Option.value (List.assoc_opt name bindings) ~default:(env name)

let trips lo hi f =
  for i = lo to hi - 1 do
    f i
  done

type event =
  | Measure of (S.pkind * string * int) list
  | Frame of (S.pkind * string * int) list
  | Prepare of S.magic_species
  | Read of int list

let outcome seed id = (id + seed) mod 3 <> 0

(* These interpreters share only event vocabulary and parameter arithmetic. Source
   records are keyed by source register/address; target records by emitted parity
   bands. Source ports are keyed by source slot; target ports by allocated block. *)
let source_trace (file : S.qppm_file) env seed =
  let trace = ref [] and serial = ref 0 and port = ref 0 in
  let records = Hashtbl.create 16 and ports = Hashtbl.create 16 in
  let emit event = trace := event :: !trace in
  let rec run fuel env offset =
    let eval e = idx_eval env (of_gexpr e) in
    let factors ps =
      List.map
        (fun (p : S.pfactor) ->
          ( p.kind,
            (match p.reg with Q -> "data" | Anc -> "anc"),
            match p.reg with Q -> offset + eval p.qubit | Anc -> Hashtbl.find ports (eval p.qubit) ))
        ps
    in
    function
    | S.Nop -> ()
    | App (a, b) ->
        run fuel env offset a;
        run fuel env offset b
    | ForRange (v, lo, hi, b) | ForRangeH (v, lo, hi, b) ->
        trips (eval lo) (eval hi) (fun i -> run fuel (enter env [ (v, i) ]) offset b)
    | ForRangeDown (v, hi, b) ->
        for i = eval hi - 1 downto 0 do
          run fuel (enter env [ (v, i) ]) offset b
        done
    | Ite (p, a, b) ->
        let yes =
          match p with
          | PIsZero e -> eval e = 0
          | PNonzero e -> eval e <> 0
          | PTestBit (e, k) -> eval e / (1 lsl eval k) mod 2 = 1
        in
        run fuel env offset (if yes then a else b)
    | Embed (e, b) -> run fuel env (offset + eval e) b
    | Call (name, args, map) ->
        require "source recursion terminates" (fuel > 0);
        let g = List.find (fun (g : S.gadget) -> g.gname = name) file.gadgets in
        let extra = match map with MapId -> 0 | MapShift e -> eval e in
        run (fuel - 1) (enter env (List.combine g.gparams (List.map eval args))) (offset + extra) g.gbody
    | PrepMagic (species, dst) ->
        let width = match species with S.CczState -> 3 | S.AutoCczState -> 9 | TState | YPlus -> 1 in
        for i = 0 to width - 1 do
          Hashtbl.replace ports (eval dst + i) !port;
          incr port
        done;
        emit (Prepare species)
    | MeasP (ps, dst) ->
        Hashtbl.replace records (dst.creg, eval dst.cidx) !serial;
        incr serial;
        emit (Measure (factors ps))
    | FrameP ps -> emit (Frame (factors ps))
    | Cond (site, b) ->
        let id = Hashtbl.find records (site.creg, eval site.cidx) in
        emit (Read [ id ]);
        if outcome seed id then run fuel env offset b
    | _ -> failwith "unsupported source instruction in replay regression"
  in
  Option.iter (run 30 env 0) file.prog_body;
  List.rev !trace

let target_trace (result : Rules1.result) env seed =
  let trace = ref [] and serial = ref 0 and port = ref 0 in
  let records = Hashtbl.create 16 and ports = Hashtbl.create 16 in
  let plus = Hashtbl.create 16 in
  let bands = Array.init 4 (fun _ -> ref []) in
  let emit event = trace := event :: !trace in
  let rec run fuel env bases =
    let eval = idx_eval env in
    let band coordinate (b : T.band) = (bases.(coordinate) + eval b.lo, bases.(coordinate) + eval b.hi) in
    let allocate coordinate b =
      let lo, hi = band coordinate b in
      require "ordered emitted allocation" (lo <= hi);
      if lo < hi then bands.(coordinate) := (lo, hi) :: !(bands.(coordinate))
    in
    let factors ps =
      List.map
        (fun (p : T.lfactor) ->
          require "surface logical index" (eval p.logical = 0);
          ( p.lkind,
            (if p.lfam = "LogicData" then "data" else "anc"),
            if p.lfam = "LogicData" then eval p.patch else Hashtbl.find ports (bases.(2) + eval p.patch) ))
        ps
    in
    let condition selectors =
      let ids =
        List.map
          (function
            | T.SelBits (CRec, b, _) -> Hashtbl.find records (band 3 b) | _ -> failwith "unexpected selector")
          selectors
      in
      emit (Read ids);
      List.for_all (outcome seed) ids
    in
    function
    | T.Skip -> ()
    | Seq (a, b) ->
        run fuel env bases a;
        run fuel env bases b
    | ForRange (v, lo, hi, b) -> trips (eval lo) (eval hi) (fun i -> run fuel (enter env [ (v, i) ]) bases b)
    | Guard (selectors, b) -> if condition selectors then run fuel env bases b
    | Call (name, args) ->
        require "target recursion terminates" (fuel > 0);
        let g = List.find (fun (g : T.gadget) -> g.gname = name) result.file.gadgets in
        let bindings =
          List.combine g.gformals args
          |> List.filter_map (function T.FIdx name, e -> Some (name, eval e) | FFam _, _ -> None)
        in
        let entered = enter env bindings in
        let next =
          Array.mapi
            (fun i name -> bases.(i) + entered name)
            [| "rv_synbase"; "rv_ancillabase"; "rv_logicalancillabase"; "rv_recbase" |]
        in
        let old = Array.map (fun bs -> List.length !bs) bands in
        run (fuel - 1) entered next g.gbody;
        let report =
          List.find_opt (fun (r : Recursive_contract.report) -> r.name = name) result.recursion_contracts
        in
        Option.iter
          (fun (report : Recursive_contract.report) ->
            let r = report.solved in
            Array.iteri
              (fun i width ->
                let new_count = List.length !(bands.(i)) - old.(i) in
                List.iteri
                  (fun j (lo, hi) ->
                    if j < new_count then
                      require
                        (Printf.sprintf "call %s coordinate %d containment" name i)
                        (next.(i) <= lo && hi <= next.(i) + idx_eval entered width))
                  !(bands.(i)))
              [| r.syndrome; r.physical; r.logical; r.records |])
          report
    | Stmt (Alloc (APhys, b)) -> allocate 1 b
    | Stmt (Alloc (ALogical, b)) -> allocate 2 b
    | Stmt (Magic (kind, _, Some b)) ->
        let lo, hi = band 2 b in
        let width =
          match kind with
          | T.MTState -> 1
          | MCczState -> 3
          | MAutoCczState ->
              failwith "replay: an AutoCCZ request (FORMALRV_AUTOCCZ) has no one-state source preparation"
        in
        require "magic port count" (hi = lo + width);
        for block = lo to hi - 1 do
          Hashtbl.replace ports block !port;
          incr port
        done;
        emit
          (Prepare
             (match kind with MTState -> S.TState | MCczState -> S.CczState | MAutoCczState -> assert false))
    | Stmt (PrepState (_, PFresh b)) ->
        let lo, _ = band 2 b in
        Hashtbl.replace ports lo !port;
        incr port;
        emit (Prepare S.YPlus)
    | Stmt (MergeOp (ps, Some m)) ->
        let helper = band 1 m.manc in
        require "merge helper explicitly prepared in plus state" (Hashtbl.mem plus helper);
        Hashtbl.remove plus helper;
        require "merge checks allocated" (List.mem (band 1 m.mcheck_anc) !(bands.(1)));
        allocate 3 m.mout;
        let _, hi = band 3 m.mout in
        Hashtbl.replace records (hi - 2, hi) !serial;
        incr serial;
        emit (Measure (factors ps))
    | Stmt (Extract (_, Some e)) ->
        allocate 0 e.edst;
        Option.iter (allocate 1) e.eanc
    | Stmt (Frame ps) -> emit (Frame (factors ps))
    | Stmt (CondFrame (selectors, ps)) -> if condition selectors then emit (Frame (factors ps))
    | Stmt (PrepPlus b) ->
        let lo, hi = band 1 b in
        require "single allocated plus helper" (hi = lo + 1 && List.mem (lo, hi) !(bands.(1)));
        Hashtbl.replace plus (lo, hi) ()
    | Stmt (Decode _ | Split _) -> ()
    | Stmt _ -> failwith "unsupported emitted instruction in replay regression"
  in
  run 30 env [| 0; 0; 0; 0 |] result.file.body;
  Array.iteri
    (fun coordinate bs ->
      let rec separated = function
        | (_, hi) :: ((lo, _) :: _ as rest) -> hi <= lo && separated rest
        | _ -> true
      in
      require (Printf.sprintf "coordinate %d disjointness" coordinate) (separated (List.sort compare !bs)))
    bands;
  List.rev !trace

let () =
  let q i : S.pfactor = { kind = Z; reg = Q; qubit = i; sel = None } in
  let a i : S.pfactor =
    { kind = (match i with 0 -> X | 1 -> Y | _ -> Z); reg = Anc; qubit = Lit i; sel = None }
  in
  let site : S.csite = { creg = C; cidx = Lit 0 } in
  let edge x = S.Call ("walk", [ Sub (Var "d", Lit 1); x ], MapId) in
  let edges =
    [
      ("unary", edge (Add (Var "x", Lit 1)));
      ("binary", S.App (edge (Add (Var "x", Lit 1)), edge (Add (Var "x", Lit 2))));
      ("ascending", S.ForRange ("i", Lit 2, Lit 4, edge (Var "i")));
      ("shifted", S.ForRange ("i", Var "d", Add (Var "d", Lit 2), edge (Var "i")));
      ("shifted-head-first", S.ForRangeH ("i", Add (Var "d", Lit 2), Add (Var "d", Lit 4), edge (Var "i")));
      ("reversed-empty", S.ForRange ("i", Add (Var "d", Lit 4), Add (Var "d", Lit 2), edge (Var "i")));
      ("descending", S.ForRangeDown ("i", Lit 2, edge (Var "i")));
    ]
  in
  let checks = ref 0 in
  let sample = ref None in
  List.iter
    (fun species ->
      let ports =
        match species with
        | S.CczState -> [ a 0; a 1; a 2 ]
        | S.AutoCczState -> List.init 9 a
        | TState | YPlus -> [ a 0 ]
      in
      let local =
        S.seq_all
          [
            S.PrepMagic (species, Lit 0);
            MeasP (q (Var "x") :: ports, site);
            Cond (site, FrameP [ q (Var "x") ]);
          ]
      in
      List.iter
        (fun (shape, children) ->
          List.iter
            (fun placement ->
              let branch = S.Ite (PNonzero (Var "d"), children, Nop) in
              let body =
                match placement with
                | 0 -> S.App (local, branch)
                | 1 -> S.App (branch, local)
                | _ -> S.seq_all [ local; branch; local ]
              in
              List.iter
                (fun wrapped ->
                  List.iter
                    (fun local_loops ->
                      let body =
                        if local_loops then
                          S.App (S.ForRangeH ("j", Lit 0, Var "w", S.ForRangeDown ("k", Lit 2, local)), body)
                        else body
                      in
                      let body = if wrapped then S.Embed (Lit 3, body) else body in
                      let file : S.qppm_file =
                        {
                          S.empty_file with
                          params = [ "n"; "w"; "x" ];
                          gadgets = [ { gname = "walk"; gparams = [ "d"; "x" ]; gbody = body } ];
                          prog_qubits = Some (Lit 100);
                          prog_bits = Some (Lit 1);
                          prog_body =
                            Some (S.seq_all [ local; S.Call ("walk", [ Var "n"; Lit 0 ], MapId); local ]);
                        }
                      in
                      let result = Rules1.compile (Code.of_name "surface" 3) file in
                      let label = Printf.sprintf "%s placement=%d embedded=%b" shape placement wrapped in
                      require (label ^ ": accepted lowering") (result.refusals = []);
                      if
                        species = S.TState && shape = "binary" && placement = 2 && (not wrapped)
                        && not local_loops
                      then sample := Some (file, result);
                      List.iter
                        (fun w ->
                          for depth = 0 to 4 do
                            for seed = 0 to 2 do
                              let env name = match name with "n" -> depth | "w" -> w | _ -> 0 in
                              let source = source_trace file env seed
                              and target = target_trace result env seed in
                              require
                                (label ^ ": scope normalization preserves source trace")
                                (source = source_trace (Qppm_hygiene.normalize file) env seed);
                              require
                                (Printf.sprintf "%s depth=%d seed=%d: source/target trace" label depth seed)
                                (source = target);
                              incr checks
                            done
                          done)
                        (if local_loops then [ 0; 1; 3 ] else [ 0 ]))
                    [ false; true ])
                [ false; true ])
            [ 0; 1; 2 ])
        edges)
    [ S.TState; YPlus; CczState ];
  let source, result = Option.get !sample in
  let env = function "n" -> 2 | _ -> 0 in
  let expected = source_trace source env 1 in
  let rec mutate f = function
    | T.Stmt s -> T.Stmt (f s)
    | Seq (a, b) -> Seq (mutate f a, mutate f b)
    | ForRange (v, lo, hi, b) -> ForRange (v, lo, hi, mutate f b)
    | Guard (ss, b) -> Guard (ss, mutate f b)
    | other -> other
  in
  let bad_band (b : T.band) = { T.lo = Add (b.lo, Lit 1); hi = Add (b.hi, Lit 1) } in
  List.iter
    (fun (label, change) ->
      let changed =
        {
          result with
          Rules1.file =
            {
              result.file with
              gadgets =
                List.map (fun (g : T.gadget) -> { g with gbody = mutate change g.gbody }) result.file.gadgets;
            };
        }
      in
      require "mutation preserves final counters and headers"
        (changed.recursion_layouts = result.recursion_layouts
        && List.map (fun (g : T.gadget) -> g.gtotals) changed.file.gadgets
           = List.map (fun (g : T.gadget) -> g.gtotals) result.file.gadgets);
      let detected = try target_trace changed env 1 <> expected with Failure _ | Not_found -> true in
      require ("undetected mutation: " ^ label) detected)
    [
      ( "intermediate physical overlap",
        function T.Alloc (APhys, b) -> T.Alloc (APhys, { b with hi = Add (b.hi, Lit 1) }) | s -> s );
      ( "wrong magic delivery port",
        function T.Magic (k, n, Some b) -> T.Magic (k, n, Some (bad_band b)) | s -> s );
      ( "wrong parent syndrome ancillas",
        function
        | T.Extract (r, Some e) -> T.Extract (r, Some { e with eanc = Option.map bad_band e.eanc })
        | s -> s );
      ("wrong plus preparation", function T.PrepPlus b -> T.PrepPlus (bad_band b) | s -> s);
      ( "wrong outcome selector",
        function
        | T.CondFrame (ss, ps) ->
            T.CondFrame
              (List.map (function T.SelBits (r, b, d) -> T.SelBits (r, bad_band b, d) | s -> s) ss, ps)
        | s -> s );
    ];
  Printf.printf "recursive replay: %d source/target traces and four-coordinate frame checks passed\n" !checks;
  List.iter
    (fun (reg, other) ->
      let text =
        Printf.sprintf
          "params n\n\
           code surface d=3\n\
           gadget rewrite(d):\n\
          \  measure Z data[0] -> %s[999]\n\
          \  if d != 0:\n\
          \    rewrite(d-1)\n\
          \  measure X data[0] -> %s[0]\n\
          \  when %s[0]:\n\
          \    measure Z data[0] -> %s[999]\n\
          \  measure X data[0] -> %s[999]\n\
          \  when %s[999]:\n\
          \    frame Z data[0]\n\
           program[q: 1, c: 1000]:\n\
          \  rewrite(n)\n"
          reg other other reg reg reg
      in
      let file = Qppm_parse.parse_file text in
      let result = Rules1.compile (Code.of_name "surface" 3) file in
      require "parsed recursive rewrite accepted" (result.refusals = []);
      for depth = 0 to 4 do
        for seed = 0 to 2 do
          let env name = if name = "n" then depth else 0 in
          require
            (Printf.sprintf "recursive %s rewrite depth=%d seed=%d" reg depth seed)
            (source_trace file env seed = target_trace result env seed)
        done
      done)
    [ ("c", "m"); ("m", "c") ];
  print_endline "recursive returns: 30 mixed-namespace guarded/rewrite traces passed";
  if Array.length Sys.argv > 1 then begin
    let file = Artifact_io.read_file Sys.argv.(1) |> Qppm_parse.parse_file in
    let reference =
      match Array.to_list Sys.argv with
      | [ _; _ ] -> None
      | [ _; _; "--equivalent-source"; path ] -> Some (Artifact_io.read_file path |> Qppm_parse.parse_file)
      | _ -> invalid_arg "recursive_replay SOURCE [--equivalent-source ORIGINAL]"
    in
    let name, distance = Option.value ~default:("surface", 3) file.code_decl in
    let code = Code.resolve ~declared:file.codes_decl name distance in
    let result = Rules1.compile code file in
    require "actual example accepted" (result.refusals = []);
    for depth = 0 to 3 do
      for seed = 0 to 2 do
        (* Disjoint data registers and bounded table values satisfy Lookup's
         address assumptions. Depth zero separately exercises the recursive leaf. *)
        let env name =
          let name =
            if String.starts_with ~prefix:"input_" name then String.sub name 6 (String.length name - 6)
            else name
          in
          match name with
          | "d" | "n" -> depth
          | "W" | "posStride" -> 1
          | "ancBase" -> depth
          | "posBase" -> 2 * depth
          | "ctlW" -> (2 * depth) + 1
          | "dim" -> (2 * depth) + 1 + (1 lsl depth)
          | key when String.starts_with ~prefix:"T[" key -> Scanf.sscanf key "T[%d]" (fun i -> i mod 2)
          | _ -> 0
        in
        let source = source_trace file env seed and target = target_trace result env seed in
        Option.iter
          (fun original ->
            require
              (Printf.sprintf "renamed source depth=%d seed=%d" depth seed)
              (source_trace original env seed = source))
          reference;
        require (Printf.sprintf "actual example depth=%d seed=%d" depth seed) (source = target)
      done
    done;
    Printf.printf "actual %s: depths 0..3, three outcome streams passed\n" (Filename.basename Sys.argv.(1))
  end
