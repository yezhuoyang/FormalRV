(* The streaming pass (`--opt stream-z`, Stream_z; YOKED_COLD_STORAGE_PROPOSAL.md §3 P4 and §5).

   A two-family program, a hot surface d=3 and the yoked fixture YokedSurface2D_d3_w4 as cold
   storage, plus a hot scratch family, where a hot gate reads a cold qubit as a Z-type control.
   Checked:
     - the pass rewrites exactly the runs it should (the log), and reports every candidate;
     - the rewritten program validates (lowering without drops, canonical text round trip) and the
       staged compiler accepts it (C2, C4, C6);
     - the semantics: an independent density-matrix simulation of the PPM statements shows that,
       with the fresh records traced out, the rewritten program is the original followed by a
       reset of the scratch wire to |+>, on random inputs, in a straight run, in a loop and
       with phase kickback from an intervening Z frame; a corrupted rewrite (a dropped
       correction, a wrong scratch wire) is rejected by the same check;
     - the refusals: scratch touched by the source, X reads, `__par` loops, non-rectangular nests,
       a missing `stream-to=`;
     - `Ppm_transfer.split_z` and `erase_z_branch` print exactly what they printed before. *)
open Formalrv_compile
open Gexpr
open Qppm_ast

let check label ok = if not ok then failwith ("stream-z: " ^ label)
let has = Test_support.contains
let render body = String.concat "\n" (Ppmc.render_body 0 body)

(* ── The fixture and the sources ─────────────────────────────────────────── *)

let layout_text =
  "Hot surface d=3 wires=[0, 2)\n\
   Scr surface d=3 wires=[2, 3)\n\
   Cold YokedSurface2D_d3_w4 d=12 wires=[3, 7) stream-to=Scr\n"

let program ~bits body = Printf.sprintf "code surface d=3\nprogram[q: 7, c: %d]:\n%s" bits body

(* a hot gate reads cold wire 4 as a Z-type control: the measurement of X(hot 0) Z(cold 4), its
   frame, then hot-only and cold-only leaves *)
let straight =
  program ~bits:6
    "  measure X data[0] Z data[4] -> c[0]\n\
    \  when c[0]:\n\
    \    frame Z data[4]\n\
    \  measure Z data[0] Z data[1] -> c[1]\n\
    \  measure Z data[5] -> c[2]\n\
    \  measure X data[4] -> c[3]\n"

let looped = program ~bits:7 "  for 3 <= i < 7:\n    measure X data[0] Z data[i] -> c[i]\n"
let parse yoked text = { (Qppm_parse.parse_file text) with Qppm_ast.codes_decl = yoked }
let layout_of yoked text = Code_layout.parse ~declared:yoked text

let run yoked ?(layout = layout_text) text =
  let file = parse yoked text in
  let lay = layout_of yoked layout in
  Stream_z.apply ~layout:(Some lay) ~streams:(Code_layout.streams layout) file

let body_text (f : qppm_file) = match f.prog_body with Some b -> render b | None -> ""

(* ── An independent density-matrix simulator of the PPM statements ──────── *)

module C = Complex

let czero = C.zero
and cone = C.one

let cre x = { C.re = x; im = 0. }
let cmul_re s x = C.mul (cre s) x

type mat = C.t array array

let mat_make n f : mat = Array.init n (fun i -> Array.init n (fun j -> f i j))

let mmul a b =
  let n = Array.length a in
  mat_make n (fun i j ->
      let s = ref czero in
      for k = 0 to n - 1 do
        s := C.add !s (C.mul a.(i).(k) b.(k).(j))
      done;
      !s)

let madd a b = mat_make (Array.length a) (fun i j -> C.add a.(i).(j) b.(i).(j))
let mscale s a = mat_make (Array.length a) (fun i j -> C.mul s a.(i).(j))
let ident n = mat_make n (fun i j -> if i = j then cone else czero)
let mzero n = mat_make n (fun _ _ -> czero)

let norm_diff a b =
  let m = ref 0. in
  Array.iteri (fun i r -> Array.iteri (fun j x -> m := Float.max !m (C.norm (C.sub x b.(i).(j)))) r) a;
  !m

(* the Pauli product of the factors of one statement on [qubits] qubits, qubit w = bit w *)
let pauli qubits (factors : (int * pkind) list) : mat =
  let n = 1 lsl qubits in
  let single kind bit_in bit_out =
    match kind with
    | X -> if bit_in <> bit_out then cone else czero
    | Z -> if bit_in = bit_out then if bit_in = 0 then cone else cre (-1.) else czero
    | Y ->
        if bit_in = bit_out then czero
        else if bit_in = 0 then { C.re = 0.; im = 1. }
        else { C.re = 0.; im = -1. }
  in
  (* a column's image: product over qubits of the single-qubit entries, the factors being on distinct qubits *)
  mat_make n (fun out inp ->
      List.fold_left
        (fun acc (w, kind) -> C.mul acc (single kind ((inp lsr w) land 1) ((out lsr w) land 1)))
        cone factors
      |> fun v ->
      (* qubits without a factor must agree *)
      let touched = List.fold_left (fun m (w, _) -> m lor (1 lsl w)) 0 factors in
      if out land lnot touched = inp land lnot touched then v else czero)

type branch = { records : (int * bool) list; rho : mat }

let get records i = try List.assoc i records with Not_found -> false
let set records i b = (i, b) :: List.remove_assoc i records
let canon records = List.sort compare records

let merge branches =
  let tbl = Hashtbl.create 16 in
  List.iter
    (fun b ->
      let k = canon b.records in
      match Hashtbl.find_opt tbl k with
      | Some r -> Hashtbl.replace tbl k (madd r b.rho)
      | None -> Hashtbl.add tbl k b.rho)
    branches;
  Hashtbl.fold (fun k r acc -> { records = k; rho = r } :: acc) tbl []

let rec eval ?(gadgets = []) ?(shift = 0) qubits env (p : ast) (bs : branch list) : branch list =
  let ev = eval ~gadgets ~shift qubits in
  let ix e = idx_eval (fun v -> List.assoc v env) e in
  let fac (f : pfactor) =
    if f.reg <> Q then failwith "stream-z sim: ancilla factor";
    (shift + ix f.qubit, f.kind)
  in
  match p with
  | Nop -> bs
  | App (a, b) -> ev env b (ev env a bs)
  | Cond (c, b) ->
      List.concat_map (fun br -> if get br.records (ix c.cidx) then ev env b [ br ] else [ br ]) bs
  | CondNot (c, b) ->
      List.concat_map (fun br -> if get br.records (ix c.cidx) then [ br ] else ev env b [ br ]) bs
  | FrameP fs ->
      let m = pauli qubits (List.map fac fs) in
      List.map (fun br -> { br with rho = mmul m (mmul br.rho m) }) bs
  | MeasP (fs, dst) ->
      let m = pauli qubits (List.map fac fs) in
      let n = 1 lsl qubits in
      let proj s = mscale (cre 0.5) (madd (ident n) (mscale (cre s) m)) in
      merge
        (List.concat_map
           (fun br ->
             List.map
               (fun (b, s) ->
                 let pr = proj s in
                 { records = set br.records (ix dst.cidx) b; rho = mmul pr (mmul br.rho pr) })
               [ (false, 1.); (true, -1.) ])
           bs)
  | ForRange (v, lo, hi, b) ->
      let l = ix lo and h = ix hi in
      let rec go i bs = if i >= h then bs else go (i + 1) (ev ((v, i) :: env) b bs) in
      go l bs
  | Call (g, args, m) ->
      let gad = List.find (fun (x : gadget) -> x.gname = g) gadgets in
      let sh = shift + match m with MapId -> 0 | MapShift e -> ix e in
      eval ~gadgets ~shift:sh qubits (List.combine gad.gparams (List.map ix args)) gad.gbody bs
  | _ -> failwith "stream-z sim: statement not simulated"

(* a deterministic pseudo-random state: a mixture of two random pure states *)
let rng = ref 12345

let rnd () =
  rng := ((!rng * 1103515245) + 12345) land 0x3fffffff;
  (float_of_int !rng /. float_of_int 0x3fffffff) -. 0.5

let random_pure n =
  let v = Array.init n (fun _ -> { C.re = rnd (); im = rnd () }) in
  let nrm = sqrt (Array.fold_left (fun a x -> a +. C.norm2 x) 0. v) in
  Array.map (fun x -> C.div x (cre nrm)) v

let outer v w = mat_make (Array.length v) (fun i j -> C.mul v.(i) (C.conj w.(j)))

(* ρ on [qubits] qubits: a random mixed state on the qubits in [data], the wire [scratch] in a
   random pure state (the scratch's previous state is discarded by split_z) *)
let initial qubits (scratch : int list) =
  let n = 1 lsl qubits in
  let rest = List.filter (fun w -> not (List.mem w scratch)) (List.init qubits Fun.id) in
  let nr = 1 lsl List.length rest in
  let mixture = List.init 2 (fun _ -> random_pure nr) in
  let rho_rest = List.fold_left (fun a v -> madd a (mscale (cre 0.5) (outer v v))) (mzero nr) mixture in
  (* each scratch wire in its own random pure state: split_z discards it *)
  let rho_h =
    List.map
      (fun w ->
        ( w,
          let phi = random_pure 2 in
          outer phi phi ))
      scratch
  in
  (* the global basis index: bit w; rest qubits packed in order *)
  let unpack idx =
    let r = ref 0 and k = ref 0 in
    List.iter
      (fun w ->
        if (idx lsr w) land 1 = 1 then r := !r lor (1 lsl !k);
        incr k)
      rest;
    !r
  in
  mat_make n (fun i j ->
      List.fold_left
        (fun acc (w, m) -> C.mul acc m.((i lsr w) land 1).((j lsr w) land 1))
        rho_rest.(unpack i).(unpack j)
        rho_h)

(* reset the scratch wires to |+>: ρ -> |+><+| ⊗ tr_h ρ, wire by wire *)
let reset_plus qubits (scratch : int list) (rho : mat) : mat =
  let n = 1 lsl qubits in
  List.fold_left
    (fun rho w ->
      let bit = 1 lsl w in
      mat_make n (fun i j ->
          let ri = i land lnot bit and rj = j land lnot bit in
          cmul_re 0.5 (C.add rho.(ri).(rj) rho.(ri lor bit).(rj lor bit))))
    rho scratch

(* the original program's result, with the fresh records of the rewrite forgotten *)
let marginal ~fresh branches =
  merge
    (List.map (fun b -> { b with records = List.filter (fun (i, _) -> not (fresh i)) b.records }) branches)

let same_channel ~fresh qubits (scratch : int list) (orig : branch list) (rewritten : branch list) =
  let a = marginal ~fresh orig and b = marginal ~fresh rewritten in
  let table = Hashtbl.create 64 in
  List.iter (fun y -> Hashtbl.replace table (canon y.records) y.rho) b;
  List.length a = List.length b
  && List.for_all
       (fun x ->
         match Hashtbl.find_opt table (canon x.records) with
         | Some y -> norm_diff (reset_plus qubits scratch x.rho) y < 1e-9
         | None -> false)
       a

(* both sides reset on the given wires (a consumed cold wire and the scratch hold different dead
   states in the two programs) *)
let same_channel_reset ~fresh qubits (wires : int list) (orig : branch list) (rewritten : branch list) =
  let a = marginal ~fresh orig and b = marginal ~fresh rewritten in
  let table = Hashtbl.create 64 in
  List.iter (fun y -> Hashtbl.replace table (canon y.records) y.rho) b;
  List.length a = List.length b
  && List.for_all
       (fun x ->
         match Hashtbl.find_opt table (canon x.records) with
         | Some y -> norm_diff (reset_plus qubits wires x.rho) (reset_plus qubits wires y) < 1e-9
         | None -> false)
       a

(* ── The test ────────────────────────────────────────────────────────────── *)

let machine_text =
  String.concat ""
    [
      "machine { qubits: 1000000 total, factories: 1 total, max_parallel_gates: 64 total, ";
      "decoders: 64 total, classical_data_bandwidth: 1024 bits/us, qubit_routing_bandwidth: 16 qubits/us, ";
      "ancilla_bandwidth: 64 qubits/us, gate1q_ns: 25 ns, gate2q_ns: 50 ns, measure_ns: 550 ns, reset_ns: \
       250 ns, ";
      "route_latency_ns: 1000 ns, decoder_latency_ns: 10000 ns, magic_state_latency_ns: 135000 ns, ";
      "pauli_frame_update_ns: 25 ns }\n\n";
      (* the cascade's |Y+> states: one d = 3 block each, from the factory *)
      "spec factory:\n";
      "  resource { output_qubits: 9 total, workspace_qubits: 40 total, latency: 135000 ns, gates: 8 total, \
       decoders: 1 total, ";
      "classical_data_bandwidth: 16 bits/us, qubit_routing_bandwidth: 9 qubits/us }\n";
    ]

let spec_text =
  "spec program:\n\
  \  resource { qubits_min: 1 total, qubits: 1000000 total, runtime_min: 1 ns, runtime: 100000000000000 ns }\n"

(* the lowering, as `prepare_qec` runs it, then the staged compiler's text-to-text compile *)
let lower yoked ?(layout = layout_text) (file : qppm_file) =
  let lay = layout_of yoked layout in
  let code = Code.resolve ~declared:yoked "surface" 3 in
  let r = Qec_lowering.compile_with Qec_lowering.Chain ~layout:lay code file in
  check "the lowering has no refusal and drops nothing"
    (r.Rules1.refusals = [] && Qec_ast.drops_lost r.Rules1.drops = 0 && r.Rules1.unresolved = []);
  let text = Qec_print.render r.Rules1.file in
  (* the printer does not fold the layout's `(wire - LO)` offsets, the reader does: the text must
     round trip from the second printing on (an existing property of symbolic layouts) *)
  let again = Qec_print.render (Qec_text_input.parse text) in
  check "the .qec text round trips from the second printing"
    (Qec_print.render (Qec_text_input.parse again) = again);
  text

let gadget_spec name =
  Printf.sprintf
    "spec %s:\n\
    \  resource { qubits: 1000000 total, runtime: 100000000000 ns, gates: 64 total, factories: 1 total, \
     decoders: 64 total, classical_data_bandwidth: 1024 bits/us, qubit_routing_bandwidth: 16 qubits/us, \
     ancilla_bandwidth: 64 qubits/us }\n"
    name

let staged ?(gadgets = []) text =
  let spec_text = spec_text ^ String.concat "" (List.map gadget_spec gadgets) in
  let text =
    String.concat "\n"
      (List.filter
         (fun l -> not (String.starts_with ~prefix:"resource {" (String.trim l)))
         (String.split_on_char '\n' text))
  in
  let f = Qec_text_input.parse text in
  let out =
    Sysc.compile ~maintain:true ~keep_ir:false ~opts:[] ~machine:(Sysc_machine.of_text machine_text)
      ~spec_text f
  in
  List.iter
    (fun needle ->
      check
        ("the staged compiler accepts: " ^ needle)
        (List.exists (fun l -> has l needle) out.Compile_output.report))
    [ "match the declared codes `Surface`, `YokedSurface2D_d3_w4`"; "C4 system calls:"; "C6 capacity:" ];
  Sys_render.render out.Compile_output.file

let replace_first text old by = Test_support.replace old by text
let line_with log needle = List.exists (fun l -> has l needle) log

let () =
  let fixture = match Sys.argv with [| _; f |] -> f | _ -> failwith "usage: stream_z FIXTURE.qec" in
  let yoked = (Qec_text_input.parse (Artifact_io.read_file fixture)).Qec_ast.codes in
  (* ---- the layout attribute ---- *)
  check "the attribute is read" (Code_layout.streams layout_text = [ ("Cold", "Scr") ]);
  let plain =
    String.concat ""
      (List.map
         (fun l -> l ^ "\n")
         [
           "Hot surface d=3 wires=[0, 2)";
           "Scr surface d=3 wires=[2, 3)";
           "Cold YokedSurface2D_d3_w4 d=12 wires=[3, 7)";
         ])
  in
  check "a line without the attribute has none" (Code_layout.streams plain = []);
  check "the attribute changes no family" (layout_of yoked layout_text = layout_of yoked plain);
  (* ---- the straight program: one window, two kept candidates ---- *)
  let file, r = run yoked straight in
  let log = r.Stream_accesses.log in
  List.iter (fun l -> print_endline ("  log: " ^ l)) log;
  check "one window rewritten, two candidates kept" (r.rewritten = 1 && r.kept = 2);
  check "the window is logged with its records"
    (line_with log "cold Cold wire 4, 2 leaves: rewritten: scratch wire 2, records c[6 .. +3)");
  check "the cold-only run is logged as kept"
    (line_with log "cold Cold wire 5, 1 leaves: kept: no hot operand in the run");
  check "the X read of a cold wire is logged as kept"
    (line_with log "cold wire 4: kept: a cold wire is read as X or Y");
  check "the header grew by the three records" (file.prog_bits = Some (Lit 9));
  let text = body_text file in
  print_endline text;
  Printf.printf "(%.1f s)\n%!" (Sys.time ());
  let expect =
    String.concat "\n"
      [
        "measure X q[2] -> c[6]";
        "when c[6]:";
        "  frame Z q[2]";
        "measure Z q[4] Z q[2] -> c[7]";
        "when c[7]:";
        "  frame X q[2]";
        "measure X q[0] Z q[2] -> c[0]";
        "when c[0]:";
        "  frame Z q[2]";
        "measure X q[2] -> c[8]";
        "when c[8]:";
        "  frame Z q[4]";
        "when c[8]:";
        "  frame Z q[2]";
        "measure Z q[0] Z q[1] -> c[1]";
        "measure Z q[5] -> c[2]";
        "measure X q[4] -> c[3]";
      ]
  in
  check "the rewritten body" (text = expect);
  check "the rewritten body re-parses to the same text"
    (let f2 =
       Qppm_parse.parse_file
         ("code surface d=3\nprogram[q: 7, c: 9]:\n"
         ^ String.concat "\n" (Ppmc.render_body 2 (Option.get file.prog_body))
         ^ "\n")
     in
     body_text f2 = text);
  (* the rewritten program validates, and the staged compiler accepts it *)
  let before = staged (lower yoked (parse yoked straight)) in
  let after = staged (lower yoked file) in
  Printf.printf "(%.1f s)\n%!" (Sys.time ());
  Printf.printf "straight: sysprog %d bytes before, %d after\n" (String.length before) (String.length after);
  (* ---- the loop: records indexed by the binder ---- *)
  let lfile, lr = run yoked looped in
  check "the loop window is rewritten once" (lr.rewritten = 1 && lr.kept = 0);
  check "its records are indexed by the binder" (line_with lr.log "per trip");
  check "the header grows by 3 per trip" (lfile.prog_bits = Some (Lit 19));
  print_endline (body_text lfile);
  ignore (staged (lower yoked lfile));
  (* ---- refusals ---- *)
  let kept_all name ?(layout = layout_text) src needle =
    let f, r = run yoked ~layout src in
    check (name ^ ": nothing rewritten") (r.rewritten = 0 && f.prog_body = (parse yoked src).prog_body);
    check (name ^ ": reported: " ^ needle) (line_with r.log needle)
  in
  kept_all "scratch touched"
    (program ~bits:4 "  measure Z data[2] -> c[0]\n  measure X data[0] Z data[4] -> c[1]\n")
    "may be touched by the source";
  kept_all "no stream-to" ~layout:plain straight "no family declares `stream-to=`";
  kept_all "X read" (program ~bits:2 "  measure X data[0] X data[4] -> c[0]\n") "read as X or Y";
  kept_all "parallel loop"
    (program ~bits:7 "  for 3 <= i__par < 7:\n    measure X data[0] Z data[i__par] -> c[i__par]\n")
    "runs its trips in parallel";
  kept_all "non-rectangular"
    (program ~bits:7 "  for 3 <= i < 5:\n    for i <= j < 6:\n      measure X data[0] Z data[j] -> c[j]\n")
    "mention the enclosing binder";
  kept_all "hot-only and cold-only"
    (program ~bits:3 "  measure Z data[0] Z data[1] -> c[0]\n  measure Z data[4] -> c[1]\n")
    "no hot operand";
  (* a gadget body of absolute wires is rewritten too: the records are one global register *)
  (let src =
     "code surface d=3\n\
      gadget hotcold():\n\
     \  measure X data[0] Z data[4] -> c[0]\n\
      program[q: 7, c: 2]:\n\
     \  hotcold()\n"
   in
   let f, r = run yoked src in
   check "a gadget body window is rewritten" (r.rewritten = 1 && r.calls = 0);
   check "its records follow the program's"
     (f.prog_bits = Some (Lit 5)
     && line_with r.log
          "gadget hotcold: cold Cold wire 4, 1 leaves: rewritten: scratch wire 2, records c[2 .. +3)");
   ignore (staged ~gadgets:[ "hotcold" ] (lower yoked f)));
  (match
     run yoked
       ~layout:
         "Hot surface d=3 wires=[0, 2)\n\
          Scr surface d=3 wires=[2, 3)\n\
          Cold YokedSurface2D_d3_w4 d=12 wires=[3, 7) stream-to=Nope\n"
       straight
   with
  | _ -> failwith "stream-z: an unknown scratch family was accepted"
  | exception Failure m -> check "an unknown scratch family is refused" (has m "no family `Nope`"));
  (* ---- the semantics: an independent density-matrix simulation of the PPM statements ---- *)
  let sim_layout =
    "Hot surface d=3 wires=[0, 1)\n\
     Scr surface d=3 wires=[1, 2)\n\
     Cold YokedSurface2D_d3_w4 d=12 wires=[2, 4) stream-to=Scr\n"
  in
  let sim_cases =
    [
      ( "straight run, the Z frame between two reads (phase kickback)",
        4,
        "  measure X data[0] Z data[2] -> c[0]\n\
        \  when c[0]:\n\
        \    frame Z data[2]\n\
        \  measure Z data[0] -> c[1]\n\
        \  measure X data[0] Z data[2] -> c[2]\n" );
      ( "an unconditional Z frame on the cold wire inside the run",
        3,
        "  measure X data[0] Z data[2] -> c[0]\n  frame Z data[2]\n  measure X data[0] Z data[2] -> c[1]\n" );
      ("a loop over the two cold wires", 4, "  for 2 <= i < 4:\n    measure X data[0] Z data[i] -> c[i]\n");
      ( "a nest, records by the row-major trip",
        1,
        "  for 2 <= i < 4:\n    for 0 <= j < 2:\n      measure X data[0] Z data[i] -> c[2*i + j]\n" );
    ]
  in
  let qubits = 4 and scratch = 1 in
  List.iter
    (fun (name, bits, body) ->
      let src = Printf.sprintf "code surface d=3\nprogram[q: 4, c: %d]:\n%s" bits body in
      let orig = parse yoked src in
      let file, r = run yoked ~layout:sim_layout src in
      check (name ^ ": rewritten") (r.rewritten = 1);
      let fresh i = i >= bits in
      let sim file rho = eval qubits [] (Option.get file.prog_body) [ { records = []; rho } ] in
      for _ = 1 to 3 do
        let rho = initial qubits [ scratch ] in
        check
          (name ^ ": the rewritten program is the original followed by a reset of the scratch wire")
          (same_channel ~fresh qubits [ scratch ] (sim orig rho) (sim file rho))
      done;
      Printf.printf "semantics: %s: equal over 3 random inputs\n" name)
    sim_cases;
  (* ---- general-basis move (a cold wire read as X, Y, Z and measured) ---- *)
  let move_cases =
    [
      (* name, bits, program text, gadgets, wires that differ after (reset in both), expected log *)
      ( "consumed in X and Y: a call reads the cold wire as X, Y and measures it",
        4,
        "  measure Z data[0] Z data[2] -> c[0]\n  stage(2) @ id()\n",
        "gadget stage(a):\n\
        \  measure X data[a] -> c[1]\n\
        \  measure Y data[a] -> c[2]\n\
        \  measure Z data[a] -> c[3]\n",
        [ 1; 2 ],
        "consumed (no move back)" );
      ( "not consumed: the call's last use is an X read, so the wire is moved back",
        3,
        "  measure Z data[0] Z data[2] -> c[0]\n  peek(2) @ id()\n",
        "gadget peek(a):\n\
        \  measure X data[a] -> c[1]\n\
        \  measure Z data[a] -> c[2]\n\
        \  measure X data[a] -> c[2]\n",
        [ 1 ],
        "moved back" );
      ( "consumed: Y read then a Z measurement, with a hot leaf after the call",
        3,
        "  measure Z data[0] Z data[2] -> c[0]\n  stage(2) @ id()\n  measure Z data[0] -> c[0]\n",
        "gadget stage(a):\n  measure Y data[a] -> c[1]\n  measure Z data[a] -> c[2]\n",
        [ 1; 2 ],
        "consumed (no move back)" );
      ( "a correction of the cold wire under a negated guard, between its reads",
        3,
        "  measure Z data[0] Z data[2] -> c[0]\n  when !c[0]:\n    frame X data[2]\n  stage(2) @ id()\n",
        "gadget stage(a):\n  measure Y data[a] -> c[1]\n  measure Z data[a] -> c[2]\n",
        [ 1; 2 ],
        "consumed (no move back)" );
      ( "a read of the cold wire under a negated guard, after the call that measures it",
        3,
        "  measure Z data[0] Z data[2] -> c[0]\n\
        \  stage(2) @ id()\n\
        \  when !c[0]:\n\
        \    measure Z data[2] -> c[2]\n",
        "gadget stage(a):\n  measure Y data[a] -> c[1]\n  measure Z data[a] -> c[2]\n",
        [ 1 ],
        "moved back" );
    ]
  in
  List.iter
    (fun (name, bits, body, gadgets, wires, expect) ->
      let src = Printf.sprintf "code surface d=3\n%sprogram[q: 4, c: %d]:\n%s" gadgets bits body in
      let orig = parse yoked src in
      let file, r = run yoked ~layout:sim_layout src in
      check (name ^ ": moved") (r.rewritten >= 1 && line_with r.log expect);
      let fresh i = i >= bits in
      let sim (f : qppm_file) rho =
        eval ~gadgets:f.gadgets qubits [] (Option.get f.prog_body) [ { records = []; rho } ]
      in
      for _ = 1 to 3 do
        let rho = initial qubits [ scratch ] in
        check
          (name ^ ": the moved program equals the original (cold wire and scratch aside)")
          (same_channel_reset ~fresh qubits wires (sim orig rho) (sim file rho))
      done;
      if gadgets <> "" then begin
        check (name ^ ": the call is shifted into the scratch family") (has (body_text file) "@ shift(");
        ignore (staged ~gadgets:[ "stage"; "peek" ] (lower yoked ~layout:sim_layout file))
      end;
      Printf.printf "semantics (move): %s: equal over 3 random inputs\n%!" name)
    move_cases;
  (* a mutant of the moved-back program: the move without the Z correction of the teleport is detected *)
  (let _, bits, body, gadgets, wires, _ = List.nth move_cases 1 in
   let src = Printf.sprintf "code surface d=3\n%sprogram[q: 4, c: %d]:\n%s" gadgets bits body in
   let orig = parse yoked src in
   let file, _ = run yoked ~layout:sim_layout src in
   let rec drop_z_frames = function
     | Cond (_, FrameP [ f ]) when f.kind = Z -> Nop
     | App (a, b) -> App (drop_z_frames a, drop_z_frames b)
     | p -> p
   in
   let mutant = { file with prog_body = Some (drop_z_frames (Option.get file.prog_body)) } in
   let rho = initial qubits [ scratch ] in
   let sim (f : qppm_file) =
     eval ~gadgets:f.gadgets qubits [] (Option.get f.prog_body) [ { records = []; rho } ]
   in
   check "mutant rejected: the move without the teleport's Z correction"
     (not (same_channel_reset ~fresh:(fun i -> i >= bits) qubits wires (sim orig) (sim mutant))));
  (* the scratch touched by the source: the move is refused, nothing rewritten *)
  kept_all "move: scratch touched" ~layout:sim_layout
    (Printf.sprintf
       "code surface d=3\n\
        program[q: 4, c: 2]:\n\
       \  measure Z data[1] -> c[0]\n\
       \  measure X data[0] X data[2] -> c[1]\n")
    "may be touched by the source";
  (* mutants of the first case: each must be detected by the same check *)
  let _, bits, body = List.hd sim_cases in
  let src = Printf.sprintf "code surface d=3\nprogram[q: 4, c: %d]:\n%s" bits body in
  let orig = parse yoked src in
  let file, _ = run yoked ~layout:sim_layout src in
  let rec drop pred = function
    | Cond (_, FrameP [ f ]) when pred f -> Nop
    | App (a, b) -> App (drop pred a, drop pred b)
    | p -> p
  in
  let mutate pred = { file with prog_body = Some (drop pred (Option.get file.prog_body)) } in
  let caught label (m : qppm_file) =
    let rho = initial qubits [ scratch ] in
    let sim file = eval qubits [] (Option.get file.prog_body) [ { records = []; rho } ] in
    check ("mutant rejected: " ^ label)
      (not (same_channel ~fresh:(fun i -> i >= bits) qubits [ scratch ] (sim orig) (sim m)))
  in
  caught "split without its X correction" (mutate (fun f -> f.kind = X));
  caught "erase without its Z correction on the cold wire" (mutate (fun f -> f.kind = Z && f.qubit = Lit 2));
  caught "split without its Z correction on the scratch wire"
    (mutate (fun f -> f.kind = Z && f.qubit = Lit 1));
  (* a rewrite that reroutes an X read of the cold wire is wrong: why only Z reads are windows *)
  let bad_orig =
    parse yoked "code surface d=3\nprogram[q: 4, c: 1]:\n  measure X data[0] X data[2] -> c[0]\n"
  in
  let xf w = { reg = Q; kind = X; qubit = Lit w; sel = None } in
  let bad =
    {
      bad_orig with
      prog_body =
        Some
          (seq_all
             [
               Ppm_transfer.split_z_at ~source:(Lit 2) ~destination:(Lit 1) ~record:(Lit 1);
               MeasP ([ xf 0; xf 1 ], { creg = C; cidx = Lit 0 });
               Ppm_transfer.erase_z_branch_at ~source:(Lit 2) ~destination:(Lit 1) ~record:(Lit 3);
             ]);
    }
  in
  let rho = initial qubits [ scratch ] in
  check "rerouting an X read is not the original (so only Z reads are windows)"
    (not
       (same_channel
          ~fresh:(fun i -> i >= 1)
          qubits [ scratch ]
          (eval qubits [] (Option.get bad_orig.prog_body) [ { records = []; rho } ])
          (eval qubits [] (Option.get bad.prog_body) [ { records = []; rho } ])));
  (* ---- calls: a gadget with absolute wire formals straddling Cold and Hot ---- *)
  let call_layout =
    "Cold YokedSurface2D_d3_w4 d=12 wires=[0, 4) stream-to=Hot[8, 12)\nHot surface d=3 wires=[4, 12)\n"
  in
  let cx_gadget measure = Printf.sprintf "gadget cx(n, cBase, tBase):\n  for 0 <= i < n:\n%s" measure in
  let plain_cx =
    cx_gadget
      "    measure Z q[cBase+i] X q[tBase+i] -> c[i]\n    when c[i]:\n      frame Z q[cBase+i] X q[tBase+i]\n"
  in
  let call_src gadget call = Printf.sprintf "code surface d=3\n%sprogram[q: 12, c: 4]:\n  %s\n" gadget call in
  let src = call_src plain_cx "cx(2, 1, 5) @ id()" in
  (* the straddling call is refused by the layout as it stands ... *)
  (match lower yoked ~layout:call_layout (parse yoked src) with
  | _ -> failwith "stream-z: the straddling call was lowered without the pass"
  | exception Lowering_context.Refuse1 m ->
      check "the layout refuses the straddling call" (has m "cannot establish a single code family")
  | exception Code_layout.Invalid m ->
      check "the layout refuses the straddling call" (has m "cannot establish a single code family"));
  (* ... and accepts it after it: split_z per cold wire, the call shifted into Hot, erase_z_branch *)
  let cfile, cr = run yoked ~layout:call_layout src in
  List.iter (fun l -> print_endline ("  log: " ^ l)) cr.log;
  check "the call is rewritten once" (cr.rewritten = 1 && cr.calls = 1 && cr.kept = 0);
  check "the call is relocated into Hot" (has (body_text cfile) "cx(2, 4, 1) @ shift(4)");
  check "three records per cold wire" (cfile.prog_bits = Some (Lit 10));
  print_endline (body_text cfile);
  let cqec = lower yoked ~layout:call_layout cfile in
  ignore (staged ~gadgets:[ "cx" ] cqec);
  (* G25 F30: with `local-rounds`, the round helper's calls inside the moved call name one block of the hot family,
     from the literals its one call passes (the formals and the data base), so its rounds stay unrouted *)
  (let text =
     String.concat "\n"
       (List.filter
          (fun l -> not (String.starts_with ~prefix:"resource {" (String.trim l)))
          (String.split_on_char '\n' cqec))
   in
   let out =
     Sysc.compile ~maintain:true ~keep_ir:false ~opts:[ "local-rounds"; "site-blocks" ]
       ~machine:(Sysc_machine.of_text machine_text)
       ~spec_text:(spec_text ^ gadget_spec "cx")
       (Qec_text_input.parse text)
   in
   let l2 = List.filter (fun l -> has l "L2 round blocks") out.Compile_output.report in
   check "the moved call's rounds are proved local"
     (List.exists (fun l -> has l "5 data calls inside a data family's extent" && has l "0 not proved") l2);
   check "no round helper keeps its routes" (not (List.exists (fun l -> has l "keeps every route") l2)));
  (* a stride formal, provably positive at the call *)
  let strided =
    "gadget cxs(n, cBase, cStride, tBase):\n\
    \  for 0 <= i < n:\n\
    \    measure Z q[cBase+cStride*i] X q[tBase+i] -> c[i]\n"
  in
  let _, sr = run yoked ~layout:call_layout (call_src strided "cxs(2, 1, 1, 5) @ id()") in
  check "a stride formal is a parameter, not a base" (sr.rewritten = 1);
  let kept_call name gadget call needle =
    let f, r = run yoked ~layout:call_layout (call_src gadget call) in
    check (name ^ ": nothing rewritten")
      (r.rewritten = 0 && f.prog_body = (parse yoked (call_src gadget call)).prog_body);
    check (name ^ ": reported: " ^ needle) (line_with r.log needle)
  in
  (* stride 0 reads one wire, which is one pattern of one wire: split once *)
  (let f0, r0 = run yoked ~layout:call_layout (call_src strided "cxs(2, 1, 0, 5) @ id()") in
   check "a stride of 0 splits the one wire once" (r0.rewritten = 1 && f0.prog_bits = Some (Lit 7)));
  (* a symbolic stride may be 0 or more: the wires are not provably distinct, the call is kept *)
  (let src = "params s\ncode surface d=3\n" ^ strided ^ "program[q: 12, c: 4]:\n  cxs(2, 1, s, 5) @ id()\n" in
   let f, r = run yoked ~layout:call_layout src in
   check "a symbolic stride keeps the call"
     (r.rewritten = 0
     && f.prog_body = (parse yoked src).prog_body
     && line_with r.log "not provably strictly increasing"));
  kept_call "the callee reads a cold wire as X"
    (cx_gadget "    measure X q[cBase+i] X q[tBase+i] -> c[i]\n")
    "cx(2, 1, 5) @ id()" "uses a cold wire as X";
  kept_call "the callee writes a cold wire"
    (cx_gadget "    measure Z q[cBase+i] X q[tBase+i] -> c[i]\n    when c[i]:\n      frame X q[cBase+i]\n")
    "cx(2, 1, 5) @ id()" "uses a cold wire as X";
  kept_call "the base formal is also a record index"
    (cx_gadget "    measure Z q[cBase+i] X q[tBase+i] -> c[cBase+i]\n")
    "cx(2, 1, 5) @ id()" "not relative to a base parameter";
  kept_call "a hot wire depends on the cold base"
    (cx_gadget "    measure Z q[cBase+i] X q[cBase+i+4] -> c[i]\n")
    "cx(2, 1, 5) @ id()" "depends on the cold base parameter";
  kept_call "two cold patterns"
    (cx_gadget "    measure Z q[cBase+i] Z q[cBase+i+1] X q[tBase+i] -> c[i]\n")
    "cx(1, 1, 5) @ id()" "several different cold wire patterns";
  (let scr_layout =
     "Cold YokedSurface2D_d3_w4 d=12 wires=[0, 4) stream-to=Scr\n\
      Scr surface d=3 wires=[4, 6)\n\
      Hot surface d=3 wires=[6, 12)\n"
   in
   let f, r = run yoked ~layout:scr_layout (call_src plain_cx "cx(2, 1, 7) @ id()") in
   check "a scratch family other than the hot family keeps the call"
     (r.rewritten = 0
     && f.prog_body = (parse yoked (call_src plain_cx "cx(2, 1, 7) @ id()")).prog_body
     && line_with r.log "no scratch range of Cold lies in Hot"));
  (* two hot families, one scratch range in each: each call is streamed through its own *)
  (let two_layout =
     "Pre surface d=3 wires=[0, 1)\n\
      Hot1 surface d=3 wires=[1, 5)\n\
      Cold YokedSurface2D_d3_w4 d=12 wires=[5, 9) stream-to=Hot1[3, 5) stream-to=Hot2[11, 13)\n\
      Hot2 surface d=3 wires=[9, 13)\n"
   in
   check "both stream-to attributes are read"
     (Code_layout.streams two_layout = [ ("Cold", "Hot1[3, 5)"); ("Cold", "Hot2[11, 13)") ]);
   (* a placed gadget is family-monomorphic: one copy per hot family *)
   let cxb = replace_first plain_cx "gadget cx(" "gadget cxb(" in
   let src =
     "code surface d=3\n" ^ plain_cx ^ cxb
     ^ "program[q: 13, c: 2]:\n  cx(1, 5, 1) @ id()\n  cxb(1, 6, 9) @ id()\n"
   in
   let f, r = run yoked ~layout:two_layout src in
   check "each call is streamed through the scratch range of its own hot family"
     (r.rewritten = 2 && r.calls = 2 && f.prog_bits = Some (Lit 8)
     && has (body_text f) "cx(1, 2, 0) @ shift(1)"
     && has (body_text f) "cxb(1, 2, 0) @ shift(9)");
   ignore (staged ~gadgets:[ "cx"; "cxb" ] (lower yoked ~layout:two_layout f)));
  (* ---- the call's semantics: the density-matrix simulation, with the gadget table ---- *)
  let sim_call_layout =
    "Cold YokedSurface2D_d3_w4 d=12 wires=[0, 2) stream-to=Hot[3, 5)\nHot surface d=3 wires=[2, 5)\n"
  in
  let shared_target =
    "gadget cxs(n, cBase, tBase):\n\
    \  for 0 <= i < n:\n\
    \    measure Z q[cBase+i] X q[tBase] -> c[i]\n\
    \    when c[i]:\n\
    \      frame Z q[cBase+i] X q[tBase]\n"
  in
  List.iter
    (fun (name, scr, call) ->
      let src = Printf.sprintf "code surface d=3\n%sprogram[q: 5, c: 4]:\n  %s\n" shared_target call in
      let orig = parse yoked src in
      let file, r = run yoked ~layout:sim_call_layout src in
      check (name ^ ": rewritten") (r.rewritten = 1 && r.calls = 1);
      let sim (f : qppm_file) rho =
        eval ~gadgets:f.gadgets 5 [] (Option.get f.prog_body) [ { records = []; rho } ]
      in
      for _ = 1 to 2 do
        let rho = initial 5 scr in
        check
          (name ^ ": the rewritten call is the original followed by a reset of the scratch wire")
          (same_channel ~fresh:(fun i -> i >= 4) 5 scr (sim orig rho) (sim file rho))
      done;
      Printf.printf "semantics: %s: equal over 2 random inputs\n%!" name)
    [
      ("a call on two cold wires", [ 3; 4 ], "cxs(2, 0, 2) @ id()");
      ("a call on the second cold wire", [ 3 ], "cxs(1, 1, 2) @ id()");
    ];
  (* ---- the Gidney2025 shape (cxCascade: Y-state injections, m records, frames; a loop of calls whose
     cold window moves with the loop binder), literal widths ---- *)
  let cascade =
    "gadget cxCascade(n, cStride, cBase, tStride, tBase):\n\
    \  for 0 <= i < n:\n\
    \    prepare |Y+> -> anc[3*i]\n\
    \    measure Z q[cBase+cStride*i] X q[i*tStride+tBase] Z anc[3*i] -> m[6*i]\n\
    \    measure X anc[3*i] -> m[6*i+1]\n\
    \    when m[6*i]:\n\
    \      frame Z q[cBase+cStride*i] X q[i*tStride+tBase]\n\
    \    when m[6*i+1]:\n\
    \      frame Z q[cBase+cStride*i] X q[i*tStride+tBase]\n\
    \    prepare |Y+> -> anc[3*i+1]\n\
    \    measure Z q[cBase+cStride*i] Z anc[3*i+1] -> m[6*i+2]\n\
    \    measure X anc[3*i+1] -> m[6*i+3]\n\
    \    when m[6*i+2]:\n\
    \      frame Z q[cBase+cStride*i]\n\
    \    when m[6*i+3]:\n\
    \      frame Z q[cBase+cStride*i]\n\
    \    frame Z q[cBase+cStride*i]\n\
    \    prepare |Y+> -> anc[3*i+2]\n\
    \    measure X q[i*tStride+tBase] Z anc[3*i+2] -> m[6*i+4]\n\
    \    measure X anc[3*i+2] -> m[6*i+5]\n\
    \    when m[6*i+4]:\n\
    \      frame X q[i*tStride+tBase]\n\
    \    when m[6*i+5]:\n\
    \      frame X q[i*tStride+tBase]\n\
    \    frame X q[i*tStride+tBase]\n"
  in
  let g25_layout =
    "Hot1 surface d=3 wires=[0, 8)\n\
     Cold YokedSurface2D_d3_w4 d=12 wires=[8, 20) stream-to=Hot2[40, 43)\n\
     Hot2 surface d=3 wires=[20, 43)\n"
  in
  let g25_src =
    "code surface d=3\n" ^ cascade
    ^ "gadget gLoop1():\n\
      \  for 0 <= j < 4:\n\
      \    cxCascade(3, 1, 8+j*3, 1, 24) @ id()\n\
       program[q: 43, c: 2]:\n\
      \  gLoop1() @ id()\n"
  in
  let gfile, gr = run yoked ~layout:g25_layout g25_src in
  List.iter (fun l -> print_endline ("  log: " ^ l)) gr.log;
  check "the cascade call inside the gadget's loop is rewritten once"
    (gr.rewritten = 1 && gr.calls = 1 && gr.kept = 0);
  check "its records are three per cold wire, per trip of the loop"
    (gr.records = [ Lit 36 ] && gfile.prog_bits = Some (Lit 38));
  let gl1 = List.find (fun (g : gadget) -> g.gname = "gLoop1") gfile.gadgets in
  print_endline (render gl1.gbody);
  check "the cascade is called shifted into Hot2, its bases relative to it"
    (has (render gl1.gbody) "cxCascade(3, 1, 20, 1, 4) @ shift(20)");
  (match lower yoked ~layout:g25_layout (parse yoked g25_src) with
  | _ -> failwith "stream-z: the Gidney-shaped straddle was lowered without the pass"
  | exception Lowering_context.Refuse1 m ->
      check "the layout refuses the Gidney-shaped straddle" (has m "cannot establish a single code family")
  | exception Code_layout.Invalid m ->
      check "the layout refuses the Gidney-shaped straddle" (has m "cannot establish a single code family"));
  ignore (staged ~gadgets:[ "cxCascade"; "gLoop1" ] (lower yoked ~layout:g25_layout gfile));
  (* the same call with the cold wire read as X by the callee (an extra frame) stays refused *)
  (let bad = cascade ^ "gadget gBad():\n  for 0 <= j < 4:\n    cxCascade(3, 1, 8+j*3, 1, 24) @ id()\n" in
   ignore bad;
   let bad_cascade =
     replace_first cascade "frame Z q[cBase+cStride*i]\n    prepare |Y+> -> anc[3*i+2]"
       "frame X q[cBase+cStride*i]\n    prepare |Y+> -> anc[3*i+2]"
   in
   let src =
     "code surface d=3\n" ^ bad_cascade
     ^ "gadget gLoop1():\n\
       \  for 0 <= j < 4:\n\
       \    cxCascade(3, 1, 8+j*3, 1, 24) @ id()\n\
        program[q: 43, c: 2]:\n\
       \  gLoop1() @ id()\n"
   in
   let f, r = run yoked ~layout:g25_layout src in
   check "a cascade that writes the cold wire (X frame) is kept"
     (r.rewritten = 0
     && line_with r.log "uses a cold wire as X"
     && (List.find (fun (g : gadget) -> g.gname = "gLoop1") f.gadgets).gbody
        = (List.find (fun (g : gadget) -> g.gname = "gLoop1") (parse yoked src).gadgets).gbody));
  (* a call argument with a conditional (the Gidney cascade's `if w1 < m - j*w1 then w1 else m - j*w1`):
     the window is rewritten with an upper bound for its slots and no fact left unproved *)
  (let src =
     "code surface d=3\n" ^ plain_cx
     ^ "gadget gl():\n\
       \  for 0 <= j < 4:\n\
       \    cx((if 3 < 12-j*3 then 3 else 12-j*3), 8+j*3, 24) @ id()\n\
        program[q: 43, c: 2]:\n\
       \  gl() @ id()\n"
   in
   let f, r = run yoked ~layout:g25_layout src in
   check "a conditional bound: the call is rewritten" (r.rewritten = 1 && r.calls = 1 && r.kept = 0);
   check "its slot stride is the bound 3 per cold wire, 36 in all"
     (r.records = [ Lit 36 ] && f.prog_bits = Some (Lit 38));
   check "the cold span fits the scratch range without an obligation" (r.obligations = []);
   let gl = List.find (fun (g : gadget) -> g.gname = "gl") f.gadgets in
   check "the call is shifted into Hot2" (has (render gl.gbody) "@ shift(20)");
   (* The layout's path-sensitive bounds place the conditional loops, so the rewritten
      program lowers and the staged compiler accepts it *)
   ignore (staged ~gadgets:[ "cx"; "gl" ] (lower yoked ~layout:g25_layout f)));
  (* A conditional-bounded loop reaching the scratch range is detected path-sensitively, one
     that stops below it is proved clear *)
  (let src wire =
     "code surface d=3\n" ^ plain_cx
     ^ "gadget gl():\n\
       \  for 0 <= j < 4:\n\
       \    for 0 <= i < (if 3 < 12-j*3 then 3 else 12-j*3):\n\
       \      measure Z q[" ^ wire
     ^ "] -> c[0]\n          cx(3, 8+j*3, 24) @ id()\nprogram[q: 43, c: 2]:\n  gl() @ id()\n"
   in
   let _, clear = run yoked ~layout:g25_layout (src "30+i") in
   check "a conditional loop below the scratch range is clear of it"
     (not (line_with clear.log "may be touched by the source"));
   let _, reaches = run yoked ~layout:g25_layout (src "38+i") in
   check "a conditional loop reaching the scratch range (38 + 2 = 40) is refused"
     (line_with reaches.log "may be touched by the source" && reaches.rewritten = 0));
  (* The scratch endpoints follow `--specialize` like the layout's.  Hot2 = [20, top),
     scratch [top - 3, top); the source reads wires 20 + i only. *)
  (let sym_layout =
     "Hot1 surface d=3 wires=[0, 8)\n\
      Cold YokedSurface2D_d3_w4 d=12 wires=[8, 20) stream-to=Hot2[top - 3, top)\n\
      Hot2 surface d=3 wires=[20, top)\n"
   in
   let src =
     "params top\ncode surface d=3\n" ^ plain_cx
     ^ "gadget gl():\n  for 0 <= j < 4:\n    cx(3, 8+j*3, 24) @ id()\nprogram[q: top, c: 2]:\n  gl() @ id()\n"
   in
   let file = parse yoked src in
   let lay = layout_of yoked sym_layout in
   let streams = Code_layout.streams sym_layout in
   let _, unbound = Stream_z.apply ~layout:(Some lay) ~streams file in
   check "symbolic scratch endpoints with no binding: the source may touch the range, every candidate is kept"
     (unbound.rewritten = 0 && line_with unbound.log "may be touched by the source");
   let b = [ ("top", 43) ] in
   let _, bound = Stream_z.apply ~bindings:b ~layout:(Some (Code_layout.specialize b lay)) ~streams file in
   check "the scratch endpoints follow --specialize: the range [40, 43) is untouched and the call is streamed"
     (bound.rewritten = 1 && bound.calls = 1));
  (* a mutant of the relocated call: the split without its X correction is rejected by the same check *)
  (let src =
     Printf.sprintf "code surface d=3\n%sprogram[q: 5, c: 4]:\n  cxs(2, 0, 2) @ id()\n" shared_target
   in
   let orig = parse yoked src in
   let file, _ = run yoked ~layout:sim_call_layout src in
   let rec drop_frames pred = function
     | Cond (_, FrameP [ f ]) when pred f -> Nop
     | App (a, b) -> App (drop_frames pred a, drop_frames pred b)
     | ForRange (v, l, h, b) -> ForRange (v, l, h, drop_frames pred b)
     | p -> p
   in
   let sim (f : qppm_file) rho =
     eval ~gadgets:f.gadgets 5 [] (Option.get f.prog_body) [ { records = []; rho } ]
   in
   let rho = initial 5 [ 3; 4 ] in
   let mutant =
     { file with prog_body = Some (drop_frames (fun f -> f.kind = X) (Option.get file.prog_body)) }
   in
   check "mutant rejected: the relocated call without the split's X correction"
     (not (same_channel ~fresh:(fun i -> i >= 4) 5 [ 3; 4 ] (sim orig rho) (sim mutant rho))));
  (* ---- the transfer compositions print what they always printed ---- *)
  let factor kind w = { reg = Q; kind; qubit = Lit w; sel = None } in
  let rec_ k = { creg = C; cidx = Lit k } in
  let old_split s d b =
    seq_all
      [
        MeasP ([ factor X d ], rec_ b);
        Cond (rec_ b, FrameP [ factor Z d ]);
        MeasP ([ factor Z s; factor Z d ], rec_ (b + 1));
        Cond (rec_ (b + 1), FrameP [ factor X d ]);
      ]
  in
  let old_erase s d b =
    seq_all
      [
        MeasP ([ factor X d ], rec_ b);
        Cond (rec_ b, FrameP [ factor Z s ]);
        Cond (rec_ b, FrameP [ factor Z d ]);
      ]
  in
  check "split_z is unchanged"
    (Ppm_transfer.split_z ~qubits:3 ~source:0 ~destination:2 ~record_base:4 = old_split 0 2 4);
  check "erase_z_branch is unchanged"
    (Ppm_transfer.erase_z_branch ~qubits:3 ~source:2 ~destination:0 ~record_base:7 = old_erase 2 0 7);
  print_endline
    "stream-z: layout attribute, window rewrite and log, loops, refusals, validation, staged compile and the \
     density-matrix semantics passed"
