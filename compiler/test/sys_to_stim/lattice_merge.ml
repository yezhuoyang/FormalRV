(* `lattice-surgery`: canonical merges of d = 3 rotated surface-code blocks lowered to the seam strip and the
   bus (Expand_lattice.expand_lattice_merge, docs/design/STIM_LER_EXPORT.md "Lattice surgery").

   Cases: a ZZ merge (the strip; blocks named by parameters, distinct by the canonical product's
   `blocks=distinct`), a Z̄·X̄ merge (the strip, B turned by H), a Z̄Z̄Z̄ merge and an X̄Z̄Z̄ merge (the bus;
   the X factor turned), and a family X̄_0 · PROD X̄_(1+i) over three members selected by the bits of a
   parameter (the bus, a member not read keeping its near edge), run with every member, none, and two.
   And a CNOT by merges (Horsman et al.): a port block in |+>, Z̄_c Z̄_p, X̄_p X̄_t (the port first), Z̄_p
   read, the corrections as frames at the end. The ZZ split leaves a Z̄ byproduct on the port before the
   XX merge, which flips that merge's product: the harness must carry the frame through the round
   units' ladders to the seam checks for the control's X̄ to come out constant. The same CNOT under
   `defer-frames` and `early-readouts`: the byproduct is held and folded into the second merge's outcome,
   so no guard stands between the two merges, and the logical action is the same.

   Checked for each: the listing compiles (C2 checks the round units' rows as window rows; L2 counts the
   blocks' merged rounds; L3 the bands); the round units replace the canonical ladder (no CZ from a check
   qubit onto the logical rows); run through the program harness, the detectors are complete in both basis
   patterns, each block's logical is constant up to the hidden bits, the product reads the blocks it
   measures and each conserved joint logical its two.  Stim's shortest graph-like logical error of each
   listing is d (3, and 5 with LATTICE_D=5), where the canonical ladder's is 1 (measured by hand with
   LATTICE_STIM_OUT=DIR, which writes the circuits; Stim is not a dependency of the tests). *)
open Formalrv_compile

let check label ok =
  if not ok then (
    Printf.printf "FAIL lattice merge: %s\n" label;
    exit 1)

(* LATTICE_D=5 compiles and runs the cases at another distance (by hand, for Stim) *)
let d = match Sys.getenv_opt "LATTICE_D" with Some v -> int_of_string v | None -> 3
let code = Code.rotated_surface d
let n = code.Code.n

let row (o : Code.oper) =
  String.concat "" (List.map (fun (i, p) -> Printf.sprintf "%s[%d]" (Code.pauli_pretty p) i) o.Code.sites)

let per = List.length code.Code.stabs

let template k =
  Printf.sprintf
    "  merged%d = canonical_product base=Surface factors=%d requires=commuting_factors(P) \
     blocks=distinct(family,block) n=sum(n)+1 k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 \
     checks=(base_checks,P*X[a],X[a]) check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) \
     check_prepare=|+> check_read=X split=Z"
    k k

(* a program of [blocks] data blocks (and [ports] port blocks) whose body is [body], under [params] *)
let qec ?(ports = 0) ~params ~blocks body =
  String.concat "\n"
    ((if params = [] then []
      else
        [
          "params  " ^ String.concat ", " (List.map fst params);
          "witness " ^ String.concat ", " (List.map (fun (p, v) -> Printf.sprintf "%s=%d" p v) params);
          "";
        ])
    @ [ "codes:"; Printf.sprintf "  Surface [[%d,1,%d]]:" n d ]
    @ List.map (fun o -> "    stab    " ^ row o) code.Code.stabs
    @ [ "    logX[0] " ^ row (List.hd code.Code.log_x); "    logZ[0] " ^ row (List.hd code.Code.log_z) ]
    @ List.map template [ 1; 2; 3 ]
    @ [
        "";
        Printf.sprintf
          "program[LogicData: %d, c: %d, ancilla: %d] (Surface[%d] LogicData, Surface[%d] LogicalAncilla):"
          blocks
          (max 48 ((6 * d) + 2))
          (max 600 ((4 * d * per) + (8 * d) + 10))
          blocks ports;
      ]
    @ body @ [ "" ])

(* a fixed-factor merge [k] blocks wide of the literal blocks [0, k) *)
let merge_body ~k ~factors ~band =
  [
    "  alloc ancilla[0,1)";
    "  prepare |+> -> ancilla[0,1)";
    Printf.sprintf "  alloc ancilla[1,%d)" ((2 * d) + 1);
    Printf.sprintf
      "  merged%d M = merge %s with ancilla[0,1) checks ancilla[1,%d) -> c[0,%d) commuting=proved" k factors
      ((2 * d) + 1)
      (2 * d);
    Printf.sprintf "  extract M[0][0] rounds=%d using ancilla[%d,%s) -> syndrome[0,%s)" d
      ((2 * d) + 1)
      (band ((2 * d) + 1))
      (band 0);
    Printf.sprintf "  decode rounds=%d syndrome[0,%s)" d (band 0);
    Printf.sprintf "  decode rounds=%d c[0,%d)" d (2 * d);
  ]

let rec ops : Sys_ast.prog -> Sys_ast.op list = function
  | Sys_ast.Skip | Sys_ast.Call _ -> []
  | Sys_ast.Op o -> [ o ]
  | Sys_ast.Seq (a, b) -> ops a @ ops b
  | Sys_ast.ForRange (_, _, _, _, b) | Sys_ast.Guard (_, b) | Sys_ast.GuardNot (_, b) -> ops b
  | Sys_ast.Case (_, arms) -> List.concat_map (fun (_, b) -> ops b) arms

let machine_text =
  Artifact_io.read_file
    (Test_support.repo "FormalRV/Audit/GidneyEkera2021/Resource/Inputs/RuntimeGap/paper_title.machine")

let spec_text =
  "spec program:\n\
  \  resource { qubits_min: 1 total, qubits: 100000 total, runtime_min: 1 ns, runtime: 100000000000 ns }\n"

let out_dir = Sys.getenv_opt "LATTICE_STIM_OUT"

(* compile [text]; check its units of [prefix] and C2; run each experiment (block bases, joint logicals,
   outcomes, the observables' expected reads) under [bindings] *)
let rec guards_between_units ~prefix (p : Sys_ast.prog) : (bool * bool) list =
  match p with
  | Sys_ast.Call (n, _, _) when String.starts_with ~prefix n -> [ (true, false) ]
  | Sys_ast.Guard _ | Sys_ast.GuardNot _ -> [ (false, true) ]
  | Sys_ast.Seq (a, b) -> guards_between_units ~prefix a @ guards_between_units ~prefix b
  | Sys_ast.ForRange (_, _, _, _, b) -> guards_between_units ~prefix b
  | _ -> []

let case ?(opts = [ "lattice-surgery" ]) ?(no_guard_between = false) name ~prefix ~units text experiments =
  (match Sys.getenv_opt "LATTICE_QEC_DUMP" with
  | Some dir ->
      Out_channel.with_open_bin (Filename.concat dir (name ^ ".qec")) (fun oc -> output_string oc text)
  | None -> ());
  let out =
    Sysc.compile ~maintain:false ~keep_ir:false ~opts ~machine:(Sysc_machine.of_text machine_text) ~spec_text
      (Qec_text_input.parse text)
  in
  let gadgets = out.Compile_output.file.Sys_ast.gadgets in
  let mine = List.filter (fun (g : Sys_ast.gadget) -> String.starts_with ~prefix g.Sys_ast.gname) gadgets in
  if Sys.getenv_opt "LATTICE_COUNT" = Some "1" then Printf.printf "%s: %d units\n" name (List.length mine);
  check
    (Printf.sprintf "%s: %d round units of %s (%d)" name units prefix (List.length mine))
    (Sys.getenv_opt "LATTICE_COUNT" = Some "1" || List.length mine = units);
  check
    (name ^ ": no CZ ladder onto the logical rows")
    (not
       (List.exists
          (fun (o : Sys_ast.op) -> o.Sys_ast.kind = Sys_ast.Gate2q "CZ")
          (ops out.Compile_output.file.Sys_ast.body)));
  check
    (name ^ ": C2 accepts the round units' rows")
    (List.exists (fun l -> String.starts_with ~prefix:"C2 templates" l) out.Compile_output.report);
  if no_guard_between then begin
    let marks = guards_between_units ~prefix out.Compile_output.file.Sys_ast.body in
    let rec after_unit seen_unit = function
      | [] -> []
      | (true, _) :: rest -> after_unit true rest
      | (_, true) :: rest -> (if seen_unit then [ rest ] else []) @ after_unit seen_unit rest
      | _ :: rest -> after_unit seen_unit rest
    in
    check
      (name ^ ": no guard between two merges' round units")
      (List.for_all (fun rest -> not (List.exists fst rest)) (after_unit false marks))
  end;
  (* through the printed text, as the exporter reads listings *)
  let parsed = Sys_text_input.parse (Sys_render.render out.Compile_output.file) in
  let machine =
    if parsed.machine <> [] then parsed.machine
    else (Sys_text_input.parse (machine_text ^ "\nprogram:\n")).machine
  in
  let bound =
    Noise_profile.bind
      (Noise_profile.read (Test_support.repo "compiler/test/fixtures/sys_stim/si1000.noise"))
      ~machine
  in
  List.iter
    (fun (label, bindings, bases, logicals, outcomes, reads) ->
      let blocks = List.mapi (fun b basis -> { Program_harness.base = b * n; code; basis }) bases in
      let built =
        Program_harness.build parsed.file ~machine ~tables:parsed.tables ~bindings
          { Program_harness.call = None; blocks; logicals; outcomes; maintain = false }
      in
      let text, s =
        Noisy_circuit.build bound built.expanded ~observables:built.observables ~role_of:built.role_of
      in
      let what = Printf.sprintf "%s %s" name label in
      check
        (Printf.sprintf "%s: complete (%d of %d)" what s.detectors s.detector_space)
        (s.detectors = s.detector_space);
      check (Printf.sprintf "%s: the observables read their bits" what) (s.observable_reads = reads);
      match out_dir with
      | Some dir ->
          Out_channel.with_open_bin
            (Filename.concat dir (Printf.sprintf "%s_%s.stim" name label))
            (fun oc -> output_string oc text)
      | None -> ())
    experiments;
  Printf.printf "lattice merge: %s compiled, %d experiments complete\n" name (List.length experiments)

(* a merge of [fa] and [fb] and its split: its port qubit at ancilla [h], its outcomes at c[cbase, +2d),
   its blocks' syndromes at syndrome[sbase, +2 d per) *)
let merge_split ~h ~cbase ~sbase fa fb =
  let chk = h + 1 and work = h + 1 + (2 * d) and r = 2 * d * per in
  [
    Printf.sprintf "  alloc ancilla[%d,%d)" h (h + 1);
    Printf.sprintf "  prepare |+> -> ancilla[%d,%d)" h (h + 1);
    Printf.sprintf "  alloc ancilla[%d,%d)" chk work;
    Printf.sprintf
      "  merged2 M%d = merge %s %s with ancilla[%d,%d) checks ancilla[%d,%d) -> c[%d,%d) commuting=proved"
      cbase fa fb h (h + 1) chk work cbase
      (cbase + (2 * d));
    Printf.sprintf "  extract M%d[0][0] rounds=%d using ancilla[%d,%d) -> syndrome[%d,%d)" cbase d work
      (work + r) sbase (sbase + r);
    Printf.sprintf "  decode rounds=%d syndrome[%d,%d)" d sbase (sbase + r);
    Printf.sprintf "  decode rounds=%d c[%d,%d)" d cbase (cbase + (2 * d));
    Printf.sprintf "  %s %s = split M%d" fa fb cbase;
  ]

let z = Memory_harness.Z
and x = Memory_harness.X

let c0 = [ [ ("c", 0) ] ]

let () =
  (* the strip: ZZ of two blocks named by parameters *)
  case "zz" ~prefix:"seamRound" ~units:3
    (qec
       ~params:[ ("a", 0); ("b", 1) ]
       ~blocks:2
       [
         "  alloc ancilla[0,1)";
         "  prepare |+> -> ancilla[0,1)";
         Printf.sprintf "  alloc ancilla[1,%d)" ((2 * d) + 1);
         Printf.sprintf
           "  merged2 M = merge Z[LogicData[a][0]] Z[LogicData[b][0]] with ancilla[0,1) checks ancilla[1,%d) \
            -> c[0,%d) commuting=proved"
           ((2 * d) + 1)
           (2 * d);
         Printf.sprintf
           "  extract M[0][0] rounds=%d using ancilla[%d,%d*(1 - (1 - (a - b + (b - a)))) + %d) -> \
            syndrome[0,%d*(1 - (1 - (a - b + (b - a)))) + %d)"
           d
           ((2 * d) + 1)
           (d * per)
           ((d * per) + (2 * d) + 1)
           (d * per) (d * per);
         Printf.sprintf "  decode rounds=%d syndrome[0,%d*(1 - (1 - (a - b + (b - a)))) + %d)" d (d * per)
           (d * per);
         Printf.sprintf "  decode rounds=%d c[0,%d)" d (2 * d);
         "  Z[LogicData[a][0]] Z[LogicData[b][0]] = split M";
       ])
    [
      ("Z", [], [ z; z ], [], c0, [ [ 0 ]; [ 1 ]; [ 0; 1 ] ]);
      ("X", [], [ x; x ], [ [ 0; 1 ] ], [], [ [ 0; 1 ] ]);
    ];
  (* the strip: Z̄·X̄, B turned *)
  let band k off = string_of_int ((k * d * per) + off) in
  case "zx" ~prefix:"seamRound" ~units:1
    (qec ~params:[] ~blocks:2
       (merge_body ~k:2 ~factors:"Z[LogicData[0][0]] X[LogicData[1][0]]" ~band:(band 2)
       @ [ "  Z[LogicData[0][0]] X[LogicData[1][0]] = split M" ]))
    [
      ("ZX", [], [ z; x ], [], c0, [ [ 0 ]; [ 1 ]; [ 0; 1 ] ]);
      ("XZ", [], [ x; z ], [ [ 0; 1 ] ], [], [ [ 0; 1 ] ]);
    ];
  (* the bus: Z̄Z̄Z̄ *)
  case "zzz" ~prefix:"busRound" ~units:3
    (qec ~params:[] ~blocks:3
       (merge_body ~k:3 ~factors:"Z[LogicData[0][0]] Z[LogicData[1][0]] Z[LogicData[2][0]]" ~band:(band 3)
       @ [ "  Z[LogicData[0][0]] Z[LogicData[1][0]] Z[LogicData[2][0]] = split M" ]))
    [
      ("Z", [], [ z; z; z ], [], c0, [ [ 0 ]; [ 1 ]; [ 2 ]; [ 0; 1; 2 ] ]);
      ("X", [], [ x; x; x ], [ [ 0; 1 ]; [ 0; 2 ] ], [], [ [ 0; 1 ]; [ 0; 2 ] ]);
    ];
  (* the bus: X̄Z̄Z̄, the X factor turned *)
  case "xzz" ~prefix:"busRound" ~units:3
    (qec ~params:[] ~blocks:3
       (merge_body ~k:3 ~factors:"X[LogicData[0][0]] Z[LogicData[1][0]] Z[LogicData[2][0]]" ~band:(band 3)
       @ [ "  X[LogicData[0][0]] Z[LogicData[1][0]] Z[LogicData[2][0]] = split M" ]))
    [
      ("XZZ", [], [ x; z; z ], [], c0, [ [ 0 ]; [ 1 ]; [ 2 ]; [ 0; 1; 2 ] ]);
      ("ZXX", [], [ z; x; x ], [ [ 0; 1 ]; [ 0; 2 ] ], [], [ [ 0; 1 ]; [ 0; 2 ] ]);
    ];
  (* the bus of a family: X̄_0 and the members X̄_(1+i) whose bit i of m is 1 *)
  let members = 3 in
  case "fan" ~prefix:"busRound" ~units:5
    (qec
       ~params:[ ("m", 5) ]
       ~blocks:(1 + members)
       [
         "  alloc ancilla[0,1)";
         "  prepare |+> -> ancilla[0,1)";
         Printf.sprintf "  alloc ancilla[1,%d)" ((2 * d) + 1);
         Printf.sprintf
           "  merged1 M = merge X[LogicData[0][0]] * PROD i from 0 to %d if m/2^i%%2 . X[LogicData[1 + \
            i][0]] with ancilla[0,1) checks ancilla[1,%d) -> c[0,%d) commuting=proved"
           members
           ((2 * d) + 1)
           (2 * d);
         Printf.sprintf "  extract M[0][0] rounds=%d using ancilla[%d,%s) -> syndrome[0,%s)" d
           ((2 * d) + 1)
           (band (1 + members) ((2 * d) + 1))
           (band (1 + members) 0);
         Printf.sprintf "  decode rounds=%d syndrome[0,%s)" d (band (1 + members) 0);
         Printf.sprintf "  decode rounds=%d c[0,%d)" d (2 * d);
         "  X[LogicData[0][0]] = split M";
       ])
    (List.concat_map
       (fun mask ->
         let read =
           List.filter (fun i -> mask land (1 lsl (i - 1)) <> 0) (List.init members (fun i -> i + 1))
         in
         let all = List.init (1 + members) Fun.id in
         (* in Z, the first block's logical joined with each member read, and each member not read alone *)
         let joints = List.map (fun i -> if List.mem i read then [ 0; i ] else [ i ]) (List.tl all) in
         [
           ( Printf.sprintf "m%d_X" mask,
             [ ("m", mask) ],
             List.map (fun _ -> x) all,
             [],
             c0,
             List.map (fun i -> [ i ]) all @ [ 0 :: read ] );
           (Printf.sprintf "m%d_Z" mask, [ ("m", mask) ], List.map (fun _ -> z) all, joints, [], joints);
         ])
       [ 5; 7; 0 ]);
  (* a CNOT from block 0 to block 1 by two merges through a port block *)
  let r = 2 * d * per in
  let p = "Z[LogicalAncilla[0][0]]" and px = "X[LogicalAncilla[0][0]]" in
  let cnot_text () =
    qec ~ports:1 ~params:[] ~blocks:2
      ([ "  alloc LogicalAncilla[0,1)"; "  prepare |+> -> LogicalAncilla[0,1)" ]
      @ merge_split ~h:0 ~cbase:0 ~sbase:0 "Z[LogicData[0][0]]" p
      @ merge_split ~h:(1 + (2 * d) + r) ~cbase:(2 * d) ~sbase:r px "X[LogicData[1][0]]"
      @ [
          Printf.sprintf "  measure %s -> c[%d,%d)" p (4 * d) (5 * d);
          Printf.sprintf "  decode rounds=1 c[%d,%d)" (4 * d) (5 * d);
          Printf.sprintf "  frame on c[%d,%d) X[LogicData[1][0]]" ((2 * d) - 2) (2 * d);
          Printf.sprintf "  frame on c[%d,%d) X[LogicData[1][0]]" (4 * d) (5 * d);
          Printf.sprintf "  frame on c[%d,%d) Z[LogicData[0][0]]" ((4 * d) - 2) (4 * d);
        ])
  in
  case "cnot" ~prefix:"seamRound" ~units:2 (cnot_text ())
    [ ("Z", [], [ z; z ], [], [], [ [ 0 ]; [ 0; 1 ] ]); ("X", [], [ x; x ], [], [], [ [ 0; 1 ]; [ 1 ] ]) ];
  case "cnot_defer" ~prefix:"seamRound" ~units:2
    ~opts:[ "lattice-surgery"; "defer-frames"; "early-readouts" ]
    ~no_guard_between:true (cnot_text ())
    [ ("Z", [], [ z; z ], [], [], [ [ 0 ]; [ 0; 1 ] ]); ("X", [], [ x; x ], [], [], [ [ 0; 1 ]; [ 1 ] ]) ]
