(* Lattice surgery's seam strip (Seam_surgery, docs/design/STIM_LER_EXPORT.md "Lattice surgery").

   Algebra: built from the declaration and certified for Z and X products of two rotated surface-code patches
   at d = 3, 5, 7 (one new check per strip face, one byproduct line), for one patch's logical alone (no
   byproduct), and for a product of two letters (B in the code's Hadamard view).

   Circuit: the merged rounds as a program, run through the program harness (Program_harness, the
   exporter's stabilizer tracker): blocks A at data[0, n) and B at data[n, 2n) prepared with hidden logical
   bits, the strip prepared in the other letter's basis, d merged rounds (each row a check circuit, laddered
   hook-safe in merged coordinates: rows of the product's letter last across that letter's logical), the
   product of each round as a record parity, the strip read in the other basis, L̄_A in the frame on the
   byproduct line's outcome.  Checked, for the Z product at d = 3, 5: in the Z basis the detectors are
   complete, each block's logical reads its own bit and the first product reads both; in the X basis, with
   the joint logical as the observable, complete and reading both bits.  With SEAM_STIM_OUT=DIR the circuits
   are written there, for Stim's distance. *)
open Formalrv_compile
module A = Sys_ast

let check name ok = if not ok then failwith ("seam_surgery: " ^ name)

let rec find_root dir =
  if Sys.file_exists (Filename.concat dir "FormalRV.lean") then dir
  else
    let parent = Filename.dirname dir in
    if parent = dir then failwith "seam_surgery: repository root not found" else find_root parent

let lit n = Gexpr.Lit n
let seq l = List.fold_left (fun a b -> A.Seq (a, b)) A.Skip l
let op ?(at = 0) ?(writes = []) ?(reads = []) sites kind = A.Op (A.mk ~at:(lit at) ~sites ~writes ~reads kind)
let data q = A.site_at A.RData (lit q)
let anc q = A.site_at A.RAnc (lit q)
let band reg base len = { A.rreg = reg; rbase = base; rlen = lit len }

(* The merged rounds of [t] as a program body (sequential), and its tables. *)
let program (t : Seam_surgery.t) ~(g1 : int) ~(g2 : int) ~(meas : int) ~(reset : int) : A.prog * (string * int array) list =
  let n = t.Seam_surgery.code.Code.n and w = t.Seam_surgery.w in
  let rows = t.Seam_surgery.rows in
  ignore n;
  let nr = Array.length rows in
  let letter = t.Seam_surgery.letter in
  let o = Seam_surgery.other letter in
  (* merged index -> site *)
  let site q = if q < 2 * n then data q else anc (q - (2 * n)) in
  let chk k = anc (w + k) in
  let clock = ref 0 in
  let at d = let a = !clock in clock := !clock + d; a in
  let strip_prep =
    List.init w (fun j -> op ~at:0 [ anc j ] (A.RequestAncilla (lit 1)))
    @ (if o = Code.PX then List.init w (fun j -> op ~at:reset [ anc j ] (A.Gate1q "H")) else []) in
  clock := reset + g1;
  (* a row's ladder, hook-safe in merged coordinates *)
  let order (h : Code.oper) =
    let key q = let u, v = t.Seam_surgery.coords q in if Code.uniform_kind h = Some letter then (v, u) else (u, v) in
    List.sort (fun a b -> compare (key a) (key b)) (List.map fst h.Code.sites) in
  (* times are taken in program order: every list below is built with explicit lets *)
  let row_circuit r k (h : Code.oper) =
    let xrow = Code.uniform_kind h = Some Code.PX in
    let req = op ~at:(at reset) [ chk k ] (A.RequestAncilla (lit 1)) in
    let pre = if xrow then [ op ~at:(at g1) [ chk k ] (A.Gate1q "H") ] else [] in
    let gates = List.fold_left (fun acc q ->
        let tq = at g2 in
        acc @ [ (if xrow then op ~at:tq [ chk k; site q ] (A.Gate2q "CNOT")
                 else op ~at:tq [ site q; chk k ] (A.Gate2q "CNOT")) ]) [] (order h) in
    let tm = at meas in
    let m = op ~at:tm ~writes:[ band A.CSyn (lit ((r * nr) + k)) 1 ] [ chk k ] (A.Measure (if xrow then A.BX else A.BZ)) in
    let rel = op ~at:!clock [ chk k ] (A.ReleaseAncilla (lit 1)) in
    (req :: pre) @ gates @ [ m; rel ] in
  let mask = Array.init nr (fun k -> if List.mem k t.Seam_surgery.product then 1 else 0) in
  let round r =
    let body = List.fold_left (fun acc (k, h) -> acc @ row_circuit r k h) [] (List.mapi (fun k h -> (k, h)) (Array.to_list rows)) in
    let parity = op ~at:!clock ~writes:[ band A.CRec (lit r) 1 ] []
        (A.ParityRecord ("v", lit nr, Gexpr.Arr ("prodMask", Gexpr.Var "v"),
                         [ band A.CSyn (Gexpr.Add (lit (r * nr), Gexpr.Var "v")) 1 ], lit nr)) in
    body @ [ parity ] in
  let rounds = List.fold_left (fun acc r -> acc @ round r) [] (List.init w Fun.id) in
  let tr = at meas in
  let readout = List.init w (fun j ->
      op ~at:tr ~writes:[ band A.CRec (lit (w + j)) 1 ] [ anc j ] (A.Measure (if o = Code.PX then A.BX else A.BZ))) in
  let la = Code.logical_support t.Seam_surgery.code letter 0 in
  let pax = if letter = Code.PZ then A.PaZ else A.PaX in
  let frame = op ~at:(at 40) ~reads:(List.map (fun j -> band A.CRec (lit (w + j)) 1) t.Seam_surgery.byproduct)
      (List.map (fun q -> A.site_pauli A.RData (lit q) pax) la) A.PauliFrameUpdate in
  (seq (strip_prep @ rounds @ readout @ [ frame ]), [ ("prodMask", mask) ])

let () =
  List.iter (fun d ->
    let code = Code.rotated_surface d in
    List.iter (fun letter ->
      let t = Seam_surgery.build ~b:code code letter in
      Seam_surgery.certify t;
      let news = Array.length t.Seam_surgery.rows - (2 * List.length code.Code.stabs) in
      check (Printf.sprintf "d=%d: one new check per face of the strip (%d)" d news) (news = d + 1);
      check "the byproduct is one line" (List.length t.Seam_surgery.byproduct = 1);
      let certified what t = try Seam_surgery.certify t with Seam_surgery.Refused m ->
        failwith (Printf.sprintf "seam_surgery: d=%d %s %s: %s" d (Code.pauli_pretty letter) what m) in
      (* one block: a strip of its own measures its logical, no byproduct *)
      let one = Seam_surgery.build code letter in
      certified "one block" one;
      check "one block: no byproduct" (one.Seam_surgery.byproduct = []);
      (* two letters: B in the Hadamard view of the code *)
      let mixed = Seam_surgery.build ~b:(Seam_surgery.hadamard code) code letter in
      certified "two letters" mixed;
      check "a mixed product: a byproduct line" (mixed.Seam_surgery.byproduct <> [])) [ Code.PZ; Code.PX ]) [ 3; 5; 7 ];
  let root = find_root (Sys.getcwd ()) in
  let base = Sys_text_input.read (Filename.concat root "FormalRV/Examples/QParamPPM/ZZmerge.sysprog") in
  let bound = Noise_profile.bind (Noise_profile.read (Filename.concat root "compiler/test/fixtures/sys_stim/si1000.noise"))
      ~machine:base.machine in
  let out_dir = Sys.getenv_opt "SEAM_STIM_OUT" in
  List.iter (fun d ->
    let code = Code.rotated_surface d in
    let n = code.Code.n in
    let t = Seam_surgery.build ~b:code code Code.PZ in
    let body, tables = program t ~g1:25 ~g2:50 ~meas:550 ~reset:250 in
    let file = { base.Sys_text_input.file with A.gadgets = []; body } in
    let run basis logicals outcomes =
      let blocks = [ { Program_harness.base = 0; code; basis }; { Program_harness.base = n; code; basis } ] in
      let built = Program_harness.build file ~machine:base.machine ~tables:(tables @ base.tables) ~bindings:[]
          { Program_harness.call = None; blocks; logicals; outcomes } in
      Noisy_circuit.build bound built.expanded ~observables:built.observables ~role_of:built.role_of in
    let tz, sz = run Memory_harness.Z [] [ [ ("c", 0) ] ] in
    check (Printf.sprintf "d=%d Z basis: complete (%d of %d)" d sz.detectors sz.detector_space)
      (sz.detectors = sz.detector_space);
    check "Z basis: each block reads its bit, the product both" (sz.observable_reads = [ [ 0 ]; [ 1 ]; [ 0; 1 ] ]);
    let tx, sx = run Memory_harness.X [ [ 0; 1 ] ] [] in
    check (Printf.sprintf "d=%d X basis: complete (%d of %d)" d sx.detectors sx.detector_space)
      (sx.detectors = sx.detector_space);
    check "X basis: the joint logical reads both bits" (sx.observable_reads = [ [ 0; 1 ] ]);
    (match out_dir with
     | Some dir ->
         List.iter (fun (b, text) -> Out_channel.with_open_bin (Filename.concat dir (Printf.sprintf "seam_d%d_%s.stim" d b))
                                       (fun oc -> output_string oc text)) [ ("Z", tz); ("X", tx) ]
     | None -> ())) [ 3; 5 ];
  print_endline "seam_surgery: ok"
