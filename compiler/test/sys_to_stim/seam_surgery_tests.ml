(* Lattice surgery's seam strip and bus (Seam_surgery, docs/design/STIM_LER_EXPORT.md "Lattice surgery").

   Algebra: built from the declaration and certified (Seam_surgery.certify: the rows commute, measure the
   product and nothing else, keep the other logicals, the byproducts conserve the joint logicals), at
   d = 3, 5, 7 for Z and X products:
   - the strip: two blocks (one new check per strip face, one byproduct line), one block (no byproduct), a
     product of two letters (B in the code's Hadamard view);
   - the bus: three and four blocks, a product of two letters (a block in the Hadamard view, attached
     mirrored), and a family's patterns (every subset of three members read, the first block always): its
     faces of the product's letter all in the product, and the units of the members one shape.

   Circuit: the merged rounds as a program, run through the program harness (Program_harness, the
   exporter's stabilizer tracker): the blocks at data[b n, (b + 1) n) prepared with hidden logical bits, the
   strip or bus prepared in the other letter's basis, d merged rounds (each row a check circuit in its
   ladder order), the product of each round as a record parity, the ancilla read in the other basis, each
   byproduct in the frame.  Checked for Z products (the strip of two blocks at d = 3, 5; the bus of three at
   d = 3, 5, of four and of two letters, a block in the code's Hadamard view, at d = 3):
   in the Z basis the detectors are complete, each block's logical reads its own bit and the first product
   reads them all; in the X basis, with the joint logicals as observables, complete and each reading its
   two bits.  With SEAM_STIM_OUT=DIR the circuits are written there, for Stim's distance. *)
open Formalrv_compile
module A = Sys_ast

let check name ok = if not ok then failwith ("seam_surgery: " ^ name)
let lit n = Gexpr.Lit n
let seq l = List.fold_left (fun a b -> A.Seq (a, b)) A.Skip l
let op ?(at = 0) ?(writes = []) ?(reads = []) sites kind = A.Op (A.mk ~at:(lit at) ~sites ~writes ~reads kind)
let data q = A.site_at A.RData (lit q)
let anc q = A.site_at A.RAnc (lit q)
let band reg base len = { A.rreg = reg; rbase = base; rlen = lit len }

(* The merged rounds of [t] as a program body (sequential), and its tables. *)
let program (t : Seam_surgery.t) ~(g1 : int) ~(g2 : int) ~(meas : int) ~(reset : int) :
    A.prog * (string * int array) list =
  let ab = Seam_surgery.anc_base t and na = Seam_surgery.anc_size t and n = t.Seam_surgery.codes.(0).Code.n in
  let rows = t.Seam_surgery.rows in
  let nr = Array.length rows in
  let r = t.Seam_surgery.w in
  let o = Seam_surgery.other t.Seam_surgery.letter in
  (* merged index -> site; the check qubits after the ancilla *)
  let site q = if q < ab then data q else anc (q - ab) in
  let chk k = anc (na + k) in
  let clock = ref 0 in
  let at d =
    let a = !clock in
    clock := !clock + d;
    a
  in
  let prep =
    List.init na (fun j -> op ~at:0 [ anc j ] (A.RequestAncilla (lit 1)))
    @ if o = Code.PX then List.init na (fun j -> op ~at:reset [ anc j ] (A.Gate1q "H")) else []
  in
  clock := reset + g1;
  (* times are taken in program order: every list below is built with explicit lets *)
  let row_circuit rd k (h : Code.oper) =
    let xrow = Code.uniform_kind h = Some Code.PX in
    let req = op ~at:(at reset) [ chk k ] (A.RequestAncilla (lit 1)) in
    let pre = if xrow then [ op ~at:(at g1) [ chk k ] (A.Gate1q "H") ] else [] in
    let gates =
      List.fold_left
        (fun acc (q, _) ->
          let tq = at g2 in
          acc
          @ [
              (if xrow then op ~at:tq [ chk k; site q ] (A.Gate2q "CNOT")
               else op ~at:tq [ site q; chk k ] (A.Gate2q "CNOT"));
            ])
        [] h.Code.sites
    in
    let tm = at meas in
    let m =
      op ~at:tm
        ~writes:[ band A.CSyn (lit ((rd * nr) + k)) 1 ]
        [ chk k ]
        (A.Measure (if xrow then A.BX else A.BZ))
    in
    let rel = op ~at:!clock [ chk k ] (A.ReleaseAncilla (lit 1)) in
    (req :: pre) @ gates @ [ m; rel ]
  in
  let mask = Array.init nr (fun k -> if List.mem k t.Seam_surgery.product then 1 else 0) in
  let round rd =
    let body =
      List.fold_left
        (fun acc (k, h) -> acc @ row_circuit rd k h)
        []
        (List.mapi (fun k h -> (k, h)) (Array.to_list rows))
    in
    let parity =
      op ~at:!clock
        ~writes:[ band A.CRec (lit rd) 1 ]
        []
        (A.ParityRecord
           ( "v",
             lit nr,
             Gexpr.Arr ("prodMask", Gexpr.Var "v"),
             [ band A.CSyn (Gexpr.Add (lit (rd * nr), Gexpr.Var "v")) 1 ],
             lit nr ))
    in
    body @ [ parity ]
  in
  let rounds = List.fold_left (fun acc rd -> acc @ round rd) [] (List.init r Fun.id) in
  let tr = at meas in
  let readout =
    List.init na (fun j ->
        op ~at:tr
          ~writes:[ band A.CRec (lit (r + j)) 1 ]
          [ anc j ]
          (A.Measure (if o = Code.PX then A.BX else A.BZ)))
  in
  let pax = if t.Seam_surgery.letter = Code.PZ then A.PaZ else A.PaX in
  let frames =
    List.map
      (fun (b, line) ->
        let tf = at 40 in
        op ~at:tf
          ~reads:(List.map (fun j -> band A.CRec (lit (r + j)) 1) line)
          (List.map
             (fun q -> A.site_pauli A.RData (lit ((b * n) + q)) pax)
             (Code.logical_support t.Seam_surgery.codes.(b) t.Seam_surgery.letter 0))
          A.PauliFrameUpdate)
      t.Seam_surgery.byproduct
  in
  (seq (prep @ rounds @ readout @ frames), [ ("prodMask", mask) ])

let certified what t =
  try Seam_surgery.certify t
  with Seam_surgery.Refused m -> failwith (Printf.sprintf "seam_surgery: %s: %s" what m)

let count p t = Array.fold_left (fun acc x -> if p x then acc + 1 else acc) 0 t.Seam_surgery.part

let () =
  List.iter
    (fun d ->
      let code = Code.rotated_surface d in
      List.iter
        (fun letter ->
          let what s = Printf.sprintf "d=%d %s %s" d (Code.pauli_pretty letter) s in
          let t = Seam_surgery.build ~b:code code letter in
          certified (what "strip") t;
          let news = count (function Seam_surgery.Face _ -> true | _ -> false) t in
          check (what (Printf.sprintf "one new check per face of the strip (%d)" news)) (news = d + 1);
          check
            (what "the byproduct is one line, on B")
            (match t.Seam_surgery.byproduct with [ (1, _) ] -> true | _ -> false);
          (* one block: a strip of its own measures its logical, no byproduct *)
          let one = Seam_surgery.build code letter in
          certified (what "one block") one;
          check (what "one block: no byproduct") (one.Seam_surgery.byproduct = []);
          (* two letters: B in the Hadamard view of the code *)
          let mixed = Seam_surgery.build ~b:(Seam_surgery.hadamard code) code letter in
          certified (what "two letters") mixed;
          check (what "a mixed product: a byproduct line") (mixed.Seam_surgery.byproduct <> []);
          (* the bus: three and four blocks, two letters, every pattern of a family's members *)
          List.iter
            (fun k ->
              let b = Seam_surgery.bus (Array.make k code) letter in
              certified (what (Printf.sprintf "bus of %d" k)) b;
              check
                (what "the bus: one byproduct a later block")
                (List.map fst b.Seam_surgery.byproduct = List.init (k - 1) (fun i -> i + 1));
              check
                (what "the bus's product reads no block's own rows")
                (List.for_all
                   (fun i -> match b.Seam_surgery.part.(i) with Seam_surgery.Own _ -> false | _ -> true)
                   b.Seam_surgery.product))
            [ 3; 4 ];
          certified (what "bus of two letters")
            (Seam_surgery.bus [| code; Seam_surgery.hadamard code; code |] letter);
          certified
            (what "bus of two letters, the first turned")
            (Seam_surgery.bus [| Seam_surgery.hadamard code; code; code |] letter);
          let fixed = 1 and members = 3 in
          for mask = 0 to (1 lsl members) - 1 do
            let coupled =
              Array.init (fixed + members) (fun i -> i < fixed || mask land (1 lsl (i - fixed)) <> 0)
            in
            let b = Seam_surgery.bus ~coupled (Array.make (fixed + members) code) letter in
            certified (what (Printf.sprintf "family pattern %d" mask)) b;
            check
              (what "a member not read has a near edge")
              (List.for_all
                 (fun i -> coupled.(i) || count (( = ) (Seam_surgery.Edge i)) b > 0)
                 (List.init (fixed + members) Fun.id))
          done;
          (* a member's riser is one shape *)
          let b = Seam_surgery.bus (Array.make 4 code) letter in
          let risers = (Option.get b.Seam_surgery.bus).Seam_surgery.riser in
          check (what "the members' risers are one shape") (risers.(1) = risers.(2) && risers.(2) = risers.(3)))
        [ Code.PZ; Code.PX ])
    [ 3; 5; 7 ];
  let base = Sys_text_input.read (Test_support.repo "FormalRV/Examples/QParamPPM/ZZmerge.sysprog") in
  let bound =
    Noise_profile.bind
      (Noise_profile.read (Test_support.repo "compiler/test/fixtures/sys_stim/si1000.noise"))
      ~machine:base.machine
  in
  let out_dir = Sys.getenv_opt "SEAM_STIM_OUT" in
  List.iter
    (fun (name, d, make) ->
      let code = Code.rotated_surface d in
      let n = code.Code.n in
      let t : Seam_surgery.t = make code in
      let k = Seam_surgery.blocks t in
      let body, tables = program t ~g1:25 ~g2:50 ~meas:550 ~reset:250 in
      let file = { base.Sys_text_input.file with A.gadgets = []; body } in
      let run basis logicals outcomes =
        let blocks =
          List.init k (fun b -> { Program_harness.base = b * n; code = t.Seam_surgery.codes.(b); basis })
        in
        let built =
          Program_harness.build file ~machine:base.machine ~tables:(tables @ base.tables) ~bindings:[]
            { Program_harness.call = None; blocks; logicals; outcomes; maintain = false }
        in
        Noisy_circuit.build bound built.expanded ~observables:built.observables ~role_of:built.role_of
      in
      let what s = Printf.sprintf "%s d=%d: %s" name d s in
      let tz, sz = run Memory_harness.Z [] [ [ ("c", 0) ] ] in
      check
        (what (Printf.sprintf "Z basis complete (%d of %d)" sz.detectors sz.detector_space))
        (sz.detectors = sz.detector_space);
      check
        (what "Z basis: each block reads its bit, the product all")
        (sz.observable_reads = List.init k (fun b -> [ b ]) @ [ List.init k Fun.id ]);
      let joints = List.init (k - 1) (fun b -> [ 0; b + 1 ]) in
      let tx, sx = run Memory_harness.X joints [] in
      check
        (what (Printf.sprintf "X basis complete (%d of %d)" sx.detectors sx.detector_space))
        (sx.detectors = sx.detector_space);
      check (what "X basis: each joint logical reads its two bits") (sx.observable_reads = joints);
      match out_dir with
      | Some dir ->
          List.iter
            (fun (b, text) ->
              Out_channel.with_open_bin
                (Filename.concat dir (Printf.sprintf "%s_d%d_%s.stim" name d b))
                (fun oc -> output_string oc text))
            [ ("Z", tz); ("X", tx) ]
      | None -> ())
    [
      ("seam", 3, fun c -> Seam_surgery.build ~b:c c Code.PZ);
      ("seam", 5, fun c -> Seam_surgery.build ~b:c c Code.PZ);
      ("bus3", 3, fun c -> Seam_surgery.bus [| c; c; c |] Code.PZ);
      ("bus3", 5, fun c -> Seam_surgery.bus [| c; c; c |] Code.PZ);
      ("bus4", 3, fun c -> Seam_surgery.bus [| c; c; c; c |] Code.PZ);
      ("bus3mixed", 3, fun c -> Seam_surgery.bus [| c; Seam_surgery.hadamard c; c |] Code.PZ);
    ];
  print_endline "seam_surgery: ok"
