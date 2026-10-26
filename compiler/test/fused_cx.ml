(* Execute the compiler's actual surgery circuit.  The oracle is the Lueders
   instrument (I + (-1)^b P)/2, including its unnormalised output density.
   Entangled reference qubits make these Choi-state tests sensitive to the
   complete channel, including unwanted destruction of the measured data. *)
open Formalrv_compile
open Gexpr
open Sys_ast

let fail fmt = Printf.ksprintf failwith fmt
let zero = Complex.zero
let one = Complex.one
let ci = { Complex.re = 0.; im = 1. }
let scale r z = Complex.mul { Complex.re = r; im = 0. } z
let neg z = scale (-1.) z
let eps = 1e-9

type branch =
  { qs : string list
  ; psi : Complex.t array
  ; bits : (string * bool) list }

let eval env x = idx_eval (fun v -> List.assoc v env) x
let offset env name = match List.assoc_opt name env with Some n -> n | None -> 0
let qkey env s =
  let base = match s.sreg with
    | RAnc | RSurg -> offset env "#physical_base"
    | RAncPatch -> offset env "#parent_base"
    | _ -> 0 in
  reg_pretty s.sreg ^ ":" ^ string_of_int (base + eval env s.sidx)
let bkey env b i =
  let base = offset env (if b.rreg=CRec then "#record_base" else "#syndrome_base") in
  creg_pretty b.rreg ^ ":" ^ string_of_int (base + eval env b.rbase + i)
let rec position key = function
  | [] -> fail "qubit %s is not live" key
  | x :: xs -> if x = key then 0 else 1 + position key xs

let one_qubit name q v =
  let out = Array.copy v in
  let mask = 1 lsl q in
  for j = 0 to Array.length v - 1 do
    if j land mask = 0 then begin
      let a = v.(j) and b = v.(j lor mask) in
      let x, y = match name with
        | "H" -> scale (sqrt 0.5) (Complex.add a b), scale (sqrt 0.5) (Complex.sub a b)
        | "X" -> b, a
        | "Y" -> neg (Complex.mul ci b), Complex.mul ci a
        | "Z" -> a, neg b
        | "S" -> a, Complex.mul ci b
        | "Sdg" -> a, neg (Complex.mul ci b)
        | "T" -> a, Complex.mul { Complex.re = sqrt 0.5; im = sqrt 0.5 } b
        | "Tdg" -> a, Complex.mul { Complex.re = sqrt 0.5; im = -. sqrt 0.5 } b
        | g -> fail "unimplemented single-qubit gate %s" g
      in
      out.(j) <- x; out.(j lor mask) <- y
    end
  done;
  out

let controlled name control target v =
  if control = target then fail "self-controlled gate in compiler output";
  let out = Array.copy v in
  let cm = 1 lsl control and tm = 1 lsl target in
  for j = 0 to Array.length v - 1 do
    if j land cm <> 0 && j land tm = 0 then begin
      let a = v.(j) and b = v.(j lor tm) in
      let x, y = match name with
        | "CNOT" | "CX" -> b, a
        | "CY" -> neg (Complex.mul ci b), Complex.mul ci a
        | "CZ" -> a, neg b
        | g -> fail "unimplemented controlled gate %s" g
      in
      out.(j) <- x; out.(j lor tm) <- y
    end
  done;
  out

let add_zero key b =
  if List.mem key b.qs then fail "allocation aliases live qubit %s" key;
  let psi = Array.make (2 * Array.length b.psi) zero in
  Array.blit b.psi 0 psi 0 (Array.length b.psi);
  { b with qs = b.qs @ [key]; psi }

let remove_bit q j =
  let low = (1 lsl q) - 1 in
  (j land low) lor ((j lsr (q + 1)) lsl q)

(* When [sampling] is set, one outcome is drawn with its Born probability and the
   kept branch is rescaled to the input norm; otherwise every branch is kept. *)
let sampling = ref false
let sample branches =
  if not !sampling then branches else
  match branches with
  | [] | [ _ ] -> branches
  | _ ->
      let weight b = Array.fold_left (fun n z -> n +. Complex.norm2 z) 0. b.psi in
      let total = List.fold_left (fun n b -> n +. weight b) 0. branches in
      let r = Random.float total in
      let rec pick acc = function
        | [ b ] -> b
        | b :: rest -> if acc +. weight b >= r then b else pick (acc +. weight b) rest
        | [] -> assert false in
      let b = pick 0. branches in
      let scale_by = sqrt (total /. weight b) in
      [ { b with psi = Array.map (scale scale_by) b.psi } ]

let measure env op basis b =
  let s = match op.sites with [s] -> s | _ -> fail "measurement arity is not one" in
  let key = qkey env s in
  let q = position key b.qs in
  let consumed = List.exists (fun x -> qkey env x = key) op.consumes in
  let before = match basis with BX -> one_qubit "H" q b.psi | BZ -> b.psi in
  List.filter_map (fun result ->
    let psi = Array.make (Array.length before / (if consumed then 2 else 1)) zero in
    Array.iteri (fun j a ->
      if ((j lsr q) land 1 = 1) = result then
        psi.(if consumed then remove_bit q j else j) <- a) before;
    let norm = Array.fold_left (fun n z -> n +. Complex.norm2 z) 0. psi in
    if norm < 1e-20 then None else
    let psi = if basis = BX && not consumed then one_qubit "H" q psi else psi in
    let bits = List.fold_left (fun bits band ->
      if eval env band.rlen <> 1 then fail "one measurement writes more than one bit";
      (bkey env band 0, result) :: bits) b.bits op.writes in
    Some { qs = if consumed then List.filter ((<>) key) b.qs else b.qs; psi; bits })
    [false; true] |> sample

let parity env bits band =
  let value = ref false in
  for j = 0 to eval env band.rlen - 1 do
    let key = bkey env band j in
    let bit = match List.assoc_opt key bits with
      | Some v -> v | None -> fail "read of unwritten measurement bit %s" key in
    value := !value <> bit
  done;
  !value

let called_gadgets : Sys_ast.gadget list ref = ref []
let zero_check_idle = ref false

let rec run env p bs = match p with
  | Case (sel, arms) -> (match List.assoc_opt (eval env sel) arms with
      | Some b -> run env b bs | None -> bs)
  | Skip -> bs
  | Seq (a, b) -> run env b (run env a bs)
  | ForRange (v, lo, hi, _, body) ->
      let states = ref bs in
      for j = eval env lo to eval env hi - 1 do states := run ((v,j) :: env) body !states done;
      !states
  | Guard (bands, p) -> List.concat_map (fun b ->
      if List.for_all (parity env b.bits) bands then run env p [b] else [b]) bs
  | GuardNot (bands, p) -> List.concat_map (fun b ->
      if List.for_all (fun x -> not (parity env b.bits x)) bands then run env p [b] else [b]) bs
  | Call (nm, args, _) ->
      let g = match List.find_opt (fun (g : Sys_ast.gadget) -> g.gname = nm) !called_gadgets with
        | Some g -> g | None -> fail "unexpected call %s in local surgery" nm in
      let actuals = List.map (eval env) args in
      let bindings = List.combine g.gformals actuals in
      let argument name = offset bindings name in
      (* The documented system call convention adds register bases to local
         addresses. Extraction's parent block remains in its caller's frame. *)
      let extraction = Sys_ast.extraction_role nm <> None in
      let physical = offset env "#physical_base" + argument (if extraction then "abase" else "rv_pabase") in
      let parent = if extraction then offset env "#physical_base" else physical in
      let syndrome = offset env "#syndrome_base" + argument (if extraction then "cbase" else "rv_synbase") in
      let record = offset env "#record_base" + argument "rv_recbase" in
      run (("#physical_base",physical) :: ("#parent_base",parent) ::
        ("#syndrome_base",syndrome) :: ("#record_base",record) :: bindings @ env) g.gbody bs
  | Op op -> List.concat_map (fun b -> match op.kind with
      | RequestAncilla n ->
          let keys = List.concat_map (fun s ->
            let lo = eval env s.sidx in
            let hi = match s.shi with None -> lo | Some x -> eval env x in
            List.init (max 0 (hi-lo+1)) (fun j -> qkey env {s with sidx=Lit (lo+j);shi=None})) op.sites in
          if eval env n <> List.length keys then fail "allocation range does not match count";
          [List.fold_left (fun b key -> add_zero key b) b keys]
      | Gate1q gate -> (match op.sites with
          | [s] -> [{ b with psi = one_qubit gate (position (qkey env s) b.qs) b.psi }]
          | _ -> fail "single-qubit gate arity")
      | Gate2q gate -> (match op.sites with
          | [c;t] -> [{ b with psi = controlled gate (position (qkey env c) b.qs)
              (position (qkey env t) b.qs) b.psi }]
          | _ -> fail "controlled gate arity")
      | Measure basis -> measure env op basis b
      | PauliFrameUpdate ->
          if not (List.for_all (parity env b.bits) op.reads) then [b] else
          [{ b with psi = List.fold_left (fun psi s ->
              let axis = match s.spauli with
                | Some PaX -> "X" | Some PaY -> "Y" | Some PaZ -> "Z"
                | None -> fail "axis missing from emitted Pauli frame" in
              one_qubit axis (position (qkey env s) b.qs) psi) b.psi op.sites }]
      | RequestMagic 1 ->
          let keys = List.concat_map (fun s ->
            let lo = eval env s.sidx in
            let hi = match s.shi with None -> lo | Some x -> eval env x in
            List.init (hi - lo + 1) (fun j -> qkey env { s with sidx = Lit (lo + j); shi = None })) op.sites in
          (match keys with
           | [ k0; k1; k2 ] ->
               let q0 = position k0 b.qs and q1 = position k1 b.qs and q2 = position k2 b.qs in
               let psi = List.fold_left (fun psi q -> one_qubit "H" q psi) b.psi [ q0; q1; q2 ] in
               let mask = (1 lsl q0) lor (1 lsl q1) lor (1 lsl q2) in
               [ { b with psi = Array.mapi (fun j a -> if j land mask = mask then neg a else a) psi } ]
           | _ -> fail "test CCZ factory requires three one-qubit ports")
      (* The AutoCCZ system call: nine one-qubit ports (trivial code), the CCZ
         state on 0,1,2 and three delayed-choice routing pairs, each CZ|++>
         and CNOT-linked from its two state qubits: (3,4) <- (1,2),
         (5,6) <- (0,2), (7,8) <- (0,1). *)
      | RequestMagic 2 ->
          let keys = List.concat_map (fun s ->
            let lo = eval env s.sidx in
            let hi = match s.shi with None -> lo | Some x -> eval env x in
            List.init (hi - lo + 1) (fun j -> qkey env { s with sidx = Lit (lo + j); shi = None })) op.sites in
          if List.length keys <> 9 then fail "test AutoCCZ factory requires nine one-qubit ports";
          let q = Array.of_list (List.map (fun k -> position k b.qs) keys) in
          let psi = Array.fold_left (fun psi i -> one_qubit "H" i psi) b.psi q in
          let psi = List.fold_left (fun psi (x, y) -> controlled "CZ" q.(x) q.(y) psi) psi [ (3, 4); (5, 6); (7, 8) ] in
          let mask = (1 lsl q.(0)) lor (1 lsl q.(1)) lor (1 lsl q.(2)) in
          let psi = Array.mapi (fun j a -> if j land mask = mask then neg a else a) psi in
          let psi = List.fold_left (fun psi (c, t) -> controlled "CNOT" q.(c) q.(t) psi) psi
              [ (1, 3); (2, 4); (0, 5); (2, 6); (0, 7); (1, 8) ] in
          [ { b with psi } ]
      | RequestMagic 0 ->
          (* The ideal factory syscall contract. Distillation itself is external. *)
          (match op.sites with
           | [s] when s.shi = None ->
               let q = position (qkey env s) b.qs in
               [{ b with psi = one_qubit "T" q (one_qubit "H" q b.psi) }]
           | _ -> fail "test factory requires a one-qubit trivial-code port")
      | ReleaseAncilla _ ->
          List.iter (fun s ->
            let lo = eval env s.sidx in
            let hi = match s.shi with None -> lo | Some x -> eval env x in
            for q=lo to hi do
              let key = qkey env {s with sidx=Lit q;shi=None} in
              if List.mem key b.qs then
                fail "release of live unmeasured %s (live: %s)" key
                  (String.concat "," b.qs)
            done) op.sites;
          [b]
      | Route | DecodeSyndrome _ | DecodeSyndromeInput _ -> [b]
      (* Scratch record parity: XOR over the binder of (AND of the band
         parities AND mask). *)
      | ParityRecord (v, n, mask, bands, _) ->
          let value = ref false in
          for j = 0 to eval env n - 1 do
            let env' = (v, j) :: env in
            if eval env' mask <> 0 && List.for_all (parity env' b.bits) bands then value := not !value
          done;
          let dst = match op.writes with [ d ] -> d | _ -> fail "parity writes one band" in
          if eval env dst.rlen <> 1 then fail "parity writes one bit";
          [{ b with bits = (bkey env dst 0, !value) :: b.bits }]
      | IdleExtract _ when !zero_check_idle || (!called_gadgets <> [] &&
          List.for_all (fun (g : Sys_ast.gadget) -> g.gbody = Skip) !called_gadgets) -> [b]
      | _ -> fail "unexpected opcode in local surgery: %s" (Sys_ast.opkind_pretty op.kind)) bs


(* ── Fused lattice-surgery CX (scratch, FORMALRV_FUSE_CX). ─────────────── *)

let trivial : Code.block =
  { name = "Trivial"; n = 1; k = 1; d = 1; stabs = []
  ; log_x = [Code.uniform Code.PX ([0])]
  ; log_z = [Code.uniform Code.PZ ([0])]; phases = []; tgates = [] }

let rec mutate f = function
  | Op o -> f o
  | Seq (a,b) -> Seq (mutate f a, mutate f b)
  | ForRange (v,l,h,t,p) -> ForRange (v,l,h,t,mutate f p)
  | Guard (s,p) -> Guard (s,mutate f p)
  | p -> p

(* Choi input on data:0 (control) and data:1 (target): each entangled with a
   reference qubit that the circuit never touches. *)
let choi_input () =
  let qs = ["data:0"; "data:1"; "reference:0"; "reference:1"] in
  let psi = Array.make 16 zero in
  for j = 0 to 3 do psi.(j lor (j lsl 2)) <- scale 0.5 one done;
  { qs; psi; bits = [] }

(* The ideal gate on data:0, data:1 of the Choi input, in the same qubit order. *)
let ideal gate (b : branch) = controlled gate 0 1 b.psi

(* Trace every non-input qubit and sum the branches; return the channel error
   and the largest number of qubits any branch leaves live. *)
let channel_error gate branches (initial : branch) =
  let size = Array.length initial.psi in
  let rho = Array.make (size*size) zero in
  let leftover = ref 0 in
  List.iter (fun b ->
    leftover := max !leftover (List.length b.qs - List.length initial.qs);
    let keep = List.map (fun key -> position key b.qs) initial.qs in
    let kept_mask = List.fold_left (fun m q -> m lor (1 lsl q)) 0 keep in
    let trace_mask = Array.length b.psi - 1 - kept_mask in
    let project_index j = List.fold_left (fun (n,bit) q ->
      n lor (((j lsr q) land 1) lsl bit),bit+1) (0,0) keep |> fst in
    Array.iteri (fun j a -> Array.iteri (fun k v ->
      if (j lxor k) land trace_mask = 0 then begin
        let index = project_index j * size + project_index k in
        rho.(index) <- Complex.add rho.(index) (Complex.mul a (Complex.conj v))
      end) b.psi) b.psi) branches;
  let ideal = ideal gate initial in
  let error = ref 0. in
  for j=0 to size-1 do for k=0 to size-1 do
    error := max !error (Complex.norm (Complex.sub rho.(j*size+k)
      (Complex.mul ideal.(j) (Complex.conj ideal.(k)))))
  done done;
  !error, !leftover, List.length branches

let rec count_stmt f = function
  | Qec_ast.Stmt s -> if f s then 1 else 0
  | Qec_ast.Seq (a,b) -> count_stmt f a + count_stmt f b
  | Qec_ast.Guard (_,p) | Qec_ast.ForRange (_,_,_,p) -> count_stmt f p
  | _ -> 0

let check_gate gate fused =
  let enabled, counter, rotations = match gate with
    | "CNOT" -> Rules1.fuse_cx_enabled, Rules1.fused_cx_count, Ppmc.cx_rots_sym (Lit 0) (Lit 1)
    | "CZ" -> Rules1.fuse_cz_enabled, Rules1.fused_cz_count, Ppmc.cp_rung_sym (Lit 0) (Lit 0) (Lit 1)
    | g -> fail "no ppmc source for %s" g in
  enabled := fused;
  counter := 0;
  let source,_,_ = Ppmc.rots_to_ppm_from (Lit 0) (Lit 0) rotations in
  let r1 = Rules1.ctx_of_code trivial in
  let qec,_,_ = Rules1.lower_in r1 [] [] 0 source in
  if fused && !counter <> 1 then fail "the ppmc %s pattern was not fused" gate;
  if not fused && !counter <> 0 then fail "fusion ran while disabled";
  let plus = count_stmt (function Qec_ast.PrepState (Qec_ast.PSPlus,_) -> true | _ -> false) qec in
  let yplus = count_stmt (function Qec_ast.PrepState (Qec_ast.PSYPlus,_) -> true | _ -> false) qec in
  let merges = count_stmt (function Qec_ast.MergeOp _ -> true | _ -> false) qec in
  let r2 = Rules2.ctx2_of trivial in
  let circuit = Rules2.lower r2 qec in
  called_gadgets := [Rules2.extraction_gadget trivial;
    Rules2.extraction_gadget ~dreg:RAncPatch ~name:Rules2.lanc_extraction_gadget_name trivial];
  let initial = choi_input () in
  let branches = run [] circuit [initial] in
  called_gadgets := [];
  let error, leftover, count = channel_error gate branches initial in
  Printf.printf "%s %s: |+> preps %d, |Y+> preps %d, merges %d, branches %d, live leftovers %d, channel error %.3g\n"
    (if fused then "fused" else "unfused") gate plus yplus merges count leftover error;
  if error > eps then fail "%s %s channel differs from the gate by %.6g"
    (if fused then "fused" else "unfused") gate error;
  if fused && leftover <> 0 then fail "fused %s leaves %d qubits live" gate leftover;
  enabled := false

(* Transversal |+> on real codes: every declared X-type check and logical X0
   must read +1 on the emitted preparation, and the state must be normalised. *)
let check_plus_preparation code =
  let ctx = Rules2.ctx2_of code in
  let band : Qec_ast.band = {lo=Lit 0;hi=Lit 1} in
  let qec = Qec_ast.Seq (Qec_ast.Stmt (Qec_ast.Alloc (Qec_ast.ALogical,band)),
    Qec_ast.Stmt (Qec_ast.PrepState (Qec_ast.PSPlus,Qec_ast.PFresh band))) in
  let compiled = Rules2.lower ctx qec in
  let body = mutate (fun op -> match op.kind with
    | IdleExtract _ | DecodeSyndrome _ -> Skip | _ -> Op op) compiled in
  let branches = run [] body [{qs=[];psi=[|one|];bits=[]}] in
  let xs = List.filter (fun h -> Code.uniform_kind h = Some Code.PX) code.Code.stabs in
  let zs = List.filter (fun h -> Code.uniform_kind h = Some Code.PZ) code.Code.stabs in
  let total = ref 0. in
  List.iter (fun result ->
    if List.length result.qs <> code.Code.n then
      fail "%s |+> preparation leaves %d live qubits" code.Code.name (List.length result.qs);
    let norm = Array.fold_left (fun n z -> n +. Complex.norm2 z) 0. result.psi in
    total := !total +. norm;
    let apply axis support psi = List.fold_left (fun psi q ->
      one_qubit axis (position ("ancilla:" ^ string_of_int q) result.qs) psi) psi support in
    let eigen name sign v = Array.iteri (fun j z ->
      if Complex.norm (Complex.sub z (scale sign result.psi.(j))) > eps then
        fail "%s |+> preparation violates %s" code.Code.name name) v in
    List.iter (fun (op : Code.oper) ->
      eigen "an X-type check" 1. (apply "X" (Code.support op) result.psi)) xs;
    eigen "logical X0" 1. (apply "X" (Code.support (List.hd code.Code.log_x)) result.psi);
    List.iter (fun (op : Code.oper) ->
      let v = apply "Z" (Code.support op) result.psi in
      let overlap = Array.fold_left (+.) 0. (Array.mapi (fun j z ->
        (Complex.mul (Complex.conj result.psi.(j)) z).Complex.re) v) in
      eigen "a projected Z-type check" (if overlap >= 0. then 1. else -1.) v) zs) branches;
  if abs_float (!total -. 1.) > eps then fail "%s |+> branches carry probability %g" code.Code.name !total;
  Printf.printf "%s |+>: %d branches; each reads +1 on %d X-type checks and logical X0 and is a Z-check eigenstate\n"
    code.Code.name (List.length branches) (List.length xs)

(* The layered local |Y+> encoder (FORMALRV_LOCAL_ENCODER=1, with local checks
   as in the full runs): the emitted
   circuit must still prepare the signed logical Y0 eigenstate with every
   declared check +1, emit no route, and use fewer instants than gates. *)
let check_layered_y code =
  Unix.putenv "FORMALRV_LOCAL_ENCODER" "1";
  Rules2.local_checks := true;
  let ctx = Rules2.ctx2_of code in
  let band : Qec_ast.band = {lo=Lit 0;hi=Lit 1} in
  let qec = Qec_ast.Seq (Qec_ast.Stmt (Qec_ast.Alloc (Qec_ast.ALogical,band)),
    Qec_ast.Stmt (Qec_ast.PrepState (Qec_ast.PSYPlus,Qec_ast.PFresh band))) in
  let compiled = Rules2.lower ctx qec in
  Unix.putenv "FORMALRV_LOCAL_ENCODER" "0";
  Rules2.local_checks := false;
  let routes = ref 0 and instants = Hashtbl.create 64 and gates = ref 0 in
  ignore (mutate (fun op -> (match op.kind with
    | Route -> incr routes
    | Gate1q _ | Gate2q _ -> incr gates; Hashtbl.replace instants op.at ()
    | _ -> ()); Op op) compiled);
  if !routes <> 0 then fail "%s layered encoder emits %d routes" code.Code.name !routes;
  let encoder = mutate (fun op -> match op.kind with
    | IdleExtract _ | DecodeSyndrome _ -> Skip | _ -> Op op) compiled in
  let result = match run [] encoder [{qs=[];psi=[|one|];bits=[]}] with
    | [b] -> b | _ -> fail "%s layered preparation is not deterministic" code.Code.name in
  let apply axis support psi = List.fold_left (fun psi q ->
    one_qubit axis (position ("ancilla:" ^ string_of_int q) result.qs) psi) psi support in
  let eigen name v = Array.iteri (fun j z ->
    if Complex.norm (Complex.sub z result.psi.(j)) > eps then
      fail "%s layered |Y+> violates %s" code.Code.name name) v in
  List.iter (fun (op : Code.oper) ->
    let axis = match Code.uniform_kind op with Some Code.PX -> "X" | Some Code.PZ -> "Z" | _ -> assert false in
    eigen "a declared check" (apply axis (Code.support op) result.psi)) code.Code.stabs;
  let xs = Code.support (List.hd code.Code.log_x) and zs = Code.support (List.hd code.Code.log_z) in
  eigen "signed logical Y0" (Array.map (Complex.mul ci) (apply "X" xs (apply "Z" zs result.psi)));
  Printf.printf "%s layered |Y+>: %d encoder gates at %d instants, no routes, all checks and logical Y0 read +1\n"
    code.Code.name !gates (Hashtbl.length instants)

(* Scratch record parity through the production R1 and R2: measure q0..q2 into
   c[0..2] in a loop, then `parity m <- XOR j < 3 . (c[j] AND (T[j] >> 0) % 2 = 1)`
   and `when m: X q3`.  For every basis input and every table, every branch must
   leave q0..q2 unchanged and q3 equal to the masked parity. *)
let check_parity () =
  let open Qppm_ast in
  let source = seq_all
    [ ForRange ("i", Lit 0, Lit 3, Meas (Var "i", Var "i"))
    ; ParityC ("j", Lit 3, { cidx = Var "j"; creg = C },
        PTestBit (Arr ("T", Var "j"), Lit 0), { cidx = Lit 0; creg = M })
    ; Cond ({ cidx = Lit 0; creg = M }, FrameP [ { qubit = Lit 3; kind = X; reg = Q; sel = None } ]) ] in
  let r1 = Rules1.ctx_of_code trivial in
  let qec, _, _ = Rules1.lower_in r1 [] [] 0 source in
  let parities = ref 0 in
  let rec count = function
    | Qec_ast.Stmt (Qec_ast.ParityRec _) -> incr parities
    | Qec_ast.Seq (a, b) -> count a; count b
    | Qec_ast.Guard (_, p) | Qec_ast.ForRange (_, _, _, p) -> count p
    | _ -> () in
  count qec;
  if !parities <> 1 then fail "expected one record-parity statement, found %d" !parities;
  let circuit = Rules2.lower (Rules2.ctx2_of trivial) qec in
  called_gadgets := [Rules2.extraction_gadget trivial;
    Rules2.extraction_gadget ~dreg:RAncPatch ~name:Rules2.lanc_extraction_gadget_name trivial];
  let cases = ref 0 and branches = ref 0 in
  for table = 0 to 7 do
    for input = 0 to 7 do
      let env = List.init 3 (fun j -> (Printf.sprintf "T[%d]" j, (table lsr j) land 1)) in
      let qs = List.init 4 (fun k -> "data:" ^ string_of_int k) in
      let psi = Array.make 16 zero in
      psi.(input) <- one;
      let expected = ref false in
      for j = 0 to 2 do
        if (table lsr j) land 1 = 1 && (input lsr j) land 1 = 1 then expected := not !expected
      done;
      List.iter (fun (b : branch) ->
        incr branches;
        let keep = List.map (fun key -> position key b.qs) qs in
        Array.iteri (fun idx a ->
          if Complex.norm a > eps then begin
            let bit k = (idx lsr List.nth keep k) land 1 in
            for k = 0 to 2 do
              if bit k <> (input lsr k) land 1 then fail "parity test disturbed data qubit %d" k
            done;
            if (bit 3 = 1) <> !expected then
              fail "record parity wrong for table %d input %d" table input
          end) b.psi) (run env circuit [ { qs; psi; bits = [] } ]);
      incr cases
    done
  done;
  called_gadgets := [];
  Printf.printf "record parity: %d table/input cases, %d branches, q3 always equals the masked parity\n"
    !cases !branches


(* ── Cat-state joint check (FORMALRV_CAT_CHECK), against the Lueders instrument. ── *)
let factor ?(logical=0) patch lkind : Qec_ast.lfactor =
  { lfam = "LogicData"; patch = Lit patch; logical = Lit logical; lkind; bound_depth = 0; lsel = None }

let trivial : Code.block =
  { name = "Trivial"; n = 1; k = 1; d = 1; stabs = []
  ; log_x = [Code.uniform Code.PX ([0])]
  ; log_z = [Code.uniform Code.PZ ([0])]; phases = []; tgates = [] }

(* Independently derive the signed Hermitian observable from the declaration.
   Ybar = i Xbar Zbar: apply Zbar first and Xbar second, then multiply by i.
   This sign differs from unsigned physical YYY for the Steane representative. *)
let ideal_pauli code factors keys psi =
  let apply axis patch supp v = List.fold_left (fun v q ->
    one_qubit axis (position ("data:" ^ string_of_int (patch * code.Code.n + q)) keys) v)
    v supp in
  List.fold_left (fun v (f : Qec_ast.lfactor) ->
    let patch = eval [] f.patch and j = eval [] f.logical in
    let xs = Code.support (List.nth code.Code.log_x j) in
    let zs = Code.support (List.nth code.Code.log_z j) in
    match f.lkind with
    | Qppm_ast.X -> apply "X" patch xs v
    | Qppm_ast.Z -> apply "Z" patch zs v
    | Qppm_ast.Y -> Array.map (Complex.mul ci) (apply "X" patch xs (apply "Z" patch zs v)))
    psi factors

let input code factors =
  let support = List.concat_map (fun (f : Qec_ast.lfactor) ->
    let j = eval [] f.logical in
    let xs = Code.support (List.nth code.Code.log_x j) in
    let zs = Code.support (List.nth code.Code.log_z j) in
    let supp = match f.lkind with Qppm_ast.X -> xs | Qppm_ast.Z -> zs | Qppm_ast.Y -> xs @ zs in
    List.map (fun q -> eval [] f.patch * code.Code.n + q) supp) factors
    |> List.sort_uniq compare in
  let n = List.length support in
  let qs = List.map (fun q -> "data:" ^ string_of_int q) support
      @ List.init n (fun q -> "reference:" ^ string_of_int q) in
  let psi = Array.make (1 lsl (2*n)) zero in
  for j = 0 to (1 lsl n)-1 do psi.(j lor (j lsl n)) <- scale (1. /. sqrt (float (1 lsl n))) one done;
  { qs; psi; bits = [] }

let instrument_error ?(env=[]) ?(byproduct=(fun _ psi -> psi)) code factors circuit outcome =
  let initial = input code factors in
  let result = run env circuit [initial] in
  let size = Array.length initial.psi in
  let densities = Array.init 2 (fun _ -> Array.make (size*size) zero) in
  List.iter (fun b ->
    if b.qs <> initial.qs then fail "surgery destroyed data or leaked an ancilla";
    let rho = densities.(if parity env b.bits outcome then 1 else 0) in
    for j = 0 to size-1 do for k = 0 to size-1 do
      rho.(j*size+k) <- Complex.add rho.(j*size+k)
        (Complex.mul b.psi.(j) (Complex.conj b.psi.(k)))
    done done) result;
  let ppsi = ideal_pauli code factors initial.qs initial.psi in
  let error = ref 0. in
  for outcome = 0 to 1 do
    let sign = if outcome = 0 then 1. else -1. in
    let projected = Array.mapi (fun j a -> scale 0.5 (Complex.add a (scale sign ppsi.(j)))) initial.psi
      |> byproduct (outcome = 1) in
    for j = 0 to size-1 do for k = 0 to size-1 do
      let ideal = Complex.mul projected.(j) (Complex.conj projected.(k)) in
      error := max !error (Complex.norm (Complex.sub densities.(outcome).(j*size+k) ideal))
    done done
  done;
  !error

let compiled code factors =
  let c = Rules2.ctx2_of code in
  let merge = Rules2.merge_circuit c factors in
  let outcome = match c.Rules2.last_seam with
    | Some b -> b | None -> fail "nonempty measurement emitted no outcome" in
  let split = Rules2.lower c (Qec_ast.Stmt (Qec_ast.Split None)) in
  Seq (merge, split), outcome

let rec cat_used = function
  | Op o -> (match o.kind with
      | RequestAncilla _ -> List.exists (fun (s : site) -> s.sreg = RAnc) o.sites
      | _ -> false)
  | Seq (a, b) -> cat_used a || cat_used b
  | ForRange (_, _, _, _, b) | Guard (_, b) -> cat_used b
  | _ -> false

let check_cat () =
  let cases =
    [ "trivial XXXXX", trivial, List.init 5 (fun i -> factor i Qppm_ast.X)
    ; "trivial XZYXZ", trivial,
      List.mapi (fun i k -> factor i k) Qppm_ast.[X; Z; Y; X; Z]
    ; "surface d3 ZZ", Code.of_name "surface" 3, [factor 0 Qppm_ast.Z; factor 1 Qppm_ast.Z]
    ; "surface d3 XX", Code.of_name "surface" 3, [factor 0 Qppm_ast.X; factor 1 Qppm_ast.X]
    ; "Steane XZ", Code.steane, [factor 0 Qppm_ast.X; factor 1 Qppm_ast.Z]
    ; "Steane signed Y", Code.steane, [factor 0 Qppm_ast.Y; factor 1 Qppm_ast.X] ] in
  List.iter (fun (name, code, factors) ->
    List.iter (fun on ->
      Unix.putenv "FORMALRV_CAT_CHECK" (if on then "1" else "0");
      let circuit, outcome = compiled code factors in
      Unix.putenv "FORMALRV_CAT_CHECK" "0";
      if cat_used circuit <> on then
        fail "%s: cat path %s" name (if on then "not taken" else "taken while disabled");
      let err = instrument_error code factors circuit outcome in
      if err > eps then fail "%s (cat %b): instrument differs from Lueders by %.6g" name on err;
      Printf.printf "merge %-18s cat=%-5b instrument error %.3g
" name on err) [false; true]) cases

(* Fan-out fusion (FORMALRV_FUSE_FANOUT): ppmc's CX(q0, q[1+j]) under
   `for j < 3: if (T[j] >> 0) % 2 = 1:` becomes one fan-out measurement.  For every
   basis input and table, every branch must equal the ideal masked fan-out. *)
let check_fanout cat =
  Unix.putenv "FORMALRV_CAT_CHECK" (if cat then "1" else "0");
  let open Qppm_ast in
  let cx, _, _ = Ppmc.rots_to_ppm_from (Mul (Var "j", Lit 3)) (Mul (Var "j", Lit 6))
      (Ppmc.cx_rots_sym (Lit 0) (Add (Lit 1, Var "j"))) in
  let source = ForRange ("j", Lit 0, Lit 3, Ite (PTestBit (Arr ("T", Var "j"), Lit 0), cx, Nop)) in
  Rules1.fuse_fanout_enabled := true;
  Rules1.fused_fanout_count := 0;
  let r1 = Rules1.ctx_of_code trivial in
  let qec, _, _ = Rules1.lower_in r1 [] [] 0 source in
  Rules1.fuse_fanout_enabled := false;
  if !Rules1.fused_fanout_count <> 1 then fail "the fan-out loop was not fused";
  let fans = ref 0 in
  let rec count = function
    | Qec_ast.Stmt (Qec_ast.MergeOp (_, Some { Qec_ast.mfan = Some _; _ })) -> incr fans
    | Qec_ast.Seq (a, b) -> count a; count b
    | Qec_ast.Guard (_, p) | Qec_ast.ForRange (_, _, _, p) -> count p
    | _ -> () in
  count qec;
  if !fans <> 1 then fail "expected one fan-out measurement, found %d" !fans;
  let circuit = Rules2.lower (Rules2.ctx2_of trivial) qec in
  called_gadgets := [Rules2.extraction_gadget trivial;
    Rules2.extraction_gadget ~dreg:RAncPatch ~name:Rules2.lanc_extraction_gadget_name trivial];
  let qs = List.init 4 (fun k -> "data:" ^ string_of_int k) in
  let branches = ref 0 in
  for table = 0 to 7 do
    for input = 0 to 15 do
      let env = List.init 3 (fun j -> (Printf.sprintf "T[%d]" j, (table lsr j) land 1)) in
      let psi = Array.make 16 zero in
      psi.(input) <- one;
      let expected = ref input in
      if input land 1 = 1 then
        for j = 0 to 2 do
          if (table lsr j) land 1 = 1 then expected := !expected lxor (1 lsl (j + 1))
        done;
      let results = run env circuit [ { qs; psi; bits = [] } ] in
      List.iter (fun (b : branch) ->
        incr branches;
        if List.length b.qs <> 4 then fail "fan-out leaves %d extra qubits live" (List.length b.qs - 4);
        let keep = List.map (fun key -> position key b.qs) qs in
        Array.iteri (fun idx a ->
          if Complex.norm a > eps then begin
            let got = List.fold_left (fun acc (k, q) -> acc lor (((idx lsr q) land 1) lsl k)) 0
                (List.mapi (fun k q -> (k, q)) keep) in
            if got <> !expected then
              fail "fan-out wrong for table %d input %d: got %d expected %d" table input got !expected
          end) b.psi) results
    done
  done;
  called_gadgets := [];
  Unix.putenv "FORMALRV_CAT_CHECK" "0";
  Printf.printf "fan-out (cat tree %b): 8 tables x 16 inputs, %d branches, every branch equals the masked fan-out\n" cat !branches

(* CCZ-state fusion (FORMALRV_FUSE_CCZ): ppmc's seven-injection CCZ core on q0,q1,q2
   becomes one CCZ teleportation.  Sampled trajectories on a Choi input must each end
   in (CCZ x I)|Choi> up to a global phase, with no extra qubit live. *)
let check_ccz ?(auto = false) () =
  let source, _, _ = Ppmc.rots_to_ppm_from (Lit 0) (Lit 0) (Ppmc.ccz_rots_sym (Lit 0) (Lit 1) (Lit 2)) in
  Rules1.fuse_ccz_enabled := true;
  Rules1.autoccz_enabled := auto;
  Rules1.fused_ccz_count := 0;
  Rules1.autoccz_count := 0;
  let r1 = Rules1.ctx_of_code trivial in
  let qec, _, _ = Rules1.lower_in r1 [] [] 0 source in
  Rules1.fuse_ccz_enabled := false;
  Rules1.autoccz_enabled := false;
  if auto && !Rules1.autoccz_count <> 1 then fail "the CCZ core did not consume an AutoCCZ state";
  if !Rules1.fused_ccz_count <> 1 then fail "the ppmc CCZ core was not fused";
  let machine = Rules2.default_machine in
  let factory = Factory_decl.of_fields ["latency",machine.magic_state_latency_ns;
    "output_qubits",3;"workspace_qubits",1;"gates",0;"decoders",0;
    "classical_data_bandwidth",0;"qubit_routing_bandwidth",0] in
  Rules2.factory_ccz := Some factory;
  Rules2.factory_autoccz := Some (Factory_decl.of_fields ["latency",machine.magic_state_latency_ns;
    "output_qubits",9;"workspace_qubits",1;"gates",0;"decoders",0;
    "classical_data_bandwidth",0;"qubit_routing_bandwidth",0]);
  let circuit = Rules2.lower (Rules2.ctx2_of ~m:machine ~factory trivial) qec in
  Rules2.factory_ccz := None;
  Rules2.factory_autoccz := None;
  called_gadgets := [Rules2.extraction_gadget trivial;
    Rules2.extraction_gadget ~dreg:RAncPatch ~name:Rules2.lanc_extraction_gadget_name trivial];
  let qs = List.init 3 (fun k -> "data:" ^ string_of_int k) @ List.init 3 (fun k -> "reference:" ^ string_of_int k) in
  let psi = Array.make 64 zero in
  for j = 0 to 7 do psi.(j lor (j lsl 3)) <- scale (1. /. sqrt 8.) one done;
  let ideal = Array.mapi (fun j a -> if j land 7 = 7 then neg a else a) psi in
  sampling := true;
  Random.init 2026;
  let trials = 400 in
  for _ = 1 to trials do
    match run [] circuit [ { qs; psi; bits = [] } ] with
    | [ b ] ->
        if List.length b.qs <> 6 then fail "CCZ fusion leaves %d extra qubits live" (List.length b.qs - 6);
        let keep = List.map (fun key -> position key b.qs) qs in
        let reorder = Array.make 64 zero in
        Array.iteri (fun j a ->
          let k = List.fold_left (fun acc (bit, q) -> acc lor (((j lsr q) land 1) lsl bit)) 0
              (List.mapi (fun bit q -> (bit, q)) keep) in
          reorder.(k) <- a) b.psi;
        let overlap = ref zero and norm = ref 0. in
        Array.iteri (fun k a ->
          overlap := Complex.add !overlap (Complex.mul (Complex.conj ideal.(k)) a);
          norm := !norm +. Complex.norm2 a) reorder;
        if abs_float (Complex.norm !overlap /. sqrt !norm -. 1.) > 1e-9 then
          fail "CCZ fusion trajectory differs from CCZ (fidelity %.12f)" (Complex.norm !overlap /. sqrt !norm)
    | _ -> fail "sampling left several branches"
  done;
  sampling := false;
  called_gadgets := [];
  Printf.printf "CCZ fusion%s: %d sampled trajectories, each equals CCZ on the Choi input\n"
    (if auto then " (AutoCCZ)" else "") trials

(* Toffoli fusion on ppmc's own output.  ppmc merges commuting rotations across
   gates, so the Toffoli's outer quarters survive or are absorbed depending on
   its neighbours; each sequence below must fuse its one Toffoli, emit no other
   T or CCZ state, and equal the gate sequence on every sampled trajectory.  The
   remaining quarter rotations use the dead-port readout, as the full run does,
   so no |Y+> port is left live. *)
let check_toffoli ?(auto = false) ?(pair = false) ?(pairs = 1) ?cxs name (gates : Prog.circ list) =
  let circuit_of = function
    | [] -> Prog.CSkip
    | g :: gs -> List.fold_left (fun acc x -> Prog.CSeq (acc, x)) g gs in
  let source = Passes.to_ppm (circuit_of gates) in
  Rules1.fuse_toffoli_enabled := true;
  Rules1.dead_port_read := true;
  Rules1.autoccz_enabled := auto;
  Rules1.fused_toffoli_count := 0;
  Rules1.fuse_cx_pair_enabled := pair;
  Rules1.fused_cx_pair_count := 0;
  Rules1.fused_cx_count := 0;
  let r1 = Rules1.ctx_of_code trivial in
  let qec, _, _ = Rules1.lower_in r1 [] [] 0 source in
  Rules1.fuse_cx_pair_enabled := false;
  if pair && !Rules1.fused_cx_pair_count <> pairs then
    fail "%s: expected %d fused CX pairs, found %d" name pairs !Rules1.fused_cx_pair_count;
  (match cxs with
   | Some n when !Rules1.fused_cx_count <> n ->
       fail "%s: expected %d fused CX, found %d" name n !Rules1.fused_cx_count
   | _ -> ());
  Rules1.fuse_toffoli_enabled := false;
  Rules1.dead_port_read := false;
  Rules1.autoccz_enabled := false;
  if !Rules1.fused_toffoli_count <> 1 then
    fail "%s: expected one fused Toffoli, found %d" name !Rules1.fused_toffoli_count;
  let ccz = ref 0 and t_states = ref 0 and y_ports = ref 0 in
  let rec count = function
    | Qec_ast.Stmt (Qec_ast.Magic (Qec_ast.MCczState, _, _)) -> if not auto then incr ccz
    | Qec_ast.Stmt (Qec_ast.Magic (Qec_ast.MAutoCczState, _, _)) -> if auto then incr ccz
    | Qec_ast.Stmt (Qec_ast.Magic (Qec_ast.MTState, _, _)) -> incr t_states
    | Qec_ast.Stmt (Qec_ast.PrepState (Qec_ast.PSYPlus, _)) -> incr y_ports
    | Qec_ast.Seq (a, b) -> count a; count b
    | Qec_ast.Guard (_, p) | Qec_ast.ForRange (_, _, _, p) -> count p
    | _ -> () in
  count qec;
  if !ccz <> 1 || !t_states <> 0 then
    fail "%s: expected one CCZ state and no T state, found %d and %d" name !ccz !t_states;
  let bit j q = (j lsr q) land 1 in
  let apply j g = match g with
    | Prog.CCXg (Lit c, Lit x) -> if bit j c = 1 then j lxor (1 lsl x) else j
    | Prog.CCCX (Lit a, Lit b, Lit x) -> if bit j a = 1 && bit j b = 1 then j lxor (1 lsl x) else j
    | _ -> fail "%s: unexpected gate in the reference" name in
  let machine = Rules2.default_machine in
  let factory = Factory_decl.of_fields ["latency",machine.magic_state_latency_ns;
    "output_qubits",3;"workspace_qubits",1;"gates",0;"decoders",0;
    "classical_data_bandwidth",0;"qubit_routing_bandwidth",0] in
  Rules2.factory_ccz := Some factory;
  Rules2.factory_autoccz := Some (Factory_decl.of_fields ["latency",machine.magic_state_latency_ns;
    "output_qubits",9;"workspace_qubits",1;"gates",0;"decoders",0;
    "classical_data_bandwidth",0;"qubit_routing_bandwidth",0]);
  let circuit = Rules2.lower (Rules2.ctx2_of ~m:machine ~factory trivial) qec in
  Rules2.factory_ccz := None;
  Rules2.factory_autoccz := None;
  called_gadgets := [Rules2.extraction_gadget trivial;
    Rules2.extraction_gadget ~dreg:RAncPatch ~name:Rules2.lanc_extraction_gadget_name trivial];
  let qs = List.init 3 (fun k -> "data:" ^ string_of_int k) @ List.init 3 (fun k -> "reference:" ^ string_of_int k) in
  let psi = Array.make 64 zero in
  for j = 0 to 7 do psi.(j lor (j lsl 3)) <- scale (1. /. sqrt 8.) one done;
  let ideal = Array.make 64 zero in
  for j = 0 to 7 do
    ideal.(List.fold_left apply j gates lor (j lsl 3)) <- psi.(j lor (j lsl 3))
  done;
  sampling := true;
  Random.init 2027;
  let trials = 200 in
  for _ = 1 to trials do
    match run [] circuit [ { qs; psi; bits = [] } ] with
    | [ b ] ->
        if List.length b.qs <> 6 then fail "%s: %d extra qubits left live" name (List.length b.qs - 6);
        let keep = List.map (fun key -> position key b.qs) qs in
        let reorder = Array.make 64 zero in
        Array.iteri (fun j a ->
          let k = List.fold_left (fun acc (bit, q) -> acc lor (((j lsr q) land 1) lsl bit)) 0
              (List.mapi (fun bit q -> (bit, q)) keep) in
          reorder.(k) <- a) b.psi;
        let overlap = ref zero and norm = ref 0. in
        Array.iteri (fun k a ->
          overlap := Complex.add !overlap (Complex.mul (Complex.conj ideal.(k)) a);
          norm := !norm +. Complex.norm2 a) reorder;
        if abs_float (Complex.norm !overlap /. sqrt !norm -. 1.) > 1e-9 then
          fail "%s: a trajectory differs from the gate sequence (fidelity %.12f)" name
            (Complex.norm !overlap /. sqrt !norm)
    | _ -> fail "sampling left several branches"
  done;
  sampling := false;
  called_gadgets := [];
  Printf.printf "Toffoli fusion %-12s %d sampled trajectories equal the gates; |Y+> ports %d, no T state\n"
    name trials !y_ports

(* Owner-approved reset (FORMALRV_RESET_READ): ppmc's H, Z readout and flip to
   |0> become a destructive X read and `reset`.  Every sampled trajectory must
   equal the ideal post-measurement state for one outcome, with the guard body
   applied exactly on that outcome, and qubit 0 back in |0>. *)
let check_reset_read ?(hcxh = false) name nq (body : Prog.circ) =
  let circ = Prog.CSeq (Prog.CH (Lit 0), Prog.CSeq (Prog.CMeasure (Lit 0, Lit 0),
    Prog.CCif (Lit 0, Prog.CSeq (body, Prog.CX_ (Lit 0))))) in
  let source = Passes.to_ppm circ in
  Rules1.reset_read_enabled := true;
  Rules1.fuse_cx_enabled := true;
  Rules1.dead_port_read := true;
  Rules1.fuse_hcxh_enabled := hcxh;
  Rules1.fused_hcxh_count := 0;
  Rules1.reset_read_count := 0;
  let r1 = Rules1.ctx_of_code trivial in
  let qec, _, _ = Rules1.lower_in r1 [] [] 0 source in
  Rules1.reset_read_enabled := false;
  Rules1.fuse_cx_enabled := false;
  Rules1.dead_port_read := false;
  Rules1.fuse_hcxh_enabled := false;
  if hcxh && !Rules1.fused_hcxh_count <> 1 then
    fail "%s: expected one fused H.CX.H, found %d" name !Rules1.fused_hcxh_count;
  if !Rules1.reset_read_count <> 1 then
    fail "%s: expected one reset read, found %d" name !Rules1.reset_read_count;
  let resets = count_stmt (function Qec_ast.PrepState (_, Qec_ast.PLogical _) -> true | _ -> false) qec in
  if resets <> 1 then fail "%s: expected one reset, found %d" name resets;
  Unix.putenv "FORMALRV_RESET_READ" "1";
  let circuit = Rules2.lower (Rules2.ctx2_of trivial) qec in
  Unix.putenv "FORMALRV_RESET_READ" "0";
  called_gadgets := [Rules2.extraction_gadget trivial;
    Rules2.extraction_gadget ~dreg:RAncPatch ~name:Rules2.lanc_extraction_gadget_name trivial];
  let size = 1 lsl (2 * nq) in
  let qs = List.init nq (fun k -> "data:" ^ string_of_int k) @ List.init nq (fun k -> "reference:" ^ string_of_int k) in
  let psi = Array.make size zero in
  let dim = 1 lsl nq in
  for j = 0 to dim - 1 do psi.(j lor (j lsl nq)) <- scale (1. /. sqrt (float dim)) one done;
  (* The ideal branch: H on 0, project qubit 0 on [c], then (if c) the body and X on 0. *)
  let rec apply_body psi = function
    | Prog.CSkip -> psi
    | Prog.CSeq (a, b) -> apply_body (apply_body psi a) b
    | Prog.CH (Lit q) -> one_qubit "H" q psi
    | Prog.CX_ (Lit q) -> one_qubit "X" q psi
    | Prog.CCXg (Lit a, Lit b) -> controlled "CNOT" a b psi
    | _ -> fail "%s: unsupported reference gate" name in
  let ideal c =
    let h = one_qubit "H" 0 psi in
    let proj = Array.mapi (fun j a -> if (j land 1 = 1) = c then a else zero) h in
    if c then one_qubit "X" 0 (apply_body proj body) else proj in
  let fidelity target (b : branch) =
    let keep = List.map (fun key -> position key b.qs) qs in
    let reorder = Array.make size zero in
    Array.iteri (fun j a ->
      let k = List.fold_left (fun acc (bit, q) -> acc lor (((j lsr q) land 1) lsl bit)) 0
          (List.mapi (fun bit q -> (bit, q)) keep) in
      reorder.(k) <- a) b.psi;
    let dot = ref zero and n1 = ref 0. and n2 = ref 0. in
    Array.iteri (fun k a ->
      dot := Complex.add !dot (Complex.mul (Complex.conj target.(k)) a);
      n1 := !n1 +. Complex.norm2 a; n2 := !n2 +. Complex.norm2 target.(k)) reorder;
    Complex.norm !dot /. sqrt (!n1 *. !n2) in
  sampling := true;
  Random.init 2029;
  let seen = [| false; false |] in
  for _ = 1 to 100 do
    match run [] circuit [ { qs; psi; bits = [] } ] with
    | [ b ] ->
        if List.length b.qs <> 2 * nq then fail "%s: %d extra qubits left live" name (List.length b.qs - 2 * nq);
        let f0 = fidelity (ideal false) b and f1 = fidelity (ideal true) b in
        if abs_float (f0 -. 1.) < 1e-9 then seen.(0) <- true
        else if abs_float (f1 -. 1.) < 1e-9 then seen.(1) <- true
        else fail "%s: a trajectory matches neither outcome (%.12f, %.12f)" name f0 f1
    | _ -> fail "sampling left several branches"
  done;
  sampling := false;
  called_gadgets := [];
  if not (seen.(0) && seen.(1)) then fail "%s: both outcomes were not sampled" name;
  Printf.printf "reset read %-10s 100 sampled trajectories equal the ideal branch; both outcomes seen
" name

(* Dead-port destructive readout (FORMALRV_DEAD_PORT_READ): ppmc's T injection,
   with its conditional S correction, must still be exactly T (or T-dagger). *)
let check_dead_t negative =
  let rotation : Qppm_ast.rot_sym =
    { rneg = negative; rexp = Lit 3; raxis = [ { Qppm_ast.qubit = Lit 0; kind = Qppm_ast.Z; reg = Qppm_ast.Q; sel = None } ] } in
  let source = Ppmc.inject_t_rot (Lit 0) (Lit 1) (Lit 2) (Lit 0) rotation in
  Rules1.dead_port_read := true;
  let r1 = Rules1.ctx_of_code trivial in
  let qec, _, _ = Rules1.lower_in r1 [] [] 0 source in
  Rules1.dead_port_read := false;
  let reads = ref 0 in
  let rec count = function
    | Qec_ast.Stmt (Qec_ast.MeasLogical _) -> incr reads
    | Qec_ast.Seq (a, b) -> count a; count b
    | Qec_ast.Guard (_, p) | Qec_ast.ForRange (_, _, _, p) -> count p
    | _ -> () in
  count qec;
  if !reads = 0 then fail "no dead-port readout was emitted";
  let machine = Rules2.default_machine in
  let factory = Factory_decl.of_fields ["latency",machine.magic_state_latency_ns;
    "output_qubits",1;"workspace_qubits",1;"gates",0;"decoders",0;
    "classical_data_bandwidth",0;"qubit_routing_bandwidth",0] in
  let circuit = Rules2.lower (Rules2.ctx2_of ~m:machine ~factory trivial) qec in
  called_gadgets := [Rules2.extraction_gadget trivial;
    Rules2.extraction_gadget ~dreg:RAncPatch ~name:Rules2.lanc_extraction_gadget_name trivial];
  let qs = [ "data:0"; "reference:0" ] in
  let psi = Array.make 4 zero in
  psi.(0) <- scale (sqrt 0.5) one; psi.(3) <- scale (sqrt 0.5) one;
  let branches = run [] circuit [ { qs; psi; bits = [] } ] in
  called_gadgets := [];
  let rho = Array.make 16 zero and leftover = ref 0 in
  List.iter (fun b ->
    leftover := max !leftover (List.length b.qs - 2);
    let keep = List.map (fun key -> position key b.qs) qs in
    let kept_mask = List.fold_left (fun m q -> m lor (1 lsl q)) 0 keep in
    let trace_mask = Array.length b.psi - 1 - kept_mask in
    let project j = List.fold_left (fun (n, bit) q -> n lor (((j lsr q) land 1) lsl bit), bit + 1) (0, 0) keep |> fst in
    Array.iteri (fun j a -> Array.iteri (fun k v ->
      if (j lxor k) land trace_mask = 0 then begin
        let index = project j * 4 + project k in
        rho.(index) <- Complex.add rho.(index) (Complex.mul a (Complex.conj v))
      end) b.psi) b.psi) branches;
  let ideal = one_qubit (if negative then "Tdg" else "T") 0 psi in
  let error = ref 0. in
  for j = 0 to 3 do for k = 0 to 3 do
    error := max !error (Complex.norm (Complex.sub rho.(j * 4 + k) (Complex.mul ideal.(j) (Complex.conj ideal.(k)))))
  done done;
  if !error > eps then fail "dead-port T%s injection differs by %.6g" (if negative then "dagger" else "") !error;
  if !leftover <> 0 then fail "dead-port T injection leaves %d ports live" !leftover;
  Printf.printf "dead-port readout T%s: %d destructive reads, %d branches, channel error %.3g, no port left live\n"
    (if negative then "dagger" else "") !reads (List.length branches) !error

(* ── Merged-region rounds (FORMALRV_MERGED_ROUND, _ROUTE_ONCE, _DECODE). ──
   The production R1 lowers `measure Z q[0] Z q[1]` on a three-patch repetition
   code (checks Z0Z1, Z1Z2; Xbar = XXX, Zbar = Z0; declared d = 3, so 3 rounds).
   R2 lowers the merge and its extraction, and maintains the idle patch 2.  The
   input is an encoded Choi state: each patch |a a a> entangled with a
   reference.  The parents' own checks, the idle patch's checks and the joint
   checks all act on it, so the result must be the Lueders instrument of
   Zbar0 Zbar1 with every patch still encoded and nothing left live. *)
let rep3 : Code.block =
  { name = "Rep3"; n = 3; k = 1; d = 3
  ; stabs = [ Code.uniform Code.PZ [0; 1]; Code.uniform Code.PZ [1; 2] ]
  ; log_x = [ Code.uniform Code.PX [0; 1; 2] ]
  ; log_z = [ Code.uniform Code.PZ [0] ]; phases = []; tgates = [] }

let encoded_input patches =
  let n = 3 * patches in
  let qs = List.init n (fun q -> "data:" ^ string_of_int q)
    @ List.init patches (fun p -> "reference:" ^ string_of_int p) in
  let psi = Array.make (1 lsl (n + patches)) zero in
  for a = 0 to (1 lsl patches) - 1 do
    let index = ref 0 in
    for p = 0 to patches - 1 do
      if (a lsr p) land 1 = 1 then index := !index lor (7 lsl (3 * p)) lor (1 lsl (n + p))
    done;
    psi.(!index) <- scale (1. /. sqrt (float (1 lsl patches))) one
  done;
  { qs; psi; bits = [] }

let merged_round_case ?(axis = Qppm_ast.Z) flags =
  List.iter (fun f -> Unix.putenv f "1") flags;
  let letter = match axis with Qppm_ast.X -> "X" | Qppm_ast.Z -> "Z" | Qppm_ast.Y -> "Y" in
  let source = String.concat "\n"
    [ "params  n"; ""; "program[q: 3, c: 1]:";
      Printf.sprintf "  measure %s q[0] %s q[1] -> m[0]" letter letter; "" ] in
  let qec = (Rules1.compile rep3 (Qppm_parse.parse_file source)).Rules1.file in
  let c = Rules2.ctx2_of rep3 in
  c.Rules2.data_patches <- Lit 3;
  let circuit = Rules2.lower c qec.Qec_ast.body in
  List.iter (fun f -> Unix.putenv f "0") flags;
  let outcome = match c.Rules2.last_seam with
    | Some b -> b | None -> fail "merged round: no outcome" in
  let rec count p = match p with
    | Call _ -> 1
    | Seq (a, b) -> count a + count b
    | ForRange (_, _, _, _, b) | Guard (_, b) -> count b
    | _ -> 0 in
  let rec merged_loop p = match p with
    | ForRange (_, _, _, _, b) -> count b > 0 && contains_measure b || merged_loop b
    | Seq (a, b) -> merged_loop a || merged_loop b
    | Guard (_, b) -> merged_loop b
    | _ -> false
  and contains_measure p = match p with
    | Op { kind = Measure BX; _ } -> true
    | Seq (a, b) -> contains_measure a || contains_measure b
    | ForRange (_, _, _, _, b) | Guard (_, b) -> contains_measure b
    | _ -> false in
  let merged = merged_loop circuit in
  if merged <> List.mem "FORMALRV_MERGED_ROUND" flags then
    fail "merged round: joint checks and parent rounds %s one loop"
      (if merged then "share" else "do not share");
  called_gadgets := [Rules2.extraction_gadget rep3];
  let factors = [factor 0 axis; factor 1 axis] in
  let initial = encoded_input 3 in
  let result = run [] circuit [initial] in
  called_gadgets := [];
  let size = Array.length initial.psi in
  let densities = Array.init 2 (fun _ -> Array.make (size*size) zero) in
  List.iter (fun b ->
    if b.qs <> initial.qs then fail "merged round: surgery destroyed data or leaked an ancilla";
    let rho = densities.(if parity [] b.bits outcome then 1 else 0) in
    for j = 0 to size-1 do for k = 0 to size-1 do
      rho.(j*size+k) <- Complex.add rho.(j*size+k) (Complex.mul b.psi.(j) (Complex.conj b.psi.(k)))
    done done) result;
  let ppsi = ideal_pauli rep3 factors initial.qs initial.psi in
  let error = ref 0. in
  for o = 0 to 1 do
    let sign = if o = 0 then 1. else -1. in
    let projected = Array.mapi (fun j a -> scale 0.5 (Complex.add a (scale sign ppsi.(j)))) initial.psi in
    for j = 0 to size-1 do for k = 0 to size-1 do
      error := max !error (Complex.norm (Complex.sub densities.(o).(j*size+k)
        (Complex.mul projected.(j) (Complex.conj projected.(k)))))
    done done
  done;
  if !error > eps then fail "merged round [%s]: instrument differs from Lueders by %.6g"
    (String.concat " " flags) !error;
  Printf.printf "merged round %s%s [%s]: %d branches, instrument error %.3g, extraction calls %d\n"
    letter letter (if flags = [] then "off" else String.concat " " flags) (List.length result) !error (count circuit)

let check_merged_round () =
  let all = [ "FORMALRV_MERGED_ROUND"; "FORMALRV_MERGE_ROUTE_ONCE"; "FORMALRV_MERGE_DECODE" ] in
  merged_round_case [];
  merged_round_case [ "FORMALRV_MERGED_ROUND" ];
  merged_round_case all;
  (* Xbar = XXX: the X-type merge's joint check has 3 + 3 + 1 sites, so the
     cat-state path is taken. *)
  merged_round_case ~axis:Qppm_ast.X [ "FORMALRV_CAT_CHECK" ];
  merged_round_case ~axis:Qppm_ast.X ("FORMALRV_CAT_CHECK" :: all);
  (* Every block, the idle patch included, runs its round inside each merged
     round (FORMALRV_MERGE_IDLE). *)
  merged_round_case ("FORMALRV_MERGE_IDLE" :: all);
  merged_round_case ~axis:Qppm_ast.X ("FORMALRV_MERGE_IDLE" :: "FORMALRV_CAT_CHECK" :: all)

(* ── Standard four-layer round (FORMALRV_STANDARD_ROUND, with local checks). ──
   Two rounds on the distance-3 rotated surface code from |0...0>.  Each check
   must be measured projectively: the second round repeats the first round's
   outcome on every branch.  A Pauli error inserted between the rounds must
   flip exactly the checks of the other type that contain its qubit.  The same
   test runs the existing coloured schedule as a control. *)
let check_standard_round () =
  let code = Code.of_name "surface" 3 in
  let n = code.Code.n and checks = List.length code.Code.stabs in
  let round c k = Rules2.surface_round c (Lit 0) (Lit (k * checks)) (Lit (k * checks)) in
  (* CNOT depth of the emission order: each CNOT starts one layer after the latest
     CNOT on either of its qubits, which is the dependency the packer keeps. *)
  let cnot_depth p =
    let ready = Hashtbl.create 64 and depth = ref 0 in
    let rec walk = function
      | Op { kind = Gate2q _; sites; _ } ->
          let keys = List.map (qkey []) sites in
          let start = List.fold_left (fun m k -> max m (Option.value ~default:0 (Hashtbl.find_opt ready k))) 0 keys in
          List.iter (fun k -> Hashtbl.replace ready k (start + 1)) keys;
          depth := max !depth (start + 1)
      | Seq (a, b) -> walk a; walk b
      | _ -> () in
    walk p; !depth in
  List.iter (fun standard ->
    Rules2.local_checks := true;
    Unix.putenv "FORMALRV_STANDARD_ROUND" (if standard then "1" else "0");
    let c = Rules2.ctx2_of code in
    let first = round c 0 in
    let second = round c 1 in
    Unix.putenv "FORMALRV_STANDARD_ROUND" "0";
    Rules2.local_checks := false;
    let emitted = cnot_depth first in
    if standard && emitted <> 4 then fail "standard round has CNOT depth %d, not 4" emitted;
    let initial = { qs = List.init n (fun q -> "data:" ^ string_of_int q);
                    psi = Array.init (1 lsl n) (fun j -> if j = 0 then one else zero); bits = [] } in
    let outcome b k j = match List.assoc_opt (Printf.sprintf "syndrome:%d" (k * checks + j)) b.bits with
      | Some v -> v | None -> fail "standard round: check %d of round %d was not read" j k in
    let errors = None :: List.concat_map (fun q -> [ Some ("X", q); Some ("Z", q) ]) (List.init n Fun.id) in
    List.iter (fun error ->
      let after = run [] first [ initial ] in
      let after = match error with
        | None -> after
        | Some (axis, q) -> List.map (fun b ->
            { b with psi = one_qubit axis (position ("data:" ^ string_of_int q) b.qs) b.psi }) after in
      let final = run [] second after in
      List.iter (fun b ->
        if b.qs <> initial.qs then fail "standard round leaves ancillas live";
        List.iteri (fun j (h : Code.oper) ->
          let expected = match error with
            | None -> false
            | Some (axis, q) ->
                List.mem q (Code.support h)
                && Code.uniform_kind h = Some (if axis = "X" then Code.PZ else Code.PX) in
          if (outcome b 0 j <> outcome b 1 j) <> expected then
            fail "%s round: check %d %s under %s" (if standard then "standard" else "coloured") j
              (if expected then "did not flip" else "flipped")
              (match error with None -> "no error" | Some (a, q) -> Printf.sprintf "%s on %d" a q))
          code.Code.stabs) final) errors;
    Printf.printf "%s round (surface d3): CNOT depth %d; repeats and flips exactly under %d error cases\n"
      (if standard then "standard" else "coloured") emitted (List.length errors)) [ false; true ];
  (match Rules2.standard_layers (Code.of_name "surface" 27) with
   | Some _ -> print_endline "standard round: the d = 27 rotated surface code passes the layer and order checks"
   | None -> fail "standard round: the d = 27 surface code is not recognised")

(* ── Spacelike carry (scratch; AutoCCZ s.5, owner go-ahead 2026-09-27). ────
   One adder trip: a Bell pair (A, B), the carry a teleported into B, then the
   MAJ box on (B, b, cin).  Wires: 0 = a, 1 = b, 2 = cin, 3 = A, 4 = B. *)
let spacelike_trip_circuit () =
  let cx c x = Prog.CCXg (Lit c, Lit x) and ccx a b x = Prog.CCCX (Lit a, Lit b, Lit x) in
  let h q = Prog.CH (Lit q) and x q = Prog.CX_ (Lit q) in
  let seq = function [] -> Prog.CSkip | g :: gs -> List.fold_left (fun acc y -> Prog.CSeq (acc, y)) g gs in
  seq [ h 3; cx 3 4;
        cx 0 3; h 0; Prog.CMeasure (Lit 0, Lit 0); Prog.CMeasure (Lit 3, Lit 1);
        Prog.CCif (Lit 1, x 4); Prog.CCif (Lit 0, seq [ h 4; x 4; h 4 ]);
        cx 2 1; cx 2 4; ccx 4 1 2 ]

let spacelike_probe () =
  let source = Passes.to_ppm (spacelike_trip_circuit ()) in
  Rules1.fuse_toffoli_enabled := true;
  Rules1.dead_port_read := true;
  Rules1.autoccz_enabled := true;
  Rules1.fuse_cx_pair_enabled := true;
  Rules1.fuse_cx_enabled := true;
  let r1 = Rules1.ctx_of_code trivial in
  let qec, _, _ = Rules1.lower_in r1 [] [] 0 source in
  List.iter print_endline (Qec_print.prog_lines "LogicData" 0 qec)

(* The teleport as Pauli-product measurements and frames: A, B start in |+>;
   Z_A Z_B makes the Bell pair (frame X_B); X_a X_A, Z_a, Z_A read the Bell
   basis (frames X_B, X_B, Z_B).  Then the MAJ box on (B, b, cin), fused and
   AutoCCZ-lowered by R1.  Wires: 0 = a, 1 = b, 2 = cin, 3 = A, 4 = B. *)
let spacelike_trip_qec () =
  let f q k : Qppm_ast.pfactor = { Qppm_ast.qubit = Lit q; kind = k; reg = Qppm_ast.Q; sel = None } in
  let m s : Qppm_ast.csite = { Qppm_ast.cidx = Lit s; creg = Qppm_ast.C } in
  let open Qppm_ast in
  let teleport = seq_all [
    MeasP ([ f 3 Z; f 4 Z ], m 100); Cond (m 100, FrameP [ f 4 X ]);
    MeasP ([ f 0 X; f 3 X ], m 101); MeasP ([ f 0 Z ], m 102); MeasP ([ f 3 Z ], m 103);
    Cond (m 102, FrameP [ f 4 X ]); Cond (m 103, FrameP [ f 4 X ]); Cond (m 101, FrameP [ f 4 Z ]) ] in
  let cx c x = Prog.CCXg (Lit c, Lit x) and ccx a b x = Prog.CCCX (Lit a, Lit b, Lit x) in
  let box = Passes.to_ppm (Prog.CSeq (Prog.CSeq (cx 2 1, cx 2 4), ccx 4 1 2)) in
  Rules1.fuse_toffoli_enabled := true;
  Rules1.dead_port_read := true;
  Rules1.autoccz_enabled := true;
  Rules1.fuse_cx_pair_enabled := true;
  Rules1.fused_toffoli_count := 0;
  let r1 = Rules1.ctx_of_code trivial in
  let t_qec, _, _ = Rules1.lower_in r1 [] [] 0 teleport in
  let b_qec, _, _ = Rules1.lower_in r1 [] [] 0 box in
  Rules1.fuse_toffoli_enabled := false;
  Rules1.dead_port_read := false;
  Rules1.autoccz_enabled := false;
  Rules1.fuse_cx_pair_enabled := false;
  if !Rules1.fused_toffoli_count <> 1 then fail "spacelike trip: the box's Toffoli was not fused";
  t_qec, b_qec

let rec max_bit acc = function
  | Qec_ast.Skip | Qec_ast.Call _ -> acc
  | Qec_ast.Seq (a, b) -> max_bit (max_bit acc a) b
  | Qec_ast.ForRange (_, _, _, p) | Qec_ast.Guard (_, p) -> max_bit acc p
  | Qec_ast.Stmt s ->
      let hi (b : Qec_ast.band) = match Gexpr.fold b.hi with Lit n -> n | _ -> 0 in
      (match s with
       | Qec_ast.MergeOp (_, Some m) -> max acc (hi m.mout)
       | Qec_ast.MeasLogical (_, b)
       | Qec_ast.ParityRec (_, _, _, _, b) -> max acc (hi b)
       | _ -> acc)

(* Every sampled trajectory of [qec] must equal MAJ on (a, b, cin) with the
   carry wire delivered on B, a and A consumed.  Returns the lowered listing. *)
let spacelike_simulate ?(trials = 200) name qec =
  let machine = Rules2.default_machine in
  let factory = Factory_decl.of_fields ["latency",machine.magic_state_latency_ns;
    "output_qubits",3;"workspace_qubits",1;"gates",0;"decoders",0;
    "classical_data_bandwidth",0;"qubit_routing_bandwidth",0] in
  Rules2.factory_ccz := Some factory;
  Rules2.factory_autoccz := Some (Factory_decl.of_fields ["latency",machine.magic_state_latency_ns;
    "output_qubits",9;"workspace_qubits",1;"gates",0;"decoders",0;
    "classical_data_bandwidth",0;"qubit_routing_bandwidth",0]);
  let circuit = Rules2.lower (Rules2.ctx2_of ~m:machine ~factory trivial) qec in
  Rules2.factory_ccz := None;
  Rules2.factory_autoccz := None;
  called_gadgets := [Rules2.extraction_gadget trivial;
    Rules2.extraction_gadget ~dreg:RAncPatch ~name:Rules2.lanc_extraction_gadget_name trivial];
  (* Qubit order: data 0..4, reference 0..2; a, b, cin entangled with the
     references, A and B in |+>. *)
  let qs = List.init 5 (fun k -> "data:" ^ string_of_int k) @ List.init 3 (fun k -> "reference:" ^ string_of_int k) in
  let psi = Array.make 256 zero in
  for j = 0 to 7 do
    for ab = 0 to 3 do
      let a = j land 1 and b = (j lsr 1) land 1 and c = (j lsr 2) land 1 in
      let idx = a lor (b lsl 1) lor (c lsl 2) lor ((ab land 1) lsl 3) lor ((ab lsr 1) lsl 4) lor (j lsl 5) in
      psi.(idx) <- scale (1. /. sqrt 32.) one
    done
  done;
  (* Ideal on the live order [B; b; cin; ref0; ref1; ref2]. *)
  let maj x y z = let y = y lxor z and x = x lxor z in let z = z lxor (x land y) in x, y, z in
  let ideal = Array.make 64 zero in
  for j = 0 to 7 do
    let x, y, z = maj (j land 1) ((j lsr 1) land 1) ((j lsr 2) land 1) in
    ideal.(x lor (y lsl 1) lor (z lsl 2) lor (j lsl 3)) <- scale (1. /. sqrt 8.) one
  done;
  let live = [ "data:4"; "data:1"; "data:2"; "reference:0"; "reference:1"; "reference:2" ] in
  (* a and A may stay live after non-destructive reads, as a product factor. *)
  let spare = [ "data:0"; "data:3" ] in
  sampling := true;
  Random.init 2031;
  let started = Sys.time () and widest = ref 0 in
  for _ = 1 to trials do
    match run [] circuit [ { qs; psi; bits = [] } ] with
    | [ b ] ->
        widest := max !widest (List.length b.qs);
        let extra = List.filter (fun q -> not (List.mem q live)) b.qs in
        if List.exists (fun q -> not (List.mem q spare)) extra
           || List.exists (fun q -> not (List.mem q b.qs)) live then
          fail "%s: live qubits %s" name (String.concat "," b.qs);
        let keep = List.map (fun key -> position key b.qs) (live @ extra) in
        let size = 1 lsl List.length keep in
        let reorder = Array.make size zero in
        Array.iteri (fun j a ->
          let k = List.fold_left (fun acc (bit, q) -> acc lor (((j lsr q) land 1) lsl bit)) 0
              (List.mapi (fun bit q -> (bit, q)) keep) in
          reorder.(k) <- a) b.psi;
        let norm = Array.fold_left (fun s a -> s +. Complex.norm2 a) 0. reorder in
        let total = ref 0. in
        for s = 0 to (size / 64) - 1 do
          let overlap = ref zero in
          for k = 0 to 63 do
            overlap := Complex.add !overlap (Complex.mul (Complex.conj ideal.(k)) reorder.(k lor (s lsl 6)))
          done;
          total := !total +. Complex.norm2 !overlap
        done;
        let fidelity = sqrt (!total /. norm) in
        if abs_float (fidelity -. 1.) > 1e-9 then
          fail "%s: a trajectory differs from MAJ with the carry on B (fidelity %.12f)" name fidelity
    | _ -> fail "sampling left several branches"
  done;
  sampling := false;
  called_gadgets := [];
  Printf.printf "  %s: %d trajectories, %.1f s
%!" name trials (Sys.time () -. started);
  circuit

let spacelike_check () =
  let t_qec, b_qec = spacelike_trip_qec () in
  let original = Qec_ast.Seq (t_qec, b_qec) in
  if Sys.getenv_opt "SPACELIKE_SKIP_ORIGINAL" <> Some "1" then
    ignore (spacelike_simulate "teleport then box" original);
  let box_items = Spacelike.flatten b_qec in
  let hoisted p = List.memq p box_items in
  let rewritten = Spacelike.rewrite ~hoisted ~fresh_bits:(max_bit 0 original + 1) original in
  if Sys.getenv_opt "SPACELIKE_PRINT" = Some "1" then
    List.iter print_endline (Qec_print.prog_lines "LogicData" 0 rewritten);
  (* The box's merges must now precede the Bell measurement's X_a X_A merge. *)
  let items = Spacelike.flatten rewritten in
  let position_of pred = let rec go i = function
      | [] -> fail "spacelike: statement not found" | x :: r -> if pred x then i else go (i + 1) r in go 0 items in
  let bell = position_of (function
    | Qec_ast.Stmt (Qec_ast.MergeOp (t, _)) ->
        List.exists (fun (f : Qec_ast.lfactor) -> f.lfam = "LogicData" && Gexpr.fold f.patch = Lit 0) t
    | _ -> false) in
  let toffoli = position_of (function
    | Qec_ast.Stmt (Qec_ast.MergeOp (t, _)) ->
        List.exists (fun (f : Qec_ast.lfactor) -> Gexpr.fold f.patch = Lit 2
          && f.lfam = "LogicData" && f.lkind = Qppm_ast.X) t
    | _ -> false) in
  if toffoli > bell then
    fail "spacelike: the box's Toffoli merge (at %d) still follows the Bell measurement (at %d)" toffoli bell;
  ignore (spacelike_simulate ~trials:20 "box before teleport" rewritten);
  Printf.printf "spacelike trip: sampled trajectories of the rewritten trip equal MAJ with the carry teleported (box merge %d before Bell merge %d)\n" toffoli bell

(* Two boxes with the carry teleported out and back.  Wires: 0 = carry in,
   1 = b0, 2 = a0, 3 = b1, 4 = a1, 5 = A0, 6 = B0, 7 = A'.  MAJ0 on (0, 1, 2);
   a0 teleported into B0; MAJ1 on (B0, 3, 4); a0 re-prepared in |+> (X read and
   frame), Bell pair (A', a0), B0 teleported back into a0.  The whole must be
   MAJ0 on (0, 1, 2) then MAJ1 on (2, 3, 4). *)
let spacelike_chain_segments () =
  let f q k : Qppm_ast.pfactor = { Qppm_ast.qubit = Lit q; kind = k; reg = Qppm_ast.Q; sel = None } in
  let m s : Qppm_ast.csite = { Qppm_ast.cidx = Lit s; creg = Qppm_ast.C } in
  let open Qppm_ast in
  let cx c x = Prog.CCXg (Lit c, Lit x) and ccx a b x = Prog.CCCX (Lit a, Lit b, Lit x) in
  let maj a b o = Passes.to_ppm (Prog.CSeq (Prog.CSeq (cx o b, cx o a), ccx a b o)) in
  let tele_out = seq_all [
    MeasP ([ f 5 Z; f 6 Z ], m 100); Cond (m 100, FrameP [ f 6 X ]);
    MeasP ([ f 2 X; f 5 X ], m 101); MeasP ([ f 2 Z ], m 102); MeasP ([ f 5 Z ], m 103);
    Cond (m 102, FrameP [ f 6 X ]); Cond (m 103, FrameP [ f 6 X ]); Cond (m 101, FrameP [ f 6 Z ]) ] in
  let tele_back = seq_all [
    MeasP ([ f 2 X ], m 104); Cond (m 104, FrameP [ f 2 Z ]);
    MeasP ([ f 7 Z; f 2 Z ], m 105); Cond (m 105, FrameP [ f 2 X ]);
    MeasP ([ f 6 X; f 7 X ], m 106); MeasP ([ f 6 Z ], m 107); MeasP ([ f 7 Z ], m 108);
    Cond (m 107, FrameP [ f 2 X ]); Cond (m 108, FrameP [ f 2 X ]); Cond (m 106, FrameP [ f 2 Z ]) ] in
  Rules1.fuse_toffoli_enabled := true;
  Rules1.dead_port_read := true;
  Rules1.autoccz_enabled := true;
  Rules1.fuse_cx_pair_enabled := true;
  Rules1.fused_toffoli_count := 0;
  let r1 = Rules1.ctx_of_code trivial in
  let lower p = let q, _, _ = Rules1.lower_in r1 [] [] 0 p in q in
  let b0 = lower (maj 0 1 2) in
  let t_out = lower tele_out in
  let b1 = lower (maj 6 3 4) in
  let t_back = lower tele_back in
  Rules1.fuse_toffoli_enabled := false;
  Rules1.dead_port_read := false;
  Rules1.autoccz_enabled := false;
  Rules1.fuse_cx_pair_enabled := false;
  if !Rules1.fused_toffoli_count <> 2 then fail "spacelike chain: expected two fused Toffolis";
  b0, t_out, b1, t_back

let spacelike_chain_simulate ?(trials = 12) name qec =
  let machine = Rules2.default_machine in
  let factory = Factory_decl.of_fields ["latency",machine.magic_state_latency_ns;
    "output_qubits",3;"workspace_qubits",1;"gates",0;"decoders",0;
    "classical_data_bandwidth",0;"qubit_routing_bandwidth",0] in
  Rules2.factory_ccz := Some factory;
  Rules2.factory_autoccz := Some (Factory_decl.of_fields ["latency",machine.magic_state_latency_ns;
    "output_qubits",9;"workspace_qubits",1;"gates",0;"decoders",0;
    "classical_data_bandwidth",0;"qubit_routing_bandwidth",0]);
  let circuit = Rules2.lower (Rules2.ctx2_of ~m:machine ~factory trivial) qec in
  Rules2.factory_ccz := None;
  Rules2.factory_autoccz := None;
  called_gadgets := [Rules2.extraction_gadget trivial;
    Rules2.extraction_gadget ~dreg:RAncPatch ~name:Rules2.lanc_extraction_gadget_name trivial];
  let qs = List.init 8 (fun k -> "data:" ^ string_of_int k) in
  let maj x y z = let y = y lxor z and x = x lxor z in let z = z lxor (x land y) in x, y, z in
  let chain j =
    let w = Array.init 5 (fun i -> (j lsr i) land 1) in
    let x, y, z = maj w.(0) w.(1) w.(2) in w.(0) <- x; w.(1) <- y; w.(2) <- z;
    let x, y, z = maj w.(2) w.(3) w.(4) in w.(2) <- x; w.(3) <- y; w.(4) <- z;
    Array.fold_left (fun (acc, i) b -> (acc lor (b lsl i), i + 1)) (0, 0) w |> fst in
  let live = List.init 5 (fun k -> "data:" ^ string_of_int k) in
  let spare = [ "data:5"; "data:6"; "data:7" ] in
  Random.init 2033;
  sampling := true;
  let started = Sys.time () in
  for _ = 1 to trials do
    (* A random product input on wires 0..4; A0, B0, A' in |+>. *)
    let wire () =
      let a = Random.float 1. and ph = Random.float 6.283 in
      let b = sqrt (1. -. a *. a) in
      ({ Complex.re = a; im = 0. }, { Complex.re = b *. cos ph; im = b *. sin ph }) in
    let wires = Array.init 5 (fun _ -> wire ()) in
    let psi = Array.make 256 zero and input = Array.make 32 zero in
    for j = 0 to 31 do
      let amp = ref one in
      for i = 0 to 4 do
        let a, b = wires.(i) in amp := Complex.mul !amp (if (j lsr i) land 1 = 0 then a else b)
      done;
      input.(j) <- !amp;
      for s = 0 to 7 do psi.(j lor (s lsl 5)) <- scale (1. /. sqrt 8.) !amp done
    done;
    let ideal = Array.make 32 zero in
    Array.iteri (fun j a -> ideal.(chain j) <- a) input;
    match run [] circuit [ { qs; psi; bits = [] } ] with
    | [ b ] ->
        let extra = List.filter (fun q -> not (List.mem q live)) b.qs in
        if List.exists (fun q -> not (List.mem q spare)) extra
           || List.exists (fun q -> not (List.mem q b.qs)) live then
          fail "%s: live qubits %s" name (String.concat "," b.qs);
        let keep = List.map (fun key -> position key b.qs) (live @ extra) in
        let size = 1 lsl List.length keep in
        let reorder = Array.make size zero in
        Array.iteri (fun j a ->
          let k = List.fold_left (fun acc (bit, q) -> acc lor (((j lsr q) land 1) lsl bit)) 0
              (List.mapi (fun bit q -> (bit, q)) keep) in
          reorder.(k) <- a) b.psi;
        let norm = Array.fold_left (fun s a -> s +. Complex.norm2 a) 0. reorder in
        let total = ref 0. in
        for s = 0 to (size / 32) - 1 do
          let overlap = ref zero in
          for k = 0 to 31 do
            overlap := Complex.add !overlap (Complex.mul (Complex.conj ideal.(k)) reorder.(k lor (s lsl 5)))
          done;
          total := !total +. Complex.norm2 !overlap
        done;
        let fidelity = sqrt (!total /. norm) in
        if abs_float (fidelity -. 1.) > 1e-9 then
          fail "%s: a trajectory differs from the two-box MAJ chain (fidelity %.12f)" name fidelity
    | _ -> fail "sampling left several branches"
  done;
  sampling := false;
  called_gadgets := [];
  Printf.printf "  %s: %d random inputs and outcomes, %.1f s\n%!" name trials (Sys.time () -. started)

let spacelike_chain_check () =
  let b0, t_out, b1, t_back = spacelike_chain_segments () in
  let seq = List.fold_left (fun acc p -> Qec_ast.Seq (acc, p)) Qec_ast.Skip in
  let original = seq [ b0; t_out; b1; t_back ] in
  if Sys.getenv_opt "SPACELIKE_SKIP_ORIGINAL" <> Some "1" then
    spacelike_chain_simulate "chain, program order" original;
  let box1 = Spacelike.flatten b1 and out_items = Spacelike.flatten t_out in
  let first_out = List.hd out_items in
  let rewritten = Spacelike.rewrite ~hoisted:(fun p -> List.memq p box1)
      ~barrier:(fun p -> p == first_out) ~fresh_bits:(max_bit 0 original + 1) original in
  if Sys.getenv_opt "SPACELIKE_PRINT" = Some "1" then
    List.iter print_endline (Qec_print.prog_lines "LogicData" 0 rewritten);
  spacelike_chain_simulate "chain, box 1 ahead of the Bell measurement" rewritten;
  (* Reaction-limited order: every frame after all units on its blocks, so the
     Bell measurement of a0 no longer waits for box 0's classical tail; box 0's
     (choice AND outcome) frames on a0 reach B0 as record-AND corrections. *)
  let deferred = Spacelike.rewrite ~hoisted:(fun p -> List.memq p box1)
      ~barrier:(fun p -> p == first_out) ~defer_frames:true
      ~fresh_bits:(max_bit 0 original + 1) original in
  let ands = ref 0 in
  List.iter (function
    | Qec_ast.Stmt (Qec_ast.ParityRec (_, _, _, sels, _)) when List.length sels > 1 -> incr ands
    | _ -> ()) (Spacelike.flatten deferred);
  if !ands = 0 then fail "spacelike chain: deferring the frames used no record AND";
  if Sys.getenv_opt "SPACELIKE_PRINT" = Some "2" then
    List.iter print_endline (Qec_print.prog_lines "LogicData" 0 deferred);
  spacelike_chain_simulate "chain, frames deferred (record AND)" deferred;
  Printf.printf "spacelike chain: the rewritten two-box chain equals MAJ0 then MAJ1 (%d record ANDs when deferred)
" !ands

(* Three generated trips (Spacelike_chain.trip), unrolled on the chain
   c = 0, b0 = 1, a0 = 2, b1 = 3, a1 = 4, b2 = 5, a2 = 6, then the last trip's
   exported frames: must equal MAJ(c, b0, a0); MAJ(a0, b1, a1); MAJ(a1, b2, a2). *)
let rec map_data f = function
  | Qec_ast.Skip | Qec_ast.Call _ as p -> p
  | Qec_ast.Seq (x, y) -> Qec_ast.Seq (map_data f x, map_data f y)
  | Qec_ast.ForRange (v, lo, hi, b) -> Qec_ast.ForRange (v, lo, hi, map_data f b)
  | Qec_ast.Guard (s, b) -> Qec_ast.Guard (s, map_data f b)
  | Qec_ast.Stmt s ->
      let t = List.map f in
      Qec_ast.Stmt (match s with
        | Qec_ast.MergeOp (tg, m) -> Qec_ast.MergeOp (t tg, m)
        | Qec_ast.Extract (r, Some si) ->
            Qec_ast.Extract (r, Some { si with Qec_ast.eparents = Option.map t si.Qec_ast.eparents })
        | Qec_ast.Split (Some sp) -> Qec_ast.Split (Some { sp with Qec_ast.yields = t sp.Qec_ast.yields })
        | Qec_ast.Frame tg -> Qec_ast.Frame (t tg)
        | Qec_ast.CondFrame (l, tg) -> Qec_ast.CondFrame (l, t tg)
        | Qec_ast.MeasLogical (x, b) -> Qec_ast.MeasLogical (f x, b)
        | Qec_ast.PrepState (s, Qec_ast.PLogical x) -> Qec_ast.PrepState (s, Qec_ast.PLogical (f x))
        | x -> x)

let spacelike_loop_check ?(kind = "MAJ") () =
  let cx c x = Prog.CCXg (Lit c, Lit x) and ccx a b x = Prog.CCCX (Lit a, Lit b, Lit x) in
  (* MAJ(c, b, a) = CX(a,b) CX(a,c) CCX(c,b,a), the carry leaving on a (formal 2);
     UMA(c, b, a) = CCX(c,b,a) CX(a,c) CX(c,b), the carry arriving on a and
     leaving on c (formal 0), as in relocUmaChainRev.  The reversed boxes are the
     reversed circuits (as `uncompute` builds them): REVMAJ runs like UMA
     (!rev!relocMajChain), REVUMA like MAJ (!rev!relocUmaChainRev). *)
  let seq3 a b c = Prog.CSeq (Prog.CSeq (a, b), c) in
  let source = match kind with
    | "UMA" -> seq3 (ccx 0 1 2) (cx 2 0) (cx 0 1)
    | "REVMAJ" -> seq3 (ccx 0 1 2) (cx 2 0) (cx 2 1)
    | "REVUMA" -> seq3 (cx 0 1) (cx 2 0) (ccx 0 1 2)
    | _ -> seq3 (cx 2 1) (cx 2 0) (ccx 0 1 2) in
  let uma = kind = "UMA" || kind = "REVMAJ" in
  let incoming, outgoing = if uma then Lit 2, Lit 0 else Lit 0, Lit 2 in
  Rules1.fuse_toffoli_enabled := true;
  Rules1.dead_port_read := true;
  Rules1.autoccz_enabled := true;
  Rules1.fuse_cx_pair_enabled := true;
  (* SPACELIKE_GE_FLAGS=1: the R1 rules that produced the GE2021 .qec
     (ge_cp_repro/pairs_hz/run.sh), so the box has the same shape. *)
  let ge = Sys.getenv_opt "SPACELIKE_GE_FLAGS" = Some "1" in
  let ge_rules = [ Rules1.fuse_cx_enabled; Rules1.fuse_cz_enabled; Rules1.fuse_fanout_enabled;
                   Rules1.fuse_ccz_enabled; Rules1.fuse_hcxh_enabled ] in
  if ge then List.iter (fun r -> r := true) ge_rules;
  let r1 = Rules1.ctx_of_code trivial in
  let box, _, _ = Rules1.lower_in r1 [] [] 0 (Passes.to_ppm source) in
  if ge then List.iter (fun r -> r := false) ge_rules;
  Rules1.fuse_toffoli_enabled := false;
  Rules1.dead_port_read := false;
  Rules1.autoccz_enabled := false;
  Rules1.fuse_cx_pair_enabled := false;
  let fam = "LogicData" in
  (* The GE2021 layout: stride s per trip; the first trip at its own base, a later
     trip called at the previous trip's base, its own records at [s, 2s), the
     exports at x (first) and s + x (later). *)
  let s = if kind = "MAJ" then 2000 else 4000 in
  let gen ?own_at ?import_at ?export_at imports =
    Spacelike_chain.trip ~box ~data_fam:fam ~a:incoming ~cin:outgoing ~imports ?own_at ?import_at ?export_at () in
  let first0 = gen [] in
  let later0 = gen ~own_at:s first0.exports in
  let x = max first0.width later0.width in
  let first = gen ~export_at:x [] in
  let later = gen ~own_at:s ~import_at:x ~export_at:(s + x) first.exports in
  let e = List.fold_left (fun n (b, _) -> n + List.length b) 0 first.exports in
  if x + e > s then fail "spacelike loop: the trip needs %d record bits, stride %d" (x + e) s;
  if List.map fst later.exports <> List.map fst first.exports then
    fail "spacelike loop: the export layout differs between trips";
  Printf.printf "  trip: %d exported frames (%d condition bits), width %d (first %d)\n%!"
    (List.length first.exports) (List.fold_left (fun n (b, _) -> n + List.length b) 0 first.exports)
    later.width first.width;
  (* Wires (formal 0, formal 1, formal 2) per trip; a trip's outgoing block is
     the next trip's incoming one. *)
  let all_wires = if uma then [| (4, 5, 6); (2, 3, 4); (0, 1, 2) |] else [| (0, 1, 2); (2, 3, 4); (4, 5, 6) |] in
  let ntrips = match Sys.getenv_opt "SPACELIKE_TRIPS" with Some n -> int_of_string n | None -> 3 in
  let wires = Array.sub all_wires 0 ntrips in
  let last_a = let (c, _, a) = wires.(ntrips - 1) in if uma then c else a in
  let ext = Spacelike_chain.extents in
  let la = ref 0 and anc = ref 0 and syn = ref 0 in
  let trips = Array.to_list (Array.mapi (fun k (c, b, a) ->
    let t = if k = 0 then first else later in
    let place (f : Qec_ast.lfactor) =
      if f.lfam <> fam then f else
      match Gexpr.fold f.patch with
      | Lit 0 -> { f with patch = Lit c } | Lit 1 -> { f with patch = Lit b }
      | Lit 2 -> { f with patch = Lit a } | _ -> fail "spacelike loop: unexpected data block" in
    let e = ext t.body in
    let base = if k = 0 then 0 else (k - 1) * s in
    let body = Spacelike_chain.shift_all ~bits:base ~la:!la ~anc:!anc ~syn:!syn (map_data place t.body) in
    la := !la + e.la; anc := !anc + e.anc; syn := !syn + e.syn;
    body) wires) in
  let export_base = (ntrips - 1) * s + x in
  (* Epilogue: the last trip's exports, now at [!bits + offset], on a2 = 6. *)
  let epilogue = List.map (fun (offs, tg) ->
    let tg = List.map (fun (f : Qec_ast.lfactor) -> { f with patch = Lit last_a }) tg in
    if offs = [] then Qec_ast.Stmt (Qec_ast.Frame tg) else
    Qec_ast.Stmt (Qec_ast.CondFrame (List.map (fun o ->
      Qec_ast.SelBits (Qec_ast.CRec, { lo = Lit (export_base + o); hi = Lit (export_base + o + 1) }, 0)) offs, tg)))
      (if ntrips = 1 then first.exports else later.exports) in
  let program = Spacelike.seq_of (trips @ epilogue) in
  if Sys.getenv_opt "SPACELIKE_PRINT" = Some "3" then
    List.iter print_endline (Qec_print.prog_lines "LogicData" 0 program);
  (* Simulate: 7 data wires, random product inputs. *)
  let machine = Rules2.default_machine in
  let factory = Factory_decl.of_fields ["latency",machine.magic_state_latency_ns;
    "output_qubits",3;"workspace_qubits",1;"gates",0;"decoders",0;
    "classical_data_bandwidth",0;"qubit_routing_bandwidth",0] in
  Rules2.factory_ccz := Some factory;
  Rules2.factory_autoccz := Some (Factory_decl.of_fields ["latency",machine.magic_state_latency_ns;
    "output_qubits",9;"workspace_qubits",1;"gates",0;"decoders",0;
    "classical_data_bandwidth",0;"qubit_routing_bandwidth",0]);
  Unix.putenv "FORMALRV_RESET_READ" "1";
  let circuit = Rules2.lower (Rules2.ctx2_of ~m:machine ~factory trivial) program in
  Unix.putenv "FORMALRV_RESET_READ" "0";
  Rules2.factory_ccz := None;
  Rules2.factory_autoccz := None;
  called_gadgets := [Rules2.extraction_gadget trivial;
    Rules2.extraction_gadget ~dreg:RAncPatch ~name:Rules2.lanc_extraction_gadget_name trivial];
  let qs = List.init 7 (fun k -> "data:" ^ string_of_int k) in
  let maj x y z = let y = y lxor z and x = x lxor z in let z = z lxor (x land y) in x, y, z in
  let uma_f x y z = let z = z lxor (x land y) in let x = x lxor z in let y = y lxor x in x, y, z in
  let revmaj x y z = let z = z lxor (x land y) in let x = x lxor z in let y = y lxor z in x, y, z in
  let revuma x y z = let y = y lxor x in let x = x lxor z in let z = z lxor (x land y) in x, y, z in
  let box_f = match kind with "UMA" -> uma_f | "REVMAJ" -> revmaj | "REVUMA" -> revuma | _ -> maj in
  let chain j =
    let w = Array.init 7 (fun i -> (j lsr i) land 1) in
    Array.iter (fun (c, b, a) -> let x, y, z = box_f w.(c) w.(b) w.(a) in w.(c) <- x; w.(b) <- y; w.(a) <- z) wires;
    Array.fold_left (fun (acc, i) b -> (acc lor (b lsl i), i + 1)) (0, 0) w |> fst in
  Random.init 2035;
  sampling := true;
  let started = Sys.time () in
  let trials = match Sys.getenv_opt "SPACELIKE_TRIALS" with Some n -> int_of_string n | None -> 4 in
  for _ = 1 to trials do
    let wire () =
      let a = Random.float 1. and ph = Random.float 6.283 in
      let b = sqrt (1. -. a *. a) in
      ({ Complex.re = a; im = 0. }, { Complex.re = b *. cos ph; im = b *. sin ph }) in
    let ws = Array.init 7 (fun _ -> wire ()) in
    let psi = Array.make 128 zero in
    for j = 0 to 127 do
      let amp = ref one in
      for i = 0 to 6 do let a, b = ws.(i) in amp := Complex.mul !amp (if (j lsr i) land 1 = 0 then a else b) done;
      psi.(j) <- !amp
    done;
    let ideal = Array.make 128 zero in
    Array.iteri (fun j a -> ideal.(chain j) <- a) psi;
    match run [] circuit [ { qs; psi; bits = [] } ] with
    | [ b ] ->
        if List.sort compare b.qs <> List.sort compare qs then
          fail "spacelike loop: live qubits %s" (String.concat "," b.qs);
        let keep = List.map (fun key -> position key b.qs) qs in
        let reorder = Array.make 128 zero in
        Array.iteri (fun j a ->
          let k = List.fold_left (fun acc (bit, q) -> acc lor (((j lsr q) land 1) lsl bit)) 0
              (List.mapi (fun bit q -> (bit, q)) keep) in
          reorder.(k) <- a) b.psi;
        let overlap = ref zero and norm = ref 0. in
        Array.iteri (fun k a ->
          overlap := Complex.add !overlap (Complex.mul (Complex.conj ideal.(k)) a);
          norm := !norm +. Complex.norm2 a) reorder;
        let fidelity = Complex.norm !overlap /. sqrt !norm in
        if abs_float (fidelity -. 1.) > 1e-9 then
          fail "spacelike loop: a trajectory differs from the %s chain (fidelity %.12f)" kind fidelity
    | _ -> fail "sampling left several branches"
  done;
  sampling := false;
  called_gadgets := [];
  Printf.printf "spacelike loop: %d generated trips equal the %d-box %s chain (%d random inputs, %.1f s)\n"
    ntrips ntrips kind trials (Sys.time () -. started)

let () =
  if Sys.getenv_opt "FUSED_TEST_ONLY" = Some "spacelike_loop" then (spacelike_loop_check (); exit 0);
  if Sys.getenv_opt "FUSED_TEST_ONLY" = Some "spacelike_loop_uma" then (spacelike_loop_check ~kind:"UMA" (); exit 0);
  if Sys.getenv_opt "FUSED_TEST_ONLY" = Some "spacelike_loop_revmaj" then (spacelike_loop_check ~kind:"REVMAJ" (); exit 0);
  if Sys.getenv_opt "FUSED_TEST_ONLY" = Some "spacelike_loop_revuma" then (spacelike_loop_check ~kind:"REVUMA" (); exit 0);
  if Sys.getenv_opt "FUSED_TEST_ONLY" = Some "spacelike_chain" then (spacelike_chain_check (); exit 0);
  if Sys.getenv_opt "FUSED_TEST_ONLY" = Some "spacelike_probe" then (spacelike_probe (); exit 0);
  if Sys.getenv_opt "FUSED_TEST_ONLY" = Some "spacelike" then (spacelike_check (); exit 0)

let () =
  (* FUSED_TEST_QUICK=1 skips the round-schedule checks (minutes each). *)
  let quick = Sys.getenv_opt "FUSED_TEST_QUICK" = Some "1" in
  if Sys.getenv_opt "FUSED_TEST_ONLY" = Some "reset" then begin
    check_reset_read "unlookup" 1 Prog.CSkip;
    check_reset_read "MBU fixup" 3 (Prog.CSeq (Prog.CH (Lit 2), Prog.CSeq (Prog.CCXg (Lit 1, Lit 2), Prog.CH (Lit 2))));
    check_reset_read ~hcxh:true "MBU CZ" 3 (Prog.CSeq (Prog.CH (Lit 2), Prog.CSeq (Prog.CCXg (Lit 1, Lit 2), Prog.CH (Lit 2))));
    exit 0
  end;
  if not quick then check_standard_round ();
  if not quick then check_merged_round ();
  check_dead_t false;
  check_dead_t true;
  Rules1.dead_port_read := true;
  List.iter (fun gate -> check_gate gate false) ["CNOT"; "CZ"];
  Rules1.dead_port_read := false;
  check_ccz ();
  check_ccz ~auto:true ();
  let cx c x = Prog.CCXg (Lit c, Lit x) and ccx a b x = Prog.CCCX (Lit a, Lit b, Lit x) in
  check_toffoli "CCX" [ ccx 0 1 2 ];
  check_toffoli "MAJ" [ cx 2 1; cx 2 0; ccx 0 1 2 ];
  check_toffoli "UMA" [ ccx 0 1 2; cx 2 0; cx 0 1 ];
  check_toffoli "CX.CCX" [ cx 2 0; ccx 0 1 2 ];
  check_toffoli "CX.CCX.CX" [ cx 2 0; ccx 0 1 2; cx 2 0 ];
  check_toffoli ~auto:true "CCX auto" [ ccx 0 1 2 ];
  check_toffoli ~auto:true "MAJ auto" [ cx 2 1; cx 2 0; ccx 0 1 2 ];
  check_toffoli ~auto:true "UMA auto" [ ccx 0 1 2; cx 2 0; cx 0 1 ];
  check_toffoli ~auto:true ~pair:true "MAJ pair" [ cx 2 1; cx 2 0; ccx 0 1 2 ];
  check_toffoli ~pair:true "MAJ pair ccz" [ cx 2 1; cx 2 0; ccx 0 1 2 ];
  Rules1.fuse_cx_enabled := true;
  check_toffoli ~auto:true ~pair:true ~pairs:0 ~cxs:2 "UMA pair" [ ccx 0 1 2; cx 2 0; cx 0 1 ];
  check_toffoli ~pair:true ~pairs:0 ~cxs:2 "UMA pair ccz" [ ccx 0 1 2; cx 2 0; cx 0 1 ];
  Rules1.fuse_cx_enabled := false;
  check_reset_read "unlookup" 1 Prog.CSkip;
  check_reset_read "MBU fixup" 3 (Prog.CSeq (Prog.CH (Lit 2), Prog.CSeq (Prog.CCXg (Lit 1, Lit 2), Prog.CH (Lit 2))));
  check_reset_read ~hcxh:true "MBU CZ" 3 (Prog.CSeq (Prog.CH (Lit 2), Prog.CSeq (Prog.CCXg (Lit 1, Lit 2), Prog.CH (Lit 2))));
  check_fanout false;
  check_fanout true;
  check_cat ();
  check_parity ();
  List.iter (fun gate -> check_gate gate false; check_gate gate true) ["CNOT"; "CZ"];
  List.iter check_layered_y [Code.of_name "surface" 3; Code.steane];
  List.iter check_plus_preparation [Code.of_name "surface" 3; Code.steane];
  print_endline "fused CX/CZ: PASS"
