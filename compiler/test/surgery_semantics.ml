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
    [false; true]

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
      (* Record parity: XOR over the binder of (the AND of the bands' parities AND mask). *)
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

let rec mutate f = function
  | Op o -> f o
  | Seq (a,b) -> Seq (mutate f a, mutate f b)
  | ForRange (v,l,h,t,p) -> ForRange (v,l,h,t,mutate f p)
  | Guard (s,p) -> Guard (s,mutate f p)
  | p -> p

let checked = ref 0
let check name code factors =
  let circuit, outcome = compiled code factors in
  let err = instrument_error code factors circuit outcome in
  if err > eps then fail "%s: compiled instrument differs from Lueders by %.6g" name err;
  incr checked

let rec statements = function
  | Qec_ast.Skip | Qec_ast.Call _ -> []
  | Qec_ast.Stmt s -> [s]
  | Qec_ast.Seq (a,b) -> statements a @ statements b
  | Qec_ast.ForRange (_,_,_,b) | Qec_ast.Guard (_,b) -> statements b

let check_descriptor name code source expected_parents =
  let ctx = Rules1.ctx_of_code code in
  let dst : Qppm_ast.csite = { cidx = Lit 0; creg = Qppm_ast.M } in
  let body, _ = Rules1.lower_measp ctx source dst in
  let sts = statements body in
  let merges = List.filter_map (function
    | Qec_ast.MergeOp (target, Some m) -> Some (target,m) | _ -> None) sts in
  let target, m = match merges with [x] -> x | _ -> fail "%s: not exactly one typed merge" name in
  let plus = List.filter_map (function Qec_ast.PrepPlus b -> Some b | _ -> None) sts in
  if plus <> [m.manc] then fail "%s: surgery ancilla lacks explicit |+> preparation" name;
  let width (b : Qec_ast.band) = eval [] b.hi - eval [] b.lo in
  if width m.manc <> 1 then fail "%s: wrong surgery data ancilla width" name;
  if width m.mcheck_anc <> 2 * code.Code.d then fail "%s: wrong fresh check ancilla width" name;
  if width m.mout <> 2 * code.Code.d then fail "%s: wrong explicit check outcome width" name;
  let extraction = List.filter_map (function Qec_ast.Extract (_,Some e) -> Some e | _ -> None) sts in
  (match extraction with
   | [e] ->
       if e.eparents <> Some target then fail "%s: extraction lost parent identities" name;
       let expected = expected_parents * Code.syndrome_width code in
       if width e.edst <> expected then fail "%s: parent checks counted factors, not distinct blocks" name;
       (match e.eanc with
        | Some b when width b = expected -> ()
        | _ -> fail "%s: parent extraction lacks exact fresh ancilla band" name)
   | _ -> fail "%s: not exactly one parent extraction" name);
  if List.exists (function Qec_ast.MeasLogical _ -> true | _ -> false) sts then
    fail "%s: nondestructive measP lowered to destructive readout" name;
  let physical = List.filter_map (function Qec_ast.Alloc (Qec_ast.APhys,b) -> Some b | _ -> None) sts in
  List.iteri (fun i (b : Qec_ast.band) -> List.iteri (fun j (c : Qec_ast.band) ->
    if i < j && max (eval [] b.lo) (eval [] c.lo) < min (eval [] b.hi) (eval [] c.hi) then
      fail "%s: overlapping declared physical ancilla bands" name) physical) physical

let source_factor n kind : Qppm_ast.pfactor = { qubit = Lit n; kind; reg = Qppm_ast.Q; sel = None }

let check_alias_contract () =
  let ctx = Rules1.ctx_of_code trivial in
  let dst : Qppm_ast.csite = { cidx = Lit 0; creg = Qppm_ast.M } in
  let source = [{ Qppm_ast.qubit = Var "a"; kind = Qppm_ast.X; reg = Qppm_ast.Q; sel = None }
               ; { Qppm_ast.qubit = Var "b"; kind = Qppm_ast.Z; reg = Qppm_ast.Q; sel = None }] in
  let qec,_ = Rules1.lower_measp ctx source dst in
  let merges = List.filter_map (function
    | Qec_ast.MergeOp (_,Some m) -> Some m | _ -> None) (statements qec) in
  (match merges with
   | [m] when not m.Qec_ast.mcommuting -> ()
   | _ -> fail "unresolved mixed-axis aliases lost their Hermiticity obligation");
  let source = List.map (fun (f : Qppm_ast.pfactor) -> {f with qubit = Lit 0}) source in
  match Rules1.lower_measp ctx source dst with
  | _ -> fail "known mixed-axis alias accepted as a Hermitian measurement"
  | exception Rules1.Refuse1 _ -> ()

let check_dynamic_logical () =
  let symbolic = { (factor 0 Qppm_ast.X) with logical = Var "j" } in
  let circuit,outcome = compiled Code.two_logical [symbolic] in
  List.iter (fun j ->
    let err = instrument_error ~env:["j",j] Code.two_logical
      [factor ~logical:j 0 Qppm_ast.X] circuit outcome in
    if err > eps then fail "dynamic logical j=%d differs by %.6g" j err;
    incr checked) [0;1]

let check_r1_r2 name axes =
  let r1 = Rules1.ctx_of_code trivial in
  let dst : Qppm_ast.csite = { cidx = Lit 0; creg = Qppm_ast.M } in
  let source = List.mapi source_factor axes in
  let qec,_ = Rules1.lower_measp r1 source dst in
  let r2 = Rules2.ctx2_of trivial in
  let circuit = Rules2.lower r2 qec in
  let outcome = match r2.Rules2.last_seam with
    | Some b -> b | None -> fail "%s: production lowering lost outcome" name in
  called_gadgets := [Rules2.extraction_gadget trivial];
  let err = instrument_error trivial (List.mapi factor axes) circuit outcome in
  called_gadgets := [];
  if err > eps then fail "%s: production R1/R2 instrument differs by %.6g" name err;
  incr checked

let check_t_injection negative =
  let axis = [source_factor 0 Qppm_ast.Z] in
  let rotation : Qppm_ast.rot_sym = {rneg=negative; rexp=Lit 3; raxis=axis} in
  let source = Ppmc.inject_t_rot (Lit 0) (Lit 1) (Lit 2) (Lit 0) rotation in
  let r1 = Rules1.ctx_of_code trivial in
  let qec,_,_ = Rules1.lower_in r1 [] [] 0 source in
  let machine = Rules2.default_machine in
  let r2 = Rules2.ctx2_of ~m:machine
    ~factory:(Factory_decl.of_fields ["latency",machine.magic_state_latency_ns;"output_qubits",trivial.n;"workspace_qubits",1;"gates",0;"decoders",0;"classical_data_bandwidth",0;"qubit_routing_bandwidth",0]) trivial in
  let circuit = Rules2.lower r2 qec in
  called_gadgets := [Rules2.extraction_gadget trivial;
    Rules2.extraction_gadget ~dreg:RAncPatch ~name:Rules2.lanc_extraction_gadget_name trivial];
  let initial = input trivial [factor 0 Qppm_ast.Z] in
  let branches = run [] circuit [initial] in
  called_gadgets := [];
  let size = Array.length initial.psi in
  let rho = Array.make (size*size) zero in
  List.iter (fun b ->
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
  let ideal = one_qubit (if negative then "Tdg" else "T") 0 initial.psi in
  let error = ref 0. in
  for j=0 to size-1 do for k=0 to size-1 do
    error := max !error (Complex.norm (Complex.sub rho.(j*size+k)
      (Complex.mul ideal.(j) (Complex.conj ideal.(k)))))
  done done;
  if !error > eps then fail "actual T%s injection channel differs by %.6g"
    (if negative then "dagger" else "") !error;
  incr checked

let check_invalid_codes () =
  let base = {trivial with d=1} in
  let source : Qppm_ast.qppm_file =
    {params=[];gadgets=[];prog_qubits=Some (Lit 0);prog_bits=Some (Lit 0)
    ;prog_body=Some Qppm_ast.Nop;code_decl=None;codes_decl=[];witness_decl=None} in
  let target = (Rules1.compile base source).Rules1.file in
  let op kind support : Code.oper = Code.uniform kind support in
  let cases =
    [ "rank disagrees with k", {base with n=2}
    ; "logical index out of range", {base with log_x=[op Code.PX [1]]}
    ; "duplicate logical support", {base with log_x=[op Code.PX [0;0]]}
    ; "wrong logical representative kind", {base with log_x=[op Code.PZ [0]]}
    ; "anticommuting checks", {base with n=2;stabs=[op Code.PX [0];op Code.PZ [0]]}
    ; "commuting logical pair", {base with log_z=[op Code.PX [0]]} ] in
  List.iter (fun (name,code) ->
    if (Code.check_wf code).Code.wf_ok then fail "malformed code accepted: %s" name;
    (match Rules1.compile code source with
     | _ -> fail "R1 public entry point accepted %s" name
     | exception Rules1.Refuse1 _ -> ());
    match Rules2.compile ~m:Rules2.default_machine code target with
    | _ -> fail "R2 public entry point accepted %s" name
    | exception Rules2.Refuse2 _ -> ()) cases

let check_y_preparation code =
  let ctx = Rules2.ctx2_of code in
  let band : Qec_ast.band = {lo=Lit 0;hi=Lit 1} in
  let qec = Qec_ast.Seq (Qec_ast.Stmt (Qec_ast.Alloc (Qec_ast.ALogical,band)),
    Qec_ast.Stmt (Qec_ast.PrepState (Qec_ast.PSYPlus,Qec_ast.PFresh band))) in
  let compiled = Rules2.lower ctx qec in
  (* Inspect the actual encoder state before the following abstract syndrome
     syscall. Verifying +1 for every check also proves ideal extraction leaves
     this state unchanged. No measurement implementation is assumed here. *)
  let encoder = mutate (fun op -> match op.kind with
    | IdleExtract _ | DecodeSyndrome _ -> Skip | _ -> Op op) compiled in
  let result = match run [] encoder [{qs=[];psi=[|one|];bits=[]}] with
    | [b] -> b | _ -> fail "%s preparation is not deterministic" code.Code.name in
  let apply axis support psi = List.fold_left (fun psi q ->
    one_qubit axis (position ("ancilla:" ^ string_of_int q) result.qs) psi) psi support in
  let eigen name v =
    Array.iteri (fun j z ->
      if Complex.norm (Complex.sub z result.psi.(j)) > eps then
        fail "%s |Y+> preparation violates %s" code.Code.name name) v in
  List.iter (fun (op : Code.oper) ->
    let axis = match Code.uniform_kind op with Some Code.PX -> "X" | Some Code.PZ -> "Z" | _ -> assert false in
    eigen "declared stabilizer" (apply axis (Code.support op) result.psi)) code.Code.stabs;
  let xs = Code.support (List.hd code.Code.log_x) in
  let zs = Code.support (List.hd code.Code.log_z) in
  eigen "signed logical Y0" (Array.map (Complex.mul ci)
    (apply "X" xs (apply "Z" zs result.psi)));
  List.iter (fun (op : Code.oper) -> eigen "spectator logical Z"
    (apply "Z" (Code.support op) result.psi)) (List.tl code.Code.log_z);
  let norm = Array.fold_left (fun n z -> n +. Complex.norm2 z) 0. result.psi in
  if abs_float (norm -. 1.) > eps then fail "%s preparation lost normalisation" code.Code.name

let check_source_meas () =
  let dst : Qppm_ast.csite = {creg=Qppm_ast.C;cidx=Lit 7} in
  let source = Qppm_ast.seq_all [Qppm_ast.Meas (Lit 0, Lit 7);
    Qppm_ast.Cond (dst, Qppm_ast.FrameP [source_factor 0 Qppm_ast.X])] in
  let r1 = Rules1.ctx_of_code trivial in
  let qec,_,_ = Rules1.lower_in r1 [] [] 0 source in
  let r2 = Rules2.ctx2_of trivial in
  let circuit = Rules2.lower r2 qec in
  let outcome = match r2.Rules2.last_seam with
    | Some b -> b | None -> fail "source Meas lost its outcome" in
  called_gadgets := [Rules2.extraction_gadget trivial];
  let err = instrument_error ~byproduct:(fun b psi -> if b then one_qubit "X" 0 psi else psi)
    trivial [factor 0 Qppm_ast.Z] circuit outcome in
  called_gadgets := [];
  if err > eps then fail "source Meas followed by Cond uses wrong destination/channel: %.6g" err;
  incr checked;
  let r1 = Rules1.ctx_of_code Code.two_logical in
  let qec,_,_ = Rules1.lower_in r1 [] [] 0 (Qppm_ast.Meas (Lit 1,Lit 7)) in
  let sts = statements qec in
  if List.exists (function Qec_ast.MeasLogical _ -> true | _ -> false) sts then
    fail "source Meas destroyed an LP2 block";
  (match List.filter_map (function Qec_ast.MergeOp (target,Some _) -> Some target | _ -> None) sts with
   | [[f]] when eval [] f.logical = 1 && f.lkind = Qppm_ast.Z -> ()
   | _ -> fail "source Meas lost LP2 logical index one")

let check_parametric_loop_call ?(mode="loop") () =
  let dst : Qppm_ast.csite = {creg=Qppm_ast.C;cidx=Var "record"} in
  let body = Qppm_ast.seq_all [Qppm_ast.Meas (Var "wire",Var "record");
    Qppm_ast.Cond (dst,Qppm_ast.FrameP
      [{Qppm_ast.qubit=Var "wire";kind=Qppm_ast.X;reg=Qppm_ast.Q; sel = None }])] in
  let gadget : Qppm_ast.gadget = {gname="resetWire";gparams=["wire";"record"];gbody=body} in
  let source : Qppm_ast.qppm_file =
    {params=["n"];gadgets=[gadget];prog_qubits=Some (Var "n");prog_bits=Some (Var "n")
    ;prog_body=Some (Qppm_ast.ForRange ("i",Lit 0,Var "n",
        Qppm_ast.Call ("resetWire",[Var "i";Var "i"],Qppm_ast.MapId)))
    ;code_decl=None;codes_decl=[];witness_decl=Some ["n",2]} in
  let c0 : Qppm_ast.csite = {creg=Qppm_ast.C;cidx=Lit 0} in
  let m0 : Qppm_ast.csite = {creg=Qppm_ast.M;cidx=Lit 0} in
  let call name = Qppm_ast.Call (name,[],Qppm_ast.MapId) in
  let frame dst wire = Qppm_ast.Cond (dst,Qppm_ast.FrameP [source_factor wire Qppm_ast.X]) in
  let source = match mode with
    | "registers" ->
        {source with gadgets=
          [{gname="writeC";gparams=[];gbody=Qppm_ast.Meas (Lit 0,Lit 0)};
           {gname="writeM";gparams=[];gbody=Qppm_ast.MeasP ([source_factor 1 Qppm_ast.Z],m0)}]
        ;prog_body=Some (Qppm_ast.seq_all [call "writeC";call "writeM";frame c0 0;frame m0 1])}
    | "last_writer" ->
        let c1 : Qppm_ast.csite = {creg=Qppm_ast.C;cidx=Lit 1} in
        {source with gadgets=[{gname="writeC";gparams=[];gbody=Qppm_ast.Meas (Lit 0,Lit 0)}]
        ;prog_body=Some (Qppm_ast.seq_all [Qppm_ast.Meas (Lit 1,Lit 0);call "writeC";
            frame c0 0;Qppm_ast.Meas (Lit 1,Lit 1);frame c1 1])}
    | "affine_export" ->
        let cj : Qppm_ast.csite = {creg=Qppm_ast.C;cidx=Var "j"} in
        {source with gadgets=[];prog_body=Some (Qppm_ast.seq_all
          [Qppm_ast.ForRange ("i",Lit 0,Var "n",Qppm_ast.Meas (Var "i",Var "i"));
           Qppm_ast.ForRange ("j",Lit 0,Var "n",Qppm_ast.Cond (cj,Qppm_ast.FrameP
             [{Qppm_ast.qubit=Var "j";kind=Qppm_ast.X;reg=Qppm_ast.Q; sel = None }]))])}
    | "ite_else" ->
        let c1 : Qppm_ast.csite = {creg=Qppm_ast.C;cidx=Lit 1} in
        {source with gadgets=[];prog_body=Some (Qppm_ast.seq_all
          [Qppm_ast.Meas (Lit 0,Lit 0);
           Qppm_ast.Ite (PIsZero (Var "n"),Qppm_ast.Meas (Lit 1,Lit 0),frame c0 0);
           Qppm_ast.Meas (Lit 1,Lit 1);frame c1 1])}
    | "ite_literal_true" | "ite_literal_false" ->
        let c1 : Qppm_ast.csite = {creg=Qppm_ast.C;cidx=Lit 1} in
        let m9 : Qppm_ast.csite = {creg=Qppm_ast.M;cidx=Lit 9} in
        let selected = Qppm_ast.seq_all [Qppm_ast.Meas (Lit 0,Lit 0);frame c0 0] in
        let dead = frame m9 0 in
        let branch = if mode="ite_literal_true"
          then Qppm_ast.Ite (PIsZero (Lit 0),selected,dead)
          else Qppm_ast.Ite (PIsZero (Lit 1),dead,selected) in
        {source with gadgets=[];prog_body=Some (Qppm_ast.seq_all
          [branch;Qppm_ast.Meas (Lit 1,Lit 1);frame c1 1])}
    | _ -> source in
  let qec = (Rules1.compile trivial source).Rules1.file in
  let rec has_loop_call = function
    | Qec_ast.ForRange (_,_,_,Qec_ast.Call _) -> true
    | Qec_ast.ForRange (_,_,_,b) | Qec_ast.Guard (_,b) -> has_loop_call b
    | Qec_ast.Seq (a,b) -> has_loop_call a || has_loop_call b
    | _ -> false in
  if mode="loop" && not (has_loop_call qec.Qec_ast.body) then fail "R1 flattened a parametric loop/call";
  let sys = Rules2.compile ~m:Rules2.default_machine trivial qec in
  let rec has_sys_loop_call = function
    | ForRange (_,_,_,_,Call _) -> true
    | ForRange (_,_,_,_,b) | Guard (_,b) -> has_sys_loop_call b
    | Seq (a,b) -> has_sys_loop_call a || has_sys_loop_call b
    | _ -> false in
  if mode="loop" && not (has_sys_loop_call sys.Sys_ast.body) then fail "R2 flattened a parametric loop/call";
  let initial = input trivial [factor 0 Qppm_ast.Z;factor 1 Qppm_ast.Z] in
  called_gadgets := sys.Sys_ast.gadgets;
  zero_check_idle := true;
  let result = run ["n",2] sys.Sys_ast.body [initial] in
  called_gadgets := [];
  zero_check_idle := false;
  let size = Array.length initial.psi in
  let rho = Array.make (size*size) zero in
  List.iter (fun b ->
    if b.qs <> initial.qs then fail "loop/call reset destroyed data or leaked ancillas";
    for j=0 to size-1 do for k=0 to size-1 do
      rho.(j*size+k) <- Complex.add rho.(j*size+k)
        (Complex.mul b.psi.(j) (Complex.conj b.psi.(k)))
    done done) result;
  for j=0 to size-1 do for k=0 to size-1 do
    (* reset tensor reset sends the two data bits to 00 and leaves the two
       reference bits maximally mixed, including correlations from measurement. *)
    let expected = if j=k && j land 3 = 0 then scale 0.25 one else zero in
    if Complex.norm (Complex.sub rho.(j*size+k) expected) > eps then
      fail "%s channel is not the expected two-wire reset" mode
  done done;
  incr checked

let check_prepared_call_exports () =
  let open Qppm_ast in
  let c0 : csite = {creg=C;cidx=Lit 0} in
  let anc e : pfactor = {reg=Anc;kind=Z;qubit=e; sel = None } in
  let measure e = MeasP ([source_factor 0 Z; anc e],c0) in
  let leaf : gadget = {gname="preparePort";gparams=["slot"];
    gbody=PrepMagic (YPlus,Var "slot")} in
  let call name e = Call (name,[e],MapId) in
  let wrapper : gadget = {gname="prepareWrapped";gparams=["target"];
    gbody=call leaf.gname (Var "target")} in
  let source body : qppm_file = {params=[];gadgets=[leaf;wrapper];
    prog_qubits=Some (Lit 1);prog_bits=Some (Lit 1);prog_body=Some body;
    code_decl=None;codes_decl=[];witness_decl=None} in
  let check ?(physical_refused=true) label body expected =
    let result = Rules1.compile trivial (source body) in
    if result.Rules1.refusals <> [] then fail "%s: prepared-port gadget refused" label;
    let operands = statements result.file.Qec_ast.body |> List.concat_map (function
      | Qec_ast.MergeOp (target,_) -> target | _ -> []) in
    let patches = List.filter_map (fun (f : Qec_ast.lfactor) ->
      if f.lfam="LogicalAncilla" then Some (eval [] f.patch) else None) operands in
    if patches <> expected then fail "%s: caller did not address the prepared callee port" label;
    if physical_refused then (match Rules2.compile ~m:Rules2.default_machine trivial result.file with
      | _ -> fail "%s: R2 used a callee port without physical export/lifetime support" label
      | exception Rules2.Refuse2 _ -> ()) in
  check "callee preparation" (seq_all [call leaf.gname (Lit 7);measure (Lit 7)]) [0];
  check "nested/nonzero preparation base" (seq_all [PrepMagic (YPlus,Lit 8);
    call wrapper.gname (Lit 7);measure (Lit 7);measure (Lit 8)]) [1;0];
  check "newest called preparation" (seq_all [call leaf.gname (Lit 7);
    call leaf.gname (Lit 7);measure (Lit 7)]) [1];
  check ~physical_refused:false "caller overwrites called preparation" (seq_all [call leaf.gname (Lit 7);
    PrepMagic (YPlus,Lit 7);measure (Lit 7)]) [1];
  let refuse_case label file = match Rules1.compile trivial file with
    | result when result.Rules1.refusals <> [] -> ()
    | _ -> fail "%s accepted without a prepared-port binding" label
    | exception Rules1.Refuse1 _ -> () in
  refuse_case "unprepared ancilla" (source (measure (Lit 7)));
  let loop_leaf = {leaf with gbody=ForRange ("i",Lit 0,Var "n",leaf.gbody)} in
  refuse_case "callee loop output" {(source (seq_all [PrepMagic (YPlus,Lit 7);
      call leaf.gname (Lit 7);measure (Lit 7)])) with gadgets=[loop_leaf];params=["n"]};
  let guarded_leaf = {leaf with gbody=seq_all [Meas (Lit 0,Lit 0);Cond (c0,leaf.gbody)]} in
  refuse_case "callee guarded output" {(source (seq_all [call leaf.gname (Lit 7);
      measure (Lit 7)])) with gadgets=[guarded_leaf]};
  let consumer = {leaf with gbody=measure (Var "slot")} in
  refuse_case "caller preparation input to isolated callee"
    {(source (seq_all [PrepMagic (YPlus,Lit 7);call leaf.gname (Lit 7)])) with gadgets=[consumer]};
  refuse_case "unresolved newer preparation alias"
    {(source (seq_all [PrepMagic (YPlus,Lit 7);call leaf.gname (Var "slot");
      measure (Lit 7)])) with params=["slot"]};
  let capture : gadget = {gname="capture";gparams=[];
    gbody=Meas (Var "rv_database",Lit 0)} in
  refuse_case "free hidden call-base capture"
    {(source (Embed (Lit 2,Call (capture.gname,[],MapId)))) with
      gadgets=[capture];prog_qubits=Some (Lit 5)};
  refuse_case "hidden root parameter" {(source Nop) with params=["rv_recbase"]};
  refuse_case "hidden loop binder"
    (source (ForRange ("rv_s",Lit 0,Lit 1,Nop)));
  refuse_case "hidden array name"
    (source (Meas (Arr ("rv_database",Lit 0),Lit 0)));
  let recursive : gadget = {gname="recursivePrepare";gparams=["d"];
    gbody=seq_all [PrepMagic (YPlus,Lit 7);
      Ite (PNonzero (Var "d"),
        Call ("recursivePrepare",[Sub (Var "d",Lit 1)],MapId),Nop);
      measure (Lit 7)]} in
  refuse_case "recursive callee overwrites ancestor source port"
    {(source (Call (recursive.gname,[Lit 2],MapId))) with gadgets=[recursive]};
  let port : Qec_ast.lfactor = {lfam="LogicalAncilla";patch=Lit 0;logical=Lit 0;
    lkind=Z;bound_depth=0; lsel = None} in
  let previous = Rules2.ctx2_of trivial in
  ignore (Rules2.lower previous (Qec_ast.Stmt (Qec_ast.Alloc
    (Qec_ast.ALogical,{lo=Lit 0;hi=Lit 1}))));
  (match Rules2.lower (Rules2.ctx2_of trivial) (Qec_ast.Stmt (Qec_ast.Frame [port])) with
   | _ -> fail "a different R2 context supplied an unallocated port"
   | exception Rules2.Refuse2 _ -> ());
  let inherited_loop = source (seq_all [PrepMagic (YPlus,Lit 7);
    ForRange ("i",Lit 0,Lit 2,measure (Lit 7))]) in
  let qec = (Rules1.compile trivial inherited_loop).Rules1.file in
  (match Rules2.compile ~m:Rules2.default_machine trivial qec with
   | _ -> fail "loop shifted an inherited encoded port as a fresh body allocation"
   | exception Rules2.Refuse2 _ -> ());
  Printf.printf "prepared call ports: 4 exact/nested/latest-writer mappings, 6 source-port refusals, 4 reserved-name refusals, 5 physical-port scope refusals\n"

let check_block_widths () =
  let check width env expected =
    let source : Qppm_ast.qppm_file =
      {params=["n"];gadgets=[];prog_qubits=Some width;prog_bits=Some (Lit 0)
      ;prog_body=Some Qppm_ast.Nop;code_decl=None;codes_decl=[];witness_decl=None} in
    let qec = (Rules1.compile Code.two_logical source).Rules1.file in
    (match qec.Qec_ast.prog_q with
     | Some width when eval env width = expected -> ()
     | _ -> fail "LP2 physical block width is not ceil(logical width / 2)");
    match qec.Qec_ast.prog_formals with
    | Qec_ast.FFam (_,width,_) :: _ when eval env width = expected -> ()
    | _ -> fail "LP2 declared family width disagrees with physical block count" in
  List.iter (fun n -> check (Lit n) [] ((n+1)/2)) [1;2;3];
  List.iter (fun n -> check (Var "n") ["n",n] ((n+1)/2)) [1;2;3]

(* A read whose latest write is not static names its cell of the source record register,
   which every write of the register stores. *)
let reads_source_register label cell file =
  match Rules1.compile trivial file with
  | result -> if not (List.mem cell (Qec_ast.file_source_reads result.file)) then
      fail "%s is not read from the source record register" label
  | exception Rules1.Refuse1 reason -> fail "%s was refused: %s" label reason

let check_conditional_record_refusal () =
  let c0 : Qppm_ast.csite = {creg=Qppm_ast.C;cidx=Lit 0} in
  let m0 : Qppm_ast.csite = {creg=Qppm_ast.M;cidx=Lit 0} in
  let source : Qppm_ast.qppm_file =
    {params=[];gadgets=[];prog_qubits=Some (Lit 2);prog_bits=Some (Lit 1)
    ;code_decl=None;codes_decl=[];witness_decl=None
    ;prog_body=Some (Qppm_ast.seq_all [Qppm_ast.Meas (Lit 0,Lit 0);
      Qppm_ast.Cond (c0,Qppm_ast.MeasP ([source_factor 1 Qppm_ast.Z],m0));
      Qppm_ast.Cond (m0,Qppm_ast.FrameP [source_factor 1 Qppm_ast.X])])} in
  reads_source_register "a conditionally unwritten measurement result" (Qppm_ast.M, Lit 0) source;
  let source = {source with prog_body=Some (Qppm_ast.seq_all
    [Qppm_ast.Meas (Lit 0,Lit 0);
     Qppm_ast.Cond (c0,Qppm_ast.PrepMagic (Qppm_ast.YPlus,Lit 7));
     Qppm_ast.MeasP ([source_factor 1 Qppm_ast.Z;
       {Qppm_ast.qubit=Lit 7;kind=Qppm_ast.Z;reg=Qppm_ast.Anc; sel = None }],m0)])} in
  match Rules1.compile trivial source with
  | _ -> fail "conditionally unprepared encoded ancilla escaped its guard"
  | exception Rules1.Refuse1 _ -> ()

let check_ccz_ports () =
  let r1 = Rules1.ctx_of_code Code.steane in
  let qec,_,_ = Rules1.lower_in r1 [] [] 0 (Qppm_ast.PrepMagic (Qppm_ast.CczState,Lit 7)) in
  let ports = List.init 3 (fun j ->
    Rules1.of_factor r1 {Qppm_ast.qubit=Lit (7+j);kind=Qppm_ast.Z;reg=Qppm_ast.Anc; sel = None }) in
  if List.map (fun (f : Qec_ast.lfactor) -> eval [] f.patch) ports <> [0;1;2] then
    fail "CCZ source ports do not bind three distinct encoded blocks";
  let physical = Rules2.lower (Rules2.ctx2_of
    ~factory:(Factory_decl.of_fields ["latency",Rules2.default_machine.magic_state_latency_ns;"output_qubits",3*Code.steane.n;"workspace_qubits",637;"gates",0;"decoders",0;"classical_data_bandwidth",0;"qubit_routing_bandwidth",0]) Code.steane) qec in
  let rec requests = function
    | Op {kind=RequestMagic 1;sites;_} -> [sites]
    | Seq (a,b) -> requests a @ requests b
    | ForRange (_,_,_,_,b) | Guard (_,b) -> requests b
    | _ -> [] in
  match requests physical with
  | [[site]] ->
      let lo = eval ["rv_m",0] site.sidx in
      let hi = match site.shi with None -> lo | Some e -> eval ["rv_m",0] e in
      if hi-lo+1 <> 3*Code.steane.Code.n then fail "CCZ request targets the wrong physical extent"
  | _ -> fail "CCZ preparation omitted its one factory request"

let check_escaping_loop_record_refusals () =
  let c0 : Qppm_ast.csite = {creg=Qppm_ast.C;cidx=Lit 0} in
  let outside = Qppm_ast.Cond (c0,Qppm_ast.FrameP [source_factor 0 Qppm_ast.X]) in
  let cases =
    [ "possibly empty constant-slot overwrite",Qppm_ast.seq_all
        [Qppm_ast.Meas (Lit 0,Lit 0);
         Qppm_ast.ForRange ("i",Lit 0,Var "n",Qppm_ast.Meas (Lit 1,Lit 0));outside]
    ; "descending affine-slot overwrite",Qppm_ast.seq_all
        [Qppm_ast.Meas (Lit 1,Lit 0);
         Qppm_ast.ForRangeDown ("i",Lit 2,Qppm_ast.Meas (Var "i",Var "i"));outside] ] in
  List.iter (fun (name,body) ->
    let source : Qppm_ast.qppm_file =
      {params=["n"];gadgets=[];prog_qubits=Some (Lit 2);prog_bits=Some (Lit 2)
      ;prog_body=Some body;code_decl=None;codes_decl=[];witness_decl=None} in
    reads_source_register name (Qppm_ast.C, Lit 0) source) cases;
  let symbolic : Qppm_ast.qppm_file =
    {params=["n"];gadgets=[];prog_qubits=Some (Lit 2)
    ;prog_bits=Some (Add (Var "n",Lit 1));code_decl=None;codes_decl=[];witness_decl=None
    ;prog_body=Some (Qppm_ast.seq_all [Qppm_ast.Meas (Lit 0,Lit 0);
      Qppm_ast.ForRange ("i",Lit 0,Var "n",Qppm_ast.Meas (Lit 1,Var "i"));outside])} in
  reads_source_register "a possibly empty affine loop's old value" (Qppm_ast.C, Lit 0) symbolic;
  let port : Qppm_ast.pfactor = {qubit=Lit 0;kind=Qppm_ast.Z;reg=Qppm_ast.Anc; sel = None } in
  let dst : Qppm_ast.csite = {creg=Qppm_ast.M;cidx=Lit 0} in
  let source = {symbolic with params=[];prog_bits=Some (Lit 0)
    ;prog_body=Some (Qppm_ast.seq_all
      [Qppm_ast.PrepMagic (Qppm_ast.YPlus,Lit 0);
       Qppm_ast.ForRange ("i",Lit 0,Lit 2,Qppm_ast.PrepMagic (Qppm_ast.TState,Lit 0));
       Qppm_ast.MeasP ([source_factor 0 Qppm_ast.Z;port],dst)])} in
  match Rules1.compile trivial source with
  | _ -> fail "loop-reprepared encoded ancilla selected its stale pre-loop port"
  | exception Rules1.Refuse1 _ -> ()

let check_escaping_ite_refusals () =
  let c0 : Qppm_ast.csite = {creg=Qppm_ast.C;cidx=Lit 0} in
  let source : Qppm_ast.qppm_file =
    {params=["n"];gadgets=[];prog_qubits=Some (Lit 2);prog_bits=Some (Lit 1)
    ;code_decl=None;codes_decl=[];witness_decl=None
    ;prog_body=Some (Qppm_ast.seq_all [Qppm_ast.Meas (Lit 0,Lit 0);
      Qppm_ast.Ite (PIsZero (Var "n"),Qppm_ast.Meas (Lit 0,Lit 0),
        Qppm_ast.Meas (Lit 1,Lit 0));
      Qppm_ast.Cond (c0,Qppm_ast.FrameP [source_factor 0 Qppm_ast.X])])} in
  reads_source_register "a parameter-branch outcome" (Qppm_ast.C, Lit 0) source;
  let port : Qppm_ast.pfactor = {qubit=Lit 0;kind=Qppm_ast.Z;reg=Qppm_ast.Anc; sel = None } in
  let dst : Qppm_ast.csite = {creg=Qppm_ast.M;cidx=Lit 0} in
  let source = {source with prog_body=Some (Qppm_ast.seq_all
    [Qppm_ast.PrepMagic (Qppm_ast.YPlus,Lit 0);
     Qppm_ast.Ite (PIsZero (Var "n"),Qppm_ast.PrepMagic (Qppm_ast.YPlus,Lit 0),
       Qppm_ast.PrepMagic (Qppm_ast.TState,Lit 0));
     Qppm_ast.MeasP ([source_factor 0 Qppm_ast.Z;port],dst)])} in
  match Rules1.compile trivial source with
  | _ -> fail "parameter-branch preparation escaped and selected an inactive source port"
  | exception Rules1.Refuse1 _ -> ()

let check_symbolic_rotations () =
  let rec operations env = function
    | Skip -> []
    | Seq (left,right) -> operations env left @ operations env right
    | ForRange (name,lo,hi,_,body) ->
        List.init (max 0 (eval env hi - eval env lo)) (fun j ->
          operations ((name,eval env lo+j)::env) body) |> List.concat
    | Op ({kind=PpmRotate _;_} as operation) -> [operation]
    | _ -> fail "unexpected instruction in symbolic rotation dispatch" in
  let apply_axis axis qubit (basis,amplitude) =
    let mask = 1 lsl qubit in
    let high = basis land mask <> 0 in
    match axis with
    | PaX -> (basis lxor mask,amplitude)
    | PaZ -> (basis,if high then neg amplitude else amplitude)
    | PaY -> (basis lxor mask,Complex.mul (if high then neg ci else ci) amplitude) in
  let check_case name code negative factors environments =
    let spec : Qec_ast.stmt = Qec_ast.PpmRot
      {rneg=negative;rcommuting=true;raxis=factors;rexp=Var "exponent";rmagic=Var "states"
      ;rrounds=Lit code.Code.d;ranc={lo=Lit 0;hi=Lit 0};rbits={lo=Lit 0;hi=Lit 0}} in
    let circuit = Rules2.lower (Rules2.ctx2_of code) (Qec_ast.Stmt spec) in
    List.iter (fun bindings ->
      let env = ("exponent",4)::("states",7)::bindings in
      let operation = match operations env circuit with
        | [operation] -> operation
        | _ -> fail "%s dispatch must execute exactly one whole-product rotation" name in
      let actual_negative = match operation.kind with
        | PpmRotate r ->
            if eval env r.pexp <> 4 || eval env r.pmagic <> 7 || eval env r.prounds <> code.Code.d then
              fail "%s dispatch changed symbolic rotation parameters" name;
            r.pneg
        | _ -> assert false in
      let width = code.Code.n * (1 + List.fold_left (fun largest f ->
          max largest (eval env f.Qec_ast.patch)) 0 factors) in
      for input = 0 to (1 lsl width)-1 do
        let actual = List.fold_left (fun state site ->
          if site.sreg <> RData || site.shi <> None then
            fail "%s uses an unexpected rotation operand" name;
          match site.spauli with
          | Some axis -> apply_axis axis (eval env site.sidx) state
          | None -> fail "%s omitted an operand's Pauli axis" name)
          (input,if actual_negative then neg one else one) operation.sites in
        (* Independent logical definition: Y_L = i X_L Z_L, using the code's
           original logical vectors rather than Rules2's representative split. *)
        let expected = List.fold_left (fun (basis,amplitude) f ->
          let logical = eval env f.Qec_ast.logical in
          let base = code.Code.n * eval env f.Qec_ast.patch in
          let xs = Code.support (List.nth code.Code.log_x logical) in
          let zs = Code.support (List.nth code.Code.log_z logical) in
          let apply support axis state = List.fold_left (fun state q ->
            apply_axis axis (base+q) state) state support in
          match f.Qec_ast.lkind with
          | Qppm_ast.X -> apply xs PaX (basis,amplitude)
          | Qppm_ast.Z -> apply zs PaZ (basis,amplitude)
          | Qppm_ast.Y -> apply xs PaX (apply zs PaZ (basis,Complex.mul ci amplitude)))
          (input,if negative then neg one else one) factors in
        if fst actual <> fst expected || Complex.norm (Complex.sub (snd actual) (snd expected)) > eps then
          fail "%s changed the signed logical Pauli rotation generator" name
      done) environments in
  let symbolic patch kind variable =
    {(factor patch kind) with Qec_ast.logical=Var variable} in
  check_case "LP2 symbolic Y" Code.two_logical false [symbolic 0 Qppm_ast.Y "j"]
    [["j",0];["j",1]];
  check_case "LP2 symbolic product XY, negative angle" Code.two_logical true
    [symbolic 0 Qppm_ast.X "j";symbolic 1 Qppm_ast.Y "k"]
    [["j",0;"k",0];["j",0;"k",1];["j",1;"k",0];["j",1;"k",1]];
  check_case "Steane symbolic Y overlap-three sign" Code.steane false
    [symbolic 0 Qppm_ast.Y "j"] [["j",0]];
  let excessive = List.init 9 (fun patch -> symbolic patch Qppm_ast.X "j") in
  (match Rules2.rotation_variants Code.two_logical excessive with
   | _ -> fail "symbolic rotation dispatch exceeded its explicit output-size bound"
   | exception Rules2.Refuse2 _ -> ());
  print_endline "symbolic rotations: 7 signed whole-product dispatch cases and 1 size-limit refusal"

let check_symbolic_completion_size () =
  let rec size = function
    | Lit _ | Var _ -> 1
    | Arr (_,i) | TableMax (_,i) -> 1 + size i
    | Add (a,b) | Sub (a,b) | Mul (a,b) | Div (a,b) | Mod (a,b) | Pow (a,b) ->
        1 + size a + size b
    | (IfLt _ | RecBand _ | Sum _) as e -> Gexpr.no_index_image e in
  let x = Var "x" and y = Var "y" and c = Var "c" in
  let pairs =
    [Add (c,x),Add (c,y);Add (c,Sub(x,y)),Add(c,Sub(y,x))
    ;Sub(Add(x,c),y),Sub(Add(y,c),x);Mul(c,x),Add(y,c)
    ;Add(x,Add(c,y)),Add(Add(c,y),Sub(x,y));Sub(x,y),Sub(y,x)] in
  List.iter (fun (a,b) ->
    let result = Rules2.max_time a b in
    for x = 0 to 5 do for y = 0 to 5 do for c = 0 to 5 do
      let env = ["x",x;"y",y;"c",c] in
      if eval env result <> max (eval env a) (eval env b) then
        fail "completion maximum cancellation changed Nat subtraction semantics"
    done done done) pairs;
  let count = 24 in
  let site = site_at RAnc (Lit 0) in
  let machine = Rules2.default_machine in
  let allocation = Op (mk (RequestAncilla (Lit 1)) ~at:(Lit 0) ~sites:[site]) in
  let at j = if j mod 2 = 0 then Add(Sub(Var "base",Var "trim"),Lit (j*31))
    else Add(Var "other",Lit (j*47)) in
  let endpoint j = ForRange ("rv_end" ^ string_of_int j,Lit 0,Var ("enabled" ^ string_of_int j),
    Lit machine.Rules2.gate1q_ns,Op (mk (Gate1q "H") ~at:(at j) ~sites:[site])) in
  (* A left-associated sequence used to duplicate its accumulated maximum at
     every unresolved endpoint, producing exponentially large release times. *)
  let body = List.init count endpoint |> List.fold_left (fun acc p -> Seq(acc,p)) allocation in
  let released = Rules2.release_at_last_use machine body in
  let finish = match List.rev (Rules2.spine_of released) with
    | Op {kind=ReleaseAncilla (Lit 1);at;_} :: _ -> at
    | _ -> fail "symbolic endpoint fixture lost its enclosing release" in
  if size finish > 300*count then fail "symbolic completion expression grows beyond its linear size budget";
  for trial = 0 to 63 do
    let enabled j = if trial = 0 then 0 else if trial = 1 then 1
      else if ((trial * 13 + j * 7) mod 11) < 5 then 1 else 0 in
    let env = ["base",trial*37;"trim",(trial mod 5)*113;"other",(63-trial)*41] @
      List.init count (fun j -> "enabled" ^ string_of_int j,enabled j) in
    let expected = List.init count Fun.id |> List.fold_left (fun last j ->
      if enabled j = 0 then last else max last (eval env (at j) + machine.Rules2.gate1q_ns))
      machine.Rules2.reset_ns in
    if eval env finish <> expected then fail "symbolic release is not the final enabled endpoint"
  done;
  print_endline "completion expressions: 24 guarded endpoints, 64 assignments, and Nat cancellation controls"

let check_guard_entry_seam () =
  let ctx = Rules2.ctx2_of trivial in
  let source_ctx = Rules1.ctx_of_code trivial in
  let measured qubit = fst (Rules1.lower_measp source_ctx
    [source_factor qubit Qppm_ast.Z] {Qppm_ast.creg=Qppm_ast.C;cidx=Lit qubit}) in
  ignore (Rules2.lower ctx (measured 0));
  let entry = match ctx.Rules2.last_seam with
    | Some band -> band | None -> fail "entry seam fixture omitted its measurement" in
  let body = measured 1 in
  let select_at = ctx.Rules2.t in
  let branch = {ctx with Rules2.t=Gexpr.fold (Add (ctx.Rules2.t,
    Lit (Rules2.frame_hold_ns ctx.Rules2.m)))} in
  let expected = Rules2.lower branch body in
  let inner = match branch.Rules2.last_seam with
    | Some band -> band | None -> fail "guard body omitted its own measurement" in
  if entry = inner then fail "guard entry and body fixture reused one seam band";
  let guarded = Rules2.lower ctx (Qec_ast.Guard ([Qec_ast.SelSeam],body)) in
  if ctx.Rules2.last_seam <> None then
    fail "conditional measurement escaped as an unconditional last-seam capability";
  match guarded with
  | Seq (Op control, Guard ([selected],actual)) when
      selected = entry && actual = expected && control.kind = PauliFrameUpdate &&
      control.sites = [] && control.reads = [entry] && control.at = select_at -> ()
  | _ -> fail "guard selector captured its body's new seam instead of the entry seam"

let check_rotation_alias_contract () =
  let contains needle text =
    let rec scan i = i + String.length needle <= String.length text &&
      (String.sub text i (String.length needle) = needle || scan (i+1)) in
    scan 0 in
  let source axis = {Qppm_ast.empty_file with params=["a";"b"]
    ;prog_qubits=Some (Lit 2);prog_bits=Some (Lit 0)
    ;prog_body=Some (Qppm_ast.PpmRot
      {pneg=false;paxis=axis;pexp=Lit 4;pmagic=Lit 7
      ;anc_lo=Lit 0;anc_hi=Lit 0;c_lo=Lit 0;c_hi=Lit 0})} in
  let check axis expected =
    let qec = (Rules1.compile trivial (source axis)).Rules1.file in
    (match statements qec.Qec_ast.body with
     | [Qec_ast.PpmRot r] when r.rcommuting = expected -> ()
     | _ -> fail "rotation factorwise-commutation metadata was lost");
    let text = Qec_print.render qec in
    if not (contains "requires=commuting_factors(P)" text) ||
       not (contains (if expected then "commuting=proved" else "commuting=required") text) then
      fail "rotation text omitted its explicit commuting-factor contract";
    if not (contains ("rcommuting := " ^ string_of_bool expected) (Lean_export.serialize_target qec)) then
      fail "Lean export omitted rotation commutation metadata";
    if not expected then begin
      let report = Rules2.check_guards qec (Rules2.compile ~m:Rules2.default_machine trivial qec) in
      if report.Rules2.g_ok || not (List.exists (contains "UNPROVED PARAMETRIC PRECONDITIONS") report.Rules2.g_notes) then
        fail "rotation with unresolved aliases was reported as verified"
    end in
  check [source_factor 0 Qppm_ast.X;source_factor 1 Qppm_ast.Z] true;
  check [source_factor 0 Qppm_ast.Y;source_factor 0 Qppm_ast.Y] true;
  check [{(source_factor 0 Qppm_ast.X) with qubit=Var "a"}
        ;{(source_factor 1 Qppm_ast.Z) with qubit=Var "b"}] false;
  (match Rules1.compile trivial (source [source_factor 0 Qppm_ast.X;source_factor 0 Qppm_ast.Z]) with
   | _ -> fail "anti-Hermitian aliased rotation was accepted"
   | exception Rules1.Refuse1 _ -> ());
  (match Rules1.compile trivial (source []) with
   | _ -> fail "empty rotation axis was accepted by the public compiler API"
   | exception Rules1.Refuse1 _ -> ());
  print_endline "rotation contracts: disjoint and identity cases, symbolic obligation, and 2 refusals"

let check_rotation_lifetimes () =
  let machine = Rules2.default_machine in
  let duration = machine.Rules2.magic_state_latency_ns + machine.Rules2.decoder_latency_ns in
  let rec active_operations env guard_enabled = function
    | Case (sel,arms) -> (match List.assoc_opt (eval env sel) arms with
        | Some b -> active_operations env guard_enabled b | None -> [])
    | Skip -> []
    | Seq (a,b) -> active_operations env guard_enabled a @ active_operations env guard_enabled b
    | ForRange (name,lo,hi,_,body) ->
        List.init (max 0 (eval env hi - eval env lo)) (fun j ->
          active_operations ((name,eval env lo+j)::env) guard_enabled body) |> List.concat
    | Guard (_,body) -> if guard_enabled then active_operations env guard_enabled body else []
    | GuardNot (_,body) -> if guard_enabled then [] else active_operations env guard_enabled body
    | Op operation -> [operation]
    | Call _ -> fail "unexpected call in rotation lifetime regression" in
  let check negative logical guarded env guard_enabled =
    let factor = {(factor 0 Qppm_ast.Y) with Qec_ast.lfam="LogicalAncilla";logical} in
    let rotation = Qec_ast.Stmt (Qec_ast.PpmRot
      {rneg=negative;rcommuting=true;raxis=[factor];rexp=Lit 4;rmagic=Lit 7;rrounds=Lit 3
      ;ranc={lo=Lit 0;hi=Lit 0};rbits={lo=Lit 0;hi=Lit 0}}) in
    let body = Qec_ast.Seq
      (Qec_ast.Stmt (Qec_ast.Alloc (Qec_ast.ALogical,{lo=Lit 0;hi=Lit 1})),rotation) in
    let body = if guarded then Qec_ast.Guard
      ([Qec_ast.SelBits (Qec_ast.CRec,{lo=Lit 0;hi=Lit 1},0)],body) else body in
    let lowered = Rules2.lower (Rules2.ctx2_of Code.two_logical) body
      |> Rules2.release_at_last_use machine in
    let operations = active_operations env guard_enabled lowered in
    if guarded && not guard_enabled then begin
      (match operations with
       | [control] when control.kind = PauliFrameUpdate && control.sites = [] &&
           control.work = [] && List.length control.reads = 1 -> ()
       | _ -> fail "inactive guard must only read its selector without allocating qubits")
    end else begin
      let rotations = List.filter (fun o -> match o.kind with PpmRotate _ -> true | _ -> false) operations in
      let rotation = match rotations with [o] -> o | _ -> fail "rotation lifetime fixture did not execute once" in
      let finish = eval env rotation.at + duration in
      let releases = List.filter (fun o -> match o.kind with ReleaseAncilla _ -> true | _ -> false) operations in
      List.iter (fun release ->
        if eval env release.at < finish then fail "rotation operand released before factory and decoder completed") releases;
      (* A literal final use admits an exact release; a guarded representative
         loop may conservatively retain its enclosing allocation. *)
      (match logical with
       | Lit _ -> if List.length releases <> 1 then fail "literal final rotation lost its exact release"
       | _ -> ())
    end in
  List.iter (fun negative ->
    check negative (Lit 0) false [] true;
    check negative (Var "j") false ["j",0] true;
    check negative (Var "j") false ["j",1] true;
    check negative (Lit 0) true [] true;
    check negative (Lit 0) true [] false) [false;true];
  print_endline "rotation lifetimes: 10 signed, symbolic, and guarded allocation cases"

let () =
  let axes = [Qppm_ast.X; Qppm_ast.Y; Qppm_ast.Z] in
  let repetition : Code.block = {name="Repetition2";n=2;k=1;d=1;
    stabs=[Code.oper_of_word "ZZ"];log_x=[Code.oper_of_word "XX"];
    log_z=[Code.oper_of_word "ZI"]; phases = []; tgates = []} in
  let union : Code.block = {name="SemanticOracleOnly";n=3;k=2;d=1;
    stabs=[Code.oper_of_word "ZZI"];
    log_x=List.map Code.oper_of_word ["XXI";"IIX"];
    log_z=List.map Code.oper_of_word ["ZII";"IIZ"]; phases = []; tgates = []} in
  let families : Qec_families.t =
    [{name="Memory";code=repetition;count=Lit 1;base=Lit 0};
     {name="Processor";code=trivial;count=Lit 1;base=Lit 2}] in
  List.iter (fun a -> List.iter (fun b ->
    let ctx=Rules2.ctx2_of ~families repetition in
    let target=[{(factor 0 a) with lfam="Memory"};{(factor 0 b) with lfam="Processor"}] in
    let merge=Rules2.merge_circuit ctx target in
    let outcome=Option.get ctx.Rules2.last_seam in
    let split=Rules2.lower ctx (Qec_ast.Stmt(Qec_ast.Split None)) in
    let circuit=Seq(merge,split) in
    let expected=[factor 0 a;factor ~logical:1 0 b] in
    let error=instrument_error union expected circuit outcome in
    if error>eps then fail "heterogeneous logical instrument differs by %.6g" error;
    incr checked;
    let bad_ctx=Rules2.ctx2_of ~families:(List.map(fun (f:Qec_families.family)->
      if f.name="Processor" then {f with base=Lit 0} else f) families) repetition in
    let bad_merge=Rules2.merge_circuit bad_ctx target in
    let aliased=Seq(bad_merge,Rules2.lower bad_ctx (Qec_ast.Stmt(Qec_ast.Split None))) in
    if instrument_error union expected aliased outcome < eps then
      fail "heterogeneous family-alias mutation escaped") axes) axes;
  List.iter (fun a -> List.iter (fun b ->
    check ("pair " ^ Qppm_ast.pkind_pretty a ^ Qppm_ast.pkind_pretty b)
      trivial [factor 0 a; factor 1 b]) axes) axes;
  List.iter (fun a -> check ("singleton " ^ Qppm_ast.pkind_pretty a) trivial [factor 0 a]) axes;
  check "Steane signed Y, overlap three" Code.steane [factor 0 Qppm_ast.Y];
  List.iter (fun a -> check ("LP2 logical one " ^ Qppm_ast.pkind_pretty a)
    Code.two_logical [factor ~logical:1 0 a]) axes;
  check "LP2 two logicals in the same block" Code.two_logical
    [factor 0 Qppm_ast.X; factor ~logical:1 0 Qppm_ast.Z];
  check "duplicate X is identity" trivial [factor 0 Qppm_ast.X; factor 0 Qppm_ast.X];
  check "duplicate Y is identity" Code.steane [factor 0 Qppm_ast.Y; factor 0 Qppm_ast.Y];
  check_dynamic_logical ();
  check_symbolic_rotations ();
  check_symbolic_completion_size ();
  check_guard_entry_seam ();
  check_rotation_alias_contract ();
  check_rotation_lifetimes ();
  check_alias_contract ();
  check_r1_r2 "R1/R2 declared-resource singleton Y" [Qppm_ast.Y];
  check_r1_r2 "R1/R2 declared-resource ZZ" [Qppm_ast.Z; Qppm_ast.Z];
  check_t_injection false;
  check_t_injection true;
  check_invalid_codes ();
  check_source_meas ();
  check_parametric_loop_call ();
  check_parametric_loop_call ~mode:"registers" ();
  check_parametric_loop_call ~mode:"last_writer" ();
  check_parametric_loop_call ~mode:"affine_export" ();
  check_parametric_loop_call ~mode:"ite_else" ();
  check_parametric_loop_call ~mode:"ite_literal_true" ();
  check_parametric_loop_call ~mode:"ite_literal_false" ();
  check_block_widths ();
  check_prepared_call_exports ();
  check_conditional_record_refusal ();
  check_ccz_ports ();
  check_escaping_loop_record_refusals ();
  check_escaping_ite_refusals ();
  List.iter check_y_preparation
    [Code.of_name "surface" 3; Code.steane; Code.two_logical;
     {Code.steane with stabs=List.hd Code.steane.Code.stabs :: Code.steane.Code.stabs}];
  check_descriptor "singleton descriptor" Code.steane [source_factor 0 Qppm_ast.Y] 1;
  check_descriptor "shared-block descriptor" Code.two_logical
    [source_factor 0 Qppm_ast.X; source_factor 1 Qppm_ast.Z] 1;
  check_descriptor "separate-block descriptor" Code.two_logical
    [source_factor 0 Qppm_ast.X; source_factor 2 Qppm_ast.Z] 2;
  let factors = [factor 0 Qppm_ast.Z; factor 1 Qppm_ast.Z] in
  let circuit, outcome = compiled trivial factors in
  let no_h = mutate (fun o -> match o.kind with Gate1q "H" -> Skip | _ -> Op o) circuit in
  if instrument_error trivial factors no_h outcome < eps then fail "missing preparation mutation escaped";
  let wrong_axis = mutate (fun o -> match o.kind with
    | Gate2q "CZ" -> Op { o with kind = Gate2q "CNOT" } | _ -> Op o) circuit in
  if instrument_error trivial factors wrong_axis outcome < eps then fail "wrong-axis mutation escaped";
  Printf.printf "surgery semantics: %d Choi-channel cases, 4 encoded-Y preparations, 3 descriptor cases, 6 block-width cases, CCZ port mapping, alias contract/refusal, conditional-record/ancilla refusals, 4 escaping-loop record/ancilla refusals, 2 escaping-branch record/ancilla refusals, 5 malformed-code refusals at both public entry points, 2 rejected mutations\n" !checked


(* Full-channel oracle for transfers. Independently construct codewords from
   the declared stabilizer/logical projectors, including signed rows. Every
   logical input is entangled with its own reference, including the destination
   that the transfer explicitly discards and a spectator in the packed block. *)
let transfer_code_basis code =
  let size=1 lsl code.Code.n in
  let apply row v =
    let v=List.fold_left(fun v (q,axis)->one_qubit
      (match axis with Code.PX->"X"|Code.PY->"Y"|Code.PZ->"Z") q v) v row.Code.sites in
    if row.negative then Array.map neg v else v in
  let rec vacuum seed =
    if seed=size then fail "no logical-zero codeword";
    let v=Array.make size zero in v.(seed)<-one;
    let v=List.fold_left(fun v row ->
      let w=apply row v in Array.mapi(fun i a->scale 0.5 (Complex.add a w.(i))) v)
      v (code.stabs @ code.log_z) in
    let norm=Array.fold_left(fun sum z->sum+.Complex.norm2 z) 0. v in
    if norm<eps then vacuum(seed+1) else Array.map(scale (1. /. sqrt norm)) v in
  let v=vacuum 0 in
  Array.init (1 lsl code.k) (fun logical ->
    List.fold_left(fun v (i,row)->if logical land (1 lsl i)=0 then v else apply row v)
      v (List.mapi(fun i row->i,row) code.log_x))

let check_transfer_channels () =
  let memory : Code.block = {name="PackedTransferMemory";n=3;k=2;d=1;
    stabs=[Code.oper_of_word "ZZI"];
    log_x=List.map Code.oper_of_word ["XXI";"IIX"];
    log_z=List.map Code.oper_of_word ["ZII";"IIZ"]; phases = []; tgates = []} in
  let processor={trivial with name="TransferProcessor"} in
  let cases=ref 0 and mutations=ref 0 in
  let check_case name memory source destination retained roundtrip mutate_source =
    let layout_text="Memory " ^ memory.Code.name ^ " d=1 wires=[0,2)\nProcessor TransferProcessor d=1 wires=[2,3)\n" in
    let transfer=Ppm_transfer.move_and_reset ~qubits:3 ~source ~destination ~record_base:0 in
    let transfer=mutate_source transfer in
    let target=if roundtrip then Qppm_ast.seq_all [transfer;
      Qppm_ast.FrameP[{reg=Qppm_ast.Q;kind=Qppm_ast.X;qubit=Lit destination; sel = None }];
      Ppm_transfer.move_and_reset ~qubits:3 ~source:destination ~destination:source ~record_base:3]
      else transfer in
    let render body = String.concat "\n" (Ppmc.render_body 2 body) in
    let text="code TransferProcessor d=1\ncodes:\n" ^
      String.concat "\n" (List.concat_map Qec_print.code_lines [memory;processor]) ^ "\n" ^
      (if retained && roundtrip then
        "gadget outgoing():\n" ^ render transfer ^ "\ngadget returning():\n" ^
        render(Ppm_transfer.move_and_reset ~qubits:3 ~source:destination ~destination:source ~record_base:0) ^
        Printf.sprintf "\nprogram[q: 3, c: 6]:\n  outgoing()\n  frame X data[%d]\n  returning()\n" destination
       else if retained then "gadget transfer():\n" ^ render target ^
        "\nprogram[q: 3, c: 6]:\n  transfer()\n"
       else "program[q: 3, c: 6]:\n" ^ render target ^ "\n") in
    let ppm=Qppm_parse.parse_file text in
    let layout=Code_layout.parse ~declared:ppm.codes_decl layout_text in
    let lowered=Rules1.compile ~layout processor ppm in
    let qec=Qec_text_input.parse(Qec_print.render lowered.file) in
    let sys=Rules2.compile ~m:Rules2.default_machine processor qec in
    let mb=transfer_code_basis memory and pb=transfer_code_basis processor in
    let encoded=Array.init 8 (fun logical ->Array.init 16 (fun physical ->
      Complex.mul mb.(logical land 3).(physical land 7) pb.(logical lsr 2).(physical lsr 3))) in
    let size=128 in
    let initial={qs=List.init 4(fun i->"data:"^string_of_int i) @
      List.init 3(fun i->"reference:"^string_of_int i);psi=Array.make size zero;bits=[]} in
    for logical=0 to 7 do for physical=0 to 15 do
      initial.psi.(physical lor (logical lsl 4))<-scale (1. /. sqrt 8.) encoded.(logical).(physical)
    done done;
    called_gadgets:=sys.gadgets;
    let branches=Fun.protect (fun()->run [] sys.body [initial]) ~finally:(fun()->called_gadgets:=[]) in
    let actual=Array.make (size*size) zero in
    List.iter(fun b->
      if b.qs<>initial.qs then fail "%s: transfer changed spectator storage or leaked an ancilla" name;
      for j=0 to size-1 do for k=0 to size-1 do
        actual.(j*size+k)<-Complex.add actual.(j*size+k)
          (Complex.mul b.psi.(j) (Complex.conj b.psi.(k)))
      done done) branches;
    let expected=Array.make (size*size) zero in
    for discarded=0 to 1 do
      let v=Array.make size zero in
      for logical=0 to 7 do
        if ((logical lsr destination) land 1)=discarded then begin
          let bit=(logical lsr source) land 1 in
          let remaining=logical land (7 lxor ((1 lsl source) lor (1 lsl destination))) in
          let output=if roundtrip then remaining lor ((bit lxor 1) lsl source)
            else remaining lor (bit lsl destination) in
          for physical=0 to 15 do
            v.(physical lor (logical lsl 4))<-scale (1. /. sqrt 8.) encoded.(output).(physical)
          done
        end
      done;
      for j=0 to size-1 do for k=0 to size-1 do
        expected.(j*size+k)<-Complex.add expected.(j*size+k)
          (Complex.mul v.(j) (Complex.conj v.(k)))
      done done
    done;
    let error=ref 0. in
    Array.iteri(fun i x->error:=max !error (Complex.norm(Complex.sub x expected.(i)))) actual;
    !error in
  let good name code source destination retained roundtrip =
    let error=check_case name code source destination retained roundtrip Fun.id in
    if error>eps then fail "%s: full transfer channel differs by %.6g" name error;
    incr cases in
  good "heterogeneous forward" memory 0 2 false false;
  good "heterogeneous reverse" memory 2 0 false false;
  good "packed forward" memory 0 1 false false;
  good "packed reverse" memory 1 0 false false;
  good "retained heterogeneous transfer" memory 0 2 true false;
  good "transfer, process, return" memory 0 2 false true;
  good "retained transfer, process, return with private records" memory 0 2 true true;
  let signed={memory with name="SignedTransferMemory";
    stabs=List.map(fun (r:Code.oper)->{r with negative=true}) memory.stabs;
    log_x=List.map(fun (r:Code.oper)->{r with negative=true}) memory.log_x;
    log_z=List.map(fun (r:Code.oper)->{r with negative=true}) memory.log_z} in
  good "signed forward" signed 0 2 false false;
  good "signed reverse" signed 2 0 false false;
  let rec omit wanted wire = function
    | Qppm_ast.Cond(c,Qppm_ast.FrameP[{qubit=Lit q;_}]) when c.cidx=Lit wanted && q=wire -> Qppm_ast.Nop
    | Qppm_ast.App(a,b)->Qppm_ast.App(omit wanted wire a,omit wanted wire b)
    | p->p in
  List.iter(fun (record,wire)->
    let error=check_case "missing correction mutation" memory 0 2 false false (omit record wire) in
    if error<eps then fail "transfer correction mutation escaped";
    incr mutations) [0,2;1,2;2,2;2,0];
  Printf.printf "transfer semantics: %d complete encoded channels, entangled source/destination/spectator references, and %d rejected correction mutations; no new QEC primitive\n" !cases !mutations

let () = check_transfer_channels ()

(* Independent encoded Choi oracle for correlated streaming. The target is the
   isometry V|b> = |b,b>, or V followed by branch erasure and a possible phase.
   It is constructed directly in the logical basis, not from the PPM steps. *)
let check_streaming_channels () =
  let memory : Code.block = {name="PackedStreamingMemory";n=3;k=2;d=1;
    stabs=[Code.oper_of_word "ZZI"];
    log_x=List.map Code.oper_of_word ["XXI";"IIX"];
    log_z=List.map Code.oper_of_word ["ZII";"IIZ"]; phases = []; tgates = []} in
  let processor={trivial with name="StreamingProcessor"} in
  let cases=ref 0 and mutations=ref 0 in
  let check_case memory source destination retained erase phase mutate =
    let split=Ppm_transfer.split_z ~qubits:3 ~source ~destination ~record_base:0 |> mutate in
    let cleanup base=Ppm_transfer.erase_z_branch ~qubits:3 ~source ~destination ~record_base:base |> mutate in
    let kick=if phase then Qppm_ast.FrameP[{reg=Qppm_ast.Q;kind=Qppm_ast.Z;qubit=Lit destination; sel = None }]
      else Qppm_ast.Nop in
    let render body=String.concat "\n" (Ppmc.render_body 2 body) in
    let text="code StreamingProcessor d=1\ncodes:\n" ^
      String.concat "\n" (List.concat_map Qec_print.code_lines [memory;processor]) ^ "\n" ^
      (if retained then
        "gadget splitBranch():\n" ^ render split ^
        (if erase then "\ngadget eraseBranch():\n" ^ render(cleanup 2) else "") ^
        "\nprogram[q: 3, c: 3]:\n  splitBranch()\n" ^ render kick ^ "\n" ^
        (if erase then "  eraseBranch()\n" else "")
       else "program[q: 3, c: 3]:\n" ^
        render(Qppm_ast.seq_all[split;kick;if erase then cleanup 2 else Qppm_ast.Nop]) ^ "\n") in
    let ppm=Qppm_parse.parse_file text in
    let layout=Code_layout.parse ~declared:ppm.codes_decl
      ("Memory " ^ memory.Code.name ^ " d=1 wires=[0,2)\nProcessor StreamingProcessor d=1 wires=[2,3)\n") in
    let lowered=Rules1.compile ~layout processor ppm in
    let qec=Qec_text_input.parse(Qec_print.render lowered.file) in
    let sys=Rules2.compile ~m:Rules2.default_machine processor qec in
    let mb=transfer_code_basis memory and pb=transfer_code_basis processor in
    let encoded=Array.init 8 (fun logical ->Array.init 16 (fun physical ->
      Complex.mul mb.(logical land 3).(physical land 7) pb.(logical lsr 2).(physical lsr 3))) in
    let size=128 in
    let initial={qs=List.init 4(fun i->"data:" ^ string_of_int i) @
      List.init 3(fun i->"reference:" ^ string_of_int i);psi=Array.make size zero;bits=[]} in
    for logical=0 to 7 do for physical=0 to 15 do
      initial.psi.(physical lor (logical lsl 4))<-scale (1. /. sqrt 8.) encoded.(logical).(physical)
    done done;
    called_gadgets:=sys.gadgets;
    let branches=Fun.protect (fun()->run [] sys.body [initial]) ~finally:(fun()->called_gadgets:=[]) in
    let density_add density v =
      for j=0 to size-1 do for k=0 to size-1 do
        density.(j*size+k)<-Complex.add density.(j*size+k)
          (Complex.mul v.(j) (Complex.conj v.(k)))
      done done in
    let actual=Array.make (size*size) zero in
    List.iter(fun b->
      if b.qs<>initial.qs then fail "streaming changed storage or leaked an ancilla";
      density_add actual b.psi) branches;
    let expected=Array.make (size*size) zero in
    for discarded=0 to 1 do
      let v=Array.make size zero in
      for logical=0 to 7 do
        if ((logical lsr destination) land 1)=discarded then begin
          let bit=(logical lsr source) land 1 in
          let remaining=logical land (7 lxor (1 lsl destination)) in
          let outputs=if erase then [remaining;remaining lor (1 lsl destination)]
            else [remaining lor (bit lsl destination)] in
          let amplitude=(if phase && bit=1 then -1. else 1.) /.
            sqrt (if erase then 16. else 8.) in
          List.iter(fun output->for physical=0 to 15 do
            let index=physical lor (logical lsl 4) in
            v.(index)<-Complex.add v.(index) (scale amplitude encoded.(output).(physical))
          done) outputs
        end
      done;
      density_add expected v
    done;
    let error=ref 0. in
    Array.iteri(fun i x->error:=max !error (Complex.norm(Complex.sub x expected.(i)))) actual;
    !error in
  let good name code source destination retained erase phase =
    let error=check_case code source destination retained erase phase Fun.id in
    if error>eps then fail "%s: full streaming channel differs by %.6g" name error;
    incr cases in
  good "split forward" memory 0 2 false false false;
  good "split reverse" memory 2 0 false false false;
  good "split packed forward" memory 0 1 false false false;
  good "split packed reverse" memory 1 0 false false false;
  good "retained split" memory 0 2 true false false;
  good "split and erase" memory 0 2 false true false;
  good "split phase and erase" memory 0 2 false true true;
  good "reverse split phase and erase" memory 2 0 false true true;
  good "packed split phase and erase" memory 0 1 false true true;
  good "retained split phase and erase" memory 0 2 true true true;
  let signed={memory with name="SignedStreamingMemory";
    stabs=List.map(fun (r:Code.oper)->{r with negative=true}) memory.stabs;
    log_x=List.map(fun (r:Code.oper)->{r with negative=true}) memory.log_x;
    log_z=List.map(fun (r:Code.oper)->{r with negative=true}) memory.log_z} in
  good "signed split" signed 0 2 false false false;
  good "signed split phase and erase" signed 0 2 true true true;
  let rec omit wanted wire = function
    | Qppm_ast.Cond(c,Qppm_ast.FrameP[{qubit=Lit q;_}]) when c.cidx=Lit wanted && q=wire -> Qppm_ast.Nop
    | Qppm_ast.App(a,b)->Qppm_ast.App(omit wanted wire a,omit wanted wire b)
    | p->p in
  List.iter(fun(record,wire,erase)->
    let error=check_case memory 0 2 false erase erase (omit record wire) in
    if error<eps then fail "streaming correction mutation escaped";
    incr mutations) [0,2,false;1,2,false;2,0,true;2,2,true];
  Printf.printf "streaming semantics: %d complete encoded channels, entangled source/destination/spectator references, and %d rejected correction mutations; existing PPM operations only\n" !cases !mutations

let () = check_streaming_channels ()

(* Record parity (`when ⊕`): ppmc's `parity` step writes one fresh outcome bit,
   the XOR over the family of (record AND mask), and a `when` on that bit applies
   its body.  Three measured records, a static mask table and an X on a fourth
   data qubit guarded by the parity: for every table and input the fourth qubit
   flips exactly when the masked parity is 1, the measured qubits are undisturbed,
   and a mutation that drops the mask is detected. *)
let record_parity_cases circuit =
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
  !cases, !branches

let check_record_parity () =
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
  let cases, branches = record_parity_cases circuit in
  let unmasked = mutate (fun o -> match o.kind with
    | ParityRecord (v, n, _, band, bits) -> Op { o with kind = ParityRecord (v, n, Lit 1, band, bits) }
    | _ -> Op o) circuit in
  (match record_parity_cases unmasked with
   | exception Failure _ -> ()
   | _ -> fail "a record parity with its mask dropped went undetected");
  called_gadgets := [];
  Printf.printf "record parity: %d table/input cases, %d branches, the guarded qubit equals the masked parity; dropped-mask mutation rejected\n"
    cases branches

let () = check_record_parity ()
