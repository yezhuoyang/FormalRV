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
  | Skip -> bs
  | Seq (a, b) -> run env b (run env a bs)
  | ForRange (v, lo, hi, _, body) ->
      let states = ref bs in
      for j = eval env lo to eval env hi - 1 do states := run ((v,j) :: env) body !states done;
      !states
  | Guard (bands, p) -> List.concat_map (fun b ->
      if List.for_all (parity env b.bits) bands then run env p [b] else [b]) bs
  | Call (nm, args, _) ->
      let g = match List.find_opt (fun (g : Sys_ast.gadget) -> g.gname = nm) !called_gadgets with
        | Some g -> g | None -> fail "unexpected call %s in local surgery" nm in
      let actuals = List.map (eval env) args in
      let bindings = List.combine g.gformals actuals in
      let argument name = offset bindings name in
      (* The documented system call convention adds register bases to local
         addresses. Extraction's parent block remains in its caller's frame. *)
      let extraction = nm="surfaceRound" || nm="surfaceRoundLogicalAncilla" in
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
      | Route | DecodeSyndrome _ -> [b]
      | IdleExtract _ when !zero_check_idle || (!called_gadgets <> [] &&
          List.for_all (fun (g : Sys_ast.gadget) -> g.gbody = Skip) !called_gadgets) -> [b]
      | _ -> fail "unexpected opcode in local surgery: %s" (Sys_ast.opkind_pretty op.kind)) bs

let factor ?(logical=0) patch lkind : Qec_ast.lfactor =
  { lfam = "LogicData"; patch = Lit patch; logical = Lit logical; lkind; bound_depth = 0 }

let trivial : Code.block =
  { name = "Trivial"; n = 1; k = 1; d = 1; stabs = []
  ; log_x = [{ Code.op_kind = Code.PX; support = [0] }]
  ; log_z = [{ Code.op_kind = Code.PZ; support = [0] }] }

(* Independently derive the signed Hermitian observable from the declaration.
   Ybar = i Xbar Zbar: apply Zbar first and Xbar second, then multiply by i.
   This sign differs from unsigned physical YYY for the Steane representative. *)
let ideal_pauli code factors keys psi =
  let apply axis patch supp v = List.fold_left (fun v q ->
    one_qubit axis (position ("data:" ^ string_of_int (patch * code.Code.n + q)) keys) v)
    v supp in
  List.fold_left (fun v (f : Qec_ast.lfactor) ->
    let patch = eval [] f.patch and j = eval [] f.logical in
    let xs = (List.nth code.Code.log_x j).Code.support in
    let zs = (List.nth code.Code.log_z j).Code.support in
    match f.lkind with
    | Qppm_ast.X -> apply "X" patch xs v
    | Qppm_ast.Z -> apply "Z" patch zs v
    | Qppm_ast.Y -> Array.map (Complex.mul ci) (apply "X" patch xs (apply "Z" patch zs v)))
    psi factors

let input code factors =
  let support = List.concat_map (fun (f : Qec_ast.lfactor) ->
    let j = eval [] f.logical in
    let xs = (List.nth code.Code.log_x j).Code.support in
    let zs = (List.nth code.Code.log_z j).Code.support in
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
  let dst : Qppm_ast.csite = { cidx = GLit 0; creg = Qppm_ast.M } in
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

let source_factor n kind : Qppm_ast.pfactor = { qubit = GLit n; kind; reg = Qppm_ast.Q }

let check_alias_contract () =
  let ctx = Rules1.ctx_of_code trivial in
  let dst : Qppm_ast.csite = { cidx = GLit 0; creg = Qppm_ast.M } in
  let source = [{ Qppm_ast.qubit = GVar "a"; kind = Qppm_ast.X; reg = Qppm_ast.Q }
               ; { Qppm_ast.qubit = GVar "b"; kind = Qppm_ast.Z; reg = Qppm_ast.Q }] in
  let qec,_ = Rules1.lower_measp ctx source dst in
  let merges = List.filter_map (function
    | Qec_ast.MergeOp (_,Some m) -> Some m | _ -> None) (statements qec) in
  (match merges with
   | [m] when not m.Qec_ast.mcommuting -> ()
   | _ -> fail "unresolved mixed-axis aliases lost their Hermiticity obligation");
  let source = List.map (fun (f : Qppm_ast.pfactor) -> {f with qubit = GLit 0}) source in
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
  let dst : Qppm_ast.csite = { cidx = GLit 0; creg = Qppm_ast.M } in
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
  let rotation : Qppm_ast.rot_sym = {rneg=negative; rexp=GLit 3; raxis=axis} in
  let source = Ppmc.inject_t_rot (GLit 0) (GLit 1) (GLit 2) (GLit 0) rotation in
  let r1 = Rules1.ctx_of_code trivial in
  let qec,_,_ = Rules1.lower_in r1 [] [] 0 source in
  let machine = {Rules2.default_machine with factory_tiles=0} in
  let r2 = Rules2.ctx2_of ~m:machine trivial in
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
    {params=[];gadgets=[];prog_qubits=Some (GLit 0);prog_bits=Some (GLit 0)
    ;prog_body=Some Qppm_ast.Nop;code_decl=None;witness_decl=None} in
  let target = (Rules1.compile base source).Rules1.file in
  let op kind support : Code.oper = {op_kind=kind;support} in
  let cases =
    [ "rank disagrees with k", {base with n=2}
    ; "logical index out of range", {base with log_x=[op Code.PX [1]]}
    ; "duplicate logical support", {base with log_x=[op Code.PX [0;0]]}
    ; "wrong logical representative kind", {base with log_x=[op Code.PZ [0]]}
    ; "non-CSS stabilizer", {base with n=2;stabs=[op Code.PY [1]]} ] in
  List.iter (fun (name,code) ->
    if (Code.check_wf code).Code.wf_ok then fail "malformed code accepted: %s" name;
    (match Rules1.compile code source with
     | _ -> fail "R1 public entry point accepted %s" name
     | exception Rules1.Refuse1 _ -> ());
    match Rules2.compile code target with
    | _ -> fail "R2 public entry point accepted %s" name
    | exception Rules2.Refuse2 _ -> ()) cases

let check_y_preparation code =
  let ctx = Rules2.ctx2_of code in
  let band : Qec_ast.band = {lo=Lit 0;hi=Lit 1} in
  let qec = Qec_ast.Seq (Qec_ast.Stmt (Qec_ast.Alloc (Qec_ast.ALogical,band)),
    Qec_ast.Stmt (Qec_ast.PrepState (Qec_ast.PSYPlus,band))) in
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
    let axis = match op.op_kind with Code.PX -> "X" | Code.PZ -> "Z" | Code.PY -> assert false in
    eigen "declared stabilizer" (apply axis op.support result.psi)) code.Code.stabs;
  let xs = (List.hd code.Code.log_x).Code.support in
  let zs = (List.hd code.Code.log_z).Code.support in
  eigen "signed logical Y0" (Array.map (Complex.mul ci)
    (apply "X" xs (apply "Z" zs result.psi)));
  List.iter (fun (op : Code.oper) -> eigen "spectator logical Z"
    (apply "Z" op.support result.psi)) (List.tl code.Code.log_z);
  let norm = Array.fold_left (fun n z -> n +. Complex.norm2 z) 0. result.psi in
  if abs_float (norm -. 1.) > eps then fail "%s preparation lost normalisation" code.Code.name

let check_source_meas () =
  let dst : Qppm_ast.csite = {creg=Qppm_ast.C;cidx=GLit 7} in
  let source = Qppm_ast.seq_all [Qppm_ast.Meas (GLit 0, GLit 7);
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
  let qec,_,_ = Rules1.lower_in r1 [] [] 0 (Qppm_ast.Meas (GLit 1,GLit 7)) in
  let sts = statements qec in
  if List.exists (function Qec_ast.MeasLogical _ -> true | _ -> false) sts then
    fail "source Meas destroyed an LP2 block";
  (match List.filter_map (function Qec_ast.MergeOp (target,Some _) -> Some target | _ -> None) sts with
   | [[f]] when eval [] f.logical = 1 && f.lkind = Qppm_ast.Z -> ()
   | _ -> fail "source Meas lost LP2 logical index one")

let check_parametric_loop_call ?(mode="loop") () =
  let dst : Qppm_ast.csite = {creg=Qppm_ast.C;cidx=GVar "record"} in
  let body = Qppm_ast.seq_all [Qppm_ast.Meas (GVar "wire",GVar "record");
    Qppm_ast.Cond (dst,Qppm_ast.FrameP
      [{Qppm_ast.qubit=GVar "wire";kind=Qppm_ast.X;reg=Qppm_ast.Q}])] in
  let gadget : Qppm_ast.gadget = {gname="resetWire";gparams=["wire";"record"];gbody=body} in
  let source : Qppm_ast.qppm_file =
    {params=["n"];gadgets=[gadget];prog_qubits=Some (GVar "n");prog_bits=Some (GVar "n")
    ;prog_body=Some (Qppm_ast.ForRange ("i",GLit 0,GVar "n",
        Qppm_ast.Call ("resetWire",[GVar "i";GVar "i"],Qppm_ast.MapId)))
    ;code_decl=None;witness_decl=Some ["n",2]} in
  let c0 : Qppm_ast.csite = {creg=Qppm_ast.C;cidx=GLit 0} in
  let m0 : Qppm_ast.csite = {creg=Qppm_ast.M;cidx=GLit 0} in
  let call name = Qppm_ast.Call (name,[],Qppm_ast.MapId) in
  let frame dst wire = Qppm_ast.Cond (dst,Qppm_ast.FrameP [source_factor wire Qppm_ast.X]) in
  let source = match mode with
    | "registers" ->
        {source with gadgets=
          [{gname="writeC";gparams=[];gbody=Qppm_ast.Meas (GLit 0,GLit 0)};
           {gname="writeM";gparams=[];gbody=Qppm_ast.MeasP ([source_factor 1 Qppm_ast.Z],m0)}]
        ;prog_body=Some (Qppm_ast.seq_all [call "writeC";call "writeM";frame c0 0;frame m0 1])}
    | "last_writer" ->
        let c1 : Qppm_ast.csite = {creg=Qppm_ast.C;cidx=GLit 1} in
        {source with gadgets=[{gname="writeC";gparams=[];gbody=Qppm_ast.Meas (GLit 0,GLit 0)}]
        ;prog_body=Some (Qppm_ast.seq_all [Qppm_ast.Meas (GLit 1,GLit 0);call "writeC";
            frame c0 0;Qppm_ast.Meas (GLit 1,GLit 1);frame c1 1])}
    | "affine_export" ->
        let cj : Qppm_ast.csite = {creg=Qppm_ast.C;cidx=GVar "j"} in
        {source with gadgets=[];prog_body=Some (Qppm_ast.seq_all
          [Qppm_ast.ForRange ("i",GLit 0,GVar "n",Qppm_ast.Meas (GVar "i",GVar "i"));
           Qppm_ast.ForRange ("j",GLit 0,GVar "n",Qppm_ast.Cond (cj,Qppm_ast.FrameP
             [{Qppm_ast.qubit=GVar "j";kind=Qppm_ast.X;reg=Qppm_ast.Q}]))])}
    | "ite_else" ->
        let c1 : Qppm_ast.csite = {creg=Qppm_ast.C;cidx=GLit 1} in
        {source with gadgets=[];prog_body=Some (Qppm_ast.seq_all
          [Qppm_ast.Meas (GLit 0,GLit 0);
           Qppm_ast.Ite (PIsZero (GVar "n"),Qppm_ast.Meas (GLit 1,GLit 0),frame c0 0);
           Qppm_ast.Meas (GLit 1,GLit 1);frame c1 1])}
    | "ite_literal_true" | "ite_literal_false" ->
        let c1 : Qppm_ast.csite = {creg=Qppm_ast.C;cidx=GLit 1} in
        let m9 : Qppm_ast.csite = {creg=Qppm_ast.M;cidx=GLit 9} in
        let selected = Qppm_ast.seq_all [Qppm_ast.Meas (GLit 0,GLit 0);frame c0 0] in
        let dead = frame m9 0 in
        let branch = if mode="ite_literal_true"
          then Qppm_ast.Ite (PIsZero (GLit 0),selected,dead)
          else Qppm_ast.Ite (PIsZero (GLit 1),dead,selected) in
        {source with gadgets=[];prog_body=Some (Qppm_ast.seq_all
          [branch;Qppm_ast.Meas (GLit 1,GLit 1);frame c1 1])}
    | _ -> source in
  let qec = (Rules1.compile trivial source).Rules1.file in
  let rec has_loop_call = function
    | Qec_ast.ForRange (_,_,_,Qec_ast.Call _) -> true
    | Qec_ast.ForRange (_,_,_,b) | Qec_ast.Guard (_,b) -> has_loop_call b
    | Qec_ast.Seq (a,b) -> has_loop_call a || has_loop_call b
    | _ -> false in
  if mode="loop" && not (has_loop_call qec.Qec_ast.body) then fail "R1 flattened a parametric loop/call";
  let sys = Rules2.compile trivial qec in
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

let check_block_widths () =
  let check width env expected =
    let source : Qppm_ast.qppm_file =
      {params=["n"];gadgets=[];prog_qubits=Some width;prog_bits=Some (GLit 0)
      ;prog_body=Some Qppm_ast.Nop;code_decl=None;witness_decl=None} in
    let qec = (Rules1.compile Code.two_logical source).Rules1.file in
    (match qec.Qec_ast.prog_q with
     | Some width when eval env width = expected -> ()
     | _ -> fail "LP2 physical block width is not ceil(logical width / 2)");
    match qec.Qec_ast.prog_formals with
    | Qec_ast.FFam (_,width,_) :: _ when eval env width = expected -> ()
    | _ -> fail "LP2 declared family width disagrees with physical block count" in
  List.iter (fun n -> check (GLit n) [] ((n+1)/2)) [1;2;3];
  List.iter (fun n -> check (GVar "n") ["n",n] ((n+1)/2)) [1;2;3]

let check_conditional_record_refusal () =
  let c0 : Qppm_ast.csite = {creg=Qppm_ast.C;cidx=GLit 0} in
  let m0 : Qppm_ast.csite = {creg=Qppm_ast.M;cidx=GLit 0} in
  let source : Qppm_ast.qppm_file =
    {params=[];gadgets=[];prog_qubits=Some (GLit 2);prog_bits=Some (GLit 1)
    ;code_decl=None;witness_decl=None
    ;prog_body=Some (Qppm_ast.seq_all [Qppm_ast.Meas (GLit 0,GLit 0);
      Qppm_ast.Cond (c0,Qppm_ast.MeasP ([source_factor 1 Qppm_ast.Z],m0));
      Qppm_ast.Cond (m0,Qppm_ast.FrameP [source_factor 1 Qppm_ast.X])])} in
  (match Rules1.compile trivial source with
   | _ -> fail "conditionally unwritten measurement result escaped without a phi/old-value rule"
   | exception Rules1.Refuse1 _ -> ());
  let source = {source with prog_body=Some (Qppm_ast.seq_all
    [Qppm_ast.Meas (GLit 0,GLit 0);
     Qppm_ast.Cond (c0,Qppm_ast.PrepMagic (Qppm_ast.YPlus,GLit 7));
     Qppm_ast.MeasP ([source_factor 1 Qppm_ast.Z;
       {Qppm_ast.qubit=GLit 7;kind=Qppm_ast.Z;reg=Qppm_ast.Anc}],m0)])} in
  match Rules1.compile trivial source with
  | _ -> fail "conditionally unprepared encoded ancilla escaped its guard"
  | exception Rules1.Refuse1 _ -> ()

let check_ccz_ports () =
  let r1 = Rules1.ctx_of_code Code.steane in
  let qec,_,_ = Rules1.lower_in r1 [] [] 0 (Qppm_ast.PrepMagic (Qppm_ast.CczState,GLit 7)) in
  let ports = List.init 3 (fun j ->
    Rules1.of_factor r1 {Qppm_ast.qubit=GLit (7+j);kind=Qppm_ast.Z;reg=Qppm_ast.Anc}) in
  if List.map (fun (f : Qec_ast.lfactor) -> eval [] f.patch) ports <> [0;1;2] then
    fail "CCZ source ports do not bind three distinct encoded blocks";
  let physical = Rules2.lower (Rules2.ctx2_of Code.steane) qec in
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
  let c0 : Qppm_ast.csite = {creg=Qppm_ast.C;cidx=GLit 0} in
  let outside = Qppm_ast.Cond (c0,Qppm_ast.FrameP [source_factor 0 Qppm_ast.X]) in
  let cases =
    [ "ascending constant-slot overwrite",Qppm_ast.seq_all
        [Qppm_ast.Meas (GLit 0,GLit 0);
         Qppm_ast.ForRange ("i",GLit 0,GLit 2,Qppm_ast.Meas (GLit 1,GLit 0));outside]
    ; "descending affine-slot overwrite",Qppm_ast.seq_all
        [Qppm_ast.Meas (GLit 1,GLit 0);
         Qppm_ast.ForRangeDown ("i",GLit 2,Qppm_ast.Meas (GVar "i",GVar "i"));outside] ] in
  List.iter (fun (name,body) ->
    let source : Qppm_ast.qppm_file =
      {params=[];gadgets=[];prog_qubits=Some (GLit 2);prog_bits=Some (GLit 2)
      ;prog_body=Some body;code_decl=None;witness_decl=None} in
    match Rules1.compile trivial source with
    | _ -> fail "%s escaped its loop and could select the stale pre-loop record" name
    | exception Rules1.Refuse1 _ -> ()) cases;
  let symbolic : Qppm_ast.qppm_file =
    {params=["n"];gadgets=[];prog_qubits=Some (GLit 2)
    ;prog_bits=Some (GAdd (GVar "n",GLit 1));code_decl=None;witness_decl=None
    ;prog_body=Some (Qppm_ast.seq_all [Qppm_ast.Meas (GLit 0,GLit 0);
      Qppm_ast.ForRange ("i",GLit 0,GVar "n",Qppm_ast.Meas (GLit 1,GVar "i"));outside])} in
  (match Rules1.compile trivial symbolic with
   | _ -> fail "possibly empty affine loop selected a fresh unwritten result over its old value"
   | exception Rules1.Refuse1 _ -> ());
  let port : Qppm_ast.pfactor = {qubit=GLit 0;kind=Qppm_ast.Z;reg=Qppm_ast.Anc} in
  let dst : Qppm_ast.csite = {creg=Qppm_ast.M;cidx=GLit 0} in
  let source = {symbolic with params=[];prog_bits=Some (GLit 0)
    ;prog_body=Some (Qppm_ast.seq_all
      [Qppm_ast.PrepMagic (Qppm_ast.YPlus,GLit 0);
       Qppm_ast.ForRange ("i",GLit 0,GLit 2,Qppm_ast.PrepMagic (Qppm_ast.TState,GLit 0));
       Qppm_ast.MeasP ([source_factor 0 Qppm_ast.Z;port],dst)])} in
  match Rules1.compile trivial source with
  | _ -> fail "loop-reprepared encoded ancilla selected its stale pre-loop port"
  | exception Rules1.Refuse1 _ -> ()

let check_escaping_ite_refusals () =
  let c0 : Qppm_ast.csite = {creg=Qppm_ast.C;cidx=GLit 0} in
  let source : Qppm_ast.qppm_file =
    {params=["n"];gadgets=[];prog_qubits=Some (GLit 2);prog_bits=Some (GLit 1)
    ;code_decl=None;witness_decl=None
    ;prog_body=Some (Qppm_ast.seq_all [Qppm_ast.Meas (GLit 0,GLit 0);
      Qppm_ast.Ite (PIsZero (GVar "n"),Qppm_ast.Meas (GLit 0,GLit 0),
        Qppm_ast.Meas (GLit 1,GLit 0));
      Qppm_ast.Cond (c0,Qppm_ast.FrameP [source_factor 0 Qppm_ast.X])])} in
  (match Rules1.compile trivial source with
   | _ -> fail "parameter-branch outcome escaped without branch-specific SSA selection"
   | exception Rules1.Refuse1 _ -> ());
  let port : Qppm_ast.pfactor = {qubit=GLit 0;kind=Qppm_ast.Z;reg=Qppm_ast.Anc} in
  let dst : Qppm_ast.csite = {creg=Qppm_ast.M;cidx=GLit 0} in
  let source = {source with prog_body=Some (Qppm_ast.seq_all
    [Qppm_ast.PrepMagic (Qppm_ast.YPlus,GLit 0);
     Qppm_ast.Ite (PIsZero (GVar "n"),Qppm_ast.PrepMagic (Qppm_ast.YPlus,GLit 0),
       Qppm_ast.PrepMagic (Qppm_ast.TState,GLit 0));
     Qppm_ast.MeasP ([source_factor 0 Qppm_ast.Z;port],dst)])} in
  match Rules1.compile trivial source with
  | _ -> fail "parameter-branch preparation escaped and selected an inactive source port"
  | exception Rules1.Refuse1 _ -> ()

let () =
  let axes = [Qppm_ast.X; Qppm_ast.Y; Qppm_ast.Z] in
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
