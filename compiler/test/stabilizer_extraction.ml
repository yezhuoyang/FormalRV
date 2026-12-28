open Formalrv_compile
open Gexpr
open Sys_ast

let fail fmt = Printf.ksprintf failwith fmt
let require name b = if not b then fail "stabilizer extraction: %s" name
let eval e = idx_eval (fun v -> fail "unexpected free index %s" v) e

(* Exact Pauli words i^phase X^x Z^z. This is a small Heisenberg checker,
   independent of the existing floating-point statevector/instrument tests.
   Keeping the phase distinguishes an observable from its negative — which is
   what lets a NEGATIVE declared row be checked as measured, not up to sign. *)
type pauli = { x : bool array; z : bool array; mutable phase : int }
let identity n = {x=Array.make n false;z=Array.make n false;phase=0}
let equal a b = a.phase mod 4 = b.phase mod 4 && a.x = b.x && a.z = b.z
let hadamard q p =
  let x = p.x.(q) and z = p.z.(q) in
  if x && z then p.phase <- (p.phase + 2) mod 4;
  p.x.(q) <- z; p.z.(q) <- x
let cnot control target p =
  if control = target then fail "self-CNOT in extraction output";
  (* In the X-before-Z convention, CNOT introduces no scalar phase. *)
  p.x.(target) <- p.x.(target) <> p.x.(control);
  p.z.(control) <- p.z.(control) <> p.z.(target)

(* Z conjugation negates X; X conjugation negates Z: i^2 on the phase. *)
let zgate q p = if p.x.(q) then p.phase <- (p.phase + 2) mod 4
let xgate q p = if p.z.(q) then p.phase <- (p.phase + 2) mod 4

(* CZ: X_c -> X_c Z_t, X_t -> Z_c X_t, Z fixed.  Moving the new X_t left past the
   new Z_t costs (-1)^(x_c x_t) in the X-before-Z convention. *)
let cz control target p =
  if control = target then fail "self-CZ in extraction output";
  let a = p.x.(control) and b = p.x.(target) in
  if a && b then p.phase <- (p.phase + 2) mod 4;
  p.z.(control) <- p.z.(control) <> b;
  p.z.(target) <- p.z.(target) <> a

(* CY: X_c -> X_c Y_t = i X_c X_t Z_t, X_t -> Z_c X_t, Z_t -> Z_c Z_t, Z_c fixed.
   With a = x_c, b = x_t, d = z_t the normal form is
     phase += a + 2ab,  x_t := a xor b,  z_c ^= b xor d,  z_t := a xor d. *)
let cy control target p =
  if control = target then fail "self-CY in extraction output";
  let a = p.x.(control) and b = p.x.(target) and d = p.z.(target) in
  p.phase <- (p.phase + (if a then 1 else 0) + (if a && b then 2 else 0)) mod 4;
  p.x.(target) <- (a <> b);
  p.z.(control) <- p.z.(control) <> (b <> d);
  p.z.(target) <- (a <> d)

let check_algebra () =
  let y = identity 1 in
  y.x.(0) <- true; y.z.(0) <- true; y.phase <- 1;
  hadamard 0 y;
  require "H conjugates Y to negative Y" (y.x.(0) && y.z.(0) && y.phase = 3);
  let xx = identity 2 in
  xx.x.(0) <- true; cnot 0 1 xx;
  require "CNOT propagates control X" (xx.x = [|true;true|] && xx.z = [|false;false|]);
  let zz = identity 2 in
  zz.z.(1) <- true; cnot 0 1 zz;
  require "CNOT propagates target Z" (zz.z = [|true;true|] && zz.x = [|false;false|]);
  (* All 16 canonical two-qubit words return exactly after either involution. *)
  for bits = 0 to 15 do
    let word () =
      let p = identity 2 in
      for q = 0 to 1 do
        p.x.(q) <- bits land (1 lsl q) <> 0;
        p.z.(q) <- bits land (1 lsl (q+2)) <> 0
      done; p in
    let expected = word () and actual = word () in
    cnot 0 1 actual; cnot 0 1 actual;
    require "CNOT conjugation is involutive including phases" (equal expected actual);
    hadamard 0 actual; hadamard 0 actual;
    require "H conjugation is involutive including phases" (equal expected actual);
    cz 0 1 actual; cz 0 1 actual;
    require "CZ conjugation is involutive including phases" (equal expected actual);
    cy 0 1 actual; cy 0 1 actual;
    require "CY conjugation is involutive including phases" (equal expected actual);
    zgate 0 actual; zgate 0 actual;
    require "Z conjugation is involutive including phases" (equal expected actual)
  done;
  (* The generator images that make the general ladder measure its row. *)
  let xc = identity 2 in xc.x.(0) <- true;
  cz 0 1 xc; require "CZ maps control X to X Z" (xc.x = [|true;false|] && xc.z = [|false;true|] && xc.phase = 0);
  let xc = identity 2 in xc.x.(0) <- true;
  cy 0 1 xc; require "CY maps control X to X Y = i X X Z"
    (xc.x = [|true;true|] && xc.z = [|false;true|] && xc.phase = 1);
  let xt = identity 2 in xt.x.(1) <- true;
  cy 0 1 xt; require "CY maps target X to Z X" (xt.x = [|false;true|] && xt.z = [|true;false|] && xt.phase = 0);
  let zt = identity 2 in zt.z.(1) <- true;
  cy 0 1 zt; require "CY maps target Z to Z Z" (zt.x = [|false;false|] && zt.z = [|true;true|] && zt.phase = 0);
  let x = identity 1 in x.x.(0) <- true;
  zgate 0 x; require "Z conjugation negates X" (x.x.(0) && not x.z.(0) && x.phase = 2)

let rec operations = function
  | Skip -> []
  | Op o -> [o]
  | Seq (a,b) -> operations a @ operations b
  | _ -> fail "surface_round unexpectedly retained control flow"

let segments ops =
  let rec go pending result = function
    | [] -> require "each extraction segment ends in a measurement" (pending=[]); List.rev result
    | o::rest -> match o.kind with
      | Measure _ -> go [] (List.rev (o::pending)::result) rest
      | _ -> go (o::pending) result rest in
  go [] [] ops

let key s =
  require "the physical extraction circuit contains only individual sites" (s.shi=None);
  reg_pretty s.sreg, eval s.sidx

(* The declared signed row as an exact word: Y is i X Z, a negative row is i^2. *)
let data_observable n total (check : Code.oper) =
  let result = identity total in
  List.iter (fun (q, p) ->
    require "declared support lies in the data block" (0 <= q && q < n);
    match p with
    | Code.PX -> result.x.(q) <- true
    | Code.PZ -> result.z.(q) <- true
    | Code.PY -> result.x.(q) <- true; result.z.(q) <- true;
        result.phase <- (result.phase + 1) mod 4) check.Code.sites;
  if check.Code.negative then result.phase <- (result.phase + 2) mod 4;
  result

let pullback index segment observable =
  List.iter (fun o -> match o.kind, o.sites with
    | Gate1q "H", [q] -> hadamard (index q) observable
    | Gate2q ("CNOT" | "CX"), [control;target] -> cnot (index control) (index target) observable
    | Gate2q "CZ", [control;target] -> cz (index control) (index target) observable
    | Gate2q "CY", [control;target] -> cy (index control) (index target) observable
    | Gate1q "Z", [q] -> zgate (index q) observable
    | Gate1q "X", [q] -> xgate (index q) observable
    | (RequestAncilla _ | Route | Measure _), _ -> ()
    | _ -> fail "unsupported operation in the exact extraction checker") (List.rev segment);
  observable

let measured_pullback index total segment =
  match List.rev segment with
  | {kind=Measure basis;sites=[site];_} :: _ ->
      let observable = identity total in
      (match basis with BX -> observable.x.(index site) <- true
        | BZ -> observable.z.(index site) <- true);
      pullback index segment observable
  | _ -> fail "extraction segment does not end in one physical measurement"

let mutate_first pred change ops =
  let changed = ref false in
  let result = List.concat_map (fun o ->
    if not !changed && pred o then (changed := true; change o) else [o]) ops in
  require "mutation changes an actual emitted operation" !changed;
  result

let checked = ref 0 and rejected = ref 0 and preserved = ref 0
let check_round code dreg dbase abase cbase =
  let ctx = Rules2.ctx2_of code in
  let circuit = Rules2.surface_round ~dreg ctx (Lit dbase) (Lit abase) (Lit cbase) in
  let chunks = segments (operations circuit) in
  let checks = code.Code.stabs and n = code.Code.n in
  let count = List.length checks in
  require "one actual measurement per declared check" (List.length chunks = count);
  let universe = List.init n (fun q -> (reg_pretty dreg, dbase+q), q) @
    List.init count (fun j -> ("ancilla", abase+j), n+j) in
  let index site = match List.assoc_opt (key site) universe with
    | Some q -> q | None -> fail "emitted extraction operand escaped its declared block" in
  (* A coloured round emits whole check circuits in another order. Each circuit is
     identified by its own ancilla, and every declared check must appear once. *)
  let seen = Array.make count false in
  List.iteri (fun position segment ->
    let j = match segment with
      | {kind=RequestAncilla (Lit 1);sites=[site];_} :: _ ->
          let j = index site - n in
          require "syndrome qubit is one of the round's check ancillas" (j >= 0 && j < count);
          require "each declared check is measured exactly once" (not seen.(j));
          seen.(j) <- true;
          if not !Rules2.colored_rounds then
            require "syndrome qubit is allocated/reset before the circuit" (j = position);
          j
      | _ -> fail "check circuit does not begin with its ancilla allocation/reset" in
    let declared = List.nth checks j and anc = n+j in
    (match List.rev segment with
     | {kind=Measure _;sites=[site];writes=[band];consumes=[consumed];_} :: _ ->
         require "measurement consumes its own syndrome ancilla" (index site=anc && index consumed=anc);
         require "measurement writes its exact declared syndrome slot"
           (band.rreg=CSyn && eval band.rbase=cbase+j && eval band.rlen=1)
     | _ -> fail "check measurement has the wrong output/consumption shape");
    let expected = data_observable n (n+count) declared in
    expected.z.(anc) <- true;
    require (Printf.sprintf "%s check %d: U* M U = declared check times initial ancilla Z"
      code.Code.name j) (equal expected (measured_pullback index (n+count) segment));
    incr checked;
    (* This also guards against a circuit that reads the right parity while
       changing another declared stabilizer or a logical representative. *)
    List.iter (fun op ->
      let wanted = data_observable n (n+count) op in
      let actual = pullback index segment (data_observable n (n+count) op) in
      require "extraction preserves every declared stabilizer and logical representative"
        (equal wanted actual);
      incr preserved) (checks @ code.Code.log_x @ code.Code.log_z);
    let is_two o = match o.kind with Gate2q _ -> true | _ -> false in
    (* CZ is symmetric. Signed all-Z rows use a CZ ladder, so corrupt its axis
       instead of pretending that swapping its operands changes the circuit. *)
    let is_asym o = match o.kind with Gate2q ("CNOT" | "CX" | "CY") -> true | _ -> false in
    let is_sign o = match o.kind with Gate1q ("Z" | "X") -> true | _ -> false in
    let mutants =
      [ "dropped two-qubit gate", mutate_first is_two (fun _ -> []) segment
      ; (if List.exists is_asym segment then
           "reversed control/target",
           mutate_first is_asym (fun o -> [{o with sites=List.rev o.sites}]) segment
         else "wrong controlled axis",
           mutate_first is_two (fun o -> [{o with kind=Gate2q "CNOT"}]) segment)
      ] @ (if declared.Code.negative then
        [ "dropped sign preparation", mutate_first is_sign (fun _ -> []) segment ] else []) @ [
        "wrong readout basis", mutate_first
          (fun o -> match o.kind with Measure _ -> true | _ -> false)
          (fun o -> match o.kind with Measure BX -> [{o with kind=Measure BZ}]
            | Measure BZ -> [{o with kind=Measure BX}] | _ -> assert false) segment ] in
    List.iter (fun (name,mutant) ->
      require ("checker rejects " ^ name)
        (not (equal expected (measured_pullback index (n+count) mutant)));
      incr rejected) mutants) chunks;
  require "every declared check is measured" (Array.for_all Fun.id seen)

(* The coloured order must be a permutation of the declared checks; the caller
   also requires it to reorder at least one declared code. *)
let check_colouring (code : Code.block) =
  let order = Rules2.conflict_order code.Code.stabs in
  require "coloured order is a permutation of the declared checks"
    (List.sort compare (List.map fst order) = List.init (List.length code.Code.stabs) Fun.id);
  order

(* A code with one generator negated: the same group up to the sign convention,
   and the circuit must measure the signed row. *)
let negate i (b : Code.block) = { b with Code.name = b.Code.name ^ "-neg" ^ string_of_int i;
  Code.stabs = List.mapi (fun j o -> if j = i then { o with Code.negative = true } else o) b.Code.stabs }

(* A two-qubit code whose only check is YY and whose logical Z is the mixed row
   X[0]Z[1]: exercises the CY ladder and a non-uniform logical representative. *)
let yy_code : Code.block =
  { name = "YY"; n = 2; k = 1; d = 1
  ; stabs = [ Code.oper_of_word "YY" ]
  ; log_x = [ Code.oper_of_word "XX" ]
  ; log_z = [ Code.oper_of_word "XZ" ]; phases = []; tgates = [] }

let () =
  check_algebra ();
  let codes =
    [Code.rotated_surface 3;Code.rotated_surface 5;Code.steane;Code.two_logical;
     Code.five_qubit;yy_code;negate 0 Code.steane;negate 4 Code.steane;
     negate 1 Code.five_qubit;negate 0 yy_code] in
  let run () = List.iter (fun code ->
    require "test uses a valid declared stabilizer code" (Code.check_wf code).Code.wf_ok;
    check_round code RData 13 97 101;
    check_round code RAncPatch 211 401 17) codes in
  run ();
  let declared_order = !checked in
  Rules2.colored_rounds := true;
  let reordered = List.exists (fun code ->
    List.map fst (check_colouring code) <> List.init (List.length code.Code.stabs) Fun.id) codes in
  require "coloured rounds reorder at least one declared code" reordered;
  run ();
  let coloured = !checked - declared_order in
  (* Local checks emit the same measured circuits without routed connections. *)
  Rules2.local_checks := true;
  let d5 = Code.rotated_surface 5 in
  let routed = List.exists (fun o -> o.kind = Route)
    (operations (Rules2.surface_round (Rules2.ctx2_of d5) (Lit 13) (Lit 97) (Lit 101))) in
  require "local checks emit no route in a surface round" (not routed);
  run ();
  Rules2.local_checks := false;
  Rules2.colored_rounds := false;
  Printf.printf "stabilizer extraction: %d exact emitted readout pullbacks (%d declared-order, %d coloured, %d coloured local), %d preserved code/logical observables, %d rejected circuit mutations (surface d3/d5, Steane, LP2, five-qubit, YY and signed variants; data and encoded-ancilla placements)\n"
    !checked declared_order coloured (!checked - declared_order - coloured) !preserved !rejected
