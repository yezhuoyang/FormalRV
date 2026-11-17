(* Interpreter of a parsed .prog body on a sparse state of wide registers.

   The state is a list of computational basis states, each a bit vector of any width with a complex
   amplitude. Gates act on every term; a measurement samples its outcome from the Born weights of
   the terms and projects. The arithmetic of an elliptic-curve point addition keeps the state at one
   term between measurements and at two during a measurement in the X basis, so a full 256-bit
   circuit of about a million Toffolis runs in seconds. Table entries are arbitrary-precision
   integers: a bit test of `T[e]` reads the table directly, since a 256-bit coordinate does not fit
   the machine integers of the expression evaluator.

   Entry points: [create], [set_bits], [get_bits], [run_gadget], and the counters of executed
   Toffolis, measurements and guarded bodies in [sim]. *)
open Formalrv_compile
open Gexpr
open Prog

exception Interp of string
let fail fmt = Printf.ksprintf (fun s -> raise (Interp s)) fmt

type term = { bits : Bytes.t; mutable amp : Complex.t }

type sim =
  { mutable terms : term list
  ; width : int
  ; records : (int, int) Hashtbl.t
  ; rng : Random.State.t
  ; gadgets : (string, gadget_decl) Hashtbl.t
  ; mutable globals : (string * Z.t) list
  ; tables : (string, int -> Z.t) Hashtbl.t
  ; mutable toffoli : int
  ; mutable measured : int
  ; mutable cliffords : int
  ; mutable rotations : int
  ; mutable guarded_toffoli : int   (* Toffolis executed under a taken record guard *)
  ; mutable guard_depth : int
  ; mutable max_wire : int }

let create ?(seed = 20261115) ~width (f : prog_file) =
  let gadgets = Hashtbl.create 128 in
  List.iter (fun (g : gadget_decl) -> Hashtbl.replace gadgets g.dname g) f.fgadgets;
  { terms = [ { bits = Bytes.make ((width + 7) / 8) '\000'; amp = Complex.one } ]
  ; width; records = Hashtbl.create 1024; rng = Random.State.make [| seed |]; gadgets
  ; globals = []; tables = Hashtbl.create 8; toffoli = 0; measured = 0; cliffords = 0
  ; rotations = 0; guarded_toffoli = 0; guard_depth = 0; max_wire = -1 }

let get b q = Char.code (Bytes.unsafe_get b (q lsr 3)) land (1 lsl (q land 7)) <> 0
let flip b q =
  Bytes.unsafe_set b (q lsr 3) (Char.unsafe_chr (Char.code (Bytes.unsafe_get b (q lsr 3)) lxor (1 lsl (q land 7))))

(** Write the low [n] bits of [v] at wires [base, base + n) of every term (the wires must be zero). *)
let set_bits s ~base ~n (v : Z.t) =
  List.iter (fun t ->
    for i = 0 to n - 1 do
      if get t.bits (base + i) then fail "set_bits: wire %d is not clean" (base + i);
      if Z.testbit v i then flip t.bits (base + i)
    done) s.terms

(** The value of wires [base, base + n) with stride [stride], when the state is one basis state. *)
let get_bits ?(stride = 1) s ~base ~n =
  match s.terms with
  | [ t ] ->
      let v = ref Z.zero in
      for i = n - 1 downto 0 do
        v := Z.shift_left !v 1;
        if get t.bits (base + stride * i) then v := Z.succ !v
      done;
      !v
  | l -> fail "get_bits: the state has %d terms" (List.length l)

let single s = match s.terms with [ t ] -> t | l -> fail "the state has %d terms" (List.length l)

(** Every wire of the single term outside the listed [(base, n)] bands is zero. *)
let clean_outside s bands =
  let t = single s in
  let ok = ref true in
  for q = 0 to s.width - 1 do
    if get t.bits q && not (List.exists (fun (b, n) -> q >= b && q < b + n) bands) then ok := false
  done;
  !ok

(* Expressions are evaluated over arbitrary-precision integers: `2^kap - cc` at kap = 65 and the
   prime `2^nb - cc` appear in bit tests. Subtraction is truncated, division is floor. *)
let rec evz s env e : Z.t =
  match e with
  | Lit n -> Z.of_int n
  | Var v -> (match List.assoc_opt v env with
      | Some x -> x
      | None -> (match List.assoc_opt v s.globals with Some x -> x | None -> fail "unbound %s" v))
  | Add (a, b) -> Z.add (evz s env a) (evz s env b)
  | Sub (a, b) -> let d = Z.sub (evz s env a) (evz s env b) in if Z.sign d < 0 then Z.zero else d
  | Mul (a, b) -> Z.mul (evz s env a) (evz s env b)
  | Div (a, b) -> let d = evz s env b in if Z.sign d = 0 then Z.zero else Z.fdiv (evz s env a) d
  | Mod (a, b) -> let d = evz s env b in if Z.sign d = 0 then evz s env a else Z.erem (evz s env a) d
  | Pow (a, b) -> Z.pow (evz s env a) (Z.to_int (evz s env b))
  | Arr (t, i) ->
      (match Hashtbl.find_opt s.tables t with
       | Some f -> f (Z.to_int (evz s env i))
       | None -> fail "unknown table %s" t)
  | IfLt (x, y, a, b) -> if Z.lt (evz s env x) (evz s env y) then evz s env a else evz s env b
  | TableMax _ | RecBand _ | Sum _ -> fail "unexpected expression in a body"

let ev s env e =
  match e with
  | Lit n -> n
  | _ -> let v = evz s env e in
      if Z.fits_int v then Z.to_int v else fail "an index does not fit a machine integer"

let pred s env = function
  | PIsZero e -> Z.sign (evz s env e) = 0
  | PNonzero e -> Z.sign (evz s env e) <> 0
  | PTestBit (x, k) -> Z.testbit (evz s env x) (ev s env k)

let merge terms =
  let h = Hashtbl.create 8 in
  List.iter (fun t ->
    let k = Bytes.to_string t.bits in
    match Hashtbl.find_opt h k with
    | Some u -> u.amp <- Complex.add u.amp t.amp
    | None -> Hashtbl.replace h k t) terms;
  Hashtbl.fold (fun _ t acc -> if Complex.norm t.amp > 1e-12 then t :: acc else acc) h []

let hadamard s q =
  let r = { Complex.re = sqrt 0.5; im = 0. } in
  let out = List.concat_map (fun t ->
    let a = Complex.mul r t.amp in
    let one = get t.bits q in
    let b0 = Bytes.copy t.bits and b1 = Bytes.copy t.bits in
    if one then flip b0 q else flip b1 q;
    [ { bits = b0; amp = a }; { bits = b1; amp = (if one then Complex.neg a else a) } ]) s.terms in
  s.terms <- (match s.terms with [ _ ] -> out | _ -> merge out)

let measure s q =
  let w1 = List.fold_left (fun acc t -> if get t.bits q then acc +. Complex.norm2 t.amp else acc) 0. s.terms in
  let w = List.fold_left (fun acc t -> acc +. Complex.norm2 t.amp) 0. s.terms in
  let v = if Random.State.float s.rng w < w1 then 1 else 0 in
  let kept = List.filter (fun t -> get t.bits q = (v = 1)) s.terms in
  let norm = sqrt (List.fold_left (fun acc t -> acc +. Complex.norm2 t.amp) 0. kept /. w) in
  List.iter (fun t -> t.amp <- Complex.div t.amp { Complex.re = norm; im = 0. }) kept;
  s.terms <- kept;
  v

let rec run s env (wmap : int -> int) c =
  let w e =
    let q = wmap (ev s env e) in
    if q < 0 || q >= s.width then fail "wire %d outside the %d allocated" q s.width;
    if q > s.max_wire then s.max_wire <- q;
    q in
  match c with
  | CSkip -> ()
  | CSeq (a, b) -> run s env wmap a; run s env wmap b
  | CX_ q -> let q = w q in s.cliffords <- s.cliffords + 1; List.iter (fun t -> flip t.bits q) s.terms
  | CCXg (a, q) ->
      let a = w a and q = w q in
      if a = q then fail "CX on one wire %d" a;
      s.cliffords <- s.cliffords + 1;
      List.iter (fun t -> if get t.bits a then flip t.bits q) s.terms
  | CCCX (a, b, q) ->
      let a = w a and b = w b and q = w q in
      if a = b || a = q || b = q then fail "CCX with repeated wires %d %d %d" a b q;
      s.toffoli <- s.toffoli + 1;
      if s.guard_depth > 0 then s.guarded_toffoli <- s.guarded_toffoli + 1;
      List.iter (fun t -> if get t.bits a && get t.bits b then flip t.bits q) s.terms
  | CH q -> s.cliffords <- s.cliffords + 1; hadamard s (w q)
  | CRz (q, k) ->
      let q = w q and k = ev s env k in
      if k <= 1 then s.cliffords <- s.cliffords + 1 else s.rotations <- s.rotations + 1;
      let angle = -. Float.pi /. (2. ** float_of_int k) in
      let z = { Complex.re = cos angle; im = sin angle } in
      List.iter (fun t -> if get t.bits q then t.amp <- Complex.mul z t.amp) s.terms
  | CCtrl (a, CRz (q, k)) ->
      let a = w a and q = w q and k = ev s env k in
      if a = q then fail "controlled phase on one wire %d" a;
      if k = 0 then s.cliffords <- s.cliffords + 1 else s.rotations <- s.rotations + 3;
      let angle = -. Float.pi /. (2. ** float_of_int k) in
      let z = { Complex.re = cos angle; im = sin angle } in
      List.iter (fun t -> if get t.bits a && get t.bits q then t.amp <- Complex.mul z t.amp) s.terms
  | CCtrl _ -> fail "a control over anything but a phase"
  | CMeasure (q, r) ->
      let q = w q and r = ev s env (Prog_check.strip_rec_base r) in
      if Hashtbl.mem s.records r then fail "record %d written twice" r;
      s.measured <- s.measured + 1;
      Hashtbl.replace s.records r (measure s q)
  | CCif (r, b) ->
      let r = ev s env (Prog_check.strip_rec_base r) in
      (match Hashtbl.find_opt s.records r with
       | Some 1 -> s.guard_depth <- s.guard_depth + 1; run s env wmap b; s.guard_depth <- s.guard_depth - 1
       | Some _ -> ()
       | None -> fail "record %d read before it is written" r)
  | CCifPar (v, n, r, p, b) ->
      let parity = ref 0 in
      for i = 0 to ev s env n - 1 do
        let env' = (v, Z.of_int i) :: env in
        if pred s env' p then begin
          let r = ev s env' (Prog_check.strip_rec_base r) in
          match Hashtbl.find_opt s.records r with
          | Some x -> parity := !parity lxor x
          | None -> fail "record %d read by a parity guard before it is written" r
        end
      done;
      if !parity = 1 then run s env wmap b
  | CForRange (v, lo, hi, b) | CForRangeH (v, lo, hi, b) ->
      for i = ev s env lo to ev s env hi - 1 do run s ((v, Z.of_int i) :: env) wmap b done
  | CForRangeDown (v, hi, b) ->
      for i = ev s env hi - 1 downto 0 do run s ((v, Z.of_int i) :: env) wmap b done
  | CIte (p, a, b) -> if pred s env p then run s env wmap a else run s env wmap b
  | CEmbed (o, b) -> let o = ev s env o in run s env (fun q -> wmap (o + q)) b
  | CCall (nm, args, m) ->
      if is_reversed nm then fail "reversed call of %s" nm;
      let g = match Hashtbl.find_opt s.gadgets nm with Some g -> g | None -> fail "unknown gadget %s" nm in
      if List.length args <> List.length g.dparams then fail "%s: wrong number of arguments" nm;
      let env' = List.combine g.dparams (List.map (evz s env) args) in
      let wmap' = match m with
        | MGen e -> (fun q -> wmap (ev s ((idx_var, Z.of_int q) :: env) e))
        | MTable xs -> let xs = Array.of_list (List.map (ev s env) xs) in (fun q -> wmap xs.(q)) in
      run s env' wmap' g.dbody

(** Run gadget [name] with arguments [args] on the current state, wires placed from [base]. *)
let run_gadget ?(base = 0) s name (args : Z.t list) =
  let g = match Hashtbl.find_opt s.gadgets name with Some g -> g | None -> fail "unknown gadget %s" name in
  if List.length args <> List.length g.dparams then fail "%s: wrong number of arguments" name;
  run s (List.combine g.dparams args) (fun q -> base + q) g.dbody

(** The amplitude of the single remaining term is real and positive with modulus 2^(-m/2)·[scale]
    after [m] uniform measurements: no phase is left on the branch. The state is renormalised at
    each measurement, so the modulus is 1 and only the sign and the imaginary part are checked. *)
let phase_clean s =
  let t = single s in
  Float.abs (t.amp.Complex.re -. 1.) < 1e-9 && Float.abs t.amp.Complex.im < 1e-9

let reset_counters s =
  s.toffoli <- 0; s.measured <- 0; s.cliffords <- 0; s.rotations <- 0; s.guarded_toffoli <- 0

let load_file path = parse_file (Progc.load_prog path)
