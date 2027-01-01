(* Small-instance regression of the authored Jacinto2026.prog gadgets.

   The parsed source (the compiler's own reader, `use` closure included) is interpreted on a sparse
   complex statevector for one chosen measurement-outcome branch at a time: gates, measurements,
   record guards, record-parity guards, loops, compile-time branches, calls and placement maps.
   Every branch of a correct gadget must end in exactly one basis state, the ideal output, with
   the positive amplitude 2^(-m/2) where m is the number of measurements the branch performs (all
   of them are uniform). A wrong carry, a missing correction or a leftover phase fails the check.
   This is a finite numerical regression at small register widths, not a proof. *)
open Formalrv_compile
open Gexpr
open Prog

let require label ok = if not ok then failwith ("jacinto source: " ^ label)
let relative = "FormalRV/Audit/Jacinto2026/Jacinto2026.prog"

let rec find_source dir =
  let p = Filename.concat dir relative in
  if Sys.file_exists p then p
  else
    let parent = Filename.dirname dir in
    if parent = dir then failwith "cannot find Jacinto2026.prog" else find_source parent

(* Expressions, with the lookup table and the coset round constants. *)

let table : int array ref = ref [||]

(* KC.(r) = 2^r·N mod 2^jL and KCbar.(r) = 2^jL − KC.(r), the coset initialiser's constants *)
let kc : int array ref = ref [||]
and kcbar : int array ref = ref [||]

let rec ev env e =
  match e with
  | Var s -> ( match List.assoc_opt s env with Some v -> v | None -> 0)
  | Lit n -> n
  | Add (a, b) -> ev env a + ev env b
  | Sub (a, b) -> max 0 (ev env a - ev env b)
  | Mul (a, b) -> ev env a * ev env b
  | Div (a, b) ->
      let d = ev env b in
      if d = 0 then 0 else ev env a / d
  | Mod (a, b) ->
      let d = ev env b in
      if d = 0 then ev env a else ev env a mod d
  | Pow (a, b) ->
      let base = ev env a and k = ev env b in
      let rec go acc i = if i <= 0 then acc else go (acc * base) (i - 1) in
      go 1 k
  | Arr ("T", i) ->
      let i = ev env i in
      if i < Array.length !table then !table.(i) else 0
  | Arr ("KC", i) -> !kc.(ev env i)
  | Arr ("KCbar", i) -> !kcbar.(ev env i)
  | Arr _ -> failwith "unexpected array"
  | IfLt (x, y, a, b) -> if ev env x < ev env y then ev env a else ev env b
  | TableMax _ | RecBand _ | Sum _ -> failwith "unexpected expression"

let pred env = function
  | PIsZero e -> ev env e = 0
  | PNonzero e -> ev env e <> 0
  | PTestBit (x, k) -> (ev env x lsr ev env k) land 1 = 1

(* The sparse state and one branch. *)

type st = {
  mutable amps : (int * Complex.t) list;
  records : (int, int) Hashtbl.t;
  mutable measured : int;
  outcome : int -> int;
}

let bit x q = (x lsr q) land 1

let normalize amps =
  let h = Hashtbl.create 16 in
  List.iter
    (fun (x, a) ->
      let b = try Hashtbl.find h x with Not_found -> Complex.zero in
      Hashtbl.replace h x (Complex.add a b))
    amps;
  Hashtbl.fold (fun x a acc -> if Complex.norm a > 1e-14 then (x, a) :: acc else acc) h []

let flip s q pred = s.amps <- List.map (fun (x, a) -> if pred x then (x lxor (1 lsl q), a) else (x, a)) s.amps

let phase s q k pred =
  let angle = -.Float.pi /. (2. ** float_of_int k) in
  let z = { Complex.re = cos angle; im = sin angle } in
  s.amps <- List.map (fun (x, a) -> if bit x q = 1 && pred x then (x, Complex.mul z a) else (x, a)) s.amps

let hadamard s q =
  let r = { Complex.re = sqrt 0.5; im = 0. } in
  s.amps <-
    normalize
      (List.concat_map
         (fun (x, a) ->
           let x0 = x land lnot (1 lsl q) and x1 = x lor (1 lsl q) in
           let a = Complex.mul r a in
           [ (x0, a); (x1, if bit x q = 1 then Complex.neg a else a) ])
         s.amps)

let distinct qs = require "distinct operands" (List.length (List.sort_uniq compare qs) = List.length qs)
let gadgets : (string, gadget_decl) Hashtbl.t = Hashtbl.create 64
let globals : (string * int) list ref = ref []

let rec run s env wmap c =
  let w e = wmap (ev env e) in
  match c with
  | CSkip -> ()
  | CSeq (a, b) ->
      run s env wmap a;
      run s env wmap b
  | CX_ q -> flip s (w q) (fun _ -> true)
  | CCXg (a, q) ->
      let a = w a and q = w q in
      distinct [ a; q ];
      flip s q (fun x -> bit x a = 1)
  | CCCX (a, b, q) ->
      let a = w a and b = w b and q = w q in
      distinct [ a; b; q ];
      flip s q (fun x -> bit x a = 1 && bit x b = 1)
  | CH q -> hadamard s (w q)
  | CRz (q, k) -> phase s (w q) (ev env k) (fun _ -> true)
  | CCtrl (a, CRz (q, k)) ->
      let a = w a and q = w q in
      distinct [ a; q ];
      phase s q (ev env k) (fun x -> bit x a = 1)
  | CMeasure (q, r) ->
      let q = w q and r = ev env (Prog_check.strip_rec_base r) in
      require "write-once record" (not (Hashtbl.mem s.records r));
      let v = s.outcome s.measured in
      s.measured <- s.measured + 1;
      Hashtbl.replace s.records r v;
      s.amps <- List.filter (fun (x, _) -> bit x q = v) s.amps
  | CCif (r, b) -> (
      match Hashtbl.find_opt s.records (ev env (Prog_check.strip_rec_base r)) with
      | Some 1 -> run s env wmap b
      | Some _ -> ()
      | None -> failwith "guard before its measurement")
  | CCifPar (v, n, r, p, b) ->
      let parity = ref 0 in
      for i = 0 to ev env n - 1 do
        let env' = (v, i) :: env in
        if pred env' p then
          match Hashtbl.find_opt s.records (ev env' (Prog_check.strip_rec_base r)) with
          | Some x -> parity := !parity lxor x
          | None -> failwith "parity guard before its measurement"
      done;
      if !parity = 1 then run s env wmap b
  | CForRange (v, lo, hi, b) | CForRangeH (v, lo, hi, b) ->
      for i = ev env lo to ev env hi - 1 do
        run s ((v, i) :: env) wmap b
      done
  | CForRangeDown (v, hi, b) ->
      for i = ev env hi - 1 downto 0 do
        run s ((v, i) :: env) wmap b
      done
  | CIte (p, a, b) -> if pred env p then run s env wmap a else run s env wmap b
  | CEmbed (o, b) ->
      let o = ev env o in
      run s env (fun q -> wmap (o + q)) b
  | CCall (nm, args, m) ->
      require "no reversed calls" (not (is_reversed nm));
      let g = try Hashtbl.find gadgets nm with Not_found -> failwith ("unknown gadget " ^ nm) in
      let vals = List.map (ev env) args in
      let env' = List.combine g.dparams vals @ !globals in
      let wmap' =
        match m with
        | MGen e -> fun q -> wmap (ev ((idx_var, q) :: env) e)
        | MTable xs ->
            let xs = Array.of_list (List.map (ev env) xs) in
            fun q -> wmap xs.(q)
      in
      run s env' wmap' g.dbody
  | CCtrl _ -> failwith "unsupported control"

(** Run gadget [name] on basis [input] for the outcome vector [outcome]; returns the final sparse state and
    the number of measurements. *)
let branch name args input outcome =
  let s = { amps = [ (input, Complex.one) ]; records = Hashtbl.create 64; measured = 0; outcome } in
  run s !globals (fun q -> q) (CCall (name, List.map (fun v -> Lit v) args, map_id));
  (normalize s.amps, s.measured)

let exactly amps expected scale =
  match amps with
  | [ (x, a) ] -> x = expected && Complex.norm (Complex.sub a { Complex.re = scale; im = 0. }) < 1e-9
  | _ -> false

let rng = Random.State.make [| 20261017 |]

let random_outcome () =
  let bits = Random.State.bits rng lor (Random.State.bits rng lsl 30) in
  fun k -> (bits lsr (k mod 60)) land 1

let field x base width = (x lsr base) land ((1 lsl width) - 1)
let place base width v = (v land ((1 lsl width) - 1)) lsl base

let () =
  let source = find_source (Sys.getcwd ()) in
  let f = parse_file (Progc.load_prog source) in
  List.iter (fun (g : gadget_decl) -> Hashtbl.replace gadgets g.dname g) f.fgadgets;
  let cases = ref 0 in

  (* 1. The adder: T (3) + Y (5) with 4 carries, every input and every outcome branch. *)
  let n = 3 and l = 5 in
  let tB = 0 and yB = 3 and cB = 8 in
  for t = 0 to (1 lsl n) - 1 do
    for y = 0 to (1 lsl l) - 1 do
      let input = place tB n t lor place yB l y in
      let expected = place tB n t lor place yB l ((t + y) mod (1 lsl l)) in
      for o = 0 to (1 lsl (l - 1)) - 1 do
        let amps, m = branch "jcAdder" [ n; l; tB; yB; cB; 0 ] input (fun k -> (o lsr k) land 1) in
        require
          (Printf.sprintf "adder t=%d y=%d branch=%d" t y o)
          (m = l - 1 && exactly amps expected (2. ** (-.float_of_int m /. 2.)));
        incr cases
      done
    done
  done;

  (* 2. One lookup-add-unlookup step for multiplicand windows of 2 bits (full window hq = 2, partial
     last window hq = 1) and of 3 bits (hq = 3, whose phase lookup iterates over two levels, and
     the partial hq = 2). Layout E | S | Y | C | T with E 2, S and Y 5, C 4 and T 3 qubits. *)
  let we = 2 in
  let eB = 0 and sB = 2 and yB = 7 and cB = 12 and tB = 16 in
  table := Array.init 64 (fun i -> ((i * 5) + 3) land 7);
  List.iter
    (fun (wmul, windows) ->
      globals :=
        [
          ("bits", n); ("jL", l); ("wExp", we); ("wMul", wmul); ("expWire", eB); ("cBase", cB); ("tBase", tB);
        ];
      List.iter
        (fun (k, hq) ->
          let wq = we + hq in
          for e = 0 to (1 lsl we) - 1 do
            for sv = 0 to (1 lsl l) - 1 do
              for y = 0 to (1 lsl l) - 1 do
                if (y + sv + e) mod 3 = 0 then begin
                  let input = place eB we e lor place sB l sv lor place yB l y in
                  let window = field sv (k * wmul) hq in
                  let addend = !table.(e + ((1 lsl we) * window)) in
                  let expected =
                    place eB we e lor place sB l sv lor place yB l ((y + addend) mod (1 lsl l))
                  in
                  for _ = 1 to 8 do
                    let amps, m =
                      branch "jcLookupAdd" [ wq; hq; sB + (wmul * k); yB; 0; 0 ] input (random_outcome ())
                    in
                    require
                      (Printf.sprintf "lookup-add wMul=%d k=%d e=%d s=%d y=%d" wmul k e sv y)
                      (exactly amps expected (2. ** (-.float_of_int m /. 2.)));
                    incr cases
                  done
                end
              done
            done
          done)
        windows)
    [ (2, [ (0, 2); (2, 1) ]); (3, [ (0, 3); (1, 2) ]) ];

  (* 3. The measured coset initialiser: |z> becomes 2^(-c/2) sum_j |z + jN> on every branch. *)
  let l = 5 and c = 2 and nn = 5 in
  let zB = 0 and cB = 5 and ctl = 9 in
  kc := Array.init c (fun r -> (nn lsl r) land ((1 lsl l) - 1));
  kcbar := Array.map (fun k -> (1 lsl l) - k) !kc;
  for z = 0 to nn - 1 do
    for _ = 1 to 400 do
      let amps, m = branch "jcCosetInit" [ l; c; nn; zB; ctl; cB; 0 ] (place zB l z) (random_outcome ()) in
      let scale = 2. ** (-.float_of_int (m + c) /. 2.) in
      let ideal = List.sort compare (List.init (1 lsl c) (fun j -> z + (j * nn))) in
      let got = List.sort compare (List.map fst amps) in
      require (Printf.sprintf "coset z=%d support" z) (got = ideal);
      require
        (Printf.sprintf "coset z=%d amplitudes" z)
        (List.for_all
           (fun (_, a) -> Complex.norm (Complex.sub a { Complex.re = scale; im = 0. }) < 1e-9)
           amps);
      incr cases
    done
  done;
  (* Negative controls: a source with a correction removed must fail the same check. *)
  let mutated label name rewrite f =
    let g = Hashtbl.find gadgets name in
    Hashtbl.replace gadgets name { g with dbody = rewrite g.dbody };
    let caught =
      try
        f ();
        false
      with Failure _ -> true
    in
    Hashtbl.replace gadgets name g;
    require ("negative control detects " ^ label) caught
  in
  let without name f = mutated ("a missing " ^ name) name (fun _ -> CSkip) f in
  (* Every record-parity block of a body, deleted: the unlookup's phase fix-up leaves. *)
  let rec no_parity = function
    | CCifPar _ -> CSkip
    | CSeq (a, b) -> CSeq (no_parity a, no_parity b)
    | CIte (p, a, b) -> CIte (p, no_parity a, no_parity b)
    | CForRange (v, lo, hi, b) -> CForRange (v, lo, hi, no_parity b)
    | CForRangeH (v, lo, hi, b) -> CForRangeH (v, lo, hi, no_parity b)
    | CForRangeDown (v, hi, b) -> CForRangeDown (v, hi, no_parity b)
    | CCif (r, b) -> CCif (r, no_parity b)
    | c -> c
  in
  globals := [];
  without "jcCarryTail" (fun () ->
      for t = 0 to 7 do
        for y = 0 to 31 do
          let input = place 0 3 t lor place 3 5 y in
          let amps, m = branch "jcAdder" [ 3; 5; 0; 3; 8; 0 ] input (fun _ -> 0) in
          require "adder"
            (exactly amps (place 0 3 t lor place 3 5 ((t + y) mod 32)) (2. ** (-.float_of_int m /. 2.)))
        done
      done);
  globals :=
    [ ("bits", 3); ("jL", 5); ("wExp", 2); ("wMul", 2); ("expWire", 0); ("cBase", 12); ("tBase", 16) ];
  mutated "missing phase fix-up leaves" "jcUnlookup" no_parity (fun () ->
      for e = 0 to 3 do
        for sv = 0 to 31 do
          let input = place 0 2 e lor place 2 5 sv in
          for _ = 1 to 8 do
            let amps, m = branch "jcLookupAdd" [ 4; 2; 2; 7; 0; 0 ] input (random_outcome ()) in
            let addend = !table.(e + (4 * field sv 0 2)) in
            require "lookup-add" (exactly amps (input lor place 7 5 addend) (2. ** (-.float_of_int m /. 2.)))
          done
        done
      done);
  without "jcScComparePhase" (fun () ->
      for _ = 1 to 400 do
        let amps, m = branch "jcCosetInit" [ 5; 2; 5; 0; 9; 5; 0 ] (place 0 5 1) (random_outcome ()) in
        let scale = 2. ** (-.float_of_int (m + 2) /. 2.) in
        require "coset"
          (List.for_all
             (fun (_, a) -> Complex.norm (Complex.sub a { Complex.re = scale; im = 0. }) < 1e-9)
             amps)
      done);
  (* A wrong round constant: bit 1 of KC.(0) flipped. *)
  let right = !kc in
  kc := Array.mapi (fun r k -> if r = 0 then k lxor 2 else k) right;
  let caught =
    try
      for _ = 1 to 400 do
        let amps, _ = branch "jcCosetInit" [ 5; 2; 5; 0; 9; 5; 0 ] (place 0 5 1) (random_outcome ()) in
        require "coset" (List.sort compare (List.map fst amps) = [ 1; 6; 11; 16 ])
      done;
      false
    with Failure _ -> true
  in
  kc := right;
  require "negative control detects a wrong round constant" caught;
  Printf.printf "jacinto_source_cases: %d branch checks pass; 4 negative controls fail as they must\n" !cases
