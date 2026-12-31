(* A small interpreter of `.qppm` on a state vector, for tests of rewrites: data wires plus ancillas that come
   and go, measurements with random outcomes, frames applied at once.  It runs the items adders and Toffoli
   windows are made of, and refuses the rest. *)
open Formalrv_compile
open Qppm_ast

(* ── A state vector with ancillas that come and go ─────────────────────────── *)

type st = { mutable re : float array; mutable im : float array; mutable bits : int }

let rec popcount x = if x = 0 then 0 else (x land 1) + popcount (x lsr 1)

let popcount_parity x =
  let x = x lxor (x lsr 32) in
  let x = x lxor (x lsr 16) in
  let x = x lxor (x lsr 8) in
  let x = x lxor (x lsr 4) in
  let x = x lxor (x lsr 2) in
  let x = x lxor (x lsr 1) in
  x land 1

(* The factor i^(number of Y) of X^xm Z^zm, Y being i X Z, as (re, im). *)
let y_phase xm zm =
  match popcount (xm land zm) land 3 with 0 -> (1., 0.) | 1 -> (0., 1.) | 2 -> (-1., 0.) | _ -> (0., -1.)

let image st xm zm =
  let n = Array.length st.re in
  let re = Array.make n 0. and im = Array.make n 0. in
  let pr, pi = y_phase xm zm in
  for i = 0 to n - 1 do
    let s = if popcount_parity (i land zm) = 1 then -1. else 1. in
    let a = s *. st.re.(i) and b = s *. st.im.(i) in
    re.(i lxor xm) <- (pr *. a) -. (pi *. b);
    im.(i lxor xm) <- (pr *. b) +. (pi *. a)
  done;
  (re, im)

let pauli st xm zm =
  let re, im = image st xm zm in
  st.re <- re;
  st.im <- im

let normalize st =
  let t = ref 0. in
  Array.iter (fun x -> t := !t +. (x *. x)) st.re;
  Array.iter (fun x -> t := !t +. (x *. x)) st.im;
  let r = 1. /. sqrt !t in
  st.re <- Array.map (fun x -> x *. r) st.re;
  st.im <- Array.map (fun x -> x *. r) st.im

(* Measure the product X^xm Z^zm with its Y phase; its outcome at random. *)
let measure st xm zm =
  let n = Array.length st.re in
  let pr, pi = image st xm zm in
  let p0 = ref 0. in
  for i = 0 to n - 1 do
    let a = (st.re.(i) +. pr.(i)) /. 2. and b = (st.im.(i) +. pi.(i)) /. 2. in
    p0 := !p0 +. (a *. a) +. (b *. b)
  done;
  let r = if Random.float 1. < !p0 then 0 else 1 in
  let sign = if r = 0 then 1. else -1. in
  for i = 0 to n - 1 do
    st.re.(i) <- (st.re.(i) +. (sign *. pr.(i))) /. 2.;
    st.im.(i) <- (st.im.(i) +. (sign *. pi.(i))) /. 2.
  done;
  normalize st;
  r

(* Take bit [pos] out; its value must be a product with the rest.  [value] keeps that branch. *)
let drop_bit st pos value =
  let n = Array.length st.re / 2 in
  let lo = (1 lsl pos) - 1 in
  let at k = k land lo lor ((k land lnot lo) lsl 1) lor (value lsl pos) in
  st.re <- Array.init n (fun k -> st.re.(at k));
  st.im <- Array.init n (fun k -> st.im.(at k));
  st.bits <- st.bits - 1;
  normalize st

(* New bits at the top, in the product state [re, im]. *)
let extend st (re2 : float array) (im2 : float array) k =
  let n = Array.length st.re and m = 1 lsl k in
  let re = Array.make (n * m) 0. and im = Array.make (n * m) 0. in
  for j = 0 to m - 1 do
    for i = 0 to n - 1 do
      re.(i + (j * n)) <- (st.re.(i) *. re2.(j)) -. (st.im.(i) *. im2.(j));
      im.(i + (j * n)) <- (st.re.(i) *. im2.(j)) +. (st.im.(i) *. re2.(j))
    done
  done;
  st.re <- re;
  st.im <- im;
  st.bits <- st.bits + k

(* |AutoCCZ>: x, y, z = sites 0, 1, 2 in the CCZ state; pairs (3,4) on (y,z), (5,6) on (x,z), (7,8) on (x,y),
   each CZ|++> then CNOT-linked from its two state qubits (docs/design/CCZ_SELECTION_PASS.md 8.1). *)
let autoccz () =
  let re = Array.make 512 0. and im = Array.make 512 0. in
  let r = 1. /. sqrt 512. in
  for w = 0 to 511 do
    let b k = (w lsr k) land 1 in
    let x = b 0 and y = b 1 and z = b 2 in
    let pair p q u v = p lxor u * (q lxor v) in
    let phase = (x * y * z) + pair (b 3) (b 4) y z + pair (b 5) (b 6) x z + pair (b 7) (b 8) x y in
    re.(w) <- (if phase land 1 = 1 then -.r else r)
  done;
  (re, im)

(* ── The interpreter ───────────────────────────────────────────────────────── *)

let rec ev env (e : Gexpr.expr) : int =
  match e with
  | Lit n -> n
  | Var v -> ( try List.assoc v env with Not_found -> failwith ("unbound " ^ v))
  | Add (a, b) -> ev env a + ev env b
  | Sub (a, b) -> max 0 (ev env a - ev env b)
  | Mul (a, b) -> ev env a * ev env b
  | Div (a, b) -> ev env a / ev env b
  | Mod (a, b) -> ev env a mod ev env b
  | Pow (a, b) -> int_of_float (float_of_int (ev env a) ** float_of_int (ev env b))
  | IfLt (x, y, a, b) -> if ev env x < ev env y then ev env a else ev env b
  | _ -> failwith "expression"

type frame = { mrec : (int, bool) Hashtbl.t; ancs : (int, int) Hashtbl.t }

let run (f : qppm_file) (st : st) name args =
  let crec = Hashtbl.create 16 in
  let rec go fr env sh (p : ast) =
    let read (s : csite) =
      let i = ev env s.cidx in
      Option.value ~default:false (Hashtbl.find_opt (if s.creg = C then crec else fr.mrec) i)
    in
    let write (s : csite) v =
      let i = ev env s.cidx in
      Hashtbl.replace (if s.creg = C then crec else fr.mrec) i v
    in
    let masks fs =
      List.fold_left
        (fun (xm, zm) (g : pfactor) ->
          let pos =
            match g.reg with Q -> ev env g.qubit + sh | Anc -> Hashtbl.find fr.ancs (ev env g.qubit)
          in
          let bit = 1 lsl pos in
          match g.kind with X -> (xm lxor bit, zm) | Z -> (xm, zm lxor bit) | Y -> (xm lxor bit, zm lxor bit))
        (0, 0) fs
    in
    let remove_anc pos =
      Hashtbl.filter_map_inplace
        (fun _ p -> if p = pos then None else if p > pos then Some (p - 1) else Some p)
        fr.ancs
    in
    match p with
    | Nop -> ()
    | App (a, b) ->
        go fr env sh a;
        go fr env sh b
    | ForRange (v, a, b, q) ->
        for i = ev env a to ev env b - 1 do
          go fr ((v, i) :: env) sh q
        done
    | Ite (PNonzero e, a, b) -> if ev env e <> 0 then go fr env sh a else go fr env sh b
    | Ite (PIsZero e, a, b) -> if ev env e = 0 then go fr env sh a else go fr env sh b
    | Cond (s, q) -> if read s then go fr env sh q
    | CondNot (s, q) -> if not (read s) then go fr env sh q
    | Call (g, args, m) ->
        let d = List.find (fun (d : gadget) -> d.gname = g) f.gadgets in
        let env' = List.combine d.gparams (List.map (ev env) args) in
        let sh' = match m with MapId -> sh | MapShift e -> sh + ev env e in
        go { mrec = Hashtbl.create 16; ancs = Hashtbl.create 16 } env' sh' d.gbody
    | PrepMagic (YPlus, a) ->
        let pos = st.bits in
        let r = 1. /. sqrt 2. in
        extend st [| r; 0. |] [| 0.; r |] 1;
        Hashtbl.replace fr.ancs (ev env a) pos
    | PrepMagic (TState, a) ->
        let pos = st.bits in
        let r = 1. /. sqrt 2. in
        extend st [| r; 0.5 |] [| 0.; 0.5 |] 1;
        Hashtbl.replace fr.ancs (ev env a) pos
    | PrepMagic (AutoCczState, a) ->
        let pos = st.bits and s = ev env a in
        let re, im = autoccz () in
        extend st re im 9;
        for k = 0 to 8 do
          Hashtbl.replace fr.ancs (s + k) (pos + k)
        done
    | MeasP (fs, r) -> (
        let xm, zm = masks fs in
        write r (measure st xm zm = 1);
        match fs with
        | [ { reg = Anc; kind; qubit; _ } ] ->
            let pos = Hashtbl.find fr.ancs (ev env qubit) in
            let value = if kind = Z && read r then 1 else 0 in
            drop_bit st pos value;
            remove_anc pos
        | _ -> ())
    | Meas (q, dst) ->
        let bit = 1 lsl (ev env q + sh) in
        Hashtbl.replace crec (ev env dst) (measure st 0 bit = 1)
    | FrameP fs ->
        let xm, zm = masks fs in
        pauli st xm zm
    | _ -> failwith "an item the small interpreter does not run"
  in
  let d = List.find (fun (d : gadget) -> d.gname = name) f.gadgets in
  go { mrec = Hashtbl.create 16; ancs = Hashtbl.create 16 } (List.combine d.gparams args) 0 d.gbody

(* The amplitudes of a random state of the wires in [wires], the rest |0>. *)
let input nd wires =
  let n = 1 lsl nd in
  let re = Array.make n 0. and im = Array.make n 0. in
  let mask = List.fold_left (fun m w -> m lor (1 lsl w)) 0 wires in
  for i = 0 to n - 1 do
    if i land lnot mask = 0 then begin
      re.(i) <- Random.float 2. -. 1.;
      im.(i) <- Random.float 2. -. 1.
    end
  done;
  let st = { re; im; bits = nd } in
  normalize st;
  st

let copy st = { re = Array.copy st.re; im = Array.copy st.im; bits = st.bits }

let overlap a b =
  let re = ref 0. and im = ref 0. in
  Array.iteri
    (fun i x ->
      re := !re +. (x *. b.re.(i)) +. (a.im.(i) *. b.im.(i));
      im := !im +. (x *. b.im.(i)) -. (a.im.(i) *. b.re.(i)))
    a.re;
  sqrt ((!re *. !re) +. (!im *. !im))
