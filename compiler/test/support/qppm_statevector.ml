(* A sparse state-vector interpreter of the .qppm source, shared by the pass tests that must show a rewrite keeps
   the program's meaning on real gadgets.  It runs Pauli-product measurements with random outcomes, frames as
   Paulis, `|Y+>`, `|CCZ>` and `|AutoCCZ>` preparations (docs/design/CCZ_SELECTION_PASS.md section 8.1) and the
   classical records; a qubit read alone leaves the entangled part, so a run holds only what is still in use. *)
open Formalrv_compile
open Gexpr
open Qppm_ast
module C = Complex

type site = preg * int

type t = {
  mutable amps : (int, C.t) Hashtbl.t;
  pos : (site, int) Hashtbl.t;
  product : (site, C.t * C.t) Hashtbl.t;
  mutable free : int list;
  records : (creg * int, bool) Hashtbl.t;
  rng : Random.State.t;
  mutable measurements : int;
  mutable merges : int;
  mutable autoccz : int;
  mutable forced : float;  (** the probability of the outcomes that were forced so far *)
}

let create seed =
  let amps = Hashtbl.create 64 in
  Hashtbl.replace amps 0 C.one;
  {
    amps;
    pos = Hashtbl.create 64;
    product = Hashtbl.create 64;
    free = List.init 62 Fun.id;
    records = Hashtbl.create 64;
    rng = Random.State.make [| seed |];
    measurements = 0;
    merges = 0;
    autoccz = 0;
    forced = 1.;
  }

let re x = { C.re = x; im = 0. }
let scale r z = C.mul (re r) z

(* A qubit in the entangled part, brought in from its product state when it is not there. *)
let bit st (s : site) =
  match Hashtbl.find_opt st.pos s with
  | Some b -> b
  | None ->
      let b =
        match st.free with
        | b :: r ->
            st.free <- r;
            b
        | [] -> failwith "statevector: out of bits"
      in
      let a0, a1 = Option.value (Hashtbl.find_opt st.product s) ~default:(C.one, C.zero) in
      Hashtbl.remove st.product s;
      let next = Hashtbl.create (Hashtbl.length st.amps * 2) in
      Hashtbl.iter
        (fun k a ->
          if C.norm2 (C.mul a a0) > 1e-24 then Hashtbl.replace next k (C.mul a a0);
          if C.norm2 (C.mul a a1) > 1e-24 then Hashtbl.replace next (k lor (1 lsl b)) (C.mul a a1))
        st.amps;
      st.amps <- next;
      Hashtbl.replace st.pos s b;
      b

let pauli_on_basis k key b =
  match k with
  | X -> (key lxor (1 lsl b), C.one)
  | Z -> (key, if key land (1 lsl b) <> 0 then re (-1.) else C.one)
  | Y -> (key lxor (1 lsl b), if key land (1 lsl b) <> 0 then { C.re = 0.; im = -1. } else C.i)

let apply_pauli st (factors : (site * pkind) list) =
  let on_product, entangled = List.partition (fun (s, _) -> not (Hashtbl.mem st.pos s)) factors in
  List.iter
    (fun (s, k) ->
      let a0, a1 = Option.value (Hashtbl.find_opt st.product s) ~default:(C.one, C.zero) in
      Hashtbl.replace st.product s
        (match k with
        | X -> (a1, a0)
        | Z -> (a0, C.neg a1)
        | Y -> (C.mul { C.re = 0.; im = -1. } a1, C.mul C.i a0)))
    on_product;
  if entangled <> [] then begin
    let bits = List.map (fun (s, k) -> (k, Hashtbl.find st.pos s)) entangled in
    let next = Hashtbl.create (Hashtbl.length st.amps) in
    Hashtbl.iter
      (fun key a ->
        let key', phase =
          List.fold_left
            (fun (k0, p) (k, b) ->
              let k1, q = pauli_on_basis k k0 b in
              (k1, C.mul p q))
            (key, C.one) bits
        in
        Hashtbl.replace next key' (C.mul a phase))
      st.amps;
    st.amps <- next
  end

(* Measure a Pauli product: the outcome is random by its probability.  [forced] fixes it, for a test. *)
let measure ?forced st (factors : (site * pkind) list) =
  st.measurements <- st.measurements + 1;
  let bits = List.map (fun (s, k) -> (k, bit st s)) factors in
  let image = Hashtbl.create (Hashtbl.length st.amps) in
  Hashtbl.iter
    (fun key a ->
      let key', phase =
        List.fold_left
          (fun (k0, p) (k, b) ->
            let k1, q = pauli_on_basis k k0 b in
            (k1, C.mul p q))
          (key, C.one) bits
      in
      Hashtbl.replace image key' (C.mul a phase))
    st.amps;
  let project sign =
    let out = Hashtbl.create (Hashtbl.length st.amps) in
    let add k z =
      let cur = Option.value (Hashtbl.find_opt out k) ~default:C.zero in
      Hashtbl.replace out k (C.add cur z)
    in
    Hashtbl.iter (fun k a -> add k (scale 0.5 a)) st.amps;
    Hashtbl.iter (fun k a -> add k (scale (0.5 *. sign) a)) image;
    Hashtbl.filter_map_inplace (fun _ z -> if C.norm2 z < 1e-24 then None else Some z) out;
    out
  in
  let norm t = Hashtbl.fold (fun _ z m -> m +. C.norm2 z) t 0. in
  let plus = project 1. in
  let total = norm st.amps in
  let p0 = norm plus /. total in
  let r =
    match forced with
    | Some f ->
        st.forced <- (st.forced *. if f then 1. -. p0 else p0);
        f
    | None ->
        if p0 > 1. -. 1e-9 then false else if p0 < 1e-9 then true else Random.State.float st.rng 1. >= p0
  in
  let chosen = if r then project (-1.) else plus in
  let n = sqrt (norm chosen) in
  if n < 1e-9 then failwith "statevector: forced an impossible outcome";
  Hashtbl.filter_map_inplace (fun _ z -> Some (scale (1. /. n) z)) chosen;
  st.amps <- chosen;
  (* a single-qubit read leaves a product *)
  (match factors with
  | [ (s, k) ] ->
      let b = Hashtbl.find st.pos s in
      let sign = if r then -1. else 1. in
      let v = sqrt 0.5 in
      let a0, a1 =
        match k with
        | Z -> if r then (C.zero, C.one) else (C.one, C.zero)
        | X -> (re v, re (sign *. v))
        | Y -> (re v, { C.re = 0.; im = sign *. v })
      in
      let next = Hashtbl.create (Hashtbl.length st.amps) in
      let use_one = C.norm2 a0 < 1e-12 in
      Hashtbl.iter
        (fun key z ->
          let has = key land (1 lsl b) <> 0 in
          if has = use_one then
            Hashtbl.replace next (key land lnot (1 lsl b)) (if use_one then C.div z a1 else C.div z a0))
        st.amps;
      st.amps <- next;
      Hashtbl.remove st.pos s;
      st.free <- b :: st.free;
      Hashtbl.replace st.product s (a0, a1)
  | _ -> ());
  r

(* The state of [sites] put in by amplitude: every basis value of them, on top of the current state. *)
let insert st (sites : site list) (amp : int -> C.t) =
  let bits =
    List.map
      (fun s ->
        if Hashtbl.mem st.pos s then failwith "statevector: prepared over a live qubit";
        Hashtbl.remove st.product s;
        let b =
          match st.free with
          | b :: r ->
              st.free <- r;
              b
          | [] -> failwith "statevector: out of bits"
        in
        Hashtbl.replace st.pos s b;
        b)
      sites
  in
  let n = List.length sites in
  let next = Hashtbl.create (Hashtbl.length st.amps lsl n) in
  Hashtbl.iter
    (fun key a ->
      for v = 0 to (1 lsl n) - 1 do
        let z = amp v in
        if C.norm2 z > 1e-24 then begin
          let k =
            List.fold_left
              (fun (k, i) b -> ((if v land (1 lsl i) <> 0 then k lor (1 lsl b) else k), i + 1))
              (key, 0) bits
            |> fst
          in
          Hashtbl.replace next k (C.mul a z)
        end
      done)
    st.amps;
  st.amps <- next

let prepare st species first =
  let anc i = (Anc, first + i) in
  match species with
  | YPlus ->
      if Hashtbl.mem st.pos (anc 0) then failwith "statevector: prepared over a live qubit";
      Hashtbl.replace st.product (anc 0) (re (sqrt 0.5), { C.re = 0.; im = sqrt 0.5 })
  | TState ->
      let w = Float.pi /. 4. in
      Hashtbl.replace st.product (anc 0) (re (sqrt 0.5), { C.re = cos w *. sqrt 0.5; im = sin w *. sqrt 0.5 })
  | CczState ->
      insert st [ anc 0; anc 1; anc 2 ] (fun v -> scale (sqrt (1. /. 8.)) (if v = 7 then re (-1.) else C.one))
  | AutoCczState ->
      st.autoccz <- st.autoccz + 1;
      (* x y z, then the pairs for (y,z), (x,z), (x,y): each CZ|++>, linked from its two state qubits *)
      insert st (List.init 9 anc) (fun v ->
          let b i = (v lsr i) land 1 in
          let x = b 0 and y = b 1 and z = b 2 in
          let pair p q u w = if p lxor u land (q lxor w) = 1 then -1. else 1. in
          let s =
            (if x land y land z = 1 then -1. else 1.)
            *. pair (b 3) (b 4) y z
            *. pair (b 5) (b 6) x z
            *. pair (b 7) (b 8) x y
          in
          re (s *. sqrt (1. /. 512.)))

(* [outcome] forces the outcome of the measurement that writes a record, where it returns one. *)
let run st (file : qppm_file) ?(tables = fun _ _ -> 0) ?(outcome = fun _ _ -> None)
    (values : (string * int) list) (body : ast) =
  let rec expr env = function
    | Lit n -> n
    | Var v -> ( try List.assoc v env with Not_found -> failwith ("statevector: unbound " ^ v))
    | Add (a, b) -> expr env a + expr env b
    | Sub (a, b) -> max 0 (expr env a - expr env b)
    | Mul (a, b) -> expr env a * expr env b
    | Div (a, b) ->
        let n = expr env a and d = expr env b in
        if d = 0 then 0 else n / d
    | Mod (a, b) ->
        let n = expr env a and d = expr env b in
        if d = 0 then n else n mod d
    | Pow (a, b) -> int_of_float (float_of_int (expr env a) ** float_of_int (expr env b))
    | Arr (name, i) -> tables name (expr env i)
    | IfLt (a, b, c, d) -> expr env (if expr env a < expr env b then c else d)
    | Sum (v, hi, b) ->
        let total = ref 0 in
        for k = 0 to expr env hi - 1 do
          total := !total + expr ((v, k) :: env) b
        done;
        !total
    | RecBand _ | TableMax _ -> failwith "statevector: not supported"
  in
  let pred env = function
    | PIsZero x -> expr env x = 0
    | PNonzero x -> expr env x <> 0
    | PTestBit (x, k) -> expr env x land (1 lsl expr env k) <> 0
  in
  let record (s : int) c = Option.value (Hashtbl.find_opt st.records (c, s)) ~default:false in
  let rec walk env offset = function
    | Nop -> ()
    | App (a, b) ->
        walk env offset a;
        walk env offset b
    | ForRange (v, lo, hi, b) | ForRangeH (v, lo, hi, b) ->
        for k = expr env lo to expr env hi - 1 do
          walk ((v, k) :: env) offset b
        done
    | ForRangeDown (v, hi, b) ->
        for k = expr env hi - 1 downto 0 do
          walk ((v, k) :: env) offset b
        done
    | Ite (p, a, b) -> walk env offset (if pred env p then a else b)
    | Cond (s, b) -> if record (expr env s.cidx) s.creg then walk env offset b
    | CondNot (s, b) -> if not (record (expr env s.cidx) s.creg) then walk env offset b
    | Embed (e, b) -> walk env (offset + expr env e) b
    | Call (name, args, map) ->
        let g =
          match find_gadget file name with Some g -> g | None -> failwith ("statevector: no gadget " ^ name)
        in
        let args = List.map (expr env) args in
        let shift = match map with MapId -> 0 | MapShift e -> expr env e in
        walk (List.combine g.gparams args @ values) (offset + shift) g.gbody
    | MeasP (fs, s) ->
        let factors =
          List.filter_map
            (fun (f : pfactor) ->
              let on = match f.sel with None -> true | Some c -> record (expr env c.cidx) c.creg in
              if not on then None
              else Some ((f.reg, (if f.reg = Q then offset else 0) + expr env f.qubit), f.kind))
            fs
        in
        if List.length fs > 1 then st.merges <- st.merges + 1;
        let slot = expr env s.cidx in
        Hashtbl.replace st.records (s.creg, slot) (measure ?forced:(outcome s.creg slot) st factors)
    | Meas (q, c) ->
        let slot = expr env c in
        Hashtbl.replace st.records (C, slot)
          (measure ?forced:(outcome C slot) st [ ((Q, offset + expr env q), Z) ])
    | ParityC (v, cnt, src, mask, dst) ->
        let total = ref false in
        for k = 0 to expr env cnt - 1 do
          let e = (v, k) :: env in
          if pred e mask && record (expr e src.cidx) src.creg then total := not !total
        done;
        Hashtbl.replace st.records (dst.creg, expr env dst.cidx) !total
    | PrepMagic (species, q) -> prepare st species (expr env q)
    | FrameP fs | FrameC fs ->
        apply_pauli st
          (List.filter_map
             (fun (f : pfactor) ->
               let on = match f.sel with None -> true | Some c -> record (expr env c.cidx) c.creg in
               if on then Some ((f.reg, (if f.reg = Q then offset else 0) + expr env f.qubit), f.kind)
               else None)
             fs)
    | PpmRot { pneg; paxis; pexp; _ } ->
        (* exp(-i phi P) = cos phi - i sin phi P, with phi = +-pi/2^e *)
        let phi = (if pneg then -1. else 1.) *. Float.pi /. (2. ** float_of_int (expr env pexp)) in
        let axis =
          List.map
            (fun (f : pfactor) -> ((f.reg, (if f.reg = Q then offset else 0) + expr env f.qubit), f.kind))
            paxis
        in
        List.iter (fun (s, _) -> ignore (bit st s)) axis;
        let before = st.amps in
        apply_pauli st axis;
        let next = Hashtbl.create (Hashtbl.length before * 2) in
        let add z k a =
          Hashtbl.replace next k (C.add (C.mul z a) (Option.value (Hashtbl.find_opt next k) ~default:C.zero))
        in
        Hashtbl.iter (add (re (cos phi))) before;
        Hashtbl.iter (add { C.re = 0.; im = -.sin phi }) st.amps;
        Hashtbl.filter_map_inplace (fun _ z -> if C.norm2 z < 1e-24 then None else Some z) next;
        st.amps <- next
    | Gate _ | Rot _ -> failwith "statevector: gate leaf not supported"
  in
  walk values 0 body

(* Random product amplitudes on [sites], so a run checks every basis value and their relative phases. *)
let seed_inputs st (sites : site list) =
  List.iteri
    (fun i s ->
      let t = 0.31 +. (0.37 *. float_of_int (i + 1)) and p = 0.73 *. float_of_int (i + 2) in
      Hashtbl.replace st.product s (re (cos t), C.polar (sin t) p))
    sites

(* The state on [data], with every other qubit checked to be a product and every other [Q] wire back at |0>.
   Normalised so its largest amplitude is real and positive. *)
let reduced st (data : site list) =
  List.iter (fun s -> ignore (bit st s)) data;
  let index = List.map (fun s -> Hashtbl.find st.pos s) data in
  let others = Hashtbl.fold (fun s b acc -> if List.mem s data then acc else (s, b) :: acc) st.pos [] in
  let out = Array.make (1 lsl List.length data) C.zero in
  Hashtbl.iter
    (fun key a ->
      List.iter
        (fun ((reg, q), b) ->
          if key land (1 lsl b) <> 0 then
            failwith
              (Printf.sprintf "statevector: %s[%d] is left at |1> or entangled"
                 (if reg = Q then "q" else "anc")
                 q))
        others;
      let v =
        List.fold_left
          (fun (v, i) b -> ((if key land (1 lsl b) <> 0 then v lor (1 lsl i) else v), i + 1))
          (0, 0) index
        |> fst
      in
      out.(v) <- C.add out.(v) a)
    st.amps;
  Hashtbl.iter
    (fun (reg, q) (a0, a1) ->
      if reg = Q && (C.norm2 a1 > 1e-9 || C.norm2 a0 < 1. -. 1e-9) && not (List.mem (reg, q) data) then
        failwith (Printf.sprintf "statevector: q[%d] is released but not at |0>" q))
    st.product;
  (* the first amplitude of largest magnitude, within rounding: a tie (a Y eigenstate's |0> and i|1>) must pick the
     same entry in two states equal up to global phase, or they compare unequal *)
  let top = Array.fold_left (fun m z -> max m (C.norm2 z)) 0. out in
  let big = match Array.find_opt (fun z -> C.norm2 z > top -. 1e-9) out with Some z -> z | None -> C.one in
  let phase = C.div (C.conj big) (re (C.norm big)) in
  Array.map (C.mul phase) out

let close a b = Array.length a = Array.length b && Array.for_all2 (fun x y -> C.norm2 (C.sub x y) < 1e-14) a b
