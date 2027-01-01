(* The state of a few wires as all of its amplitudes, and the run of an unrolled program on it. *)
open Prog_model
module C = Complex

type t = C.t array

let bit x q = (x lsr q) land 1

(** The amplitude of |1> on wire [i], after the one of |0>, for a product state with no symmetry. *)
let generic i =
  let angle = 0.31 +. (0.37 *. float_of_int (i + 1)) and phase = 0.73 *. float_of_int (i + 2) in
  ({ C.re = cos angle; im = 0. }, C.polar (sin angle) phase)

let product width : t =
  Array.init (1 lsl width) (fun x ->
      List.fold_left
        (fun a q ->
          let zero, one = generic q in
          C.mul a (if bit x q = 1 then one else zero))
        C.one (List.init width Fun.id))

let applies controls x = List.for_all (fun q -> bit x q = 1) controls
let flip controls q (s : t) = Array.mapi (fun x a -> if applies controls x then s.(x lxor (1 lsl q)) else a) s

let phase controls q z (s : t) =
  Array.mapi (fun x a -> if applies controls x && bit x q = 1 then C.mul z a else a) s

let hadamard controls q (s : t) =
  let half = { C.re = sqrt 0.5; im = 0. } in
  Array.mapi
    (fun x a ->
      if not (applies controls x) then a
      else
        let other = s.(x lxor (1 lsl q)) in
        C.mul half (if bit x q = 0 then C.add a other else C.sub other a))
    s

let unitary ~gate ~angle ~dagger ~controls ~wires s =
  match (gate, wires) with
  | X, [ q ] -> flip controls q s
  | CX, [ a; q ] -> flip (a :: controls) q s
  | CCX, [ a; b; q ] -> flip (a :: b :: controls) q s
  | Z, [ q ] -> phase controls q C.(neg one) s
  | CZ, [ a; q ] -> phase (a :: controls) q C.(neg one) s
  | H, [ q ] -> hadamard controls q s
  | Rz _, [ q ] ->
      let turn = Float.pi /. (2. ** float_of_int angle) in
      phase controls q (C.polar 1. (if dagger then turn else -.turn)) s
  | _ -> raise (Invalid "a gate with a wrong number of wires")

let norm2 (s : t) = Array.fold_left (fun n a -> n +. C.norm2 a) 0. s

(** The result of one run: its final state, the outcome in each slot, and the probability of these outcomes.
*)
type run = { state : t; outcomes : (int, bool) Hashtbl.t; probability : float }

let run rng width (steps : guarded list) : run =
  let outcomes = Hashtbl.create 16 in
  let outcome slot =
    match Hashtbl.find_opt outcomes slot with
    | Some b -> b
    | None -> raise (Invalid "a slot is read before it is written")
  in
  let odd slots = List.fold_left (fun p slot -> p <> outcome slot) false slots in
  let state, probability =
    List.fold_left
      (fun (s, probability) { guards; step } ->
        if not (List.for_all odd guards) then (s, probability)
        else
          match step with
          | Unitary { gate; angle; dagger; controls; wires } ->
              (unitary ~gate ~angle ~dagger ~controls ~wires s, probability)
          | Read { wire; slot } ->
              if Hashtbl.mem outcomes slot then raise (Invalid "a slot is written twice");
              let part b = Array.mapi (fun x a -> if bit x wire = 1 = b then a else C.zero) s in
              let ones = norm2 (part true) in
              let result = Random.State.float rng 1. < ones in
              let chance = if result then ones else 1. -. ones in
              let scale = { C.re = 1. /. sqrt chance; im = 0. } in
              Hashtbl.replace outcomes slot result;
              (Array.map (C.mul scale) (part result), probability *. chance))
      (product width, 1.)
      steps
  in
  { state; outcomes; probability }

(** How much the two unit vectors overlap: 1 where they are equal up to a global phase. *)
let overlap (a : t) (b : t) =
  C.norm (Array.fold_left C.add C.zero (Array.map2 (fun x y -> C.mul (C.conj x) y) a b))
