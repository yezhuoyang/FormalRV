(* The surface codes: rotated patches of one logical qubit, and a patch of two. *)

open Pauli_operator
open Code_block

(* The rotated surface code — the default the corpus uses. *)

(** Rotated surface patch of odd distance [d]: d^2 data qubits, one logical, d^2 - 1 checks. Supplied as a
    constructor, not baked in: a user who declares a different family gets that family. *)
let rotated_surface (d : int) : block =
  (* An exact port of `FormalRV/QEC/Codes/Surface/RotatedSurface.lean`.

     It must be exact.  Another generator can have
       X-boundary checks {2,5},{3,6} and logX = the top row; Lean's has {1,2},{6,7}
       and logX = column 0.  Both are valid rotated surface codes — and that is
       precisely the danger: the compiler would be emitting circuits for
       one code while the Lean side verifies the lattice surgery of another, with
       every check green on both sides.

     ⇒ the Lean definition is the authority.  This is `faceSupp` / `faceActive` /
       `colourFaces` / `colourChecks` transcribed, so
       `Compile/SurgeryVerified.lean` verifies the surgery of the code this
       compiler actually uses.

     The convention (`ridx` to `rotatedSurface` in `FormalRV/QEC/Codes/Surface/RotatedSurface.lean`): data qubit (r,c) has index
     r*d + c.  A dual face (a,b), for a,b in [0,d], carries a stabiliser on its
     four corner data qubits clipped to the grid, provided the face is not a
     corner and survives the boundary trim: top/bottom face-edges keep only
     (a+b) even, left/right keep only (a+b) odd.  Colour: (a+b) even = X. *)
  let ridx r c = (r * d) + c in
  let face_supp a b =
    (if a >= 1 && b >= 1 then [ ridx (a - 1) (b - 1) ] else [])
    @ (if a >= 1 && b < d then [ ridx (a - 1) b ] else [])
    @ (if a < d && b >= 1 then [ ridx a (b - 1) ] else [])
    @ if a < d && b < d then [ ridx a b ] else []
  in
  let face_active a b =
    let on_tb = a = 0 || a = d in
    let on_lr = b = 0 || b = d in
    face_supp a b <> []
    && (not (on_tb && on_lr))
    && ((not on_tb) || (a + b) mod 2 = 0)
    && ((not on_lr) || (a + b) mod 2 = 1)
  in
  let colour_faces x_colour =
    List.concat
      (List.init (d + 1) (fun a ->
           List.filter_map
             (fun b -> if face_active a b && (a + b) mod 2 = 0 = x_colour then Some (a, b) else None)
             (List.init (d + 1) (fun b -> b))))
  in
  let colour_checks kind x_colour =
    List.map (fun (a, b) -> uniform kind (face_supp a b)) (colour_faces x_colour)
  in
  {
    name = "Surface";
    n = d * d;
    k = 1;
    d;
    stabs =
      colour_checks PX true @ colour_checks PZ false
      (* And the logicals are Lean's too (`logicalXSupp` to `logicalZ` in `FormalRV/QEC/Codes/Surface/RotatedLogical.lean`):
         logicalX = column 0, logicalZ = row 0.  The other way
         round would on its own make every merge measure the
         conjugate operator. *);
    log_x = [ uniform PX (List.init d (fun r -> ridx r 0)) ];
    log_z = [ uniform PZ (List.init d (fun c -> ridx 0 c)) ];
    phases = [];
    tgates = [];
  }

(** The largest distance whose checks are written out: the time grows with the square of their number, and
    distance 101 takes seconds. *)
let largest_distance = 201

(** The rotated surface code as a program selects it. *)
let selected_surface (d : int) : block =
  if d > largest_distance then
    failwith
      (Printf.sprintf "the code `surface` at distance %d is too large to compile: the largest distance is %d"
         d largest_distance);
  rotated_surface d

(** The rotated surface code's transversal H̄ (arXiv:2412.01391, Fig. 1): H on every data qubit, then the π/2
    patch rotation (r, c) -> (c, d-1-r) of this code's indexing (qubit (r, c) is r*d + c), which maps the X-
    and Z-type faces H exchanged back onto the declared ones and logical X (column 0) onto logical Z (row 0).
    A declaration like any other: `Sysc_transversal` certifies it. *)
let rotated_surface_h (d : int) : tgate =
  {
    tname = "H";
    tops = List.init (d * d) (fun q -> ("H", [ q ]));
    trelabel =
      Some
        (Array.init (d * d) (fun q ->
             let r = q / d and c = q mod d in
             (c * d) + (d - 1 - r)));
  }

(** A code with its built-in transversal gates attached (the rotated surface code's H̄), for `--opt
    transversal-gates`; any other code as it is. *)
let with_builtin_tgates (b : block) : block =
  if b.name = "Surface" && b.n = b.d * b.d && b.tgates = [] then { b with tgates = [ rotated_surface_h b.d ] }
  else b

(* Litinski, arXiv:1808.02892v3, Appendix A Figure 37: the six-boundary
   two-qubit patch, using the shown width 2d rather than the optional 2d-1.
   Coordinates grow right/down from the top-left data vertex. Bright faces
   are Z and dark faces X. This is a different geometry and orientation from
   the authority-bound [rotated_surface] constructor above.

   The chosen basis is X1 top-right, Z1 top-left, X2 bottom-right, Z2
   bottom-left. Left vertical X represents X1 X2, right vertical Z represents
   Z1 Z2. Thus the six labels follow the paper's order counterclockwise in
   these coordinates. [d] is the paper's distance parameter; [check_wf]
   validates the stabilizer algebra, not a minimum-distance computation. *)
let two_qubit_surface (d : int) : block =
  if d < 3 || d mod 2 = 0 then invalid_arg "two-qubit surface patch requires odd distance at least three";
  let width = Gexpr.checked_mul 2 d in
  let n = Gexpr.checked_mul width d in
  let at x y = (y * width) + x in
  let interiors =
    List.concat
      (List.init (d - 1) (fun y ->
           List.init (width - 1) (fun x ->
               uniform
                 (if (x + y) mod 2 = 0 then PZ else PX)
                 [ at x y; at (x + 1) y; at x (y + 1); at (x + 1) (y + 1) ])))
  in
  let pairs kind start dx dy =
    List.init
      ((d - 1) / 2)
      (fun i ->
        let x, y = start i in
        uniform kind [ at x y; at (x + dx) (y + dy) ])
  in
  let boundaries =
    pairs PX (fun i -> (2 * i, 0)) 1 0
    @ pairs PZ (fun i -> (d + (2 * i), 0)) 1 0
    @ pairs PX (fun i -> (1 + (2 * i), d - 1)) 1 0
    @ pairs PZ (fun i -> (d + 1 + (2 * i), d - 1)) 1 0
    @ pairs PZ (fun i -> (0, 1 + (2 * i))) 0 1
    @ pairs PX (fun i -> (width - 1, 2 * i)) 0 1
  in
  let xs, zs = List.partition (fun row -> uniform_kind row = Some PX) (interiors @ boundaries) in
  {
    name = "SurfaceTwoQubit";
    n;
    k = 2;
    d;
    stabs = xs @ zs;
    log_x =
      [
        uniform PX (List.init (d + 1) (fun x -> at (d - 1 + x) 0));
        uniform PX (List.init d (fun x -> at (d + x) (d - 1)));
      ];
    log_z =
      [ uniform PZ (List.init d (fun x -> at x 0)); uniform PZ (List.init (d + 1) (fun x -> at x (d - 1))) ];
    phases = [];
    tgates = [];
  }
