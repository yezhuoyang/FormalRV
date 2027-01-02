(* The built-in codes by name, and the lifted-product codes. *)

open Pauli_operator
open Code_block
open Surface_blocks

(* A non-surface code, so "general qLDPC" is demonstrated, not claimed.

   The seam construction is meant for a general qLDPC code, not just the surface
   code.  It reads only the stabiliser list, the logical
   representatives and `n` — nothing geometric — so it should carry over.  A
   claim like that is worth exactly what tests it, so here is a code with a
   different length, a different check weight and a different logical support. *)

(* The [[7,1,3]] Steane code.  Not a surface patch: 7 data qubits (not a
    square), 6 checks of weight 4 (not a mix of 4 and 2), and logicals of weight
    3 supported on {0,1,2} rather than a lattice row. *)
let steane : block =
  (* The Hamming [7,4,3] parity checks.
     The plausible `{0,1,2,3} {1,2,4,5} {2,3,5,6}` is not a parity-check matrix
     of the Hamming code, and `Z[0]Z[1]Z[2]` overlaps `X[0]X[1]X[2]X[3]` in three
     qubits — odd, so they anticommute and the declared "logical" is not logical.
     Two checks catch it independently: `check_wf` reports `wf=BAD` (A6c: the
       logicals must commute with every stabiliser) and the seam's P1 reports the
       consequence.  Such a defect is in the code declaration, which is exactly the
       thing A6c exists to refuse — and the declaration is the
       user's responsibility rather than the compiler's to paper over.
     The real checks are the Hamming columns: {3,4,5,6} {1,2,5,6} {0,2,4,6}. *)
  let x = [ [ 3; 4; 5; 6 ]; [ 1; 2; 5; 6 ]; [ 0; 2; 4; 6 ] ] in
  {
    name = "Steane";
    n = 7;
    k = 1;
    d = 3;
    stabs = List.map (fun sup -> uniform PX sup) x @ List.map (fun sup -> uniform PZ sup) x;
    log_x = [ uniform PX [ 0; 1; 2 ] ];
    log_z = [ uniform PZ [ 0; 1; 2 ] ];
    phases = [];
    tgates = [];
  }

(** A rate-carrying block with k > 1 — the case the surface patch never exercises and where
    `logical_per_block` stops being 1. Deliberately small: the point is that the seam construction does not
    branch on the family, not that this particular code is useful. *)
let two_logical : block =
  let x1 = [ 0; 1; 2; 3 ] and x2 = [ 2; 3; 4; 5 ] in
  {
    name = "LP2";
    n = 6;
    k = 2;
    d = 2;
    stabs =
      [ uniform PX x1; uniform PX x2; uniform PZ x1; uniform PZ x2 ]
      (* **A symplectic basis.**

     `logX = X{0,1}, X{4,5}` and `logZ = Z{0,1}, Z{4,5}` is not one: every X/Z
       pair meets in two positions, so the symplectic matrix is `[[0,0],[0,0]]`
       where two independent qubits need `[[1,0],[0,1]]`.  Each logical X
       commutes with its own logical Z; and `X{0,1}·X{4,5} = {0,1,4,5}` is the
       product of the two X stabilisers, so the two representatives name one
       encoded qubit.  `check_wf` clause (5) checks the pairing.

     The basis below is the cheapest one that pairs.  Symplectic matrix
       `[[1,0],[0,1]]`; all four commute with all four checks; no representative
       and no product of them lies in the stabiliser group
       `{∅, {0,1,2,3}, {2,3,4,5}, {0,1,4,5}}`; minimum nontrivial weight is
       2, so `d = 2`.
     One of the four has to grow.  The only weight-2 elements of the normaliser
       are `{0,1}`, `{2,3}` and `{4,5}`, and they are all in one class — so no
       basis of this block holds both index-0 representatives at weight 2.  The Z
       side is the cheaper one to grow: `logical_support … PX 0` keeps weight 2,
       which is what the emitted `measure X[…] -> c[i*6, i*6+2)` bands are sized
       by. *);
    log_x = [ uniform PX [ 0; 1 ]; uniform PX [ 1; 2; 4 ] ];
    log_z = [ uniform PZ [ 0; 2; 4 ]; uniform PZ [ 0; 1 ] ];
    phases = [];
    tgates = [];
  }

(** The [[5,1,3]] code — the smallest perfect code, and not CSS. Its four generators `XZZXI` and cyclic shifts
    each carry both letters, so nothing about it can be expressed as an `Hx`/`Hz` pair. It is here as the
    built-in control that the general row representation, the symplectic `check_wf`, the general extraction
    schedule and the Lean readers all accept a non-CSS declaration — and that the CSS-only consumers (the CSS
    preparation, the transversal readout) refuse it by name rather than by silently reading one letter. *)
let five_qubit : block =
  {
    name = "FiveQubit";
    n = 5;
    k = 1;
    d = 3;
    stabs = List.map (fun word -> oper_of_word word) [ "XZZXI"; "IXZZX"; "XIXZZ"; "ZXIXZ" ];
    log_x = [ oper_of_word "XXXXX" ];
    log_z = [ oper_of_word "ZZZZZ" ];
    phases = [];
    tgates = [];
  }

(* The two Cain–Xu lifted-product codes.               [brief §3.2]

   `Code_lp` carries their check matrices and logical basis as data (see that
   module's header for where every number comes from and how it is cross-checked).
   Here they become `block`s: the checks are already data-qubit supports, and a
   logical is decoded from its hex bitset exactly as `FormalRV.QEC.bitsToVec`
   decodes it — bit `i` set means the operator acts on data qubit `i`.

   `d` is an upper bound (`[[4350,1224,≤20]]`, `[[1122,148,≤20]]`), so
     `Code.rounds` = 20 is derived from a bound, not from a measured distance.
     This is a chosen schedule parameter, not a proved distance lower bound or
     fault-tolerance guarantee for the emitted bare-ancilla extraction circuit. *)

(** Decode one hex bitset (low nibble last, as `Nat` literals print) into the ascending list of set bit
    positions. The whole logical basis is stored this way because a `[[4350,1224]]` basis is ~1.5 million set
    bits and the hex is the same bytes the Lean import carries. *)
let support_of_hex (h : string) : int list =
  let len = String.length h in
  let acc = ref [] in
  for i = len - 1 downto 0 do
    let nib =
      match h.[i] with
      | '0' .. '9' as c -> Char.code c - Char.code '0'
      | 'a' .. 'f' as c -> Char.code c - Char.code 'a' + 10
      | 'A' .. 'F' as c -> Char.code c - Char.code 'A' + 10
      | c -> failwith (Printf.sprintf "code_lp: `%c` is not a hex digit" c)
    in
    let base = (len - 1 - i) * 4 in
    for b = 3 downto 0 do
      if nib land (1 lsl b) <> 0 then acc := (base + b) :: !acc
    done
  done;
  !acc

let lp_block ~(name : string) ~(n : int) ~(k : int) ~(d : int) ~(hx : int list list) ~(hz : int list list)
    ~(lx : string array) ~(lz : string array) : block =
  {
    name;
    n;
    k;
    d;
    stabs = List.map (fun sup -> uniform PX sup) hx @ List.map (fun sup -> uniform PZ sup) hz;
    log_x = Array.to_list (Array.map (fun h -> uniform PX (support_of_hex h)) lx);
    log_z = Array.to_list (Array.map (fun h -> uniform PZ (support_of_hex h)) lz);
    phases = [];
    tgates = [];
  }

(** Cain–Xu's memory code, LP(A, A†) at ℓ = 75 on the 3×7 seed — `[[4350,1224,≤20]]`. Built lazily. The block
    materialises 1224 logical supports averaging ~560 data qubits each; paying for that when the compile
    targets the surface code would be a megabyte of allocation per run for nothing. *)
let lp20 : block Lazy.t =
  lazy
    (lp_block ~name:"LP20" ~n:4350 ~k:1224 ~d:20 ~hx:Code_lp.lp20_hx ~hz:Code_lp.lp20_hz
       ~lx:Code_lp.lp20_lx_hex ~lz:Code_lp.lp20_lz_hex)

(** Cain–Xu's processor code, LP(A, A†) at ℓ = 33 on the 3×5 seed — `[[1122,148,≤20]]`. *)
let lpproc : block Lazy.t =
  lazy
    (lp_block ~name:"LPProc" ~n:1122 ~k:148 ~d:20 ~hx:Code_lp.lpproc_hx ~hz:Code_lp.lpproc_hz
       ~lx:Code_lp.lpproc_lx_hex ~lz:Code_lp.lpproc_lz_hex)

(* The code registry.

   The compiler knows the code before it compiles.

   A command-line flag is the wrong place for the code.  A program is
     compiled against a code - every round count, every check weight, every logical
     support and every ancilla footprint is a function of it - so which code a source
     targets is a property of the source, not of the invocation.  With a flag, two runs
     of the same file produce two different programs and neither artifact
     records which.

   The registry is the extension point.  A name resolves to a builder; the defaults
     are the surface code and the LP code, plus Steane.  A
     user-defined code becomes one more entry - and, when the `.qppm` learns to carry
     a full `codes:` block the way the `.qec` already does, one more source of
     builders with no change to anything downstream. *)

type builder = { bname : string; bmake : int -> block; bparam : bool }

let registry : builder list =
  [
    { bname = "surface"; bmake = selected_surface; bparam = true };
    { bname = "steane"; bmake = (fun _ -> steane); bparam = false };
    { bname = "lp2"; bmake = (fun _ -> two_logical); bparam = false }
    (* The paper's own two codes, not a toy standing in for them.  `lp2` above is
       the k>1 FIXTURE (six qubits); these are the [[4350,1224,≤20]] memory block and
       the [[1122,148,≤20]] processing block Cain–Xu 2026 actually specifies. *);
    { bname = "lp20"; bmake = (fun _ -> Lazy.force lp20); bparam = false };
    { bname = "lpproc"; bmake = (fun _ -> Lazy.force lpproc); bparam = false };
    { bname = "fivequbit"; bmake = (fun _ -> five_qubit); bparam = false };
  ]

let registry_names () : string = String.concat " | " (List.map (fun b -> b.bname) registry)

(** Resolve a declared code name. Never a silent default: an unknown name is an error naming what is
    available, because compiling against the wrong code is a program that is wrong in every derived number and
    looks perfectly well-formed. *)
let of_name (nm : string) (d : int) : block =
  let key = String.lowercase_ascii (String.trim nm) in
  let key = if key = "lp" then "lp2" else key in
  match List.find_opt (fun b -> b.bname = key) registry with
  | Some b -> b.bmake d
  | None -> failwith (Printf.sprintf "unknown code `%s` — the registry holds: %s" nm (registry_names ()))

(** Resolve the code a source selects. A `codes:` block written in the `.qppm` is the user's own declaration
    and wins over the registry: the same text the `.qec` prints, parsed by the same grammar (`oper_parse`).
    The selection's `d=` must agree with the declared triple — a distance is not a parameter of a written
    code. An unknown name is an error naming what is available; nothing defaults silently. *)
let resolve ?(declared : block list = []) (nm : string) (d : int) : block =
  let key = String.lowercase_ascii (String.trim nm) in
  match List.find_opt (fun b -> String.lowercase_ascii b.name = key) declared with
  | Some b ->
      if b.d <> d then
        failwith
          (Printf.sprintf "code `%s` is declared as [[%d,%d,%d]] but selected with d=%d" b.name b.n b.k b.d d);
      b
  | None -> of_name nm d

(* Planar geometry read from a declaration (faces of tiles, logical directions). *)

(* Are [checks], on a block of [n] data qubits, faces of w x w planar patches
   tiling the block?  Read from the declared `[[n,k,d]]` and `stab` rows only:
     - w * w divides n: tile t holds the block's data qubits t * w^2 .. (t + 1) * w^2 - 1 on its
       own w x w grid, offset r * w + c at row r, column c (the index convention of
       [rotated_surface], per tile);
     - every check's support is exactly the data qubits of one face (a, b), 0 <= a, b <= w, of
       one tile's grid: the grid points (r, c) with r in {a - 1, a} and c in {b - 1, b} (a face
       on the border keeps the points inside the grid), each qubit at most once;
     - no two checks have the same face of the same tile, so each check's measure qubit has a
       face of its own, at distance one from every data qubit it couples to.
   `local-rounds` (Expand_checks.local_round), hook-safe ladders and lattice surgery read it.  Such a
   round's two-qubit gates are each between a measure qubit and a data qubit of its own
   face (C2 holds every gate of a round helper to its check's template): the native
   nearest-neighbour couplers of one patch, which by design are not routed.  A check
   over several tiles, a long-range check or two checks on one face is not one, and the rounds
   that measure it keep their routes.  No code is named: the test is the same function of the
   declaration for every code. *)
let faces_of_tiles ~(n : int) ~(w : int) (checks : oper list) : bool =
  checks <> [] && n >= 1 && w >= 1
  && n mod (w * w) = 0
  &&
  let area = w * w in
  let faces : (int list, unit) Hashtbl.t = Hashtbl.create (2 * (w + 1) * (w + 1)) in
  for a = 0 to w do
    for b = 0 to w do
      let pts =
        List.concat_map
          (fun r ->
            List.filter_map
              (fun col -> if r >= 0 && r < w && col >= 0 && col < w then Some ((r * w) + col) else None)
              [ b - 1; b ])
          [ a - 1; a ]
      in
      if pts <> [] then Hashtbl.replace faces (List.sort compare pts) ()
    done
  done;
  let used : (int * int list, unit) Hashtbl.t = Hashtbl.create 64 in
  List.for_all
    (fun (s : oper) ->
      let q = List.map fst s.sites in
      let supp = List.sort_uniq compare q in
      List.length supp = List.length q
      && supp <> []
      &&
      let t = List.hd supp / area in
      List.for_all (fun x -> x >= 0 && x < n && x / area = t) supp
      &&
      let local = List.map (fun x -> x - (t * area)) supp in
      Hashtbl.mem faces local
      && (not (Hashtbl.mem used (t, local)))
      &&
      (Hashtbl.replace used (t, local) ();
       true))
    checks

(* a width w >= 2 whose tiles the checks are faces of (one planar patch first) *)
let face_width (n : int) (checks : oper list) : int option =
  let planar = int_of_float (Float.round (sqrt (float_of_int n))) in
  if planar >= 2 && planar * planar = n && faces_of_tiles ~n ~w:planar checks then Some planar
  else
    let rec go w =
      if w * w > n then None
      else if n mod (w * w) = 0 && faces_of_tiles ~n ~w checks then Some w
      else go (w + 1)
    in
    go 2

(* where the code's logicals of Pauli [p] run in its tiles of width [w] *)
let logical_direction (code : block) ~(w : int) (p : pauli) : [ `Row | `Col ] option =
  let area = w * w in
  let logicals = List.filter (fun o -> uniform_kind o = Some p) (if p = PX then code.log_x else code.log_z) in
  let dirs =
    List.concat_map
      (fun (l : oper) ->
        let tiles = Hashtbl.create 8 in
        List.iter
          (fun i ->
            Hashtbl.replace tiles (i / area)
              ((i mod area) :: Option.value ~default:[] (Hashtbl.find_opt tiles (i / area))))
          (support l);
        Hashtbl.fold
          (fun _ pts acc ->
            if List.length pts < 2 then acc
            else
              let one f = List.length (List.sort_uniq compare (List.map f pts)) = 1 in
              (if one (fun x -> x / w) then `Row else if one (fun x -> x mod w) then `Col else `Mixed) :: acc)
          tiles [])
      logicals
  in
  match List.sort_uniq compare dirs with [ `Row ] -> Some `Row | [ `Col ] -> Some `Col | _ -> None
