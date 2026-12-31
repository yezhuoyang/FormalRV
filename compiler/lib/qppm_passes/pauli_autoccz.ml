(* `pauli-autoccz` (.qppm -> .qppm, optional): seven pi/8 rotations that are a CCZ on three commuting Pauli axes
   become one |AutoCCZ> consumption on those axes (`Ppmc.auto_ccz_axes`).

   PSSPC writes each Toffoli as seven calls of rotation helpers (`psspcExternalT<k>`), its Clifford frame commuted
   away, so the axes are products such as Z_a Z_c, X_a X_b X_c, Y_a X_b Y_c.  For commuting A, B, C with eigenbits
   x, y, z, CCZ = (-1)^(xyz) is, up to a phase, the product of exp(i pi/8 c P) with c = -1 on A, B, C, +1 on
   AB, AC, BC and -1 on ABC.  A window whose seven signed axes are those of some generators (of either sign, and
   of either overall sign, since CCZ is its own inverse) is that CCZ, and no fix-up touches the data: three
   measured products and readouts, not seven merges and seven |T> (B22 F10, F11, and any PSSPC source).

   The helper's rotation is read off its shape: `when m[2]` or `when !m[2]` around the |Y+> correction gives its
   direction.  A helper of any other shape stops the window.  Test: compiler/test/qppm_passes/pauli_autoccz_tests.ml, on a state
   vector, window by window. *)
open Qppm_ast
open Gexpr

let enabled () = !(Optional_passes.pauli_autoccz.cell)
let rec list_of = function App (a, b) -> list_of a @ list_of b | Nop -> [] | x -> [ x ]

(* A rotation helper: its axis on its formals, and its direction. *)
type helper = { formals : string list; axis : pfactor list; sign : int }

let lit_of = function Lit n -> Some n | _ -> None

let helper_of (g : gadget) : helper option =
  let anc0 (f : pfactor) k = f.reg = Anc && f.kind = k && lit_of f.qubit = Some 0 in
  match list_of g.gbody with
  | [
   PrepMagic (YPlus, _);
   PrepMagic (YPlus, _);
   MeasP _;
   MeasP _;
   Cond _;
   Cond _;
   FrameP _;
   MeasP (fs, { creg = M; cidx = Lit 2 });
   PrepMagic (TState, _);
   MeasP _;
   MeasP _;
   Cond _;
   Cond ({ cidx = Lit 3; _ }, _);
   direction;
   MeasP ([ x0 ], _);
   Cond (_, FrameP tail);
  ] -> (
      match List.rev fs with
      | za :: rev_axis when anc0 za Z && anc0 x0 X ->
          let axis = List.rev rev_axis in
          if List.for_all (fun (f : pfactor) -> f.reg = Q && f.sel = None) axis && tail = axis then
            match direction with
            | Cond ({ cidx = Lit 2; _ }, _) -> Some { formals = g.gparams; axis; sign = 1 }
            | CondNot ({ cidx = Lit 2; _ }, _) -> Some { formals = g.gparams; axis; sign = -1 }
            | _ -> None
          else None
      | _ -> None)
  | _ -> None

(* Pauli products on the window's wires, i^e X^x Z^z *)

type pauli = { x : int; z : int; e : int }

let popcount =
  let rec go n = if n = 0 then 0 else (n land 1) + go (n lsr 1) in
  go

let of_factors (wire : gexpr -> int) (fs : pfactor list) : pauli =
  List.fold_left
    (fun p (f : pfactor) ->
      let b = 1 lsl wire f.qubit in
      match f.kind with
      | X -> { p with x = p.x lxor b }
      | Z -> { p with z = p.z lxor b }
      | Y -> { x = p.x lxor b; z = p.z lxor b; e = p.e + 1 })
    { x = 0; z = 0; e = 0 } fs

let mul a b = { x = a.x lxor b.x; z = a.z lxor b.z; e = (a.e + b.e + (2 * popcount (a.z land b.x))) land 3 }

(* The sign of a Hermitian product against the one that has only X, Y, Z factors. *)
let sign_of p = match (p.e - popcount (p.x land p.z)) land 3 with 0 -> Some 1 | 2 -> Some (-1) | _ -> None
let commute a b = (popcount (a.x land b.z) + popcount (a.z land b.x)) land 1 = 0

(* Signed axes (the sign in front of its X/Y/Z form) and three of them that generate the seven as a CCZ:
   the generators' indices, and which of them is measured with the opposite sign. *)
let ccz_of (rots : (pauli * int) list) : (int * int * int * (bool * bool * bool)) option =
  let n = List.length rots in
  let p i = fst (List.nth rots i) and s i = snd (List.nth rots i) in
  let find target =
    List.find_map
      (fun k -> if (p k).x = target.x && (p k).z = target.z then Some k else None)
      (List.init n Fun.id)
  in
  (* Weight of a choice, to prefer small products. *)
  let weight i = popcount ((p i).x lor (p i).z) in
  let candidates = ref [] in
  for a = 0 to n - 1 do
    for b = a + 1 to n - 1 do
      for c = b + 1 to n - 1 do
        if commute (p a) (p b) && commute (p a) (p c) && commute (p b) (p c) then
          List.iter
            (fun (na, nb, nc) ->
              let g i neg =
                (* the generator with its sign: exp's coefficient on the product is sign * ... *)
                let q = p i in
                { q with e = (q.e + if neg then 2 else 0) land 3 }
              in
              let ga = g a na and gb = g b nb and gc = g c nc in
              let want =
                [
                  (ga, -1);
                  (gb, -1);
                  (gc, -1);
                  (mul ga gb, 1);
                  (mul ga gc, 1);
                  (mul gb gc, 1);
                  (mul (mul ga gb) gc, -1);
                ]
              in
              (* The coefficient of the rotation about k's X/Y/Z form the CCZ asks for. *)
              let matches overall =
                let seen =
                  List.map
                    (fun (t, c) ->
                      match (find t, sign_of t) with
                      | Some k, Some st -> Some (k, c * st * overall)
                      | _ -> None)
                    want
                in
                List.for_all (fun x -> x <> None) seen
                && List.sort_uniq compare (List.map (fun x -> fst (Option.get x)) seen) = List.init n Fun.id
                && List.for_all
                     (fun x ->
                       let k, c = Option.get x in
                       s k = c)
                     seen
              in
              if matches 1 || matches (-1) then
                candidates := (weight a + weight b + weight c, (a, b, c, (na, nb, nc))) :: !candidates)
            [
              (false, false, false);
              (false, false, true);
              (false, true, false);
              (false, true, true);
              (true, false, false);
              (true, false, true);
              (true, true, false);
              (true, true, true);
            ]
      done
    done
  done;
  match List.sort compare !candidates with (_, best) :: _ -> Some best | [] -> None

(* The rewrite *)

type made = { name : string; params : string list; body : ast }

let rewrite_file (f : qppm_file) : qppm_file * int =
  let helpers = List.filter_map (fun g -> Option.map (fun h -> (g.gname, h)) (helper_of g)) f.gadgets in
  let made = ref [] and count = ref 0 in
  let same a b = Cnot_conj.same a b in
  (* The window's axes, on its distinct argument wires. *)
  let window (calls : (helper * gexpr list) list) =
    let wires = ref [] in
    let wire e =
      match List.find_index (same e) !wires with
      | Some k -> k
      | None ->
          wires := !wires @ [ e ];
          List.length !wires - 1
    in
    let rots =
      List.map
        (fun (h, args) ->
          let env = List.combine h.formals args in
          let at (f : pfactor) =
            match f.qubit with
            | Var v -> (
                match List.assoc_opt v env with
                | Some a -> { f with qubit = a }
                | None -> Cnot_conj.skip "a helper's axis names something else")
            | _ -> Cnot_conj.skip "a helper's axis is not on its formals"
          in
          let axis = List.map at h.axis in
          (axis, h.sign))
        calls
    in
    let paulis = List.map (fun (axis, sign) -> (of_factors wire axis, sign)) rots in
    if List.length !wires > 3 then None
    else Option.map (fun (a, b, c, neg) -> (rots, a, b, c, neg, !wires)) (ccz_of paulis)
  in
  let helper_body (rots, a, b, c, neg, wires) =
    let formals = List.mapi (fun k _ -> Printf.sprintf "pauliWire%d" k) wires in
    let pair = List.combine wires formals in
    let axis i =
      List.map
        (fun (x : pfactor) -> { x with qubit = Var (snd (List.find (fun (e, _) -> same e x.qubit) pair)) })
        (fst (List.nth rots i))
    in
    (formals, Ppmc.auto_ccz_axes ~neg (Lit 0) (Lit 0) (axis a) (axis b) (axis c))
  in
  let rec walk (p : ast) : ast = seq_all (block (list_of p))
  and block items =
    match take_window items with
    | Some (w, rest) -> (
        match try window w with Cnot_conj.Skip _ -> None with
        | Some ((_, _, _, _, _, wires) as found) ->
            let formals, body = helper_body found in
            let name =
              match List.find_opt (fun m -> m.body = body && m.params = formals) !made with
              | Some m -> m.name
              | None ->
                  let name = Printf.sprintf "pauliAutoCcz%d" (List.length !made) in
                  made := !made @ [ { name; params = formals; body } ];
                  name
            in
            incr count;
            Call (name, wires, MapId) :: block rest
        | None -> ( match items with x :: r -> inner x :: block r | [] -> []))
    | None -> ( match items with [] -> [] | x :: rest -> inner x :: block rest)
  and take_window items =
    let rec go k l acc =
      if k = 0 then Some (List.rev acc, l)
      else
        match l with
        | Call (g, args, MapId) :: r -> (
            match List.assoc_opt g helpers with
            | Some h when List.length h.formals = List.length args -> go (k - 1) r ((h, args) :: acc)
            | _ -> None)
        | _ -> None
    in
    go 7 items []
  and inner = function
    | ForRange (v, a, b, p) -> ForRange (v, a, b, walk p)
    | ForRangeH (v, a, b, p) -> ForRangeH (v, a, b, walk p)
    | ForRangeDown (v, a, p) -> ForRangeDown (v, a, walk p)
    | Ite (g, a, b) -> Ite (g, walk a, walk b)
    | Cond (s, p) -> Cond (s, walk p)
    | CondNot (s, p) -> CondNot (s, walk p)
    | Embed (e, p) -> Embed (e, walk p)
    | x -> x
  in
  let gadgets = List.map (fun (g : gadget) -> { g with gbody = walk g.gbody }) f.gadgets in
  let prog_body = Option.map walk f.prog_body in
  let added = List.map (fun m -> { gname = m.name; gparams = m.params; gbody = m.body }) !made in
  ({ f with gadgets = gadgets @ added; prog_body }, !count)

let apply = rewrite_file
