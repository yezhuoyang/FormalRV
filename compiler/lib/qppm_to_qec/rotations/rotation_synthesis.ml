(* Rotation synthesis — the certified words as data (`--opt synth-rotations`).

   A `ppmrot` is an opaque synthesis request, and no VM can cost it: `ppm_rotate` is
   IMPLEMENTATION_REQUIRED.  Its meaning is the block the certified policy `ctPolicy`
   (FormalRV/Descent/Passes/CliffordT/CliffordTPolicy.lean) gives it:
   - an empty axis: nothing (a global phase);
   - depth e <= 3: the rotation itself (frame, pi/4 or pi/8 template);
   - 4 <= e <= 32: the kernel-checked Clifford+T word `cert e neg` ([Clifford_t_words]), each
     item a pi/2, pi/4 or pi/8 rotation about P, Q (the next Pauli on P's first wire) or
     Y = iQP (`itemAxis`);
   - e = 0 or e > 32: nothing.  The policy truncates there; the error is the source's `truncEps`.

   Design decisions (docs/design/DECLARED_TRIP_CLOCKS.md): no loop is peeled or
   unrolled by depth; the word keeps its exact item order at the system layer.  So requests keep
   their symbolic depth, this pass adds one item gadget per (axis shape, item code) - the ppmc
   template of that one rotation from site 0 and record 0, as `blockBody` lays each item - and
   the staged compiler lowers a request of depth e to a call of the word walk for its sign and shape: a step loop
   over the word's positions whose body dispatches (`case`) on the item code, reading listing
   tables built from these words and the items' compiled spans. *)

open Gexpr
open Qppm_ast

exception Unsupported of string

let unsupported fmt = Printf.ksprintf (fun s -> raise (Unsupported s)) fmt

(** The policy's last synthesized depth; deeper rotations are truncated. *)
let max_depth = 32

let fold = Prog.fold_e

let rec mentions v = function
  | Var x -> String.equal x v
  | Lit _ -> false
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Pow (a, b) | Div (a, b) | Mod (a, b) ->
      mentions v a || mentions v b
  | Arr (_, a) | TableMax (_, a) -> mentions v a
  | IfLt (a, b, c, d) -> mentions v a || mentions v b || mentions v c || mentions v d
  | RecBand (a, b, c) -> mentions v a || mentions v b || mentions v c
  | Sum (w, bd, b) -> mentions v bd || ((not (String.equal w v)) && mentions v b)

(* The certified blocks. *)

let next_kind = function Z -> X | X -> Y | Y -> Z
let third_kind = function Z -> Y | X -> Z | Y -> X

(** `itemRot`: code 8*ax + 2*k + neg about P = f :: rest. *)
let item_rot (f : pfactor) (rest : pfactor list) (code : int) : rot_sym =
  let axis =
    match code / 8 with
    | 0 -> f :: rest
    | 1 -> [ { f with kind = next_kind f.kind } ]
    | _ -> { f with kind = third_kind f.kind } :: rest
  in
  { rneg = code mod 2 = 1; rexp = Lit (code mod 8 / 2); raxis = axis }

(** The rotations of the block `ctPolicy` gives a request of literal depth [e]. *)
let block_rots (e : int) (neg : bool) (axis : pfactor list) : rot_sym list =
  match axis with
  | [] -> []
  | f :: rest -> (
      if e <= 3 then [ { rneg = neg; rexp = Lit e; raxis = axis } ]
      else
        match Clifford_t_words.cert e neg with
        | Some codes -> List.map (item_rot f rest) (Array.to_list codes)
        | None -> [])

(* The words, as listing tables read them. *)

(** The item codes of the word `ctPolicy` gives a rotation by [+-pi/2^e], in order: depth 0, depth >
    [max_depth] and an unsynthesized depth give none (the policy truncates); depths 1-3 are the rotation
    itself (code 2e + neg about the axis); 4-32 the certified word. *)
let word (e : int) (neg : bool) : int array =
  if e <= 0 || e > max_depth then [||]
  else if e <= 3 then [| ((2 * e) + if neg then 1 else 0) |]
  else Option.value ~default:[||] (Clifford_t_words.cert e neg)

(* The |T> states the word of depth [e] requests: its pi/8 items, code mod 8 in {6,7}. *)
let t_items (e : int) (neg : bool) : int =
  Array.fold_left (fun n c -> if c mod 8 / 2 = 3 then n + 1 else n) 0 (word e neg)

(** The last depth that the tables have an entry for. *)
let last_depth = 2 * max_depth

(** The tables a `.qppm` reads for a synthesized rotation, as the certified words fill them, by depth: its |T>
    states, its ancillas and its record bits. An item holds 8 bits when it consumes a |T> state, 3 when it is
    a quarter turn and none when it moves the frame. *)
let tables () : (string * int array) list =
  let by_depth g = Array.init (last_depth + 1) g in
  let bits code = match code mod 8 / 2 with 3 -> 8 | 2 -> 3 | _ -> 0 in
  [
    ("tSynth", by_depth (fun e -> t_items e false));
    ( "synthAnc",
      by_depth (fun e -> if List.exists (fun c -> bits c > 0) (Array.to_list (word e false)) then 1 else 0) );
    ("synthBits", by_depth (fun e -> Array.fold_left (fun n c -> n + bits c) 0 (word e false)));
  ]

(** A point's declared `tSynth` against the words a listing walks (QEC_TO_SYS_PASSES.md F83): a rotation of
    depth [e] walks [word e] whatever `tSynth[e]` declares, so every entry must be its word's |T> states (both
    signs hold the same; past [max_depth] the word is empty). [None], or the first depth that differs with its
    declared and its word's count. *)
let declared_t_mismatch (declared : int array) : (int * int * int) option =
  let rec go e =
    if e >= Array.length declared then None
    else
      let w = t_items e false in
      if t_items e true <> w then unsupported "the two words of depth %d hold different pi/8 items" e;
      if declared.(e) <> w then Some (e, declared.(e), w) else go (e + 1)
  in
  go 0

(** Every code a word of this sign can hold. *)
let codes (neg : bool) : int list =
  List.sort_uniq compare
    (List.concat_map (fun e -> Array.to_list (word e neg)) (List.init max_depth (fun e -> e + 1)))

let kind_letter = function X -> "X" | Y -> "Y" | Z -> "Z"
let shape (kinds : pkind list) : string = String.concat "" (List.map kind_letter kinds)

(** The item gadget of one code about an axis of this shape; its formals w0.. are the wires. *)
let item_name (shape : string) (code : int) : string = Printf.sprintf "synthItem%s%d" shape code

(** The system gadget (built by the staged compiler) that walks the word of this sign and shape in order. *)
let rotation_name (neg : bool) (shape : string) : string =
  Printf.sprintf "synthRot%s%s" (if neg then "n" else "p") shape

(** Under a multi-code layout (`Clone_by_family.synth_items`): the copy of an item for family [fam], whose
    wire formals are family-local (wire w of [fam] is its block w / k, logical w mod k), and the word walk
    that calls those copies. *)
let family_item_name (shape : string) (code : int) (fam : string) : string = item_name shape code ^ "__" ^ fam

let family_rotation_name (neg : bool) (shape : string) (fam : string) : string =
  rotation_name neg shape ^ "__" ^ fam

let item_gadget (kinds : pkind list) (code : int) : gadget =
  let formals = List.mapi (fun j _ -> Printf.sprintf "w%d" j) kinds in
  let axis = List.map2 (fun kind w -> { qubit = Var w; kind; reg = Q; sel = None }) kinds formals in
  let body =
    match axis with
    | f :: rest ->
        let b, _, _ = Ppmc.rots_to_ppm_from (Lit 0) (Lit 0) [ item_rot f rest code ] in
        b
    | [] -> Nop
  in
  { gname = item_name (shape kinds) code; gparams = formals; gbody = body }

(* The pass. *)

(** Rotation synthesis is selected by `--opt synth-rotations` (Optional_passes). Requests keep their symbolic
    depth; this pass adds the item gadgets their words use, and the staged compiler lowers each request to a
    call of the word walk for its sign and axis shape (DECLARED_TRIP_CLOCKS.md §3). *)
let enabled () = !(Optional_passes.synth_rotations.cell)

type report = { mutable requests : int; mutable shapes : int; mutable items : int }

let rec requests (acc : (bool * pkind list) list) (p : ast) : (bool * pkind list) list =
  match p with
  | App (a, b) | Ite (_, a, b) -> requests (requests acc a) b
  | ForRange (_, _, _, b)
  | ForRangeH (_, _, _, b)
  | ForRangeDown (_, _, b)
  | Cond (_, b)
  | CondNot (_, b)
  | Embed (_, b) ->
      requests acc b
  | PpmRot r ->
      (match fold r.pexp with
      | Lit depth when depth > last_depth ->
          unsupported "a rotation by pi/2^%d is too fine: the finest is pi/2^%d" depth last_depth
      | _ -> ());
      List.iter
        (fun (f : pfactor) ->
          if f.reg <> Q then unsupported "a synthesized rotation about an ancilla factor has no private block";
          if f.sel <> None then
            unsupported "a synthesized rotation about a record-selected factor is not supported")
        r.paxis;
      (r.pneg, List.map (fun (f : pfactor) -> f.kind) r.paxis) :: acc
  | _ -> acc

(** The pass: the file carries every item gadget its requests' words use, first, so they are lowered before
    any caller. Requests are unchanged. *)
let apply (file : qppm_file) : qppm_file * report =
  let found =
    List.concat_map (fun g -> requests [] g.gbody) file.gadgets
    @ Option.fold ~none:[] ~some:(requests []) file.prog_body
  in
  let variants = List.sort_uniq compare (List.filter (fun (_, kinds) -> kinds <> []) found) in
  let taken = List.map (fun g -> g.gname) file.gadgets in
  let items =
    List.sort_uniq compare
      (List.concat_map (fun (neg, kinds) -> List.map (fun code -> (kinds, code)) (codes neg)) variants)
  in
  let gadgets =
    List.map
      (fun (kinds, code) ->
        let g = item_gadget kinds code in
        if List.mem g.gname taken then unsupported "the source already declares a gadget named `%s`" g.gname;
        g)
      items
  in
  let rep =
    {
      requests = List.length found;
      items = List.length gadgets;
      shapes = List.length (List.sort_uniq compare (List.map snd variants));
    }
  in
  ({ file with gadgets = gadgets @ file.gadgets }, rep)
