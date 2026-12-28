(* `cat-cells` (.qppm -> .qppm, optional): the Toffoli and Clifford templates of a `.qppm` compiled with
   the standard form, selected again in the forms a cat qubit's operations can run.

   The front end (docs/design/PROG_TO_QPPM_PASSES.md) writes a body as P6 (P5 (P4 (P3 source))).  The form
   the Lean pass chain verifies selects every Toffoli window as one |AutoCCZ> consumption (`AutoCcx`,
   `prepare_mapped_qppm --accx-open`), whose target couples through `X_t Z_anc`.  The cat form
   (`Pass_select.TofAndOpen`, `--and-open`; docs/design/CCZ_SELECTION_PASS.md 8.17) selects the same
   windows as the AND cell (`AndTel`) and keeps products of an X and a Z letter out of Hadamards and
   CNOTs (S-HX, S-CXCX, M-CxPCx).  This pass reaches the cat form from the standard form's `.qppm`, with
   the front end's own passes:

     1. Templates.  P6 is inverted.  Under the control skeleton (`Pass_ir`) every statement starts an
        instance of a template: a frame, a quarter rotation, a T injection, a synthesised rotation, a
        Toffoli through |AutoCCZ> or |CCZ>, a CCZ through |CCZ>.  An instance is recognised by
        regeneration: the operands, the ancilla site and the record base are read off its first
        statements, `Pass_alloc.instantiate` writes the candidate there, and the statements found must
        be the statements written.  Then the whole body must be `Pass_alloc.run` of the templates read:
        a body that is not the standard form's allocation of standard templates is refused by name.
        That includes a loop whose pitch the allocator bounds otherwise from the printed bounds than it
        did from the source's: the interval bound (`Prog.bound_over_e`) follows the spelling, and the
        canonical spelling can simplify a bound (Pinnacle.prog's `pnReverseStep`, where
        `2^(2 w3 - (2 w3)/2 - 1 - i)` prints as `2^(w3 - (i+1))`).
     2. Rotations.  P5 is inverted on each block: a frame is its Pauli, a quarter rotation or an
        injection its rotation, a Toffoli template the dictionary's Toffoli as P4 leaves it (the closed
        window `Q(Z_t) Q(X_t) Z_t ccz(a,b,t) Q(X_t) Q(Z_t)`; after an open window the standard form wrote
        `Q(-Z_t)`, which is read as the rotation it is), with the distinctness the Toffoli declares.
     3. M-CxPCx.  `Pass_merge.conjugate_cx` runs before the merge, and a `.qppm` holds merged
        rotations.  The rule is applied to what the merge leaves of its window: where the rotations are
        `merge (CX(c,t) P CX(c,t))`, for P a Z on the target or an X on the control, they become
        `conjugate_cx (CX(c,t) P CX(c,t))`.  Both are the product CX P CX (the merge and the rule are
        equalities), and both are computed by the front end's functions.  A Pauli the CNOT does not
        move leaves frames only, which stay as the merge wrote them.
     4. Selection and allocation.  `Pass_select.run` under `TofAndOpen`, then `Pass_alloc.run`.  A body
        whose templates do not change keeps its statements.

   The result on a body is the direct compile's (`--and-open`) wherever the standard merge and the cat
   form's merge leave the same rotations, and wherever what a `.qppm` does not print cannot change a match:
   the sign and exponent of a Pauli, a rotation by a multiple of 2 pi, a positive quarter rotation followed
   by its own Pauli, which prints as the negative one, and in the canonical spelling the source's spelling
   of a wire (S-HX compares the Hadamard's wire with the measured one as written).  Where the two differ
   the body is another selection of the same rotation product.  On the AliceBob program every body is the
   direct compile's (compiler/test/cat_cells.ml).

   Indices are read as they are printed.  A `.qppm` prints them as the allocator wrote them or through the
   verified normaliser (`Canon_emit`); the pass tries the first, then the second, and writes its bodies in
   the spelling it read.

   Premise, not checked: the AND cell is the window's Toffoli only on a target that is |0>
   (`Ppmc.and_tel`).  The pass has no Lean pass: `status` is printed with every output made with it.
   Tests: compiler/test/cat_cells.ml. *)
open Gexpr
open Qppm_ast
open Pass_select

exception Refused of string

let refuse fmt = Printf.ksprintf (fun s -> raise (Refused s)) fmt

let enabled () = !(Optional_passes.cat_cells.cell)

let status =
  "`cat-cells`: Toffoli and Clifford templates selected again in the cat form by a .qppm rewrite, no Lean \
   pass; its AND cell assumes each Toffoli's target is |0>, not checked; not verified end to end"

(* ── Statements and their text. ───────────────────────────────────────────── *)

let rec stmts (p : ast) : ast list =
  match p with Nop -> [] | App (a, b) -> stmts a @ stmts b | x -> [ x ]

let lines (p : ast) : string list =
  try Ppmc.render_body 2 p with Ppmc.Refuse why -> refuse "a statement the `.qppm` printer does not write: %s" why

let first_line (s : ast) : string =
  match lines s with l :: _ -> Prog.trim l | [] -> "an empty statement" | exception Refused why -> why

let rec split_at k l =
  if k = 0 then Some ([], l) else
  match l with
  | [] -> None
  | x :: t -> Option.map (fun (a, b) -> (x :: a, b)) (split_at (k - 1) t)

(* ── 1. Templates: P6 inverted. ───────────────────────────────────────────── *)

let plain (kind : pkind) (f : pfactor) : gexpr option =
  if f.kind = kind && f.reg = Q && f.sel = None then Some f.qubit else None

(* The data axis of a product whose last factor is Z on an ancilla site. *)
let coupled (axis : pfactor list) : pfactor list option =
  match List.rev axis with
  | { kind = Z; reg = Anc; sel = None; _ } :: (_ :: _ as front) -> Some (List.rev front)
  | _ -> None

(* The templates the statements at the head of [l] may start, with the site and the record base they are
   written at.  A negative rotation comes first: its instance is the positive one's and one statement. *)
let candidates (l : ast list) : (tmpl * gexpr * gexpr) list =
  let signed mk depth a m axis =
    match coupled axis with
    | Some ax -> List.map (fun neg -> (mk { rneg = neg; rexp = Lit depth; raxis = ax }, a, m.cidx)) [ true; false ]
    | None -> [] in
  match l with
  | FrameP ax :: _ -> [ (Frame ax, Lit 0, Lit 0) ]
  | PpmRot r :: _ -> [ (Synth { rneg = r.pneg; rexp = r.pexp; raxis = r.paxis }, Lit 0, Lit 0) ]
  | PrepMagic (YPlus, a) :: MeasP (axis, m) :: _ when m.creg = M -> signed (fun r -> Quarter r) 2 a m axis
  | PrepMagic (TState, a) :: MeasP (axis, m) :: _ when m.creg = M -> signed (fun r -> Inject r) 3 a m axis
  | PrepMagic (species, s) :: MeasP ([ fa; _ ], m) :: MeasP ([ fb; _ ], _) :: MeasP ([ ft; _ ], _) :: _
    when m.creg = M -> (
      match species, plain Z fa, plain Z fb, plain X ft, plain Z ft with
      | AutoCczState, Some a, Some b, Some t, _ -> [ (AutoCcx (a, b, t), s, m.cidx) ]
      | CczState, Some a, Some b, Some t, _ -> [ (CcxTel (a, b, t), s, m.cidx) ]
      | CczState, Some a, Some b, None, Some c -> [ (CczTel (a, b, c), s, m.cidx) ]
      | _ -> [])
  | _ -> []

(* The instance at the head of [l], by regeneration, and the statements after it. *)
let instance (norm : gexpr -> gexpr) (l : ast list) : (tmpl * ast list) option =
  List.find_map (fun (t, site, mb) ->
      let written = stmts (Pass_alloc.instantiate site mb t) in
      match split_at (List.length written) l with
      | Some (found, rest)
        when (try lines (map_exprs norm (seq_all written)) = lines (seq_all found) with Refused _ -> false) ->
          Some (t, rest)
      | _ -> None)
    (candidates l)

(* The template IR of a body: the skeleton's items, the instances between two of them one block. *)
let rec read (norm : gexpr -> gexpr) (unit_ : string) (l : ast list) : tmpl_ir =
  let block pending acc = if pending = [] then acc else Pass_ir.Leaf (List.rev pending) :: acc in
  let inner b = read norm unit_ (stmts b) in
  let rec go pending acc l =
    let item it rest = go [] (it :: block pending acc) rest in
    match l with
    | [] -> List.rev (block pending acc)
    | Meas (q, c) :: rest -> item (Pass_ir.Meas (q, c)) rest
    | MeasP ([ f ], { cidx; creg = C }) :: rest when plain Z f <> None -> item (Pass_ir.Meas (f.qubit, cidx)) rest
    | Call (nm, args, m) :: rest -> item (Pass_ir.Call (nm, args, m)) rest
    | Cond (s, b) :: rest when s.creg = C -> item (Pass_ir.Cond (s, inner b)) rest
    | ParityC (v, n, s, p, dst) :: Cond (dst', b) :: rest when dst = dst' ->
        item (Pass_ir.CondPar (v, n, s, p, inner b)) rest
    | Embed (o, b) :: rest -> item (Pass_ir.Embed (o, inner b)) rest
    | ForRange (v, lo, hi, b) :: rest -> item (Pass_ir.Loop (Pass_ir.Asc, v, lo, hi, inner b)) rest
    | ForRangeH (v, lo, hi, b) :: rest -> item (Pass_ir.Loop (Pass_ir.Head, v, lo, hi, inner b)) rest
    | ForRangeDown (v, hi, b) :: rest -> item (Pass_ir.Loop (Pass_ir.Desc, v, Lit 0, hi, inner b)) rest
    | Ite (p, x, y) :: rest -> item (Pass_ir.Ite (p, inner x, inner y)) rest
    | s :: _ -> (
        match instance norm l with
        | Some (t, rest) -> go (t :: pending) acc rest
        | None ->
            refuse "%s: `%s` starts no template instance of the standard form (a frame, a |Y+> quarter rotation, \
                    a |T> injection, a synthesised rotation, a Toffoli through |AutoCCZ> or |CCZ>) and is no \
                    statement of the source's control"
              unit_ (first_line s))
  in
  go [] [] l

(* ── 2. Rotations: P5 inverted. ───────────────────────────────────────────── *)

(* An injection's rotation, spelled so that no CCZ window takes it (`Pass_select.match_ccz` compares with
   the dictionary's `Lit 3`): the standard form selected it by itself, and so does the cat form. *)
let injected : gexpr = Add (Lit 3, Lit 0)

(* The rotations a template was selected from, and the distinctness its gate declares. *)
let rotations (template : tmpl) : rot_sym list * Ppmc.dwires =
  match template with
  | Phase -> ([], [])
  | Frame ax -> ([ { rneg = false; rexp = Lit 1; raxis = ax } ], [])
  | Quarter r | QuarterX r | Synth r -> ([ r ], [])
  | Inject r -> ([ { r with rexp = injected } ], [])
  | AutoCcx (a, b, t) | CcxTel (a, b, t) | AndTel (a, b, t) ->
      let gate = Prog.CCCX (a, b, t) in
      let dist = Ppmc.run_distinct gate in
      (Ppmc.merge_cliffords dist (Ppmc.gate_rots_sym_of gate), dist)
  | CczTel (a, b, c) -> (Ppmc.ccz_rots_sym a b c, Ppmc.run_distinct (Prog.CCCX (a, b, c)))

(* A rotation as it is read back from its template: what P6 prints of it. *)
let printed (r : rot_sym) : rot_sym list = fst (rotations (select r))

(* ── 3. M-CxPCx on merged rotations. ──────────────────────────────────────── *)

let rec strip_prefix (prefix : 'a list) (l : 'a list) : 'a list option =
  match prefix, l with
  | [], rest -> Some rest
  | p :: ps, x :: xs when p = x -> strip_prefix ps xs
  | _ -> None

(* At a CNOT's first rotation Q(Z_c X_t): the rotations the merge leaves of CX(c,t) P CX(c,t), for P the
   dictionary's Z on t or X on c, become the Pauli `Pass_merge.conjugate_cx` gives.  The merge is run with
   the distinctness the two CNOTs declare, c and t: the two factors of the product Z_c X_t are on two
   wires.  Only a window that still holds a quarter rotation is taken (a Pauli the CNOT moves). *)
let conjugate (count : int ref) (rs : rot_sym list) : rot_sym list =
  let rec go rs =
    match rs with
    | [] -> []
    | r :: rest -> (
        match r.raxis with
        | [ fc; ft ] when plain Z fc <> None && plain X ft <> None ->
            let c = fc.qubit and t = ft.qubit in
            let cx = Prog.CCXg (c, t) in
            let moved gate =
              let raw = Ppmc.gate_rots_sym_of cx @ Ppmc.gate_rots_sym_of gate @ Ppmc.gate_rots_sym_of cx in
              let dist = Ppmc.run_distinct cx @ Ppmc.run_distinct gate @ Ppmc.run_distinct cx in
              let merged = List.concat_map printed (Ppmc.merge_cliffords dist raw) in
              match Pass_merge.conjugate_cx raw, strip_prefix merged rs with
              | [ pauli ], Some rest' when List.exists (is_depth 2) merged -> Some (printed pauli, rest')
              | _ -> None in
            (match List.find_map moved [ Prog.CRz (t, Lit 0); Prog.CX_ c ] with
             | Some (pauli, rest') -> incr count; pauli @ go rest'
             | None -> r :: go rest)
        | _ -> r :: go rest)
  in
  go rs

(* ── 4. The cat form. ─────────────────────────────────────────────────────── *)

let rec blocks (p : 'l Pass_ir.prog) : 'l list =
  List.concat_map (function
      | Pass_ir.Leaf l -> [ l ]
      | Pass_ir.Meas _ | Pass_ir.Call _ -> []
      | Pass_ir.Cond (_, b) | Pass_ir.CondPar (_, _, _, _, b) | Pass_ir.Embed (_, b)
      | Pass_ir.Loop (_, _, _, _, b) -> blocks b
      | Pass_ir.Ite (_, x, y) -> blocks x @ blocks y)
    p

let count (f : tmpl -> bool) (p : tmpl_ir) : int =
  List.fold_left (fun n b -> n + List.length (List.filter f b)) 0 (blocks p)

(* Two CNOTs from one control as six quarter rotations (S-CXCX writes them; the merge leaves five). *)
let rec cx_pairs (b : block) : int =
  match b with
  | Quarter r1 :: Quarter r2 :: Quarter r3 :: Quarter r4 :: Quarter r5 :: Quarter r6 :: rest -> (
      match r1.raxis, r4.raxis with
      | [ fc; ft ], [ fc'; fu ]
        when plain Z fc <> None && fc = fc' && plain X ft <> None && plain X fu <> None && ft <> fu
             && [ r1; r2; r3 ] = Ppmc.cx_rots_sym fc.qubit ft.qubit
             && [ r4; r5; r6 ] = Ppmc.cx_rots_sym fc.qubit fu.qubit ->
          1 + cx_pairs rest
      | _ -> cx_pairs (List.tl b))
  | _ :: rest -> cx_pairs rest
  | [] -> 0

type report =
  { bodies : int                 (* bodies read *)
  ; changed : string list        (* the units whose statements changed *)
  ; toffolis : int               (* Toffoli windows selected as the AND cell *)
  ; hadamards : int              (* Hadamards whose X quarter couples its ancilla in X *)
  ; pairs : int                  (* pairs of CNOTs from one control selected one by one *)
  ; conjugated : int             (* Paulis between two equal CNOTs conjugated *)
  ; canonical : bool }           (* the indices were read through the verified normaliser *)

let no_report =
  { bodies = 0; changed = []; toffolis = 0; hadamards = 0; pairs = 0; conjugated = 0; canonical = false }

let with_cat_form ~(ccz : bool) (f : unit -> 'a) : 'a =
  let form = !tof_form and window = !ccz_enabled in
  tof_form := TofAndOpen;
  ccz_enabled := ccz;
  Fun.protect ~finally:(fun () -> tof_form := form; ccz_enabled := window) f

let allocate (unit_ : string) (p : tmpl_ir) : ast =
  try Pass_alloc.run p with Ppmc.Refuse why -> refuse "%s: %s" unit_ why

(* A body as the `.qppm` reader reads the text the front end prints for it. *)
let reread (unit_ : string) (text : string list) : ast =
  match Qppm_parse.parse_block 0 (Qppm_parse.layout (String.concat "\n" text)) with
  | body, [] -> seq_all body
  | _ -> refuse "%s: the selected body does not read back" unit_
  | exception Qppm_parse.Parse_error why -> refuse "%s: the selected body does not read back: %s" unit_ why

(* One body: its statements in the cat form, and what was selected. *)
let body (norm : gexpr -> gexpr) (unit_ : string) (source : ast) (r : report) : ast * report =
  let standard = read norm unit_ (stmts source) in
  let allocation = allocate unit_ standard in
  (* the body is the standard form's allocation of the templates read *)
  let rec differ i = function
    | x :: xs, y :: ys -> if x = y then differ (i + 1) (xs, ys) else Some (i, x, y)
    | x :: _, [] -> Some (i, x, "nothing")
    | [], y :: _ -> Some (i, "nothing", y)
    | [], [] -> None in
  let text p = try lines p with Refused why -> refuse "%s: %s" unit_ why in
  (match differ 1 (text source, text (map_exprs norm allocation)) with
   | None -> ()
   | Some (i, found, written) ->
       refuse "%s: not the standard form's allocation of its templates: line %d of the body reads `%s`, the \
               allocation writes `%s`" unit_ i (Prog.trim found) (Prog.trim written));
  let conjugated = ref 0 in
  let rotated =
    Pass_ir.map_leaves (fun (b : block) ->
        let rots, dist = List.split (List.map rotations b) in
        ({ rots = conjugate conjugated (List.concat rots); dist = List.concat dist } : Pass_dict.run))
      standard in
  let cat =
    with_cat_form ~ccz:(count (function CczTel _ -> true | _ -> false) standard > 0) (fun () ->
        Pass_select.run rotated) in
  let selected = allocate unit_ cat in
  let r = { r with bodies = r.bodies + 1 } in
  if Passes.flat selected = Passes.flat allocation then (source, r)
  else
    let total f = List.fold_left (fun n b -> n + f b) 0 in
    ( reread unit_ (text (map_exprs norm selected))
    , { r with
        changed = r.changed @ [ unit_ ]
      ; toffolis = r.toffolis + count (function AndTel _ -> true | _ -> false) cat
      ; hadamards = r.hadamards + count (function QuarterX _ -> true | _ -> false) cat
      ; pairs = r.pairs + total cx_pairs (blocks cat) - total cx_pairs (blocks standard)
      ; conjugated = r.conjugated + !conjugated } )

(* The file read in one spelling of its indices: the file in the cat form, or how many bodies were read before
   one was refused, and why. *)
let file (norm : gexpr -> gexpr) (f : qppm_file) : (qppm_file * report, int * string) result =
  let r = ref no_report in
  let unit_ name source =
    let selected, r' = body norm name source !r in
    r := r';
    selected in
  try
    let gadgets = List.map (fun (g : gadget) -> { g with gbody = unit_ ("gadget " ^ g.gname) g.gbody }) f.gadgets in
    let prog_body = Option.map (unit_ "the program") f.prog_body in
    Ok ({ f with gadgets; prog_body }, !r)
  with Refused why -> Error (!r.bodies, why)

(** The file in the cat form.  Raises [Refused] where a body is not the standard form's output: the refusal
    of each spelling is given, the one that read more bodies first. *)
let apply (f : qppm_file) : qppm_file * report =
  match file (fun e -> e) f with
  | Ok result -> result
  | Error (read, why) ->
      let written = "with the indices as the allocator writes them, " ^ why in
      if not (Canon_service.available ()) then
        refuse "cat-cells: %s; the normaliser service that reads the canonical spelling is not built (`lake build \
                nexpr_canon`)" written
      else (
        match file Canon_service.canon_gexpr f with
        | Ok (f, r) -> (f, { r with canonical = true })
        | Error (read', why') ->
            let canonical = "with the indices in the canonical spelling, " ^ why' in
            let first, second = if read' >= read then (canonical, written) else (written, canonical) in
            refuse "cat-cells: %s; %s" first second)

let report_line (r : report) : string =
  Printf.sprintf
    "cat-cells: %d of %d bodies selected again (%s); Toffoli windows as AND cells: %d; Hadamards with the X \
     quarter coupled in X: %d; pairs of CNOTs from one control selected one by one: %d; Paulis between two equal \
     CNOTs conjugated: %d; indices read %s"
    (List.length r.changed) r.bodies
    (if r.changed = [] then "none" else String.concat ", " r.changed)
    r.toffolis r.hadamards r.pairs r.conjugated
    (if r.canonical then "in the canonical spelling" else "as the allocator writes them")
