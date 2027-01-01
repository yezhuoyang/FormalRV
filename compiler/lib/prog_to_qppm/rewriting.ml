(* rewriting.ml — which rule rewrote what, from the source to the `.qppm`.

   The passes P3 to P6 (`Passes`) hand on programs, not their history.  This file reads one
   compile again and says, for every statement of a body, which rotations its gate became
   (P3), which of them met another and what was left (P4), the template each one took (P5) and
   the lines of the artifact it wrote (P6).  It decides nothing: every step is computed with
   the pass's own functions, and a history whose result differs from the pass's is refused.

   A window rule of P5 (`Pass_select.tof_form`, `ccz_enabled`) takes several rotations at
   once.  The history of such a run says which templates it became, not from which rotation. *)

open Prog
open Qppm_ast

(** A rotation with the number it keeps through a run. *)
type rotation = { id : int; rot : rot_sym }

(** One step of P4: [left] met [right] at depth [depth], past the rotations [past] with which it commutes.
    Equal signs leave [into]; opposite signs leave nothing. *)
type meeting = { left : int; right : int; past : int list; into : rotation option }

(** One template of P5, the rotation it is chosen for, and how many lines P6 writes for it. *)
type choice = { template : Pass_select.tmpl; of_ : int option; lines : int }

type step =
  | Run of { gates : (circ * rotation list) list; meetings : meeting list; choices : choice list }
  | Statement of { text : string; lines : int } (* a measurement or a call, which no pass rewrites *)
  | Block of { text : string; lines : int; body : step list; other : step list option }
(* [lines]: those of its own header; [other]: the second arm of an `if` *)

exception Differs of string

let differs what = raise (Differs ("the history of the rewriting differs from " ^ what))

(* The steps of one run. *)

(** `Ppmc.merge_rots_aux` with the numbers kept and every meeting written down. *)
let rec meet dist depth fresh rs =
  match rs with
  | [] -> ([], [])
  | r :: rest -> (
      let partner =
        if Ppmc.mergeable_at depth r.rot then Ppmc.find_partner dist r.rot (List.map (fun s -> s.rot) rest)
        else None
      in
      match partner with
      | None ->
          let kept, met = meet dist depth fresh rest in
          (r :: kept, met)
      | Some (negative, _) ->
          (* The partner is the first rotation on the same axis at the same depth. *)
          let rec split passed = function
            | s :: after when s.rot.raxis = r.rot.raxis && s.rot.rexp = r.rot.rexp ->
                (List.rev passed, s, after)
            | s :: after -> split (s :: passed) after
            | [] -> differs "P4"
          in
          let passed, s, after = split [] rest in
          let into =
            if negative <> r.rot.rneg then None
            else Some { id = fresh (); rot = { r.rot with rexp = Lit (depth - 1) } }
          in
          let kept, met = meet dist depth fresh (passed @ after) in
          ( Option.to_list into @ kept,
            { left = r.id; right = s.id; past = List.map (fun s -> s.id) passed; into } :: met ))

let lines_of template = List.length (Ppmc.render_body 2 (Pass_alloc.instantiate (Lit 0) (Lit 0) template))

let run_step gates (rot : Pass_dict.run) (merged : Pass_dict.run) templates =
  let next = ref 0 in
  let fresh () =
    incr next;
    !next
  in
  let number rot = { id = fresh (); rot } in
  let gates = List.map (fun gate -> (gate, List.map number (Ppmc.gate_rots_sym_of gate))) gates in
  let first = List.concat_map snd gates in
  if List.map (fun r -> r.rot) first <> rot.rots then differs "P3";
  let second, met_quarters = meet rot.dist 2 fresh first in
  let third, met_paulis = meet rot.dist 1 fresh second in
  let plain = !Pass_select.tof_form = Pass_select.TofOff && not !Pass_select.ccz_enabled in
  let followed = List.map (fun r -> r.rot) third = merged.rots in
  if plain && not followed then differs "P4";
  let one_by_one = plain && List.length third = List.length templates in
  if plain && not one_by_one then differs "P5";
  let of_ = if one_by_one then List.map (fun r -> Some r.id) third else List.map (fun _ -> None) templates in
  Run
    {
      gates;
      meetings = (if followed then met_quarters @ met_paulis else []);
      choices = List.map2 (fun template of_ -> { template; of_; lines = lines_of template }) templates of_;
    }

(* The statements of a body, beside what P3, P4 and P5 made of them. *)

let rec statements = function CSkip -> [] | CSeq (a, b) -> statements a @ statements b | c -> [ c ]

(** A gate in the source's own words. *)
let rec gate_text = function
  | CX_ q -> "X(" ^ pretty q ^ ")"
  | CH q -> "H(" ^ pretty q ^ ")"
  | CRz (q, Lit 0) -> "Z(" ^ pretty q ^ ")"
  | CRz (q, k) -> "Rz(" ^ pretty q ^ ", " ^ pretty k ^ ")"
  | CCXg (a, b) -> "CX(" ^ pretty a ^ ", " ^ pretty b ^ ")"
  | CCCX (a, b, c) -> "CCX(" ^ pretty a ^ ", " ^ pretty b ^ ", " ^ pretty c ^ ")"
  | CCtrl (a, CRz (b, Lit 0)) -> "CZ(" ^ pretty a ^ ", " ^ pretty b ^ ")"
  | CCtrl (a, b) -> "ctrl " ^ pretty a ^ ": " ^ gate_text b
  | _ -> differs "P3"

(** The first line an item prints: its header, or the statement itself. *)
let head item = match Pass_ir.render_item (fun _ _ -> []) 0 item with text :: _ -> text | [] -> ""

(** The lines of the artifact that a history accounts for (`Ppmc.render_body`: an `if` prints no arm that is
    empty). *)
let rec length steps =
  let one = function
    | Run { choices; _ } -> List.fold_left (fun n (c : choice) -> n + c.lines) 0 choices
    | Statement { lines; _ } -> lines
    | Block { lines; body; other = None; _ } -> lines + length body
    | Block { body; other = Some other; _ } -> (
        match (length body, length other) with 0, 0 -> 0 | n, 0 | 0, n -> 1 + n | n, m -> 2 + n + m)
  in
  List.fold_left (fun n step -> n + one step) 0 steps

let rec steps circ (rot : Pass_dict.rot_ir) (merged : Pass_dict.rot_ir) (tmpl : Pass_select.tmpl_ir) =
  let rec leaves taken = function
    | c :: rest when Pass_dict.leaf c <> None -> leaves (c :: taken) rest
    | rest -> (List.rev taken, rest)
  in
  let rec go source rot merged tmpl =
    match (source, rot, merged, tmpl) with
    | [], [], [], [] -> []
    | _, Pass_ir.Leaf r :: rot, Pass_ir.Leaf m :: merged, Pass_ir.Leaf t :: tmpl ->
        let gates, source = leaves [] source in
        run_step gates r m t :: go source rot merged tmpl
    | c :: source, r :: rot, m :: merged, t :: tmpl -> item c r m t :: go source rot merged tmpl
    | _ -> differs "P3"
  in
  go (statements circ) rot merged tmpl

and item circ rot merged tmpl =
  let block ?other lines body =
    (* P6 writes no header over an empty block; the parity before a `when` stays *)
    let lines = if other = None && length body = 0 then max 0 (lines - 1) else lines in
    Block { text = head rot; lines; body; other }
  in
  match (circ, rot, merged, tmpl) with
  | (CMeasure _ | CCall _ | CEmbed (_, CCall _)), _, _, _ -> Statement { text = head rot; lines = 1 }
  | CCif (_, b), Cond (_, r), Cond (_, m), Cond (_, t) -> block 1 (steps b r m t)
  | CCifPar (_, _, _, _, b), CondPar (_, _, _, _, r), CondPar (_, _, _, _, m), CondPar (_, _, _, _, t) ->
      block 2 (steps b r m t)
  | CEmbed (_, b), Embed (_, r), Embed (_, m), Embed (_, t) -> block 0 (steps b r m t)
  | ( (CForRange (_, _, _, b) | CForRangeH (_, _, _, b) | CForRangeDown (_, _, b)),
      Loop (_, _, _, _, r),
      Loop (_, _, _, _, m),
      Loop (_, _, _, _, t) ) ->
      block 1 (steps b r m t)
  | CIte (_, x, y), Ite (_, rx, ry), Ite (_, mx, my), Ite (_, tx, ty) ->
      block 1 (steps x rx mx tx) ~other:(steps y ry my ty)
  | _ -> differs "P3"

(** The history of one body. It accounts for every line that P6 writes. *)
let of_body circ =
  let t = Passes.trace circ in
  let steps = steps circ t.rot t.merged t.tmpl in
  if length steps <> List.length (Ppmc.render_body 2 t.ppm) then differs "P6";
  steps

(* Printing, as JSON for the pages that show a compile. *)

open Json_text

let rotation_json { id; rot } =
  let axis = List.map (fun f -> { f with qubit = fold_e f.qubit }) rot.raxis in
  record
    [
      ("id", number id);
      ("axis", quoted (Ppmc.axis_of axis));
      ("negative", string_of_bool rot.rneg);
      ("depth", quoted (pretty (fold_e rot.rexp)));
    ]

let rule : Pass_select.tmpl -> string = function
  | Phase -> "phase"
  | Frame _ -> "frame"
  | Quarter _ -> "quarter"
  | QuarterX _ -> "quarter-x"
  | Inject _ -> "inject"
  | Synth _ -> "synth"
  | CczTel _ -> "ccz-teleport"
  | CcxTel _ -> "ccz-toffoli"
  | AutoCcx _ -> "autoccz-toffoli"
  | AndTel _ -> "ccz-and"

let rec step_json = function
  | Run { gates; meetings; choices } ->
      record
        [
          ( "gates",
            list
              (fun (gate, rotations) ->
                record [ ("text", quoted (gate_text gate)); ("rotations", list rotation_json rotations) ])
              gates );
          ( "meetings",
            list
              (fun { left; right; past; into } ->
                record
                  [
                    ("left", number left);
                    ("right", number right);
                    ("past", list number past);
                    ("into", option rotation_json into);
                  ])
              meetings );
          ( "choices",
            list
              (fun { template; of_; lines } ->
                record
                  [
                    ("rule", quoted (rule template));
                    ("of", option number of_);
                    ("ancillas", number (Pass_select.anc_demand template));
                    ("records", number (Pass_select.rec_demand template));
                    ("lines", number lines);
                  ])
              choices );
        ]
  | Statement { text; lines } -> record [ ("text", quoted text); ("lines", number lines) ]
  | Block { text; lines; body; other } ->
      record
        ([ ("text", quoted text); ("lines", number lines); ("body", list step_json body) ]
        @ match other with Some steps -> [ ("else", list step_json steps) ] | None -> [])

(** The history of every body of a file, under the body's name. *)
let json bodies =
  list (fun (name, circ) -> record [ ("name", quoted name); ("steps", list step_json (of_body circ)) ]) bodies
  ^ "\n"
