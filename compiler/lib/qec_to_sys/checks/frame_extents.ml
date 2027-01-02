(* C4c: record frames (staged option `frame-order`), before allocation

   What `Address_separation.frame_apart` rests on: in every run of a unit U of the `.qec` (a gadget, the
   program), with `.qec` frame Q and extent X (`Sysc_expand.qec_extents`, its presences decided by U's carried
   preconditions, as U's body has them) and invented frame I, per register:
     (a) every record U names through its `.qec` frame formal lies in [Q, Q + X);
     (b) every record U names through its invented frame formal lies at or above I;
     (c) I >= Q + X.
   Then a `.qec` record and an invented record of one run share no cell.  (c) holds for the program (Q = 0, and
   P5 starts its invented frames at X) and is carried to every callee:
   - a callee whose `.qec` frame is handed inside U's (proved here: its end, with the callee's extent at the
     call's arguments, at or below Q + X) gets an invented frame at or above I (Frame_cursors), so its
     I' >= I >= Q + X >= Q' + X';
   - a callee whose `.qec` frame is handed inside an invented group of U (a rotation's word walk hosts its
     items' records so) has (c) proved directly after allocation (Frame_cursors).
   (a) is proved here: every `.qec` band `BQ (k, lo, len)` of U ends at or below X; every band a compiler-added
   unit reads or writes through its formals (Unit_bands), and every `.qec` frame handed to a gadget, is either
   inside [Q, Q + X) or starts at or above the base of one invented group of U, of the band's register (then it
   is (b)'s).
   (b): an invented record of U itself is at a cursor of P5, the frame's base plus naturals; a band of a
   compiler-added unit inside an invented group of that unit's own is (b)'s there.
   A band end is taken at its largest over the enclosing loops' ranges and a start at its smallest (Loop_bounds),
   and compared under the unit's carried preconditions. *)

open Sysc_ir

type t = {
  bands : int;  (** `.qec` bands of the `.qec`'s units, inside their extents *)
  frames : int;  (** `.qec` frames handed to gadgets, inside the caller's extent *)
  through : int;  (** bands of compiler-added units through their formals *)
  hosted : int;  (** bands and frames inside an invented group of the caller *)
  program_hosts : bool;  (** the program hands a `.qec` frame inside an invented group *)
  extents : (string * (Gexpr.idx * Gexpr.idx)) list;  (** the extents with presences decided *)
  unproved : string list;
}

(* A unit of the `.qec`: every band it names is inside its extent or an invented group of its own. *)
let check_unit (context : Unit_bands.context) found (u : unit_) where =
  let extent = Unit_bands.extent context where in
  let limit kind =
    let frame = context.frame_name kind in
    Gexpr.Add ((if List.mem frame u.uformals then Gexpr.Var frame else Lit 0), extent kind)
  in
  let groups = Unit_bands.invented_groups u in
  let inside loops (band : Unit_bands.band) limit =
    let ends = Unit_bands.ends_over loops band.ends in
    let proved =
      List.exists (fun (e, slack) -> Unit_bands.at_least context (Gexpr.Add (limit, Lit slack)) e) ends
    in
    if not proved then
      Unit_bands.fail context where "%s (end %s) is not proved inside the unit's extent %s" band.what
        (Unit_bands.show_ends ends) (Unit_bands.show limit);
    proved
  in
  Unit_bands.iter context ~where u (fun loops source band ->
      match source with
      (* a `.qec` band is written over the unit's own frame *)
      | Own -> if inside loops band (extent band.kind) then found := { !found with bands = !found.bands + 1 }
      | Through | Handed ->
          if Unit_bands.base_vars context band.start <> [] then begin
            let hosted = Unit_bands.hosted context ~where ~groups loops band in
            if hosted && source = Handed && u.uprogram then found := { !found with program_hosts = true }
          end
          else if inside loops band (limit band.kind) then
            found :=
              if source = Handed then { !found with frames = !found.frames + 1 }
              else { !found with through = !found.through + 1 })

let check ~extents ~(requires : string -> Requires.t option) ~(decide : Gexpr.idx -> Gexpr.idx) ~round_helper
    ~base_var ~syn_frame ~rec_frame (units : unit_ list) : t =
  let under name k = Linear_bounds.under_requires (requires name) k in
  let extents =
    List.map (fun (name, (s, c)) -> (name, under name (fun () -> (decide s, decide c)))) extents
  in
  let by_name = Hashtbl.create 64 in
  List.iter (fun (u : unit_) -> Hashtbl.replace by_name u.uname u) units;
  let context =
    {
      Unit_bands.units = by_name;
      extents;
      frame_name = (function Syn -> syn_frame | Rec -> rec_frame);
      base_var;
      round_helper;
      summaries = Hashtbl.create 16;
      active = Hashtbl.create 16;
      compared = Hashtbl.create 256;
      hosted = 0;
      unproved = [];
    }
  in
  let found =
    ref { bands = 0; frames = 0; through = 0; hosted = 0; program_hosts = false; extents; unproved = [] }
  in
  (* the compiler-added units first, under no unit's preconditions: their bands serve every caller *)
  let added (u : unit_) = (not u.uprogram) && Unit_bands.added context u.uname in
  List.iter (fun u -> if added u then ignore (Unit_bands.summary context u.uname)) units;
  List.iter
    (fun (u : unit_) ->
      if not (added u) then begin
        let where = if u.uprogram then "program" else u.uname in
        Hashtbl.reset context.compared;
        under where (fun () -> check_unit context found u where)
      end)
    units;
  { !found with hosted = context.hosted; unproved = List.rev context.unproved }
