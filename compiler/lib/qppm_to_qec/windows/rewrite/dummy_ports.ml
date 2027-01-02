(* `window-completion`: the fresh ports of a completed window.

   A completed window lists every product over its orbits, so that its system is generated once for all windows
   over them.  A label that no trip has gets a dummy product with a fresh port in |+> (|0> for an X port).  The
   port is read out after the window in the other basis by one surgery of its block, and that outcome is a Pauli
   frame on the data: the product and the readout are the identity up to the frame
   (test/qppm_to_qec/uniform_fixups.ml).  A group of products without a port measures Z on fresh ports in |0>
   beside them. *)

open Gexpr
open Qec_ast
open Window_plan
open Window_ports
open Window_context

type t = {
  letter : Qppm_ast.pkind;  (** of the ports in the products *)
  dummies : band;  (** a port for each dummy label *)
  reals : band option;  (** a port for each trip, when the product has none *)
  code : Code.block;
}

let take (c : Window_context.t) (w : win) : t =
  let dummies = take c.cur `L (List.length w.dummies) in
  let reals = if c.pr.pfac = None then Some (Window_ports.take c.cur `L (w.wr2 - w.wr1 + 1)) else None in
  let code =
    match c.env.port_code with
    | Some code -> code
    | None -> failwith "surgery-windows: a dummy port needs the port code"
  in
  { letter = (match c.pr.pfac with Some p -> p.lkind | None -> Z); dummies; reals; code }

let fresh_port lkind (patch : idx) : lfactor =
  { lfam = "LogicalAncilla"; patch; logical = Lit 0; lkind; bound_depth = 0; lsel = None }

(* The port of the dummy label number [j] *)
let dummy (t : t) (j : int) : lfactor = fresh_port t.letter (folded (Add (t.dummies.lo, Lit j)))

(* The port of trip [r] *)
let real (c : Window_context.t) (t : t) (w : win) (r : int) : lfactor =
  match (c.pr.pfac, t.reals) with
  | Some p, _ -> placed p ~patch:(folded (subst_idx [ (c.v, Lit r) ] p.patch)) ~logical:p.logical ()
  | None, Some ports -> fresh_port Z (folded (Add (ports.lo, Lit (r - w.wr1))))
  | None, None -> failwith "surgery-windows: a completed single-body window has no real ports"

let prepare (c : Window_context.t) (t : t) : prog list =
  let binder = c.v ^ "_d" in
  let fresh (ports : band) state =
    let port =
      { lo = folded (Add (ports.lo, Var binder)); hi = folded (Add (ports.lo, Add (Var binder, Lit 1))) }
    in
    let count = folded (Sub (ports.hi, ports.lo)) in
    [ Stmt (Alloc (ALogical, ports)); ForRange (binder, Lit 0, count, Stmt (PrepState (state, PFresh port))) ]
  in
  fresh t.dummies (if t.letter = X then PSZero else PSPlus)
  @ match t.reals with Some ports -> fresh ports PSZero | None -> []

(* The dummy ports read out, one surgery of each block in one loop, whose bands follow the window's; then the
   frame of each on its data label.  A destructive readout of one logical is admitted only at k = 1. *)
let read_out (c : Window_context.t) (t : t) (w : win) (name : string) ~(data : int -> lfactor) : prog list =
  let other : Qppm_ast.pkind = if t.letter = X then Z else X in
  let protocol patch =
    Local_plan.measurement_protocol ~code:t.code ~commuting:true [ { (dummy t 0) with lkind = other; patch } ]
  in
  let width = Local_plan.measurement_resources (protocol (dummy t 0).patch) in
  let literal e =
    match number e with
    | Some n -> n
    | None -> failwith "surgery-windows: a dummy readout width is not literal"
  in
  let physical = literal width.physical
  and syndrome = literal width.syndrome
  and records = literal width.records in
  let binder = c.v ^ "_r" and cur = c.cur and count = List.length w.dummies in
  let at base width = folded (Add (Lit base, Mul (Lit width, Var binder))) in
  let start : Resource_frame.t =
    {
      physical = at cur.phys physical;
      syndrome = at cur.syn syndrome;
      records = at cur.recs records;
      logical = Lit cur.logi;
      source = Lit 0;
    }
  in
  let plan =
    Local_plan.place_measurement ~start ~block_name:(name ^ "D")
      ~destination:{ Qppm_ast.cidx = Lit 0; creg = M }
      (protocol (folded (Add (t.dummies.lo, Var binder))))
  in
  let first = cur.recs in
  cur.phys <- cur.phys + (count * physical);
  cur.syn <- cur.syn + (count * syndrome);
  cur.recs <- cur.recs + (count * records);
  (* the records of a surgery are its outcome band, which ends with the product's two *)
  let frame j label =
    let hi = first + ((j + 1) * records) in
    Stmt (CondFrame ([ SelBits (CRec, { lo = Lit (hi - 2); hi = Lit hi }, c.mv.depth) ], [ data label ]))
  in
  ForRange (binder, Lit 0, Lit count, Local_plan.measurement_body plan) :: List.mapi frame w.dummies
