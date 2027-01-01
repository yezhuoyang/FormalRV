(* P2 expand, the representative helpers: ladders for a symbolic logical index, their fan-out trees, and selectors. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands

(* Representative helpers

   `logicalLadder<K>[LogicalAncilla](sel, cq, dbase)`: alternative j is the controlled
   ladder of the declared row K[j] from check qubit `cq` onto the block at `dbase`,
   exactly the gates a literal index j inlines.  `logicalFrame<K>[LogicalAncilla]_<reads>
   (sel, dbase, r0, n0, ...)`: alternative j is the frame update of row K[j] conditioned
   on the read bands [r_i, r_i + n_i).  Every declared representative is one alternative,
   so the helper is linear in the declared basis. *)
let kind_name (k : Qppm_ast.pkind) = Qppm_ast.pkind_pretty k

(* one value per (register, offset): a helper's alternatives name the same qubits (1480 LP24 rows of ~1668 sites
   each), so their operands, and the gates on them, are shared, not allocated per site.  Sharing is invisible to
   the passes: every table keyed by physical identity (Exact_forms.Phys, Sysc_ir.PhysNode, Gexpr's memos) holds a
   function of the value alone. *)
let helper_blocks : (bool * int, qubit) Hashtbl.t = Hashtbl.create 1024

let helper_block ~(port : bool) (q : int) : qubit =
  match Hashtbl.find_opt helper_blocks (port, q) with
  | Some b -> b
  | None ->
      let x = fold (Add (Var "dbase", Lit q)) in
      let b = if port then QP x else QD x in
      Hashtbl.replace helper_blocks (port, q) b;
      b

let shared_ops : (string * qubit * qubit, prog) Hashtbl.t = Hashtbl.create 1024

let shared_g2 (g : string) (a : qubit) (b : qubit) : prog =
  match Hashtbl.find_opt shared_ops (g, a, b) with
  | Some o -> o
  | None ->
      let o = Op (G2 (g, a, b)) in
      Hashtbl.replace shared_ops (g, a, b) o;
      o

(* `tag`: the code, in a multi-code file *)
let tag_suffix = function None -> "" | Some c -> phase_sep ^ c

let ladder_name ?tag kind ~port =
  ladder_prefix ^ kind_name kind ^ (if port then "LogicalAncilla" else "") ^ tag_suffix tag

let ladder_alt (code : Code.block) (kind : Qppm_ast.pkind) ~port ~(cq : qubit) (j : int) : prog =
  let row = factor_row code kind j in
  seq_all
    (List.map (fun (q, p) -> shared_g2 (ctrl_gate p) cq (helper_block ~port q)) row.Code.sites
    @ if row.Code.negative then [ Op (G1 ("Z", cq)) ] else [])

let ladder_helper (code : Code.block) (kind : Qppm_ast.pkind) ~(port : bool) : unit_ =
  {
    uname = ladder_name ?tag:(code_tag code) kind ~port;
    uformals = [ "sel"; "cq"; "dbase" ];
    ubody =
      Cases (Var "sel", List.init code.Code.k (fun j -> (j, ladder_alt code kind ~port ~cq:(QP (Var "cq")) j)));
    uprogram = false;
  }

type read_kind = RSyn | RRec | RSrc of Qppm_ast.creg | RSynW of int | RRecW of int

(* `frame-widths` (off unless named): a read band whose width is a number at the call is read by the helper of that
   width, `logicalFrame<K>_c<w>(sel, dbase, r0)`, without the formal `n0`.  The update's classical traffic is then a
   number, and so are the classical services of every unit that calls the helper; with the width a formal they are
   symbolic, a unit of symbolic services is reserved at the machine's capacity, and no call of it is packed
   (Packed_items.pack: "contract above capacity"), so a gadget that updates a frame through the helper is a
   barrier of its caller. *)
let frame_widths = ref false

let read_kind_name = function
  | RSyn -> "s"
  | RRec -> "c"
  | RSynW n -> "s" ^ string_of_int n
  | RRecW n -> "c" ^ string_of_int n
  | RSrc r ->
      "src"
      ^ String.map
          (fun c ->
            if (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') then c else '_')
          (Qppm_ast.creg_pretty r)

(* Fan-out ladders (`fan-ladders`)

   `fanLadder<K>[LogicalAncilla](sel, cq, dbase, cw)`: alternative j is controlled-K[j] from
   `cq` with the workspace [cw, cw + M) returned to |0>, as the fan tree

     CNOT cq -> cw;  F_m;  chunk c of the row controlled by cw + c (c < m);  F_m^-1;  CNOT cq -> cw;
     Z cq iff the row is negative

   with F_m the ceil(log2 m) doubling layers CNOT cw + i -> cw + i + 2^l (i < 2^l, i + 2^l < m)
   and the row's sites cut in order into m chunks of ceil(w/m).  The tree is rooted in the
   workspace, so cq carries two CNOTs and the sign only (P6 does not relate cq and cw, and would
   serialise a tree rooted at cq).  m is the power of two up to the cap that minimises
   2 + 2 log2 m + ceil(w/m) (m = 1: the plain ladder from cq, w layers).  M = the largest m of
   the helper's arms.  The caller passes the base of a fresh group of width M that only these
   calls touch (C2/L1 check the arm by copy tracking and the caller by `check_fan_callers`). *)
let ceil_log2 m =
  let rec go l = if 1 lsl l >= m then l else go (l + 1) in
  if m <= 1 then 0 else go 0

let fan_cap = ref 256
let fan_ladders = ref false

(* `fan-literals` (with `fan-ladders`): in a merge that dispatches a symbolic fixed factor, a
   fixed factor named by a literal representative whose row the fan tree shortens is measured by
   the fan tree inline (`expand_merge`), not by the plain ladder: one controlled gate after another
   from the check qubit, Cain-Xu's LP24 X representatives 1,670 a round in series. *)
let fan_literals = ref false

(* each emitted fan helper's M, for its header and contract *)
let fan_widths : (string, int) Hashtbl.t = Hashtbl.create 8

let fan_size (w : int) : int =
  let cost m = if m = 1 then w else 2 + (2 * ceil_log2 m) + ((w + m - 1) / m) in
  let rec go m best = if m > !fan_cap then best else go (2 * m) (if cost m < cost best then m else best) in
  go 2 1

let fan_name ?tag kind ~port =
  fan_prefix ^ kind_name kind ^ (if port then "LogicalAncilla" else "") ^ tag_suffix tag

(* M: the workspace width of a kind's helper (1: no arm fans, the plain ladder is used) *)
let fan_width (code : Code.block) (kind : Qppm_ast.pkind) : int =
  let width () =
    List.fold_left
      (fun acc j -> max acc (fan_size (List.length (factor_row code kind j).Code.sites)))
      1 (List.init code.Code.k Fun.id)
  in
  match rows_of code with
  | None -> width ()
  | Some t -> (
      match Hashtbl.find_opt t.kept_widths (kind, !fan_cap) with
      | Some w -> w
      | None ->
          let w = width () in
          Hashtbl.replace t.kept_widths (kind, !fan_cap) w;
          w)

(* The fan tree of a row (m = fan_size of its width > 1) from the control [ctl], over the workspace
   [cw 0 ..], its chunk gates on [site q]: a helper's arm, or a literal factor inline
   (`fan-literals`) *)
let fan_tree ~(ctl : qubit) ~(cw : int -> qubit) ~(site : int -> qubit) (row : Code.oper) : prog =
  let w = List.length row.Code.sites in
  let m = fan_size w in
  let size = (w + m - 1) / m in
  let layers = List.init (ceil_log2 m) Fun.id in
  let layer l =
    List.filter_map
      (fun i -> if i + (1 lsl l) < m then Some (shared_g2 "CNOT" (cw i) (cw (i + (1 lsl l)))) else None)
      (List.init (1 lsl l) Fun.id)
  in
  let fan = List.concat_map layer layers and unfan = List.concat_map layer (List.rev layers) in
  let chunks = List.mapi (fun i (q, p) -> shared_g2 (ctrl_gate p) (cw (i / size)) (site q)) row.Code.sites in
  seq_all
    ([ Op (G2 ("CNOT", ctl, cw 0)) ]
    @ fan @ chunks @ unfan
    @ [ Op (G2 ("CNOT", ctl, cw 0)) ]
    @ if row.Code.negative then [ Op (G1 ("Z", ctl)) ] else [])

let fan_alt (code : Code.block) (kind : Qppm_ast.pkind) ~port ~(cq : qubit) ~(cw : int -> qubit) (j : int) :
    prog =
  let row = factor_row code kind j in
  if fan_size (List.length row.Code.sites) = 1 then ladder_alt code kind ~port ~cq j
  else fan_tree ~ctl:cq ~cw ~site:(helper_block ~port) row

let fan_helper (code : Code.block) (kind : Qppm_ast.pkind) ~(port : bool) : unit_ =
  Hashtbl.replace fan_widths (fan_name ?tag:(code_tag code) kind ~port) (fan_width code kind);
  {
    uname = fan_name ?tag:(code_tag code) kind ~port;
    uformals = [ "sel"; "cq"; "dbase"; "cw" ];
    ubody =
      Cases
        ( Var "sel",
          List.init code.Code.k (fun j ->
              ( j,
                fan_alt code kind ~port ~cq:(QP (Var "cq")) ~cw:(fun i -> QP (fold (Add (Var "cw", Lit i)))) j
              )) );
    uprogram = false;
  }

let frame_name ?tag kind ~port (shape : read_kind list) =
  frame_prefix ^ kind_name kind
  ^ (if port then "LogicalAncilla" else "")
  ^ "_"
  ^ String.concat "" (List.map read_kind_name shape)
  ^ tag_suffix tag

let frame_helper (code : Code.block) (kind : Qppm_ast.pkind) ~(port : bool) (shape : read_kind list) : unit_ =
  let reads =
    List.mapi
      (fun i k ->
        let r = Var ("r" ^ string_of_int i) and n = Var ("n" ^ string_of_int i) in
        match k with
        | RSyn -> BQ (Syn, r, n)
        | RRec -> BQ (Rec, r, n)
        | RSrc c -> BS (c, r)
        | RSynW w -> BQ (Syn, r, Lit w)
        | RRecW w -> BQ (Rec, r, Lit w))
      shape
  in
  let formals =
    List.concat
      (List.mapi
         (fun i k ->
           let r = "r" ^ string_of_int i in
           match k with RSrc _ | RSynW _ | RRecW _ -> [ r ] | _ -> [ r; "n" ^ string_of_int i ])
         shape)
  in
  {
    uname = frame_name ?tag:(code_tag code) kind ~port shape;
    uformals = "sel" :: "dbase" :: formals;
    ubody =
      Cases
        ( Var "sel",
          List.init code.Code.k (fun j ->
              let sites =
                List.map
                  (fun (q, p) -> (helper_block ~port q, paxis_of p))
                  (factor_row code kind j).Code.sites
              in
              (j, Op (Frame (reads, sites)))) );
    uprogram = false;
  }

let need_helper (u : unit_ Lazy.t) (name : string) =
  if not (Hashtbl.mem dispatch_units name) then Hashtbl.replace dispatch_units name (Lazy.force u)

(* Selectors *)

let sel_band (e : env) : Qec_ast.csel -> band = function
  | Qec_ast.SelBits (Qec_ast.CSyn, b, _) -> BQ (Syn, b.Qec_ast.lo, width_of b)
  | Qec_ast.SelBits (Qec_ast.CRec, b, _) -> BQ (Rec, b.Qec_ast.lo, width_of b)
  | Qec_ast.SelSrc (r, i) -> BS (r, i)
  | Qec_ast.SelSeam -> (
      match e.seam with
      | Some s -> s.parity
      | None -> refuse "a selector names a merge's parity and no merge is open in `%s`" e.unit_name)
  | Qec_ast.SelNot _ -> refuse "a negated selector outside a Pauli frame has no .sysprog form"

let sel_bands e sels =
  if sels = [] then refuse "an empty selector list";
  List.map (sel_band e) sels

let reset () =
  frame_widths := false;
  Hashtbl.reset helper_blocks;
  Hashtbl.reset shared_ops;
  fan_cap := 256;
  fan_ladders := false;
  fan_literals := false;
  Hashtbl.reset fan_widths
