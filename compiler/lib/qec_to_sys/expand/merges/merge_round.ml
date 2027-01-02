(* P2 expand, merges: the controlled ladders of a merge's factors, and the rounds in which one check qubit
   controls them all. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Expand_ladders

(* A factor and the logical index its ladder is written at: its own if that is a literal, else a representative of
   the index [symbolic], and a helper dispatches on the index. *)
type member = { factor : Qec_ast.lfactor; index : int; symbolic : idx option }

(* A workspace group of a merge and its width, once something has asked for it *)
type workspace = (string * int) option ref

type t = {
  e : env;
  merge : Qec_ast.merged_blk;
  rounds : int;
  round : string; (* the loop variable of the rounds *)
  helper : qubit;
  c0 : qubit; (* the two check qubits of a round *)
  c1 : qubit;
  outcome : int -> band; (* the two outcome bits of a round *)
  members : member list; (* the fixed factors *)
  fan_calls : workspace; (* `fan-ladders`: of the calls of the fanned helpers, each returns it to |0> *)
  literal_fans : workspace; (* `fan-literals`: of the fan trees written inline *)
}

let reserve c (workspace : workspace) name width =
  let group, width =
    match !workspace with Some (g, w) -> (g, max w width) | None -> (fresh c.e name, width)
  in
  workspace := Some (group, width);
  group

(* The workspace is defined before the loop of rounds. *)
let with_workspace (workspace : workspace) rounds =
  match !workspace with Some (g, w) -> seq (Def (g, Lit w, GPhys)) rounds | None -> rounds

let row c (f : Qec_ast.lfactor) index = factor_row (factor_code c.e f) f.lkind index

(* The gates of a factor's row: each site's controlled gate and qubit, and whether the row is negative *)
let row_gates c f index =
  let row = row c f index in
  (List.map (fun (q, p) -> (ctrl_gate p, block_qubit c.e f q)) row.Code.sites, row.Code.negative)

let controlled ctl gates = List.map (fun (g, q) -> Op (G2 (g, ctl, q))) gates
let sign ctl negative = if negative then [ Op (G1 ("Z", ctl)) ] else []

(* The ladder of a factor at a literal index, inline *)
let ladder c ~ctl f index =
  let gates, negative = row_gates c f index in
  seq_all (controlled ctl gates @ sign ctl negative)

(* The ladder of a factor at a symbolic index: a call of the representative helper with the check qubit and the
   block *)
let dispatch c (f : Qec_ast.lfactor) index =
  check_family c.e f;
  let port = is_port f in
  let code = factor_code c.e f in
  let check = match c.c0 with QG (g, x) -> fold (Add (Var (base_var g), x)) | _ -> assert false in
  let width = if !fan_ladders then fan_width code f.lkind else 1 in
  if width > 1 then begin
    let name = fan_name ?tag:(code_tag code) f.lkind ~port in
    need_helper (lazy (fan_helper code f.lkind ~port)) name;
    let workspace = reserve c c.fan_calls "fanw" width in
    Call (name, [ index; check; block_base c.e f; Var (base_var workspace) ])
  end
  else begin
    let name = ladder_name ?tag:(code_tag code) f.lkind ~port in
    need_helper (lazy (ladder_helper code f.lkind ~port)) name;
    Call (name, [ index; check; block_base c.e f ])
  end

(* The fixed factors at their indices.  A symbolic factor's representative is distinct from that of every other
   symbolic factor on a syntactically equal block, so the simulated product is not the identity (P0 P0 = I). *)
let members_of (e : env) (target : Qec_ast.ltarget) : member list =
  let used = ref [] in
  let member (f : Qec_ast.lfactor) =
    match fold f.logical with
    | Lit index -> { factor = f; index; symbolic = None }
    | l ->
        let key =
          (is_port f, (if e.families = None then "" else f.lfam), Polynomial_forms.canon_key f.patch)
        in
        let index = List.length (List.filter (( = ) key) !used) in
        used := key :: !used;
        if index >= (factor_code e f).Code.k then
          refuse "`%s`: a merge names more symbolic factors on one block than the code has logical qubits"
            e.unit_name;
        { factor = f; index; symbolic = Some l }
  in
  List.map member target

let dispatched c = List.exists (fun m -> m.symbolic <> None) c.members

(* `fan-literals`: in a merge that dispatches a symbolic factor, a literal factor whose row the fan tree shortens
   is measured by the fan tree inline, on a workspace of its own (not that of the fan calls, which nothing else may
   touch).  The certificate carries the same tree, so C2 simulates what is emitted.  A merge of literal factors
   only is left to the cat check or the inline ladder. *)
let fanned c m =
  !fan_literals && !fan_ladders && dispatched c && m.symbolic = None
  && fan_size (List.length (row c m.factor m.index).Code.sites) > 1

let inline_fan c m =
  let row = row c m.factor m.index in
  let group = reserve c c.literal_fans "fanl" (fan_size (List.length row.Code.sites)) in
  fan_tree ~ctl:c.c0 ~cw:(fun i -> QG (group, Lit i)) ~site:(block_qubit c.e m.factor) row

let literal_ladder c m = if fanned c m then inline_fan c m else ladder c ~ctl:c.c0 m.factor m.index

(* ---- A parametric family (`* PROD v from lo to hi if mask . F`) ---- *)

(* The same check also carries the ladder of every member whose mask is 1 (one joint check).  The member at [at]:
   its factor, its literal index (None: a symbolic index, which a helper dispatches on), and its mask *)
let family_member (fn : Qec_ast.fan) (at : idx) =
  let sub e = fold (subst_idx [ (fn.fbinder, at) ] e) in
  let f = { fn.ffactor with patch = sub fn.ffactor.patch; logical = sub fn.ffactor.logical } in
  let index = match fold f.logical with Lit j -> Some j | _ -> None in
  (f, index, sub fn.fmask)

let family_ladder c (fn : Qec_ast.fan) =
  let v = fresh c.e "rv_fan" in
  let f, index, _ = family_member fn (Var v) in
  let ladder = match index with Some j -> ladder c ~ctl:c.c0 f j | None -> dispatch c f f.logical in
  For (v, fn.flo, fn.fhi, member_present c.e fn (Var v) ladder)

(* ---- The rounds ---- *)

(* The ladder of every factor, those of a family after the fixed ones *)
let ladders c =
  let fixed =
    List.map
      (fun m -> match m.symbolic with None -> literal_ladder c m | Some l -> dispatch c m.factor l)
      c.members
  in
  fixed @ match c.merge.mfan with None -> [] | Some fn -> [ family_ladder c fn ]

let rounds c ladders =
  let round =
    [ Op (G1 ("H", c.c0)) ]
    @ ladders
    @ [
        Op (G2 ("CNOT", c.c0, c.helper));
        Op (Meas (Sys_ast.BX, c.c0, c.outcome 0));
        Op (G1 ("H", c.c1));
        Op (G2 ("CNOT", c.c1, c.helper));
        Op (Meas (Sys_ast.BX, c.c1, c.outcome 1));
      ]
  in
  For (c.round, Lit 0, Lit c.rounds, seq_all round)
