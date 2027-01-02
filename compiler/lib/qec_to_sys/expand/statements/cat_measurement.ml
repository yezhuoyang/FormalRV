(* P2 expand, a cat-state measurement (docs/design/CAT_STATE_BLOCKS_PROPOSAL.md, A).

   `CAT W = catmeasure P0 & P1 .. on F[e] with ancilla[..) rounds=R -> c[..) ..`: R cycles; in each, every product's
   cat cycle (`Sysc_cat_measure.cycle`) and then one round of the block's checks (the block's round helper, as a
   re-encoding calls it). After the cycles: the decode of the block's syndrome, the decode of the cats' bits, and
   for each product its outcome bit, the parity of the last cycle's value bits.

   The cat qubits of a cycle are requested by it, so the statement's ancilla band is only checked for its width,
   2 W a product. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Round_helpers
open Expand_maintenance
open Cat_parts

(** A product as its cycles measure it: its parts, and the group of its cat's bits. *)
type measured = { parts : Sysc_cat_measure.part list; bits : string }

(* The ancilla qubits the statement names: two for a qubit of a cat, and two for a stitch. *)
let ancillas ~(stitch : int) (products : part list list) : int =
  List.fold_left
    (fun n parts ->
      List.fold_left (fun n p -> n + (2 * p.side.decl.Qec_ast.cweight)) n parts
      + if List.length parts = 2 then 2 * stitch else 0)
    0 products

(* The cat of a part is as wide as its widest representative. [via]: `catmeasure ... via frame`, each part's cat as
   wide as its declaration's weight, the bound of the representative the block's run-time frame selects (its sites
   are the catalog's representative of the product as written, so the coupling's qubits are those of the
   frame-free product). *)
let cat_part (e : env) ~(via : bool) ({ side; cases } : part) : Sysc_cat_measure.part =
  {
    Sysc_cat_measure.w =
      List.fold_left
        (fun m (_, (r : Qec_ast.cat_row)) -> max m (List.length r.Qec_ast.cgphysical))
        (if via then side.decl.Qec_ast.cweight else 1)
        cases;
    alternatives =
      List.map
        (fun (present, (r : Qec_ast.cat_row)) ->
          {
            Sysc_cat_measure.present;
            negative = r.Qec_ast.cgnegative;
            sites =
              List.map
                (fun (l, q) -> (block_qubit e side.anchor q, Surgery_algebra.code_pauli l))
                r.Qec_ast.cgphysical;
          })
        cases;
  }

(** One block's rounds of checks: its syndrome, the round of a cycle, and the decode after the cycles. *)
type block_rounds = { syndrome : prog; round : prog; decode : prog }

(* Each block's round of cycle [cycle], into fresh syndrome bits. The rounds of one cycle work in one frame, a cycle
   after another: the allocations of a cycle then lie within its pitch. *)
let block_rounds (e : env) ~(rounds : idx) ~(cycle : string) ~(work : string) (sides : side list) :
    block_rounds list =
  let checks_of sides = List.fold_left (fun n s -> n + Code.check_count s.code) 0 sides in
  let pitch = checks_of sides in
  List.mapi
    (fun i { anchor; code; _ } ->
      let checks = Code.check_count code in
      let before = checks_of (List.filteri (fun j _ -> j < i) sides) in
      let helper = round_helper_name ?code:(code_tag code) ~port:(is_port anchor) None in
      use_helper e helper;
      let syn = fresh e "s" in
      {
        syndrome = IDef (syn, fold (Mul (rounds, Lit checks)), Syn);
        round =
          Call
            ( helper,
              [
                block_base e anchor;
                fold (Add (Var (base_var work), Add (Mul (Var cycle, Lit pitch), Lit before)));
                fold (Add (Var (base_var syn), Mul (Var cycle, Lit checks)));
              ] );
        decode = decode_jobs ~per:checks e rounds syn (Lit 0);
      })
    sides

(* Record [i] of the band [out] is the parity of [read at trip], over [trips] trips that read [width] bits. *)
let record_parity (e : env) (out : Qec_ast.band) ~(trips : idx) ~(width : idx) (i : int) (read : idx -> band)
    : prog =
  let v = fresh e "rv_parity" in
  Op (Parity (v, trips, Lit 1, [ read (Var v) ], BQ (Rec, fold (Add (out.Qec_ast.lo, Lit i)), Lit 1), width))

let expand (e : env) ~(via : bool) ~(cats : string list) ~(wname : string) ~(products : Qec_ast.ltarget list)
    ~(blocks : (string * idx) list) ~(stitch : int) ~(anc : Qec_ast.band) ~(rounds : idx)
    ~(out : Qec_ast.band) : prog =
  let where = Printf.sprintf "%s: catmeasure `%s`" e.unit_name wname in
  let sides = Cat_parts.sides e ~where ~cats ~blocks products in
  let verify = Cat_parts.verification ~where sides in
  let products = List.map (Cat_parts.of_product e ~where sides) products in
  Cat_parts.check_together ~where products;
  let count = List.length products in
  let on_two = List.length (List.filter (fun parts -> List.length parts = 2) products) in
  if on_two > 0 && stitch < 1 then refuse "%s: a product on two blocks needs `stitch=K`" where;
  if on_two = 0 && stitch <> 0 then refuse "%s: `stitch=` without a product on two blocks" where;
  require_width "catmeasure ancilla band" anc (Lit (ancillas ~stitch products));
  require_width "catmeasure outcome band" out (Lit (count + on_two));
  let pre = release_held e in
  let parts = List.map (List.map (cat_part e ~via)) products in
  let v = fresh e "rv_catround" in
  let measured = List.map (fun parts -> { parts; bits = fresh e "catbits" }) parts in
  let cycles =
    List.map
      (fun { parts; bits } ->
        Sysc_cat_measure.cycle ~fresh:(fresh e) ~when_present:(when_present e) ~verify ~stitch ~parts ~bits
          ~at:(Var v))
      measured
  in
  let work = fresh e "w" in
  let blocks = block_rounds e ~rounds ~cycle:v ~work sides in
  let pitch = List.fold_left (fun n s -> n + Code.check_count s.code) 0 sides in
  let bits_of parts = fold (Mul (rounds, Lit (Sysc_cat_measure.bits_per_cycle ~verify ~stitch parts))) in
  let last = fold (Sub (rounds, Lit 1)) in
  let outcomes =
    List.mapi
      (fun j { parts; bits } ->
        record_parity e out ~trips:(Lit 1)
          ~width:(Lit (2 * Sysc_cat_measure.weight parts))
          j
          (fun _ -> Sysc_cat_measure.value_bits ~verify ~stitch ~parts ~bits ~at:last))
      measured
  in
  (* the stitches of a product on two blocks: the parity of the first pair, over the cycles *)
  let flips =
    List.mapi
      (fun s { parts; bits } ->
        record_parity e out ~trips:rounds
          ~width:(fold (Mul (rounds, Lit 2)))
          (count + s)
          (fun at -> Sysc_cat_measure.stitch_bits ~verify ~stitch ~parts ~bits ~at))
      (List.filter (fun m -> Sysc_cat_measure.stitched m.parts) measured)
  in
  seq pre
    (seq_all
       ((Def (work, fold (Mul (rounds, Lit pitch)), GFrame) :: List.map (fun b -> b.syndrome) blocks)
       @ List.map (fun { parts; bits } -> IDef (bits, bits_of parts, Syn)) measured
       @ [ For (v, Lit 0, rounds, seq_all (cycles @ List.map (fun b -> b.round) blocks)) ]
       @ List.map (fun b -> b.decode) blocks
       @ List.map
           (fun { parts; bits } -> Op (Decode (rounds, [ BI (bits, Lit 0, bits_of parts) ], None)))
           measured
       @ outcomes @ flips))
