(* The physical cycles of a cat-state measurement (docs/design/CAT_STATE_BLOCKS_PROPOSAL.md, A), as
   system operations. One cycle of one product, on fresh qubits (every register is requested by the
   cycle and released at its end). A product has a part on one block or on two; for each part, with
   a cat state of W qubits:

     1. the cat state: H on the first qubit, then the doubling layers of CNOT gates;
     2. `verify` rounds: a fresh bank qubit a link, in |+>, CZ onto the two cat qubits of its link,
        read in X: the parity Z_i Z_(i+1) of the cat;
     3. the cat is moved to W fresh qubits by one layer of CNOT gates and its old qubits are read in X
        (the leakage and loss check of the Walking Cat architecture, arXiv:2604.19481, Algorithm
        "Even-weight cat state verification");
   then, for a product on two blocks,
     4. the stitch (the same paper, Algorithm "Stitching two cat states"): K Bell pairs, pair l with
        one qubit beside cat qubit l of each part; a CZ from each Bell qubit onto its cat qubit, and
        both read in X. The parity of a pair's two bits is Z Z across the two cats, the same for every
        pair. On parity 1 the two cats are one cat with the first part's qubits flipped: the coupling
        then leaves the first part's representative on the data, which the caller records;
   and for each part again,
     5. one controlled Pauli from cat qubit i onto the i-th site of the representative; a negative
        representative puts a Z on the first cat qubit;
     6. the cat is read in X.

   The value of the product in a cycle is the parity of the bits of 3 and 6 of its parts. A rejected
   cat (a nonzero bit of 2, unequal parities in 4) is not repeated: the cycles are a fixed number,
   and their bits are decoded together. Entry points: [cycle], [bits_per_cycle], [value_bits],
   [stitch_bits]. *)
open Gexpr
open Sysc_ir

(* One representative a part may be measured through: its 0/1 presence at the point (a
   compile-time index expression; 1 for a product of literal logical qubits), its sign and its
   sites in the order the cat qubits couple to them. *)
type alternative = { present : idx; negative : bool; sites : (qubit * Code.pauli) list }

(* The part of a product on one block: the weight of its cat state, and its representatives. *)
type part = { w : int; alternatives : alternative list }

let ctrl_gate = function Code.PX -> "CNOT" | Code.PZ -> "CZ" | Code.PY -> "CY"
let weight (parts : part list) = List.fold_left (fun n p -> n + p.w) 0 parts
let stitched (parts : part list) = List.length parts = 2

(* A cycle's bits, in order: the link bits of every part (a cat of one qubit has no link), the bits
   of the stitch, then the bits of the moves and of the readouts, which are the value's. *)
let links ~verify (p : part) = if p.w < 2 then 0 else verify * p.w
let link_bits ~verify parts = List.fold_left (fun n p -> n + links ~verify p) 0 parts
let pair_bits ~stitch parts = if stitched parts then 2 * stitch else 0

(** Bits a product writes in one cycle. *)
let bits_per_cycle ~verify ~stitch (parts : part list) =
  link_bits ~verify parts + pair_bits ~stitch parts + (2 * weight parts)

(** The bits of cycle [at] whose parity is the product's value there: the moves' and the readouts'. *)
let value_bits ~verify ~stitch ~(parts : part list) ~(bits : string) ~(at : idx) : band =
  BI
    ( bits,
      fold
        (Add
           ( Mul (at, Lit (bits_per_cycle ~verify ~stitch parts)),
             Lit (link_bits ~verify parts + pair_bits ~stitch parts) )),
      Lit (2 * weight parts) )

(** The two bits of the first Bell pair of cycle [at]: their parity is the stitch's. *)
let stitch_bits ~verify ~stitch ~(parts : part list) ~(bits : string) ~(at : idx) : band =
  BI
    ( bits,
      fold (Add (Mul (at, Lit (bits_per_cycle ~verify ~stitch parts)), Lit (link_bits ~verify parts))),
      Lit 2 )

(** Cycle [at] of one product. [fresh] names a group or a loop binder; [when_present] runs a body under a 0/1
    presence. *)
let cycle ~(fresh : string -> string) ~(when_present : idx -> prog -> prog) ~verify ~stitch
    ~(parts : part list) ~(bits : string) ~(at : idx) : prog =
  if parts = [] || List.length parts > 2 then
    refuse "a cat-state measurement has a part on one block or on two";
  if stitched parts && stitch < 1 then refuse "a product on two blocks is stitched by at least one Bell pair";
  List.iter
    (fun p ->
      if p.w < 1 then refuse "a cat state has weight at least 1";
      List.iter
        (fun a ->
          if List.length a.sites > p.w then
            refuse "a representative of weight %d does not fit a cat state of weight %d" (List.length a.sites)
              p.w)
        p.alternatives)
    parts;
  let per = bits_per_cycle ~verify ~stitch parts in
  let bit (off : idx) = BI (bits, fold (Add (Mul (at, Lit per), off)), Lit 1) in
  let over w (body : idx -> prog) =
    let v = fresh "rv_cat" in
    For (v, Lit 0, Lit w, body (Var v))
  in
  (* where the bits of each part start: its links, its move, its readout *)
  let earlier k = List.filteri (fun i _ -> i < k) parts in
  let moves = link_bits ~verify parts + pair_bits ~stitch parts in
  let named =
    List.mapi
      (fun k p -> (p, weight (earlier k), link_bits ~verify (earlier k), fresh "cat", fresh "catm"))
      parts
  in
  (* 1 to 3 for one part *)
  let prepared (p, off, linked, cat, moved) =
    let w = p.w in
    (* the doubling layers; layer l copies qubit i < 2^l onto qubit i + 2^l *)
    let rec layers l acc =
      let span = 1 lsl l in
      if span >= w then List.rev acc
      else
        let count = min span (w - span) in
        let v = fresh "rv_cat" in
        layers (l + 1)
          (For (v, Lit 0, Lit count, Op (G2 ("CNOT", QG (cat, Var v), QG (cat, fold (Add (Var v, Lit span))))))
          :: acc)
    in
    let prepare = Op (G1 ("H", QG (cat, Lit 0))) :: layers 0 [] in
    (* the links; a cat of one qubit has none *)
    let verification =
      if verify = 0 || w < 2 then []
      else begin
        let r = fresh "rv_catv" and bank = fresh "catv" in
        (* the link of bank qubit i is cat qubits i and i + 1, the last one's the last and the first;
           written without a remainder, so that the layer's gates are seen to be on different qubits *)
        [
          For
            ( r,
              Lit 0,
              Lit verify,
              seq_all
                [
                  Def (bank, Lit w, GPhys);
                  over w (fun i -> Op (G1 ("H", QG (bank, i))));
                  over w (fun i -> Op (G2 ("CZ", QG (bank, i), QG (cat, i))));
                  over (w - 1) (fun i -> Op (G2 ("CZ", QG (bank, i), QG (cat, fold (Add (i, Lit 1))))));
                  Op (G2 ("CZ", QG (bank, Lit (w - 1)), QG (cat, Lit 0)));
                  over w (fun i ->
                      Op
                        (Meas
                           ( Sys_ast.BX,
                             QG (bank, i),
                             bit (fold (Add (Lit linked, Add (Mul (Var r, Lit w), i)))) )));
                ] );
        ]
      end
    in
    let move =
      [
        Def (moved, Lit w, GPhys);
        over w (fun i -> Op (G2 ("CNOT", QG (cat, i), QG (moved, i))));
        over w (fun i -> Op (Meas (Sys_ast.BX, QG (cat, i), bit (fold (Add (Lit (moves + (2 * off)), i))))));
      ]
    in
    [ Def (cat, Lit w, GPhys) ] @ prepare @ verification @ move
  in
  (* 4 *)
  let stitching =
    match named with
    | [ (p0, _, _, _, m0); (p1, _, _, _, m1) ] ->
        let bell = fresh "catb" and l = fresh "rv_catb" in
        let b side = QG (bell, fold (Add (Mul (Var l, Lit 2), Lit side))) in
        (* pair l beside cat qubit l; a cat narrower than the stitch takes several pairs on a qubit *)
        let beside (p : part) moved =
          QG (moved, if stitch <= p.w then Var l else fold (Mod (Var l, Lit p.w)))
        in
        let read side =
          Op
            (Meas
               ( Sys_ast.BX,
                 b side,
                 bit (fold (Add (Lit (link_bits ~verify parts + side), Mul (Var l, Lit 2)))) ))
        in
        [
          Def (bell, Lit (2 * stitch), GPhys);
          For
            ( l,
              Lit 0,
              Lit stitch,
              seq_all
                [
                  Op (G1 ("H", b 0));
                  Op (G2 ("CNOT", b 0, b 1));
                  Op (G2 ("CZ", b 0, beside p0 m0));
                  Op (G2 ("CZ", b 1, beside p1 m1));
                  read 0;
                  read 1;
                ] );
        ]
    | _ -> []
  in
  (* 5: the coupling, one alternative at most *)
  let couple (p, _, _, _, moved) =
    List.map
      (fun (a : alternative) ->
        when_present a.present
          (seq_all
             (List.mapi (fun k (site, letter) -> Op (G2 (ctrl_gate letter, QG (moved, Lit k), site))) a.sites
             @ if a.negative then [ Op (G1 ("Z", QG (moved, Lit 0))) ] else [])))
      p.alternatives
  in
  (* 6: the readout *)
  let readout (p, off, _, _, moved) =
    over p.w (fun i ->
        Op (Meas (Sys_ast.BX, QG (moved, i), bit (fold (Add (Lit (moves + (2 * off) + p.w), i))))))
  in
  seq_all (List.concat_map prepared named @ stitching @ List.concat_map couple named @ List.map readout named)
