(* The decode of a window's syndrome, and the outcome of every product: the parity of the last round's rows that its
   `gives` rows name. *)

open Gexpr
open Sysc_ir
open Expand_env
open Window_slots
open Window_parities

(* The rows of a round that product [j] reads, by the `gives` rows it names, (slot, index) each *)
let rows_of_product (e : env) ~(wname : string) (w : window) (j : int) (gives : (int * int) list) : int list =
  let of_row (slot, g) =
    if slot < 0 || slot >= Array.length w.w_slots then
      refuse "%s: window `%s`: product %d names slot %d" e.unit_name wname j slot;
    let x = w.w_slots.(slot) in
    let row = function
      | Qec_ast.PrGives (g', negative, _, news, checks) when g' = g -> Some (negative, news, checks)
      | _ -> None
    in
    match List.find_map row x.ws_part.prows with
    | None ->
        refuse "%s: window `%s`: product %d names gives[%d] of part `%s`, which has none" e.unit_name wname j
          g x.ws_part.pname
    | Some (true, _, _) ->
        refuse
          "%s: window `%s`: product %d uses a signed gives row; a constant flip of a record has no .sysprog \
           form yet"
          e.unit_name wname j
    | Some (false, news, checks) ->
        List.map (( + ) x.ws_roff) checks @ List.map (fun i -> x.ws_roff + x.ws_checks + i) news
  in
  (* a row named twice cancels *)
  let rows = odd_bits (List.concat_map of_row gives) in
  if rows = [] then refuse "%s: window `%s`: product %d reads no row" e.unit_name wname j;
  if j < 0 || j >= List.length w.w_targets then
    refuse "%s: window `%s`: product %d has no target" e.unit_name wname j;
  rows

(* Where row [k] of the last of [rounds] rounds lies in the slot-major band: its slot's start, the slot's earlier rounds,
   its index in the slot *)
let slot_major_bit (w : window) ~(rounds : int) (k : int) : int =
  let holds (x : window_slot) = x.ws_roff <= k && k < x.ws_roff + window_slot_rows x in
  let x = List.find holds (Array.to_list w.w_slots) in
  (x.ws_roff * rounds) + ((rounds - 1) * window_slot_rows x) + (k - x.ws_roff)

(* The decode of the syndrome band: one job, or one per slot where the band is laid out slot by slot *)
let syndrome_decodes (w : window) ~(slot_major : int option) (rounds : idx) (syndrome : Qec_ast.band) :
    prog list =
  let decode lo length = Op (Decode (rounds, [ BQ (Syn, lo, length) ], None)) in
  match slot_major with
  | None -> [ decode syndrome.lo (width_of syndrome) ]
  | Some count ->
      let job x =
        decode (fold (Add (syndrome.lo, Lit (x.ws_roff * count)))) (Lit (count * window_slot_rows x))
      in
      Array.to_list (Array.map job w.w_slots)

(* [joint_split]: the split that follows decodes the syndrome with its readout, so only the outcomes are written *)
let decode_window ?(joint_split = false) (e : env) (rounds : idx) (wname : string) (w : window) : prog =
  if w.w_graph <> None && not joint_split then
    refuse "%s: graph window `%s` requires adjacent syndrome decode, outcome decode and split" e.unit_name
      wname;
  let extracted, syndrome = Option.get w.w_syn in
  if not (lit_eq extracted rounds) then
    refuse "%s: window `%s` is decoded over %s rounds, extracted over %s" e.unit_name wname (pp rounds)
      (pp extracted);
  if w.w_decoded then refuse "%s: window `%s` decoded twice" e.unit_name wname;
  w.w_decoded <- true;
  let slot_major =
    match fold extracted with
    | Lit n when slot_major_windows (Array.length w.w_slots) extracted -> Some n
    | _ -> None
  in
  let slot_of_block = window_slot_of_block w and targets = Array.of_list w.w_targets in
  let last = fold (Mul (Sub (extracted, Lit 1), Lit w.w_rows)) in
  let outcome (j, gives) =
    let rows = rows_of_product e ~wname w j gives in
    check_window_product e wname w slot_of_block j targets.(j) rows;
    let out = BQ (Rec, fold (Add (w.w_out.lo, Lit j)), Lit 1) in
    match slot_major with
    | None ->
        parity_of_bits e ~at:(fun k len -> BQ (Syn, fold (Add (syndrome.lo, Add (last, k))), len)) rows out
    | Some rounds ->
        parity_of_bits ~sparse:true e
          ~at:(fun k len -> BQ (Syn, fold (Add (syndrome.lo, k)), len))
          (List.map (slot_major_bit w ~rounds) rows)
          out
  in
  let products =
    List.filter_map (function Qec_ast.SrProduct (j, l) -> Some (j, l) | _ -> None) w.w_sys.srows
  in
  let decodes = if joint_split then [] else syndrome_decodes w ~slot_major rounds syndrome in
  seq_all (decodes @ List.map outcome products)
