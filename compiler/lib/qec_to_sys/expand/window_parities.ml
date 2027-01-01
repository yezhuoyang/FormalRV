(* The parities of a window: which records give a product, and the frames that a window leaves. *)

open Gexpr
open Sysc_ir
open Expand_env
open Expand_operands
open Expand_ladders
open Window_slots

(* the extracted window whose syndrome band this is *)
let window_of_syndrome (e : env) (b : Qec_ast.band) : (string * window) option =
  Hashtbl.fold
    (fun (u, n) w acc ->
      match (acc, w.w_syn) with
      | None, Some (_, s)
        when u = e.unit_name && lit_eq s.Qec_ast.lo b.Qec_ast.lo && lit_eq s.Qec_ast.hi b.Qec_ast.hi ->
          Some (n, w)
      | _ -> acc)
    windows None

(* the bits named an odd number of times, ascending (a row named twice cancels): one sort, not a count per bit
   (a window's product reads thousands of LP24 rows) *)
let odd_bits (bits : int list) : int list =
  let rec go acc = function
    | [] -> List.rev acc
    | x :: rest ->
        let rec skip n = function y :: r when y = x -> skip (n + 1) r | r -> (n, r) in
        let n, r = skip 1 rest in
        go (if n mod 2 = 1 then x :: acc else acc) r
  in
  go [] (List.sort compare bits)

let mask_tables = ref 0

(* a listing table per content: a window's products of one shape read rows in one pattern *)
let table_by_content : (string, string) Hashtbl.t = Hashtbl.create 64

let content_table (prefix : string) (values : int array) : string =
  let content = prefix ^ ":" ^ String.concat "," (Array.to_list (Array.map string_of_int values)) in
  match Hashtbl.find_opt table_by_content content with
  | Some name -> name
  | None ->
      incr mask_tables;
      let name = Printf.sprintf "%s%d" prefix !mask_tables in
      Sys_ast.register_table name values;
      Hashtbl.replace table_by_content content name;
      name

(* The XOR of the bits at the given offsets of one register band, into `dst`.  A parity's band list is a
   conjunction of the bands' parities (Qec_ast.ParityRec), so a set of scattered bits is never a list of one-bit
   bands: a run is one band; a set dense in its hull a masked parity over the hull, the 0/1 mask a listing table
   (design 3.5, "use the masked form"); a sparse set (a product reading rows of two distant slots, a frame row reading
   the ancilla of every port) a parity over its offsets, read from a table, so no table spans the hull. *)
(* [sparse]: never the masked form (a slot-major window's outcome, whose bits lie a slot's band apart: its hull
   would be read in one frame update) *)
let parity_of_bits ?(sparse = false) (e : env) ~(at : idx -> idx -> band) (bits : int list) (dst : band) :
    prog =
  match odd_bits bits with
  | [] -> refuse "%s: a window parity reads no bit" e.unit_name
  | lo :: _ as bits ->
      let hi = List.fold_left max lo bits in
      let n = hi - lo + 1 and m = List.length bits in
      if n = m then Op (Parity (fresh e "rv_parity", Lit 1, Lit 1, [ at (Lit lo) (Lit n) ], dst, Lit n))
      else if n <= (4 * m) + 64 && not sparse then begin
        let mask = Array.make n 0 in
        List.iter (fun k -> mask.(k - lo) <- 1) bits;
        let name = content_table "surgeryMask" mask in
        let v = fresh e "rv_parity" in
        Op (Parity (v, Lit n, Arr (name, Var v), [ at (fold (Add (Lit lo, Var v))) (Lit 1) ], dst, Lit n))
      end
      else begin
        let name = content_table "surgeryOffs" (Array.of_list (List.map (fun k -> k - lo) bits)) in
        let v = fresh e "rv_parity" in
        Op (Parity (v, Lit m, Lit 1, [ at (fold (Add (Lit lo, Arr (name, Var v)))) (Lit 1) ], dst, Lit m))
      end

(* A window frame row's frames: under a guard on the row's record, one call per logical of the unconditional
   logical-frame helper (frame_helper with no reads), whose alternatives hold the code's logical rows once per code
   and letter.  Written site by site, one LP24 window's rows are 4.7M frame sites. *)
let window_frame_calls (e : env) (cond : band) (tgt : Qec_ast.ltarget) : prog =
  Guard
    ( [ cond ],
      seq_all
        (List.map
           (fun (f : Qec_ast.lfactor) ->
             check_family e f;
             let port = is_port f in
             let code = factor_code e f in
             let name = frame_name ?tag:(code_tag code) f.Qec_ast.lkind ~port [] in
             need_helper (lazy (frame_helper code f.Qec_ast.lkind ~port [])) name;
             Call (name, [ fold f.Qec_ast.logical; block_base e f ]))
           tgt) )

(* The rows a product's outcome reads, multiplied: the declared product on the bound blocks, sign
   included, with no ancilla or bridge support.  Re-derived from the rows this lowering emits and the
   statement's targets (the certificate checks the part's algebra; this checks the lowering's indices). *)
(* a logical's row product on its code, per (code, letter, logical): a window's products name the same few *)
let logical_products : (string * Qppm_ast.pkind * int, Surgery_algebra.ps) Hashtbl.t = Hashtbl.create 64

(* [slot_of_block]: the window's slot of each bound block, built once per window (window_slot_of_block) *)
let window_slot_of_block (w : window) : (string * string, int) Hashtbl.t =
  let t = Hashtbl.create (2 * Array.length w.w_slots) in
  Array.iteri
    (fun i (x : window_slot) ->
      Hashtbl.replace t (x.ws_factor.Qec_ast.lfam, pp (fold x.ws_factor.Qec_ast.patch)) i)
    w.w_slots;
  t

let check_window_product (e : env) (wname : string) (w : window)
    (slot_of_block : (string * string, int) Hashtbl.t) (j : int) (target : Qec_ast.ltarget) (bits : int list)
    =
  (* Pauli strings kept sparse (qubit key -> (x, z), phase i^e), multiplied site by site as
     Surgery_algebra.add_letter does: the cost is the rows read, not the window's qubits.  A key is an int: data
     qubit q of slot sl is sl * 2^32 + q, part ancilla a is 2^60 + a, bridge site b is 2^61 + b. *)
  let product () : (int, bool * bool) Hashtbl.t * int ref = (Hashtbl.create 64, ref 0) in
  let data_key sl q = (sl lsl 32) lor q and support = 1 lsl 60 in
  let mul_site (tbl, e4) key (l : Code.pauli) =
    let x, z = Option.value ~default:(false, false) (Hashtbl.find_opt tbl key) in
    let x', z', de =
      match l with
      | Code.PX -> (not x, z, if z then 2 else 0)
      | Code.PZ -> (x, not z, 0)
      | Code.PY -> (not x, not z, 1 + if z then 2 else 0)
    in
    e4 := (!e4 + de) land 3;
    if x' || z' then Hashtbl.replace tbl key (x', z') else Hashtbl.remove tbl key
  in
  let got = product () in
  let nslots = Array.length w.w_slots in
  let slot_of_row k =
    let lo = ref 0 and hi = ref (nslots - 1) in
    while !lo < !hi do
      let mid = (!lo + !hi + 1) / 2 in
      if w.w_slots.(mid).ws_roff <= k then lo := mid else hi := mid - 1
    done;
    !lo
  in
  List.iter
    (fun k ->
      if k < 0 || k >= w.w_rows then
        refuse "%s: window `%s`: product %d reads row %d of a round of %d rows (a lowering index error)"
          e.unit_name wname j k w.w_rows;
      let sl = slot_of_row k in
      let x = w.w_slots.(sl) in
      let h = slot_row x (k - x.ws_roff) in
      let key i =
        if i < x.ws_n then data_key sl i
        else if i < x.ws_n + x.ws_part.Qec_ast.pancilla then support lor (x.ws_aoff + i - x.ws_n)
        else 2 * support lor x.ws_bsites.(i - x.ws_n - x.ws_part.Qec_ast.pancilla)
      in
      List.iter (fun (i, l) -> mul_site got (key i) l) h.Code.sites;
      if h.Code.negative then snd got := (!(snd got) + 2) land 3)
    bits;
  let want = product () in
  List.iter
    (fun (f : Qec_ast.lfactor) ->
      let sl =
        match Hashtbl.find_opt slot_of_block (f.Qec_ast.lfam, pp (fold f.Qec_ast.patch)) with
        | Some i -> i
        | None -> refuse "%s: window `%s`: product %d names a block no slot binds" e.unit_name wname j
      in
      let l =
        match fold f.Qec_ast.logical with
        | Lit l -> l
        | _ -> refuse "%s: window `%s`: a symbolic logical index" e.unit_name wname
      in
      let x = w.w_slots.(sl) in
      let code = factor_code e x.ws_factor in
      let one =
        match Hashtbl.find_opt logical_products (code.Code.name, f.Qec_ast.lkind, l) with
        | Some o -> o
        | None ->
            let o = Surgery_algebra.product_of_rows x.ws_n code [ (f.Qec_ast.lkind, l) ] in
            Hashtbl.replace logical_products (code.Code.name, f.Qec_ast.lkind, l) o;
            o
      in
      (* want := want * one: the phase of `one`, then its letters site by site (X before Z at a
         qubit: i^e X^x Z^z) *)
      snd want := (!(snd want) + one.Surgery_algebra.e) land 3;
      for q = 0 to x.ws_n - 1 do
        let gx = Surgery_algebra.get one.Surgery_algebra.x q
        and gz = Surgery_algebra.get one.Surgery_algebra.z q in
        if gx || gz then begin
          let key = data_key sl q in
          if gx then mul_site want key Code.PX;
          if gz then mul_site want key Code.PZ
        end
      done)
    target;
  Hashtbl.iter
    (fun key _ ->
      if key >= support then
        refuse
          "%s: window `%s`: the rows product %d reads leave ancilla or bridge support (a lowering index \
           error)"
          e.unit_name wname j)
    (fst got);
  let same =
    !(snd got) = !(snd want)
    && Hashtbl.length (fst got) = Hashtbl.length (fst want)
    && Hashtbl.fold (fun k v ok -> ok && Hashtbl.find_opt (fst want) k = Some v) (fst got) true
  in
  if not same then
    refuse
      "%s: window `%s`: the rows product %d reads do not multiply to its declared product (a lowering index \
       error)"
      e.unit_name wname j

let reset () =
  mask_tables := 0;
  Hashtbl.reset table_by_content;
  Hashtbl.reset logical_products
