(* Options that reorder or cut a loop before its windows are built, on whole stages (see lp_windows.ml).  With
   `commuting-groups` a loop whose trips share a word (a table write: a fan-out from each address's line onto the set bits
   of its word) is cut into the loops of its groups, the first measurements are a window, and the stage comparison takes
   the products and frames of one letter on the word in any order; a stage with two operations of different letters
   exchanged is refused.  With `data-first` the groups of a trip are put in the order data, off the data, frame updates:
   the second product of a wire comes before the frame update of the first where the two have one Pauli letter, and stays
   after it where they have two.  With `source-stores` a loop whose trips share a wire and store an outcome each in a
   source cell of their own is cut by `commuting-groups` as well; one whose trips read a cell another trip stores is
   not. *)

open Formalrv_compile
open Lp_window_stages

(* where the occurrence number [n] of [sub] starts *)
let nth text sub n =
  let m = String.length sub in
  let rec go i left =
    if i + m > String.length text then max_int
    else if String.sub text i m = sub then if left = 0 then i else go (i + 1) (left - 1)
    else go (i + 1) left
  in
  go 0 n

(* two products of one wire in a trip, a frame update of the wire between them *)
let data_first () =
  let lower letter options =
    lower_with ~source:(twice letter) b36 s36 ~trips:4 (windows @ [ Optional_passes.trip_bodies ] @ options)
  in
  let serial, off = lower "Z" [] and _, on = lower "Z" [ Optional_passes.data_first ] in
  (match (off, on) with
  | Ok (off, _), Ok (on, _) ->
      check "data-first, off: the first product's frame update is before the second product's window"
        (nth off "frame on c[" 0 < nth off " = surgery " 1);
      check
        "data-first: the window of the second Z product of a wire is before the Z frame update of the first"
        (nth on " = surgery " 1 < nth on "frame on c[" 0);
      check "data-first: the two readouts of a trip's ports are one loop after the windows"
        (nth on " = merge X[LogicalAncilla[" 0 > nth on " = surgery " 1
        &&
        let a = nth on " = merge X[LogicalAncilla[" 0 and b = nth on " = merge X[LogicalAncilla[" 1 in
        b < max_int && not (has (String.sub on a (b - a)) "\n  for "));
      admitted "data-first: the stage is admitted" on;
      same_trace "data-first" serial on;
      check "data-first: the staged compiler lowers the stage" (in_round_units (staged "data-first" 468 on))
  | _ -> check "data-first: the windows are built" false);
  let serial, off = lower "X" [] and _, on = lower "X" [ Optional_passes.data_first ] in
  match (off, on) with
  | Ok (off, _), Ok (on, _) -> (
      check "data-first: an X product of the wire stays after the Z frame update of the first product"
        (nth on "frame on c[" 0 < nth on " = surgery " 1);
      same_trace "data-first, two letters" serial on;
      (* the X window moved before the Z frame update by hand: the first frame loop after the second window group *)
      let lines = String.split_on_char '\n' off in
      let starts l sub = String.length l >= String.length sub && String.sub l 0 (String.length sub) = sub in
      let rec split_at f acc = function
        | [] -> (List.rev acc, [])
        | l :: rest when f l -> (List.rev acc, l :: rest)
        | l :: rest -> split_at f (l :: acc) rest
      in
      let head, rest = split_at (fun l -> has l "frame on c[") [] lines in
      (* the frame loop: its `for` line (the last of head), its guard and the frame; then up to the second window's split *)
      let floop = [ List.nth head (List.length head - 1) ]
      and head = List.filteri (fun i _ -> i < List.length head - 1) head in
      let fbody, rest = split_at (fun l -> not (starts l "    ")) [] rest in
      let wgroup, rest = split_at (fun l -> has l " = split ") [] rest in
      match rest with
      | split :: rest when List.exists (fun l -> has l " = surgery ") wgroup ->
          refused_trace "data-first, two letters: the X window before the Z frame update" serial off
            (String.concat "\n" (head @ wgroup @ [ split ] @ floop @ fbody @ rest))
      | _ -> check "data-first, two letters: the frame loop and the second window are found" false)
  | _ -> check "data-first, two letters: the windows are built" false

let magic_chunk size options =
  Unix.putenv "FORMALRV_MAGIC_CHUNK_SIZE" size;
  Fun.protect
    ~finally:(fun () -> Unix.putenv "FORMALRV_MAGIC_CHUNK_SIZE" "")
    (fun () ->
      lower_with ~source:(twice "Z") b36 s36 ~trips:4
        (windows @ [ Optional_passes.trip_bodies; Optional_passes.data_first ] @ options))

(* a loop of four trips that each request a state, cut at two requests *)
let magic_chunks () =
  let serial, whole = magic_chunk "2" [] and _, cut = magic_chunk "2" [ Optional_passes.magic_chunks ] in
  match (whole, cut) with
  | Ok (whole, _), Ok (cut, _) -> (
      check "magic-chunks, off: one loop of requests, two windows"
        (count whole " magic |CCZ>" = 1 && count whole " = surgery " = 2);
      check "magic-chunks: two loops of two requests, each with its own binder and its own two windows"
        (count cut " magic |CCZ>" = 2
        && has cut "for 0 <= k_m0 < 2:" && has cut "for 2 <= k_m1 < 4:"
        && count cut " = surgery " = 4);
      check "magic-chunks: the second loop's windows are on its own trips"
        (has cut "surgery ALL k_m1 from 2 to 4 ");
      admitted "magic-chunks: the stage is admitted" cut;
      same_trace "magic-chunks" serial cut;
      check "magic-chunks: the staged compiler lowers the stage"
        (in_round_units (staged "magic-chunks" 468 cut));
      (* a size the loop fits: no cut *)
      match magic_chunk "4" [ Optional_passes.magic_chunks ] with
      | _, Ok (same, _) ->
          check "magic-chunks: a loop of as many requests as the size is left whole" (same = whole)
      | _ -> check "magic-chunks: a loop of as many requests as the size is left whole" false)
  | _ -> check "magic-chunks: the windows are built" false

(* the program passes the base 0, and the gadget's frames name their wire without it *)
let literal_base () =
  let based file = switched Optional_passes.literal_base (fun () -> Surgery_windows_pass.literal_base file) in
  let serial, r = magic_chunk "2" [] in
  built "literal-base" r @@ fun whole _ ->
  let file = Qec_text_input.parse whole in
  let changed, log = based file in
  let text = Qec_print.render changed in
  check "literal-base, before: a frame names its wire from rv_database"
    (has whole "Z[LogicData[(rv_database + k)/36][(rv_database + k)%36]]");
  check "literal-base: every statement is written without it, and it says so"
    (has text "Z[LogicData[k/36][k%36]]"
    && (not (has text "rv_database +"))
    && List.exists (fun l -> has l "1 gadgets written without rv_database") log);
  same_trace "literal-base" (Qec_print.render (fst (based (Qec_text_input.parse serial)))) text;
  (* a program that passes another base: nothing changes *)
  let rec at_36 = function
    | Qec_ast.Call (n, args) ->
        Qec_ast.Call (n, List.map (fun a -> if a = Gexpr.Lit 0 then Gexpr.Lit 36 else a) args)
    | Qec_ast.Seq (a, b) -> Qec_ast.Seq (at_36 a, at_36 b)
    | p -> p
  in
  let moved = { file with Qec_ast.body = at_36 file.Qec_ast.body } in
  check "literal-base: a program that passes another base is left as it is" (fst (based moved) = moved)

(* trips that share a wire and store an outcome each in a source cell of their own *)
let source_stores () =
  let cut = windows @ [ Optional_passes.commuting_groups ] in
  let serial, off = lower_with ~source:(stored ?cell:None) b36 s36 ~trips:4 cut in
  let _, on =
    lower_with ~source:(stored ?cell:None) b36 s36 ~trips:4 (cut @ [ Optional_passes.source_stores ])
  in
  check "source-stores, off: a loop that stores into a source register has no window" (no_window off);
  (match on with
  | Error m -> check ("source-stores: the windows are built: " ^ m) false
  | Ok (out, _) ->
      check "source-stores: the product of each trip's own wire is a window, and so is its measurement"
        (has out " = surgery ALL k from 0 to 4 . Z[LogicData[0][k + 1]] Z[LogicalAncilla["
        && has out " = surgery ALL k from 0 to 4 . Z[LogicData[0][k + 1]] on LogicData[0]");
      check
        "source-stores: a trip's cell is stored from its bit of the measurement's window, and guards the \
         frame of the shared wire"
        (has out "    source c[k] <- c[k + " && has out "    frame on source c[k] Z[LogicData[");
      admitted "source-stores: the stage is admitted" out;
      same_trace "source-stores" serial out;
      refused_trace "source-stores: a frame under another trip's cell" serial out
        (replace "    frame on source c[k] Z[" "    frame on source c[k + 1] Z[" out);
      check "source-stores: the staged compiler lowers the stage"
        (in_round_units (staged ~also:"toyRead" "source-stores" 468 out)));
  (* the guard reads the cell the next trip stores: the loop is left serial *)
  let _, other =
    lower_with ~source:(stored ~cell:"k+1") b36 s36 ~trips:4 (cut @ [ Optional_passes.source_stores ])
  in
  check "source-stores: a loop whose trips read the cell another trip stores has no window" (no_window other)

(* a table write of 8 words of 6 bits.  Its trips share the word, so the loop is no window; cut into the loops of its
   groups, the eight `Z Z` of an address's line with its ancilla are one window *)
let table_write () =
  let serial, uncut = lower_with ~source:(write 6) b36 s36 ~trips:8 windows in
  check
    "a table write: one product over the set bits of a word for each address, and no window while its trips \
     share the word"
    (has serial " * PROD j from 0 to 6 if T[l]/2^j%2 . X[LogicData["
    && match uncut with Ok (out, _) -> not (has out " = surgery ") | Error _ -> false);
  match snd (lower_with ~source:(write 6) b36 s36 ~trips:8 (Optional_passes.commuting_groups :: windows)) with
  | Error m -> check ("a table write, cut: the window is built: " ^ m) false
  | Ok (out, _) ->
      check "a table write, cut: the first measurements of the eight addresses are one window"
        (count out " = surgery " = 1
        && has out " = surgery ALL l from 0 to 8 . Z[LogicData[0][l]] Z[LogicalAncilla[l + ");
      check "a table write, cut: the products are a loop of their own, each on its address's ancilla"
        (has out " = merge X[LogicalAncilla[l + "
        && count out " * PROD j from 0 to 6 if T[l]/2^j%2 . X[LogicData[" = 1);
      check
        "a table write, cut: a frame on the word reads the window's bit of its address, inside the loop over \
         the bits"
        (has out "        frame on c[l + ");
      admitted "a table write, cut: the stage is admitted" out;
      same_trace "a table write, cut" serial out;
      refused_trace "a table write, cut: a frame on another address's bit" serial out
        (replace "        frame on c[l + " "        frame on c[l + 1 + " out);
      (* the top-level statements of the gadget, each with the lines under it *)
      let lines = String.split_on_char '\n' out in
      let rec items acc cur = function
        | [] -> List.rev (match cur with [] -> acc | c -> List.rev c :: acc)
        | l :: rest when String.length l > 2 && String.sub l 0 2 = "  " && l.[2] <> ' ' ->
            items (match cur with [] -> acc | c -> List.rev c :: acc) [ l ] rest
        | l :: rest -> items acc (if cur = [] then [] else l :: cur) rest
      in
      let rec split_at = function
        | l :: rest when String.length l >= 14 && String.sub l 0 14 = "gadget toyAdd[" -> ([ l ], rest)
        | l :: rest ->
            let a, b = split_at rest in
            (l :: a, b)
        | [] -> ([], [])
      in
      let head, rest = split_at lines in
      (* the gadget's body ends at the first line that is not indented *)
      let rec upto = function
        | l :: more when String.length l > 2 && String.sub l 0 2 = "  " ->
            let a, b = upto more in
            (l :: a, b)
        | more -> ([], more)
      in
      let body, tail = upto rest in
      let its = items [] [] body in
      let find sub =
        let rec go i = function
          | [] -> -1
          | it :: rest -> if List.exists (fun l -> has l sub) it then i else go (i + 1) rest
        in
        go 0 its
      in
      let products = find " * PROD j "
      and thirds = find " = merge Z[LogicalAncilla["
      and zframes = find "    frame on c[l*"
      and xframes = find "        frame on c[l + " in
      let exchanged a b =
        String.concat "\n"
          (head
          @ List.concat
              (List.mapi
                 (fun i it -> if i = a then List.nth its b else if i = b then List.nth its a else it)
                 its)
          @ tail)
      in
      check
        "a table write, cut: the loops of the products, the third measurements and the two kinds of frames \
         are found"
        (products >= 0 && thirds > products && zframes > thirds && xframes > zframes);
      (* Z of an address's ancilla before the X product on it: two letters on one qubit *)
      refused_trace "a table write, cut: the third measurements before the products" serial out
        (exchanged products thirds);
      (* the frames on the lines and the frames on the word act on different qubits *)
      same_trace "a table write, cut: the two loops of frames in the other order" serial
        (exchanged zframes xframes);
      check "a table write, cut: the staged compiler lowers the stage"
        (in_round_units (staged "a table write, cut" 468 out))

let () =
  set_layers 2;
  data_first ();
  magic_chunks ();
  literal_base ();
  source_stores ();
  set_layers 1;
  switched Optional_passes.fuse_fanout table_write;
  finish "lp_window_orders"
