(* Bridged systems: products across bound blocks (design 2.3 step 4, 2.4 items 4-5). Each slot gets an unbridged
   part that measures its half-products (the factors of the products on that block), so its data-only group is
   exactly the span of those halves; the bridges (System_bridges) and the frame rows that span several slots
   (System_frame_rows) join the parts.

   Scale (two-body windows, CainXu: one data block and up to 1,456 CCZ port blocks of LP24): slots whose code and
   halves agree share one part, built once (a run of them is one `slot lo[..hi)` row); a slot with a shift is
   built in symmetric mode (its rows print as families). *)

open Qec_ast
open Surgery_generator

type system_window = { parts : surgery_part list; bsystem : surgery_system }

(* [f] once for each distinct key. *)
let once key f =
  let made = Hashtbl.create 4 in
  fun x ->
    let k = key x in
    match Hashtbl.find_opt made k with
    | Some y -> y
    | None ->
        let y = f x in
        Hashtbl.replace made k y;
        y

let build_parts shift name (codes : Code.block array) (halves : Slot_halves.t) : built array =
  let named s = Printf.sprintf "%sS%d" name s in
  let shared =
    once
      (fun s -> (codes.(s).name, halves.halves.(s)))
      (fun s -> build ~name:(named s) codes.(s) halves.halves.(s))
  in
  Array.mapi
    (fun s code ->
      match shift s with
      | Some shift -> build ~shift ~name:(named s) code halves.halves.(s)
      | None -> shared s)
    codes

(* The parts in slot order, each once. *)
let distinct (parts : built array) : surgery_part list =
  Array.fold_left
    (fun kept { window = { part; _ }; _ } ->
      if List.exists (fun (p : surgery_part) -> p.pname = part.pname) kept then kept else part :: kept)
    [] parts
  |> List.rev

(* The runs of slots that bind one part. *)
let slot_rows (parts : built array) : system_row list =
  let name s = parts.(s).window.part.pname in
  let rec until from s = if s < Array.length parts && name s = name from then until from (s + 1) else s in
  let rec runs from =
    if from = Array.length parts then []
    else
      let stop = until from from in
      SrSlot (from, stop, name from) :: runs stop
  in
  runs 0

let generate_system ?(shift : int -> Part_shift.t option = fun _ -> None) ~(name : string)
    (codes : Code.block list) (products : (int * Qppm_ast.pkind * int) list list) : system_window =
  let halves = Slot_halves.of_products (List.length codes) products in
  let built = build_parts shift name (Array.of_list codes) halves in
  let strings = Array.map (fun part -> Array.of_list part.support.products) built in
  Slot_halves.require_commuting halves (fun s g -> strings.(s).(g));
  let classes = Array.map (once (fun part -> part.window.part.pname) System_bridges.part_classes) built in
  let bridges = System_bridges.build halves built classes in
  let frames = System_frame_rows.rows halves built classes bridges in
  let bridge_row number (bridge : System_bridges.bridge) =
    SrBridge
      (number, List.concat_map (fun (s, positions) -> List.map (fun i -> (s, i)) positions) bridge.sites)
  in
  let srows =
    slot_rows built
    @ List.mapi (fun j halves -> SrProduct (j, halves)) halves.products
    @ List.mapi bridge_row (Array.to_list bridges)
    @ frames
  in
  {
    parts = distinct built;
    bsystem =
      {
        sname = name ^ "Sys";
        smeasures = List.length products;
        sbridges = Array.length bridges;
        srows;
        sfamily = None;
      };
  }
