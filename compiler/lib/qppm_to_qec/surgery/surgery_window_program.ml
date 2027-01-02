(* The text of a `.qec` program that opens one surgery window: the window's ancilla, the surgery statement, the
   rounds of syndrome extraction with their decoding, and the split.  The statements stand in the program itself,
   or in one gadget that the program calls.

   Entry points: [products], [statements], [in_program], [in_gadget], [save]. *)

type t = {
  code : string;  (** the code of every block *)
  blocks : int;  (** the window covers LogicData[0] to LogicData[blocks - 1] *)
  system : string;  (** the surgery system the window opens *)
  products : string;  (** the measured products, as the surgery and the split write them *)
  measures : int;  (** their number, one readout bit each *)
  ancilla : int;  (** the window's own ancilla qubits, one split bit each *)
  rows : int;  (** the checks of the merged code, one syndrome bit a round each *)
  rounds : int;
}

(** One measured product: its factors, each a block, a letter and a logical label. *)
let product factors =
  String.concat " "
    (List.map
       (fun (block, letter, label) ->
         Printf.sprintf "%s[LogicData[%d][%d]]" (Qppm_ast.pkind_pretty letter) block label)
       factors)

let products list = String.concat " & " (List.map product list)

let statements w =
  let blocks = List.init w.blocks (Printf.sprintf "LogicData[%d]") in
  let syndrome_bits = w.rounds * w.rows in
  [
    Printf.sprintf "alloc ancilla[0,%d)" w.ancilla;
    Printf.sprintf "%s W = surgery %s on %s with ancilla[0,%d) -> c[0,%d) commuting=proved distinct=proved"
      w.system w.products (String.concat ", " blocks) w.ancilla w.measures;
    Printf.sprintf "extract surgery W rounds=%d using ancilla[%d,%d) -> syndrome[0,%d)" w.rounds w.ancilla
      (w.ancilla + w.rows) syndrome_bits;
    Printf.sprintf "decode rounds=%d syndrome[0,%d)" w.rounds syndrome_bits;
    Printf.sprintf "decode rounds=%d c[0,%d)" w.rounds w.measures;
    Printf.sprintf "%s = split W -> c[%d,%d)" w.products w.measures (w.measures + w.ancilla);
  ]

let indented = List.map (fun line -> "  " ^ line)

let frame w =
  Printf.sprintf "[LogicData: %d, c: %d, ancilla: %d]" w.blocks (w.measures + w.ancilla) (w.ancilla + w.rows)

let program w body = Printf.sprintf "program%s (%s[%d] LogicData):" (frame w) w.code w.blocks :: indented body

(** The lines of a program that holds the window's statements. *)
let in_program w = program w (statements w)

(** The lines of a gadget that holds [body], by default the window's statements, and of a program that calls
    it. *)
let in_gadget ?body w =
  let body = match body with Some lines -> lines | None -> statements w in
  Printf.sprintf
    "gadget surgeryWindow%s(rv_database, rv_ancillabase, rv_logicalancillabase, rv_synbase, rv_recbase, \
     %s[%d] LogicData):"
    (frame w) w.code w.blocks
  :: indented body
  @ ("" :: program w [ "surgeryWindow(0, 0, 0, 0, 0, LogicData)" ])

(** Writes the whole file: the code, the surgery declarations, and the window in a gadget. *)
let save path ~(code : Code.block) ~declarations w =
  let lines =
    ("codes:" :: Qec_print.code_lines code)
    @ List.concat_map (fun d -> Qec_print.surgery_decl_lines d) declarations
    @ ("" :: in_gadget w)
  in
  Out_channel.with_open_bin path (fun file ->
      List.iter
        (fun line ->
          output_string file line;
          output_char file '\n')
        lines)
