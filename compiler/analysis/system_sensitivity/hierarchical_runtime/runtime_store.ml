(* The certificate file of a stage's longest path: one line per checked unit
   schedule, keyed by the unit's form and relative entry frontier.

     formalrv-runtime-certificates 1
     <key> <event count> <start> <start> ...

   The generator writes it (Longest_path, mode `Generate`); the checker reads it
   and checks every start against its dependencies. *)

let fail s = invalid_arg ("runtime certificate store: " ^ s)

(* In memory a certificate is its starts as zigzag varints, a byte or two per
   start instead of a machine word. *)
let encode (v : int array) =
  let b = Buffer.create ((2 * Array.length v) + 2) in
  Array.iter
    (fun x ->
      let z = ref (if x >= 0 then 2 * x else (-2 * x) - 1) in
      while !z >= 128 do
        Buffer.add_char b (Char.chr (!z land 127 lor 128));
        z := !z lsr 7
      done;
      Buffer.add_char b (Char.chr !z))
    v;
  Buffer.contents b

let decode (s : string) =
  let out = ref [] and i = ref 0 and n = String.length s in
  while !i < n do
    let z = ref 0 and shift = ref 0 and continue = ref true in
    while !continue do
      if !i >= n then fail "truncated varint";
      let c = Char.code s.[!i] in
      incr i;
      z := !z lor ((c land 127) lsl !shift);
      shift := !shift + 7;
      continue := c >= 128
    done;
    out := (if !z land 1 = 0 then !z lsr 1 else -((!z + 1) lsr 1)) :: !out
  done;
  Array.of_list (List.rev !out)

let save (table : (string, string) Hashtbl.t) path =
  let entries = Hashtbl.fold (fun k v acc -> (k, decode v) :: acc) table [] |> List.sort compare in
  let ch = open_out_bin path in
  Fun.protect
    ~finally:(fun () -> close_out ch)
    (fun () ->
      output_string ch "formalrv-runtime-certificates 1\n";
      List.iter
        (fun (k, v) ->
          output_string ch k;
          output_char ch ' ';
          output_string ch (string_of_int (Array.length v));
          Array.iter
            (fun x ->
              output_char ch ' ';
              output_string ch (string_of_int x))
            v;
          output_char ch '\n')
        entries)

let load path =
  let table = Hashtbl.create 4096 in
  let ch = open_in_bin path in
  Fun.protect
    ~finally:(fun () -> close_in ch)
    (fun () ->
      (match input_line ch with
      | "formalrv-runtime-certificates 1" -> ()
      | _ -> fail ("not a certificate file: " ^ path));
      try
        while true do
          let line = input_line ch in
          match String.split_on_char ' ' line with
          | k :: n :: starts ->
              let n = int_of_string n in
              let v = Array.of_list (List.map int_of_string starts) in
              if Array.length v <> n then fail ("truncated certificate " ^ k);
              if Hashtbl.mem table k then fail ("duplicate certificate " ^ k);
              Hashtbl.replace table k (encode v)
          | _ -> fail "malformed certificate line"
        done
      with End_of_file -> ());
  table
