(* A Stim circuit as it is written: its lines, and how many noise instructions of each origin it has. *)

type t = {
  text : Buffer.t;
  drop : string list;  (** the origins whose noise is left out *)
  channels : (string, int) Hashtbl.t;  (** origin -> noise instructions *)
}

let create ~(drop : string list) : t = { text = Buffer.create (1 lsl 20); drop; channels = Hashtbl.create 8 }

let line (t : t) (s : string) : unit =
  Buffer.add_string t.text s;
  Buffer.add_char t.text '\n'

let drops (t : t) (origin : string) : bool = List.mem origin t.drop
let channels (t : t) (origin : string) : int = Option.value ~default:0 (Hashtbl.find_opt t.channels origin)
let count (t : t) (origin : string) : unit = Hashtbl.replace t.channels origin (1 + channels t origin)
let number (x : float) : string = Printf.sprintf "%.12g" x
let qubits (qs : int list) : string = String.concat " " (List.map string_of_int qs)

(* `NAME[tag](arguments) qubits`, one noise instruction of [origin] (the tag, unless it is given) *)
let noise (t : t) ?tag ~(origin : string) (name : string) (arguments : float list) (qs : int list) : unit =
  if not (drops t origin) then begin
    count t origin;
    line t
      (Printf.sprintf "%s[%s](%s) %s" name (Option.value ~default:origin tag)
         (String.concat ", " (List.map number arguments))
         (qubits qs))
  end
