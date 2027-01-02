(* The calls that a program makes at a concrete point: loops are enumerated, and a call under a runtime guard is
   taken. *)

open Qec_ast
open Point_values

type t = {
  instances : (string, locals list) Hashtbl.t;
      (* the distinct calls of a gadget: its scalar formals, in order *)
  unreached : (string, string) Hashtbl.t; (* a gadget whose calls are not all here, and why *)
}

let calls (t : t) (gadget : string) : locals list =
  Option.value ~default:[] (Hashtbl.find_opt t.instances gadget)

let rec callees : prog -> string list = function
  | Skip | Stmt _ -> []
  | Seq (a, b) -> callees a @ callees b
  | ForRange (_, _, _, b) | Guard (_, b) -> callees b
  | Call (n, _) -> [ n ]

(* every gadget that a body may call, itself or through its callees *)
let reach (file : qec_file) (p : prog) : string list =
  let out = ref [] in
  let rec add n =
    if not (List.mem n !out) then begin
      out := n :: !out;
      Option.iter (fun g -> List.iter add (callees g.gbody)) (find_gadget file n)
    end
  in
  List.iter add (callees p);
  !out

let of_program (point : Point_values.t) (file : qec_file) : t =
  let t = { instances = Hashtbl.create 16; unreached = Hashtbl.create 16 } in
  let seen : (string * Z.t list, unit) Hashtbl.t = Hashtbl.create 1024 in
  let made = ref 0 in
  let lose p why =
    List.iter
      (fun n -> if not (Hashtbl.mem t.unreached n) then Hashtbl.replace t.unreached n why)
      (reach file p)
  in
  let rec walk locals = function
    | Skip | Stmt _ -> ()
    | Seq (a, b) ->
        walk locals a;
        walk locals b
    | Guard (_, b) -> walk locals b
    | ForRange (_, _, _, b) when callees b = [] -> ()
    | ForRange (v, lo, hi, b) -> (
        match (eval point locals lo, eval point locals hi) with
        | exception Undecidable m -> lose b ("a call under a loop whose bounds are not decided: " ^ m)
        | lo, hi ->
            let trip i = if !made <= point.limit then walk ((v, i) :: locals) b in
            if each_trip point ~lo ~hi trip = None then
              lose b
                (Printf.sprintf "a call under a loop of %s trips, more than the limit %d"
                   (Z.to_string (Z.sub hi lo))
                   point.limit))
    | Call (n, args) as p -> Option.iter (fun g -> call locals p g args) (find_gadget file n)
  and call locals p g args =
    let at_call = List.map (fun (f, x) -> (f, eval point locals x)) in
    match at_call (scalar_arguments g.gformals args) with
    | exception Undecidable m -> lose p ("a call whose arguments are not decided: " ^ m)
    | env ->
        let key = (g.gname, List.map snd env) in
        if not (Hashtbl.mem seen key) then begin
          Hashtbl.replace seen key ();
          incr made;
          if !made > point.limit then lose p (Printf.sprintf "more than %d distinct calls" point.limit)
          else begin
            Hashtbl.replace t.instances g.gname (env :: calls t g.gname);
            walk (List.rev env) g.gbody
          end
        end
  in
  walk [] file.body;
  t
