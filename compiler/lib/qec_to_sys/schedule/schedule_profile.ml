(* P6 schedule, where the time of the compiler itself goes (SYSC_PROFILE=1). *)

open Gexpr

(* Units *)

let items = Sysc_ir.items

(* Time by category within P6 (SYSC_PROFILE=1), printed per unit: where a slow unit spends it.
   Categories nest (a span bound calls `clean`), so the times are inclusive. *)
let profiling = Sys.getenv_opt "SYSC_PROFILE" = Some "1"
let prof_times : (string, float ref) Hashtbl.t = Hashtbl.create 16

(* `occurs`'s memos, one a variable, and `clean`'s *)
let occurs_memo : (string, bool Sysc_ir.PhysNode.t) Hashtbl.t = Hashtbl.create 8
let occurs_entries = ref 0
let clean_memo : (int * idx, idx) Hashtbl.t = Hashtbl.create 1024

let prof (cat : string) (f : unit -> 'a) : 'a =
  if not profiling then f ()
  else begin
    let t0 = Unix.gettimeofday () in
    let r =
      Fun.protect f ~finally:(fun () ->
          let now = Unix.gettimeofday () in
          let c =
            match Hashtbl.find_opt prof_times cat with
            | Some c -> c
            | None ->
                let c = ref 0. in
                Hashtbl.replace prof_times cat c;
                c
          in
          c := !c +. (now -. t0))
    in
    r
  end

let prof_report (name : string) =
  if profiling then begin
    let l =
      List.sort
        (fun (_, a) (_, b) -> compare b a)
        (Hashtbl.fold (fun k v acc -> if !v >= 0.5 then (k, !v) :: acc else acc) prof_times [])
    in
    if l <> [] then
      Printf.eprintf "[sysc]     %s: %s\n%!" name
        (String.concat ", "
           (List.map
              (fun (k, v) ->
                if String.ends_with ~suffix:"calls" k || String.ends_with ~suffix:"hits" k then
                  Printf.sprintf "%s %.0f" k v
                else Printf.sprintf "%s %.1f s" k v)
              l));
    Hashtbl.reset prof_times
  end

let reset () =
  Hashtbl.reset prof_times;
  Hashtbl.reset occurs_memo;
  occurs_entries := 0;
  Hashtbl.reset clean_memo
