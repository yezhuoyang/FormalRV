(* P6 schedule, where the time of the compiler itself goes (SYSC_PROFILE=1). *)

open Gexpr

(* Units *)

let items = Sysc_ir.items

(* Time by category within P6 (SYSC_PROFILE=1), printed per unit: where a slow unit spends it.
   Categories nest (a span bound calls `clean`), so the times are inclusive. *)
let profiling = Sys.getenv_opt "SYSC_PROFILE" = Some "1"
let prof_times : (string, float ref) Hashtbl.t = Hashtbl.create 16

(* SYSC_PROFILE_LIVE=N (with SYSC_PROFILE=1): every N seconds, the current unit's times so far and
   the categories open at that moment, outermost first, so a unit that runs for hours shows where it
   is (Pinnacle's entry contract runs 7 hours in P6) *)
let prof_live =
  match Sys.getenv_opt "SYSC_PROFILE_LIVE" with
  | Some s -> ( match float_of_string_opt s with Some x when x > 0. -> Some x | _ -> None)
  | None -> None

let prof_open : string list ref = ref []

(* `occurs`'s memos, one a variable, and `clean`'s (below; here for the live report) *)
let occurs_memo : (string, bool Sysc_ir.PhysNode.t) Hashtbl.t = Hashtbl.create 8
let occurs_entries = ref 0
let prof_last_sizes = ref 0.
let clean_memo : (int * idx, idx) Hashtbl.t = Hashtbl.create 1024
let prof_last_live = ref 0.
let current_unit_name : string ref = ref ""

let prof (cat : string) (f : unit -> 'a) : 'a =
  if not profiling then f ()
  else begin
    let t0 = Unix.gettimeofday () in
    prof_open := cat :: !prof_open;
    let r =
      Fun.protect f ~finally:(fun () ->
          (prof_open := match !prof_open with _ :: rest -> rest | [] -> []);
          let now = Unix.gettimeofday () in
          let c =
            match Hashtbl.find_opt prof_times cat with
            | Some c -> c
            | None ->
                let c = ref 0. in
                Hashtbl.replace prof_times cat c;
                c
          in
          c := !c +. (now -. t0);
          match prof_live with
          | Some every when now -. !prof_last_live > every ->
              prof_last_live := now;
              let l =
                List.sort
                  (fun (_, a) (_, b) -> compare b a)
                  (Hashtbl.fold (fun k v acc -> if !v >= 0.5 then (k, !v) :: acc else acc) prof_times [])
              in
              let rec squash = function
                | a :: (b :: _ as r) when a = b -> (
                    match squash r with (x, n) :: r' -> (x, n + 1) :: r' | [] -> [])
                | a :: r -> (a, 1) :: squash r
                | [] -> []
              in
              (* the sizes of the scheduler's and Sysc_lin's memos, and the heap *)
              Printf.eprintf "[live memos] %s: occurs %d variables %d entries; clean %d; %s\n%!"
                !current_unit_name (Hashtbl.length occurs_memo)
                (Hashtbl.fold (fun _ m n -> n + Sysc_ir.PhysNode.length m) occurs_memo 0)
                (Hashtbl.length clean_memo) (Sysc_lin.memo_stats ());
              Printf.eprintf "[live memos] vars %d hashes\n%!" (Hashtbl.length Sysc_ir.vars_memo);
              (* every five minutes, what each memo reaches (a walk of the memos: seconds) *)
              if now -. !prof_last_sizes > 300. then begin
                prof_last_sizes := now;
                Printf.eprintf "[live sizes] %s; clean %d MB; occurs %d MB\n%!" (Sysc_lin.memo_sizes ())
                  (Obj.reachable_words (Obj.repr clean_memo) * 8 / 1048576)
                  (Obj.reachable_words (Obj.repr occurs_memo) * 8 / 1048576)
              end;
              Printf.eprintf "[live] %s: %s | open: %s\n%!" !current_unit_name
                (String.concat ", " (List.map (fun (k, v) -> Printf.sprintf "%s %.0f" k v) l))
                (String.concat " > "
                   (List.map
                      (fun (a, n) -> if n > 1 then Printf.sprintf "%s x%d" a n else a)
                      (squash (List.rev !prof_open))))
          | _ -> ())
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
  Hashtbl.reset clean_memo;
  current_unit_name := "";
  prof_open := [];
  prof_last_live := 0.;
  prof_last_sizes := 0.
