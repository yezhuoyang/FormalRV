(* What a compile shows of its stages: their programs (`--dump`), their times (SYSC_PROFILE) and the dumps that the
   replay tools read. *)

open Sysc_ir

(* Printed only when asked for: an allocated index printed as a tree can be
   exponentially larger than its shared representation. *)
type stage_dump = { stage : string; text : string Lazy.t }

let dump_units (stage : string) (us : unit_ list) : stage_dump =
  { stage; text = lazy (String.concat "\n\n" (List.map unit_pretty us)) }

(* SYSC_PROFILE=1 prints each stage's wall time. *)
let timed (name : string) (f : unit -> 'a) : 'a =
  if Sys.getenv_opt "SYSC_PROFILE" <> Some "1" then f ()
  else begin
    let t0 = Unix.gettimeofday () in
    let r = f () in
    Printf.eprintf "[sysc] %-22s %8.2f s  heap %d MB\n%!" name
      (Unix.gettimeofday () -. t0)
      ((Gc.quick_stat ()).Gc.heap_words * (Sys.word_size / 8) / 1048576);
    r
  end

(* SYSC_...=path: what a replay tool reads, written there *)
let dump (variable : string) (value : unit -> 'a) : unit =
  Option.iter
    (fun path ->
      let oc = open_out_bin path in
      Marshal.to_channel oc (value ()) [];
      close_out oc)
    (Sys.getenv_opt variable)

(* A value that [dump] wrote.  Marshal does not check its type: the caller states it. *)
let read_dump (path : string) : 'a = In_channel.with_open_bin path Marshal.from_channel
let listing_tables () = Hashtbl.fold (fun k v acc -> (k, v) :: acc) Sys_ast.listing_tables []
