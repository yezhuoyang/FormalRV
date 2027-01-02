(* The longest path: a progress line every 30 cpu-seconds, from unit applications and from reused shared calls alike
   (a walk that only reuses prints too). *)

open Unit_forms

let next_report = Domain.DLS.new_key (fun () -> ref 30.)

let report lp =
  let next = Domain.DLS.get next_report in
  if Sys.time () > !next then begin
    next := Sys.time () +. 30.;
    Printf.eprintf
      "%s: %.0f cpu-s, %d units applied, %d memo hits (%d of shared calls), %d unit memo entries, %d forms, \
       %d instances, %d records, %d certificates, heap %d MB\n\
       %!"
      (if Option.is_some lp.feed && lp.mode = `Check then "check beside" else "longest path")
      (Sys.time ()) lp.applied lp.memo_hits lp.shared_hits (Unit_memo.length lp.memo)
      (Hashtbl.length lp.forms) (Hashtbl.length lp.instances) (Hashtbl.length lp.record_index)
      (Hashtbl.length lp.certificates)
      ((Gc.quick_stat ()).heap_words / 131072)
  end
