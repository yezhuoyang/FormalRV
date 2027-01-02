(* The longest path: scratch buffers.  A unit of a table write has thousands of wires and records; fresh arrays of
   that size go to the major heap, and on OCaml 5 every array store carries a barrier, which together dominated the
   walk.  So what a unit or a body reads is put in buffers that the next one uses again. *)

open Gap_floor

(* One set per domain, since a check can run beside its generation. Buffers 0
   to 3 hold a unit's marks (Unit_entry), 4 and 5 a body's (Relative_frontier),
   6 is [fresh]'s. *)
let buffers = Domain.DLS.new_key (fun () -> Array.make 7 [||])

(* Buffer [k], grown to at least [n] cells: the caller uses a prefix of it. *)
let buffer k n =
  let b = Domain.DLS.get buffers in
  if Array.length b.(k) < n then b.(k) <- Array.make (imax n (2 * Array.length b.(k))) 0;
  b.(k)

(* A fresh array of [n] ints written by [fill] into buffer 6 and copied out:
   the stores of a fresh array of thousands of entries (as wide as a lookup's
   frontier) stall on their barriers; the copy is one runtime call. *)
let fresh n (fill : int array -> unit) =
  let b = buffer 6 n in
  fill b;
  Array.sub b 0 n
