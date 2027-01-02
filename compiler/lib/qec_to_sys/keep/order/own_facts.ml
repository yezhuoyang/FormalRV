(* The facts under which the text of a unit is read. *)

(* A unit's frame facts as forms under the facts in force. They are derived again where more facts hold: a
   truncated subtraction in an extent, `176904 * (n - 1)`, is linear once they show n >= 1. *)
let frame_forms (name : string) : Linear_facts.form list =
  List.map
    (fun (invented, qec, extent) ->
      Linear_facts.fsub
        ([ (invented, 1) ], 0)
        (Linear_facts.fadd ([ (qec, 1) ], 0) (Canonical_keys.exact_of extent)))
    (Option.value ~default:[] (Hashtbl.find_opt Scope_facts.frame_facts name))

(* Under the unit's own facts and no other: its carried preconditions, which every call establishes, then its
   frame facts. Not the facts of whoever asks: a caller's loop range or precondition may name a variable of the
   callee's text that is another variable there. *)
let under_own_facts (name : string) (k : unit -> 'a) : 'a =
  Linear_bounds.without_facts @@ fun () ->
  Expand_env.under_requires name @@ fun () -> Linear_bounds.with_facts ~ge:(frame_forms name) k
