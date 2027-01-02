(* The period and the length, in closed form, of a loop that runs several trips at once. *)

open Gexpr

(* min([trips] - [most], 1) * [pitch]: 0 where no more than [most] trips run (all start together), [pitch] elsewhere *)
let unless_few ~(trips : idx) ~(most : int) (pitch : idx) : idx =
  let over = fold (Sub (trips, Lit most)) in
  fold (Mul (Sub (over, Sub (over, Lit 1)), pitch))

(* The length of [trips] trips of [span] ns, [period] apart; nothing when there is none *)
let length (trips : idx) ~(period : idx) (span : idx) : idx =
  let once = Mul (Sub (Lit 1, Sub (Lit 1, trips)), span) in
  fold (if period = Lit 0 then once else Add (Mul (Sub (trips, Lit 1), period), once))
