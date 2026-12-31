(* Integer arithmetic that the standard library lacks. *)

(* the quotient rounded down, and rounded up *)
let floor_div (a : int) (b : int) : int =
  let q = a / b and r = a mod b in
  if r <> 0 && r < 0 <> (b < 0) then q - 1 else q

let ceil_div (a : int) (b : int) : int = -(floor_div (-a) b)
let rec gcd (a : int) (b : int) : int = if b = 0 then abs a else gcd b (a mod b)
