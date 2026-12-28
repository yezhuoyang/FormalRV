(* The MD5 digest of a text, as reports record artifacts.
   prepare_beverland_psspc names this module. *)
let digest s = Digest.to_hex (Digest.string s)
