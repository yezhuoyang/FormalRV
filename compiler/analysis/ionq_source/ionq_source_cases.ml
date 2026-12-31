(* Regression of the authored IonQ.prog against integer models of the paper's arithmetic.

   Each gadget of the parsed source runs on computational basis inputs with sampled measurement
   outcomes (Ionq_interp). The output register and the sign left on the branch must equal the
   integer model of arXiv:2609.05625 (Appendix "Failure case analysis" and "Algorithms") for every
   input tried: the truncated carries and the truncated phase comparisons included, so an input on
   which the paper's approximation fails must fail here in the same way. Small parameters are
   swept exhaustively, the secp256k1 parameters on random inputs. This is a finite regression,
   not a proof. *)

open Ionq_fields
open Ionq_inplace
open Ionq_statistics
open Ionq_regression
open Ionq_point

let () =
  match Array.to_list Sys.argv with
  | [ _; "--gcd-fraction"; runs ] -> gcd_fraction (int_of_string runs)
  | [ _; "--gcd-structured" ] -> gcd_structured ()
  | [ _; "--fixed" ] ->
      secp_gcd_cases " (fixed point)" gcd_fixed;
      gcd_structured ~g:gcd_fixed ();
      top_requires ~point:"the fixed point" secp gcd_fixed
  | [ _; "--fixed-fraction"; runs ] -> gcd_fraction ~g:gcd_fixed (int_of_string runs)
  | [ _; "--point-inputs" ] -> point_inputs secp gcd_secp
  | [ _; "--point-inputs"; tables ] -> point_inputs ~tables secp gcd_secp
  | [ _; "--spec-args" ] -> spec_args secp gcd_secp
  | [ _; "--failure-rate"; runs ] ->
      let runs = int_of_string runs in
      failure_rate secp gcd_secp ~mul:false runs;
      failure_rate secp gcd_secp ~mul:true runs
  | _ ->
      regression ();
      gcd_predicates ();
      top_requires secp gcd_secp
