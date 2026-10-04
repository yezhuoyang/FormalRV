import FormalRV.Examples.EncoderWords.Certificates
import FormalRV.Compile.System.Physical.EncoderExecution

/-! Exact addressed execution semantics for the four independently exported compiler words. -/
namespace FormalRV.Examples.EncoderWords.Physical

open FormalRV.Compile

theorem steane : EncoderExecution.Conclusion Steane.code Steane.word :=
  EncoderExecution.check_sound Steane.code Steane.word Steane.accepted

theorem surface3 : EncoderExecution.Conclusion Surface3.code Surface3.word :=
  EncoderExecution.check_sound Surface3.code Surface3.word Surface3.accepted

theorem surface5 : EncoderExecution.Conclusion Surface5.code Surface5.word :=
  EncoderExecution.check_sound Surface5.code Surface5.word Surface5.accepted

theorem twoLogical : EncoderExecution.Conclusion TwoLogical.code TwoLogical.word :=
  EncoderExecution.check_sound TwoLogical.code TwoLogical.word TwoLogical.accepted

#verify_clean steane
#verify_clean surface3
#verify_clean surface5
#verify_clean twoLogical

end FormalRV.Examples.EncoderWords.Physical
