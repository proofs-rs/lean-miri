import Miri.Input.Decoder

theorem runtime_decoder_profile_identity (text : String) (opts : Lean.Options) :
    Miri.Input.decodeJsonProfiled text opts =
      Miri.Input.decodeJson text := rfl

#print axioms runtime_decoder_profile_identity
