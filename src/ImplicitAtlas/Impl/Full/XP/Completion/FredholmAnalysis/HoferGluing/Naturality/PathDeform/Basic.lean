import ImplicitAtlas.Specs.Full.EL.FloerGluingNaturalitySplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Geom.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Basic

/-!
# Reduction for `XT3_FA2_HOFER_GLUE_NAT_PATH`

Combines the synchronized 3-segment geometric transport family (`Geom.proved`) with the
uniform long-neck kernel-gluing family construction (`Family.proved`) to establish
`FloerGluingPathDeformConnected`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform

open ImplicitAtlas.Full.EL

theorem proved : FloerGluingPathDeformConnected := by
  intro hPreglue hLinear T p q r k δ m₁ m₁' m₂ m₂' hm hm' hmap₁ hmap₂ hs₁ hs₂ he₁ he₂
  obtain ⟨g⟩ := Geom.proved hPreglue m₁ m₁' m₂ m₂' hm hm' hmap₁ hmap₂ hs₁ hs₂ he₁ he₂
  exact Family.proved hPreglue hLinear m₁ m₁' m₂ m₂' hm hm' hmap₁ hmap₂ hs₁ hs₂ he₁ he₂ g

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform

end
