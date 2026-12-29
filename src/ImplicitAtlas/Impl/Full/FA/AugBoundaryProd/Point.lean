import ImplicitAtlas.Specs.Full.FA.AugBoundaryProdPointCases
import ImplicitAtlas.Impl.Full.FA.AugBoundaryProd.PointP0
import ImplicitAtlas.Impl.Full.FA.AugBoundaryProd.PointPPlus

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

namespace ImplicitAtlas.Full.FA.AugBoundaryProd

theorem point_proved : ProdPointStatement := by
  intro c T A B d hT hA hB μ₀ x₀ h₀ μA xA h₁ μB xB h₂ νA hνA νB hνB κ₀ hκ w hw f hf hs s p σ hσ hc x hx
  rcases Nat.eq_zero_or_pos p with hp | hp
  · exact point_p0_proved c d hT hA hB μ₀ x₀ h₀ μA xA h₁ μB xB h₂ νA hνA νB hνB κ₀ hκ w hw f hf hs p σ hσ hp hc x hx
  · exact point_pplus_proved c d hT hA hB μ₀ x₀ h₀ μA xA h₁ μB xB h₂ νA hνA νB hνB κ₀ hκ w hw f hf hs p σ hσ hp hc x hx

end ImplicitAtlas.Full.FA.AugBoundaryProd
