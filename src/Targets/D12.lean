import ImplicitAtlas.Specs.ChainRegrading

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace ImplicitAtlas

theorem verify_d12_index (m : ℤ) (n : ℕ) : (chainIndex m).f n = m - (n : ℤ) := rfl
theorem verify_d12_functor (m : ℤ) :
    chainRegrade m = (chainIndex m).extendFunctor (ModuleCat.{0} ℚ) := rfl
def verify_d12_degree (m : ℤ) (n : ℕ) (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) :
    ((chainRegrade m).obj K).X (m - (n : ℤ)) ≅ K.X n :=
  K.extendXIso (chainIndex m) (i := n) rfl
theorem verify_d12_zero (m q : ℤ) (K : ChainComplex (ModuleCat.{0} ℚ) ℕ)
    (h : m < q) : IsZero (((chainRegrade m).obj K).X q) := chainRegrade_high m q K h

end ImplicitAtlas
end
