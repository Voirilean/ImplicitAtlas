import ImplicitAtlas.Specs.CechAugmentationLimit
import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Merged.FilteredCone

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.PhaseOne

theorem verify_p03bb
    {K L : CochainComplex (ModuleCat.{0} ℚ) ℤ} (f : K ⟶ L) (N : ℕ)
    (FK : ℕ → (q : ℤ) → Submodule ℚ (K.X q)) (FL : ℕ → (q : ℤ) → Submodule ℚ (L.X q))
    (h0K : ∀ (q : ℤ) (z : K.X q), z ∈ FK 0 q) (h0L : ∀ (q : ℤ) (x : L.X q), x ∈ FL 0 q)
    (hNK : ∀ (q : ℤ) (z : K.X q), z ∈ FK N q → z = 0)
    (hNL : ∀ (q : ℤ) (x : L.X q), x ∈ FL N q → x = 0)
    (hgr : ∀ k, k < N → ∀ (a : ℤ) (z : K.X (a + 1)) (x : L.X a),
      z ∈ FK k (a + 1) → x ∈ FL k a → K.d (a + 1) (a + 1 + 1) z = 0 →
      L.d a (a + 1) x = f.f (a + 1) z →
      ∃ (y : K.X a) (w : L.X (a - 1)), K.d a (a + 1) y - z ∈ FK (k + 1) (a + 1) ∧
        f.f a y + L.d (a - 1) a w - x ∈ FL (k + 1) a)
    (q : ℤ) : Function.Bijective ((HomologicalComplex.homologyMap f q).hom) :=
  homologyMap_bijective_of_filtered f N FK FL h0K h0L hNK hNL hgr q

end ImplicitAtlas.PhaseOne
end
