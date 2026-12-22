import ImplicitAtlas.Specs.SectionCompatibility
import ImplicitAtlas.Impl.PhaseOne.Sections.Transversality.LocalEq.Main

open Bundle
open scoped Manifold ContDiff
noncomputable section
namespace ImplicitAtlas.PhaseOne

variable {B : Type} [TopologicalSpace B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} {k : ι → ℕ} (s : VFC.Sec n r E) (D : Thickening n r E k)

theorem verify_p02a_vertical (I : Finset ι) (p : B × Obs k I) :
    thickVertical s D I p =
      fderiv ℝ (thickLocal s D I p.1) (chartAt (VFC.Rn n) p.1 p.1, p.2) := rfl

theorem verify_p02a_open (I : Finset ι) (x₀ : B) : IsOpen (thickLocalDomain D I x₀) :=
  isOpen_thickLocalDomain D I x₀

theorem verify_p02a_smooth (I : Finset ι) (x₀ : B) :
    ContDiffOn ℝ ∞ (thickLocal s D I x₀) (thickLocalDomain D I x₀) :=
  contDiffOn_thickLocal s D I x₀

theorem verify_p02a_zero (I : Finset ι) (x₀ : B) (p : VFC.Rn n × Obs k I)
    (hp : (chartAt (VFC.Rn n) x₀).symm p.1 ∈ (trivializationAt (VFC.Rn r) E x₀).baseSet) :
    thickLocal s D I x₀ p = 0 ↔
      thickEq s D I ((chartAt (VFC.Rn n) x₀).symm p.1) p.2 = 0 :=
  thickLocal_eq_zero_iff s D I x₀ p hp

section Ext
variable [DecidableEq ι]

theorem verify_p02a_extend (I J : Finset ι) (h : I ⊆ J) (x₀ : B) (u : VFC.Rn n)
    (e : Obs k I) :
    thickLocal s D J x₀ (u, obsExtend I J e) = thickLocal s D I x₀ (u, e) :=
  thickLocal_obsExtend s D I J h x₀ u e

theorem verify_p02a_vertical_extend (I J : Finset ι) (h : I ⊆ J) (x : B)
    (hx : ∀ a ∈ J, x ∈ D.V a) (e : Obs k I) (v : VFC.Rn n) (w : Obs k I) :
    thickVertical s D J (x, obsExtend I J e) (v, obsExtend I J w) =
      thickVertical s D I (x, e) (v, w) :=
  thickVertical_obsExtend s D I J h x hx e v w

end Ext

end ImplicitAtlas.PhaseOne
end
