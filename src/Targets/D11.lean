import ImplicitAtlas.Specs.DeformationSpace

noncomputable section
namespace ImplicitAtlas
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : Atlas X ι d)
  (I J : Finset ι)

theorem verify_d11_positive (t : ι → ℝ) :
    positiveIndex t = Finset.univ.filter (fun a => 0 < t a) := rfl
theorem verify_d11_space (p : ((a : ι) → VFC.Rn (A.charts.dim a)) ×
    (ι → ℝ) × A.charts.space J) :
    p ∈ deformation A I J ↔ I ⊆ J ∧ p.2.2 ∈ A.charts.reg J ∧
    (∀ a, 0 ≤ p.2.1 a) ∧ (∀ a, a ∉ I → p.2.1 a = 0) ∧
    (∀ a : ↥J, A.charts.coord J a p.2.2 = p.2.1 a.val • p.1 a.val) ∧
    ∃ y ∈ A.charts.reg (positiveIndex p.2.1),
      Foot A.charts A.transitions (positiveIndex p.2.1) J p.2.2 y := Iff.rfl
theorem verify_d11_support (K : KSet X) (p : ↥(deformation A I J)) :
    p ∈ deformationSupport A I J K ↔
    p.val.1 = 0 ∧ ∃ x ∈ K.1, Foot A.charts A.transitions ∅ J p.val.2.2 (A.base x) := Iff.rfl

end ImplicitAtlas
end
