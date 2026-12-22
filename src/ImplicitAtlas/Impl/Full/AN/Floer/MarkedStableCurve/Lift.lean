import ImplicitAtlas.Specs.Full.AN.Floer.MarkedStableCurve

/-! Consequences of the marked fibre isomorphism in Pardon 10.3.2(v) and C.1.4.
In particular, the two points above a node are carried to a pair, not just to
two points in the inverse image of the singular locus. -/

noncomputable section
open scoped Manifold ContDiff
namespace ImplicitAtlas.Full.AN

theorem NormalizingSurface.Holo.sameBranch {S T : NormalizingSurface}
    {f : S.carrier → T.carrier} (hf : S.Holo T f) {z w : S.carrier} (h : S.sameBranch z w) :
    T.sameBranch (f z) (f w) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).1.continuousAt
  obtain ⟨K, hK, hz, hw⟩ := h
  exact ⟨f '' K, hK.image f hc.continuousOn, ⟨z, hz, rfl⟩, ⟨w, hw, rfl⟩⟩

namespace MarkedNodalFamily.BiholoOver

variable {r : ℕ} {Mbar C Mbar' C' : Type} [TopologicalSpace Mbar] [TopologicalSpace C]
  [TopologicalSpace Mbar'] [TopologicalSpace C']
variable {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC]
  {IM : ModelWithCorners ℝ EM HM} {IC : ModelWithCorners ℝ EC HC}
  [ChartedSpace HM Mbar] [ChartedSpace HC C]
variable {EM' : Type} [NormedAddCommGroup EM'] [NormedSpace ℝ EM'] {HM' : Type} [TopologicalSpace HM']
  {EC' : Type} [NormedAddCommGroup EC'] [NormedSpace ℝ EC'] {HC' : Type} [TopologicalSpace HC']
  {IM' : ModelWithCorners ℝ EM' HM'} {IC' : ModelWithCorners ℝ EC' HC'}
  [ChartedSpace HM' Mbar'] [ChartedSpace HC' C']

variable {F : MarkedNodalFamily r Mbar C} {G : NodalGeometry F.family IM IC}
    {F' : MarkedNodalFamily r Mbar' C'} {G' : NodalGeometry F'.family IM' IC'}
    {b : Mbar' → Mbar} {hb : Continuous b} (e : F.BiholoOver G F' G' b hb) (s : Mbar')

/-- On a fixed fibre, the second coordinate alone determines the image. -/
theorem snd_eq_iff (x y : F'.family.fibre s) :
    (e.toFun x.val : Mbar' × C).2 = (e.toFun y.val : Mbar' × C).2 ↔ x = y := by
  constructor
  · intro h
    have hx : F'.proj x.val = s := x.property
    have hy : F'.proj y.val = s := y.property
    have he : e.toFun x.val = e.toFun y.val := by
      apply Subtype.ext
      apply Prod.ext
      · exact ((e.proj x.val).trans hx).trans ((e.proj y.val).trans hy).symm
      · exact h
    exact Subtype.ext ((Function.LeftInverse.injective e.left_inv) he)
  · rintro rfl
    rfl

theorem lift_paired_iff (z w : (G'.norm s).surface.carrier) :
    (G.norm (b s)).ν (e.lift s z) = (G.norm (b s)).ν (e.lift s w) ↔
      (G'.norm s).ν z = (G'.norm s).ν w := by
  rw [← Subtype.val_inj, e.lift_ν, e.lift_ν, e.snd_eq_iff s]

theorem lift_node_iff (z : (G'.norm s).surface.carrier) :
    e.lift s z ∈ F.nodeLifts G (b s) ↔ z ∈ F'.nodeLifts G' s := by
  change ((G.norm (b s)).ν (e.lift s z)).val ∉ F.family.smoothLocus IM IC ↔
    ((G'.norm s).ν z).val ∉ F'.family.smoothLocus IM' IC'
  rw [e.lift_ν, e.smoothLocus]

theorem lift_mark_iff (z : (G'.norm s).surface.carrier) (i : Fin (2 + r)) :
    ((G.norm (b s)).ν (e.lift s z)).val = F.family.mark i (b s) ↔
      ((G'.norm s).ν z).val = F'.family.mark i s := by
  let y : F'.family.fibre s := ⟨F'.family.mark i s, F'.family.mark_section i s⟩
  have h := e.snd_eq_iff s ((G'.norm s).ν z) y
  dsimp only [y] at h
  rw [e.mark] at h
  rw [e.lift_ν]
  exact h.trans Subtype.val_inj.symm

theorem lift_special_iff (z : (G'.norm s).surface.carrier) :
    F.isSpecial G (b s) (e.lift s z) ↔ F'.isSpecial G' s z :=
  or_congr (e.lift_node_iff s z) (exists_congr (e.lift_mark_iff s z))

theorem lift_branch_iff (z w : (G'.norm s).surface.carrier) :
    e.lift s w ∈ (G.norm (b s)).surface.branchOf (e.lift s z) ↔
      w ∈ (G'.norm s).surface.branchOf z := by
  constructor
  · intro h
    have H := (e.retr_holo s).sameBranch (z := e.lift s z) (w := e.lift s w) h
    rw [e.lift_left_inv, e.lift_left_inv] at H
    exact H
  · exact fun h => (e.lift_holo s).sameBranch h

/-- The count includes both node flags when a component meets itself. -/
theorem special_count (z : (G'.norm s).surface.carrier) :
    Nat.card {w : (G'.norm s).surface.carrier //
      w ∈ (G'.norm s).surface.branchOf z ∧ F'.isSpecial G' s w} =
    Nat.card {v : (G.norm (b s)).surface.carrier //
      v ∈ (G.norm (b s)).surface.branchOf (e.lift s z) ∧ F.isSpecial G (b s) v} := by
  let E : (G'.norm s).surface.carrier ≃ (G.norm (b s)).surface.carrier :=
    ⟨e.lift s, e.retr s, e.lift_left_inv s, e.lift_right_inv s⟩
  apply Nat.card_congr
  apply Equiv.subtypeEquiv E
  exact fun w => and_congr (e.lift_branch_iff s z w).symm (e.lift_special_iff s w).symm

include e in
theorem stable_iff : F'.IsStableAt G' s ↔ F.IsStableAt G (b s) := by
  constructor
  · intro h z
    have H := (h (e.retr s z)).trans (e.special_count s (e.retr s z)).le
    rw [e.lift_right_inv] at H
    exact H
  · intro h z
    exact (h (e.lift s z)).trans (e.special_count s z).ge

end MarkedNodalFamily.BiholoOver
end ImplicitAtlas.Full.AN
