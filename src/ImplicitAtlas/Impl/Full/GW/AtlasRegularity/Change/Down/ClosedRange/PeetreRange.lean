import ImplicitAtlas.Specs.Full.GW.AtlasRegularityChangeDown
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.SemiFredholm.Proof

/-!
Peetre lemma and finite-dimensional range extension for the linearized vertical operator.

Given `D : U × E →L[ℝ] Y` with `FiniteDimensional ℝ E`, closedness of `Set.range D` follows from
closedness of `Set.range (D.comp inl)`. By Peetre's lemma (`CompactFredholm.SemiFredholm.peetre`),
closedness of `Set.range (D.comp inl)` follows from:
1. Rellich compactness of `W^{k,p} → W^{k-1,p}` on the model cover (`SourceCompactness`);
2. the linearized a priori estimate (`LinearizedEstimate`).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

open ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasRegularityChangeDown

/-- Rellich compactness of `M.U` (equipped with `W^{k,p}`) into the `W^{k-1,p}` seminorm on the
cover `M.H`. -/
def SourceCompactness : Prop :=
  Statement (fun {_ _} _ _ _ _ {_ _ J _ _ Idx} _ data β _ =>
    ∀ A : Finset Idx, ∀ a : StableThickened J β (FinFam data A),
      ∀ k p, ∀ (M : Model a.val k p),
        ∀ u : ℕ → M.U, (∃ R, ∀ n, ‖u n‖ ≤ R) →
          ∃ v : ℕ → ℕ, StrictMono v ∧
            ∀ δ > 0, ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j →
              M.H.norm (k - 1) p (M.H.source (M.ξ (u (v i) - u (v j)))) < δ)

/-- Linearized `W^{k,p}` elliptic a priori estimate at the chart center modulo `W^{k-1,p}`. -/
def LinearizedEstimate : Prop :=
  Statement (fun {_ _} _ _ _ _ {_ _ J _ _ Idx} _ data β _ =>
    Construction data β →
      ∀ A : Finset Idx, ∀ a : StableThickened J β (FinFam data A),
        ∀ k p, ∀ (M : Model a.val k p) (f : Chart M),
          ∃ C : ℝ, 0 < C ∧ ∀ u : M.U,
            ‖u‖ ≤ C * (M.H.norm (k - 1) p (M.H.source (M.ξ u)) +
              ‖fderiv ℝ f.F f.center (u, 0)‖))

/-- Adding a finite-dimensional factor to the domain preserves closedness of the range of a
continuous linear map. -/
theorem isClosed_range_prod_of_left {U E Y : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : U × E →L[ℝ] Y)
    (hU : IsClosed (Set.range (D.comp (ContinuousLinearMap.inl ℝ U E)))) :
    IsClosed (Set.range D) := by
  let D_U : U →L[ℝ] Y := D.comp (ContinuousLinearMap.inl ℝ U E)
  let D_E : E →L[ℝ] Y := D.comp (ContinuousLinearMap.inr ℝ U E)
  let R : Submodule ℝ Y := LinearMap.range D_U.toLinearMap
  have hRclosed : IsClosed (R : Set Y) := hU
  letI : IsClosed (R : Set Y) := hRclosed
  let S : Submodule ℝ (Y ⧸ R) := LinearMap.range (R.mkQ.comp D_E.toLinearMap)
  have hSfin : FiniteDimensional ℝ S := inferInstance
  have hSclosed : IsClosed (S : Set (Y ⧸ R)) := Submodule.closed_of_finiteDimensional S
  have hpre : IsClosed (R.mkQ ⁻¹' (S : Set (Y ⧸ R))) :=
    hSclosed.preimage (QuotientAddGroup.continuous_mk)
  have heq : Set.range D = R.mkQ ⁻¹' (S : Set (Y ⧸ R)) := by
    ext y
    constructor
    · rintro ⟨⟨u, e⟩, rfl⟩
      have hdecomp : D (u, e) = D_U u + D_E e := by
        have hpair : (u, e) = (u, 0) + (0, e) := by ext <;> simp
        conv_lhs => rw [hpair, map_add]
        rfl
      rw [Set.mem_preimage, SetLike.mem_coe, hdecomp, map_add]
      have h0 : R.mkQ (D_U u) = 0 := (Submodule.Quotient.mk_eq_zero R).mpr ⟨u, rfl⟩
      rw [h0, zero_add]
      exact ⟨e, rfl⟩
    · intro hy
      rw [Set.mem_preimage, SetLike.mem_coe] at hy
      obtain ⟨e, he⟩ := hy
      have hsub : y - D_E e ∈ R := by
        rw [← Submodule.Quotient.mk_eq_zero R]
        change R.mkQ (y - D_E e) = 0
        change R.mkQ (D_E e) = R.mkQ y at he
        rw [map_sub, ← he, sub_self]
      obtain ⟨u, hu⟩ := hsub
      refine ⟨(u, e), ?_⟩
      have hpair : (u, e) = (u, 0) + (0, e) := by ext <;> simp
      rw [hpair, map_add]
      change D_U u + D_E e = y
      change D_U u = y - D_E e at hu
      rw [hu, sub_add_cancel]
  rw [heq]
  exact hpre

/-- Peetre reduction: `SourceCompactness` and `LinearizedEstimate` imply `ClosedRange`. -/
theorem closedRange_of_estimate_and_compactness
    (hComp : SourceCompactness) (hEst : LinearizedEstimate) : ClosedRange := by
  intro E X _ _ _ _ M_symp atlas J β D_met g n hDM hHol Idx _ data hConst A a k p M f
  let D : M.U × M.E →L[ℝ] M.Y := fderiv ℝ f.F f.center
  let D_U : M.U →L[ℝ] M.Y := D.comp (ContinuousLinearMap.inl ℝ M.U M.E)
  let q : M.U → ℝ := fun u => M.H.norm (k - 1) p (M.H.source (M.ξ u))
  obtain ⟨C, hC, hE⟩ := hEst M_symp atlas J β D_met g n hDM hHol Idx data hConst A a k p M f
  have hK : ∀ ξ : ℕ → M.U, (∃ R, ∀ n, ‖ξ n‖ ≤ R) → ∃ v : ℕ → ℕ, StrictMono v ∧
      ∀ δ > 0, ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j → q (ξ (v i) - ξ (v j)) < δ :=
    hComp M_symp atlas J β D_met g n hDM hHol Idx data A a k p M
  have hclosedU : IsClosed (Set.range D_U) :=
    (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.SemiFredholm.peetre
      D_U q C hC hE hK).1
  exact isClosed_range_prod_of_left D hclosedU

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

end
