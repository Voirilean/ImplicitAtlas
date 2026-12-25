import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev

noncomputable section
open Set Metric Filter
open scoped ContDiff Manifold Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp

private theorem tube_cutoff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {W K : Set E} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ W ∧ EqOn χ 1 K := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hW hKW
  have hd : Disjoint (thickening δ K)ᶜ (cthickening (δ/2) K) :=
    disjoint_compl_left_iff_subset.2 (cthickening_subset_thickening' hδ (half_lt_self hδ) K)
  obtain ⟨f, hf0, hf1, -⟩ := exists_smooth_zero_one_of_isClosed
    (modelWithCornersSelf ℝ E) (M := E) isOpen_thickening.isClosed_compl
    isClosed_cthickening hd
  have hts : tsupport (f : E → ℝ) ⊆ cthickening δ K := by
    refine closure_minimal (fun y hy => ?_) isClosed_cthickening
    refine thickening_subset_cthickening _ _ (by_contra fun h => hy ?_)
    exact hf0 h
  refine ⟨f, f.contMDiff.contDiff,
    IsCompact.of_isClosed_subset hK.cthickening (isClosed_tsupport _) hts,
    hts.trans hsub, ?_⟩
  intro y hy
  exact hf1 (thickening_subset_cthickening _ _ (self_subset_thickening (half_pos hδ) K hy))

theorem smoothCompactExtension (n m : ℕ) (W K : Set (ℝ × (Fin n → ℝ)))
    (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    (Φ : ℝ × (Fin n → ℝ) → Fin m → ℝ) (hΦ : ContDiffOn ℝ ∞ Φ W) :
    ∃ (Φ' : ℝ × (Fin n → ℝ) → Fin m → ℝ) (L : NNReal),
      ContDiff ℝ ∞ Φ' ∧ HasCompactSupport Φ' ∧ LipschitzWith L Φ' ∧
        ∀ z ∈ K, Φ' z = Φ z := by
  obtain ⟨χ,hχ,hχc,hχW,hχ1⟩ := tube_cutoff hW hK hKW
  let Ψ := fun z => χ z • Φ z
  have hΨ : ContDiff ℝ ∞ Ψ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ W
    · exact hχ.contDiffAt.smul (hΦ.contDiffAt (hW.mem_nhds hz))
    · have hn : z ∉ tsupport χ := fun h => hz (hχW h)
      have hnh := (isClosed_tsupport χ).isOpen_compl.mem_nhds hn
      refine (contDiffAt_const (c := (0 : Fin m → ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hnh] with y hy
      have hh : χ y=0 := image_eq_zero_of_nmem_tsupport hy
      simp [Ψ,hh]
  have hsupp : Function.support Ψ ⊆ Function.support χ := by
    intro z hz
    by_contra h
    have hh : χ z = 0 := by simpa [Function.support] using h
    exact hz (by simp [Ψ,hh])
  have hΨc : HasCompactSupport Ψ :=
    IsCompact.of_isClosed_subset hχc (isClosed_tsupport Ψ) (closure_mono hsupp)
  obtain ⟨B,hB⟩ := (hΨ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hΨc.fderiv ℝ)
  let L : NNReal := Real.toNNReal B
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hLip : LipschitzWith L Ψ := by
    apply lipschitzWith_of_nnnorm_fderiv_le (hΨ.differentiable (by simp))
    intro z
    exact_mod_cast (show ‖fderiv ℝ Ψ z‖ ≤ (L : ℝ) by
      rw [show (L : ℝ) = B from Real.coe_toNNReal B hB0]
      exact hB z)
  refine ⟨Ψ,L,hΨ,hΨc,hLip,?_⟩
  intro z hz
  have hh : χ z=1 := hχ1 hz
  simp [Ψ,hh]

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
