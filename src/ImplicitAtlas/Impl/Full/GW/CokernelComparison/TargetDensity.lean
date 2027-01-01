import ImplicitAtlas.Impl.Full.GW.CokernelComparison.TargetDensityPiece

/-!
# Density of smooth `(0,1)`-forms in `SobolevForm H k p`

Proves that for every cover `H`, `k : ℕ`, `1 < p`, and `ζ` with `SobolevForm H k p ζ`, there exist
smooth forms `η` arbitrarily close to `ζ` in `formNorm H k p` (valid for all `k ≥ 1`, including
`k = 1` where `ζ` need not be continuous).
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.Impl
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- Smooth `(0,1)`-forms are dense in `SobolevForm H k p` for every `k : ℕ` and `1 < p`. -/
theorem smooth_dense_form (H : Cover a) (k : ℕ) {p : ℝ} (hp1 : 1 < p)
    {ζ : NormalizedSections J a.domain a.u} (hζ : SobolevForm H k p ζ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : NormalizedSections J a.domain a.u, SmoothForm a η ∧ formNorm H k p (η - ζ) < ε := by
  have hp : IsSobolevExponent (ENNReal.ofReal p) := ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩
  obtain ⟨χ, K, hχ_cd, hK_comp, hK_core, hχ_supp, hχ_sum⟩ := exists_smooth_partition_of_unity H
  let δ : ℝ := ε / ((H.count : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  choose η hη_sm hη_bd using fun i =>
    approx_form_piece H k hp1 (χ i) (K i) i (hχ_cd i) (hK_comp i) (hK_core i) (hχ_supp i) hζ hδ
  have hsum_sm : ∀ s : Finset (Fin H.count), SmoothForm a (fun z v => ∑ i ∈ s, η i z v) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simpa using smoothForm_zero H
    | @insert i₀ s hi₀ ih =>
      have heq : (fun z v => ∑ i ∈ insert i₀ s, η i z v) = η i₀ + (fun z v => ∑ i ∈ s, η i z v) :=
        funext fun z => funext fun v => Finset.sum_insert hi₀
      rw [heq]; exact smoothForm_add H (hη_sm i₀) ih
  have hpiece_sob : ∀ i, SobolevForm H k p (fun z v => η i z v - χ i z • ζ z v) := fun i => by
    have hsi : SobolevForm H k p (fun z v => χ i z • ζ z v) := by
      haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
      refine ⟨fun z => by
          obtain ⟨⟨L, hL⟩, hanti⟩ := hζ.1 z
          exact ⟨⟨χ i z • L, funext fun v => by simp [hL]⟩, fun v => by simp [hanti v, _root_.map_smul, smul_neg]⟩,
        fun l i' j' => ?_⟩
      have hM : ∀ r : ℕ, ContDiffOn ℝ r (fun y (_ _ : Unit) => χ i ((H.coord i').symm y)) (H.coord i').target :=
        fun r => contDiffOn_pi.2 fun _ => contDiffOn_pi.2 fun _ => fun y hy =>
          ((contMDiffAt_iff_contDiffAt.1 ((hχ_cd i _).comp y ((H.inv i').contMDiffAt ((H.coord i').open_target.mem_nhds hy)))).of_le
            (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
      obtain ⟨_, _, hmul⟩ := chartCalculus.2.2.1 Unit (H.coord i').target (H.coord i').open_target
        (fun y _ _ => χ i ((H.coord i').symm y)) hM (k - 1) (ENNReal.ofReal p) hp (H.core i') (H.isOpen i') (H.compact i')
      have heq : (fun y => Matrix.mulVec (fun (_ _ : Unit) => χ i ((H.coord i').symm y))
          (fun _ => H.target ζ l i' j' y) ()) = H.target (fun z v => χ i z • ζ z v) l i' j' := funext fun y => by
        simp [Matrix.mulVec, dotProduct, Cover.target, Cover.components, _root_.map_smul]
      exact heq ▸ (hmul (fun y _ => H.target ζ l i' j' y) (fun _ => hζ.2 l i' j')).1 ()
    exact sobolevForm_sub H k hp1 (smoothForm_sobolev (hη_sm i) H k hp1) hsi
  refine ⟨fun z v => ∑ i, η i z v, hsum_sm Finset.univ, ?_⟩
  have hsub_eq : (fun z v => ∑ i, η i z v) - ζ = fun z v => ∑ i, (η i z v - χ i z • ζ z v) :=
    funext fun z => funext fun v => by
      change (∑ i, η i z v) - ζ z v = _
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hχ_sum z, one_smul]
  have htri : ∀ s : Finset (Fin H.count),
      formNorm H k p (fun z v => ∑ i ∈ s, (η i z v - χ i z • ζ z v)) ≤
        ∑ i ∈ s, formNorm H k p (fun z v => η i z v - χ i z • ζ z v) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 : formNorm H k p (0 : NormalizedSections J a.domain a.u) = 0 := by
        refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        rw [show H.target (0 : NormalizedSections J a.domain a.u) l i j = fun _ => 0 by rw [target_zero]]
        exact chartNorm_zero (H.core i) (H.isOpen i) (k - 1) (ENNReal.ofReal p) hp
      exact le_of_eq h0
    | @insert i₀ s hi₀ ih =>
      rw [Finset.sum_insert hi₀]
      have hsum_sob : SobolevForm H k p (fun z v => ∑ i ∈ s, (η i z v - χ i z • ζ z v)) := by
        clear ih hi₀; induction s using Finset.induction_on with
        | empty => exact smoothForm_sobolev (smoothForm_zero H) H k hp1
        | @insert i₁ t hi₁ ih' =>
          have heq : (fun z v => ∑ i ∈ insert i₁ t, (η i z v - χ i z • ζ z v)) =
              (fun z v => η i₁ z v - χ i₁ z • ζ z v) + (fun z v => ∑ i ∈ t, (η i z v - χ i z • ζ z v)) :=
            funext fun z => funext fun v => Finset.sum_insert hi₁
          rw [heq]
          refine ⟨form_add (hpiece_sob i₁).1 ih'.1, fun l i' j' => ?_⟩
          rw [show H.target _ l i' j' = fun y => H.target _ l i' j' y + H.target _ l i' j' y by rw [target_add]]
          obtain ⟨G₁, hG₁⟩ := (hpiece_sob i₁).2 l i' j'; obtain ⟨G₂, hG₂⟩ := ih'.2 l i' j'
          exact ⟨_, addJet (H.core i') (H.isOpen i') (k - 1) (ENNReal.ofReal p) hp _ _ G₁ G₂ hG₁ hG₂⟩
      have hsplit : (fun z v => ∑ i ∈ insert i₀ s, (η i z v - χ i z • ζ z v)) =
          (fun z v => η i₀ z v - χ i₀ z • ζ z v) + (fun z v => ∑ i ∈ s, (η i z v - χ i z • ζ z v)) :=
        funext fun z => funext fun v => Finset.sum_insert hi₀
      rw [hsplit]
      have hle : formNorm H k p ((fun z v => η i₀ z v - χ i₀ z • ζ z v) +
            (fun z v => ∑ i ∈ s, (η i z v - χ i z • ζ z v))) ≤
          formNorm H k p (fun z v => η i₀ z v - χ i₀ z • ζ z v) +
            formNorm H k p (fun z v => ∑ i ∈ s, (η i z v - χ i z • ζ z v)) := by
        unfold formNorm Cover.norm
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun i' _ => Finset.sum_le_sum fun j' _ => ?_
        rw [show H.target _ l i' j' = fun y => H.target _ l i' j' y + H.target _ l i' j' y by rw [target_add]]
        exact chartNorm_add_le (H.core i') (H.isOpen i') (k - 1) (ENNReal.ofReal p) hp _ _
          ((hpiece_sob i₀).2 l i' j') (hsum_sob.2 l i' j')
      exact hle.trans (add_le_add_left ih _)
  rw [hsub_eq]
  calc formNorm H k p (fun z v => ∑ i, (η i z v - χ i z • ζ z v))
      ≤ ∑ i : Fin H.count, formNorm H k p (fun z v => η i z v - χ i z • ζ z v) := htri Finset.univ
    _ ≤ ∑ _i : Fin H.count, δ := Finset.sum_le_sum fun i _ => (hη_bd i).le
    _ = (H.count : ℝ) * (ε / ((H.count : ℝ) + 1)) := by simp [δ]
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (H.count : ℝ) + 1)]
        nlinarith

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
