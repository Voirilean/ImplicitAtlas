import ImplicitAtlas.Specs.Full.GW.AtlasFamily
import ImplicitAtlas.Specs.Full.GW.AtlasFamilyTwoPaths
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Back.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Forward.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Basic

noncomputable section

open scoped Topology
open Filter
open ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasRegularityStages

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Basic

/-- Forward transport preserves the evaluation functional `σ.L` near `p = 0`:
`w.Insert p false` preserves both `w.coeff` and `g.coreField` on `disk 2 ⊇ disk 1`,
and `g.frame` is a linear equivalence. -/
private lemma forward_eval_preserved {I : Context} {g : G I} {w : W g} {σ : Sites w}
    (hw : w.Good) (hσ : Indexed σ) :
    ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f 0).X, σ.L p (w.forward p ξ) = σ.L 0 ξ := by
  have hσ0 := hσ.1.2.2.self_of_nhds
  filter_upwards [hσ.1.2.2, hw.2.2.2.2.2] with p hσp hwp ξ
  rw [hσp.2, hσ0.2]
  congr 1
  have hins := hwp.2.2.2.1 ξ
  refine Prod.ext ?_ ?_
  · funext i
    simp only [Sites.obs, ImplicitAtlas.Full.AN.siteEvaluation, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply]
    congr 1
    rw [hσp.1, hσ0.1]
    have hz2 : (σ.s.q i).val.2 ∈ disk 2 :=
      Metric.ball_subset_ball (by norm_num) (σ.s.q i).property.1
    exact (g.frame (σ.s.q i).val.1 (σ.s.q i).val.2).injective
      (hins.2.1 (σ.s.q i).val.1 (σ.s.q i).val.2 hz2)
  · simp only [Sites.obs, ImplicitAtlas.Full.AN.siteEvaluation,
      ImplicitAtlas.Full.AN.perturbationProjection, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.comp_apply]
    congr 1
    exact hins.1

theorem proved : ImplicitAtlas.Full.GW.AtlasFamily.TwoPaths := by
  intro I g w σ hg hw hσ
  obtain ⟨C₁, hC₁0, hback⟩ := Back.Basic.proved I g w σ hg hw hσ
  obtain ⟨C₂, hC₂0, hfwd⟩ := Forward.Basic.proved I g w σ hg hw hσ
  let C : ℝ := max C₁ C₂
  have hC0 : 0 < C := lt_of_lt_of_le hC₁0 (le_max_left C₁ C₂)
  have hbf : ∀ᶠ p in 𝓝 (0 : g.D.P), ‖w.back p‖ ≤ C ∧ ‖w.forward p‖ ≤ C := by
    filter_upwards [hback, hfwd] with p hb hf
    exact ⟨le_trans hb (le_max_left C₁ C₂), le_trans hf (le_max_right C₁ C₂)⟩
  refine ⟨C, hC0, ?_, ?_⟩
  · filter_upwards [hbf, forward_eval_preserved hw hσ] with p hbfp hevp
    exact ⟨hbfp.1, hbfp.2, hevp⟩
  · intro A hA
    rw [Metric.tendsto_nhds]
    intro ε hε
    let ε' : ℝ := (ε / 2) ^ 2 / 2
    have hε' : 0 < ε' := by positivity
    have hcore := CoreDefect.Basic.proved I g w σ hg hw hσ ⟨C, hC0, hbf⟩ A hA ε' hε'
    have hneck := NeckDefect.Basic.proved I g w σ hg hw hσ ⟨C, hC0, hbf⟩ A hA ε' hε'
    filter_upwards [hw.2.2.2.2.2, hcore, hneck] with p hwp hcp hnp
    have hop : ‖(w.f p).D.comp ((w.forward p).comp (A.comp (w.back p))) - 1‖ ≤ ε / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
      have htsq := hwp.1.2.2.2.1 ((w.f p).D (w.forward p (A (w.back p η))) - η)
      obtain ⟨_, a, b, ha, hb, hsum⟩ := htsq
      have hca := hcp η a ha
      have hnb := hnp η b hb
      have hsq :
          ‖((w.f p).D.comp ((w.forward p).comp (A.comp (w.back p))) - 1) η‖ ^ 2 ≤
            ((ε / 2) * ‖η‖) ^ 2 := by
        change ‖(w.f p).D (w.forward p (A (w.back p η))) - η‖ ^ 2 ≤ ((ε / 2) * ‖η‖) ^ 2
        rw [hsum]
        have h1 : (∑ i, a i) + ∑ j, b j ≤ (ε' + ε') * ‖η‖ ^ 2 := by linarith
        have h2 : (ε' + ε') * ‖η‖ ^ 2 = ((ε / 2) * ‖η‖) ^ 2 := by
          dsimp [ε']
          ring
        linarith
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact lt_of_le_of_lt hop (half_lt_self hε)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Basic
