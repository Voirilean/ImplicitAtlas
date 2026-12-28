import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Core.Main
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.Main

/-!
# Operator-norm continuity of the pulled-back Floer linearizations (C.13.2)

The patch part and the weighted tail part of the difference are added in the target norm of the
reference datum, which is the norm of `Y`.
-/

noncomputable section
open Filter Topology MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff ENNReal
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator

theorem proved : FloerGeometricTrivializationOperatorContinuous := by
  have hc := Core.proved
  have ht := Tail.proved
  intro T p q k δ x₀ U
  letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
  intro hU hx₀ g D hD
  rw [continuous_iff_continuousAt]
  intro x₁
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  set c := g.toTrivialization.tgtRef.choice with hcdef
  set N : ℝ := 2 * ((c.m : ℝ) + 2) with hNdef
  have hN : 0 < N := by positivity
  have hε' : 0 < ε / (2 * N) := by positivity
  filter_upwards [hc T p q k δ x₀ U hU hx₀ g D hD x₁ _ hε',
    ht T p q k δ x₀ U hU hx₀ g D hD x₁ _ hε'] with x h1 h2
  rw [dist_eq_norm]
  have hb : ‖g.toTrivialization.pull D x - g.toTrivialization.pull D x₁‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    have hr := g.toTrivialization.tgtRef.isRealization
    obtain ⟨η, hη⟩ := hr.exists_rep (g.toTrivialization.pull D x w)
    obtain ⟨η₁, hη₁⟩ := hr.exists_rep (g.toTrivialization.pull D x₁ w)
    have hsub := hr.rel_add _ _ _ _ hη (hr.rel_smul (-1) _ _ hη₁)
    rw [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at hsub
    rw [ContinuousLinearMap.sub_apply, hr.norm_rep _ _ hsub]
    unfold FloerNormChoice.targetNorm FloerNormChoice.alongNorm
    calc _ ≤ ∑ _d : Fin 2, (∑ _j : Fin c.m, ε / (2 * N) * ‖w‖ +
            ∑ _b : Bool, ε / (2 * N) * ‖w‖) := by
          refine Finset.sum_le_sum fun d _ => add_le_add ?_ ?_
          · exact Finset.sum_le_sum fun j _ => h1 w η η₁ hη hη₁ j d
          · exact Finset.sum_le_sum fun b _ => h2 w η η₁ hη hη₁ b d
      _ = ε / 2 * ‖w‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
            nsmul_eq_mul]
          have : (N : ℝ) ≠ 0 := hN.ne'
          rw [hNdef] at this ⊢
          push_cast
          field_simp
          ring
  exact lt_of_le_of_lt hb (by linarith)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator
end
