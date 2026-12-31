import ImplicitAtlas.Impl.Full.GW.NodalIndexTransfer.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.SemiFredholm.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Compact.Basic

/-! The weighted row of Pardon (B.5.7). Closed range comes from the compact
estimate, while finite codimension follows from the ordinary cokernel. -/
noncomputable section

namespace ImplicitAtlas.Full.GW.NodalIndex
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm

theorem transfer_weighted {U Y : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D : U →L[ℝ] Y) {m : ℤ}
    (hD : fredholmCondition D) (hm : operatorIndex D = m) : WeightedTransfer D m := by
  intro V Y' Z _ _ _ _ _ _ _ _ D' i j h hi hj hd hl R hR he
  obtain ⟨C, hC, he⟩ := he
  have hK : IsClosed (Set.range D') ∧ FiniteDimensional ℝ (LinearMap.ker D'.toLinearMap) := by
    apply SemiFredholm.peetre D' (fun x => ‖R x‖) C hC
    · intro x
      rw [add_comm]
      exact he x
    · rintro x ⟨r, hr⟩
      obtain ⟨_, φ, hφ, ht⟩ := DeterminantFamily.Compact.exists_subseq_of_compact hR x r hr
      refine ⟨φ, hφ, fun δ hδ => ?_⟩
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq δ hδ
      refine ⟨N, fun a b ha hb => ?_⟩
      rw [map_sub, ← dist_eq_norm]
      exact hN a ha b hb
  let N := LinearMap.range D'.toLinearMap
  haveI : IsClosed (N : Set Y') := by simpa only [N, LinearMap.range_coe] using hK.1
  let g := squareCokernelMap D D' i j h
  haveI := hD.2.2
  have hg : Function.Surjective g := by
    have hq : DenseRange N.mkQ := N.mkQ_surjective.denseRange
    have hcont : Continuous N.mkQ := continuous_quot_mk
    have hclosed := (LinearMap.range g).closed_of_finiteDimensional
    have hsub : N.mkQ '' Set.range j ⊆ (LinearMap.range g : Set (Y' ⧸ N)) := by
      rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨(LinearMap.range D.toLinearMap).mkQ y, squareCokernelMap_mk D D' i j h y⟩
    intro y
    exact closure_minimal hsub hclosed ((hq.dense_image hcont hd) y)
  have hD' : fredholmCondition D' :=
    ⟨hK.1, hK.2, FiniteDimensional.of_surjective g hg⟩
  have hc := AN.linearizationFredholm_of_lift D D' i j h hi hj hd hD hD' hl
  exact ⟨hc, hc.2.2.2.2.symm.trans hm⟩

end ImplicitAtlas.Full.GW.NodalIndex
end
