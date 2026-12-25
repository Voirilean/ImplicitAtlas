import Mathlib
import ImplicitAtlas.Impl.Full.DM.BufferedCousinDecomposition.Count
import ImplicitAtlas.Impl.Full.DM.BufferedCousinDecomposition.Local
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.VectorCohomology.Basic

/-!
# The finite `H¹` decomposition on the buffered working cover

Every compatible datum of the linear problem is a combination of at most `3g - 3 + n - δ` fixed
data plus the coboundary of admissible fields: encode the datum as a Čech cocycle on the
normalization of the central fibre, apply the first cohomology bound of the nodal curve, and read
the result back in the working charts.

Kodaira–Spencer, Acta Math. 100 (1958); Deligne–Mumford 1969, §1.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B}

/-- **The buffered decomposition.** -/
theorem decompose_buffered (D : WorkingCover F b) (hg : stableRange g n) :
    ∃ K : Fin (3 * g + n - 3 - D.δ) → Dat D, (∀ a, D.DatOk (K a)) ∧
      ∀ z : Dat D, D.DatOk z →
        ∃ (t : Fin (3 * g + n - 3 - D.δ) → ℂ) (x : Sol D),
          x.v = 0 ∧ D.Adm x ∧
          (∀ i j, ∀ z' ∈ D.Ov i j, z.θ i j z' = (∑ a, t a * (K a).θ i j z') + D.δw x.w i j z') ∧
          (∀ i j, ∀ z' ∈ D.Ax i j,
            z.θx i j z' = (∑ a, t a * (K a).θx i j z') + D.δx x.w x.u i j z') ∧
          (∀ i j, ∀ z' ∈ D.Ay i j,
            z.θy i j z' = (∑ a, t a * (K a).θy i j z') + D.δy x.w x.uy i j z') := by
  obtain ⟨C⟩ := normalization_charts D
  obtain ⟨hδ, s, hsi, hs⟩ := normalization_special_count D
  have hnodes : (F.obj b).val.curve.numNodes ≤ 3 * g + n - 3 := by
    rcases Set.eq_empty_or_nonempty (F.obj b).val.curve.nodes with h | h
    · have h0 : (F.obj b).val.curve.numNodes = 0 := by
        show (F.obj b).val.curve.nodes.ncard = 0
        rw [h, Set.ncard_empty]
      omega
    · exact ncard_nodes_le (F.obj b).val (F.obj b).property h
  have hs' : Set.range s = ((F.obj b).val.curve.ν ⁻¹' Set.range (F.obj b).val.mark) ∪
      (F.obj b).val.curve.branchPoints := by
    rw [hs]
    exact Set.union_comm _ _
  obtain ⟨κ, hκ, hsolve⟩ := nodal_h1_bound g n hg (F.obj b) hnodes s hsi hs' (NI D) C.U
    C.isOpen C.cover
  have e : 3 * g + n - 3 - D.δ = 3 * g + n - 3 - (F.obj b).val.curve.numNodes := by rw [hδ]
  refine ⟨fun a => readDat C (κ (Fin.cast e a)),
    fun a => (cech_transport C s hs).2 _ (hκ _), fun z hz => ?_⟩
  obtain ⟨θ, hθ, hsame⟩ := (cech_transport C s hs).1 z hz
  obtain ⟨t, w, hw, heq⟩ := hsolve θ hθ
  have hdec := (local_transport C s hs).2 _ θ (fun a => κ (Fin.cast e a))
    (fun a => t (Fin.cast e a)) w z hsame (fun i j x hx => by
      rw [heq i j x hx]
      exact congrArg (· + (w j x - w i x))
        (Equiv.sum_comp (finCongr e) (fun a => t a * κ a i j x)).symm)
  exact ⟨fun a => t (Fin.cast e a), readSol C w, rfl, (local_transport C s hs).1 w hw,
    hdec.1, hdec.2.1, hdec.2.2⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
end
