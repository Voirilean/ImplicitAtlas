import Mathlib
import ImplicitAtlas.Impl.Full.DM.BufferedCousinDecomposition.Geometry

/-!
# Counting the nodes and the special points of the normalization

For a `WorkingCover D` of the central fibre the number `D.δ` of node charts is the number of nodes
of the fibre, and the marks together with both preimages of every node are enumerated by
`Fin (n + 2 * numNodes)`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B}

/-- The number of node charts is the number of nodes of the central fibre. -/
theorem buffered_delta_eq_numNodes (D : WorkingCover F b) :
    D.δ = (F.obj b).val.curve.numNodes := by
  have h : Set.range D.q = (F.obj b).val.curve.nodes := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact D.hq_nodes j
    · intro hx
      exact D.hq_all x hx
  unfold NodalCurve.numNodes
  rw [← h, ← Set.image_univ, Set.ncard_image_of_injective _ D.hq_inj, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The marks and the two preimages of every node, enumerated without repetition. -/
theorem normalization_special_count (D : WorkingCover F b) :
    D.δ = (F.obj b).val.curve.numNodes ∧
    ∃ s : Fin (n + 2 * (F.obj b).val.curve.numNodes) → (F.obj b).val.curve.N,
      Function.Injective s ∧ Set.range s = specialSet F b := by
  refine ⟨buffered_delta_eq_numNodes D, ?_⟩
  have h := finite_ncard_specialSet (F.obj b).val
  obtain ⟨m, f, hf⟩ := h.1.fin_embedding
  have hm : m = n + 2 * (F.obj b).val.curve.numNodes := by
    have h2 := h.2
    rw [← hf, ← Set.image_univ, Set.ncard_image_of_injective _ f.injective, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin] at h2
    unfold NodalCurve.numNodes
    omega
  subst hm
  exact ⟨f, f.injective, hf⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin

end
