import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Proof
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Interior.Proof
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Product.Proof
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Simplex.Proof

/-!
# Corner atlas of a one-dimensional space of broken gradient lines

Assembly of the local charts: interior points and two-piece breakings for `n = 0`
(Weber Thm. 3.9), the product chart for `n = 1` and the simplex charts for `n ≥ 2`
(Pardon Prop. 10.5.2, Wehrheim Thm. 2.3).
-/

noncomputable section

open scoped Manifold ContDiff Topology NNReal
open Set
open ImplicitAtlas.Full ImplicitAtlas.Full.MC

namespace ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas

/-- A one-dimensional space of broken gradient lines is a topological manifold with corners whose
breaking stratum is the set of two-piece concatenations. -/
theorem proved :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
      ∀ (J : CompatibleJ M) (f : X → ℝ) (F : GradientFlow J f), IsMorseSmale F →
      ∀ (n : ℕ) (Λ : Type) (p q : X × Λ), BrokenPairStatement J f n Λ p q := by
  intro E _ _ X _ _ M J f _ _ n Λ p q F hF hd
  haveI := M.compact
  haveI := M.hausdorff
  haveI := M.symp.manifold
  haveI := M.symp.finite
  have hf : IsMorse E f := hF.1
  have htopo := (ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo.proved E X M J f hf).1 n Λ p q
  have hchart : ∀ x : MorseSpace J f n Λ p q,
      ∃ c : CornersChart (MorseSpace J f n Λ p q) 1, x ∈ c.e.source ∧
        ∀ y ∈ c.e.source, c.breaks y + 1 = y.pieces ∧ c.depth y = c.breaks y + y.faceDepth := by
    intro x
    rcases n with _ | _ | n
    · have hfs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f := hf.1
      have hex := ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.proved E X M
      obtain ⟨_, huniq, hdesc, hfixed⟩ := hex.1 J f hfs
      have hfix : ∀ z ∈ criticalLocus E f, ∀ t, F.act t z = z := fun z hz => (hfixed F z).1 hz
      have hind : morseIndex E f p.1 = morseIndex E f q.1 + 2 := by
        unfold trajectoryDimension at hd
        omega
      rcases Glue.Neigh.pieces_le F hdesc huniq hfix hF hind x with h | h
      · exact Interior.proved E X M J f F hF Λ p q hd x h
      · exact Glue.proved E X M J f F hF Λ p q hd x h
    · exact Product.proved E X M J f F hF Λ p q hd x
    · exact Simplex.proved E X M J f F hF (n + 2) (by omega) Λ p q hd x
  let A : TopologicalManifoldWithCorners (MorseSpace J f n Λ p q) 1 :=
    { hausdorff := htopo.1
      countable := htopo.2
      charts := {c | ∀ y ∈ c.e.source,
        c.breaks y + 1 = y.pieces ∧ c.depth y = c.breaks y + y.faceDepth}
      covers := fun y => by
        obtain ⟨c, hy, hc⟩ := hchart y
        exact ⟨c, hc, hy⟩
      compatible := fun c hc d hd' y hy => by
        have h1 := hc y hy.1
        have h2 := hd' y hy.2
        constructor <;> omega }
  have ha : IsMorseCornerAtlas A := fun c hc x hx => hc x hx
  refine ⟨A, ha, (ha.breaking_eq 1).trans (stratum_eq_concatenations 2), ?_⟩
  rw [ha.corner_eq]
  have he : brokenPairLocus J f n Λ p q = MorseSpace.stratum (k := 2) :=
    (stratum_eq_concatenations 2).symm
  rw [he]
  ext x
  obtain ⟨c, hc, hx⟩ := A.covers x
  obtain ⟨hb, ht⟩ := ha c hc x hx
  have hm := c.depth_le x
  change c.depth x ≤ 1 at hm
  simp only [MorseSpace.stratum, mem_union, mem_setOf_eq]
  omega

end ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas
