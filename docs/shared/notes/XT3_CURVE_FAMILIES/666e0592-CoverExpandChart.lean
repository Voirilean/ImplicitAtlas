import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverAuxChart

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {K T : Type} [TopologicalSpace T] [Finite K]
  (e : K → ℕ) (R : K → ℝ) (g : K → PartialHomeomorph ℂ T)
  (he : ∀ k, 0 < e k) (hr : ∀ k, 0 < R k)
  (hs : ∀ k, (g k).source = cap (e k) (R k))
  (hd : Pairwise (fun j k => Disjoint (g j).target (g k).target))

omit [Finite K] in
theorem spare_avoids (k : K) (he : ∀ k, 0 < e k) (hr : ∀ k, 0 < R k) :
    g k 0 ∉ spare e R g := by
  intro h
  apply h
  refine mem_iUnion.mpr ⟨k,0,?_,rfl⟩
  change ‖(0 : ℂ) ^ e k‖ ≤ R k/2
  rw [zero_pow (he k).ne',norm_zero]
  exact (half_pos (hr k)).le

namespace Rechart

include he hr hs hd in
theorem expand [T2Space T] [Nonempty T] [A : ChartedSpace ℂ T] [IsManifold 𝓘(ℂ,ℂ) ω T]
    (hg : ∀ k, compatible (g k).symm)
    (P : Set T) (hp : P.Finite) (m : ℕ) {ρ : ℝ} (hrho : 0 < ρ) :
    ∃ (B : ChartedSpace ℂ T) (u : Fin m → T),
      (letI := B; IsManifold 𝓘(ℂ,ℂ) ω T) ∧ transport A B ∧
      (∀ k, B.chartAt (g k 0) = (g k).symm) ∧
      (∀ j, B.chartAt (u j) (u j) = 0) ∧
      (∀ j, Metric.closedBall 0 ρ ⊆ (B.chartAt (u j)).target) ∧
      (∀ j, (B.chartAt (u j)).symm '' Metric.closedBall 0 ρ ⊆ spare e R g \ P) ∧
      Pairwise (fun j k => Disjoint ((B.chartAt (u j)).symm '' Metric.closedBall 0 ρ)
        ((B.chartAt (u k)).symm '' Metric.closedBall 0 ρ)) := by
  have ho := spare_open e R g he hr hs
  obtain ⟨y,hy,_⟩ := spare_meets e R g he hr hs hd (Classical.arbitrary T)
  obtain ⟨u,c,hu,hum,hc,h0,hcap,hsub,hdis⟩ :=
    auxiliary ho ⟨y,hy⟩ P hp m hrho
  let p := Sum.elim (fun k => g k 0) u
  let a := Sum.elim (fun k => (g k).symm) c
  have hi : Function.Injective p := by
    rintro (k|j) (l|i) h
    · exact congrArg Sum.inl (centres_injective he hr hs hd h)
    · exact False.elim (spare_avoids e R g k he hr ((show g k 0 = u i from h).symm ▸ hum i))
    · exact False.elim (spare_avoids e R g l he hr ((show u j = g l 0 from h) ▸ hum j))
    exact congrArg Sum.inr (hu h)
  have hco : ∀ j, compatible (a j) := by
    rintro (k|j)
    · exact hg k
    exact hc j
  have hm : ∀ j, p j ∈ (a j).source := by
    rintro (k|j)
    · exact (g k).map_source ((hs k).symm ▸ cap_zero (he k) (hr k))
    exact (h0 j).1
  obtain ⟨B,hB,hat,hB'⟩ := prescribe p hi a hco hm
  obtain ⟨hM,ht⟩ := promote (A := A) B hB' hat
  have hcu : ∀ j, B.chartAt (u j) = c j := fun j => hB (.inr j)
  refine ⟨B,u,hM,ht,fun k => hB (.inl k),?_,?_,?_,?_⟩
  · intro j
    rw [hcu]
    exact (h0 j).2
  · intro j
    rw [hcu]
    exact hcap j
  · intro j
    rw [hcu]
    exact hsub j
  intro j i h
  rw [hcu,hcu]
  exact hdis h

end Rechart

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
