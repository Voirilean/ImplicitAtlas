import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverPowChart

noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

open scoped Manifold ContDiff
open Metric

variable {M X : Type} [TopologicalSpace M] [TopologicalSpace X] [T2Space M] [T2Space X]
  [ChartedSpace ℂ M] [ChartedSpace ℂ X] [CompactSpace M]
  {p : M → X} {q : ℂ → X}

theorem lifted_discs {d : ℕ} {B : Set X} {b : ℝ}
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p)
    (hf : ∀ x, (p ⁻¹' {x}).Finite)
    (hT : ∀ x : B, ∃ T : Trivialization (Fin d) (restricted p B), x ∈ T.baseSet)
    (hb : 0 < b)
    (hq : ∀ z ∈ ball 0 b, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω q z)
    (hi : InjOn q (ball 0 b)) (hm : MapsTo q (ringDomain 0 b) B) :
    ∃ (P : Equiv.Perm (Fin d)) (t : Finset (Fin d)) (c : Fin d → PartialHomeomorph ℂ M),
      (∀ i, (c i).source = cap (degreeAt P i) b) ∧
      (∀ i z, z ∈ (c i).source → p (c i z) = q (z ^ degreeAt P i)) ∧
      (∀ i z, z ∈ (c i).source → ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (c i) z) ∧
      (∀ i z, z ∈ (c i).target → ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (c i).symm z) ∧
      (∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (c i).target (c j).target) ∧
      p ⁻¹' (q '' ball 0 b) = ⋃ i ∈ t, (c i).target := by
  have hs : ringDomain 0 b ⊆ ball 0 b := fun _ h => mem_ball_zero_iff.mpr h.2
  have hc : ContinuousOn q (ringDomain 0 b) :=
    fun z hz => (hq z (hs hz)).continuousAt.continuousWithinAt
  obtain ⟨P,t,u,hu,hui,he,hd,hcov⟩ := embedded_cover hT le_rfl hb hc (hi.mono hs) hm
  have hq0 := hq _ (mem_ball_self hb)
  choose v hv hvc hvi hve using fun i =>
    cap_extension (degreeAt_pos P i) hb hp.continuous (hf _) hq0.continuousAt hi
      (hu i) (hui i) (he i)
  choose c hcs hcu hct hhol hinv using fun i =>
    pow_chart hp hf cap_open (hvi i) (hvc i) (fun _ hz => hq _ hz) (hve i)
  have hsub : ∀ i, (c i).target \ p ⁻¹' {q 0} ⊆
      u i '' rootDomain (degreeAt P i) (ringDomain 0 b) := by
    intro i
    rw [hct]
    rintro _ ⟨⟨z,hz,rfl⟩,hne⟩
    have hz' : z ≠ 0 := by
      intro h
      exact hne ((hve _ _ hz).trans (congrArg q (by rw [h,zero_pow (degreeAt_pos P i).ne'])))
    have h' := cap_punctured.mpr ⟨hz,hz'⟩
    exact ⟨_,h',(hv i h').symm⟩
  refine ⟨P,t,c,hcs,?_,hhol,hinv,?_,?_⟩
  · intro i z hz
    rw [hcu]
    exact hve _ _ ((hcs i) ▸ hz)
  · intro i hi j hj hne
    exact cap_dense_disjoint (hf _) (c i).open_target (c j).open_target
      ((hd i hi j hj hne).mono (hsub i) (hsub j))
  simp only [hct]
  refine cap_full hp.continuous (hf _) hb hi (sheet_open_at isOpen_ball hi
    (mem_ball_self hb) hq0) t (degreeAt P) v hvc hve ?_
  rw [hcov]
  exact iUnion_congr (fun i => iUnion_congr fun _ => (hv i).image_eq.symm)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
