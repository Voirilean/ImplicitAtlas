import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCapDense

noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

open Metric

variable {M X F : Type} [TopologicalSpace M] [TopologicalSpace X] [T2Space M]
  [ChartedSpace ℂ M] {p : M → X} {q : ℂ → X} {b : ℝ}

theorem cap_full (hp : Continuous p) (hf : (p ⁻¹' {q 0}).Finite)
    (hb : 0 < b) (hq : InjOn q (ball 0 b)) (ho : 𝓝 (q 0) ≤ map q (𝓝 0))
    (t : Finset F) (e : F → ℕ) (v : F → ℂ → M)
    (hc : ∀ i, ContinuousOn (v i) (cap (e i) b))
    (he : ∀ i z, z ∈ cap (e i) b → p (v i z) = q (z ^ (e i)))
    (hcov : p ⁻¹' (q '' ringDomain 0 b) =
      ⋃ i ∈ t, v i '' rootDomain (e i) (ringDomain 0 b)) :
    p ⁻¹' (q '' ball 0 b) = ⋃ i ∈ t, v i '' cap (e i) b := by
  classical
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hb zero_lt_one)
  have hrb := lt_min_iff.mp hr' |>.1
  have hr1 := lt_min_iff.mp hr' |>.2
  let L := ⋃ i ∈ t, v i '' smallCap (e i) r
  have hL : IsCompact L :=
    t.finite_toSet.isCompact_biUnion (fun i _ =>
      (smallCap_compact _ _).image_of_continuousOn ((hc i).mono (smallCap_sub hrb _)))
  have hs : p ⁻¹' (q '' ball 0 r) \ p ⁻¹' {q 0} ⊆ L := by
    rintro y ⟨⟨z,hz,hy⟩,hne⟩
    have hz' : z ≠ 0 := fun h => hne (hy.symm.trans (congrArg q h))
    have hz0 := mem_ball_zero_iff.mp hz
    have hy' : y ∈ p ⁻¹' (q '' ringDomain 0 b) :=
      ⟨z,⟨norm_pos_iff.mpr hz',hz0.trans hrb⟩,hy⟩
    rw [hcov] at hy'
    obtain ⟨i,hi,w,hw,rfl⟩ := mem_iUnion₂.mp hy'
    have hm := (cap_punctured.mp hw).1
    have heq : w ^ e i = z :=
      hq hm (ball_subset_ball hrb.le hz) ((he i w hm).symm.trans hy.symm)
    exact mem_iUnion₂.mpr ⟨i,hi,w,mem_smallCap hr1.le (by rw [heq];exact hz),rfl⟩
  have hin : p ⁻¹' {q 0} ⊆ L := by
    intro y hy
    by_contra h
    have hm : q '' ball 0 r ∈ 𝓝 (p y) := by
      rw [show p y = q 0 from hy]
      exact ho (image_mem_map (ball_mem_nhds _ hr))
    obtain ⟨w,⟨hw,hL'⟩,hw'⟩ := near_away hf (inter_mem (hp.continuousAt.preimage_mem_nhds hm)
      (hL.isClosed.isOpen_compl.mem_nhds h))
    exact hL' (hs ⟨hw,hw'⟩)
  apply Subset.antisymm
  · rintro y ⟨z,hz,hy⟩
    by_cases h : z = 0
    · obtain ⟨i,hi,w,hw,rfl⟩ := mem_iUnion₂.mp (hin (show y ∈ p ⁻¹' {q 0} from
        hy.symm.trans (congrArg q h)))
      exact mem_iUnion₂.mpr ⟨i,hi,w,smallCap_sub hrb _ hw,rfl⟩
    have h' : y ∈ p ⁻¹' (q '' ringDomain 0 b) :=
      ⟨z,⟨norm_pos_iff.mpr h,mem_ball_zero_iff.mp hz⟩,hy⟩
    rw [hcov] at h'
    obtain ⟨i,hi,w,hw,rfl⟩ := mem_iUnion₂.mp h'
    exact mem_iUnion₂.mpr ⟨i,hi,w,(cap_punctured.mp hw).1,rfl⟩
  intro y hy
  obtain ⟨i,_,w,hw,rfl⟩ := mem_iUnion₂.mp hy
  exact ⟨_,hw,(he i w hw).symm⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
