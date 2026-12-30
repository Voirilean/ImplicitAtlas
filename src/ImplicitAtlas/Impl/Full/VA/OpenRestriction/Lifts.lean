import ImplicitAtlas.Impl.Full.VA.OpenRestriction.Levels
import ImplicitAtlas.Impl.Full.VA.OpenRestriction.Model

/-! Local projections, including the boundary and shifted dimension conditions. -/

noncomputable section
open Set Topology
namespace ImplicitAtlas.Full.VA.OpenRestrict

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 600000

open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata

variable {X X₀ S S₀ : Type}
  [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace X₀] [CompactSpace X₀] [T2Space X₀]
  [PartialOrder S] [Fintype S] [PartialOrder S₀] [Fintype S₀]
  {ι ι₀ : Type} [DecidableEq ι] [DecidableEq ι₀] {d : ℤ}
  {A : StratifiedAtlas X S ι d} {f : ι₀ ≃ ι}
  {lab₀ : GA.Labels.{0, 0} ι₀} {P : GA.PreAtlas X₀ lab₀}
  {j : X₀ → X} {V : ∀ I : Finset ι, Set (A.atlas.charts.space I)}
  (R : GA.OpenRestriction A.atlas f P j V) (φ : S₀ ↪o S)
  (hv : ∀ (I : Finset ι) (y : A.atlas.charts.space I), y ∈ V I →
      A.chartLevel I y ∈ Set.range φ)

theorem lifts (hP : P.Valid d) (hu : IsUpperSet (range φ))
    (I J : Finset ι₀) (h : I ⊆ J) (y : P.charts.space J) (x : P.charts.space I)
    (hf : GA.Foot P.transitions I J y x) (hx : x ∈ P.charts.reg I) :
    StratifiedLocalProjection (base R φ hv) (GA.Atlas.ofPre P hP) (level R φ hv) I J y := by
  obtain ⟨L, hL⟩ := obstruction R I J
  have hd := dimEq R I
  have hy : A.chartLevel (J.image f) (R.e J y) ∈ range φ :=
    ⟨level R φ hv J y, level_eq R φ hv J y⟩
  rcases A.stratified_lifts _ _ (Finset.image_subset_image h) _ _
      ((R.foot_iff I J y x).mp hf) ((R.reg I x).mp hx) with
    ⟨m, hm, q, hq, hcoord, τ, hbd, hdim, hcell, hlev⟩ |
    ⟨m, hm, q, hq, hyb, hcoord, τ, hbd, hdim, hcell, hlev⟩
  · let p := (q (R.e J y)).1
    rw [hlev _ hq] at hy
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (upper_range φ τ hu) p hy
    let b := shrink p r
    have hb : IsOpenEmbedding b := shrink_open p hr
    have hmem : ∀ z, (τ.pullback b hb.continuous).level z ∈ range φ :=
      fun z => hsub (Metric.mem_ball.mpr (shrink_dist p hr z))
    obtain ⟨q', hq', he⟩ := rechart _ (R.openEmbedding J) q L b hb y hq (shrink_range p r)
    refine Or.inl ⟨m, ?_, q', hq', ?_, relabel φ _ hmem, ?_, ?_,
      cell_relabel φ _ hmem (cellLike_pullback τ _ b hb hcell), ?_⟩
    · exact hm.trans (congrArg (fun n : ℕ => d + (n : ℤ)) hd.symm)
    · intro z hz
      obtain ⟨hs, -, hsnd⟩ := he z hz
      exact ⟨hsnd.trans ((congrArg L (hcoord _ hs).1).trans (hL z)),
        fun hzb => (hcoord _ hs).2 ((R.bd J z).mp hzb)⟩
    · exact congrArg (fun D => φ ⁻¹' D) hbd
    · intro s
      exact (hdim (φ s)).trans (congrArg (fun n : ℕ => A.baseStrata.dim (φ s) + (n : ℤ)) hd.symm)
    · intro z hz
      obtain ⟨hs, hfst, -⟩ := he z hz
      apply φ.injective
      exact (level_eq R φ hv J z).trans ((hlev _ hs).trans
        ((congrArg τ.level hfst.symm).trans (relabel_eq φ _ hmem (q' z).1).symm))
  · let p := (q (R.e J y)).1
    have hp : p.1.val = 0 := (hcoord _ hq).2.mp hyb
    rw [hlev _ hq] at hy
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (upper_range φ τ hu) p hy
    obtain ⟨b, hb, hp', hdistance, hzero⟩ := halfShrink hr p hp
    have hmem : ∀ z, (τ.pullback b hb.continuous).level z ∈ range φ :=
      fun z => hsub (Metric.mem_ball.mpr (hdistance z))
    obtain ⟨q', hq', he⟩ := rechart _ (R.openEmbedding J) q L b hb y hq hp'
    refine Or.inr ⟨m, ?_, q', hq', (R.bd J y).mpr hyb, ?_, relabel φ _ hmem, ?_, ?_,
      cell_relabel φ _ hmem (cellLike_pullback τ _ b hb hcell), ?_⟩
    · exact hm.trans (congrArg (fun n : ℕ => d + (n : ℤ)) hd.symm)
    · intro z hz
      obtain ⟨hs, hfst, hsnd⟩ := he z hz
      refine ⟨hsnd.trans ((congrArg L (hcoord _ hs).1).trans (hL z)),
        (R.bd J z).trans ((hcoord _ hs).2.trans ?_)⟩
      rw [← hfst]
      exact hzero _
    · exact congrArg (fun D => φ ⁻¹' D) hbd
    · intro s
      exact (hdim (φ s)).trans (congrArg (fun n : ℕ => A.baseStrata.dim (φ s) + (n : ℤ)) hd.symm)
    · intro z hz
      obtain ⟨hs, hfst, -⟩ := he z hz
      apply φ.injective
      exact (level_eq R φ hv J z).trans ((hlev _ hs).trans
        ((congrArg τ.level hfst.symm).trans (relabel_eq φ _ hmem (q' z).1).symm))

end ImplicitAtlas.Full.VA.OpenRestrict
end
