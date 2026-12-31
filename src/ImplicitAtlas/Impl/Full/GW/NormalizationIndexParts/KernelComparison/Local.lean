import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.KernelComparison.Graph
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.KernelComparison.Calculus

noncomputable section
open scoped Manifold ContDiff Topology Classical Matrix
open MeasureTheory Filter Set ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components
open ImplicitAtlas.Full.GW.NodalIndex
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.KernelComparison

variable {Γ : NodalCurve} {n : ℕ} {d : Divisors Γ n} {K : ConnectedComponents Γ.N}
  {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  {B : CompactNormalizedBundle Γ.N A ι} {τ : FrameFamily Γ A ι n}

abbrev Gauge (ι : Type) (n : ℕ) := (Fin n → ℂ) ≃ₗ[ℝ] (ι → ℝ)

def Kills (B : CompactNormalizedBundle Γ.N A ι) (d : Divisors Γ n)
    (τ : FrameFamily Γ A ι n) : Prop :=
  ∀ (K : ConnectedComponents Γ.N) (p : Piece ℂ K), Regular d p →
    ∀ a, p.val ∈ (B.S.chart a).source → ∀ v,
      (B.localOperator a).applySmooth (fun y => τ a ((B.S.chart a).symm y) v)
        (B.S.chart a p.val) = 0

omit [DecidableEq ι] in
theorem smooth_e {p : Piece ℂ K} {e : Piece ℂ K → Gauge ι n} {U : Set (Piece ℂ K)}
    (hU : IsOpen U) (hp : p ∈ U)
    (he : ∀ v, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ι → ℝ) ∞ (fun q => e q v) U)
    (v : Fin n → ℂ) :
    ContDiffAt ℝ 1 (fun z => e ((chartAt ℂ p).symm z) v) (chartAt ℂ p p) := by
  have h := (contMDiffAt_iff.mp ((he v).contMDiffAt (hU.mem_nhds hp))).2
  rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h
  exact h.of_le (by simp)

theorem regular_chart (hB : HolomorphicCharts Γ B) (hs : SplitFrames Γ B d τ)
    (p : Piece ℂ K) (hp : Regular d p) :
    ∃ (a : A) (E : PlaneCoord → Gauge ι n),
      p.val ∈ (B.S.chart a).source ∧
      (∀ v, ContDiffAt ℝ 1 (fun y => E y v) (B.S.chart a p.val)) ∧
      (∀ v, E (B.S.chart a p.val) (Complex.I • v) =
        B.J.J a (B.S.chart a p.val) *ᵥ E (B.S.chart a p.val) v) ∧
      ∀ᶠ y in 𝓝 (B.S.chart a p.val), Regular d (inPiece B p a y) ∧
        (inPiece B p a y).val = (B.S.chart a).symm y ∧
        ∀ v, τ a ((B.S.chart a).symm y) v = E y v := by
  obtain ⟨a,U,e,hU,hu,-,hc,he,hJ,hd,ht⟩ := hs K p
  have ha := hc p hu
  have h0 : inPiece B p a (B.S.chart a p.val) = p := by
    unfold inPiece
    rw [(B.S.chart a).left_inv ha]
    exact (chartAt ℂ p).left_inv (mem_chart_source ℂ p)
  refine ⟨a, fun y => e (inPiece B p a y), ha, fun v => ?_, ?_, ?_⟩
  · have h := smooth_e hU hu he v
    have h' := chart_out hB p.val a ha
    exact ContDiffAt.comp (f := fun y => chartAt ℂ p.val ((B.S.chart a).symm y)) (B.S.chart a p.val) (by rw [(B.S.chart a).left_inv ha]; exact h :
      ContDiffAt ℝ 1 (fun z => e ((chartAt ℂ p).symm z) v)
        (chartAt ℂ p.val ((B.S.chart a).symm (B.S.chart a p.val)))) h'
  · simp only [h0]
    exact hJ p hu
  · obtain ⟨hl,hv⟩ := inPiece_limit hB p a ha
    filter_upwards [hl.eventually (hU.eventually_mem hu), hv] with y hy hy'
    refine ⟨by
      by_cases h : inPiece B p a y = p
      · rw [h]; exact hp
      · exact hd _ hy h, hy', fun v => ?_⟩
    rw [← hy', ht _ hy (.inr hp) a (hc _ hy) v,
      B.T.trans_self a _ (hc _ hy), Matrix.one_mulVec]
    simp only [show ∀ j, d K j p = 0 from hp, zpow_zero, one_mul]

theorem local_cr (hB : HolomorphicCharts Γ B) (hs : SplitFrames Γ B d τ)
    (hk : Kills B d τ) (p : Piece ℂ K) (hp : Regular d p) :
    ∃ a, p.val ∈ (B.S.chart a).source ∧
      ∀ (r : PlaneCoord → ι → ℝ) (g : PlaneCoord → Fin n → ℂ),
        (∀ᶠ y in 𝓝 (B.S.chart a p.val),
          r y = τ a ((B.S.chart a).symm y) (g y)) →
        ContDiffAt ℝ 1 r (B.S.chart a p.val) →
        ((B.localOperator a).applySmooth r (B.S.chart a p.val) = 0 ↔
          DifferentiableAt ℂ (g ∘ xy) (zz (B.S.chart a p.val))) := by
  obtain ⟨a,E,ha,hE,hJ,ht⟩ := regular_chart hB hs p hp
  let y := B.S.chart a p.val
  let L := fun x => ((E x).toContinuousLinearEquiv : (Fin n → ℂ) →L[ℝ] (ι → ℝ))
  have he : ContDiffAt ℝ 1 L y := smooth_family hE
  have congr (u v : PlaneCoord → ι → ℝ) (h : u =ᶠ[𝓝 y] v) :
      (B.localOperator a).applySmooth u y = (B.localOperator a).applySmooth v y := by
    unfold ChartFirstOrder.applySmooth
    rw [h.eq_of_nhds, h.fderiv_eq]
  have hkill (v) : (B.localOperator a).applySmooth (fun x => L x v) y = 0 := by
    rw [← hk K p hp a ha v]
    apply congr
    filter_upwards [ht] with x hx
    exact (hx.2.2 v).symm
  refine ⟨a, ha, fun r g h hr => ?_⟩
  have h' : r =ᶠ[𝓝 y] fun x => L x (g x) := by
    filter_upwards [h, ht] with x hx hx'
    exact hx.trans (hx'.2.2 _)
  have hg : ContDiffAt ℝ 1 g y := by
    apply (smooth_inv (f := E) hE hr).congr_of_eventuallyEq
    filter_upwards [h'] with x hx
    rw [hx]
    exact ((E x).symm_apply_apply (g x)).symm
  rw [congr _ _ h']
  exact frame_cr B a L (he.differentiableAt le_rfl) (E y).injective hJ hkill
    (hg.differentiableAt le_rfl)

theorem regular_nhds (hs : SplitFrames Γ B d τ)
    (p : Piece ℂ K) (hp : Regular d p) : ∀ᶠ q in 𝓝 p, Regular d q := by
  obtain ⟨a,U,e,hU,hu,-,-,-,-,hd,-⟩ := hs K p
  filter_upwards [hU.eventually_mem hu] with q hq
  by_cases h : q = p
  · rwa [h]
  · exact hd q hq h

theorem raw_exists (hs : SplitFrames Γ B d τ) {r : SectionFamily A ι}
    (hr : Solution B r) :
    ∃ g : Raw Γ n, ∀ (K : ConnectedComponents Γ.N) (p : Piece ℂ K),
      Regular d p → ∀ a, p.val ∈ (B.S.chart a).source →
        r a (B.S.chart a p.val) = τ a p.val (g K p) := by
  have aux (K : ConnectedComponents Γ.N) (p : Piece ℂ K) :
      ∃ v, Regular d p → ∀ a, p.val ∈ (B.S.chart a).source →
        r a (B.S.chart a p.val) = τ a p.val v := by
    obtain ⟨a,U,e,-,hu,-,hc,-,-,-,ht⟩ := hs K p
    refine ⟨(e p).symm (r a (B.S.chart a p.val)), fun hp b hb => ?_⟩
    rw [solution_trans hr (hc p hu) hb, ht p hu (.inr hp) b hb]
    simp only [show ∀ j, d K j p = 0 from hp, zpow_zero, one_mul, LinearEquiv.apply_symm_apply]
  choose g hg using aux
  exact ⟨g,hg⟩
end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.KernelComparison
