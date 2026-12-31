import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.KernelComparison.Sobolev
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.KernelComparison.Coords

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

def Matches (B : CompactNormalizedBundle Γ.N A ι) (τ : FrameFamily Γ A ι n)
    (r : SectionFamily A ι) (f : Functions d) : Prop :=
  ∀ (K : ConnectedComponents Γ.N) (p : Piece ℂ K), Regular d p →
    ∀ a, p.val ∈ (B.S.chart a).source → r a (B.S.chart a p.val) = τ a p.val (column f p)

theorem regular_frame (hs : SplitFrames Γ B d τ)
    (p : Piece ℂ K) (hp : Regular d p) (a : A) (ha : p.val ∈ (B.S.chart a).source) :
    ∃ E : (Fin n → ℂ) ≃ₗ[ℝ] (ι → ℝ), ∀ v, τ a p.val v = E v := by
  obtain ⟨b,U,e,-,hu,-,hc,-,-,-,ht⟩ := hs K p
  let T (b a : A) := Matrix.mulVecLin (B.T.trans b a p.val)
  have hid (a b : A) (h : p.val ∈ (B.S.chart a).source)
      (h' : p.val ∈ (B.S.chart b).source) : Function.LeftInverse (T b a) (T a b) := by
    intro v
    change B.T.trans b a p.val *ᵥ B.T.trans a b p.val *ᵥ v = v
    rw [Matrix.mulVec_mulVec, B.T.trans_comp a b a _ h h' h, B.T.trans_self a _ h,
      Matrix.one_mulVec]
  let L : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) := LinearEquiv.ofBijective (T b a)
    ⟨(hid b a (hc p hu) ha).injective, (hid a b ha (hc p hu)).surjective⟩
  refine ⟨(e p).trans L, fun v => ?_⟩
  rw [ht p hu (.inr hp) a ha v]
  simp only [show ∀ j, d K j p = 0 from hp, zpow_zero, one_mul]
  rfl

theorem regular_dense (hB : HolomorphicCharts Γ B) (hs : SplitFrames Γ B d τ)
    (a : A) {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {f g : PlaneCoord → Y} (hf : ContinuousOn f (B.S.chart a).target)
    (hg : ContinuousOn g (B.S.chart a).target)
    (he : ∀ (K : ConnectedComponents Γ.N) (p : Piece ℂ K), Regular d p →
      p.val ∈ (B.S.chart a).source → f (B.S.chart a p.val) = g (B.S.chart a p.val)) :
    EqOn f g (B.S.chart a).target := by
  intro y hy
  let x := (B.S.chart a).symm y
  let p : Piece ℂ (x : ConnectedComponents Γ.N) := ⟨x, rfl⟩
  have ha : p.val ∈ (B.S.chart a).source := (B.S.chart a).map_target hy
  have ht := (chart_in hB p a ha).continuousAt.tendsto
  rw [atPiece_center, show B.S.chart a p.val = y from (B.S.chart a).right_inv hy] at ht
  have hF := (hf.continuousAt ((B.S.isOpen_target a).mem_nhds hy)).tendsto.comp ht
  have hG := (hg.continuousAt ((B.S.isOpen_target a).mem_nhds hy)).tendsto.comp ht
  have hu := continuous_subtype_val.continuousAt.tendsto.comp (piece_limit p)
  have hw := hu.eventually ((hB a).1.eventually_mem ha)
  have eq : (f ∘ fun z => B.S.chart a (atPiece p z)) =ᶠ[𝓝[≠] (chartAt ℂ p p)]
      (g ∘ fun z => B.S.chart a (atPiece p z)) := by
    filter_upwards [regular_punctured hs p, hw.filter_mono nhdsWithin_le_nhds] with z hr hz
    exact he _ _ hr hz
  exact tendsto_nhds_unique ((hF.mono_left nhdsWithin_le_nhds).congr' eq)
    (hG.mono_left nhdsWithin_le_nhds)

variable {k : ℕ} {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {RW : SobolevRealization B.S B.T k 2 W} {RY : SobolevRealization B.S B.F (k-1) 2 Y}
  {D : W →L[ℝ] Y}

theorem compare (hB : HolomorphicCharts Γ B) (hs : SplitFrames Γ B d τ)
    (hk : IsStandingOrder k) (hD : ActsAsOperator B k RW RY D)
    (forward : ∀ r, Solution B r → ∃ f : Functions d, Matches B τ r f)
    (backward : ∀ f : Functions d, ∃ r, Solution B r ∧ Matches B τ r f) :
    Nonempty ((LinearMap.ker D.toLinearMap) ≃ₗ[ℝ] Functions d) := by
  choose r hr hR using kernel_solution hk hD
  choose f hf using fun w => forward (r w) (hr w)
  have he (w : LinearMap.ker D.toLinearMap) (g : Functions d)
      (u : SectionFamily A ι) (hc : ∀ a, ContinuousOn (u a) (B.S.chart a).target)
      (hu : Represents B RW w.val u) (hm : Matches B τ u g) : f w = g := by
    apply functions_ext hs
    intro K p hp
    obtain ⟨a,ha,hy⟩ := B.S.core_cover p.val
    obtain ⟨E,hE⟩ := regular_frame hs p hp a ha
    apply E.injective
    rw [← hE, ← hE, ← hf w K p hp a ha, ← hm K p hp a ha]
    exact Measure.eqOn_open_of_ae_eq (μ := volume) (((hR w a).symm).trans (hu a))
      (B.S.isOpen_core a) (((hr w).1 a).continuousOn.mono (extCore_sub B a))
      ((hc a).mono (extCore_sub B a)) hy
  let L : LinearMap.ker D.toLinearMap →ₗ[ℝ] Functions d :=
    { toFun := f
      map_add' := by
        intro u v
        apply he _ _ (r u + r v) (fun a =>
          ((hr u).1 a).continuousOn.add ((hr v).1 a).continuousOn)
        · intro a
          rw [Submodule.coe_add, map_add]
          exact (hR u a).add (hR v a)
        · intro K p hp a ha
          obtain ⟨E,hE⟩ := regular_frame hs p hp a ha
          change r u a _ + r v a _ = τ a p.val (column (f u) p + column (f v) p)
          rw [hf u K p hp a ha, hf v K p hp a ha, hE, hE, hE, map_add]
      map_smul' := by
        intro c u
        apply he _ _ (c • r u) (fun a =>
          ((hr u).1 a).continuousOn.const_smul c)
        · intro a
          rw [Submodule.coe_smul_of_tower, _root_.map_smul]
          filter_upwards [hR u a] with x hx
          exact congrArg (c • ·) hx
        · intro K p hp a ha
          obtain ⟨E,hE⟩ := regular_frame hs p hp a ha
          change c • r u a _ = τ a p.val (c • column (f u) p)
          rw [hf u K p hp a ha, hE, hE, _root_.map_smul] }
  refine ⟨LinearEquiv.ofBijective L ⟨?_, ?_⟩⟩
  · intro u v heq
    change f u = f v at heq
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply RW.inj
    intro a
    have hu := regular_dense hB hs a ((hr u).1 a).continuousOn ((hr v).1 a).continuousOn
      (fun K p hp ha => by rw [hf u K p hp a ha, hf v K p hp a ha, heq])
    rw [map_sub]
    filter_upwards [hR u a, hR v a, ae_restrict_mem (B.S.isOpen_core a).measurableSet]
      with x hx hx' hxa
    exact sub_eq_zero.mpr (hx.trans ((hu (extCore_sub B a hxa)).trans hx'.symm))
  · intro g
    obtain ⟨u,hu,hm⟩ := backward g
    obtain ⟨w, hw⟩ := solution_kernel hk hD hu
    exact ⟨w, he w g u (fun a => (hu.1 a).continuousOn) hw hm⟩

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.KernelComparison
