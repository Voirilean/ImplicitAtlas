import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Empty.Build
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.MarkDiscs

/-!
# Local Fibre Discs Near Auxiliary Marks (`B = ∅`)

Two helper lemmas for open stability around the slice center:
1. `exists_disc_point_outside_divisor`: transversality of `S.stab.D` at `S.center` yields a point
   in any fibre disc around an auxiliary mark whose image lies outside `S.stab.D.carrier`.
2. `same_component_of_smooth_ball`: any two points in a smooth fibre ball lie on the same
   connected component of the normalization of `(S.P.obj b).val`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Empty

set_option maxHeartbeats 1600000

section EmptyDisc

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}
  {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X} {g n : ℕ}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : StableThickened J β α} (S : Slice a.val)

lemma exists_disc_point_outside_divisor (hP : WT.HolomorphicPatch S.P)
    (i : Fin S.stab.ℓ) {φ : PartialHomeomorph S.P.T (BaseModel g (n + S.stab.ℓ) × ℂ)}
    (hφ : Move.disc (S.P.toData hP) S.s (S.P.F.mark (Fin.natAdd n i) S.s) φ)
    {r : ℝ} (hr : 0 < r)
    (hok : ∀ w ∈ Metric.ball (0 : ℂ) r, Move.ok (S.P.toData hP) S.s φ S.s w) :
    ∃ (w₁ : ℂ) (hw₁ : w₁ ∈ Metric.ball (0 : ℂ) r),
      S.center.map ⟨Move.point (S.P.toData hP) S.s φ S.s w₁,
        Move.point_proj (S.P.toData hP) hφ (hok w₁ hw₁)⟩ ∉ S.stab.D.carrier := by
  by_contra hall
  push_neg at hall
  let y₀ : a.val.domain.curve.C := S.stab.y i
  let q₀ : a.val.domain.curve.N := branchAt a.val.domain y₀
  have hq₀ : a.val.domain.curve.ν q₀ = y₀ := branchAt_spec a.val.domain y₀
  have hy₀_mem : a.val.u y₀ ∈ S.stab.D.carrier := (S.stab.hits i).1
  have hy₀_nbd : a.val.u y₀ ∉ S.stab.D.bdry := (S.stab.hits i).2
  obtain ⟨c, hc_atl, hc_src, p, _, hnorm_surj, htan, hcase⟩ :=
    S.stab.D.localModel (a.val.u y₀) hy₀_mem
  have hc_iff : ∀ y ∈ c.source, y ∈ S.stab.D.carrier ↔ p (c y) = 0 := by
    rcases hcase with ⟨_, h1⟩ | ⟨hbd, _⟩
    · exact fun y hy => (h1 y hy).1
    · exact (hy₀_nbd hbd).elim
  have hadd : (addMarks a.val.domain S.stab.ℓ S.stab.y S.stab.legal).mark (Fin.natAdd n i) = y₀ := by
    change Sum.elim a.val.domain.mark S.stab.y (finSumFinEquiv.symm (Fin.natAdd n i)) = y₀
    have : finSumFinEquiv.symm (Fin.natAdd n i) = Sum.inr i := by
      apply finSumFinEquiv.injective; simp
    rw [this]; rfl
  have hiso_y : S.iso.hom y₀ = (S.P.obj S.s).val.mark (Fin.natAdd n i) := by
    rw [← hadd]; exact S.iso.hom_mark (Fin.natAdd n i)
  let emb : a.val.domain.curve.N → S.P.T :=
    fun q => (S.P.realise S.s (S.iso.hom (a.val.domain.curve.ν q))).val
  have hemb_cont : Continuous emb := by
    have hcomp : emb =
        fun q => (S.P.realise S.s ((S.P.obj S.s).val.curve.ν (S.iso.lift q))).val := by
      funext q; exact congrArg (fun x => (S.P.realise S.s x).val) (S.iso.hom_ν q)
    rw [hcomp]
    exact continuous_subtype_val.comp ((S.P.realise S.s).continuous.comp
      ((S.P.obj S.s).val.curve.isQuotientMap.continuous.comp S.iso.lift.continuous))
  have hemb_q₀ : emb q₀ = S.P.F.mark (Fin.natAdd n i) S.s := by
    change (S.P.realise S.s (S.iso.hom (a.val.domain.curve.ν q₀))).val = _
    rw [hq₀, hiso_y, S.P.mark]
  have huν_cont : Continuous (a.val.u ∘ a.val.domain.curve.ν) := a.val.smooth.continuous
  have hzero_near : ∀ᶠ q in 𝓝 q₀, p (c (a.val.u (a.val.domain.curve.ν q))) = 0 := by
    have h1 : ∀ᶠ q in 𝓝 q₀, emb q ∈ φ.source :=
      hemb_cont.continuousAt (φ.open_source.mem_nhds (hemb_q₀.symm ▸ hφ.1))
    have h2 : ∀ᶠ q in 𝓝 q₀, (φ (emb q)).2 ∈ Metric.ball (0 : ℂ) r := by
      have hφc : ContinuousAt (fun t => (φ t).2) (emb q₀) :=
        continuous_snd.continuousAt.comp (φ.continuousAt (hemb_q₀.symm ▸ hφ.1))
      have hval0 : (φ (emb q₀)).2 = 0 := by rw [hemb_q₀, hφ.2.1]
      exact (hφc.comp hemb_cont.continuousAt)
        (Metric.isOpen_ball.mem_nhds (hval0.symm ▸ Metric.mem_ball_self hr))
    have hc_src' : (a.val.u ∘ a.val.domain.curve.ν) q₀ ∈ c.source := by
      change a.val.u (a.val.domain.curve.ν q₀) ∈ c.source; rwa [hq₀]
    have h3 : ∀ᶠ q in 𝓝 q₀, a.val.u (a.val.domain.curve.ν q) ∈ c.source :=
      huν_cont.continuousAt (c.open_source.mem_nhds hc_src')
    filter_upwards [h1, h2, h3] with q hq1 hq2 hq3
    rw [← hc_iff _ hq3]
    have hpt : Move.point (S.P.toData hP) S.s φ S.s (φ (emb q)).2 = emb q := by
      have hpr : (S.P.toData hP).F.proj (emb q) = S.s := (S.P.realise S.s _).property
      have hat := Move.at_source (S.P.toData hP) hφ hq1
      rwa [hpr] at hat
    have hmem := hall (φ (emb q)).2 hq2
    have hval_eq : S.center.map ⟨Move.point (S.P.toData hP) S.s φ S.s (φ (emb q)).2,
        Move.point_proj (S.P.toData hP) hφ (hok _ hq2)⟩ = a.val.u (a.val.domain.curve.ν q) := by
      have hsub : (⟨Move.point (S.P.toData hP) S.s φ S.s (φ (emb q)).2,
          Move.point_proj (S.P.toData hP) hφ (hok _ hq2)⟩ : S.P.F.fibre S.s) =
          S.P.realise S.s (S.iso.hom (a.val.domain.curve.ν q)) := Subtype.ext hpt
      rw [hsub]; simp [Slice.center]
    rwa [hval_eq] at hmem
  have hderiv_zero : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ)
      (fun q => p (c (a.val.u (a.val.domain.curve.ν q)))) q₀ = 0 := by
    rw [Filter.EventuallyEq.mfderiv_eq hzero_near]; exact mfderiv_const
  letI := S.stab.D.manifold
  have hc_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c (a.val.u y₀) :=
    (contMDiffAt_of_mem_maximalAtlas hc_atl hc_src).mdifferentiableAt (by simp)
  have hp_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) p (c (a.val.u y₀)) :=
    p.differentiableAt.mdifferentiableAt
  have hu_mdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.val.u ∘ a.val.domain.curve.ν) q₀ :=
    a.val.smooth.mdifferentiable (by simp) q₀
  have hpc_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) (p ∘ c) (a.val.u (a.val.domain.curve.ν q₀)) := by
    rw [hq₀]; exact hp_mdiff.comp (a.val.u y₀) hc_mdiff
  have hcomp1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (fun q => p (c (a.val.u (a.val.domain.curve.ν q)))) q₀ =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) (p ∘ c) (a.val.u (a.val.domain.curve.ν q₀))).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.val.u ∘ a.val.domain.curve.ν) q₀) :=
    mfderiv_comp q₀ hpc_mdiff hu_mdiff
  have hcomp2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) (p ∘ c) (a.val.u y₀) =
      p.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (a.val.u y₀)) := by
    rw [mfderiv_comp (a.val.u y₀) hp_mdiff hc_mdiff]
    congr 1; rw [mfderiv_eq_fderiv, p.fderiv]
  have hker : ∀ v : TangentSpace 𝓘(ℝ, ℂ) q₀,
      curveDerivative a.val.domain a.val.u y₀ v ∈ S.stab.D.tangent (a.val.u y₀) := by
    intro v
    rw [htan, LinearMap.mem_ker]
    change (p.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (a.val.u y₀)))
      (curveDerivative a.val.domain a.val.u y₀ v) = 0
    rw [← hcomp2]
    have h0 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) (p ∘ c) (a.val.u (a.val.domain.curve.ν q₀)))
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.val.u ∘ a.val.domain.curve.ν) q₀) v) = 0 :=
      congrArg (fun f => f v) (hcomp1.symm.trans hderiv_zero)
    rw [hq₀] at h0
    exact h0
  have hsurj : Function.Surjective (normalDerivative S.stab.D a.val.domain a.val.u y₀) :=
    (S.stab.transverse.2.2 y₀ hy₀_mem).2
  obtain ⟨w, hw⟩ := hnorm_surj ((1 : ℝ), (0 : ℝ))
  obtain ⟨v, hv⟩ := hsurj ((S.stab.D.tangent (a.val.u y₀)).mkQ w)
  have hv0 : normalDerivative S.stab.D a.val.domain a.val.u y₀ v = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (hker v)
  rw [hv0] at hv
  have hw_mem : w ∈ S.stab.D.tangent (a.val.u y₀) := (Submodule.Quotient.mk_eq_zero _).mp hv.symm
  rw [htan, LinearMap.mem_ker] at hw_mem
  exact one_ne_zero (congrArg Prod.fst (hw.symm.trans hw_mem))

lemma same_component_of_smooth_ball (hP : WT.HolomorphicPatch S.P)
    {x₀ : S.P.T} {φ : PartialHomeomorph S.P.T (BaseModel g (n + S.stab.ℓ) × ℂ)}
    (hφ : Move.disc (S.P.toData hP) S.s x₀ φ)
    {b : S.P.B} {r : ℝ} (hr : 0 < r)
    (hok : ∀ w ∈ Metric.ball (0 : ℂ) r, Move.ok (S.P.toData hP) S.s φ b w)
    (hsm : ∀ w ∈ Metric.ball (0 : ℂ) r,
      Move.point (S.P.toData hP) S.s φ b w ∈
        S.P.F.smoothLocus 𝓘(ℝ, BaseModel g (n + S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n + S.stab.ℓ)))
    {w₀ w₁ : ℂ} (hw₀ : w₀ ∈ Metric.ball (0 : ℂ) r) (hw₁ : w₁ ∈ Metric.ball (0 : ℂ) r)
    {p₀ p₁ : (S.P.obj b).val.curve.N}
    (hp₀ : (S.P.realise b ((S.P.obj b).val.curve.ν p₀)).val = Move.point (S.P.toData hP) S.s φ b w₀)
    (hp₁ : (S.P.realise b ((S.P.obj b).val.curve.ν p₁)).val = Move.point (S.P.toData hP) S.s φ b w₁) :
    ConnectedComponents.mk p₀ = ConnectedComponents.mk p₁ := by
  let Bball := Metric.ball (0 : ℂ) r
  let gmap : Bball → (S.P.obj b).val.curve.C := fun w =>
    (S.P.realise b).symm ⟨Move.point (S.P.toData hP) S.s φ b w.1,
      Move.point_proj (S.P.toData hP) hφ (hok w.1 w.2)⟩
  have hg_cont : Continuous gmap := by
    refine (S.P.realise b).symm.continuous.comp (Continuous.subtype_mk ?_ _)
    have hpt : Continuous (fun w : Bball => (chartAt (BaseModel g (n + S.stab.ℓ)) S.s b, w.1)) :=
      continuous_const.prod_mk continuous_subtype_val
    exact φ.continuousOn_symm.comp_continuous hpt fun w => (hok w.1 w.2).2
  have hg_uniq : ∀ w : Bball, ∀ q₁ q₂ : (S.P.obj b).val.curve.N,
      (S.P.obj b).val.curve.ν q₁ = gmap w → (S.P.obj b).val.curve.ν q₂ = gmap w → q₁ = q₂ := by
    intro w q₁ q₂ hq₁ hq₂
    apply (S.P.norm b).injective
    apply (S.P.geom.norm b).unique_lift
    · show ((S.P.geom.norm b).ν ((S.P.norm b) q₁)).val ∈ _
      rw [← S.P.descent b q₁, hq₁]; simpa [gmap] using hsm w.1 w.2
    · show (S.P.geom.norm b).ν ((S.P.norm b) q₁) = (S.P.geom.norm b).ν ((S.P.norm b) q₂)
      rw [← S.P.descent b q₁, ← S.P.descent b q₂, hq₁, hq₂]
  let lift : Bball → (S.P.obj b).val.curve.N :=
    fun w => ((S.P.obj b).val.curve.ν_surjective (gmap w)).choose
  have hlift_spec : ∀ w : Bball, (S.P.obj b).val.curve.ν (lift w) = gmap w :=
    fun w => ((S.P.obj b).val.curve.ν_surjective (gmap w)).choose_spec
  have hlift_cont : Continuous lift := by
    letI := (S.P.obj b).val.curve.t2Space_C
    rw [continuous_iff_isClosed]
    intro F hF
    have hclosed : IsClosed ((S.P.obj b).val.curve.ν '' F) :=
      (hF.isCompact.image (S.P.obj b).val.curve.isQuotientMap.continuous).isClosed
    have hpre : lift ⁻¹' F = gmap ⁻¹' ((S.P.obj b).val.curve.ν '' F) := by
      ext w
      constructor
      · intro hw; exact ⟨lift w, hw, hlift_spec w⟩
      · rintro ⟨q, hq, hνq⟩
        have heq : q = lift w := hg_uniq w q (lift w) hνq (hlift_spec w)
        change lift w ∈ F
        rwa [← heq]
    rw [hpre]
    exact hclosed.preimage hg_cont
  haveI : ConnectedSpace Bball :=
    Subtype.connectedSpace ⟨⟨0, Metric.mem_ball_self hr⟩, (convex_ball (0 : ℂ) r).isPreconnected⟩
  have hmk_eq : ConnectedComponents.mk (lift ⟨w₀, hw₀⟩) = ConnectedComponents.mk (lift ⟨w₁, hw₁⟩) := by
    have hconn : IsConnected (Set.range lift) := isConnected_range hlift_cont
    exact ConnectedComponents.coe_eq_coe.mpr
      (connectedComponent_eq
        (hconn.isPreconnected.subset_connectedComponent (Set.mem_range_self ⟨w₀, hw₀⟩)
          (Set.mem_range_self ⟨w₁, hw₁⟩)))
  have hp₀_eq : p₀ = lift ⟨w₀, hw₀⟩ := hg_uniq ⟨w₀, hw₀⟩ p₀ (lift ⟨w₀, hw₀⟩)
    ((S.P.realise b).injective (Subtype.ext (hp₀.trans (by simp [gmap])))) (hlift_spec _)
  have hp₁_eq : p₁ = lift ⟨w₁, hw₁⟩ := hg_uniq ⟨w₁, hw₁⟩ p₁ (lift ⟨w₁, hw₁⟩)
    ((S.P.realise b).injective (Subtype.ext (hp₁.trans (by simp [gmap])))) (hlift_spec _)
  rw [hp₀_eq, hp₁_eq]
  exact hmk_eq

end EmptyDisc

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Empty
