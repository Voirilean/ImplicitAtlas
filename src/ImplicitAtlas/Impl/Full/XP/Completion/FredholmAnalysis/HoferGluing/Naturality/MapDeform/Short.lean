import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Blend
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.NeckContinuity

/-!
# Short neck stages for a compact family of maps

The joint evaluation argument is the one from HoferLocal's LocalTransport.
The transition in the central strip has width independent of the neck length.
-/
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topo
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
open scoped Manifold ContDiff ENNReal
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Open
private def real_locallyCompactSpace : LocallyCompactSpace ℝ :=
  LocallyCompactSpace.of_hasBasis (fun x => Metric.nhds_basis_closedBall (x := x))
    (fun x r _ => by rw [Real.closedBall_eq_Icc]; exact isCompact_Icc)

theorem stage_eval {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {γ : unitInterval → FloerStage T p q k δ R}
    (hγ : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) γ) :
    Continuous (fun z : unitInterval × PlaneCoord => floerPoint (γ z.1).map z.2) := by
  haveI := T.σ.manifold
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI : FiniteDimensional ℝ T.E := ((γ 0).path.J 0).finite
  haveI : LocallyCompactSpace ℝ := real_locallyCompactSpace
  haveI : ProperSpace T.E := FiniteDimensional.proper ℝ T.E
  rw [continuous_iff_continuousAt]
  rintro ⟨τ₀, y₀⟩
  rw [ContinuousAt, _root_.tendsto_nhds]
  intro N hN hm₀
  set m₀ : T.M := floerPoint (γ τ₀).map y₀
  set c := extChartAt T.I m₀
  have hm₀_src : m₀ ∈ c.source := mem_extChartAt_source m₀
  set w₀ : T.E := c m₀
  have hw₀_tgt : w₀ ∈ c.target := c.map_source hm₀_src
  have hN'_open : IsOpen (c.target ∩ c.symm ⁻¹' N) :=
    (continuousOn_extChartAt_symm (I := T.I) m₀).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := T.I) m₀) hN
  have hw₀_mem : w₀ ∈ c.target ∩ c.symm ⁻¹' N := by
    refine ⟨hw₀_tgt, ?_⟩
    change c.symm (c m₀) ∈ N
    rwa [c.left_inv hm₀_src]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hN'_open w₀ hw₀_mem
  set K : Set T.M := c.symm '' closedBall w₀ (r / 2)
  have hK_sub_tgt : closedBall w₀ (r / 2) ⊆ c.target := fun w hw =>
    (hball (closedBall_subset_ball (half_lt_self hr) hw)).1
  have hK_sub_N : K ⊆ N := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hball (closedBall_subset_ball (half_lt_self hr) hw)).2
  have hK_compact : IsCompact K :=
    (isCompact_closedBall w₀ (r / 2)).image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := T.I) m₀).mono hK_sub_tgt)
  have hK_closed : IsClosed K := hK_compact.isClosed
  set W : Set (T.M × T.M) := (N ×ˢ N) ∪ (Kᶜ ×ˢ univ)
  have hW_open : IsOpen W := (hN.prod hN).union (hK_closed.isOpen_compl.prod isOpen_univ)
  have hW_diag : ∀ m : T.M, (m, m) ∈ W := fun m => by
    by_cases hm : m ∈ K
    · exact Or.inl ⟨hK_sub_N hm, hK_sub_N hm⟩
    · exact Or.inr ⟨hm, mem_univ _⟩
  have hunif := Open.unif (γ τ₀) W hW_open hW_diag
  have hγ_view : @Continuous unitInterval (FloerPair T p q) inferInstance
      (tau T p q k δ) (fun τ => (γ τ).view) := by
    letI := FloerStage.standard T p q k δ R
    letI := tau T p q k δ
    exact continuous_induced_dom.comp hγ
  have hτ_ev : ∀ᶠ τ in 𝓝 τ₀, ∀ y : PlaneCoord,
      (floerPoint (γ τ₀).map y, floerPoint (γ τ).map y) ∈ W := by
    have h1 := (@Continuous.tendsto _ _ _ (tau T p q k δ) _ hγ_view τ₀).eventually hunif
    filter_upwards [h1] with τ hτ y
    exact hτ true y
  set A : Set T.M := c.source ∩ c ⁻¹' ball w₀ (r / 2)
  have hA_open : IsOpen A :=
    (continuousOn_extChartAt (I := T.I) m₀).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := T.I) m₀) isOpen_ball
  have hA_sub_K : A ⊆ K := fun m hm =>
    ⟨c m, ball_subset_closedBall hm.2, c.left_inv hm.1⟩
  have hy_cont : Continuous (fun y : PlaneCoord => floerPoint (γ τ₀).map y) :=
    Tube.outward_cont (γ τ₀).map true
  have hy_ev : ∀ᶠ y in 𝓝 y₀, floerPoint (γ τ₀).map y ∈ K := by
    have hmemA : m₀ ∈ A := ⟨hm₀_src, mem_ball_self (half_pos hr)⟩
    filter_upwards [(hy_cont.tendsto y₀).eventually (hA_open.mem_nhds hmemA)] with y hy
    exact hA_sub_K hy
  rw [nhds_prod_eq]
  filter_upwards [hτ_ev.prod_mk hy_ev] with ⟨τ, y⟩ ⟨hτ, hyK⟩
  rcases hτ y with ⟨_, hmemN⟩ | ⟨hnotK, _⟩
  · exact hmemN
  · exact absurd hyK hnotK

variable {T : FloerTarget} {p q r : FloerEnd T} {k R₁ R₂ : ℕ} {δ L : ℝ}
  {γ₁ : unitInterval → FloerStage T p q k δ R₁}
  {γ₂ : unitInterval → FloerStage T q r k δ R₂}

/-- A single, fixed-coordinate logarithm, cut to zero away from the seam. -/
def shortLog (γ₁ : unitInterval → FloerStage T p q k δ R₁)
    (γ₂ : unitInterval → FloerStage T q r k δ R₂)
    (A : FloerTube q) (L : ℝ) (t : unitInterval) : PlaneCoord → Fin A.n → ℝ :=
  blend L ((γ₁ t).map.logAt false A) ((γ₂ t).map.logAt true A)

theorem continuous_shortLog
    (h₁ : @Continuous unitInterval _ inferInstance (FloerStage.standard T p q k δ R₁) γ₁)
    (h₂ : @Continuous unitInterval _ inferInstance (FloerStage.standard T q r k δ R₂) γ₂)
    (A : FloerTube q) (h₁i : ∀ t, (γ₁ t).map.inTube false A (L-3))
    (h₂i : ∀ t, (γ₂ t).map.inTube true A (L-3)) :
    Continuous fun z : unitInterval × PlaneCoord => shortLog γ₁ γ₂ A L z.1 z.2 := by
  have c₀ : Continuous (fun z : unitInterval × PlaneCoord => z.2 0) := cont0.comp continuous_snd
  have c₁ : Continuous (fun z : unitInterval × PlaneCoord => z.2 1) := cont1.comp continuous_snd
  rw [continuous_iff_continuousAt]
  rintro ⟨t,y⟩
  by_cases h : |y 1| < 3
  · have hlog : ContinuousOn (fun z : ℝ × T.M => A.log (z.1 : FloerTime) z.2)
        {z | z.2 ∈ A.image (z.1 : FloerTime)} := A.smoothLog.continuousOn
    have hi₁ : (γ₁ t).map.u ((y 0 : FloerTime),y 1-L) ∈ A.image (y 0 : FloerTime) := by
      have hh := h₁i t !₂[y 0,L-y 1] (by change L-3 ≤ L-y 1; linarith [(abs_lt.mp h).2])
      change (γ₁ t).map.u ((y 0 : FloerTime),-(L-y 1)) ∈ A.image (y 0 : FloerTime) at hh
      rwa [neg_sub] at hh
    have hi₂ : (γ₂ t).map.u ((y 0 : FloerTime),y 1+L) ∈ A.image (y 0 : FloerTime) :=
      h₂i t !₂[y 0,y 1+L] (by change L-3 ≤ y 1+L; linarith [(abs_lt.mp h).1])
    have ca : Continuous (fun z : unitInterval × PlaneCoord => z.2 + !₂[0,-L]) :=
      continuous_snd.add continuous_const
    have cb : Continuous (fun z : unitInterval × PlaneCoord => z.2 + !₂[0,L]) :=
      continuous_snd.add continuous_const
    have e₁ : Continuous (fun z : unitInterval × PlaneCoord =>
        (γ₁ z.1).map.u ((z.2 0 : FloerTime),z.2 1-L)) := by
      convert (stage_eval h₁).comp (continuous_fst.prod_mk ca) using 1
      funext z
      change (γ₁ z.1).map.u ((z.2 0 : FloerTime),z.2 1-L) =
        (γ₁ z.1).map.u (((z.2 0 + 0 : ℝ) : FloerTime),z.2 1 + -L)
      simp [sub_eq_add_neg]
    have e₂ : Continuous (fun z : unitInterval × PlaneCoord =>
        (γ₂ z.1).map.u ((z.2 0 : FloerTime),z.2 1+L)) := by
      convert (stage_eval h₂).comp (continuous_fst.prod_mk cb) using 1
      funext z
      change (γ₂ z.1).map.u ((z.2 0 : FloerTime),z.2 1+L) =
        (γ₂ z.1).map.u (((z.2 0 + 0 : ℝ) : FloerTime),z.2 1 + L)
      simp [sub_eq_add_neg]
    have hl₁ : ContinuousAt (fun z : unitInterval × PlaneCoord =>
        A.log (z.2 0 : FloerTime) ((γ₁ z.1).map.u ((z.2 0 : FloerTime),z.2 1-L))) (t,y) :=
      (hlog.continuousAt (A.openImage.mem_nhds hi₁)).comp (c₀.prod_mk e₁).continuousAt
    have hl₂ : ContinuousAt (fun z : unitInterval × PlaneCoord =>
        A.log (z.2 0 : FloerTime) ((γ₂ z.1).map.u ((z.2 0 : FloerTime),z.2 1+L))) (t,y) :=
      (hlog.continuousAt (A.openImage.mem_nhds hi₂)).comp (c₀.prod_mk e₂).continuousAt
    have cn := neckBump_contDiff.continuous.comp c₁
    have cs := contDiff_floerStep.continuous.comp c₁
    change ContinuousAt (fun z : unitInterval × PlaneCoord =>
      (neckBump (z.2 1) * floerStep (z.2 1)) • A.log (z.2 0 : FloerTime)
        ((γ₁ z.1).map.u ((z.2 0 : FloerTime),-(L-z.2 1))) +
      (neckBump (z.2 1) * (1-floerStep (z.2 1))) • A.log (z.2 0 : FloerTime)
        ((γ₂ z.1).map.u ((z.2 0 : FloerTime),z.2 1+L))) (t,y)
    simp only [neg_sub]
    exact ((cn.mul cs).continuousAt.smul hl₁).add
      ((cn.mul (continuous_const.sub cs)).continuousAt.smul hl₂)
  · have hgt : 2 < |y 1| := by linarith [not_lt.mp h]
    refine (continuousAt_const (y := (0 : Fin A.n → ℝ))).congr ?_
    filter_upwards [(isOpen_lt continuous_const c₁.abs).mem_nhds hgt] with z hz
    exact (blend_zero _ _ _ hz.le).symm

theorem tendsto_shortLog
    (h₁ : @Continuous unitInterval _ inferInstance (FloerStage.standard T p q k δ R₁) γ₁)
    (h₂ : @Continuous unitInterval _ inferInstance (FloerStage.standard T q r k δ R₂) γ₂)
    (A : FloerTube q) (hL : 0 ≤ L - 3)
    (h₁e : ∀ t, (γ₁ t).map.onEnd false A k δ (L-3))
    (h₂e : ∀ t, (γ₂ t).map.onEnd true A k δ (L-3)) (t₀ : unitInterval) (j : Fin A.n) :
    Tendsto (fun t => chartSobolevENorm neckBox k 2
      (fun y => shortLog γ₁ γ₂ A L t y j - shortLog γ₁ γ₂ A L t₀ y j)) (𝓝 t₀) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  let ε : ℝ := if e = ⊤ then 1 else e.toReal
  have hε : 0 < ε := by
    dsimp [ε]; split_ifs with ht; exact zero_lt_one; exact ENNReal.toReal_pos he.ne' ht
  have hb : ENNReal.ofReal ε ≤ e := by
    dsimp [ε]; split_ifs with ht; rw [ht]; exact le_top; rw [ENNReal.ofReal_toReal ht]
  obtain ⟨η,hη,hm⟩ := blend_bound k A.n (γ₁ t₀).small.2.1 ε hε
  filter_upwards [tail_diff h₁ t₀ false A _ hL (h₁e t₀) η hη,
    tail_diff h₂ t₀ true A _ hL (h₂e t₀) η hη] with t ht₁ ht₂
  obtain ⟨hf,hf'⟩ := finite_tail_of_bound hη ht₁.2
  obtain ⟨hg,hg'⟩ := finite_tail_of_bound hη ht₂.2
  unfold shortLog
  rw [blend_sub]
  exact (hm L hL _ _ hf hg hf' hg' j).2.trans hb

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
