import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvGlueSec

/-!
# Pointwise Defect Decomposition for the Approximate Right Inverse (`StabHom.RightInvDefect`)

Decomposes a representative `η_err` of the right-inverse error `D_L (Q_L y) - y` on a long neck
into:
1. Exterior vanishing `η_err = 0` a.e. on `|z 1| > L / 2 - 1`.
2. Interior exact decomposition on `|z 1| < L / 2` into two tube-operator commutators
   (`D_L(glueSecLeft ξ₁) - D_{m₁,-L}(a₁ ξ₁)` and `D_L(glueSecRight ξ₂) - D_{m₂,+L}(a₂ ξ₂)`)
   plus two half-neck cutoff-derivative terms `((1/2) * deriv a₁) • X₁_raw` and
   `((1/2) * deriv a₂) • X₂_raw`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvDefect

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
  (contDiff_floerCut floerCut_zero_of_le_one floerCut_one_of_two_le)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
  (sourceModel_rel_ae_eq targetModel_rel_ae_eq)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
  (fromCoords_toCoords toCoords_fromCoords)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvBase
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvSplit
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTarget
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTargetOps
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvGlueSec
open scoped Manifold ContDiff ENNReal

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 120000

/-! ### 1. Shifted Floer inputs and connections -/
section ShiftInput

/-- Shift a `FloerCylinderPath` along the axial coordinate by `c`: `s ↦ (H (s + c), J (s + c))`. -/
def shiftPath {T : FloerTarget} {p q : FloerEnd T} (P : FloerCylinderPath T p q) (c : ℝ) :
    FloerCylinderPath T p q where
  H s := P.H (s + c)
  smoothH := by
    letI := T.σ.manifold
    have hsh : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod T.I) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod T.I) ∞
        (fun z : (ℝ × ℝ) × T.M => ((z.1.1, z.1.2 + c), z.2)) := by
      have h1 : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod T.I) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
          (fun z : (ℝ × ℝ) × T.M => (z.1.1, z.1.2 + c)) := by
        have ht : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod T.I) 𝓘(ℝ, ℝ) ∞
            (fun z : (ℝ × ℝ) × T.M => z.1.1) :=
          contMDiff_fst.comp contMDiff_fst
        have hs : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod T.I) 𝓘(ℝ, ℝ) ∞
            (fun z : (ℝ × ℝ) × T.M => z.1.2 + c) :=
          ((contDiff_id.add contDiff_const).contMDiff).comp (contMDiff_snd.comp contMDiff_fst)
        exact ht.prod_mk hs
      exact h1.prod_mk contMDiff_snd
    exact P.smoothH.comp hsh
  J s := P.J (s + c)
  smoothJ := by
    letI := T.σ.manifold
    have hsh : ContMDiff (𝓘(ℝ, ℝ).prod T.I.tangent) (𝓘(ℝ, ℝ).prod T.I.tangent) ∞
        (fun z : ℝ × TangentBundle T.I T.M => (z.1 + c, z.2)) :=
      (((contDiff_id.add contDiff_const).contMDiff).comp contMDiff_fst).prod_mk contMDiff_snd
    exact P.smoothJ.comp hsh
  compatible s := P.compatible (s + c)
  minus := P.minus
  plus := P.plus
  atMinus := by
    have hm := P.atMinus
    rw [Filter.eventually_atBot] at hm ⊢
    obtain ⟨M, hM⟩ := hm
    exact ⟨M - c, fun s hs => hM (s + c) (by linarith)⟩
  atPlus := by
    have hp := P.atPlus
    rw [Filter.eventually_atTop] at hp ⊢
    obtain ⟨M, hM⟩ := hp
    exact ⟨M - c, fun s hs => hM (s + c) (by linarith)⟩

/-- Shift a `FloerCylinderMap` along the axial coordinate by `c`: `(t, s) ↦ U.u (t, s + c)`. -/
def shiftMap {T : FloerTarget} {p q : FloerEnd T} (U : FloerCylinderMap T p q) (c : ℝ) :
    FloerCylinderMap T p q where
  u := U.u.comp (ContinuousMap.prodMap (ContinuousMap.id _) ⟨fun s => s + c, continuous_add_right c⟩)
  negative := by
    intro W hW hγ
    have h := U.negative W hW hγ
    rw [Filter.eventually_atBot] at h ⊢
    obtain ⟨M, hM⟩ := h
    exact ⟨M - c, fun s hs => hM (s + c) (by linarith)⟩
  positive := by
    intro W hW hγ
    have h := U.positive W hW hγ
    rw [Filter.eventually_atTop] at h ⊢
    obtain ⟨M, hM⟩ := h
    exact ⟨M - c, fun s hs => hM (s + c) (by linarith)⟩

/-- Shift a `FloerCylinderInput` along the axial coordinate by `c`. -/
def shiftInput (F : FloerCylinderInput) (c : ℝ) : FloerCylinderInput where
  target := F.target
  p := F.p
  q := F.q
  path := shiftPath F.path c
  map := shiftMap F.map c
  k := F.k
  δ := F.δ
  small := F.small

/-- Shift a `FloerConnectionData` along the axial coordinate by `c`. -/
def shiftConn {F : FloerCylinderInput} (C : FloerConnectionData F) (c : ℝ) :
    FloerConnectionData (shiftInput F c) where
  lc s := C.lc (s + c)
  smooth a := by
    have hsh : ContDiffOn ℝ ∞ (fun p : ℝ × F.target.E => (p.1 + c, p.2))
        (Set.univ ×ˢ (F.localChart a).target) :=
      ((contDiffOn_fst.add contDiffOn_const).prod contDiffOn_snd)
    exact (C.smooth a).comp hsh (fun p hp => ⟨mem_univ _, hp.2⟩)
  changes s a b y hy hmem v w := C.changes (s + c) a b y hy hmem v w
  symmetric s a y hy v w := C.symmetric (s + c) a y hy v w
  metric s a y hy u v w := C.metric (s + c) a y hy u v w

lemma shiftInput_liftMap (F : FloerCylinderInput) (c : ℝ) (y : PlaneCoord) :
    (shiftInput F c).liftMap y = F.liftMap (y + !₂[0, c]) := by
  change F.map.u ((y 0 : FloerTime), y 1 + c) =
    F.map.u (((y + !₂[0, c]) 0 : FloerTime), (y + !₂[0, c]) 1)
  have h0 : (y + !₂[0, c]) 0 = y 0 := by simp
  have h1 : (y + !₂[0, c]) 1 = y 1 + c := by simp
  rw [h0, h1]

/-! ### 2. Weak-derivative and `FloerWeakEquation` transport under shift and smooth axis cutoff -/

private theorem locallyIntegrableOn_cont_mul {U : Set PlaneCoord} {a f : PlaneCoord → ℝ}
    (ha : Continuous a) (hf : LocallyIntegrableOn f U volume) :
    LocallyIntegrableOn (fun y => a y * f y) U volume := by
  intro x hx
  obtain ⟨s, hs, hint⟩ := hf x hx
  let t : Set PlaneCoord := {y | ‖a y‖ ≤ ‖a x‖ + 1}
  have ht : t ∈ 𝓝 x := ha.continuousAt.norm.eventually (Iic_mem_nhds (lt_add_one _))
  refine ⟨s ∩ t, Filter.inter_mem hs (nhdsWithin_le_nhds ht), ?_⟩
  have hmeas : MeasurableSet t := (isClosed_le ha.norm continuous_const).measurableSet
  have hbdd : ∀ᵐ y ∂volume.restrict (s ∩ t), ‖a y‖ ≤ ‖a x‖ + 1 :=
    ae_mono (Measure.restrict_mono inter_subset_right le_rfl)
      ((ae_restrict_mem hmeas).mono fun y hy => hy)
  exact (hint.mono_set inter_subset_left).bdd_mul' ha.aestronglyMeasurable hbdd

private theorem weakDeriv_congr_both {U : Set PlaneCoord} {v : PlaneCoord}
    {f f' g g' : PlaneCoord → ℝ}
    (hf : f =ᵐ[volume.restrict U] f') (hg : g =ᵐ[volume.restrict U] g')
    (h : chartWeakDeriv U v f g) : chartWeakDeriv U v f' g' := by
  have loc_congr : ∀ {a b : PlaneCoord → ℝ}, a =ᵐ[volume.restrict U] b →
      LocallyIntegrableOn a U volume → LocallyIntegrableOn b U volume := fun hab ha x hx => by
    obtain ⟨s, hs, hint⟩ := ha x hx
    exact ⟨s ∩ U, Filter.inter_mem hs self_mem_nhdsWithin,
      (hint.mono_set inter_subset_left).congr_fun_ae
        (ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hab)⟩
  refine ⟨loc_congr hf h.1, loc_congr hg h.2.1, fun φ hφ => ?_⟩
  have e1 : (∫ y in U, f' y * fderiv ℝ φ y v) = ∫ y in U, f y * fderiv ℝ φ y v :=
    integral_congr_ae (hf.mono fun y hy => by dsimp only; rw [hy])
  have e2 : (∫ y in U, g' y * φ y) = ∫ y in U, g y * φ y :=
    integral_congr_ae (hg.mono fun y hy => by dsimp only; rw [hy])
  rw [e1, e2]
  exact h.2.2 φ hφ

private theorem weakDeriv_translate {U : Set PlaneCoord} (c v : PlaneCoord)
    {f g : PlaneCoord → ℝ}
    (h : chartWeakDeriv ((fun y => y + c) '' U) v f g) :
    chartWeakDeriv U v (fun y => f (y + c)) (fun y => g (y + c)) := by
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + c) volume volume :=
    measurePreserving_add_right volume c
  have hme : MeasurableEmbedding (fun y : PlaneCoord => y + c) :=
    (Homeomorph.addRight c).measurableEmbedding
  have hloc : ∀ {h₀ : PlaneCoord → ℝ}, LocallyIntegrableOn h₀ ((fun y => y + c) '' U) volume →
      LocallyIntegrableOn (fun y => h₀ (y + c)) U volume := by
    intro h₀ hh₀ x hx
    obtain ⟨s, hs, hsint⟩ := hh₀ (x + c) (mem_image_of_mem _ hx)
    refine ⟨(fun y => y + c) ⁻¹' s,
      ((continuous_add_right c).continuousWithinAt.tendsto_nhdsWithin
        (fun y hy => mem_image_of_mem _ hy)).eventually hs, ?_⟩
    have hmpS : MeasurePreserving (fun y => y + c)
        (volume.restrict ((fun y => y + c) ⁻¹' s)) (volume.restrict s) :=
      hmp.restrict_preimage_emb hme s
    exact (hmpS.integrable_comp_emb hme).2 hsint
  refine ⟨hloc h.1, hloc h.2.1, fun φ hφ => ?_⟩
  let ψ : PlaneCoord → ℝ := fun z => φ (z - c)
  have hψ_test : IsChartTestFunction ((fun y => y + c) '' U) ψ := by
    have hts : tsupport ψ = (fun y => y + c) '' tsupport φ := by
      have hsupp : Function.support ψ = (Homeomorph.addRight c).symm ⁻¹' Function.support φ := rfl
      rw [tsupport, hsupp, ← (Homeomorph.addRight c).symm.preimage_closure]
      ext z
      change z - c ∈ closure (Function.support φ) ↔ ∃ y ∈ closure (Function.support φ), y + c = z
      constructor
      · intro hz; exact ⟨z - c, hz, sub_add_cancel z c⟩
      · rintro ⟨y, hy, rfl⟩; rwa [add_sub_cancel_right]
    refine ⟨fun m => (hφ.1 m).comp (contDiff_id.sub contDiff_const), ?_, ?_⟩
    · unfold HasCompactSupport; rw [hts]; exact hφ.2.1.image (continuous_add_right c)
    · rw [hts]; exact image_subset _ hφ.2.2
  have hpre : (fun y : PlaneCoord => y + c) ⁻¹' ((fun y => y + c) '' U) = U :=
    preimage_image_eq U (add_left_injective c)
  have hmpU : MeasurePreserving (fun y : PlaneCoord => y + c)
      (volume.restrict U) (volume.restrict ((fun y => y + c) '' U)) := by
    have := hmp.restrict_preimage_emb hme ((fun y => y + c) '' U)
    rwa [hpre] at this
  have hfd : ∀ y : PlaneCoord, fderiv ℝ ψ (y + c) v = fderiv ℝ φ y v := by
    intro y
    have h1 : HasFDerivAt ψ ((fderiv ℝ φ y).comp (ContinuousLinearMap.id ℝ PlaneCoord)) (y + c) := by
      have hφ' : HasFDerivAt φ (fderiv ℝ φ y) ((y + c) - c) := by
        simpa [add_sub_cancel_right] using ((hφ.1 1).differentiable le_rfl y).hasFDerivAt
      exact hφ'.comp (y + c) ((hasFDerivAt_id (y + c)).sub_const c)
    rw [h1.fderiv]; simp
  have e1 : (∫ y in U, f (y + c) * fderiv ℝ φ y v) =
      ∫ z in (fun y => y + c) '' U, f z * fderiv ℝ ψ z v := by
    have := hmpU.integral_comp hme (fun z => f z * fderiv ℝ ψ z v)
    rw [← this]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by dsimp only; rw [← hfd y])
  have e2 : (∫ y in U, g (y + c) * φ y) =
      ∫ z in (fun y => y + c) '' U, g z * ψ z := by
    have := hmpU.integral_comp hme (fun z => g z * ψ z)
    rw [← this]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by simp [ψ])
  rw [e1, e2]
  exact h.2.2 ψ hψ_test

private theorem weakDeriv_mul_axis {U : Set PlaneCoord} {d : Fin 2}
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {f g : PlaneCoord → ℝ}
    (hfg : chartWeakDeriv U (planeDir d) f g) :
    chartWeakDeriv U (planeDir d) (fun y => a (y 1) * f y)
      (fun y => a (y 1) * g y + (if d = 1 then deriv a (y 1) * f y else 0)) := by
  have ha_pl : ContDiff ℝ ∞ (fun y : PlaneCoord => a (y 1)) :=
    ha.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
  have hda_c : Continuous (fun y : PlaneCoord => deriv a (y 1)) :=
    ((ha.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤) :
      (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).continuous_deriv le_rfl).comp
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hfd : ∀ y : PlaneCoord, fderiv ℝ (fun z : PlaneCoord => a (z 1)) y (planeDir d) =
      if d = 1 then deriv a (y 1) else 0 := by
    intro y
    have h1 : HasDerivAt a (deriv a (y 1)) (y 1) :=
      (ha.differentiable (by simp) (y 1)).hasDerivAt
    have h2 : HasFDerivAt (fun z : PlaneCoord => a (z 1))
        ((deriv a (y 1)) • (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)) y := by
      have hc := h1.hasFDerivAt.comp y (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt
      convert hc using 1
      ext v; simp [mul_comm]
    rw [h2.fderiv]
    fin_cases d <;> simp [planeDir, EuclideanSpace.single_apply]
  have hloc1 : LocallyIntegrableOn (fun y => a (y 1) * f y) U volume :=
    locallyIntegrableOn_cont_mul ha_pl.continuous hfg.1
  have hloc2 : LocallyIntegrableOn
      (fun y => a (y 1) * g y + (if d = 1 then deriv a (y 1) * f y else 0)) U volume := by
    refine (locallyIntegrableOn_cont_mul ha_pl.continuous hfg.2.1).add ?_
    split_ifs
    · exact locallyIntegrableOn_cont_mul hda_c hfg.1
    · exact locallyIntegrableOn_zero
  refine ⟨hloc1, hloc2, fun φ hφ => ?_⟩
  have haφ : IsChartTestFunction U (fun y => a (y 1) * φ y) :=
    ⟨fun m => (ha_pl.of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤) :
        (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).mul (hφ.1 m),
      hφ.2.1.mul_left, (tsupport_mul_subset_right (f := fun y => a (y 1)) (g := φ)).trans hφ.2.2⟩
  have hfderiv : ∀ y, fderiv ℝ (fun z => a (z 1) * φ z) y (planeDir d) =
      a (y 1) * fderiv ℝ φ y (planeDir d) +
      (if d = 1 then deriv a (y 1) else 0) * φ y := by
    intro y
    have hda' : HasFDerivAt (fun z : PlaneCoord => a (z 1))
        (fderiv ℝ (fun z : PlaneCoord => a (z 1)) y) y :=
      (ha_pl.differentiable (by simp) y).hasFDerivAt
    have hdφ' : HasFDerivAt φ (fderiv ℝ φ y) y := ((hφ.1 1).differentiable le_rfl y).hasFDerivAt
    have hmul := congrArg (fun L => L (planeDir d)) (hda'.mul hdφ').fderiv
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      hfd y] at hmul
    linarith
  have hstep := hfg.2.2 (fun y => a (y 1) * φ y) haφ
  have hφ1 : ContDiff ℝ 1 φ := hφ.1 1
  have hdφc : Continuous (fun y => fderiv ℝ φ y (planeDir d)) :=
    (hφ1.continuous_fderiv le_rfl).clm_apply continuous_const
  have hd0 : ∀ y, y ∉ tsupport φ → fderiv ℝ φ y (planeDir d) = 0 := by
    intro y hy
    have : fderiv ℝ φ y = 0 := by by_contra hne; exact hy (support_fderiv_subset ℝ hne)
    rw [this]; rfl
  have hint_prod : ∀ {h₀ k₀ : PlaneCoord → ℝ}, LocallyIntegrableOn h₀ U volume →
      Continuous k₀ → (∀ y, y ∉ tsupport φ → k₀ y = 0) →
      IntegrableOn (fun y => h₀ y * k₀ y) U volume := by
    intro h₀ k₀ hh₀ hk₀ hk0
    have hintK : IntegrableOn (fun y => h₀ y * k₀ y) (tsupport φ) volume := by
      have h1 : IntegrableOn (fun y => k₀ y * h₀ y) (tsupport φ) volume := by
        obtain ⟨C, hC⟩ := hφ.2.1.exists_bound_of_continuousOn hk₀.continuousOn
        exact (hh₀.integrableOn_compact_subset hφ.2.2 hφ.2.1).bdd_mul' hk₀.aestronglyMeasurable
          ((ae_restrict_mem (isClosed_tsupport φ).measurableSet).mono fun y hy => hC y hy)
      exact h1.congr_fun (fun y _ => mul_comm _ _) (isClosed_tsupport φ).measurableSet
    have hind : IntegrableOn ((tsupport φ).indicator (fun y => h₀ y * k₀ y)) U volume :=
      ((integrable_indicator_iff (isClosed_tsupport φ).measurableSet).2 hintK).integrableOn
    refine hind.congr_fun_ae (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ tsupport φ
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_not_mem hy, hk0 y hy]
  have hint1 : IntegrableOn (fun y => (a (y 1) * f y) * fderiv ℝ φ y (planeDir d)) U volume :=
    hint_prod hloc1 hdφc hd0
  have hint2 : IntegrableOn (fun y => ((if d = 1 then deriv a (y 1) else 0) * f y) * φ y) U volume := by
    refine hint_prod ?_ (hφ.1 0).continuous (fun y hy => image_eq_zero_of_nmem_tsupport hy)
    split_ifs
    · exact locallyIntegrableOn_cont_mul hda_c hfg.1
    · simp only [zero_mul]; exact locallyIntegrableOn_zero
  have hint3 : IntegrableOn (fun y => (a (y 1) * g y) * φ y) U volume :=
    hint_prod (locallyIntegrableOn_cont_mul ha_pl.continuous hfg.2.1) (hφ.1 0).continuous
      (fun y hy => image_eq_zero_of_nmem_tsupport hy)
  have h1 : (∫ y in U, f y * fderiv ℝ (fun z => a (z 1) * φ z) y (planeDir d)) =
      (∫ y in U, (a (y 1) * f y) * fderiv ℝ φ y (planeDir d)) +
      (∫ y in U, ((if d = 1 then deriv a (y 1) else 0) * f y) * φ y) := by
    have hpt : (fun y => f y * fderiv ℝ (fun z => a (z 1) * φ z) y (planeDir d)) =
        (fun y => (a (y 1) * f y) * fderiv ℝ φ y (planeDir d) +
          ((if d = 1 then deriv a (y 1) else 0) * f y) * φ y) := by
      funext y; rw [hfderiv y]; ring
    rw [hpt, integral_add hint1 hint2]
  have h2 : (∫ y in U, (a (y 1) * g y + (if d = 1 then deriv a (y 1) * f y else 0)) * φ y) =
      (∫ y in U, (a (y 1) * g y) * φ y) +
      (∫ y in U, ((if d = 1 then deriv a (y 1) else 0) * f y) * φ y) := by
    have hpt : (fun y => (a (y 1) * g y + (if d = 1 then deriv a (y 1) * f y else 0)) * φ y) =
        (fun y => (a (y 1) * g y) * φ y + ((if d = 1 then deriv a (y 1) else 0) * f y) * φ y) := by
      funext y; split_ifs <;> ring
    rw [hpt, integral_add hint3 hint2]
  have h3 : (∫ y in U, g y * (a (y 1) * φ y)) = ∫ y in U, (a (y 1) * g y) * φ y := by
    congr 1; funext y; ring
  rw [h1, h3] at hstep
  rw [h2]
  linarith

/-- Shift invariance of `FloerWeakEquation`. -/
theorem weakEquation_shift {F : FloerCylinderInput} (C : FloerConnectionData F) (c : ℝ)
    {ξ : FloerAlong F} {η : FloerForms F} (hw : FloerWeakEquation C .trajectory ξ η) :
    FloerWeakEquation (shiftConn C c) .trajectory
      (fun y => ξ (y + !₂[0, c])) (fun y => η (y + !₂[0, c])) := by
  let v : PlaneCoord := !₂[0, c]
  intro P
  let P_sh : FloerPatch F :=
    { base := P.base
      dim := P.dim
      frame := P.frame
      region := (fun y => y + v) '' P.region
      isOpen_region := (Homeomorph.addRight v).isOpenMap _ P.isOpen_region
      isCompact_closure := by
        have himg : closure ((fun y => y + v) '' P.region) = (fun y => y + v) '' closure P.region :=
          ((Homeomorph.addRight v).image_closure P.region).symm
        rw [himg]
        exact P.isCompact_closure.image (continuous_add_right v)
      inPatch := fun z hz => by
        have himg : closure ((fun y => y + v) '' P.region) = (fun y => y + v) '' closure P.region :=
          ((Homeomorph.addRight v).image_closure P.region).symm
        rw [himg] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        have h := P.inPatch hy
        change F.liftMap (y + v) ∈ (F.localChart P.base).source
        rw [← shiftInput_liftMap F c y]
        exact h }
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + v) volume volume :=
    measurePreserving_add_right volume v
  have hme : MeasurableEmbedding (fun y : PlaneCoord => y + v) :=
    (Homeomorph.addRight v).measurableEmbedding
  have hpre : (fun y : PlaneCoord => y + v) ⁻¹' P_sh.region = P.region :=
    preimage_image_eq P.region (add_left_injective v)
  have hmpP : MeasurePreserving (fun y : PlaneCoord => y + v)
      (volume.restrict P.region) (volume.restrict P_sh.region) := by
    have := hmp.restrict_preimage_emb hme P_sh.region
    rwa [hpre] at this
  have hpt_u : ∀ y : PlaneCoord, P.uCoord y = P_sh.uCoord (y + v) := fun y => by
    change F.localChart P.base ((shiftInput F c).liftMap y) = F.localChart P.base (F.liftMap (y + v))
    rw [shiftInput_liftMap]
  have hpt_v : ∀ y : PlaneCoord,
      P.vCoord (fun z => ξ (z + v)) y = P_sh.vCoord ξ (y + v) := fun y => by
    change F.toCoords P.base ((shiftInput F c).liftMap y) (ξ (y + v)) =
      F.toCoords P.base (F.liftMap (y + v)) (ξ (y + v))
    rw [shiftInput_liftMap]
  constructor
  · obtain ⟨U₀, V₀, hj₀⟩ := (hw P_sh).1
    refine ⟨fun d y => U₀ d (y + v), fun d y => V₀ d (y + v), fun d i => ?_, fun d i => ?_⟩
    · have h1 := weakDeriv_translate v (planeDir d) (hj₀.1 d i)
      refine weakDeriv_congr_both ?_ EventuallyEq.rfl h1
      exact EventuallyEq.of_eq (funext fun y => by change P_sh.frame (P_sh.uCoord (y + v)) i = P.frame (P.uCoord y) i; rw [hpt_u y]; rfl)
    · have h1 := weakDeriv_translate v (planeDir d) (hj₀.2 d i)
      refine weakDeriv_congr_both ?_ EventuallyEq.rfl h1
      exact EventuallyEq.of_eq (funext fun y => by change P_sh.frame (P_sh.vCoord ξ (y + v)) i = P.frame (P.vCoord (fun z => ξ (z + v)) y) i; rw [hpt_v y]; rfl)
  · intro U V hj
    let U_sh : FloerColumns F := fun d z => U d (z - v)
    let V_sh : FloerColumns F := fun d z => V d (z - v)
    have hpre_neg : (fun z => z + (-v)) '' P_sh.region = P.region := by
      ext y; simp only [mem_image, P_sh]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; simpa using hw
      · intro hy; exact ⟨y + v, ⟨y, hy, rfl⟩, by abel⟩
    have hj_sh : P_sh.IsFirstJet ξ U_sh V_sh := by
      refine ⟨fun d i => ?_, fun d i => ?_⟩
      · have h1 := hj.1 d i
        rw [← hpre_neg] at h1
        have h2 := weakDeriv_translate (-v) (planeDir d) h1
        refine weakDeriv_congr_both ?_ ?_ h2
        · exact EventuallyEq.of_eq (funext fun z => by
            change P.frame (P.uCoord (z + -v)) i = P_sh.frame (P_sh.uCoord z) i
            rw [hpt_u (z + -v), neg_add_cancel_right]; rfl)
        · exact EventuallyEq.of_eq (funext fun z => by
            change P.frame (U d (z + -v)) i = P_sh.frame (U_sh d z) i
            simp only [U_sh, sub_eq_add_neg]; rfl)
      · have h1 := hj.2 d i
        rw [← hpre_neg] at h1
        have h2 := weakDeriv_translate (-v) (planeDir d) h1
        refine weakDeriv_congr_both ?_ ?_ h2
        · exact EventuallyEq.of_eq (funext fun z => by
            change P.frame (P.vCoord (fun y => ξ (y + !₂[0, c])) (z + -v)) i = P_sh.frame (P_sh.vCoord ξ z) i
            rw [hpt_v (z + -v), neg_add_cancel_right]; rfl)
        · exact EventuallyEq.of_eq (funext fun z => by
            change P.frame (V d (z + -v)) i = P_sh.frame (V_sh d z) i
            simp only [V_sh, sub_eq_add_neg]; rfl)
    have hfd := (hw P_sh).2 U_sh V_sh hj_sh
    have hpull := hmpP.quasiMeasurePreserving.ae hfd
    filter_upwards [hpull] with y hy w
    have hhy := hy w
    have hU_eq : FloerColumns.atPoint (F := F) U_sh (y + v) =
        FloerColumns.atPoint (F := shiftInput F c) U y :=
      ContinuousLinearMap.ext fun z => by
        simp only [FloerColumns.atPoint, U_sh, add_sub_cancel_right]
    have hV_eq : FloerColumns.atPoint (F := F) V_sh (y + v) =
        FloerColumns.atPoint (F := shiftInput F c) V y :=
      ContinuousLinearMap.ext fun z => by
        simp only [FloerColumns.atPoint, V_sh, add_sub_cancel_right]
    rw [hU_eq, hV_eq, ← hpt_v y] at hhy
    change F.toCoords P.base ((shiftInput F c).liftMap y) (η (y + v) w) = _
    rw [shiftInput_liftMap, hhy]
    have hts : floerTS (y + v) = ((floerTS y).1, (floerTS y).2 + c) := by
      ext <;> simp [floerTS, v]
    unfold floerPrincipalValue floerPrincipalTensor
    rw [hts]
    rfl

/-- Smooth axial cutoff `(0, 1)`-form corresponding to `a (y 1) • ξ y`. -/
def axisCutoffForm (F : FloerCylinderInput) (a : ℝ → ℝ) (ξ : FloerAlong F) (η : FloerForms F) :
    FloerForms F :=
  fun y => a (y 1) • η y + ((1 / 2 : ℝ) * deriv a (y 1)) •
    mkAntiLinear (F.path.J (y 1)) (F.liftMap y) (ξ y)

/-- Global Leibniz rule for multiplying a `FloerWeakEquation` by a smooth axial function `a (y 1)`. -/
theorem weakEquation_mul_axis {F : FloerCylinderInput} (C : FloerConnectionData F)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {ξ : FloerAlong F} {η : FloerForms F}
    (hw : FloerWeakEquation C .trajectory ξ η) :
    FloerWeakEquation C .trajectory (fun y => a (y 1) • ξ y) (axisCutoffForm F a ξ η) := by
  letI := F.target.σ.manifold
  letI := F.target.σ.finite
  intro P
  have hL1_apply : ∀ (y : PlaneCoord) (w : PlaneCoord),
      F.liftMap y ∈ (F.localChart P.base).source →
      cylinderProject (F.complexAt (y 1) P.base (F.localMap P.base (floerTS y)))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv a (y 1) • P.vCoord ξ y)) (floerTS w) =
      ((1 / 2 : ℝ) * deriv a (y 1)) •
        F.toCoords P.base (F.liftMap y) (mkAntiLinear (F.path.J (y 1)) (F.liftMap y) (ξ y) w) := by
    intro y w hysrc
    have hrot : cylinderRotation (w 0, w 1) = (w 1, -w 0) := rfl
    have hfrom : F.fromCoords P.base (F.localMap P.base (floerTS y)) (P.vCoord ξ y) = ξ y := by
      exact fromCoords_toCoords F P.base hysrc.1 (ξ y)
    have hJ : F.complexAt (y 1) P.base (F.localMap P.base (floerTS y)) (P.vCoord ξ y) =
        F.toCoords P.base (F.liftMap y) ((F.path.J (y 1)).endo (F.liftMap y) (ξ y)) := by
      unfold FloerCylinderInput.complexAt
      simp only [ContinuousLinearMap.comp_apply]
      have hsymm : (F.localChart P.base).symm (F.localMap P.base (floerTS y)) = F.liftMap y :=
        (F.localChart P.base).left_inv hysrc
      have hcx : ∀ (x : F.target.M) (v : F.target.E),
          x = F.liftMap y → v = ξ y →
          F.toCoords P.base x ((F.path.J (y 1)).endo x v) =
            F.toCoords P.base (F.liftMap y) ((F.path.J (y 1)).endo (F.liftMap y) (ξ y)) := by
        rintro _ _ rfl rfl; rfl
      exact hcx _ _ hsymm hfrom
    simp only [cylinderProject, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply, hrot, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_snd, floerTS, mkAntiLinear_apply, map_sub, _root_.map_smul,
      map_neg, neg_smul, ← hJ, FloerPatch.vCoord]
    module
  have hpv : ∀ (y : PlaneCoord) (U0 V0 : (ℝ × ℝ) →L[ℝ] F.target.E) (v : ℝ × ℝ),
      floerPrincipalValue C .trajectory P.base (floerTS y) (a (y 1) • P.vCoord ξ y) U0
        (a (y 1) • V0 + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv a (y 1) • P.vCoord ξ y)) v =
      a (y 1) • floerPrincipalValue C .trajectory P.base (floerTS y) (P.vCoord ξ y) U0 V0 v +
      cylinderProject (F.complexAt (y 1) P.base (F.localMap P.base (floerTS y)))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv a (y 1) • P.vCoord ξ y)) v := by
    intro y U0 V0 v
    have hten : ∀ w, floerPrincipalTensor C .trajectory P.base (floerTS y)
        (F.localMap P.base (floerTS y)) (a (y 1) • P.vCoord ξ y) U0
        (a (y 1) • V0 + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv a (y 1) • P.vCoord ξ y)) w =
        a (y 1) • floerPrincipalTensor C .trajectory P.base (floerTS y)
          (F.localMap P.base (floerTS y)) (P.vCoord ξ y) U0 V0 w +
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv a (y 1) • P.vCoord ξ y)) w := by
      intro w
      simp only [floerPrincipalTensor_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, map_add, _root_.map_smul, smul_add]
      rw [smul_comm w.1 (a (y 1)), smul_comm FloerHamiltonianConvention.trajectory.coeff (a (y 1))]
      module
    unfold floerPrincipalValue cylinderProject
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply, hten, map_add, _root_.map_smul, smul_add]
    have hts2 : (floerTS y).2 = y 1 := rfl
    rw [hts2]
    module
  obtain ⟨U₀, V₀, hj₀⟩ := (hw P).1
  let V₁ : FloerColumns F := fun d y =>
    a (y 1) • V₀ d y + if d = 1 then deriv a (y 1) • P.vCoord ξ y else 0
  have hj₁ : P.IsFirstJet (fun y => a (y 1) • ξ y) U₀ V₁ := by
    refine ⟨hj₀.1, fun d i => ?_⟩
    have hmul := weakDeriv_mul_axis ha (hj₀.2 d i)
    refine weakDeriv_congr_both ?_ ?_ hmul
    · exact EventuallyEq.of_eq (funext fun y => by
        change a (y 1) * P.frame (P.vCoord ξ y) i = P.frame (P.vCoord (fun z => a (z 1) • ξ z) y) i
        simp [FloerPatch.vCoord, _root_.map_smul])
    · exact EventuallyEq.of_eq (funext fun y => by
        dsimp only [V₁]
        split_ifs <;> simp [map_add, _root_.map_smul])
  refine ⟨⟨U₀, V₁, hj₁⟩, fun U V hj => ?_⟩
  -- Uniqueness of weak derivatives gives `U =ᵐ U₀` and `V =ᵐ V₁` on `P.region`
  have hU_ae : ∀ d : Fin 2, ∀ᵐ y ∂volume.restrict P.region, U d y = U₀ d y := by
    intro d
    have hcoord : ∀ i : Fin P.dim, (fun y => P.frame (U d y) i) =ᵐ[volume.restrict P.region]
        (fun y => P.frame (U₀ d y) i) := fun i =>
      ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_unique
        P.isOpen_region [planeDir d] _ _ _ ⟨_, EventuallyEq.rfl, hj.1 d i⟩ ⟨_, EventuallyEq.rfl, hj₀.1 d i⟩
    have hall : ∀ᵐ y ∂volume.restrict P.region, ∀ i : Fin P.dim, P.frame (U d y) i = P.frame (U₀ d y) i :=
      ae_all_iff.2 hcoord
    filter_upwards [hall] with y hy
    exact P.frame.injective (funext hy)
  have hV_ae : ∀ d : Fin 2, ∀ᵐ y ∂volume.restrict P.region, V d y = V₁ d y := by
    intro d
    have hcoord : ∀ i : Fin P.dim, (fun y => P.frame (V d y) i) =ᵐ[volume.restrict P.region]
        (fun y => P.frame (V₁ d y) i) := fun i =>
      ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_unique
        P.isOpen_region [planeDir d] _ _ _ ⟨_, EventuallyEq.rfl, hj.2 d i⟩ ⟨_, EventuallyEq.rfl, hj₁.2 d i⟩
    have hall : ∀ᵐ y ∂volume.restrict P.region, ∀ i : Fin P.dim, P.frame (V d y) i = P.frame (V₁ d y) i :=
      ae_all_iff.2 hcoord
    filter_upwards [hall] with y hy
    exact P.frame.injective (funext hy)
  have hfd₀ := (hw P).2 U₀ V₀ hj₀
  filter_upwards [hfd₀, hU_ae 0, hU_ae 1, hV_ae 0, hV_ae 1,
    ae_restrict_mem P.isOpen_region.measurableSet] with y hy hU0 hU1 hV0 hV1 hyP w
  have hUat : FloerColumns.atPoint (F := F) U y = FloerColumns.atPoint (F := F) U₀ y :=
    ContinuousLinearMap.ext fun z => by simp [FloerColumns.atPoint, hU0, hU1]
  have hVat : FloerColumns.atPoint (F := F) V y =
      a (y 1) • FloerColumns.atPoint (F := F) V₀ y +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv a (y 1) • P.vCoord ξ y) :=
    ContinuousLinearMap.ext fun z => by simp [FloerColumns.atPoint, hV0, hV1, V₁]; module
  have hv_smul : P.vCoord (fun z => a (z 1) • ξ z) y = a (y 1) • P.vCoord ξ y := by
    simp [FloerPatch.vCoord, _root_.map_smul]
  rw [hUat, hVat, hv_smul, hpv y, ← hy w, hL1_apply y w (P.inPatch (subset_closure hyP))]
  simp only [axisCutoffForm, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    map_add, _root_.map_smul]

end ShiftInput

/-! ### 3. Uniform compact support radius for a stabilization -/

section UniformStab

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Every `FloerCompactStabilization m` admits a uniform support radius `R_stab ≥ 0`
independent of `a : Aux C.n`. -/
theorem exists_uniform_stab_support (m : FloerModelledDatum T p q k δ)
    (C : FloerCompactStabilization m) :
    ∃ R_stab : ℝ, 0 ≤ R_stab ∧ ∀ a : Aux C.n,
      ∃ η : FloerForms m.stage.includeData.1.raw,
        m.tgt.rel (C.L a) η ∧ ∀ y : PlaneCoord, R_stab ≤ |y 1| → η y = 0 := by
  have hex : ∀ i : Fin C.n, ∃ η : FloerForms m.stage.includeData.1.raw,
      m.tgt.rel (C.L (Pi.single i (1 : ℝ) : Aux C.n)) η ∧ ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0 :=
    fun i => C.away (Pi.single i (1 : ℝ) : Aux C.n)
  choose ηb hηb_rel Rb hRb using hex
  let R_stab : ℝ := ∑ i : Fin C.n, max (Rb i) 0
  have hR_nn : 0 ≤ R_stab := Finset.sum_nonneg fun i _ => le_max_right _ _
  have hRb_le : ∀ i : Fin C.n, Rb i ≤ R_stab := fun i =>
    (le_max_left _ _).trans (Finset.single_le_sum (fun j _ => le_max_right (Rb j) 0) (Finset.mem_univ i))
  refine ⟨R_stab, hR_nn, fun a => ?_⟩
  let η : FloerForms m.stage.includeData.1.raw := fun y => ∑ i : Fin C.n, a i • ηb i y
  have hrel : m.tgt.rel (C.L a) η := by
    have ha_eq : a = ∑ i : Fin C.n, a i • (Pi.single i (1 : ℝ) : Aux C.n) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hLa : C.L a = ∑ i : Fin C.n, a i • C.L (Pi.single i (1 : ℝ) : Aux C.n) := by
      conv_lhs => rw [ha_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => map_smul C.L (a i) _
    rw [hLa]
    have hsum : ∀ s : Finset (Fin C.n),
        m.tgt.rel (∑ i ∈ s, a i • C.L (Pi.single i (1 : ℝ) : Aux C.n)) (fun y => ∑ i ∈ s, a i • ηb i y) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        obtain ⟨η0, hη0⟩ := m.tgt.isRealization.exists_rep 0
        simpa using m.tgt.isRealization.rel_smul (0 : ℝ) 0 η0 hη0
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact m.tgt.isRealization.rel_add _ _ _ _
          (m.tgt.isRealization.rel_smul (a i) _ _ (hηb_rel i)) ih
    exact hsum Finset.univ
  refine ⟨η, hrel, fun y hy => ?_⟩
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hRb i y ((hRb_le i).trans hy), smul_zero]

end UniformStab

/-! ### 4. Local agreement and vanishing of `FloerWeakEquation` on open sets -/

section LocalWeak

private theorem lc_eq_of_J_eq_shift
    {T : FloerTarget} {k : ℕ} {δ : ℝ} {p₁ q₁ p₂ q₂ : FloerEnd T}
    {P₁ : FloerCylinderPath T p₁ q₁} {hP₁ : P₁.admissible k δ} {u₁ : FloerCylinderMap T p₁ q₁}
    {P₂ : FloerCylinderPath T p₂ q₂} {hP₂ : P₂.admissible k δ} {u₂ : FloerCylinderMap T p₂ q₂}
    (C₁ : FloerConnectionData ⟨T, p₁, q₁, P₁, u₁, k, δ, hP₁⟩)
    (C₂ : FloerConnectionData ⟨T, p₂, q₂, P₂, u₂, k, δ, hP₂⟩)
    (s₁ s₂ : ℝ) (hJ : P₁.J s₁ = P₂.J s₂)
    (a : T.M) (y : T.E) (hy : y ∈ (extChartAt T.I a).target) :
    C₁.lc s₁ a y = C₂.lc s₂ a y := by
  let X₁ : FloerCylinderInput := ⟨T, p₁, q₁, P₁, u₁, k, δ, hP₁⟩
  let X₂ : FloerCylinderInput := ⟨T, p₂, q₂, P₂, u₂, k, δ, hP₂⟩
  have hmet : ∀ z : T.E, ∀ v w : T.E, X₁.metricAt s₁ a z v w = X₂.metricAt s₂ a z v w := by
    intro z v w
    unfold FloerCylinderInput.metricAt FloerCylinderInput.floerMetric
    dsimp only [X₁, X₂]; rw [hJ]; rfl
  have hmet_eq : (fun z => X₁.metricAt s₁ a z) = (fun z => X₂.metricAt s₂ a z) :=
    funext fun z => funext fun v => funext fun w => hmet z v w
  have huniq : ∀ u v w : T.E,
      X₁.metricAt s₁ a y (C₁.lc s₁ a y u v) w = X₁.metricAt s₁ a y (C₂.lc s₂ a y u v) w := by
    intro u v w
    have h1 : ∀ u' v' w', fderiv ℝ (fun z => X₁.metricAt s₁ a z v' w') y u' =
        X₁.metricAt s₁ a y (C₁.lc s₁ a y u' v') w' + X₁.metricAt s₁ a y v' (C₁.lc s₁ a y u' w') :=
      C₁.metric s₁ a y hy
    have h2 := C₂.metric s₂ a y hy
    have h2' : ∀ u' v' w', fderiv ℝ (fun z => X₁.metricAt s₁ a z v' w') y u' =
        X₁.metricAt s₁ a y (C₂.lc s₂ a y u' v') w' + X₁.metricAt s₁ a y v' (C₂.lc s₂ a y u' w') := by
      intro u' v' w'
      have hf : (fun z => X₁.metricAt s₁ a z v' w') = (fun z => X₂.metricAt s₂ a z v' w') :=
        funext fun z => hmet z v' w'
      rw [hf, h2 u' v' w', ← hmet y, ← hmet y]
    have hs1 : ∀ a' b', C₁.lc s₁ a y a' b' = C₁.lc s₁ a y b' a' := C₁.symmetric s₁ a y hy
    have hs2 : ∀ a' b', C₂.lc s₂ a y a' b' = C₂.lc s₂ a y b' a' := C₂.symmetric s₂ a y hy
    have hsym : ∀ a' b', X₁.metricAt s₁ a y a' b' = X₁.metricAt s₁ a y b' a' :=
      fun a' b' => X₁.floerMetric_symm s₁ _ _ _
    have ha := h1 u v w; have ha2 := h2' u v w
    have hb := h1 v w u; have hb2 := h2' v w u
    have hc := h1 w u v; have hc2 := h2' w u v
    rw [hsym v _] at ha ha2
    rw [hs1 v u, hsym w _] at hb
    rw [hs2 v u, hsym w _] at hb2
    rw [hs1 w u, hs1 w v, hsym u _] at hc
    rw [hs2 w u, hs2 w v, hsym u _] at hc2
    linarith
  ext u v
  by_contra hne
  have hdiff : C₁.lc s₁ a y u v - C₂.lc s₂ a y u v ≠ 0 := sub_ne_zero.2 hne
  have hpos : 0 < X₁.metricAt s₁ a y (C₁.lc s₁ a y u v - C₂.lc s₂ a y u v)
      (C₁.lc s₁ a y u v - C₂.lc s₂ a y u v) := by
    have hfrom_ne : X₁.fromCoords a y (C₁.lc s₁ a y u v - C₂.lc s₂ a y u v) ≠ 0 := by
      intro h0
      have htf : X₁.toCoords a ((extChartAt T.I a).symm y)
          (X₁.fromCoords a y (C₁.lc s₁ a y u v - C₂.lc s₂ a y u v)) =
          C₁.lc s₁ a y u v - C₂.lc s₂ a y u v :=
        toCoords_fromCoords X₁ a hy (C₁.lc s₁ a y u v - C₂.lc s₂ a y u v)
      rw [h0, map_zero] at htf
      exact hdiff htf.symm
    exact X₁.floerMetric_pos s₁ _ _ hfrom_ne
  have hzero : X₁.metricAt s₁ a y (C₁.lc s₁ a y u v - C₂.lc s₂ a y u v)
      (C₁.lc s₁ a y u v - C₂.lc s₂ a y u v) = 0 := by
    have hsub : ∀ z, X₁.metricAt s₁ a y (C₁.lc s₁ a y u v - C₂.lc s₂ a y u v) z =
        X₁.metricAt s₁ a y (C₁.lc s₁ a y u v) z - X₁.metricAt s₁ a y (C₂.lc s₂ a y u v) z := by
      intro z
      unfold FloerCylinderInput.metricAt FloerCylinderInput.floerMetric
      rw [map_sub, map_sub]; rfl
    rw [hsub, huniq u v, sub_self]
  linarith

/-- If two `FloerWeakEquation` solutions agree on an open set `S` (same `H, J, u, ξ`),
then their target forms agree on `planeDir 1` a.e. on `S`. -/
theorem weakEquation_agree_on_open
    {T : FloerTarget} {k : ℕ} {δ : ℝ} {p₁ q₁ p₂ q₂ : FloerEnd T}
    {P₁ : FloerCylinderPath T p₁ q₁} {hP₁ : P₁.admissible k δ} {u₁ : FloerCylinderMap T p₁ q₁}
    {P₂ : FloerCylinderPath T p₂ q₂} {hP₂ : P₂.admissible k δ} {u₂ : FloerCylinderMap T p₂ q₂}
    (C₁ : FloerConnectionData ⟨T, p₁, q₁, P₁, u₁, k, δ, hP₁⟩)
    (C₂ : FloerConnectionData ⟨T, p₂, q₂, P₂, u₂, k, δ, hP₂⟩)
    {S : Set PlaneCoord} (hS : IsOpen S)
    (hH : ∀ y ∈ S, P₁.H (y 1) = P₂.H (y 1))
    (hJ : ∀ y ∈ S, P₁.J (y 1) = P₂.J (y 1))
    (hu : ∀ y ∈ S, u₁.outward true y = u₂.outward true y)
    {ξ₁ ξ₂ : PlaneCoord → T.E} {η₁ η₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)}
    (hw₁ : FloerWeakEquation C₁ .trajectory ξ₁ η₁)
    (hw₂ : FloerWeakEquation C₂ .trajectory ξ₂ η₂)
    (hξ : ξ₁ =ᵐ[volume.restrict S] ξ₂) :
    ∀ᵐ y ∂volume.restrict S, η₁ y (planeDir 1) = η₂ y (planeDir 1) := by
  letI := T.σ.manifold
  letI := T.σ.finite
  let X₁ : FloerCylinderInput := ⟨T, p₁, q₁, P₁, u₁, k, δ, hP₁⟩
  let X₂ : FloerCylinderInput := ⟨T, p₂, q₂, P₂, u₂, k, δ, hP₂⟩
  classical
  let c0 : FloerNormChoice X₁ := Classical.choice (Norm.floerNormChoice_nonempty X₁)
  have h0cov : (0 : PlaneCoord) ∈ ⋃ j : Fin c0.m, (c0.patch j).region :=
    c0.covers (show (0 : PlaneCoord) ∈ {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ c0.cut} from
      ⟨le_rfl, zero_le_one, by simp [c0.zero_le_cut]⟩)
  let j0 : Fin c0.m := Classical.choose (mem_iUnion.1 h0cov)
  let edim := (c0.patch j0).dim
  let ef := (c0.patch j0).frame
  have hloc : ∀ z ∈ S, ∃ r > 0, ball z r ⊆ S ∧
      ∀ᵐ y ∂volume.restrict (ball z r), η₁ y (planeDir 1) = η₂ y (planeDir 1) := by
    intro z hz
    have hsrc_open : IsOpen {y : PlaneCoord | X₁.liftMap y ∈ (extChartAt T.I (X₁.liftMap z)).source} :=
      (isOpen_extChartAt_source (I := T.I) (X₁.liftMap z)).preimage (Norm.continuous_liftMap X₁)
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (hsrc_open.inter hS) z
      ⟨mem_extChartAt_source (I := T.I) _, hz⟩
    refine ⟨r / 2, half_pos hr, (ball_subset_ball (by linarith)).trans (hsub.trans inter_subset_right), ?_⟩
    have hbr : ∀ w ∈ closedBall z (r / 2),
        X₁.liftMap w ∈ (extChartAt T.I (X₁.liftMap z)).source ∧ w ∈ S :=
      fun w hw => hsub (closedBall_subset_ball (by linarith) hw)
    let P_1 : FloerPatch X₁ :=
      ⟨X₁.liftMap z, edim, ef, ball z (r / 2), isOpen_ball,
        (isCompact_closedBall z (r / 2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
        fun w hw => (hbr w (closure_ball_subset_closedBall hw)).1⟩
    let P_2 : FloerPatch X₂ :=
      ⟨X₁.liftMap z, edim, ef, ball z (r / 2), isOpen_ball,
        (isCompact_closedBall z (r / 2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
        fun w hw => by
          have h1 := hbr w (closure_ball_subset_closedBall hw)
          change u₂.outward true w ∈ (extChartAt T.I (X₁.liftMap z)).source
          rw [← hu w h1.2]; exact h1.1⟩
    obtain ⟨U₂, V₂, hj₂⟩ := (hw₂ P_2).1
    have hξ_ball : ξ₁ =ᵐ[volume.restrict (ball z (r / 2))] ξ₂ :=
      ae_restrict_of_ae_restrict_of_subset
        (fun w hw => (hbr w (ball_subset_closedBall hw)).2) hξ
    have hj₁ : P_1.IsFirstJet ξ₁ U₂ V₂ := by
      refine ⟨fun d i => ?_, fun d i => ?_⟩
      · refine weakDeriv_congr_both ?_ EventuallyEq.rfl (hj₂.1 d i)
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
        change ef (extChartAt T.I (X₁.liftMap z) (u₂.outward true y)) i =
          ef (extChartAt T.I (X₁.liftMap z) (u₁.outward true y)) i
        rw [hu y (hbr y (ball_subset_closedBall hy)).2]
      · refine weakDeriv_congr_both ?_ EventuallyEq.rfl (hj₂.2 d i)
        filter_upwards [hξ_ball, ae_restrict_mem isOpen_ball.measurableSet] with y hξy hy
        have hu_y := hu y (hbr y (ball_subset_closedBall hy)).2
        change ef (X₂.toCoords (X₁.liftMap z) (u₂.outward true y) (ξ₂ y)) i =
          ef (X₁.toCoords (X₁.liftMap z) (u₁.outward true y) (ξ₁ y)) i
        rw [hξy, hu_y]; rfl
    have hfd₁ := (hw₁ P_1).2 U₂ V₂ hj₁
    have hfd₂ := (hw₂ P_2).2 U₂ V₂ hj₂
    filter_upwards [hfd₁, hfd₂, hξ_ball, ae_restrict_mem isOpen_ball.measurableSet] with y hy1 hy2 hξy hyb
    have h1 := hbr y (ball_subset_closedBall hyb)
    have hHy := hH y h1.2
    have hJy := hJ y h1.2
    have huy := hu y h1.2
    have hto : X₁.toCoords (X₁.liftMap z) (X₁.liftMap y) (η₁ y (planeDir 1)) =
        X₁.toCoords (X₁.liftMap z) (X₁.liftMap y) (η₂ y (planeDir 1)) := by
      have hloc_eq : X₁.localMap (X₁.liftMap z) (floerTS y) = X₂.localMap (X₁.liftMap z) (floerTS y) := by
        show extChartAt T.I (X₁.liftMap z) (u₁.outward true y) =
          extChartAt T.I (X₁.liftMap z) (u₂.outward true y)
        rw [huy]
      have hcx_eq : X₁.complexAt (y 1) (X₁.liftMap z) = X₂.complexAt (y 1) (X₁.liftMap z) := by
        funext w; ext v; unfold FloerCylinderInput.complexAt; dsimp only [X₁, X₂]; rw [hJy]; rfl
      have hfld_eq : X₁.fieldAt (floerTS y) (X₁.liftMap z) = X₂.fieldAt (floerTS y) (X₁.liftMap z) := by
        funext w; unfold FloerCylinderInput.fieldAt; dsimp only [X₁, X₂]; rw [show (floerTS y).2 = y 1 from rfl, hHy]; rfl
      have hy_tgt : X₁.localMap (X₁.liftMap z) (floerTS y) ∈ (extChartAt T.I (X₁.liftMap z)).target :=
        (extChartAt T.I (X₁.liftMap z)).map_source h1.1
      have hlc_eq : C₁.lc (y 1) (X₁.liftMap z) (X₁.localMap (X₁.liftMap z) (floerTS y)) =
          C₂.lc (y 1) (X₁.liftMap z) (X₁.localMap (X₁.liftMap z) (floerTS y)) :=
        lc_eq_of_J_eq_shift C₁ C₂ (y 1) (y 1) hJy _ _ hy_tgt
      have hcor_eq : C₁.corrected (y 1) (X₁.liftMap z) (X₁.localMap (X₁.liftMap z) (floerTS y)) =
          C₂.corrected (y 1) (X₁.liftMap z) (X₁.localMap (X₁.liftMap z) (floerTS y)) := by
        unfold FloerConnectionData.corrected; dsimp only; rw [hcx_eq, hlc_eq]
      have htor_eq : C₁.torsion (y 1) (X₁.liftMap z) (X₁.localMap (X₁.liftMap z) (floerTS y)) =
          C₂.torsion (y 1) (X₁.liftMap z) (X₁.localMap (X₁.liftMap z) (floerTS y)) := by
        unfold FloerConnectionData.torsion; rw [hcor_eq]
      have hvc : P_1.vCoord ξ₁ y = P_2.vCoord ξ₂ y := by
        change X₁.toCoords (X₁.liftMap z) (u₁.outward true y) (ξ₁ y) =
          X₂.toCoords (X₁.liftMap z) (u₂.outward true y) (ξ₂ y)
        rw [huy, hξy]; rfl
      have h2' := hy2 (planeDir 1)
      have h1' := hy1 (planeDir 1)
      have hto2 : X₂.toCoords (X₁.liftMap z) (X₂.liftMap y) (η₂ y (planeDir 1)) =
          X₁.toCoords (X₁.liftMap z) (X₁.liftMap y) (η₂ y (planeDir 1)) := by
        change mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I (X₁.liftMap z)) (u₂.outward true y) (η₂ y (planeDir 1)) =
          mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I (X₁.liftMap z)) (u₁.outward true y) (η₂ y (planeDir 1))
        rw [huy]
      rw [h1', ← hto2, h2', hvc]
      unfold floerPrincipalValue cylinderProject floerPrincipalTensor
      dsimp only [X₁, X₂, P_1, P_2] at hloc_eq hcx_eq hfld_eq hcor_eq htor_eq ⊢
      have he2 : (floerTS y).2 = y 1 := rfl
      rw [he2, ← hloc_eq, hcx_eq, hfld_eq, hcor_eq, htor_eq]
      rfl
    have hinj1 : X₁.fromCoords (X₁.liftMap z) (X₁.localMap (X₁.liftMap z) (floerTS y))
        (X₁.toCoords (X₁.liftMap z) (X₁.liftMap y) (η₁ y (planeDir 1))) = η₁ y (planeDir 1) :=
      fromCoords_toCoords X₁ (X₁.liftMap z) h1.1.1 (η₁ y (planeDir 1))
    have hinj2 : X₁.fromCoords (X₁.liftMap z) (X₁.localMap (X₁.liftMap z) (floerTS y))
        (X₁.toCoords (X₁.liftMap z) (X₁.liftMap y) (η₂ y (planeDir 1))) = η₂ y (planeDir 1) :=
      fromCoords_toCoords X₁ (X₁.liftMap z) h1.1.1 (η₂ y (planeDir 1))
    rw [← hinj1, ← hinj2, hto]
  haveI : SecondCountableTopology PlaneCoord :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isInducing.secondCountableTopology
  have hcov : S = ⋃ z : {z // z ∈ S}, ball z.1 (Classical.choose (hloc z.1 z.2)) := by
    ext y; simp only [mem_iUnion, Subtype.exists]
    exact ⟨fun hy => ⟨y, hy, mem_ball_self (Classical.choose_spec (hloc y hy)).1⟩,
      fun ⟨z, hz, hy⟩ => (Classical.choose_spec (hloc z hz)).2.1 hy⟩
  obtain ⟨t, ht_count, ht_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun z : {z // z ∈ S} => ball z.1 (Classical.choose (hloc z.1 z.2)))
    (fun _ => isOpen_ball)
  rw [← hcov] at ht_cov
  rw [← ht_cov, ae_restrict_biUnion_iff _ ht_count]
  intro z _; exact (Classical.choose_spec (hloc z.1 z.2)).2.2

/-- If `ξ =ᵐ 0` on an open set `S`, then any `FloerWeakEquation` image `η` vanishes on `planeDir 1`
a.e. on `S`. -/
theorem weakEquation_zero_on_open {F : FloerCylinderInput} (C : FloerConnectionData F)
    {ξ : FloerAlong F} {η : FloerForms F} (hw : FloerWeakEquation C .trajectory ξ η)
    {S : Set PlaneCoord} (hS : IsOpen S) (hξ0 : ξ =ᵐ[volume.restrict S] 0) :
    ∀ᵐ y ∂volume.restrict S, η y (planeDir 1) = 0 := by
  have hw0 : FloerWeakEquation C .trajectory (0 : FloerAlong F) (0 : FloerForms F) := by
    have h0 := weakEquation_mul_axis C (a := fun _ => (0 : ℝ)) contDiff_const hw
    have hξ_eq : (fun y => (0 : ℝ) • ξ y) = (0 : FloerAlong F) := funext fun _ => zero_smul _ _
    have hη_eq : axisCutoffForm F (fun _ => 0) ξ η = (0 : FloerForms F) := funext fun y => by
      simp [axisCutoffForm, deriv_const]
    rwa [hξ_eq, hη_eq] at h0
  have h := weakEquation_agree_on_open C C hS (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    hw hw0 hξ0
  filter_upwards [h] with y hy; simpa using hy

end LocalWeak

/-! ### 5. Exact defect decomposition for `D_L (Q_L y) - y` -/

section DefectDecomp

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
variable {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}

/-- Tangent derivative of `A.log t` viewed explicitly in `Fin A.n → ℝ`. -/
private abbrev dlog (A : FloerTube q) (t : FloerTime) (x : T.M) (v : TangentSpace T.I x) :
    Fin A.n → ℝ :=
  mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t) x v

/-- Packaged defect decomposition for `D_L (Q_L y) - y`. -/
structure DefectDecomp {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y)
    (Q_L : d.glued.Y →L[ℝ] Aux (C₁.n + C₂.n) × d.glued.W)
    (ts : TargetSplitData d A L)
    (R₁ : m₁.Y →L[ℝ] Aux C₁.n × m₁.W) (R₂ : m₂.Y →L[ℝ] Aux C₂.n × m₂.W)
    (C_m1 : FloerConnectionData m₁.stage.includeData.1.raw)
    (C_m2 : FloerConnectionData m₂.stage.includeData.1.raw)
    (C_gl : FloerConnectionData d.glued.stage.includeData.1.raw)
    (y : d.glued.Y) where
  ξ₁ : FloerAlong m₁.stage.includeData.1.raw
  ξ₂ : FloerAlong m₂.stage.includeData.1.raw
  η_err : FloerForms d.glued.stage.includeData.1.raw
  η_opL : FloerForms d.glued.stage.includeData.1.raw
  η_opR : FloerForms d.glued.stage.includeData.1.raw
  η₁_cut : FloerForms (shiftInput m₁.stage.includeData.1.raw (-L))
  η₂_cut : FloerForms (shiftInput m₂.stage.includeData.1.raw L)
  rel_ξ₁ : m₁.src.rel (R₁ (ts.S₁ y)).2 ξ₁
  rel_ξ₂ : m₂.src.rel (R₂ (ts.S₂ y)).2 ξ₂
  rel_err : d.glued.tgt.rel (stabilizedValue d.glued.op L₃ (Q_L y) - y) η_err
  weak_opL : FloerWeakEquation C_gl .trajectory (glueSecLeft d A L ξ₁) η_opL
  weak_opR : FloerWeakEquation C_gl .trajectory (glueSecRight d A L ξ₂) η_opR
  weak_cut1 : FloerWeakEquation (shiftConn C_m1 (-L)) .trajectory
    (fun z => floerCut (z 1 + L / 2) • ξ₁ (z + !₂[0, -L])) η₁_cut
  weak_cut2 : FloerWeakEquation (shiftConn C_m2 L) .trajectory
    (fun z => floerCut (-(z 1) + L / 2) • ξ₂ (z + !₂[0, L])) η₂_cut
  ext_zero : ∀ᵐ z ∂volume.restrict {z : PlaneCoord | L / 2 - 1 < |z 1|}, η_err z = 0
  commL_zero_hi : ∀ᵐ z ∂volume.restrict {z : PlaneCoord | 1 < z 1},
    η_opL z (planeDir 1) = η₁_cut z (planeDir 1)
  commL_zero_lo : ∀ᵐ z ∂volume.restrict {z : PlaneCoord | z 1 < -(L / 2 - 1)},
    η_opL z (planeDir 1) = 0 ∧ η₁_cut z (planeDir 1) = 0
  commR_zero_lo : ∀ᵐ z ∂volume.restrict {z : PlaneCoord | z 1 < -1},
    η_opR z (planeDir 1) = η₂_cut z (planeDir 1)
  commR_zero_hi : ∀ᵐ z ∂volume.restrict {z : PlaneCoord | L / 2 - 1 < z 1},
    η_opR z (planeDir 1) = 0 ∧ η₂_cut z (planeDir 1) = 0
  dlog_secL : ∀ z : PlaneCoord, |z 1| < L / 2 →
    dlog A (z 0 : FloerTime) (d.glued.stage.map.outward true z)
      (glueSecLeft d A L ξ₁ z) =
    floerCut (z 1 + L / 2) •
      dlog A (z 0 : FloerTime)
        (m₁.stage.map.outward true (z + !₂[0, -L])) (ξ₁ (z + !₂[0, -L]))
  dlog_cutL : ∀ z : PlaneCoord, |z 1| < L / 2 →
    dlog A (z 0 : FloerTime)
      ((shiftInput m₁.stage.includeData.1.raw (-L)).liftMap z)
      (floerCut (z 1 + L / 2) • ξ₁ (z + !₂[0, -L])) =
    floerCut (z 1 + L / 2) •
      dlog A (z 0 : FloerTime)
        (m₁.stage.map.outward true (z + !₂[0, -L])) (ξ₁ (z + !₂[0, -L]))
  dlog_secR : ∀ z : PlaneCoord, |z 1| < L / 2 →
    dlog A (z 0 : FloerTime) (d.glued.stage.map.outward true z)
      (glueSecRight d A L ξ₂ z) =
    floerCut (-(z 1) + L / 2) •
      dlog A (z 0 : FloerTime)
        (m₂.stage.map.outward true (z + !₂[0, L])) (ξ₂ (z + !₂[0, L]))
  dlog_cutR : ∀ z : PlaneCoord, |z 1| < L / 2 →
    dlog A (z 0 : FloerTime)
      ((shiftInput m₂.stage.includeData.1.raw L).liftMap z)
      (floerCut (-(z 1) + L / 2) • ξ₂ (z + !₂[0, L])) =
    floerCut (-(z 1) + L / 2) •
      dlog A (z 0 : FloerTime)
        (m₂.stage.map.outward true (z + !₂[0, L])) (ξ₂ (z + !₂[0, L]))
  interior_decomp : ∀ᵐ z ∂volume.restrict {z : PlaneCoord | |z 1| < L / 2},
    dlog A (z 0 : FloerTime) (d.glued.stage.map.outward true z)
      (η_err z (planeDir 1)) =
    (dlog A (z 0 : FloerTime) (d.glued.stage.map.outward true z)
        (η_opL z (planeDir 1)) -
      dlog A (z 0 : FloerTime)
        ((shiftInput m₁.stage.includeData.1.raw (-L)).liftMap z) (η₁_cut z (planeDir 1))) +
    ((1 / 2 : ℝ) * deriv floerCut (z 1 + L / 2)) •
      dlog A (z 0 : FloerTime)
        (m₁.stage.map.outward true (z + !₂[0, -L])) (ξ₁ (z + !₂[0, -L])) +
    (dlog A (z 0 : FloerTime) (d.glued.stage.map.outward true z)
        (η_opR z (planeDir 1)) -
      dlog A (z 0 : FloerTime)
        ((shiftInput m₂.stage.includeData.1.raw L).liftMap z) (η₂_cut z (planeDir 1))) +
    (-(1 / 2 : ℝ) * deriv floerCut (-(z 1) + L / 2)) •
      dlog A (z 0 : FloerTime)
        (m₂.stage.map.outward true (z + !₂[0, L])) (ξ₂ (z + !₂[0, L]))

private lemma mfderiv_log_congr (A : FloerTube q) {t₁ t₂ : FloerTime} {x₁ x₂ : T.M}
    (ht : t₁ = t₂) (hx : x₁ = x₂) {v₁ : TangentSpace T.I x₁} {v₂ : TangentSpace T.I x₂}
    (hv : HEq v₁ v₂) :
    mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t₁) x₁ v₁ =
      mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t₂) x₂ v₂ := by
  subst ht; subst hx; cases hv; rfl

theorem exists_defectDecomp
    {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L ρ R_stab : ℝ)
    (hd : d.IsPregluing A L) (hR_nn : 0 ≤ R_stab) (hL : 2 * R_stab + 10 ≤ L)
    (htube : HalfNeckTubeProp d A L ρ)
    (hStab₁ : ∀ a : Aux C₁.n, ∃ η : FloerForms m₁.stage.includeData.1.raw,
      m₁.tgt.rel (C₁.L a) η ∧ ∀ z : PlaneCoord, R_stab ≤ |z 1| → η z = 0)
    (hStab₂ : ∀ a : Aux C₂.n, ∃ η : FloerForms m₂.stage.includeData.1.raw,
      m₂.tgt.rel (C₂.L a) η ∧ ∀ z : PlaneCoord, R_stab ≤ |z 1| → η z = 0)
    (L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y)
    (e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n))
    (hGS : IsGluedStab d C₁ C₂ L₃ e)
    (ts : TargetSplitData d A L)
    (R₁ : m₁.Y →L[ℝ] Aux C₁.n × m₁.W) (hR₁ : ∀ y₁, stabilizedValue m₁.op C₁.L (R₁ y₁) = y₁)
    (R₂ : m₂.Y →L[ℝ] Aux C₂.n × m₂.W) (hR₂ : ∀ y₂, stabilizedValue m₂.op C₂.L (R₂ y₂) = y₂)
    (Q_L : d.glued.Y →L[ℝ] Aux (C₁.n + C₂.n) × d.glued.W)
    (hQ₁ : ∀ y, (Q_L y).1 = e.toLinearMap ((R₁ (ts.S₁ y)).1, (R₂ (ts.S₂ y)).1))
    (hQ₂ : ∀ y ξ₁ ξ₂, m₁.src.rel (R₁ (ts.S₁ y)).2 ξ₁ → m₂.src.rel (R₂ (ts.S₂ y)).2 ξ₂ →
      d.glued.src.rel (Q_L y).2 (glueSecRep d A L ξ₁ ξ₂))
    (C_m1 : FloerConnectionData m₁.stage.includeData.1.raw)
    (C_m2 : FloerConnectionData m₂.stage.includeData.1.raw)
    (C_gl : FloerConnectionData d.glued.stage.includeData.1.raw)
    (y : d.glued.Y) :
    Nonempty (DefectDecomp d A L L₃ Q_L ts R₁ R₂ C_m1 C_m2 C_gl y) := by
  have hL10 : 10 ≤ L := by linarith
  let p₁ := R₁ (ts.S₁ y)
  let p₂ := R₂ (ts.S₂ y)
  obtain ⟨η, hη⟩ := d.glued.tgt.isRealization.exists_rep y
  obtain ⟨ξ₁, hξ₁⟩ := m₁.src.isRealization.exists_rep p₁.2
  obtain ⟨ξ₂, hξ₂⟩ := m₂.src.isRealization.exists_rep p₂.2
  obtain ⟨η₁_op, hη₁_op⟩ := m₁.tgt.isRealization.exists_rep (m₁.op p₁.2)
  obtain ⟨η₂_op, hη₂_op⟩ := m₂.tgt.isRealization.exists_rep (m₂.op p₂.2)
  obtain ⟨η₁_st, hη₁_st_rel, hη₁_st_supp⟩ := hStab₁ p₁.1
  obtain ⟨η₂_st, hη₂_st_rel, hη₂_st_supp⟩ := hStab₂ p₂.1
  obtain ⟨η_st, hη_st_rel, hη_st_ae⟩ := hGS.2.2 p₁.1 p₂.1 η₁_st η₂_st hη₁_st_rel hη₂_st_rel
  -- Split `w = (Q_L y).2 = wL + wR`
  obtain ⟨wL, hwL⟩ := d.glued.src.isRealization.surj _
    (glueSecLeft_mem d A L ρ hd hL10 htube (m₁.src.isRealization.rep_mem p₁.2 ξ₁ hξ₁))
  obtain ⟨wR, hwR⟩ := d.glued.src.isRealization.surj _
    (glueSecRight_mem d A L ρ hd hL10 htube (m₂.src.isRealization.rep_mem p₂.2 ξ₂ hξ₂))
  have hw_eq : (Q_L y).2 = wL + wR :=
    d.glued.src.isRealization.unique _ _ _ (hQ₂ y ξ₁ ξ₂ hξ₁ hξ₂)
      (d.glued.src.isRealization.rel_add _ _ _ _ hwL hwR)
  obtain ⟨η_opL, hη_opL⟩ := d.glued.tgt.isRealization.exists_rep (d.glued.op wL)
  obtain ⟨η_opR, hη_opR⟩ := d.glued.tgt.isRealization.exists_rep (d.glued.op wR)
  -- `η_err` represents `stabilizedValue d.glued.op L₃ (Q_L y) - y`
  let η_st' : FloerForms d.glued.stage.includeData.1.raw := η_st
  let η_err : FloerForms d.glued.stage.includeData.1.raw :=
    fun z => η_st' z + (η_opL z + η_opR z) - η z
  have hη_err_rel : d.glued.tgt.rel (stabilizedValue d.glued.op L₃ (Q_L y) - y) η_err := by
    have hD : stabilizedValue d.glued.op L₃ (Q_L y) =
        L₃ (e.toLinearMap (p₁.1, p₂.1)) + (d.glued.op wL + d.glued.op wR) := by
      change L₃ (Q_L y).1 + d.glued.op (Q_L y).2 = _
      rw [hQ₁ y, hw_eq, map_add]
    rw [hD, sub_eq_add_neg]
    have h1 := d.glued.tgt.isRealization.rel_add _ _ _ _ hη_st_rel
      (d.glued.tgt.isRealization.rel_add _ _ _ _ hη_opL hη_opR)
    have h2 := d.glued.tgt.isRealization.rel_smul (-1 : ℝ) _ _ hη
    have h3 := d.glued.tgt.isRealization.rel_add _ _ _ _ h1 h2
    have hneg : (-1 : ℝ) • y = -y := neg_one_smul ℝ y
    rw [hneg] at h3
    convert h3 using 1
    funext z; simp [η_err, η_st', sub_eq_add_neg]
  -- Weak equations
  have hw_m1 : FloerWeakEquation C_m1 .trajectory ξ₁ η₁_op :=
    m₁.models.weak C_m1 hξ₁ hη₁_op
  have hw_m2 : FloerWeakEquation C_m2 .trajectory ξ₂ η₂_op :=
    m₂.models.weak C_m2 hξ₂ hη₂_op
  have hw_opL : FloerWeakEquation C_gl .trajectory (glueSecLeft d A L ξ₁) η_opL :=
    d.glued.models.weak C_gl hwL hη_opL
  have hw_opR : FloerWeakEquation C_gl .trajectory (glueSecRight d A L ξ₂) η_opR :=
    d.glued.models.weak C_gl hwR hη_opR
  -- Shifted + cutoff weak equations
  let a₁ : ℝ → ℝ := fun s => floerCut (s + L / 2)
  let a₂ : ℝ → ℝ := fun s => floerCut (-s + L / 2)
  have ha₁ : ContDiff ℝ ∞ a₁ := contDiff_floerCut.comp (contDiff_id.add contDiff_const)
  have ha₂ : ContDiff ℝ ∞ a₂ := contDiff_floerCut.comp (contDiff_id.neg.add contDiff_const)
  have hda₁ : ∀ s : ℝ, deriv a₁ s = deriv floerCut (s + L / 2) := fun s => by
    have h1 : HasDerivAt floerCut (deriv floerCut (s + L / 2)) (s + L / 2) :=
      (contDiff_floerCut.differentiable (by simp) _).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => t + L / 2) 1 s := (hasDerivAt_id s).add_const (L / 2)
    simpa using (h1.comp s h2).deriv
  have hda₂ : ∀ s : ℝ, deriv a₂ s = -deriv floerCut (-s + L / 2) := fun s => by
    have h1 : HasDerivAt floerCut (deriv floerCut (-s + L / 2)) (-s + L / 2) :=
      (contDiff_floerCut.differentiable (by simp) _).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => -t + L / 2) (-1) s := (hasDerivAt_id s).neg.add_const (L / 2)
    simpa using (h1.comp s h2).deriv
  let η₁_cut : FloerForms (shiftInput m₁.stage.includeData.1.raw (-L)) :=
    axisCutoffForm (shiftInput m₁.stage.includeData.1.raw (-L)) a₁
      (fun z => ξ₁ (z + !₂[0, -L])) (fun z => η₁_op (z + !₂[0, -L]))
  let η₂_cut : FloerForms (shiftInput m₂.stage.includeData.1.raw L) :=
    axisCutoffForm (shiftInput m₂.stage.includeData.1.raw L) a₂
      (fun z => ξ₂ (z + !₂[0, L])) (fun z => η₂_op (z + !₂[0, L]))
  have hw_cut1 : FloerWeakEquation (shiftConn C_m1 (-L)) .trajectory
      (fun z => a₁ (z 1) • ξ₁ (z + !₂[0, -L])) η₁_cut :=
    weakEquation_mul_axis (shiftConn C_m1 (-L)) ha₁ (weakEquation_shift C_m1 (-L) hw_m1)
  have hw_cut2 : FloerWeakEquation (shiftConn C_m2 L) .trajectory
      (fun z => a₂ (z 1) • ξ₂ (z + !₂[0, L])) η₂_cut :=
    weakEquation_mul_axis (shiftConn C_m2 L) ha₂ (weakEquation_shift C_m2 L hw_m2)
  -- Right-inverse target equations `η₁_st + η₁_op =ᵐ split₁Rep η` and `η₂_st + η₂_op =ᵐ split₂Rep η`
  have hsplit1_ae : (fun z => η₁_st z + η₁_op z) =ᵐ[volume] split₁Rep d A L η := by
    have hrel_sum : m₁.tgt.rel (ts.S₁ y) (fun z => η₁_st z + η₁_op z) := by
      have h := m₁.tgt.isRealization.rel_add _ _ _ _ hη₁_st_rel hη₁_op
      rwa [show C₁.L p₁.1 + m₁.op p₁.2 = ts.S₁ y from hR₁ (ts.S₁ y)] at h
    exact targetModel_rel_ae_eq m₁.tgt hrel_sum (ts.S₁_rel y η hη)
  have hsplit2_ae : (fun z => η₂_st z + η₂_op z) =ᵐ[volume] split₂Rep d A L η := by
    have hrel_sum : m₂.tgt.rel (ts.S₂ y) (fun z => η₂_st z + η₂_op z) := by
      have h := m₂.tgt.isRealization.rel_add _ _ _ _ hη₂_st_rel hη₂_op
      rwa [show C₂.L p₂.1 + m₂.op p₂.2 = ts.S₂ y from hR₂ (ts.S₂ y)] at h
    exact targetModel_rel_ae_eq m₂.tgt hrel_sum (ts.S₂_rel y η hη)
  have hsplit1_sh := (measurePreserving_add_right volume !₂[0, -L]).quasiMeasurePreserving.ae hsplit1_ae
  have hsplit2_sh := (measurePreserving_add_right volume !₂[0, L]).quasiMeasurePreserving.ae hsplit2_ae
  -- Commutator vanishing on `{1 < z 1}`, `{z 1 < -(L/2 - 1)}`, `{z 1 < -1}`, `{L/2 - 1 < z 1}`
  have hcommL_hi : ∀ᵐ z ∂volume.restrict {z : PlaneCoord | 1 < z 1},
      η_opL z (planeDir 1) = η₁_cut z (planeDir 1) := by
    have hO : IsOpen {z : PlaneCoord | (1 : ℝ) < z 1} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    refine weakEquation_agree_on_open C_gl (shiftConn C_m1 (-L)) hO
      (fun z hz => by
        have h := hd.2.2.2.1 (z 1) (by linarith [show (1 : ℝ) < z 1 from hz])
        simpa [shiftPath, sub_eq_add_neg] using h.1)
      (fun z hz => by
        have h := hd.2.2.2.1 (z 1) (by linarith [show (1 : ℝ) < z 1 from hz])
        simpa [shiftPath, sub_eq_add_neg] using h.2)
      (fun z hz => by
        change d.glued.stage.map.u ((z 0 : FloerTime), z 1) =
          m₁.stage.map.u ((z 0 : FloerTime), z 1 + -L)
        rw [← sub_eq_add_neg]
        exact hd.2.2.2.2.2.1 (z 0 : FloerTime) (z 1) (le_of_lt hz))
      hw_opL hw_cut1 ?_
    filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
    simp [glueSecLeft, a₁, le_of_lt hz]
  have hcommL_lo : ∀ᵐ z ∂volume.restrict {z : PlaneCoord | z 1 < -(L / 2 - 1)},
      η_opL z (planeDir 1) = 0 ∧ η₁_cut z (planeDir 1) = 0 := by
    have hO : IsOpen {z : PlaneCoord | z 1 < -(L / 2 - 1)} :=
      isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const
    have h1 := weakEquation_zero_on_open C_gl hw_opL hO (by
      filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
      have hcut0 : floerCut (z 1 + L / 2) = 0 := floerCut_zero_of_le_one (by linarith [show z 1 < -(L / 2 - 1) from hz])
      simp [glueSecLeft, hcut0])
    have h2 := weakEquation_zero_on_open (shiftConn C_m1 (-L)) hw_cut1 hO (by
      filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
      have hcut0 : a₁ (z 1) = 0 := floerCut_zero_of_le_one (by linarith [show z 1 < -(L / 2 - 1) from hz])
      simp [hcut0])
    exact h1.and h2
  have hcommR_lo : ∀ᵐ z ∂volume.restrict {z : PlaneCoord | z 1 < -1},
      η_opR z (planeDir 1) = η₂_cut z (planeDir 1) := by
    have hO : IsOpen {z : PlaneCoord | z 1 < (-1 : ℝ)} :=
      isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const
    refine weakEquation_agree_on_open C_gl (shiftConn C_m2 L) hO
      (fun z hz => by
        have h := hd.2.2.2.2.1 (z 1) (by linarith [show z 1 < (-1 : ℝ) from hz])
        simpa [shiftPath] using h.1)
      (fun z hz => by
        have h := hd.2.2.2.2.1 (z 1) (by linarith [show z 1 < (-1 : ℝ) from hz])
        simpa [shiftPath] using h.2)
      (fun z hz => by
        change d.glued.stage.map.u ((z 0 : FloerTime), z 1) =
          m₂.stage.map.u ((z 0 : FloerTime), z 1 + L)
        exact hd.2.2.2.2.2.2.1 (z 0 : FloerTime) (z 1) (le_of_lt hz))
      hw_opR hw_cut2 ?_
    filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
    simp [glueSecRight, a₂, le_of_lt hz]
  have hcommR_hi : ∀ᵐ z ∂volume.restrict {z : PlaneCoord | L / 2 - 1 < z 1},
      η_opR z (planeDir 1) = 0 ∧ η₂_cut z (planeDir 1) = 0 := by
    have hO : IsOpen {z : PlaneCoord | L / 2 - 1 < z 1} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    have h1 := weakEquation_zero_on_open C_gl hw_opR hO (by
      filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
      have hcut0 : floerCut (-(z 1) + L / 2) = 0 := floerCut_zero_of_le_one (by linarith [show L / 2 - 1 < z 1 from hz])
      simp [glueSecRight, hcut0])
    have h2 := weakEquation_zero_on_open (shiftConn C_m2 L) hw_cut2 hO (by
      filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
      have hcut0 : a₂ (z 1) = 0 := floerCut_zero_of_le_one (by linarith [show L / 2 - 1 < z 1 from hz])
      simp [hcut0])
    exact h1.and h2
  -- Exterior vanishing of `η_err` on `{L / 2 - 1 < |z 1|}`
  have hanti_err : AntiLinearForm d.glued.stage.includeData.1.raw η_err :=
    (d.glued.tgt.isRealization.rep_mem _ η_err hη_err_rel).2.1
  have hext_hi : ∀ᵐ z ∂volume.restrict {z : PlaneCoord | L / 2 - 1 < z 1}, η_err z = 0 := by
    have hO_hi : IsOpen {z : PlaneCoord | L / 2 - 1 < z 1} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    have hsub : {z : PlaneCoord | L / 2 - 1 < z 1} ⊆ {z : PlaneCoord | (1 : ℝ) < z 1} :=
      fun z hz => by change (1 : ℝ) < z 1; linarith [show L / 2 - 1 < z 1 from hz]
    have hL_hi := ae_restrict_of_ae_restrict_of_subset hsub hcommL_hi
    filter_upwards [hL_hi, hcommR_hi,
      ae_restrict_of_ae hη_st_ae, ae_restrict_of_ae hsplit1_sh, ae_restrict_of_ae hanti_err,
      ae_restrict_mem hO_hi.measurableSet] with z hL_eq hR_eq hst hsp1 hanti hz
    have hz_gt : L / 2 - 1 < z 1 := hz
    have ha1_one : a₁ (z 1) = 1 := floerCut_one_of_two_le (by linarith)
    have hda1_zero : deriv a₁ (z 1) = 0 := by
      have hev : a₁ =ᶠ[𝓝 (z 1)] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds (show (2 : ℝ) - L / 2 < z 1 by linarith)] with s hs
        have hs' : 2 - L / 2 < s := mem_Ioi.1 hs
        exact floerCut_one_of_two_le (by linarith)
      rw [hev.deriv_eq, deriv_const]
    have hη1_cut_eq : η₁_cut z (planeDir 1) = η₁_op (z + !₂[0, -L]) (planeDir 1) := by
      simp [η₁_cut, axisCutoffForm, ha1_one, hda1_zero]; rfl
    have hcut_pos : floerCut (z 1) = 1 := floerCut_one_of_two_le (by linarith)
    have hcut_neg : floerCut (-(z 1)) = 0 := floerCut_zero_of_le_one (by linarith)
    have hsh_eq : d.shift = !₂[0, -L] := hd.1
    have hst_eq : η_st' z (planeDir 1) = η₁_st (z + !₂[0, -L]) (planeDir 1) := by
      change η_st z (planeDir 1) = _
      rw [hst, hsh_eq, hcut_pos, hcut_neg]; simp; rfl
    have hsp1_eq : split₁Rep d A L η (z + !₂[0, -L]) (planeDir 1) = η z (planeDir 1) := by
      have h1 : (z + !₂[0, -L] + !₂[0, L]) = z := by ext i; fin_cases i <;> simp
      have hstep : floerStep (z 1) = 1 := floerStep_one_of_one_le (by linarith)
      simp only [split₁Rep, mkAntiLinear_dir1, split₁Dir1, h1, show (1 : ℝ) ≤ z 1 by linarith,
        ↓reduceIte, hstep, one_smul]
    have hdir1 : η_err z (planeDir 1) = 0 := by
      have hsp1' : η₁_st (z + !₂[0, -L]) (planeDir 1) + η₁_op (z + !₂[0, -L]) (planeDir 1) =
          split₁Rep d A L η (z + !₂[0, -L]) (planeDir 1) :=
        congrArg (fun L : PlaneCoord →L[ℝ] T.E => L (planeDir 1)) hsp1
      change η_st' z (planeDir 1) + (η_opL z (planeDir 1) + η_opR z (planeDir 1)) - η z (planeDir 1) = 0
      rw [hst_eq, hL_eq, hη1_cut_eq, hR_eq.1, add_zero, hsp1', hsp1_eq, sub_self]
    rw [← mkAntiLinear_eq_of_antiLinear _ _ (η_err z) hanti, hdir1, mkAntiLinear_zero]
  have hext_lo : ∀ᵐ z ∂volume.restrict {z : PlaneCoord | z 1 < -(L / 2 - 1)}, η_err z = 0 := by
    have hO_lo : IsOpen {z : PlaneCoord | z 1 < -(L / 2 - 1)} :=
      isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const
    have hsub : {z : PlaneCoord | z 1 < -(L / 2 - 1)} ⊆ {z : PlaneCoord | z 1 < (-1 : ℝ)} :=
      fun z hz => by change z 1 < (-1 : ℝ); linarith [show z 1 < -(L / 2 - 1) from hz]
    have hR_lo := ae_restrict_of_ae_restrict_of_subset hsub hcommR_lo
    filter_upwards [hR_lo, hcommL_lo,
      ae_restrict_of_ae hη_st_ae, ae_restrict_of_ae hsplit2_sh, ae_restrict_of_ae hanti_err,
      ae_restrict_mem hO_lo.measurableSet] with z hR_eq hL_eq hst hsp2 hanti hz
    have hz_lt : z 1 < -(L / 2 - 1) := hz
    have ha2_one : a₂ (z 1) = 1 := floerCut_one_of_two_le (by linarith)
    have hda2_zero : deriv a₂ (z 1) = 0 := by
      have hev : a₂ =ᶠ[𝓝 (z 1)] fun _ => (1 : ℝ) := by
        filter_upwards [Iio_mem_nhds (show z 1 < L / 2 - 2 by linarith)] with s hs
        have hs' : s < L / 2 - 2 := mem_Iio.1 hs
        exact floerCut_one_of_two_le (by linarith)
      rw [hev.deriv_eq, deriv_const]
    have hη2_cut_eq : η₂_cut z (planeDir 1) = η₂_op (z + !₂[0, L]) (planeDir 1) := by
      simp [η₂_cut, axisCutoffForm, ha2_one, hda2_zero]; rfl
    have hcut_pos : floerCut (z 1) = 0 := floerCut_zero_of_le_one (by linarith)
    have hcut_neg : floerCut (-(z 1)) = 1 := floerCut_one_of_two_le (by linarith)
    have hsh_eq : d.shift = !₂[0, -L] := hd.1
    have hsub_sh : z - d.shift = z + !₂[0, L] := by
      rw [hsh_eq]; ext i; fin_cases i <;> simp
    have hst_eq : η_st' z (planeDir 1) = η₂_st (z + !₂[0, L]) (planeDir 1) := by
      change η_st z (planeDir 1) = _
      rw [hst, hsub_sh, hcut_pos, hcut_neg]; simp; rfl
    have hsp2_eq : split₂Rep d A L η (z + !₂[0, L]) (planeDir 1) = η z (planeDir 1) := by
      have h1 : (z + !₂[0, L] + !₂[0, -L]) = z := by ext i; fin_cases i <;> simp
      have hstep : floerStep (z 1) = 0 := floerStep_zero_of_le_neg_one (by linarith)
      simp only [split₂Rep, mkAntiLinear_dir1, split₂Dir1, h1, show z 1 ≤ (-1 : ℝ) by linarith,
        ↓reduceIte, hstep, sub_zero, one_smul]
    have hdir1 : η_err z (planeDir 1) = 0 := by
      have hsp2' : η₂_st (z + !₂[0, L]) (planeDir 1) + η₂_op (z + !₂[0, L]) (planeDir 1) =
          split₂Rep d A L η (z + !₂[0, L]) (planeDir 1) :=
        congrArg (fun L : PlaneCoord →L[ℝ] T.E => L (planeDir 1)) hsp2
      change η_st' z (planeDir 1) + (η_opL z (planeDir 1) + η_opR z (planeDir 1)) - η z (planeDir 1) = 0
      rw [hst_eq, hR_eq, hη2_cut_eq, hL_eq.1, zero_add, hsp2', hsp2_eq, sub_self]
    rw [← mkAntiLinear_eq_of_antiLinear _ _ (η_err z) hanti, hdir1, mkAntiLinear_zero]
  have hext_zero : ∀ᵐ z ∂volume.restrict {z : PlaneCoord | L / 2 - 1 < |z 1|}, η_err z = 0 := by
    have hunion : {z : PlaneCoord | L / 2 - 1 < |z 1|} =
        {z : PlaneCoord | L / 2 - 1 < z 1} ∪ {z : PlaneCoord | z 1 < -(L / 2 - 1)} := by
      ext z; simp only [mem_setOf_eq, mem_union, lt_abs]
      constructor <;> rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
      · exact Or.inl h
      · exact Or.inr (by linarith)
    rw [hunion, ae_restrict_union_iff]
    exact ⟨hext_hi, hext_lo⟩
  -- `dlog` identities on `|z 1| < L / 2`
  have hdlog_secL : ∀ z : PlaneCoord, |z 1| < L / 2 →
      dlog A (z 0 : FloerTime) (d.glued.stage.map.outward true z)
        (glueSecLeft d A L ξ₁ z) =
      floerCut (z 1 + L / 2) •
        dlog A (z 0 : FloerTime)
          (m₁.stage.map.outward true (z + !₂[0, -L])) (ξ₁ (z + !₂[0, -L])) := by
    intro z hz
    have habs : |z 1| ≤ L / 2 + 2 := by linarith
    unfold glueSecLeft dlog
    rw [_root_.map_smul]
    congr 1
    split_ifs with h1
    · have hpt : d.glued.stage.map.outward true z = m₁.stage.map.outward true (z + !₂[0, -L]) := by
        change d.glued.stage.map.u ((z 0 : FloerTime), z 1) =
          m₁.stage.map.u (((z + !₂[0, -L]) 0 : FloerTime), (z + !₂[0, -L]) 1)
        have h0 : (z + !₂[0, -L]) 0 = z 0 := by simp
        have h1' : (z + !₂[0, -L]) 1 = z 1 - L := by simp; ring
        rw [h0, h1']; exact hd.2.2.2.2.2.1 (z 0 : FloerTime) (z 1) h1
      exact mfderiv_log_congr A rfl hpt HEq.rfl
    · exact mfderiv_log_tubeTransport A (z 0 : FloerTime) _ (htube.uL_in z habs).1 _
    · exfalso; linarith [(abs_lt.1 hz).1, (abs_lt.1 hz).2]
  have hdlog_cutL : ∀ z : PlaneCoord, |z 1| < L / 2 →
      dlog A (z 0 : FloerTime)
        ((shiftInput m₁.stage.includeData.1.raw (-L)).liftMap z)
        (floerCut (z 1 + L / 2) • ξ₁ (z + !₂[0, -L])) =
      floerCut (z 1 + L / 2) •
        dlog A (z 0 : FloerTime)
          (m₁.stage.map.outward true (z + !₂[0, -L])) (ξ₁ (z + !₂[0, -L])) := by
    intro z _
    unfold dlog
    rw [_root_.map_smul]
    congr 1
    exact mfderiv_log_congr A rfl (shiftInput_liftMap m₁.stage.includeData.1.raw (-L) z) HEq.rfl
  have hdlog_secR : ∀ z : PlaneCoord, |z 1| < L / 2 →
      dlog A (z 0 : FloerTime) (d.glued.stage.map.outward true z)
        (glueSecRight d A L ξ₂ z) =
      floerCut (-(z 1) + L / 2) •
        dlog A (z 0 : FloerTime)
          (m₂.stage.map.outward true (z + !₂[0, L])) (ξ₂ (z + !₂[0, L])) := by
    intro z hz
    have habs : |z 1| ≤ L / 2 + 2 := by linarith
    unfold glueSecRight dlog
    rw [_root_.map_smul]
    congr 1
    split_ifs with h1
    · have hpt : d.glued.stage.map.outward true z = m₂.stage.map.outward true (z + !₂[0, L]) := by
        change d.glued.stage.map.u ((z 0 : FloerTime), z 1) =
          m₂.stage.map.u (((z + !₂[0, L]) 0 : FloerTime), (z + !₂[0, L]) 1)
        have h0 : (z + !₂[0, L]) 0 = z 0 := by simp
        have h1' : (z + !₂[0, L]) 1 = z 1 + L := by simp
        rw [h0, h1']; exact hd.2.2.2.2.2.2.1 (z 0 : FloerTime) (z 1) h1
      exact mfderiv_log_congr A rfl hpt HEq.rfl
    · exact mfderiv_log_tubeTransport A (z 0 : FloerTime) _ (htube.uL_in z habs).1 _
    · exfalso; linarith [(abs_lt.1 hz).1, (abs_lt.1 hz).2]
  have hdlog_cutR : ∀ z : PlaneCoord, |z 1| < L / 2 →
      dlog A (z 0 : FloerTime)
        ((shiftInput m₂.stage.includeData.1.raw L).liftMap z)
        (floerCut (-(z 1) + L / 2) • ξ₂ (z + !₂[0, L])) =
      floerCut (-(z 1) + L / 2) •
        dlog A (z 0 : FloerTime)
          (m₂.stage.map.outward true (z + !₂[0, L])) (ξ₂ (z + !₂[0, L])) := by
    intro z _
    unfold dlog
    rw [_root_.map_smul]
    congr 1
    exact mfderiv_log_congr A rfl (shiftInput_liftMap m₂.stage.includeData.1.raw L z) HEq.rfl
  -- Interior decomposition on `{|z 1| < L / 2}`
  have hinterior : ∀ᵐ z ∂volume.restrict {z : PlaneCoord | |z 1| < L / 2},
      dlog A (z 0 : FloerTime) (d.glued.stage.map.outward true z)
        (η_err z (planeDir 1)) =
      (dlog A (z 0 : FloerTime) (d.glued.stage.map.outward true z)
          (η_opL z (planeDir 1)) -
        dlog A (z 0 : FloerTime)
          ((shiftInput m₁.stage.includeData.1.raw (-L)).liftMap z) (η₁_cut z (planeDir 1))) +
      ((1 / 2 : ℝ) * deriv floerCut (z 1 + L / 2)) •
        dlog A (z 0 : FloerTime)
          (m₁.stage.map.outward true (z + !₂[0, -L])) (ξ₁ (z + !₂[0, -L])) +
      (dlog A (z 0 : FloerTime) (d.glued.stage.map.outward true z)
          (η_opR z (planeDir 1)) -
        dlog A (z 0 : FloerTime)
          ((shiftInput m₂.stage.includeData.1.raw L).liftMap z) (η₂_cut z (planeDir 1))) +
      (-(1 / 2 : ℝ) * deriv floerCut (-(z 1) + L / 2)) •
        dlog A (z 0 : FloerTime)
          (m₂.stage.map.outward true (z + !₂[0, L])) (ξ₂ (z + !₂[0, L])) := by
    have hO_mid : IsOpen {z : PlaneCoord | |z 1| < L / 2} :=
      isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.abs continuous_const
    filter_upwards [ae_restrict_of_ae hη_st_ae, ae_restrict_of_ae hsplit1_sh,
      ae_restrict_of_ae hsplit2_sh, ae_restrict_mem hO_mid.measurableSet] with z hst hsp1 hsp2 hz
    have habs : |z 1| ≤ L / 2 + 2 := by linarith [show |z 1| < L / 2 from hz]
    have hlt := abs_lt.1 (show |z 1| < L / 2 from hz)
    -- Stabilizations vanish on `|z 1| < L / 2`
    have hst1_0 : η₁_st (z + !₂[0, -L]) = 0 := by
      refine hη₁_st_supp _ ?_
      have h1 : (z + !₂[0, -L]) 1 = z 1 - L := by simp; ring
      rw [h1, abs_of_neg (by linarith)]; linarith
    have hst2_0 : η₂_st (z + !₂[0, L]) = 0 := by
      refine hη₂_st_supp _ ?_
      have h1 : (z + !₂[0, L]) 1 = z 1 + L := by simp
      rw [h1, abs_of_pos (by linarith)]; linarith
    have hst_0 : η_st z = 0 := by
      have hsh_eq : d.shift = !₂[0, -L] := hd.1
      have hsub_sh : z - d.shift = z + !₂[0, L] := by rw [hsh_eq]; ext i; fin_cases i <;> simp
      rw [hst, hsub_sh, hsh_eq, hst1_0, hst2_0]; simp
    -- `η₁_op (z - L) = split₁Rep η (z - L)` and `η₂_op (z + L) = split₂Rep η (z + L)`
    have hop1 : η₁_op (z + !₂[0, -L]) (planeDir 1) = split₁Rep d A L η (z + !₂[0, -L]) (planeDir 1) := by
      have h := congrArg (fun L : PlaneCoord →L[ℝ] T.E => L (planeDir 1)) hsp1
      simpa [hst1_0] using h
    have hop2 : η₂_op (z + !₂[0, L]) (planeDir 1) = split₂Rep d A L η (z + !₂[0, L]) (planeDir 1) := by
      have h := congrArg (fun L : PlaneCoord →L[ℝ] T.E => L (planeDir 1)) hsp2
      simpa [hst2_0] using h
    -- `Dlog (split₁Rep η (z - L) ∂_s) = floerStep (z 1) • Dlog (η z ∂_s)`
    have hDsp1 : dlog A (z 0 : FloerTime)
        (m₁.stage.map.outward true (z + !₂[0, -L])) (split₁Rep d A L η (z + !₂[0, -L]) (planeDir 1)) =
        floerStep (z 1) •
          dlog A (z 0 : FloerTime)
            (d.glued.stage.map.outward true z) (η z (planeDir 1)) := by
      have h1 : (z + !₂[0, -L] + !₂[0, L]) = z := by ext i; fin_cases i <;> simp
      have h0 : ((z + !₂[0, -L]) 0 : FloerTime) = (z 0 : FloerTime) := by simp
      unfold dlog
      simp only [split₁Rep, mkAntiLinear_dir1, split₁Dir1, h1, h0, _root_.map_smul]
      congr 1
      split_ifs with hge
      · have hpt : m₁.stage.map.outward true (z + !₂[0, -L]) = d.glued.stage.map.outward true z := by
          change m₁.stage.map.u (((z + !₂[0, -L]) 0 : FloerTime), (z + !₂[0, -L]) 1) =
            d.glued.stage.map.u ((z 0 : FloerTime), z 1)
          have h0' : (z + !₂[0, -L]) 0 = z 0 := by simp
          have h1' : (z + !₂[0, -L]) 1 = z 1 - L := by simp; ring
          rw [h0', h1', hd.2.2.2.2.2.1 (z 0 : FloerTime) (z 1) hge]
        exact mfderiv_log_congr A rfl hpt HEq.rfl
      · have hin : m₁.stage.map.outward true (z + !₂[0, -L]) ∈ A.image (z 0 : FloerTime) := by
          have h0' : (z + !₂[0, -L]) 0 = z 0 := by simp
          have h1' : (z + !₂[0, -L]) 1 = z 1 - L := by simp; ring
          change m₁.stage.map.u (((z + !₂[0, -L]) 0 : FloerTime), (z + !₂[0, -L]) 1) ∈ _
          rw [h0', h1']; exact (htube.u1_in z habs).1
        rw [h1]
        exact mfderiv_log_tubeTransport A (z 0 : FloerTime) _ hin _
    -- `Dlog (split₂Rep η (z + L) ∂_s) = (1 - floerStep (z 1)) • Dlog (η z ∂_s)`
    have hDsp2 : dlog A (z 0 : FloerTime)
        (m₂.stage.map.outward true (z + !₂[0, L])) (split₂Rep d A L η (z + !₂[0, L]) (planeDir 1)) =
        (1 - floerStep (z 1)) •
          dlog A (z 0 : FloerTime)
            (d.glued.stage.map.outward true z) (η z (planeDir 1)) := by
      have h1 : (z + !₂[0, L] + !₂[0, -L]) = z := by ext i; fin_cases i <;> simp
      have h0 : ((z + !₂[0, L]) 0 : FloerTime) = (z 0 : FloerTime) := by simp
      unfold dlog
      simp only [split₂Rep, mkAntiLinear_dir1, split₂Dir1, h1, h0, _root_.map_smul]
      congr 1
      split_ifs with hle
      · have hpt : m₂.stage.map.outward true (z + !₂[0, L]) = d.glued.stage.map.outward true z := by
          change m₂.stage.map.u (((z + !₂[0, L]) 0 : FloerTime), (z + !₂[0, L]) 1) =
            d.glued.stage.map.u ((z 0 : FloerTime), z 1)
          have h0' : (z + !₂[0, L]) 0 = z 0 := by simp
          have h1' : (z + !₂[0, L]) 1 = z 1 + L := by simp
          rw [h0', h1', hd.2.2.2.2.2.2.1 (z 0 : FloerTime) (z 1) hle]
        exact mfderiv_log_congr A rfl hpt HEq.rfl
      · have hin : m₂.stage.map.outward true (z + !₂[0, L]) ∈ A.image (z 0 : FloerTime) := by
          have h0' : (z + !₂[0, L]) 0 = z 0 := by simp
          have h1' : (z + !₂[0, L]) 1 = z 1 + L := by simp
          change m₂.stage.map.u (((z + !₂[0, L]) 0 : FloerTime), (z + !₂[0, L]) 1) ∈ _
          rw [h0', h1']; exact (htube.u2_in z habs).1
        rw [h1]
        exact mfderiv_log_tubeTransport A (z 0 : FloerTime) _ hin _
    -- `a₁(z 1) * floerStep(z 1) = floerStep(z 1)` and `a₂(z 1) * (1 - floerStep(z 1)) = 1 - floerStep(z 1)`
    have ha1_step : a₁ (z 1) * floerStep (z 1) = floerStep (z 1) := by
      by_cases h1 : z 1 ≤ -1
      · rw [floerStep_zero_of_le_neg_one h1, mul_zero]
      · push_neg at h1
        rw [show a₁ (z 1) = 1 from floerCut_one_of_two_le (by linarith), one_mul]
    have ha2_step : a₂ (z 1) * (1 - floerStep (z 1)) = 1 - floerStep (z 1) := by
      by_cases h1 : 1 ≤ z 1
      · rw [floerStep_one_of_one_le h1, sub_self, mul_zero]
      · push_neg at h1
        rw [show a₂ (z 1) = 1 from floerCut_one_of_two_le (by linarith), one_mul]
    -- Expand `Dlog (η₁_cut ∂_s)` and `Dlog (η₂_cut ∂_s)`
    have hDcut1 : dlog A (z 0 : FloerTime)
        ((shiftInput m₁.stage.includeData.1.raw (-L)).liftMap z) (η₁_cut z (planeDir 1)) =
        floerStep (z 1) •
          dlog A (z 0 : FloerTime)
            (d.glued.stage.map.outward true z) (η z (planeDir 1)) +
        ((1 / 2 : ℝ) * deriv floerCut (z 1 + L / 2)) •
          dlog A (z 0 : FloerTime)
            (m₁.stage.map.outward true (z + !₂[0, -L])) (ξ₁ (z + !₂[0, -L])) := by
      have hsh1 := shiftInput_liftMap m₁.stage.includeData.1.raw (-L) z
      unfold dlog
      rw [mfderiv_log_congr A rfl hsh1 HEq.rfl]
      simp only [η₁_cut, axisCutoffForm, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, mkAntiLinear_dir1, map_add, _root_.map_smul,
        hda₁]
      change dlog A (z 0 : FloerTime) (m₁.stage.map.outward true (z + !₂[0, -L]))
          (a₁ (z 1) • (η₁_op (z + !₂[0, -L]) (planeDir 1))) +
        ((1 / 2 : ℝ) * deriv floerCut (z 1 + L / 2)) •
          dlog A (z 0 : FloerTime) (m₁.stage.map.outward true (z + !₂[0, -L]))
            (ξ₁ (z + !₂[0, -L])) = _
      have hsm1 : dlog A (z 0 : FloerTime) (m₁.stage.map.outward true (z + !₂[0, -L]))
          (a₁ (z 1) • (η₁_op (z + !₂[0, -L]) (planeDir 1))) =
          a₁ (z 1) • dlog A (z 0 : FloerTime) (m₁.stage.map.outward true (z + !₂[0, -L]))
            (η₁_op (z + !₂[0, -L]) (planeDir 1)) := _root_.map_smul _ _ _
      rw [hsm1, hop1, hDsp1, smul_smul, ha1_step]
    have hDcut2 : dlog A (z 0 : FloerTime)
        ((shiftInput m₂.stage.includeData.1.raw L).liftMap z) (η₂_cut z (planeDir 1)) =
        (1 - floerStep (z 1)) •
          dlog A (z 0 : FloerTime)
            (d.glued.stage.map.outward true z) (η z (planeDir 1)) +
        (-(1 / 2 : ℝ) * deriv floerCut (-(z 1) + L / 2)) •
          dlog A (z 0 : FloerTime)
            (m₂.stage.map.outward true (z + !₂[0, L])) (ξ₂ (z + !₂[0, L])) := by
      have hsh2 := shiftInput_liftMap m₂.stage.includeData.1.raw L z
      unfold dlog
      rw [mfderiv_log_congr A rfl hsh2 HEq.rfl]
      simp only [η₂_cut, axisCutoffForm, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, mkAntiLinear_dir1, map_add, _root_.map_smul,
        hda₂]
      change dlog A (z 0 : FloerTime) (m₂.stage.map.outward true (z + !₂[0, L]))
          (a₂ (z 1) • (η₂_op (z + !₂[0, L]) (planeDir 1))) +
        ((1 / 2 : ℝ) * -deriv floerCut (-(z 1) + L / 2)) •
          dlog A (z 0 : FloerTime) (m₂.stage.map.outward true (z + !₂[0, L]))
            (ξ₂ (z + !₂[0, L])) = _
      have hsm2 : dlog A (z 0 : FloerTime) (m₂.stage.map.outward true (z + !₂[0, L]))
          (a₂ (z 1) • (η₂_op (z + !₂[0, L]) (planeDir 1))) =
          a₂ (z 1) • dlog A (z 0 : FloerTime) (m₂.stage.map.outward true (z + !₂[0, L]))
            (η₂_op (z + !₂[0, L]) (planeDir 1)) := _root_.map_smul _ _ _
      rw [hsm2, hop2, hDsp2, smul_smul, ha2_step]
      congr 2; ring
    -- Combine into `Dlog (η_err ∂_s)`
    have hDerr : dlog A (z 0 : FloerTime)
        (d.glued.stage.map.outward true z) (η_err z (planeDir 1)) =
        dlog A (z 0 : FloerTime)
          (d.glued.stage.map.outward true z) (η_opL z (planeDir 1)) +
        dlog A (z 0 : FloerTime)
          (d.glued.stage.map.outward true z) (η_opR z (planeDir 1)) -
        dlog A (z 0 : FloerTime)
          (d.glued.stage.map.outward true z) (η z (planeDir 1)) := by
      unfold dlog
      simp only [η_err, η_st', hst_0, zero_add, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.add_apply, map_sub, map_add]
    rw [hDerr, hDcut1, hDcut2]
    have hsum1 : floerStep (z 1) •
        dlog A (z 0 : FloerTime)
          (d.glued.stage.map.outward true z) (η z (planeDir 1)) +
      (1 - floerStep (z 1)) •
        dlog A (z 0 : FloerTime)
          (d.glued.stage.map.outward true z) (η z (planeDir 1)) =
      dlog A (z 0 : FloerTime)
        (d.glued.stage.map.outward true z) (η z (planeDir 1)) := by
      rw [← add_smul, add_sub_cancel, one_smul]
    conv_lhs => rw [← hsum1]
    abel
  exact ⟨⟨ξ₁, ξ₂, η_err, η_opL, η_opR, η₁_cut, η₂_cut, hξ₁, hξ₂, hη_err_rel,
    hw_opL, hw_opR, hw_cut1, hw_cut2, hext_zero, hcommL_hi, hcommL_lo, hcommR_lo, hcommR_hi,
    hdlog_secL, hdlog_cutL, hdlog_secR, hdlog_cutR, hinterior⟩⟩

end DefectDecomp

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvDefect

end
