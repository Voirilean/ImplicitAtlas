import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders.FieldReg
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders.PairCompact

/-!
# Weighted Sobolev Data for Anchored Source Fields on Cylinders

Proves `neckField_data`: for every `x : S.X p`, the anchored neck field
`ξ_x := g.neckField p (S.fld p x) j b`:
1. Is `ContDiffAt ℝ (g.D.k - 2)` at every `y` with `valid (p.1 j) (y 1)`.
2. Is strictly `1`-periodic on `r.strip`.
3. Satisfies `‖ξ_x y‖ ≤ 2 * C_sob * ‖x‖` and `‖∂_d ξ_x y‖ ≤ C_sob * ‖x‖` on `{valid}`.
4. Satisfies `GoodReg (k - 1)` for `ξ_x · i` and `GoodDecay (k - 1)` for `∂_d (ξ_x · i)`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Assemble
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Branches
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders

set_option maxHeartbeats 2500000

private lemma hasWeightedNormSq_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ} {δ cSq v : ℝ} {dist : Ω → ℝ} {jets : Ω → ℕ → ℝ}
    (hc : 0 ≤ cSq) (hW : HasWeightedNormSq μ k δ dist cSq jets v) : 0 ≤ v := by
  rw [hW.2]
  exact add_nonneg hc (integral_nonneg fun _ =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_nonneg _))

/-- Complete regularity and weighted Sobolev algebra data for `g.neckField p (S.fld p x) j b`. -/
theorem neckField_data {I : Context} {g : G I} {S : FiberSpaces g}
    (hg : g.Good) {p : g.D.P} (_hp : p ∈ g.D.Ω)
    (hCh : ∀ a, ∀ z ∈ buffer g p a, ∃ c, Changes g p a c z)
    (hSp : S.SpacesAt p) {C_sob : ℝ} (hC_sob : 0 < C_sob)
    (hSob : ∀ ξ : S.X p,
      ∀ j, let a := p.1 j
           let f := g.neckField p (S.fld p ξ) j
           let kind := if a = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length a)
           ∃ c, kind.IsConstant (f true) c ∧ ‖c‖ ≤ C_sob * ‖ξ‖ ∧
             ∀ b (y : PlaneCoord), valid a (y 1) → ∀ l : ℕ, l + 2 ≤ g.D.k →
               ‖iteratedFDeriv ℝ l (fun z => f b z - c) y‖ ≤
                 C_sob * Real.exp (-g.D.δ * kind.region.distance y) * ‖ξ‖)
    (j : Fin g.D.N) (b : Bool) (hb : p.1 j = 0 ∨ b = true) :
    let kind := if p.1 j = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length (p.1 j))
    let r := kind.region
    ∀ x : S.X p,
      (∀ y : PlaneCoord, valid (p.1 j) (y 1) →
        ContDiffAt ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞) (g.neckField p (S.fld p x) j b) y) ∧
      (∀ y ∈ r.strip,
        g.neckField p (S.fld p x) j b (y + planeDir 0) = g.neckField p (S.fld p x) j b y) ∧
      (∀ y : PlaneCoord, valid (p.1 j) (y 1) →
        ‖g.neckField p (S.fld p x) j b y‖ ≤ 2 * C_sob * ‖x‖ ∧
        ∀ d : Fin 2, ‖fderiv ℝ (g.neckField p (S.fld p x) j b) y (planeDir d)‖ ≤ C_sob * ‖x‖) ∧
      (∀ i : Component I, GoodReg r g.D.k g.D.δ (g.D.k - 1)
        (fun y => g.neckField p (S.fld p x) j b y i) (2 * C_sob * ‖x‖) ‖x‖) ∧
      (∀ (i : Component I) (d : Fin 2), GoodDecay r g.D.k g.D.δ (g.D.k - 1)
        (fun y => fderiv ℝ (fun z => g.neckField p (S.fld p x) j b z i) y (planeDir d))
        (C_sob * ‖x‖) ‖x‖) := by
  intro kind r x
  have hk : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hδ : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  set ξ_x : PlaneCoord → I.R := g.neckField p (S.fld p x) j b
  let projC : Component I → (I.R →L[ℝ] ℝ) := fun i =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Component I => ℝ) i
  -- 1. `ContDiffAt ℝ (g.D.k - 2)` on all of `{y | valid (p.1 j) (y 1)}`
  have hcd_valid : ∀ y : PlaneCoord, valid (p.1 j) (y 1) →
      ContDiffAt ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞) ξ_x y := by
    intro y hy
    obtain ⟨c, W, V, Φ, Ψ, M, hyW, hV, htr, hM, _, hG⟩ := hCh (.inr (j, b)) y hy
    have hc_at : ContDiffAt ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞) (srcPatch g p (S.fld p x) c) (Φ y) :=
      srcPatch_contDiffAt hg hSp x c (hV (htr.2.2.1 hyW))
    have hΦ_at : ContDiffAt ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞) Φ y :=
      (contDiffOn_infty.mp htr.2.2.2.2.2.2.1 (g.D.k - 2)).contDiffAt (htr.1.mem_nhds hyW)
    have hcomp : ContDiffAt ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞)
        (fun z => srcPatch g p (S.fld p x) c (Φ z)) y := hc_at.comp y hΦ_at
    have hmul : ContDiffAt ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞)
        (fun z => (M z).mulVec (srcPatch g p (S.fld p x) c (Φ z))) y := by
      refine contDiffAt_pi.mpr fun r' => ?_
      change ContDiffAt ℝ _ (fun z => ∑ l', M z r' l' * srcPatch g p (S.fld p x) c (Φ z) l') y
      refine ContDiffAt.sum fun l' _ => ?_
      have hM' : ContDiffAt ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞) (fun z => M z r' l') y :=
        (contDiffOn_infty.mp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Component I => ℝ) l').contDiff.comp_contDiffOn
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Component I => Component I → ℝ) r').contDiff.comp_contDiffOn hM))
          (g.D.k - 2)).contDiffAt (htr.1.mem_nhds hyW)
      have hcomp' : ContDiffAt ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞)
          (fun z => srcPatch g p (S.fld p x) c (Φ z) l') y :=
        (projC l').contDiff.contDiffAt.comp y hcomp
      exact hM'.mul hcomp'
    have heq : EqOn ξ_x (fun z => (M z).mulVec (srcPatch g p (S.fld p x) c (Φ z))) W := by
      intro z hz
      have hgz := hG z hz
      have hnu : (g.D.norm p).ν (lift g p (.inr (j, b)) z) = (g.D.norm p).ν (lift g p c (Φ z)) :=
        congrArg (g.D.norm p).ν hgz.1
      change frame g p (.inr (j, b)) z (S.fld p x ((g.D.norm p).ν (lift g p (.inr (j, b)) z))) = _
      rw [hnu, hgz.2.1]
      cases c <;> rfl
    exact hmul.congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨W, htr.1.mem_nhds hyW, heq⟩)
  -- Extract `HasPieceNormSq` and `s_piece ≤ ‖x‖^2` from `S.SpacesAt p`
  have hpiece : ∃ (c_m : I.R) (s_piece : ℝ),
      ContinuousOn ξ_x {y | valid (p.1 j) (y 1)} ∧ IsPeriodicIn r ξ_x ∧
      HasPieceNormSq r 0 g.D.k g.D.δ c_m ξ_x s_piece ∧ s_piece ≤ ‖x‖ ^ 2 := by
    obtain ⟨_, a_arr, b_arr, hcore, hneck, hsum⟩ := hSp.2.2.1 x
    have ha_nn : ∀ i, 0 ≤ a_arr i := fun i => by
      obtain ⟨_, _, _, hW⟩ := hcore i
      exact hasWeightedNormSq_nonneg le_rfl hW
    have hb_nn : ∀ j', 0 ≤ b_arr j' := fun j' => by
      have hn := hneck j'
      by_cases hj' : p.1 j' = 0
      · simp only [CylSq, if_pos hj'] at hn
        obtain ⟨s1, s2, h1, h2, hbeq⟩ := hn
        obtain ⟨_, _, hW1⟩ := h1.2.2.2
        obtain ⟨_, _, hW2⟩ := h2.2.2.2
        rw [hbeq]
        exact add_nonneg
          (hasWeightedNormSq_nonneg (AN.frameNormSq_nonneg _) hW1)
          (hasWeightedNormSq_nonneg (AN.frameNormSq_nonneg _) hW2)
      · simp only [CylSq, if_neg hj'] at hn
        obtain ⟨_, _, _, _, _, _, hW⟩ := hn
        exact hasWeightedNormSq_nonneg (AN.frameNormSq_nonneg _) hW
    have hbj_le : b_arr j ≤ ‖x‖ ^ 2 := by
      have h1 : 0 ≤ ‖S.coeff p x‖ ^ 2 := sq_nonneg _
      have h2 : 0 ≤ ∑ i, a_arr i := Finset.sum_nonneg fun i _ => ha_nn i
      have h3 : b_arr j ≤ ∑ j', b_arr j' := Finset.single_le_sum (fun j' _ => hb_nn j') (Finset.mem_univ j)
      linarith
    have hnj := hneck j
    by_cases ha : p.1 j = 0
    · simp only [CylSq, if_pos ha] at hnj
      obtain ⟨s1, s2, h1, h2, hbeq⟩ := hnj
      obtain ⟨_, _, hW1⟩ := h1.2.2.2
      obtain ⟨_, _, hW2⟩ := h2.2.2.2
      have hs1_nn : 0 ≤ s1 := hasWeightedNormSq_nonneg (AN.frameNormSq_nonneg _) hW1
      have hs2_nn : 0 ≤ s2 := hasWeightedNormSq_nonneg (AN.frameNormSq_nonneg _) hW2
      have hr_eq : r = PieceKind.bubbleEnd.region := by simp [r, kind, ha]
      rw [hr_eq]
      cases b with
      | true => exact ⟨_, s1, h1.1, h1.2.1, h1.2.2.2, by linarith⟩
      | false => exact ⟨_, s2, h2.1, h2.2.1, h2.2.2.2, by linarith⟩
    · have hb_true : b = true := hb.resolve_left ha
      subst hb_true
      simp only [CylSq, if_neg ha] at hnj
      obtain ⟨c_m, hcont, hper, _, hP⟩ := hnj
      have hr_eq : r = (PieceKind.bubbleNeck (length (p.1 j))).region := by simp [r, kind, ha]
      rw [hr_eq]
      exact ⟨c_m, b_arr j, hcont, hper, hP, hbj_le⟩
  obtain ⟨c_m, s_piece, hcont_cl, hper_ae, ⟨J, hJ, hW⟩, hs_le⟩ := hpiece
  -- 2. Strict periodicity on `r.strip`
  have hstrip_valid : ∀ y ∈ r.strip, valid (p.1 j) (y 1) := by
    intro y hy
    by_cases ha : p.1 j = 0
    · simp only [r, kind, if_pos ha, PieceKind.region, CylinderRegion.strip] at hy
      exact ⟨le_of_lt hy, Or.inl ha⟩
    · simp only [r, kind, if_neg ha, PieceKind.region, CylinderRegion.strip] at hy
      exact ⟨le_of_lt hy.1, Or.inr (le_of_lt hy.2)⟩
  have hcont_strip : ContinuousOn ξ_x r.strip := hcont_cl.mono hstrip_valid
  have hper_strict : ∀ y ∈ r.strip, ξ_x (y + planeDir 0) = ξ_x y := by
    have hsh : ∀ y ∈ r.strip, y + planeDir 0 ∈ r.strip := fun y hy => by
      by_cases ha : p.1 j = 0 <;>
        simpa [r, kind, ha, PieceKind.region, CylinderRegion.strip, planeDir,
          EuclideanSpace.single_apply] using hy
    have hcont_sh : ContinuousOn (fun y => ξ_x (y + planeDir 0)) r.strip :=
      hcont_strip.comp (continuous_id.add continuous_const).continuousOn hsh
    intro y hy; ext i
    exact eqOn_of_ae_eq_continuousOn r.isOpen_strip
      ((continuous_apply i).comp_continuousOn hcont_sh)
      ((continuous_apply i).comp_continuousOn hcont_strip)
      (hper_ae.mono fun _ hz => congrFun hz i) hy
  -- 3. Pointwise bounds from `hSob`
  obtain ⟨c_s, _, hc_s_bd, hsob_bd⟩ := hSob x j
  have hdist_nn : ∀ y : PlaneCoord, valid (p.1 j) (y 1) → 0 ≤ r.distance y := by
    intro y hy
    by_cases ha : p.1 j = 0
    · simp only [r, kind, if_pos ha, PieceKind.region, CylinderRegion.distance]
      linarith [hy.1]
    · simp only [r, kind, if_neg ha, PieceKind.region, CylinderRegion.distance, le_min_iff]
      exact ⟨by linarith [hy.1], by linarith [hy.2.resolve_left ha]⟩
  have hexp_le1 : ∀ y : PlaneCoord, valid (p.1 j) (y 1) →
      Real.exp (-g.D.δ * r.distance y) ≤ 1 := fun y hy =>
    Real.exp_le_one_iff.mpr (by nlinarith [hdist_nn y hy])
  have hbd_pt : ∀ y : PlaneCoord, valid (p.1 j) (y 1) →
      ‖ξ_x y‖ ≤ 2 * C_sob * ‖x‖ ∧
      ∀ d : Fin 2, ‖fderiv ℝ ξ_x y (planeDir d)‖ ≤ C_sob * ‖x‖ := by
    intro y hy
    have h0 := hsob_bd b y hy 0 (by omega)
    have h0' : ‖ξ_x y - c_s‖ ≤ C_sob * ‖x‖ := by
      rw [norm_iteratedFDeriv_zero] at h0
      calc ‖ξ_x y - c_s‖ ≤ C_sob * Real.exp (-g.D.δ * r.distance y) * ‖x‖ := h0
        _ ≤ C_sob * 1 * ‖x‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hexp_le1 y hy) hC_sob.le) (norm_nonneg x)
        _ = C_sob * ‖x‖ := by ring
    have h1 := hsob_bd b y hy 1 (by omega)
    refine ⟨?_, fun d => ?_⟩
    · calc ‖ξ_x y‖ = ‖(ξ_x y - c_s) + c_s‖ := by rw [sub_add_cancel]
        _ ≤ ‖ξ_x y - c_s‖ + ‖c_s‖ := norm_add_le _ _
        _ ≤ C_sob * ‖x‖ + C_sob * ‖x‖ := add_le_add h0' hc_s_bd
        _ = 2 * C_sob * ‖x‖ := by ring
    · have hf_eq : fderiv ℝ (fun z => ξ_x z - c_s) y = fderiv ℝ ξ_x y := by
        have hd : DifferentiableAt ℝ ξ_x y :=
          (hcd_valid y hy).differentiableAt (by norm_cast; omega)
        simpa using (hd.hasFDerivAt.sub (hasFDerivAt_const c_s y)).fderiv
      have hit_eq : fderiv ℝ ξ_x y (planeDir d) =
          iteratedFDeriv ℝ 1 (fun z => ξ_x z - c_s) y (fun _ => planeDir d) := by
        rw [iteratedFDeriv_one_apply, hf_eq]
      rw [hit_eq]
      have hnorm_op := ContinuousMultilinearMap.le_opNorm
        (iteratedFDeriv ℝ 1 (fun z => ξ_x z - c_s) y) (fun _ : Fin 1 => planeDir d)
      have hprod : ∏ _i : Fin 1, ‖planeDir d‖ = 1 := by
        simp [planeDir, EuclideanSpace.norm_single]
      rw [hprod, mul_one] at hnorm_op
      calc ‖iteratedFDeriv ℝ 1 (fun z => ξ_x z - c_s) y (fun _ => planeDir d)‖
          ≤ ‖iteratedFDeriv ℝ 1 (fun z => ξ_x z - c_s) y‖ := hnorm_op
        _ ≤ C_sob * Real.exp (-g.D.δ * r.distance y) * ‖x‖ := h1
        _ ≤ C_sob * 1 * ‖x‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hexp_le1 y hy) hC_sob.le) (norm_nonneg x)
        _ = C_sob * ‖x‖ := by ring
  -- 4. `GoodReg` for `ξ_x · i` and `GoodDecay` for `∂_d (ξ_x · i)`
  have hcd_strip : ContDiffOn ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞) ξ_x r.strip := fun y hy =>
    (hcd_valid y (hstrip_valid y hy)).contDiffWithinAt
  have hJ_ae_pw : ∀ (i : Component I) (w : List (Fin 2)), w.length ≤ g.D.k - 2 →
      (fun y => J w y i) =ᵐ[volume.restrict r.strip] partialWord w (fun z => ξ_x z i) := by
    intro i w hw
    have hsm_i : ContDiffOn ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞) (fun z => ξ_x z i) r.strip :=
      (projC i).contDiff.comp_contDiffOn hcd_strip
    have hpw_jet : HasScalarJet r.strip (g.D.k - 2) (fun z => ξ_x z i)
        (fun u => partialWord u (fun z => ξ_x z i)) := by
      refine hasScalarJet_of_step EventuallyEq.rfl fun d u hu => ?_
      have hcd_u := partialWord_contDiffOn_nat r.isOpen_strip hsm_i u (by omega)
      have h1le : (1 : WithTop ℕ∞) ≤ (((g.D.k - 2) - u.length : ℕ) : WithTop ℕ∞) := by
        have : 1 ≤ (g.D.k - 2) - u.length := by omega
        exact_mod_cast this
      exact chartWeakDeriv_of_contDiffOn r.isOpen_strip (hcd_u.of_le h1le) d
    have hJ_i : HasScalarJet r.strip (g.D.k - 2) (fun z => ξ_x z i) (fun u y => J u y i) := by
      intro u hu
      have hcov := hJ u (by omega)
      clear hpw_jet
      induction u with
      | nil => exact hcov.mono fun y hy => funext fun _ => congrFun hy i
      | cons d u' ih =>
        have hu' : u'.length + 1 ≤ g.D.k - 2 := by simpa only [List.length_cons] using hu
        refine ⟨fun y _ => J u' y i, ih (by omega) (hJ u' (by omega)), ?_⟩
        rw [chartWeakCovDeriv_zero_iff]
        intro _
        exact hasCovJet_step r.isOpen_strip hJ (d := d) (w := u') (by omega) i
    have huniq := chartWeakCovWord_zero_unique r.isOpen_strip w (hJ_i w hw) (hpw_jet w hw)
    exact huniq.mono fun y hy => congrFun hy ()
  have hJ_L2 : ∀ (i : Component I) (w : List (Fin 2)), 1 ≤ w.length → w.length ≤ g.D.k →
      WeightedL2 r g.D.δ (fun y => J w y i) ‖x‖ := by
    intro i w hw1 hwk
    have hmeas : AEStronglyMeasurable (fun y => J w y i) (volume.restrict r.period) := by
      haveI : SecondCountableTopology PlaneCoord :=
        (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isInducing.secondCountableTopology
      cases hw : w with
      | nil => simp [hw] at hw1
      | cons d w' =>
        have hstep := hasCovJet_step r.isOpen_strip hJ (d := d) (w := w')
          (by have := hwk; rw [hw] at this; exact this) i
        exact hstep.2.1.aestronglyMeasurable.mono_measure (restrict_period_le_strip r)
    have hpt : ∀ y : PlaneCoord,
        (J w y i) ^ 2 * Real.exp (2 * g.D.δ * r.distance y) ≤
          weightedIntegrand g.D.k g.D.δ r.distance (pieceJets c_m ξ_x J) y := fun y => by
      have hmem : w.length ∈ Finset.range (g.D.k + 1) := Finset.mem_range.mpr (by omega)
      let wf : Fin w.length → Fin 2 := fun l => w[l.1]'l.2
      have hwf : List.ofFn wf = w := by
        apply List.ext_getElem (by simp)
        intro l hl1 hl2; simp [wf]
      have hle1 : (J w y i) ^ 2 ≤ frameNormSq (J w y) := by
        unfold frameNormSq
        exact Finset.single_le_sum (f := fun i' : Component I => (J w y i') ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hle2 : frameNormSq (J w y) ≤ covTensorNormSq J w.length y := by
        unfold covTensorNormSq
        conv_lhs => rw [← hwf]
        exact Finset.single_le_sum (f := fun u : Fin w.length → Fin 2 => frameNormSq (J (List.ofFn u) y))
          (fun _ _ => AN.frameNormSq_nonneg _) (Finset.mem_univ wf)
      have hle3 : covTensorNormSq J w.length y = (pieceJets c_m ξ_x J y w.length) ^ 2 := by
        cases hlen : w.length with
        | zero => omega
        | succ m =>
          simp only [pieceJets]
          exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => AN.frameNormSq_nonneg _)).symm
      have hle4 : (pieceJets c_m ξ_x J y w.length) ^ 2 ≤
          ∑ m ∈ Finset.range (g.D.k + 1), (pieceJets c_m ξ_x J y m) ^ 2 :=
        Finset.single_le_sum (f := fun m : ℕ => (pieceJets c_m ξ_x J y m) ^ 2)
          (fun _ _ => sq_nonneg _) hmem
      unfold weightedIntegrand
      exact mul_le_mul_of_nonneg_right (hle1.trans (hle2.trans (hle3.le.trans hle4)))
        (Real.exp_pos _).le
    have hint : Integrable (fun y => (J w y i) ^ 2 * Real.exp (2 * g.D.δ * r.distance y))
        (volume.restrict r.period) := by
      refine hW.1.mono' ?_ (Eventually.of_forall fun y => ?_)
      · exact (hmeas.pow 2).mul
          (Real.continuous_exp.comp (continuous_const.mul r.continuous_distance)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
        exact hpt y
    refine ⟨norm_nonneg x, hmeas, hint, ?_⟩
    have hconst_nn : 0 ≤ frameNormSq c_m := AN.frameNormSq_nonneg c_m
    calc ∫ y in r.period, (J w y i) ^ 2 * Real.exp (2 * g.D.δ * r.distance y)
        ≤ weightedIntegral (volume.restrict r.period) g.D.k g.D.δ r.distance (pieceJets c_m ξ_x J) :=
          integral_mono hint hW.1 hpt
      _ ≤ s_piece := by linarith [hW.2]
      _ ≤ ‖x‖ ^ 2 := hs_le
  have hpw_sob_bd : ∀ (i : Component I) (w : List (Fin 2)), 1 ≤ w.length → w.length ≤ g.D.k - 2 →
      ∀ y ∈ r.strip, |partialWord w (fun z => ξ_x z i) y| ≤ C_sob * ‖x‖ := by
    intro i w hw1 hwk y hy
    have hcd_sub : ContDiffOn ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞) (fun z => ξ_x z - c_s) r.strip :=
      hcd_strip.sub contDiffOn_const
    have hpw_eq : partialWord w (fun z => ξ_x z i) y =
        partialWord w (fun z => (ξ_x z - c_s) i) y := by
      cases w with
      | nil => simp at hw1
      | cons d w' =>
        have h1 : ∀ u : List (Fin 2), ∀ d' : Fin 2,
            EqOn (partialWord (u ++ [d']) (fun z => ξ_x z i))
              (partialWord (u ++ [d']) (fun z => ξ_x z i - c_s i)) r.strip := by
          intro u d'
          rw [partialWord_append_scalar, partialWord_append_scalar]
          refine partialWord_congr_open r.isOpen_strip (fun z hz => ?_) u
          have hd : DifferentiableAt ℝ (fun z => ξ_x z i) z :=
            (((projC i).contDiff.comp_contDiffOn hcd_strip).contDiffAt
              (r.isOpen_strip.mem_nhds hz)).differentiableAt (by norm_cast; omega)
          simp [partialWord, (hd.hasFDerivAt.sub (hasFDerivAt_const (c_s i) z)).fderiv]
        obtain ⟨u, d', _, heq, _⟩ := splitLast_spec (d :: w') (by simp)
        rw [heq]; exact h1 u d' hy
    rw [hpw_eq]
    have h1 := abs_partialWord_le_iteratedFDeriv r.isOpen_strip hcd_sub hwk hy i
    have h2 := hsob_bd b y (hstrip_valid y hy) w.length (by omega)
    calc |partialWord w (fun z => (ξ_x z - c_s) i) y|
        ≤ ‖iteratedFDeriv ℝ w.length (fun z => ξ_x z - c_s) y‖ := h1
      _ ≤ C_sob * Real.exp (-g.D.δ * r.distance y) * ‖x‖ := h2
      _ ≤ C_sob * 1 * ‖x‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hexp_le1 y (hstrip_valid y hy)) hC_sob.le) (norm_nonneg x)
      _ = C_sob * ‖x‖ := by ring
  refine ⟨hcd_valid, hper_strict, hbd_pt, ?_, ?_⟩
  · intro i
    have hsm_i : ContDiffOn ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞) (fun z => ξ_x z i) r.strip :=
      (projC i).contDiff.comp_contDiffOn hcd_strip
    have hmin_le : min (g.D.k - 1) (g.D.k - 3) ≤ g.D.k - 2 := by omega
    refine ⟨by positivity, norm_nonneg x, hsm_i.of_le (by exact_mod_cast hmin_le), ?_,
      fun w y => J w y i, ?_, fun w hw => hJ_ae_pw i w (hw.trans hmin_le),
      fun w hw1 hwn => hJ_L2 i w hw1 (by omega)⟩
    · intro w hw y hy
      cases w with
      | nil =>
        have h1 : |ξ_x y i| ≤ ‖ξ_x y‖ := by
          rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (ξ_x y) i
        exact h1.trans (hbd_pt y (hstrip_valid y hy)).1
      | cons d w' =>
        have h1 := hpw_sob_bd i (d :: w') (by simp) (hw.trans hmin_le) y hy
        linarith [mul_nonneg hC_sob.le (norm_nonneg x)]
    · refine hasScalarJet_of_step ((hJ [] (Nat.zero_le _)).mono fun y hy => congrFun hy i)
        fun d w hw => hasCovJet_step r.isOpen_strip hJ (d := d) (w := w) (by omega) i
  · intro i d
    have hsm_i : ContDiffOn ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞) (fun z => ξ_x z i) r.strip :=
      (projC i).contDiff.comp_contDiffOn hcd_strip
    have hsm_d : ContDiffOn ℝ ((g.D.k - 3 : ℕ) : WithTop ℕ∞)
        (fun y => fderiv ℝ (fun z => ξ_x z i) y (planeDir d)) r.strip := by
      have h1 := partialWord_contDiffOn_nat r.isOpen_strip hsm_i [d] (by simp; omega)
      have hsub : (g.D.k - 2) - [d].length = g.D.k - 3 := by simp; omega
      simpa [partialWord, hsub] using h1
    have hmin_eq : min (g.D.k - 1) (g.D.k - 3) = g.D.k - 3 := by omega
    have hpw_d : ∀ w : List (Fin 2),
        partialWord w (fun y => fderiv ℝ (fun z => ξ_x z i) y (planeDir d)) =
        partialWord (w ++ [d]) (fun z => ξ_x z i) := fun w =>
      (partialWord_append_scalar (u := w) (v := [d]) (fun z => ξ_x z i)).symm
    refine ⟨⟨by positivity, norm_nonneg x, by rw [hmin_eq]; exact hsm_d, ?_,
      fun w y => J (w ++ [d]) y i, ?_, ?_, ?_⟩, ?_⟩
    · intro w hw y hy
      rw [hpw_d w]
      exact hpw_sob_bd i (w ++ [d]) (by simp) (by simp only [List.length_append, List.length_singleton]; omega) y hy
    · refine hasScalarJet_of_step (hJ_ae_pw i [d] (by simp; omega)).symm fun e w hw =>
        hasCovJet_step r.isOpen_strip hJ (d := e) (w := w ++ [d])
          (by simp only [List.length_append, List.length_singleton]; omega) i
    · intro w hw
      rw [hpw_d w]
      exact hJ_ae_pw i (w ++ [d]) (by simp only [List.length_append, List.length_singleton]; omega)
    · intro w _ hwn
      exact hJ_L2 i (w ++ [d]) (by simp) (by simp only [List.length_append, List.length_singleton]; omega)
    · exact (hJ_L2 i [d] (by simp) (by simp; omega)).congr_ae
        (ae_period_of_ae_strip (hJ_ae_pw i [d] (by simp; omega)))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders
