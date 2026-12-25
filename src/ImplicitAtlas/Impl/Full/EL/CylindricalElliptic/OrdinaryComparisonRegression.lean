import ImplicitAtlas.Specs.Full.EL.WeightedInclusion
import ImplicitAtlas.Impl.Full.EL.WeightedInclusion.Compatibility
import ImplicitAtlas.Impl.Full.EL.CylindricalElliptic.PuncturedCoreRegression

/-!
# Ordinary / weighted comparison regressions: shared punctured core and disc operators

Verification and regression suite for maintenance card `FIX_ELL_CYL_WEIGHTED_INCLUSION`
(Pardon, arXiv:1309.2370v6, (B.5.7)–(B.5.8) pp. 145–146, B.4 pp. 142–143, C.4 p. 174).

## Contents

1. **Shared punctured core (machine regression)**: the vertical maps `incSrcRep`, `incTgtRep`
   are the identity on the core component; the ordinary carriers contain exactly the punctured
   core sections `D.IsPuncturedSobolevSection` of the weighted carriers; the collar
   compatibility and the core weak equation of the included representatives are the ordinary
   ones (`incSrc_collar_iff`, `incTgt_collar_iff`, `IsOrdinaryWeakImage.core`).
2. **Zero-cap exclusion (machine regression)**: `chartWeakDerivWord_zero`,
   `chartSobolevNorm_eq_zero_of_ae_zero`, `endSobolevNorm_zero`,
   `puncturedSobolevNorm_eq_zero_of_ae_zero`: a core expression which vanishes almost everywhere
   on the punctured core has zero norm; consequently (`ordinarySrcNorm_eq_zero_of_capOnly`) an
   ordinary tuple supported in the excised cap with vanishing end tuples has zero norm in both
   models, so the former invisible nonzero class of the old closed-surface carrier no longer
   exists.  The analytical evidence for the second defect (a constant disc source forces a disc
   target coefficient of size `r^{μ-1} ∉ W^{k-1,2}` when the end coefficients only decay at some
   rate `μ ∈ (δ_b, 1)`) is recorded in `notes/FIX_ELL_CYL_WEIGHTED_INCLUSION.tex`; it is not a
   machine-checked statement.
3. **Smooth disc operator (positive machine regression)**: `hasFDerivAt_bubbleParam` computes the
   differential of the holomorphic parameter, and `torusBubbleEnd_hasBubbleDiscOperator` proves
   that the constant Cauchy–Riemann operator `coreDbar = ½(∂₀ + J ∂₁)` of
   `PuncturedCoreRegression.lean` is a smooth elliptic operator on the full disc whose pullback
   along `bubbleParam` is the end operator `cylindricalDbar (2π)⁻¹ J` of the explicit torus bubble
   end, read through `bubbleTargetPull`.
-/

noncomputable section
namespace ImplicitAtlas.Full.EL

open MeasureTheory Filter
open scoped ENNReal Topology ContDiff RealInnerProductSpace

/-! ### 1. Shared punctured core -/

section SharedCore

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The vertical source map is the identity on the core expressions. -/
theorem incSrcRep_core (D : CylindricalEllipticData ι) (δb δm : ℝ) (u : OrdinaryTuple D) :
    (incSrcRep D δb δm u).1 = u.1 := rfl

/-- The vertical target map is the identity on the core expressions. -/
theorem incTgtRep_core (D : CylindricalEllipticData ι) (η : OrdinaryTuple D) :
    (incTgtRep D η).1 = η.1 := rfl

/-- The ordinary source carries the punctured core section, the same as the weighted source. -/
theorem mem_ordinarySrcSections_puncturedCore {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ}
    {u : OrdinaryTuple D} (hu : u ∈ ordinarySrcSections D k δb δm) :
    D.IsPuncturedSobolevSection D.src k 2 u.1 := hu.1

/-- The ordinary target carries the punctured core section, the same as the weighted target. -/
theorem mem_ordinaryTgtSections_puncturedCore {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ}
    {η : OrdinaryTuple D} (hη : η ∈ ordinaryTgtSections D k δb δm) :
    D.IsPuncturedSobolevSection D.tgt (k - 1) 2 η.1 := hη.1

/-- The collar compatibility of the included source representative is the ordinary collar
compatibility with the ordinary expression. -/
theorem incSrc_collar_iff (D : CylindricalEllipticData ι) (δb δm : ℝ) (u : OrdinaryTuple D)
    (e : D.E) :
    (∀ᵐ y ∂(volume.restrict (D.endData e).collar),
        (incSrcRep D δb δm u).1 (D.endData e).chartIdx ((D.endData e).change y) =
          ((D.endData e).srcFrame y).mulVec (srcEndExpr D δb δm (incSrcRep D δb δm u) e y)) ↔
      (∀ᵐ y ∂(volume.restrict (D.endData e).collar),
        u.1 (D.endData e).chartIdx ((D.endData e).change y) =
          ((D.endData e).srcFrame y).mulVec (ordinarySrcExpr D δb δm u e y)) := by
  constructor
  · intro h
    filter_upwards [h] with y hy
    rwa [srcEndExpr_incSrcRep] at hy
  · intro h
    filter_upwards [h] with y hy
    rwa [← srcEndExpr_incSrcRep] at hy

/-- The collar compatibility of the included target representative is literally the ordinary
collar compatibility: both are stated through `(incTgtRep D η).2 e`. -/
theorem incTgt_collar_iff (D : CylindricalEllipticData ι) (η : OrdinaryTuple D) (e : D.E) :
    (∀ᵐ y ∂(volume.restrict (D.endData e).collar),
        (incTgtRep D η).1 (D.endData e).chartIdx ((D.endData e).change y) =
          ((D.endData e).tgtFrame y).mulVec ((incTgtRep D η).2 e y)) ↔
      (∀ᵐ y ∂(volume.restrict (D.endData e).collar),
        η.1 (D.endData e).chartIdx ((D.endData e).change y) =
          ((D.endData e).tgtFrame y).mulVec ((incTgtRep D η).2 e y)) := Iff.rfl

/-- The core weak equations of the ordinary equation are the ordinary core equations on the
punctured chart targets. -/
theorem IsOrdinaryWeakImage.core {D : CylindricalEllipticData ι} {δb δm : ℝ}
    {u η : OrdinaryTuple D} (h : IsOrdinaryWeakImage D δb δm u η) (a : D.A) :
    (D.op a).WeakEquation (D.puncturedTarget a) (u.1 a) (η.1 a) := h.1 a

end SharedCore

/-! ### 2. Zero-cap exclusion -/

section ZeroCap

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Every iterated weak derivative of a function vanishing almost everywhere is zero. -/
theorem chartWeakDerivWord_zero (U : Set PlaneCoord) (w : List PlaneCoord) {f : PlaneCoord → ℝ}
    (h : f =ᵐ[volume.restrict U] 0) : chartWeakDerivWord U w f (fun _ => 0) := by
  have hzero : LocallyIntegrableOn (fun _ : PlaneCoord => (0 : ℝ)) U volume :=
    fun x _ => ⟨U, self_mem_nhdsWithin, (integrable_zero (β := ℝ) (μ := volume.restrict U) : IntegrableOn (fun _ : PlaneCoord => (0 : ℝ)) U volume)⟩
  induction w with
  | nil => exact h
  | cons v w ih =>
    refine ⟨fun _ => 0, ih, hzero, hzero, fun φ _ => ?_⟩
    simp

/-- The zero function vanishing almost everywhere on `U` has zero chart norm (`p ≠ 0, ⊤`). -/
theorem chartSobolevNorm_eq_zero_of_ae_zero (U : Set PlaneCoord) (k : ℕ) (p : ℝ≥0∞)
    (hp : p ≠ 0) (hp' : p ≠ ⊤) {f : PlaneCoord → ℝ} (h : f =ᵐ[volume.restrict U] 0) :
    chartSobolevNorm U k p f = 0 := by
  have hpos : 0 < p.toReal := by
    rw [ENNReal.toReal_pos_iff]
    exact ⟨lt_of_le_of_ne (zero_le _) hp.symm, lt_of_le_of_ne le_top hp'⟩
  have hpos2 : 0 < p.toReal⁻¹ := inv_pos.mpr hpos
  have hmemLp : Memℒp (fun _ : PlaneCoord => (0 : ℝ)) p (volume.restrict U) := by
    refine ⟨measurable_const.aestronglyMeasurable, ?_⟩
    simp [hpos]
  have hjet : HasChartWeakJet U k p f (fun _ _ => 0) := by
    intro ab _
    exact ⟨chartWeakDerivWord_zero U (chartDirectionWord ab) h, hmemLp⟩
  have hle : (⨅ (G : ℕ × ℕ → PlaneCoord → ℝ) (_ : HasChartWeakJet U k p f G),
      chartJetNormPow U k p G) ≤ chartJetNormPow U k p (fun _ _ => 0) :=
    iInf₂_le _ hjet
  have h0 : chartJetNormPow U k p (fun _ _ => 0) = 0 := by
    simp [chartJetNormPow, hpos]
  rw [h0] at hle
  have htop : (⨅ (G : ℕ × ℕ → PlaneCoord → ℝ) (_ : HasChartWeakJet U k p f G),
      chartJetNormPow U k p G) = 0 := le_antisymm hle (zero_le _)
  rw [chartSobolevNorm, chartSobolevENorm, chartSobolevNormPow, htop]
  simp [hpos2]

/-- The zero function has zero end norm. -/
theorem endSobolevNorm_zero (r : CylinderRegion) (k : ℕ) :
    endSobolevNorm r k (fun _ => 0) = 0 := by
  have hjet : HasEndWeakJet r k (fun _ => (0 : ℝ)) (fun _ _ => 0) := by
    intro ab _
    refine ⟨chartWeakDerivWord_zero r.strip (chartDirectionWord ab) (ae_eq_refl _), ?_⟩
    simp
  have hle : (⨅ (G : ℕ × ℕ → PlaneCoord → ℝ) (_ : HasEndWeakJet r k (fun _ => 0) G),
      endJetNormPow r k G) ≤ endJetNormPow r k (fun _ _ => 0) :=
    iInf₂_le _ hjet
  have h0 : endJetNormPow r k (fun _ _ => 0) = 0 := by
    simp [endJetNormPow, show (0:ℝ) < (2:ℝ) by norm_num]
  rw [h0] at hle
  have htop : (⨅ (G : ℕ × ℕ → PlaneCoord → ℝ) (_ : HasEndWeakJet r k (fun _ => 0) G),
      endJetNormPow r k G) = 0 := le_antisymm hle (zero_le _)
  rw [endSobolevNorm, htop]
  simp [(show (0:ℝ) < (1 / (2:ℝ)) by norm_num)]

/-- A core expression vanishing almost everywhere on every punctured core has zero norm. -/
theorem puncturedSobolevNorm_eq_zero_of_ae_zero (D : CylindricalEllipticData ι) (k : ℕ)
    (p : ℝ≥0∞) (hp : p ≠ 0) (hp' : p ≠ ⊤) (s : SectionFamily D.A ι)
    (h : ∀ a, s a =ᵐ[volume.restrict (D.puncturedCore a)] 0) :
    D.puncturedSobolevNorm k p s = 0 := by
  unfold CylindricalEllipticData.puncturedSobolevNorm chartSobolevNormVec
  refine Finset.sum_eq_zero fun a _ => ?_
  refine Finset.sum_eq_zero fun i _ => ?_
  have hfi : (fun x => s a x i) =ᵐ[volume.restrict (D.puncturedCore a)] 0 := by
    filter_upwards [h a] with y hy
    simp [hy]
  exact chartSobolevNorm_eq_zero_of_ae_zero _ _ _ hp hp' hfi

/-- **Zero-cap exclusion.**  An ordinary tuple whose core expression is supported in the excised
cap (almost everywhere zero on the punctured core) and whose end tuples vanish has zero norm in
the ordinary and in the weighted model: it represents the zero class on both sides, so no nonzero
ordinary class is invisible to the weighted norm. -/
theorem ordinarySrcNorm_eq_zero_of_capOnly (D : CylindricalEllipticData ι) (k : ℕ) (δb δm : ℝ)
    (u : OrdinaryTuple D) (hcore : ∀ a, u.1 a =ᵐ[volume.restrict (D.puncturedCore a)] 0)
    (hends : ∀ e, u.2 e = 0) :
    ordinarySrcNorm D k δb δm u = 0 ∧ srcNorm D k (incSrcRep D δb δm u) = 0 := by
  have hconst : (incSrcRep D δb δm u).2.1 = 0 := by
    funext e
    simp only [incSrcRep, hends e]
    split <;> simp
  have hrem : (incSrcRep D δb δm u).2.2 = 0 := by
    funext e y
    simp only [incSrcRep, hends e, ordinarySrcExpr]
    split <;> (try split) <;> funext y <;> simp
  have hchart : ∀ e, chartSobolevNormVec bubbleDisc k 2 (u.2 e) = 0 := by
    intro e
    rw [hends e]
    refine Finset.sum_eq_zero fun i _ => chartSobolevNorm_eq_zero_of_ae_zero _ _ _ (by simp) (by simp) ?_
    exact ae_eq_refl _
  have hend0 : ∀ (r : CylinderRegion), endSobolevNormVec r k (0 : PlaneCoord → ι → ℝ) = 0 := by
    intro r
    exact Finset.sum_eq_zero fun i _ => endSobolevNorm_zero r k
  have hend : ∀ (e : D.E) (r : CylinderRegion), endSobolevNormVec r k (u.2 e) = 0 := by
    intro e r
    rw [hends e]
    exact hend0 r
  constructor
  · rw [ordinarySrcNorm, puncturedSobolevNorm_eq_zero_of_ae_zero D k 2 (by simp) (by simp) _ hcore]
    simp only [zero_add]
    refine Finset.sum_eq_zero fun e _ => ?_
    cases hm : ordinaryEndModel D δb δm e with
    | none => exact hchart e
    | some δ => exact hend e _
  · rw [srcNorm, incSrcRep_core, puncturedSobolevNorm_eq_zero_of_ae_zero D k 2 (by simp) (by simp) _ hcore,
      hconst, hrem]
    simp [hend0]

end ZeroCap

/-! ### 3. The smooth disc operator of a bubble end -/

section DiscOperator

variable {ι : Type} [Fintype ι]

open PuncturedCoreRegression

/-- Derivative of a polar coordinate map `(R, Θ) ↦ (R cos Θ, R sin Θ)`. -/
private theorem hasFDerivAt_polar (R Θ : PlaneCoord → ℝ) (LR LΘ : PlaneCoord →L[ℝ] ℝ)
    (y : PlaneCoord) (hR : HasFDerivAt R LR y) (hΘ : HasFDerivAt Θ LΘ y) :
    HasFDerivAt (fun z => !₂[R z * Real.cos (Θ z), R z * Real.sin (Θ z)])
      (LR.smulRight !₂[Real.cos (Θ y), Real.sin (Θ y)] +
        LΘ.smulRight !₂[-(R y * Real.sin (Θ y)), R y * Real.cos (Θ y)]) y := by
  have h0 : HasFDerivAt (fun z => R z * Real.cos (Θ z))
      (Real.cos (Θ y) • LR + (-(R y * Real.sin (Θ y))) • LΘ) y := by
    convert hR.mul hΘ.cos using 1
    ext v
    simp
    ring
  have h1 : HasFDerivAt (fun z => R z * Real.sin (Θ z))
      (Real.sin (Θ y) • LR + (R y * Real.cos (Θ y)) • LΘ) y := by
    convert hR.mul hΘ.sin using 1
    ext v
    simp
    ring
  have hpi : HasFDerivAt (fun z => (WithLp.equiv 2 (Fin 2 → ℝ))
        (!₂[R z * Real.cos (Θ z), R z * Real.sin (Θ z)]))
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => Real.cos (Θ y) • LR + (-(R y * Real.sin (Θ y))) • LΘ
        | ⟨1, _⟩ => Real.sin (Θ y) • LR + (R y * Real.cos (Θ y)) • LΘ) y := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact h0
    · exact h1
  have hcomp := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp y hpi
  convert hcomp using 1
  ext v i
  fin_cases i <;>
    simp [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply, EuclideanSpace.proj] <;>
    ring

/-- The holomorphic parameter `z = exp(-ε((s-N) + 2πit))` is smooth with derivative
`∂_t ↦ ε 2π r (sin θ, -cos θ)`, `∂_s ↦ -ε r (cos θ, sin θ)`, where `r = e^{-distance}`. -/
theorem hasFDerivAt_bubbleParam (dir : EndDirection) (N : ℝ) (y : PlaneCoord) :
    HasFDerivAt (bubbleParam dir N)
      ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).smulRight
          !₂[dir.outwardSign * (2 * Real.pi) * Real.exp (-(dir.region N).distance y) *
              Real.sin (-dir.outwardSign * (2 * Real.pi) * y 0),
            -(dir.outwardSign * (2 * Real.pi) * Real.exp (-(dir.region N).distance y) *
              Real.cos (-dir.outwardSign * (2 * Real.pi) * y 0))] +
       (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).smulRight
          !₂[-(dir.outwardSign * Real.exp (-(dir.region N).distance y) *
              Real.cos (-dir.outwardSign * (2 * Real.pi) * y 0)),
            -(dir.outwardSign * Real.exp (-(dir.region N).distance y) *
              Real.sin (-dir.outwardSign * (2 * Real.pi) * y 0))]) y := by
  let p0 : PlaneCoord →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : PlaneCoord →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  set R : PlaneCoord → ℝ := fun z => Real.exp (-((dir.region N).distance z)) with hRdef
  set Θ : PlaneCoord → ℝ := fun z => -dir.outwardSign * (2 * Real.pi) * z 0 with hΘdef
  have hb : bubbleParam dir N = fun z => !₂[R z * Real.cos (Θ z), R z * Real.sin (Θ z)] := by
    funext z
    simp [bubbleParam, hRdef, hΘdef]
  have hΘ : HasFDerivAt Θ ((-(dir.outwardSign) * (2 * Real.pi)) • p0) y := by
    have h0 := (p0.hasFDerivAt (x := y)).const_mul (-dir.outwardSign * (2 * Real.pi))
    convert h0 using 1
  have hR : HasFDerivAt R ((-(dir.outwardSign) * R y) • p1) y := by
    cases dir
    · have hd : HasFDerivAt (fun z => (EndDirection.region .positive N).distance z) p1 y := by
        simpa [CylinderRegion.distance] using (p1.hasFDerivAt (x := y)).sub_const N
      have he := hd.neg.exp
      convert he using 1
      ext v
      simp [p1, hRdef, EndDirection.outwardSign]
    · have hd : HasFDerivAt (fun z => (EndDirection.region .negative N).distance z)
          (-(1 : ℝ) • p1) y := by
        simpa [CylinderRegion.distance, neg_smul, one_smul, p1] using
          ((p1.hasFDerivAt (x := y)).const_sub N)
      have he := hd.neg.exp
      convert he using 1
      ext v
      simp [p1, hRdef, EndDirection.outwardSign]
  rw [hb]
  have hpolar := hasFDerivAt_polar R Θ ((-(dir.outwardSign) * R y) • p1)
    ((-(dir.outwardSign) * (2 * Real.pi)) • p0) y hR hΘ
  convert hpolar using 1
  ext v i
  fin_cases i <;>
    simp [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply, EuclideanSpace.proj,
      p0, p1, hRdef, hΘdef] <;> ring

/-- **Positive regression.**  On the explicit torus bubble end of `PuncturedCoreRegression.lean`
the constant Cauchy–Riemann operator `coreDbar = ½(∂₀ + J ∂₁)` is a smooth elliptic operator on the
full disc `bubbleDisc` whose pullback along `bubbleParam` is the end operator
`cylindricalDbar (2π)⁻¹ J 0 0 0 = ½(∂_s + (2π)⁻¹ J ∂_t)`, read through `bubbleTargetPull`. -/
theorem torusBubbleEnd_hasBubbleDiscOperator (cIdx : Bool × Bool) :
    (torusBubbleEnd cIdx).HasBubbleDiscOperator coreDbar := by
  have hop : (torusBubbleEnd cIdx).op =
      cylindricalDbar (2 * Real.pi)⁻¹ (fun _ => stdJ) (fun _ => 0) (fun _ => 0) (fun _ => 0) :=
    rfl
  unfold CylindricalEnd.HasBubbleDiscOperator
  rw [hop]
  simp only [torusBubbleEnd]
  refine ⟨coreDbar_smoothEllipticOn bubbleDisc, ?_⟩
  intro y _ v dv
  have hf := (hasFDerivAt_bubbleParam .positive 0 y).fderiv
  simp only [EndDirection.outwardSign, EndDirection.region, CylinderRegion.distance,
    neg_mul, one_mul, mul_one, sub_zero] at hf
  have h0 : fderiv ℝ (bubbleParam EndDirection.positive 0) y (planeDir 0) =
      !₂[(2 * Real.pi) * Real.exp (-(y 1)) * Real.sin (-(2 * Real.pi) * y 0),
        -((2 * Real.pi) * Real.exp (-(y 1)) * Real.cos (-(2 * Real.pi) * y 0))] := by
    rw [hf]
    simp [planeDir]
  have h1 : fderiv ℝ (bubbleParam EndDirection.positive 0) y (planeDir 1) =
      !₂[-(Real.exp (-(y 1)) * Real.cos (-(2 * Real.pi) * y 0)),
        -(Real.exp (-(y 1)) * Real.sin (-(2 * Real.pi) * y 0))] := by
    rw [hf]
    simp [planeDir]
  simp only [cylinderJet, ChartFirstOrder.onJet, bubbleTargetPull, coreDbar, cylindricalDbar,
    Fin.sum_univ_two]
  rw [h0, h1]
  have hsmul : ∀ (a : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ),
      (a • M).mulVec w = a • (M.mulVec w) := by
    intro a M w
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] <;> ring
  have hI : ∀ (a : ℝ) (w : Fin 2 → ℝ),
      (a • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec w = a • w := by
    intro a w
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hJ : ∀ (w : Fin 2 → ℝ),
      stdJ.mulVec w = fun i => if i = 0 then -(w 1) else w 0 := by
    intro w
    ext i
    fin_cases i <;> simp [stdJ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp [hsmul, hJ, hI, Fin.sum_univ_two, smul_eq_mul, Matrix.one_mulVec, Pi.smul_apply,
    Pi.add_apply, Pi.neg_apply, Pi.sub_apply, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
  ext i
  fin_cases i <;> simp <;> field_simp [Real.pi_ne_zero] <;> ring

end DiscOperator

end ImplicitAtlas.Full.EL
end
