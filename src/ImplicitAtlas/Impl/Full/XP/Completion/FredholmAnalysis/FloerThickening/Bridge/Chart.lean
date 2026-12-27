import ImplicitAtlas.Specs.Full.EL.FloerThickeningDerivative
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.Weak

/-!
# The unthickened Floer weak equation and the cylindrical weak image

Pardon, arXiv:1309.2370v6, C.11 (proof of C.11.1) and (C.13.4).  Both sides are read in the
charts of the presentation: near a point of a chart the lift has a smooth branch `f`, the source
expression is a smooth frame matrix times the coordinate section composed with `f`, and the two
weak equations become the same pointwise equation almost everywhere.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge

open MeasureTheory Set Filter ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open scoped ENNReal Topology ContDiff Manifold

/-! ### Coordinates of the plane -/

/-- `floerTS` as a continuous linear equivalence. -/
def tsE : PlaneCoord ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

theorem tsE_apply (y : PlaneCoord) : tsE y = floerTS y := rfl

theorem plane_decomp (v : PlaneCoord) : v = v 0 • planeDir 0 + v 1 • planeDir 1 := by
  ext i
  fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]

theorem floerTS_shift (m : ℤ) (y : PlaneCoord) :
    floerTS (shift m y) = floerTS y + ((m : ℝ), 0) := by
  unfold floerTS
  rw [shift_apply_zero, shift_apply_one]
  simp

theorem rot_dir0 : floerTS (planeRot (planeDir 0)) = cylinderRotation (floerTS (planeDir 0)) := by
  have h : planeRot (planeDir 0) = -planeDir 1 := by
    simp [planeRot, planeDir, EuclideanSpace.single_apply]
  rw [h]
  ext <;> simp [floerTS, planeDir, EuclideanSpace.single_apply, cylinderRotation]

/-! ### The coefficients of the cylinder in a chart -/

section Geometry

variable (X : FloerCylinderInput)

theorem localMap_eq (b : X.target.M) (y : PlaneCoord) :
    X.localMap b (floerTS y) = extChartAt X.target.I b (X.liftMap y) := rfl

theorem time_shift (m : ℤ) (y : PlaneCoord) :
    (((floerTS (shift m y)).1 : ℝ) : FloerTime) = (((floerTS y).1 : ℝ) : FloerTime) := by
  have h : (floerTS (shift m y)).1 = (floerTS y).1 + (m : ℝ) := by
    rw [floerTS_shift]
    rfl
  rw [h, AddCircle.coe_add]
  have h0 : (((m : ℝ)) : FloerTime) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨m, by simp⟩
  rw [h0, add_zero]

theorem axial_shift (m : ℤ) (y : PlaneCoord) : (floerTS (shift m y)).2 = (floerTS y).2 :=
  shift_apply_one m y

theorem localMap_shift (b : X.target.M) (m : ℤ) (y : PlaneCoord) :
    X.localMap b (floerTS (shift m y)) = X.localMap b (floerTS y) := by
  rw [localMap_eq, localMap_eq, liftMap_shift]

theorem fderiv_localMap_shift (b : X.target.M) (m : ℤ) (y : PlaneCoord) :
    fderiv ℝ (X.localMap b) (floerTS (shift m y)) = fderiv ℝ (X.localMap b) (floerTS y) := by
  have e : (fun z => X.localMap b (z + ((m : ℝ), 0))) = X.localMap b := by
    funext z
    have h := localMap_shift X b m (tsE.symm z)
    rw [floerTS_shift] at h
    have ez : floerTS (tsE.symm z) = z := by
      rw [← tsE_apply, ContinuousLinearEquiv.apply_symm_apply]
    rwa [ez] at h
  rw [floerTS_shift, ← fderiv_comp_add_right, e]

theorem pv_shift (C : FloerConnectionData X) (b : X.target.M) (m : ℤ) (y : PlaneCoord)
    (ξ0 : X.target.E) (du dξ : (ℝ × ℝ) →L[ℝ] X.target.E) :
    floerPrincipalValue C .trajectory b (floerTS (shift m y)) ξ0 du dξ =
      floerPrincipalValue C .trajectory b (floerTS y) ξ0 du dξ := by
  have h3 := localMap_shift X b m y
  have h4 : X.fieldAt (floerTS (shift m y)) b = X.fieldAt (floerTS y) b := by
    funext w
    unfold FloerCylinderInput.fieldAt
    rw [time_shift, axial_shift]
  unfold floerPrincipalValue floerPrincipalTensor
  simp only [h3, h4, axial_shift]

theorem toCoords_fromCoords (b x : X.target.M) (hx : x ∈ (extChartAt X.target.I b).source)
    (w : X.target.E) :
    (show X.target.E →L[ℝ] X.target.E from X.toCoords b x)
      ((show X.target.E →L[ℝ] X.target.E from X.fromCoords b (extChartAt X.target.I b x)) w) =
        w := by
  haveI := X.target.σ.manifold
  haveI : X.target.I.Boundaryless := ⟨X.target.boundaryless⟩
  have hy : extChartAt X.target.I b x ∈ (extChartAt X.target.I b).target :=
    (extChartAt X.target.I b).map_source hx
  have hinv : (extChartAt X.target.I b).symm (extChartAt X.target.I b x) = x :=
    (extChartAt X.target.I b).left_inv hx
  have h2 : MDifferentiableAt 𝓘(ℝ, X.target.E) X.target.I (extChartAt X.target.I b).symm
      (extChartAt X.target.I b x) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) b).contMDiffAt
      ((isOpen_extChartAt_target b).mem_nhds hy)).mdifferentiableAt (by simp)
  have h1 : MDifferentiableAt X.target.I 𝓘(ℝ, X.target.E) (extChartAt X.target.I b)
      ((extChartAt X.target.I b).symm (extChartAt X.target.I b x)) :=
    mdifferentiableAt_extChartAt (by rw [hinv]; rwa [extChartAt_source] at hx)
  have hc := mfderiv_comp (extChartAt X.target.I b x) h1 h2
  have hid : mfderiv 𝓘(ℝ, X.target.E) 𝓘(ℝ, X.target.E)
      (extChartAt X.target.I b ∘ (extChartAt X.target.I b).symm) (extChartAt X.target.I b x) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, X.target.E)
          (extChartAt X.target.I b x)) := by
    have e : (extChartAt X.target.I b ∘ (extChartAt X.target.I b).symm)
        =ᶠ[𝓝 (extChartAt X.target.I b x)] id := by
      filter_upwards [(isOpen_extChartAt_target b).mem_nhds hy] with z hz
      exact (extChartAt X.target.I b).right_inv hz
    rw [e.mfderiv_eq, mfderiv_id]
  rw [hid] at hc
  have h3 : (show X.target.E →L[ℝ] X.target.E from mfderiv X.target.I 𝓘(ℝ, X.target.E)
      (extChartAt X.target.I b) ((extChartAt X.target.I b).symm (extChartAt X.target.I b x))) =
      (show X.target.E →L[ℝ] X.target.E from mfderiv X.target.I 𝓘(ℝ, X.target.E)
        (extChartAt X.target.I b) x) :=
    congrArg (fun p => (show X.target.E →L[ℝ] X.target.E from
      mfderiv X.target.I 𝓘(ℝ, X.target.E) (extChartAt X.target.I b) p)) hinv
  exact (DFunLike.congr_fun h3 _).symm.trans (DFunLike.congr_fun hc w).symm

theorem fromCoords_toCoords (b x : X.target.M) (hx : x ∈ (extChartAt X.target.I b).source)
    (w : X.target.E) :
    (show X.target.E →L[ℝ] X.target.E from X.fromCoords b (extChartAt X.target.I b x))
      ((show X.target.E →L[ℝ] X.target.E from X.toCoords b x) w) = w :=
  chart_mfderiv_injective b hx (toCoords_fromCoords X b x hx _)

theorem complexAt_chart (s : ℝ) (b x : X.target.M) (hx : x ∈ (extChartAt X.target.I b).source)
    (w : X.target.E) :
    X.complexAt s b (extChartAt X.target.I b x) w =
      (show X.target.E →L[ℝ] X.target.E from X.toCoords b x)
        ((show X.target.E →L[ℝ] X.target.E from (X.path.J s).endo x)
          ((show X.target.E →L[ℝ] X.target.E from
            X.fromCoords b (extChartAt X.target.I b x)) w)) := by
  have key : ∀ p : X.target.M, p = x →
      (show X.target.E →L[ℝ] X.target.E from X.toCoords b p)
        ((show X.target.E →L[ℝ] X.target.E from (X.path.J s).endo p)
          ((show X.target.E →L[ℝ] X.target.E from
            X.fromCoords b (extChartAt X.target.I b x)) w)) =
      (show X.target.E →L[ℝ] X.target.E from X.toCoords b x)
        ((show X.target.E →L[ℝ] X.target.E from (X.path.J s).endo x)
          ((show X.target.E →L[ℝ] X.target.E from
            X.fromCoords b (extChartAt X.target.I b x)) w)) := by
    rintro p rfl
    rfl
  exact key _ ((extChartAt X.target.I b).left_inv hx)

end Geometry

/-! ### The pointwise equation -/

section Pointwise

variable {X : FloerCylinderInput} (C : FloerConnectionData X) (ξ : FloerAlong X)
  (η : FloerForms X)

/-- The coordinate section in the chart `b`. -/
def vc (b : X.target.M) (y : PlaneCoord) : X.target.E :=
  (show X.target.E →L[ℝ] X.target.E from X.toCoords b (X.liftMap y)) (ξ y)

def atCol (a c : X.target.E) : (ℝ × ℝ) →L[ℝ] X.target.E :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight c

/-- The value on `∂₀` of the equation, with weak columns `G` of the coordinate section. -/
def Cond (b : X.target.M) (G : FloerColumns X) (y : PlaneCoord) : Prop :=
  (show X.target.E →L[ℝ] X.target.E from X.toCoords b (X.liftMap y)) (η y (planeDir 0)) =
    floerPrincipalValue C .trajectory b (floerTS y) (vc ξ b y)
      (fderiv ℝ (X.localMap b) (floerTS y)) (atCol (G 0 y) (G 1 y)) (1, 0)

/-- The equation on `∂₀` gives it on every vector, by anti-linearity. -/
theorem all_of_cond {b : X.target.M} {G : FloerColumns X} {y : PlaneCoord}
    (hy : X.liftMap y ∈ (extChartAt X.target.I b).source)
    (hη : ∀ v : PlaneCoord,
      η y (planeRot v) = -((X.path.J (y 1)).endo (X.liftMap y) (η y v)))
    (h : Cond C ξ η b G y) (v : PlaneCoord) :
    X.toCoords b (X.liftMap y) (η y v) =
      floerPrincipalValue C .trajectory b (floerTS y) (vc ξ b y)
        (fderiv ℝ (X.localMap b) (floerTS y)) (atCol (G 0 y) (G 1 y)) (floerTS v) := by
  set J : X.target.E →L[ℝ] X.target.E :=
    X.complexAt (floerTS y).2 b (X.localMap b (floerTS y)) with hJ
  set L := floerPrincipalTensor C .trajectory b (floerTS y) (X.localMap b (floerTS y))
    (vc ξ b y) (fderiv ℝ (X.localMap b) (floerTS y)) (atCol (G 0 y) (G 1 y)) with hL
  set P := floerPrincipalValue C .trajectory b (floerTS y) (vc ξ b y)
    (fderiv ℝ (X.localMap b) (floerTS y)) (atCol (G 0 y) (G 1 y)) with hP
  have hPL : P = cylinderProject J L := rfl
  set Tc : X.target.E →L[ℝ] X.target.E :=
    X.toCoords b (X.liftMap y) with hTc
  set Jx : X.target.E →L[ℝ] X.target.E := (X.path.J (y 1)).endo (X.liftMap y) with hJx
  set Fc : X.target.E →L[ℝ] X.target.E :=
    X.fromCoords b (extChartAt X.target.I b (X.liftMap y)) with hFc
  have hFT : ∀ w, Fc (Tc w) = w := fromCoords_toCoords X b _ hy
  have hTF : ∀ w, Tc (Fc w) = w := toCoords_fromCoords X b _ hy
  have hJc : ∀ w, J w = Tc (Jx (Fc w)) := fun w => complexAt_chart X (y 1) b _ hy w
  have hJxsq : ∀ w, Jx (Jx w) = -w := fun w => (X.path.J (y 1)).sq (X.liftMap y) w
  have hJsq : ∀ w, J (J w) = -w := by
    intro w
    rw [hJc (J w), hJc w, hFT, hJxsq, map_neg, hTF]
  have hanti := cylinderProject_type J hJsq L (floerTS (planeDir 0))
  rw [← hPL, ← rot_dir0] at hanti
  have h0 : Tc (η y (planeDir 0)) = P (floerTS (planeDir 0)) := by
    rw [floerTS_time]
    exact h
  have hrot : planeRot (planeDir 0) = -planeDir 1 := by
    simp [planeRot, planeDir, EuclideanSpace.single_apply]
  have h1 : Tc (η y (planeDir 1)) = P (floerTS (planeDir 1)) := by
    have hη0 : η y (planeRot (planeDir 0)) = -(Jx (η y (planeDir 0))) := hη (planeDir 0)
    rw [hrot, map_neg] at hη0
    have hη1 : η y (planeDir 1) = Jx (η y (planeDir 0)) := neg_injective hη0
    have hP1 : floerTS (planeRot (planeDir 0)) = -floerTS (planeDir 1) := by
      rw [hrot, ← tsE_apply, map_neg, tsE_apply]
    rw [hP1, map_neg, neg_inj] at hanti
    rw [hanti, ← h0, hJc, hFT, hη1]
  show Tc (η y v) = P (floerTS v)
  have hts : floerTS v = v 0 • floerTS (planeDir 0) + v 1 • floerTS (planeDir 1) := by
    conv_lhs => rw [plane_decomp v, ← tsE_apply]
    rw [map_add, _root_.map_smul, _root_.map_smul]
    rfl
  conv_lhs => rw [plane_decomp v]
  rw [hts]
  simp only [map_add, _root_.map_smul, h0, h1]

end Pointwise

/-! ### One chart of the presentation -/

section Chart

variable {X : FloerCylinderInput} (C : FloerConnectionData X) (ξ : FloerAlong X)
  (η : FloerForms X) {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A.e. statements pull back along a local branch of the lift. -/
theorem ae_comp_branch {lift : PlaneCoord → PlaneCoord} {U : Set PlaneCoord}
    (LL : LocalLift lift U) {W R : Set PlaneCoord} (hW : IsOpen W) (hR : IsOpen R)
    (hWV : W ⊆ LL.V) (hm : MapsTo LL.f W R) {Q : PlaneCoord → Prop}
    (hQ : ∀ᵐ y ∂(volume.restrict R), Q y) : ∀ᵐ z ∂(volume.restrict W), Q (LL.f z) := by
  rw [ae_restrict_iff' hR.measurableSet, ae_iff] at hQ
  rw [ae_restrict_iff' hW.measurableSet, ae_iff]
  refine measure_mono_null (t := LL.g '' (LL.f '' LL.V ∩ {y | ¬ (y ∈ R → Q y)})) ?_ ?_
  · intro z hz
    simp only [mem_setOf_eq, Classical.not_imp] at hz
    refine ⟨LL.f z, ⟨⟨z, hWV hz.1, rfl⟩, ?_⟩, LL.left_inv (hWV hz.1)⟩
    simp only [mem_setOf_eq, Classical.not_imp]
    exact ⟨hm hz.1, hz.2⟩
  · refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_
      (measure_mono_null inter_subset_right hQ)
    exact ((LL.smooth_g 1).differentiableOn le_rfl).mono inter_subset_left

theorem isOpen_branch_image {lift : PlaneCoord → PlaneCoord} {U : Set PlaneCoord}
    (LL : LocalLift lift U) {W : Set PlaneCoord} (hW : IsOpen W) (hWV : W ⊆ LL.V) :
    IsOpen (LL.f '' W) := by
  have h := (LL.restrict W hW U (inter_subset_right.trans LL.V_sub)).isOpen_image
  have e : W ∩ LL.V = W := inter_eq_left.2 hWV
  change IsOpen (LL.f '' (W ∩ LL.V)) at h
  rwa [e] at h

/-- A.e. statements push forward along a local branch of the lift. -/
theorem ae_image_branch {lift : PlaneCoord → PlaneCoord} {U : Set PlaneCoord}
    (LL : LocalLift lift U) {W : Set PlaneCoord} (hW : IsOpen W) (hWV : W ⊆ LL.V)
    {Q : PlaneCoord → Prop} (hQ : ∀ᵐ z ∂(volume.restrict W), Q (LL.f z)) :
    ∀ᵐ y ∂(volume.restrict (LL.f '' W)), Q y := by
  rw [ae_restrict_iff' hW.measurableSet, ae_iff] at hQ
  rw [ae_restrict_iff' (isOpen_branch_image LL hW hWV).measurableSet, ae_iff]
  refine measure_mono_null (t := LL.f '' (LL.V ∩ {z | ¬ (z ∈ W → Q (LL.f z))})) ?_ ?_
  · intro y hy
    simp only [mem_setOf_eq, Classical.not_imp] at hy
    obtain ⟨⟨z, hz, rfl⟩, hq⟩ := hy
    refine ⟨z, ⟨hWV hz, ?_⟩, rfl⟩
    simp only [mem_setOf_eq, Classical.not_imp]
    exact ⟨hz, hq⟩
  · refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_
      (measure_mono_null inter_subset_right hQ)
    exact ((LL.smooth_f 1).differentiableOn le_rfl).mono inter_subset_left

/-- Product rule and chain rule for a smooth matrix times a Sobolev function composed with a
change of coordinates. -/
theorem weak_frame {n : ℕ} {U R W V' : Set PlaneCoord} (hU : IsOpen U) (hR : IsOpen R)
    {f : PlaneCoord → PlaneCoord} (hf : ∀ r : ℕ, ContDiffOn ℝ r f U) (hmap : MapsTo f U R)
    (hinv : HasSmoothChartInverse U f) (hW : IsOpen W) (hWU : IsChartRelCompact W U)
    (hV' : IsOpen V') (hV'R : IsChartRelCompact V' R) (hm : MapsTo f (closure W) V')
    {h : PlaneCoord → Fin n → ℝ} {dh : Fin 2 → PlaneCoord → Fin n → ℝ}
    (hh : ∀ i, Memℒp (fun y => h y i) 2 (volume.restrict R))
    (hd : ∀ d, chartWeakDerivVec R (planeDir d) h (dh d))
    (hd2 : ∀ d i, Memℒp (fun y => dh d y i) 2 (volume.restrict R))
    {N : PlaneCoord → ((Fin n → ℝ) →L[ℝ] (ι → ℝ))} (hN : ∀ r : ℕ, ContDiffOn ℝ r N W)
    (v : PlaneCoord) :
    chartWeakDerivVec W v (fun z => N z (h (f z)))
      (fun z => fderiv ℝ N z v (h (f z)) +
        N z (∑ j : Fin 2, (fderiv ℝ f z v) j • dh j (f z))) := by
  intro c
  set Nm : Fin n → PlaneCoord → ℝ := fun i z => N z (Pi.single i 1) c with hNm
  have hsplit : ∀ (M : (Fin n → ℝ) →L[ℝ] (ι → ℝ)) (w : Fin n → ℝ),
      M w c = ∑ i, M (Pi.single i 1) c * w i := by
    intro M w
    conv_lhs => rw [← Finset.univ_sum_single w]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (Pi.single i (w i) : Fin n → ℝ) = w i • (Pi.single i 1 : Fin n → ℝ) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Pi.single_eq_of_ne hj]
    rw [e, _root_.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hNms : ∀ i, ∀ r : ℕ, ContDiffOn ℝ r (Nm i) W := by
    intro i r
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) c).contDiff.comp_contDiffOn
      ((hN r).clm_apply (contDiffOn_const (c := (Pi.single i 1 : Fin n → ℝ))))
  have hdN : ∀ i, ∀ z ∈ W, fderiv ℝ (Nm i) z v = fderiv ℝ N z v (Pi.single i 1) c := by
    intro i z hz
    have h1 : HasFDerivAt N (fderiv ℝ N z) z :=
      (((hN 1).contDiffAt (hW.mem_nhds hz)).differentiableAt le_rfl).hasFDerivAt
    have h2 := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) c).comp
      (ContinuousLinearMap.apply ℝ (ι → ℝ) (Pi.single i 1 : Fin n → ℝ))).hasFDerivAt).comp z h1
    exact congrArg (fun L : PlaneCoord →L[ℝ] ℝ => L v) h2.fderiv
  have hpull : ∀ i, chartWeakDeriv W v (fun z => h (f z) i)
      (fun z => ∑ j : Fin 2, (fderiv ℝ f z v) j * dh j (f z) i) := by
    intro i
    have hsub : V' ⊆ R := subset_closure.trans hV'R.2
    exact weakPullback U R hU hR f hf hmap hinv W hW hWU V' hV' hV'R hm 2 two_exponent
      (fun y => h y i) (fun d y => dh d y i)
      ((hh i).mono_measure (Measure.restrict_mono hsub le_rfl))
      (fun d => ⟨weak_restrict hsub (hd d i),
        (hd2 d i).mono_measure (Measure.restrict_mono hsub le_rfl)⟩) v
  have hsum := weak_sum (Finset.univ : Finset (Fin n)) (U := W) (v := v)
    (f := fun i z => Nm i z * h (f z) i)
    (g := fun i z => Nm i z * (∑ j : Fin 2, (fderiv ℝ f z v) j * dh j (f z) i) +
      h (f z) i * fderiv ℝ (Nm i) z v)
    fun i _ => weakMultiplier W hW v (Nm i) _ _ (hNms i) (hpull i)
  refine weak_congr hW hsum ?_ ?_
  · exact Eventually.of_forall fun z => (hsplit (N z) (h (f z))).symm
  · filter_upwards [ae_restrict_mem hW.measurableSet] with z hz
    rw [Pi.add_apply, hsplit (fderiv ℝ N z v) (h (f z)), hsplit (N z), Finset.sum_add_distrib,
      add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [hdN i z hz, mul_comm]

set_option maxHeartbeats 800000 in
/-- **The local form.** Near a point of a chart of the presentation the cylindrical weak
equation is the Floer equation along the branch of the lift. -/
theorem local_iff (P : FloerPatch X) (G : FloerColumns X) (hG : P.WeakColumns (P.vCoord ξ) G)
    (hξp : IsPeriodicAE ξ) (hηp : IsPeriodicAE η) (hξs : X.IsLocalSobolev X.k ξ)
    (hηs : X.IsLocalSobolev (X.k - 1) (fun y => η y (planeDir 0)))
    {U : Set PlaneCoord} (hU : IsOpen U) {lift : PlaneCoord → PlaneCoord}
    {dlift : PlaneCoord → (PlaneCoord →L[ℝ] PlaneCoord)}
    (hs : IsSmoothLiftModPeriod U lift dlift) (hbij : ∀ y ∈ U, Function.Bijective (dlift y))
    {S T : PlaneCoord → ((ι → ℝ) ≃L[ℝ] X.target.E)} (hS : IsSmoothFrameAlong X U lift S)
    (hT : IsSmoothFrameAlong X U lift T) {L : ChartFirstOrder ι} (hL : SmoothCoeff L U)
    (hmatch : FloerLocalCoefficients C U lift dlift S T L) {u η' : PlaneCoord → ι → ℝ}
    (hu : ∀ᵐ y ∂(volume.restrict U), u y = (S y).symm (ξ (lift y)))
    (hη' : ∀ᵐ y ∂(volume.restrict U), η' y = (T y).symm (η (lift y) (planeDir 0)))
    (LL : LocalLift lift U) {z0 : PlaneCoord} (hz0 : z0 ∈ LL.V) (hf0 : LL.f z0 ∈ P.region) :
    ∃ W : Set PlaneCoord, IsOpen W ∧ z0 ∈ W ∧ W ⊆ LL.V ∧ MapsTo LL.f W P.region ∧
      LocallyIntegrableOn u W volume ∧ LocallyIntegrableOn η' W volume ∧
      (L.WeakEquation W u η' ↔
        ∀ᵐ z ∂(volume.restrict W), Cond C ξ η P.base G (LL.f z)) := by
  have hk : 6 ≤ X.k := X.small.1
  set f := LL.f with hfdef
  set R := P.region with hRdef
  have hR : IsOpen R := P.isOpen_region
  obtain ⟨r, hr, hrR⟩ := exists_ball hR hf0
  set V' : Set PlaneCoord := Metric.ball (f z0) r with hV'def
  have hV'R : IsChartRelCompact V' R := relCompact_ball hr hrR
  have hV'sub : V' ⊆ R := subset_closure.trans hV'R.2
  have hfc : ContinuousOn f LL.V := (LL.smooth_f 0).continuousOn
  have hO : IsOpen (LL.V ∩ f ⁻¹' V') := hfc.isOpen_inter_preimage LL.isOpen_V Metric.isOpen_ball
  have hz0O : z0 ∈ LL.V ∩ f ⁻¹' V' := by
    refine ⟨hz0, ?_⟩
    show f z0 ∈ V'
    exact Metric.mem_ball_self hr
  obtain ⟨ρ, hρ, hρO⟩ := exists_ball hO hz0O
  set W : Set PlaneCoord := Metric.ball z0 ρ with hWdef
  have hW : IsOpen W := Metric.isOpen_ball
  set U' : Set PlaneCoord := LL.V ∩ f ⁻¹' R with hU'def
  have hU' : IsOpen U' := hfc.isOpen_inter_preimage LL.isOpen_V hR
  have hWO : closure W ⊆ LL.V ∩ f ⁻¹' V' :=
    Metric.closure_ball_subset_closedBall.trans
      ((Metric.closedBall_subset_closedBall (by linarith)).trans hρO)
  have hOU' : LL.V ∩ f ⁻¹' V' ⊆ U' := fun z hz => ⟨hz.1, hV'sub hz.2⟩
  have hWU' : IsChartRelCompact W U' :=
    ⟨(isCompact_closedBall z0 ρ).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall, hWO.trans hOU'⟩
  have hWV : W ⊆ LL.V := fun z hz => (hWO (subset_closure hz)).1
  have hWU : W ⊆ U := hWV.trans LL.V_sub
  have hmapW : MapsTo f W R := fun z hz => hV'sub (hWO (subset_closure hz)).2
  have hm : MapsTo f (closure W) V' := fun z hz => (hWO hz).2
  have hinv : HasSmoothChartInverse U' f := chartInverse_sub LL hU' inter_subset_left
  have hfU' : ∀ r : ℕ, ContDiffOn ℝ r f U' := fun r => (LL.smooth_f r).mono inter_subset_left
  have hmapU' : MapsTo f U' R := fun z hz => hz.2
  have hlm : ∀ z ∈ W, X.liftMap (lift z) = X.liftMap (f z) := by
    intro z hz
    obtain ⟨m, hm⟩ := LL.lift_eq z (hWV hz)
    rw [hm, liftMap_shift]
  have hsrc : ∀ y ∈ R, X.liftMap y ∈ (extChartAt X.target.I P.base).source :=
    fun y hy => P.inPatch (subset_closure hy)
  -- Sobolev data of the coordinate section and of the form
  have hhs := hξs P
  have hHs := hηs P
  set h : PlaneCoord → Fin P.dim → ℝ := P.expr ξ with hhdef
  set H : PlaneCoord → Fin P.dim → ℝ := P.expr (fun y => η y (planeDir 0)) with hHdef
  have hh1 := fun i => weak_one hR (k := X.k) (by omega) (hhs i)
  have hH1 := fun i => weak_one hR (k := X.k - 1) (by omega) (hHs i)
  set dh : Fin 2 → PlaneCoord → Fin P.dim → ℝ := fun d y => P.frame (G d y) with hdhdef
  have hdh : ∀ d, chartWeakDerivVec R (planeDir d) h (dh d) := fun d => hG d
  have hdh2 : ∀ d i, Memℒp (fun y => dh d y i) 2 (volume.restrict R) := by
    intro d i
    obtain ⟨g, hg, hg2⟩ := (hh1 i).2 d
    exact (memℒp_congr_ae (weak_unique hR (hdh d i) hg)).2 hg2
  choose dH hdH hdH2 using fun (d : Fin 2) (i : Fin P.dim) => (hH1 i).2 d
  -- the frames
  have hcont := continuousOn_liftMap_lift (X := X) hs
  obtain ⟨US, hUSo, hUS, -, B, hB, hBinv⟩ := coord_inverse P S lift hU hcont hS
  obtain ⟨UT, hUTo, hUT, -, BT, hBT, hBTinv⟩ := coord_inverse P T lift hU hcont hT
  have hWS : W ⊆ US := fun z hz => (hUS z).2 ⟨hWU hz, by
    rw [hlm z hz]
    exact hsrc _ (hmapW hz)⟩
  have hWT : W ⊆ UT := fun z hz => (hUT z).2 ⟨hWU hz, by
    rw [hlm z hz]
    exact hsrc _ (hmapW hz)⟩
  have hBW : ∀ r : ℕ, ContDiffOn ℝ r B W := fun r => (hB r).mono hWS
  have hBTW : ∀ r : ℕ, ContDiffOn ℝ r BT W := fun r => (hBT r).mono hWT
  set g : PlaneCoord → ι → ℝ := fun z => B z (h (f z)) with hgdef
  set gT : PlaneCoord → ι → ℝ := fun z => BT z (H (f z)) with hgTdef
  set dg : Fin 2 → PlaneCoord → ι → ℝ := fun d z =>
    fderiv ℝ B z (planeDir d) (h (f z)) +
      B z (∑ j : Fin 2, (fderiv ℝ f z (planeDir d)) j • dh j (f z)) with hdgdef
  have hg : ∀ d, chartWeakDerivVec W (planeDir d) g (dg d) := fun d =>
    weak_frame hU' hR hfU' hmapU' hinv hW hWU' Metric.isOpen_ball hV'R hm
      (fun i => (hh1 i).1) hdh hdh2 hBW (planeDir d)
  have hgT := weak_frame hU' hR hfU' hmapU' hinv hW hWU' Metric.isOpen_ball hV'R hm
    (h := H) (dh := fun d y i => dH d i y) (fun i => (hH1 i).1)
    (fun d i => hdH d i) (fun d i => hdH2 d i) hBTW (planeDir 0)
  -- the representatives along the branch
  have hper : ∀ᵐ z ∂(volume.restrict W), ξ (lift z) = ξ (f z) ∧ η (lift z) = η (f z) := by
    have h1 := ae_comp_lift hU hs hbij
      (R := fun y => (∀ n : ℤ, ξ (shift n y) = ξ y) ∧ ∀ n : ℤ, η (shift n y) = η y)
      ((ae_periodic_shift hξp).and (ae_periodic_shift hηp))
    filter_upwards [ae_mono (Measure.restrict_mono hWU le_rfl) h1,
      ae_restrict_mem hW.measurableSet] with z hz hzW
    obtain ⟨m, hm'⟩ := LL.lift_eq z (hWV hzW)
    have e : shift (-m) (lift z) = f z := by rw [hm', shift_neg_shift]
    have h2 := hz (-m)
    rw [e] at h2
    exact ⟨by rw [hm']; exact h2.1 m, by rw [hm']; exact h2.2 m⟩
  have hug : ∀ᵐ z ∂(volume.restrict W), u z = g z := by
    filter_upwards [ae_mono (Measure.restrict_mono hWU le_rfl) hu, hper,
      ae_restrict_mem hW.measurableSet] with z hz hp hzW
    have e1 : h (f z) = coordCLM P (lift z) (S z) ((S z).symm (ξ (f z))) := by
      have e2 := expr_eq_coord P ξ (f z) (S z) ((S z).symm (ξ (f z)))
        ((S z).apply_symm_apply _).symm
      rw [hhdef, e2, coordCLM_congr P (hlm z hzW).symm]
    show u z = B z (h (f z))
    rw [e1, hBinv z (hWS hzW), hz, hp.1]
  have hηg : ∀ᵐ z ∂(volume.restrict W), η' z = gT z ∧
      η' z = (T z).symm (η (f z) (planeDir 0)) := by
    filter_upwards [ae_mono (Measure.restrict_mono hWU le_rfl) hη', hper,
      ae_restrict_mem hW.measurableSet] with z hz hp hzW
    have e1 : H (f z) = coordCLM P (lift z) (T z) ((T z).symm (η (f z) (planeDir 0))) := by
      have e2 := expr_eq_coord P (fun y => η y (planeDir 0)) (f z) (T z)
        ((T z).symm (η (f z) (planeDir 0))) ((T z).apply_symm_apply _).symm
      rw [hHdef, e2, coordCLM_congr P (hlm z hzW).symm]
    have e3 : η' z = (T z).symm (η (f z) (planeDir 0)) := by rw [hz, hp.2]
    refine ⟨?_, e3⟩
    show η' z = BT z (H (f z))
    rw [e1, hBTinv z (hWT hzW), e3]
  have huw : ∀ d, chartWeakDerivVec W (planeDir d) u (dg d) := by
    intro d c
    refine weak_congr hW (hg d c) ?_ EventuallyEq.rfl
    filter_upwards [hug] with z hz
    rw [hz]
  have hηc : ∀ c, LocallyIntegrableOn (fun z => η' z c) W volume := by
    intro c
    refine locInt_congr hW (hgT c).1 ?_
    filter_upwards [hηg] with z hz
    rw [hz.1]
  have huc : ∀ c, LocallyIntegrableOn (fun z => u z c) W volume := fun c => (huw 0 c).1
  refine ⟨W, hW, Metric.mem_ball_self hρ, hWV, hmapW, locInt_pi hW huc, locInt_pi hW hηc, ?_⟩
  have hLW := smoothCoeff_mono L hL hWU
  rw [weakEq_iff L hW hLW huw hηc]
  -- the pointwise identity
  have hkey : ∀ z ∈ W,
      (show X.target.E →L[ℝ] X.target.E from X.toCoords P.base (X.liftMap (f z)))
        (T z (L.onJet z (g z) (fun d => dg d z))) =
      floerPrincipalValue C .trajectory P.base (floerTS (f z)) (vc ξ P.base (f z))
        (fderiv ℝ (X.localMap P.base) (floerTS (f z)))
        (atCol (G 0 (f z)) (G 1 (f z))) (1, 0) := by
    intro z hz
    obtain ⟨m, hm'⟩ := LL.lift_eq z (hWV hz)
    have hlz : lift z = shift m (f z) := hm'
    set c : PlaneCoord := ((-m : ℤ) : ℝ) • planeDir 0 with hc
    have hsh : ∀ y, Homeomorph.addRight c y = shift (-m) y := fun y => rfl
    let P' : FloerPatch X :=
      { base := P.base
        dim := P.dim
        frame := P.frame
        region := Homeomorph.addRight c ⁻¹' R
        isOpen_region := hR.preimage (Homeomorph.addRight c).continuous
        isCompact_closure := by
          rw [← (Homeomorph.addRight c).preimage_closure]
          exact (Homeomorph.addRight c).isCompact_preimage.2 P.isCompact_closure
        inPatch := by
          intro y hy
          rw [← (Homeomorph.addRight c).preimage_closure] at hy
          have h1 : X.liftMap (shift (-m) y) ∈ (extChartAt X.target.I P.base).source :=
            P.inPatch hy
          rwa [liftMap_shift] at h1 }
    have hzP : lift z ∈ P'.region := by
      show shift (-m) (lift z) ∈ R
      rw [hlz, shift_neg_shift]
      exact hmapW hz
    set vv : X.target.E := vc ξ P.base (f z) with hvv
    set A : (ℝ × ℝ) →L[ℝ] X.target.E := atCol (G 0 (f z)) (G 1 (f z)) with hA
    have key := hmatch z (hWU hz) P' hzP vv A
    set K : PlaneCoord →L[ℝ] (Fin P.dim → ℝ) :=
      (P.frame : X.target.E →L[ℝ] (Fin P.dim → ℝ)).comp
        (A.comp ((tsE : PlaneCoord →L[ℝ] ℝ × ℝ).comp (dlift z))) with hK
    set test : PlaneCoord → ι → ℝ := fun b' => (S b').symm
      ((show X.target.E →L[ℝ] X.target.E from
          X.fromCoords P.base (X.localMap P.base (floerTS (lift b'))))
        (vv + A (floerTS (dlift z (b' - z))))) with htest
    have htz : test =ᶠ[𝓝 z] fun b' => B b' (h (f z) + K (b' - z)) := by
      filter_upwards [hW.mem_nhds hz] with b' hb'
      have hsb : X.liftMap (lift b') ∈ (extChartAt X.target.I P.base).source := by
        rw [hlm b' hb']
        exact hsrc _ (hmapW hb')
      have e1 : h (f z) + K (b' - z) =
          coordCLM P (lift b') (S b') (test b') := by
        have e2 : coordCLM P (lift b') (S b') (test b') =
            P.frame (vv + A (floerTS (dlift z (b' - z)))) := by
          show P.frame ((show X.target.E →L[ℝ] X.target.E from
            X.toCoords P.base (X.liftMap (lift b'))) (S b' (test b'))) = _
          congr 1
          rw [htest]
          dsimp only
          rw [ContinuousLinearEquiv.apply_symm_apply, localMap_eq,
            toCoords_fromCoords X P.base _ hsb]
        rw [e2, map_add]
        rfl
      rw [e1, hBinv b' (hWS hb')]
    have hBd : HasFDerivAt B (fderiv ℝ B z) z :=
      (((hBW 1).contDiffAt (hW.mem_nhds hz)).differentiableAt le_rfl).hasFDerivAt
    have hin : HasFDerivAt (fun b' => h (f z) + K (b' - z)) K z := by
      have h1 := (K.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z)).const_add (h (f z))
      rwa [ContinuousLinearMap.comp_id] at h1
    have hprod := hBd.clm_apply hin
    have hjet : L.applySmooth test z = L.onJet z (g z) (fun d => dg d z) := by
      unfold ChartFirstOrder.applySmooth
      have hv : test z = g z := by
        rw [htz.eq_of_nhds]
        simp only [sub_self, map_zero, add_zero]
        rfl
      have hd : ∀ d, fderiv ℝ test z (planeDir d) = dg d z := by
        intro d
        rw [htz.fderiv_eq, hprod.fderiv]
        have hdl : fderiv ℝ f z = dlift z :=
          branch_fderiv hs (y := z) (V := LL.V) (f := f)
            ⟨LL.isOpen_V, hWV hz, contDiffOn_infty.2 LL.smooth_f, LL.lift_eq⟩ LL.V_sub (hWV hz)
        have hKd : K (planeDir d) =
            ∑ j : Fin 2, (fderiv ℝ f z (planeDir d)) j • dh j (f z) := by
          rw [hdl, Fin.sum_univ_two]
          show P.frame ((dlift z (planeDir d)) 0 • G 0 (f z) +
            (dlift z (planeDir d)) 1 • G 1 (f z)) = _
          rw [map_add, _root_.map_smul, _root_.map_smul]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.flip_apply, sub_self, map_zero, add_zero, hKd]
        rw [add_comm]
      rw [hv]
      exact congrArg (L.onJet z (g z)) (funext hd)
    have key' : (show X.target.E →L[ℝ] X.target.E from
          X.toCoords P.base (X.liftMap (lift z))) (T z (L.applySmooth test z)) =
        floerPrincipalValue C .trajectory P.base (floerTS (lift z)) vv
          (fderiv ℝ (X.localMap P.base) (floerTS (lift z))) A (floerTS (planeDir 0)) := key
    rw [hjet, hlm z hz, hlz, pv_shift, fderiv_localMap_shift, floerTS_time] at key'
    exact key'
  refine eventually_congr ?_
  filter_upwards [hug, hηg, ae_restrict_mem hW.measurableSet] with z h1 h2 hz
  have hinj : Function.Injective (fun w : ι → ℝ =>
      (show X.target.E →L[ℝ] X.target.E from X.toCoords P.base (X.liftMap (f z))) (T z w)) :=
    fun a b hab => (T z).injective
      (chart_mfderiv_injective P.base (hsrc _ (hmapW hz)) hab)
  have hη2 : (show X.target.E →L[ℝ] X.target.E from X.toCoords P.base (X.liftMap (f z)))
      (T z (η' z)) = (show X.target.E →L[ℝ] X.target.E from
        X.toCoords P.base (X.liftMap (f z))) (η (f z) (planeDir 0)) := by
    rw [h2.2, ContinuousLinearEquiv.apply_symm_apply]
  rw [h1]
  unfold Cond
  rw [← hη2, ← hkey z hz]
  exact ⟨fun h => by rw [h], fun h => (hinj h).symm⟩

end Chart

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge

end
