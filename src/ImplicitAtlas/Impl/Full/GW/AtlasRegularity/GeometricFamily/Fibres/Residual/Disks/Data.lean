import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks.CoreJets

/-!
# Framed field data as finitely many scalar jets

The parameters, the framed value and the framed first derivative are written in a basis. The
coefficients form jets in the sense of `Jets`, and their `Bounds` are linear in the size of the
parameters and of the field.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks

open MeasureTheory Filter Metric Set
open scoped Topology ContDiff
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.GW.AtlasFamily (disk CompactSq)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
  (chartWeakDeriv_add chartWeakDeriv_of_contDiffOn)

lemma norm_planeDir (d : Fin 2) : ‖planeDir d‖ = 1 := by
  simp [planeDir]

lemma dword_eq_iteratedFDeriv {f : PlaneCoord → ℝ} {N : ℕ} (hf : ContDiffOn ℝ N f (disk 2)) :
    ∀ (w : List (Fin 2)), w.length ≤ N → ∀ z ∈ disk 2,
      dword f w z = iteratedFDeriv ℝ w.length f z (fun i => planeDir (w.get i))
  | [], _, z, _ => by simp [dword]
  | d :: w, hw, z, hz => by
    have ih := dword_eq_iteratedFDeriv hf w (by simp only [List.length_cons] at hw; omega)
    have hU : IsOpen (disk 2) := isOpen_ball
    have hev : dword f w =ᶠ[𝓝 z]
        fun y => iteratedFDeriv ℝ w.length f y (fun i => planeDir (w.get i)) :=
      eventually_of_mem (hU.mem_nhds hz) ih
    have h1 : DifferentiableAt ℝ (iteratedFDerivWithin ℝ w.length f (disk 2)) z :=
      (hf.differentiableOn_iteratedFDerivWithin (m := w.length)
        (by exact_mod_cast (show w.length < N by simp only [List.length_cons] at hw; omega))
        hU.uniqueDiffOn).differentiableAt (hU.mem_nhds hz)
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ w.length f) z :=
      h1.congr_of_eventuallyEq (eventually_of_mem (hU.mem_nhds hz)
        fun y hy => (iteratedFDerivWithin_of_isOpen w.length hU hy).symm)
    show fderiv ℝ (dword f w) z (planeDir d) = _
    rw [hev.fderiv_eq, fderiv_continuousMultilinear_apply_const_apply hdiff]
    exact (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := f) (x := z)
      (fun i : Fin (w.length + 1) => planeDir ((d :: w).get i))).symm

lemma abs_dword_le {n : ℕ} {u : PlaneCoord → Fin n → ℝ} {N : ℕ}
    (hu : ContDiffOn ℝ N u (disk 2)) (r : Fin n) (w : List (Fin 2)) (hw : w.length ≤ N)
    {z : PlaneCoord} (hz : z ∈ disk 2) :
    |dword (fun y => u y r) w z| ≤ ‖iteratedFDeriv ℝ w.length u z‖ := by
  have hU : IsOpen (disk 2) := isOpen_ball
  have hur : ContDiffOn ℝ N (fun y => u y r) (disk 2) := contDiffOn_pi.1 hu r
  have hL : ‖(ContinuousLinearMap.proj r : (Fin n → ℝ) →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simpa using norm_le_pi_norm v r
  have hc : ‖iteratedFDeriv ℝ w.length (fun y => u y r) z‖ ≤
      ‖iteratedFDeriv ℝ w.length u z‖ := by
    have h := (ContinuousLinearMap.proj r : (Fin n → ℝ) →L[ℝ] ℝ).iteratedFDerivWithin_comp_left
      (hu z hz) hU.uniqueDiffOn hz (i := w.length) (by exact_mod_cast hw)
    rw [iteratedFDerivWithin_of_isOpen w.length hU hz,
      iteratedFDerivWithin_of_isOpen w.length hU hz] at h
    have e : (fun y => u y r) = (ContinuousLinearMap.proj r : (Fin n → ℝ) →L[ℝ] ℝ) ∘ u := rfl
    rw [e, h]
    exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hL)
  rw [dword_eq_iteratedFDeriv hur w hw z hz, ← Real.norm_eq_abs]
  refine le_trans (ContinuousMultilinearMap.le_opNorm _ _) ?_
  simpa [norm_planeDir] using hc

/-- Classical jets up to order `k - 2` and weak jets up to order `k`. -/
structure FieldJets (n k : ℕ) (u : PlaneCoord → Fin n → ℝ)
    (A : Fin n → List (Fin 2) → PlaneCoord → ℝ) : Prop where
  smooth : ∀ r, ContDiffOn ℝ ((k - 2 : ℕ)) (fun z => u z r) (disk 2)
  low : ∀ r w, w.length + 2 ≤ k → A r w = dword (fun z => u z r) w
  weak : ∀ r w, w.length + 1 ≤ k → ∀ d,
    chartWeakDeriv (disk 2) (planeDir d) (A r w) (A r (d :: w))

lemma fieldJets_value {n k : ℕ} (hk : 6 ≤ k) {u : PlaneCoord → Fin n → ℝ}
    {A : Fin n → List (Fin 2) → PlaneCoord → ℝ} (h : FieldJets n k u A) (z : PlaneCoord) :
    (fun r => A r [] z) = u z := by
  funext r
  rw [h.low r [] (by simp; omega)]
  rfl

lemma fieldJets_fderiv {n k : ℕ} (hk : 6 ≤ k) {u : PlaneCoord → Fin n → ℝ}
    {A : Fin n → List (Fin 2) → PlaneCoord → ℝ} (h : FieldJets n k u A) {z : PlaneCoord}
    (hz : z ∈ disk 2) :
    (∑ e : Fin 2, (EuclideanSpace.proj (𝕜 := ℝ) e).smulRight (fun r => A r [e] z)) =
      fderiv ℝ u z := by
  have hU : IsOpen (disk 2) := isOpen_ball
  have hd : ∀ r, DifferentiableAt ℝ (fun y => u y r) z := fun r =>
    ((h.smooth r).differentiableOn (by exact_mod_cast (show 1 ≤ k - 2 by omega))).differentiableAt
      (hU.mem_nhds hz)
  have hu : HasFDerivAt u (ContinuousLinearMap.pi fun r => fderiv ℝ (fun y => u y r) z) z :=
    hasFDerivAt_pi.2 fun r => (hd r).hasFDerivAt
  rw [hu.fderiv]
  refine ContinuousLinearMap.ext fun v => funext fun r => ?_
  have hv : v = ∑ e, v e • planeDir e := by
    ext i; fin_cases i <;> simp [planeDir, Fin.sum_univ_two]
  have hA : ∀ e, A r [e] z = fderiv ℝ (fun y => u y r) z (planeDir e) := fun e => by
    rw [h.low r [e] (by simp; omega)]
    rfl
  have hR : fderiv ℝ (fun y => u y r) z v = ∑ e, v e * A r [e] z := by
    conv_lhs => rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun e _ => by rw [_root_.map_smul, hA e, smul_eq_mul]
  simp [ContinuousLinearMap.sum_apply, Finset.sum_apply, hR]

lemma fieldJets_aesm {n k : ℕ} (hk : 6 ≤ k) {u : PlaneCoord → Fin n → ℝ}
    {A : Fin n → List (Fin 2) → PlaneCoord → ℝ} (h : FieldJets n k u A) (r : Fin n)
    (w : List (Fin 2)) (hw : w.length ≤ k) :
    AEStronglyMeasurable (A r w) (volume.restrict (disk 1)) := by
  have hsub : disk 1 ⊆ disk 2 := ball_subset_ball (by norm_num)
  have h2 : AEStronglyMeasurable (A r w) (volume.restrict (disk 2)) := by
    cases w with
    | nil =>
      rw [h.low r [] (by simp; omega)]
      exact (h.smooth r).continuousOn.aestronglyMeasurable isOpen_ball.measurableSet
    | cons d w => exact (h.weak r w (by simpa using hw) d).2.1.aestronglyMeasurable
  exact h2.mono_measure (Measure.restrict_mono hsub le_rfl)

lemma chartWeakDeriv_const_mul {U : Set PlaneCoord} (hU : IsOpen U) (c : ℝ) {v : PlaneCoord}
    {g g' : PlaneCoord → ℝ} (h : chartWeakDeriv U v g g') :
    chartWeakDeriv U v (fun x => c * g x) (fun x => c * g' x) := by
  have := chartWeakDeriv_mul_contDiffOn hU (c := fun _ => c) contDiffOn_const v h
  simpa using this

lemma chartWeakDeriv_finset_sum {α : Type*} {U : Set PlaneCoord} (hU : IsOpen U)
    {v : PlaneCoord} (s : Finset α) (f g : α → PlaneCoord → ℝ)
    (h : ∀ a ∈ s, chartWeakDeriv U v (f a) (g a)) :
    chartWeakDeriv U v (fun x => ∑ a ∈ s, f a x) (fun x => ∑ a ∈ s, g a x) := by
  have H := chartWeakDeriv_list_sum hU v f g s.toList fun a ha => h a (Finset.mem_toList.1 ha)
  have e : ∀ F : α → ℝ, (s.toList.map F).sum = ∑ a ∈ s, F a := fun F => by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  simpa only [e] using H

lemma lin_bounds {n k : ℕ} (hk : 6 ≤ k) {u : PlaneCoord → Fin n → ℝ}
    {A : Fin n → List (Fin 2) → PlaneCoord → ℝ} (h : FieldJets n k u A) {s : ℝ} (hs : 0 ≤ s)
    (hsup : ∀ r w, w.length + 2 ≤ k → ∀ z ∈ disk 1, |A r w z| ≤ s)
    (hL2 : ∀ r w, w.length ≤ k → IntegrableOn (fun z => A r w z ^ 2) (disk 1) volume ∧
      ∫ z in disk 1, A r w z ^ 2 ≤ s ^ 2)
    (a α : ℝ) (hα : 0 ≤ α) (ha : |a| ≤ α * s) (β : Fin n → ℝ) (γ : Fin 2 × Fin n → ℝ)
    (Y : List (Fin 2) → PlaneCoord → ℝ)
    (hY : ∀ w z, Y w z = (if w = [] then a else 0) + (∑ r, β r * A r w z) +
      ∑ p : Fin 2 × Fin n, γ p * A p.2 (w ++ [p.1]) z) :
    (∀ w, w.length + 3 ≤ k → ∀ z ∈ disk 1,
      |Y w z| ≤ (α + (∑ r, |β r|) + ∑ p, |γ p|) * s) ∧
    (∀ w, w.length + 1 ≤ k → IntegrableOn (fun z => Y w z ^ 2) (disk 1) volume ∧
      ∫ z in disk 1, Y w z ^ 2 ≤ 3 * (α ^ 2 * (volume (disk 1)).toReal +
        (∑ r, β r ^ 2) * n + (∑ p, γ p ^ 2) * (2 * n)) * s ^ 2) := by
  have hfin : volume (disk 1) < ⊤ := measure_ball_lt_top
  have ha' : ∀ w : List (Fin 2), |if w = [] then a else 0| ≤ α * s := by
    intro w
    split_ifs
    · exact ha
    · rw [abs_zero]; exact mul_nonneg hα hs
  refine ⟨fun w hw z hz => ?_, fun w hw => ?_⟩
  · rw [hY]
    have h1 : |∑ r, β r * A r w z| ≤ (∑ r, |β r|) * s := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hsup r w (by omega) z hz) (abs_nonneg _)
    have h2 : |∑ p : Fin 2 × Fin n, γ p * A p.2 (w ++ [p.1]) z| ≤ (∑ p, |γ p|) * s := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hsup p.2 _ (by simp; omega) z hz) (abs_nonneg _)
    refine (abs_add _ _).trans ?_
    refine (add_le_add ((abs_add _ _).trans (add_le_add (ha' w) h1)) h2).trans (le_of_eq ?_)
    ring
  have hi1 : ∀ r, IntegrableOn (fun z => A r w z ^ 2) (disk 1) volume := fun r =>
    (hL2 r w (by omega)).1
  have hi2 : ∀ p : Fin 2 × Fin n,
      IntegrableOn (fun z => A p.2 (w ++ [p.1]) z ^ 2) (disk 1) volume := fun p =>
    (hL2 p.2 _ (by simp; omega)).1
  have hS1 : IntegrableOn (fun z => ∑ r, A r w z ^ 2) (disk 1) volume :=
    integrable_finset_sum _ fun r _ => hi1 r
  have hS2 : IntegrableOn (fun z => ∑ p : Fin 2 × Fin n, A p.2 (w ++ [p.1]) z ^ 2)
      (disk 1) volume := integrable_finset_sum _ fun p _ => hi2 p
  have hca : IntegrableOn (fun _ : PlaneCoord => (if w = [] then a else 0) ^ 2) (disk 1) volume :=
    integrableOn_const.2 (Or.inr hfin)
  obtain ⟨D, hD⟩ : ∃ D : PlaneCoord → ℝ, D = fun z =>
      3 * ((if w = [] then a else 0) ^ 2 + (∑ r, β r ^ 2) * (∑ r, A r w z ^ 2) +
        (∑ p, γ p ^ 2) * ∑ p : Fin 2 × Fin n, A p.2 (w ++ [p.1]) z ^ 2) := ⟨_, rfl⟩
  have hDi : IntegrableOn D (disk 1) volume := by
    rw [hD]
    exact ((hca.add (hS1.const_mul _)).add (hS2.const_mul _)).const_mul 3
  have hle : ∀ z, Y w z ^ 2 ≤ D z := by
    intro z
    rw [hY, hD]
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ β (fun r => A r w z)
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ γ
      (fun p : Fin 2 × Fin n => A p.2 (w ++ [p.1]) z)
    have three : ∀ x y t : ℝ, (x + y + t) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + t ^ 2) := fun x y t => by
      nlinarith [sq_nonneg (x - y), sq_nonneg (y - t), sq_nonneg (x - t)]
    refine (three _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl h1) h2) (by norm_num)
  have hm : AEStronglyMeasurable (Y w) (volume.restrict (disk 1)) := by
    have e : Y w = fun z => (if w = [] then a else 0) + (∑ r, β r * A r w z) +
        ∑ p : Fin 2 × Fin n, γ p * A p.2 (w ++ [p.1]) z := funext (hY w)
    rw [e]
    refine (aestronglyMeasurable_const.add ?_).add ?_
    · exact Finset.aestronglyMeasurable_sum _ fun r _ =>
        aestronglyMeasurable_const.mul (fieldJets_aesm hk h r w (by omega))
    · exact Finset.aestronglyMeasurable_sum _ fun p _ =>
        aestronglyMeasurable_const.mul (fieldJets_aesm hk h p.2 (w ++ [p.1]) (by simp; omega))
  have hint : IntegrableOn (fun z => Y w z ^ 2) (disk 1) volume :=
    Integrable.mono' hDi (hm.pow 2) (Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle z)
  refine ⟨hint, (integral_mono hint hDi hle).trans ?_⟩
  have hI1 : ∫ z in disk 1, (∑ r, A r w z ^ 2) ≤ n * s ^ 2 := by
    rw [integral_finset_sum _ fun r _ => hi1 r]
    refine (Finset.sum_le_sum fun r _ => (hL2 r w (by omega)).2).trans (le_of_eq ?_)
    simp
  have hI2 : ∫ z in disk 1, (∑ p : Fin 2 × Fin n, A p.2 (w ++ [p.1]) z ^ 2) ≤
      (2 * n) * s ^ 2 := by
    rw [integral_finset_sum _ fun p _ => hi2 p]
    refine (Finset.sum_le_sum fun p _ => (hL2 p.2 _ (by simp; omega)).2).trans (le_of_eq ?_)
    simp
  have hIa : ∫ _ in disk 1, (if w = [] then a else 0) ^ 2 ≤
      α ^ 2 * (volume (disk 1)).toReal * s ^ 2 := by
    rw [setIntegral_const, smul_eq_mul]
    have h1 : (if w = [] then a else 0) ^ 2 ≤ (α * s) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left (abs_nonneg _) (ha' w) 2
    refine (mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg).trans (le_of_eq ?_)
    ring
  have e : ∫ z in disk 1, D z = 3 * ((∫ _ in disk 1, (if w = [] then a else 0) ^ 2) +
      (∑ r, β r ^ 2) * (∫ z in disk 1, ∑ r, A r w z ^ 2) +
      (∑ p, γ p ^ 2) * ∫ z in disk 1, ∑ p : Fin 2 × Fin n, A p.2 (w ++ [p.1]) z ^ 2) := by
    have hb1 := hS1.const_mul (∑ r, β r ^ 2)
    have hb2 := hS2.const_mul (∑ p, γ p ^ 2)
    have hab : IntegrableOn (fun z => (if w = [] then a else 0) ^ 2 +
        (∑ r, β r ^ 2) * ∑ r, A r w z ^ 2) (disk 1) volume := hca.add hb1
    rw [hD, integral_mul_left, integral_add hab hb2, integral_add hca hb1, integral_mul_left,
      integral_mul_left]
  rw [e]
  have hβ0 : 0 ≤ ∑ r, β r ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hγ0 : 0 ≤ ∑ p, γ p ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hIa
    (mul_le_mul_of_nonneg_left hI1 hβ0)) (mul_le_mul_of_nonneg_left hI2 hγ0))
    (by norm_num : (0 : ℝ) ≤ 3)) (le_of_eq ?_)
  ring

section

variable (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] (n : ℕ)

/-- Parameters, framed value and framed first derivative. -/
abbrev Val : Type := Q × ((Fin n → ℝ) × (PlaneCoord →L[ℝ] (Fin n → ℝ)))

abbrev valDim : ℕ := Module.finrank ℝ (Val Q n)

def valBasis : Basis (Fin (valDim Q n)) ℝ (Val Q n) := Module.finBasis ℝ (Val Q n)

def valEquiv : (Fin (valDim Q n) → ℝ) ≃L[ℝ] Val Q n :=
  (valBasis Q n).equivFun.symm.toContinuousLinearEquiv

def inQ (q : Q) : Val Q n := (q, 0)

def inA (r : Fin n) : Val Q n := (0, (Pi.single r 1, 0))

def inD (e : Fin 2) (r : Fin n) : Val Q n :=
  (0, (0, (EuclideanSpace.proj (𝕜 := ℝ) e).smulRight (Pi.single r 1)))

/-- The coefficients of the data and of their derivative words. -/
def dataY (q : Q) (A : Fin n → List (Fin 2) → PlaneCoord → ℝ)
    (c : Fin (valDim Q n)) (w : List (Fin 2)) (z : PlaneCoord) : ℝ :=
  (if w = [] then (valBasis Q n).coord c (inQ Q n q) else 0) +
    (∑ r, (valBasis Q n).coord c (inA Q n r) * A r w z) +
    ∑ e : Fin 2, ∑ r, (valBasis Q n).coord c (inD Q n e r) * A r (w ++ [e]) z

lemma val_decomp (q : Q) (a : Fin n → ℝ) (b : Fin 2 → Fin n → ℝ) :
    ((q, (a, ∑ e, (EuclideanSpace.proj (𝕜 := ℝ) e).smulRight (b e))) : Val Q n) =
      inQ Q n q + (∑ r, a r • inA Q n r) + ∑ e, ∑ r, b e r • inD Q n e r := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [inQ, inA, inD, Prod.fst_sum]
  · funext i
    simp [inQ, inA, inD, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  · refine ContinuousLinearMap.ext fun v => funext fun i => ?_
    simp [inQ, inA, inD, Prod.snd_sum, ContinuousLinearMap.sum_apply, Finset.sum_apply,
      Pi.single_apply, mul_comm]

lemma valEquiv_dataY (q : Q) (A : Fin n → List (Fin 2) → PlaneCoord → ℝ) (z : PlaneCoord) :
    valEquiv Q n (fun c => dataY Q n q A c [] z) =
      (q, ((fun r => A r [] z),
        ∑ e, (EuclideanSpace.proj (𝕜 := ℝ) e).smulRight (fun r => A r [e] z))) := by
  obtain ⟨V, hV⟩ : ∃ V : Val Q n, V = (q, ((fun r => A r [] z),
      ∑ e, (EuclideanSpace.proj (𝕜 := ℝ) e).smulRight (fun r => A r [e] z))) := ⟨_, rfl⟩
  rw [← hV]
  have h : (fun c => dataY Q n q A c [] z) = (valBasis Q n).equivFun V := by
    funext c
    show _ = (valBasis Q n).coord c V
    rw [hV, val_decomp]
    simp only [map_add, map_sum, _root_.map_smul, smul_eq_mul, dataY, if_true, List.nil_append]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun r _ => mul_comm _ _
    · exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun r _ => mul_comm _ _
  rw [h]
  exact (valBasis Q n).equivFun.symm_apply_apply V

lemma dataY_jets {k : ℕ} (hk : 6 ≤ k) {u : PlaneCoord → Fin n → ℝ}
    {A : Fin n → List (Fin 2) → PlaneCoord → ℝ} (h : FieldJets n k u A) (q : Q) :
    Jets (disk 2) (k - 1) (dataY Q n q A) := by
  have hU : IsOpen (disk 2) := isOpen_ball
  have hA : ∀ r (w : List (Fin 2)), w.length + 3 ≤ k → ContDiffOn ℝ 1 (A r w) (disk 2) := by
    intro r w hw
    rw [h.low r w (by omega)]
    exact_mod_cast dword_contDiffOn (h.smooth r) w 1 (by omega)
  refine ⟨fun c w hw => ?_, fun c w hw d z hz => ?_, fun c w hw d => ?_⟩
  · refine ContDiffOn.add (ContDiffOn.add contDiffOn_const ?_) ?_
    · exact ContDiffOn.sum fun r _ => contDiffOn_const.mul (hA r w (by omega))
    · exact ContDiffOn.sum fun e _ => ContDiffOn.sum fun r _ =>
        contDiffOn_const.mul (hA r (w ++ [e]) (by simp; omega))
  · have hdA : ∀ r (w' : List (Fin 2)), w'.length + 3 ≤ k →
        HasFDerivAt (A r w') (fderiv ℝ (A r w') z) z ∧
          fderiv ℝ (A r w') z (planeDir d) = A r (d :: w') z := by
      intro r w' hw'
      refine ⟨(((hA r w' hw').differentiableOn le_rfl).differentiableAt
        (hU.mem_nhds hz)).hasFDerivAt, ?_⟩
      rw [h.low r w' (by omega), h.low r (d :: w') (by simp; omega)]
      rfl
    have hsum : HasFDerivAt (dataY Q n q A c w)
        (0 + (∑ r, (valBasis Q n).coord c (inA Q n r) • fderiv ℝ (A r w) z) +
          ∑ e : Fin 2, ∑ r, (valBasis Q n).coord c (inD Q n e r) •
            fderiv ℝ (A r (w ++ [e])) z) z := by
      refine ((hasFDerivAt_const _ _).add (HasFDerivAt.sum fun r _ => ?_)).add
        (HasFDerivAt.sum fun e _ => HasFDerivAt.sum fun r _ => ?_)
      · exact (hdA r w (by omega)).1.const_mul _
      · exact (hdA r (w ++ [e]) (by simp; omega)).1.const_mul _
    rw [hsum.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply,
      ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, dataY,
      reduceCtorEq, if_false, List.cons_append]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun r _ => by rw [(hdA r w (by omega)).2]
    · exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun r _ => by
        rw [(hdA r (w ++ [e]) (by simp; omega)).2]
  · have hc := chartWeakDeriv_of_contDiffOn hU
      (f := fun _ => if w = [] then (valBasis Q n).coord c (inQ Q n q) else 0)
      contDiffOn_const d
    have h1 := chartWeakDeriv_finset_sum hU (v := planeDir d) Finset.univ
      (fun r x => (valBasis Q n).coord c (inA Q n r) * A r w x)
      (fun r x => (valBasis Q n).coord c (inA Q n r) * A r (d :: w) x)
      (fun r _ => chartWeakDeriv_const_mul hU _ (h.weak r w (by omega) d))
    have h2 := chartWeakDeriv_finset_sum hU (v := planeDir d) (Finset.univ : Finset (Fin 2))
      (fun e x => ∑ r, (valBasis Q n).coord c (inD Q n e r) * A r (w ++ [e]) x)
      (fun e x => ∑ r, (valBasis Q n).coord c (inD Q n e r) * A r (d :: (w ++ [e])) x)
      (fun e _ => chartWeakDeriv_finset_sum hU Finset.univ _ _ fun r _ =>
        chartWeakDeriv_const_mul hU _ (h.weak r (w ++ [e]) (by simp; omega) d))
    have h3 := chartWeakDeriv_add hU (planeDir d) (chartWeakDeriv_add hU (planeDir d) hc h1) h2
    refine chartWeakDeriv_congr hU (fun x _ => rfl) (fun x _ => ?_) h3
    simp [dataY]

lemma dataY_bounds : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (k : ℕ) (u : PlaneCoord → Fin n → ℝ)
    (A : Fin n → List (Fin 2) → PlaneCoord → ℝ) (q : Q) (s : ℝ), 6 ≤ k → FieldJets n k u A →
    0 ≤ s → ‖q‖ ≤ s →
    (∀ r w, w.length + 2 ≤ k → ∀ z ∈ disk 1, |A r w z| ≤ s) →
    (∀ r w, w.length ≤ k → IntegrableOn (fun z => A r w z ^ 2) (disk 1) volume ∧
      ∫ z in disk 1, A r w z ^ 2 ≤ s ^ 2) →
    Bounds (disk 1) (k - 1) (C₀ * s) (dataY Q n q A) := by
  obtain ⟨αL, hαL⟩ : ∃ αL : Fin (valDim Q n) → Q →L[ℝ] ℝ,
      ∀ c q, αL c q = (valBasis Q n).coord c (inQ Q n q) :=
    ⟨fun c => (((valBasis Q n).coord c).comp (LinearMap.inl ℝ Q _)).toContinuousLinearMap,
      fun c q => rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : Fin (valDim Q n) → Fin n → ℝ,
      β = fun c r => (valBasis Q n).coord c (inA Q n r) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin (valDim Q n) → Fin 2 × Fin n → ℝ,
      γ = fun c p => (valBasis Q n).coord c (inD Q n p.1 p.2) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Fin (valDim Q n) → ℝ,
      N = fun c => ‖αL c‖ + (∑ r, |β c r|) + ∑ p, |γ c p| := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Fin (valDim Q n) → ℝ, K = fun c =>
      3 * (‖αL c‖ ^ 2 * (volume (disk 1)).toReal + (∑ r, β c r ^ 2) * n +
        (∑ p, γ c p ^ 2) * (2 * n)) := ⟨_, rfl⟩
  have hN0 : ∀ c, 0 ≤ N c := fun c => by
    rw [hN]
    exact add_nonneg (add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hK0 : ∀ c, 0 ≤ K c := fun c => by
    rw [hK]
    exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg
      (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)
      (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)))
      (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))
  have hsumN : 0 ≤ ∑ c, N c := Finset.sum_nonneg fun c _ => hN0 c
  have hsumK : 0 ≤ ∑ c, K c := Finset.sum_nonneg fun c _ => hK0 c
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = 1 + (∑ c, N c) + ∑ c, K c := ⟨_, rfl⟩
  have hC1 : 1 ≤ C₀ := by linarith
  have hNC : ∀ c, N c ≤ C₀ := fun c => by
    have := Finset.single_le_sum (fun c _ => hN0 c) (Finset.mem_univ c)
    linarith
  have hKC : ∀ c, K c ≤ C₀ ^ 2 := fun c => by
    have h1 := Finset.single_le_sum (fun c _ => hK0 c) (Finset.mem_univ c)
    have h2 : C₀ ≤ C₀ ^ 2 := le_self_pow₀ hC1 two_ne_zero
    linarith
  refine ⟨C₀, hC1, fun k u A q s hk h hs hq hsup hL2 => ?_⟩
  have key : ∀ c,
      (∀ w, w.length + 3 ≤ k → ∀ z ∈ disk 1, |dataY Q n q A c w z| ≤ N c * s) ∧
      (∀ w, w.length + 1 ≤ k →
        IntegrableOn (fun z => dataY Q n q A c w z ^ 2) (disk 1) volume ∧
        ∫ z in disk 1, dataY Q n q A c w z ^ 2 ≤ K c * s ^ 2) := by
    intro c
    have ha : |(valBasis Q n).coord c (inQ Q n q)| ≤ ‖αL c‖ * s := by
      rw [← hαL, ← Real.norm_eq_abs]
      exact ((αL c).le_opNorm q).trans (mul_le_mul_of_nonneg_left hq (norm_nonneg _))
    have H := lin_bounds hk h hs hsup hL2 _ ‖αL c‖ (norm_nonneg _) ha (β c) (γ c)
      (dataY Q n q A c) (fun w z => by rw [hβ, hγ, Fintype.sum_prod_type]; rfl)
    rw [hN, hK]
    exact H
  refine ⟨fun c w hw z hz => ?_, fun c w hw => ?_, fun c w hw => ?_⟩
  · exact ((key c).1 w (by omega) z hz).trans (mul_le_mul_of_nonneg_right (hNC c) hs)
  · exact ((key c).2 w (by omega)).1
  · refine ((key c).2 w (by omega)).2.trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (hKC c) (sq_nonneg _)

end

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks
end
