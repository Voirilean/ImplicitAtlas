import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.Periodic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Estimate.Basic

/-!
# Solving the limit operator on the whole cylinder

For a periodic datum `g ∈ H^{k-1}` there is a periodic `u ∈ H^k` with `P_κ u = g` and
`‖u‖_{H^k} ≤ C ‖g‖_{H^{k-1}}` over one period (Pardon, arXiv:1309.2370v6, B.5.2 and C.4): the
Riesz representation theorem and the adjoint estimate give an `L²` solution, and the interior
estimate on translated discs gives the regularity.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
open ImplicitAtlas.Full.EL MeasureTheory Filter Set Matrix Metric KernelRange
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op (word_translate)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity (norm_eq_jet)
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Translations -/

theorem deriv_periodic_one {f : ℝ → ℝ} (hf : Function.Periodic f 1) (n : ℤ) (t : ℝ) :
    _root_.deriv f (t + n) = _root_.deriv f t := by
  have h : (fun x => f (x + n)) = f := funext fun x => by
    have := hf.int_mul n x
    rwa [mul_one] at this
  rw [← deriv_comp_add_const, h]

theorem adj_shift (L : EndLimit ι) (κ : ℝ) (h₁ : ∀ t, (L.a₁ t).det ≠ 0) (c : PlaneCoord)
    (n : ℤ) (hc : c 0 = n) (v : PlaneCoord → ι → ℝ) (y : PlaneCoord) :
    (adj (Dinf L κ)).applySmooth (fun z => v (z + c)) y =
      (adj (Dinf L κ)).applySmooth v (y + c) := by
  have e0 : (y + c : PlaneCoord) 0 = y 0 + n := by rw [← hc]; rfl
  have per : ∀ {f : ℝ → Matrix ι ι ℝ}, Function.Periodic f 1 → f (y 0 + n) = f (y 0) := by
    intro f hf
    have := hf.int_mul n (y 0)
    rwa [mul_one] at this
  have d : ∀ u : PlaneCoord, fderiv ℝ (fun z => v (z + c)) y u = fderiv ℝ v (y + c) u := by
    intro u
    rw [fderiv_comp_add_right]
  have m' : (Matrix.of fun i j => _root_.deriv (fun t => M0 L t j i) (y 0 + n)) =
      Matrix.of fun i j => _root_.deriv (fun t => M0 L t j i) (y 0) := by
    ext i j
    exact deriv_periodic_one (fun t => by
      have := periodic_M0 L t
      exact congrFun (congrFun this j) i) n (y 0)
  rw [adj_Dinf_apply L κ h₁, adj_Dinf_apply L κ h₁, e0, per (periodic_M0 L),
    per (periodic_N0 L κ), m']
  simp only [D0, D1, d]

theorem applySmooth_sum (P : ChartFirstOrder ι) {α : Type*} (s : Finset α)
    (v : α → PlaneCoord → ι → ℝ) (hv : ∀ a ∈ s, Differentiable ℝ (v a)) (y : PlaneCoord) :
    P.applySmooth (fun z => ∑ a ∈ s, v a z) y = ∑ a ∈ s, P.applySmooth (v a) y := by
  have d : fderiv ℝ (fun z => ∑ a ∈ s, v a z) y = ∑ a ∈ s, fderiv ℝ (v a) y :=
    fderiv_sum fun a ha => hv a ha y
  have ms : ∀ (M : Matrix ι ι ℝ) (f : α → ι → ℝ), M *ᵥ ∑ a ∈ s, f a = ∑ a ∈ s, M *ᵥ f a :=
    fun M f => map_sum M.mulVecLin f s
  simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, d,
    ContinuousLinearMap.sum_apply, ms, Finset.sum_add_distrib]
  rw [Finset.sum_comm]

theorem applySmooth_congr (P : ChartFirstOrder ι) {v w : PlaneCoord → ι → ℝ} {y : PlaneCoord}
    (h : v =ᶠ[𝓝 y] w) : P.applySmooth v y = P.applySmooth w y := by
  have h1 : v y = w y := h.eq_of_nhds
  have h2 : fderiv ℝ v y = fderiv ℝ w y := h.fderiv_eq
  simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, h1, h2]

/-- The single component test field. -/
def unit (b : ι) (φ : PlaneCoord → ℝ) (y : PlaneCoord) : ι → ℝ := fun i => if i = b then φ y else 0

theorem contDiff_unit (b : ι) {φ : PlaneCoord → ℝ} (hφ : ∀ m : ℕ, ContDiff ℝ m φ) (m : ℕ) :
    ContDiff ℝ m (unit b φ) := by
  refine contDiff_pi.2 fun i => ?_
  by_cases h : i = b
  · simp only [unit, if_pos h]
    exact hφ m
  · simp only [unit, if_neg h]
    exact contDiff_const

theorem tsupport_unit (b : ι) (φ : PlaneCoord → ℝ) : tsupport (unit b φ) ⊆ tsupport φ := by
  refine closure_mono fun y hy h0 => hy ?_
  funext i
  simp [unit, h0]

theorem adjointTest_unit {P : ChartFirstOrder ι} (hP : P.SmoothEllipticOn univ) (b : ι)
    {φ : PlaneCoord → ℝ} (hφ : ∀ m : ℕ, ContDiff ℝ m φ) :
    P.adjointTest b φ = (adj P).applySmooth (unit b φ) := by
  have h1 : P.adjointTest b φ = P.formalAdjoint (unit b φ) := by
    unfold ChartFirstOrder.adjointTest
    refine congrArg P.formalAdjoint ?_
    funext y i
    by_cases h : i = b <;> simp [unit, h]
  rw [h1]
  exact formalAdjoint_eq isOpen_univ hP (contDiff_unit b hφ) (subset_univ _)

/-! ### Integrability of periodic functions -/

theorem locInt_vec {f : PlaneCoord → ι → ℝ} (hm : ∀ i, AEStronglyMeasurable (fun y => f y i) volume)
    (hp : ∀ y, f (y + planeDir 0) = f y)
    (h : ∀ i, Memℒp (fun y => f y i) 2 (volume.restrict strip01)) :
    LocallyIntegrableOn f univ volume := by
  rw [locallyIntegrableOn_univ, locallyIntegrable_iff]
  intro K hK
  have : IsFiniteMeasure (volume.restrict K) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top
  have m : Memℒp f 2 (volume.restrict K) := memℒp_pi' fun i =>
    memℒp_bounded (hm i) (fun y => congrFun (hp y) i) (h i) hK.isBounded
  exact m.integrable one_le_two

theorem strip_add {c : PlaneCoord} (hc : c 0 = 0) :
    (fun y : PlaneCoord => y + c) ⁻¹' strip01 = strip01 := by
  ext y
  have e : (y + c : PlaneCoord) 0 = y 0 := by
    have : (y + c : PlaneCoord) 0 = y 0 + c 0 := rfl
    rw [this, hc, add_zero]
  simp only [mem_preimage, strip01, mem_setOf_eq, e]

theorem memℒp_shift {f : PlaneCoord → ℝ} (h : Memℒp f 2 (volume.restrict strip01)) {c : PlaneCoord}
    (hc : c 0 = 0) : Memℒp (fun y => f (y + c)) 2 (volume.restrict strip01) := by
  have mp : MeasurePreserving (fun y : PlaneCoord => y + c) (volume.restrict strip01)
      (volume.restrict strip01) := by
    have := (mp_add c).restrict_preimage measurableSet_strip01
    rwa [strip_add hc] at this
  exact h.comp_measurePreserving mp

/-! ### The weak equation -/

theorem weak_shift (L : EndLimit ι) (κ : ℝ) (h₁ : ∀ t, (L.a₁ t).det ≠ 0)
    (hP : (Dinf L κ).SmoothEllipticOn univ) {u g : PlaneCoord → ι → ℝ}
    (h : (Dinf L κ).WeakEquation univ u g) {c : PlaneCoord} (hc : c 0 = 0) :
    (Dinf L κ).WeakEquation univ (fun y => u (y + c)) (fun y => g (y + c)) := by
  have loc : ∀ f : PlaneCoord → ι → ℝ, LocallyIntegrableOn f univ volume →
      LocallyIntegrableOn (fun y => f (y + c)) univ volume := by
    intro f hf
    rw [locallyIntegrableOn_univ, locallyIntegrable_iff] at hf ⊢
    intro K hK
    have hK' : IsCompact ((fun y => y + c) '' K) := hK.image (continuous_add_right c)
    have emb : MeasurableEmbedding fun y : PlaneCoord => y + c :=
      (MeasurableEquiv.addRight c).measurableEmbedding
    have := ((mp_add c).integrableOn_comp_preimage emb (f := f)
      (s := (fun y => y + c) '' K)).2 (hf _ hK')
    exact this.mono_set (subset_preimage_image _ _)
  refine ⟨loc u h.1, loc g h.2.1, fun b φ hφ => ?_⟩
  set ψ : PlaneCoord → ℝ := fun z => φ (z + -c) with hψ
  have hψt : IsChartTestFunction univ ψ :=
    ⟨fun m => (hφ.1 m).comp (contDiff_id.add contDiff_const),
      hφ.2.1.comp_homeomorph (Homeomorph.addRight (-c)), subset_univ _⟩
  have h0 := h.2.2 b ψ hψt
  unfold ChartFirstOrder.defect nodeDefectPairing at h0 ⊢
  simp only [Measure.restrict_univ] at h0 ⊢
  have nc : (-c : PlaneCoord) 0 = ((0 : ℤ) : ℝ) := by
    have : (-c : PlaneCoord) 0 = -(c 0) := rfl
    rw [this, hc, neg_zero, Int.cast_zero]
  have key : ∀ z, (Dinf L κ).adjointTest b ψ z = (Dinf L κ).adjointTest b φ (z + -c) := by
    intro z
    rw [adjointTest_unit hP b hψt.1, adjointTest_unit hP b hφ.1]
    exact adj_shift L κ h₁ (-c) 0 nc (unit b φ) z
  have e1 : (∫ y, ∑ a, u (y + c) a * (Dinf L κ).adjointTest b φ y a) =
      ∫ z, ∑ a, u z a * (Dinf L κ).adjointTest b ψ z a := by
    rw [← integral_add_right_eq_self (fun z => ∑ a, u z a * (Dinf L κ).adjointTest b ψ z a) c]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [key, add_neg_cancel_right]
  have e2 : (∫ y, g (y + c) b * φ y) = ∫ z, g z b * ψ z := by
    rw [← integral_add_right_eq_self (fun z => g z b * ψ z) c]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hψ, add_neg_cancel_right]
  rw [e1, e2]
  exact h0

/-- The identity tested against periodic fields gives the weak equation on the plane. -/
theorem weak_of_periodic_tests (L : EndLimit ι) (κ : ℝ) (h₁ : ∀ t, (L.a₁ t).det ≠ 0)
    (hP : (Dinf L κ).SmoothEllipticOn univ) {u g : PlaneCoord → ι → ℝ}
    (um : ∀ i, AEStronglyMeasurable (fun y => u y i) volume)
    (up : ∀ y, u (y + planeDir 0) = u y)
    (u2 : ∀ i, Memℒp (fun y => u y i) 2 (volume.restrict strip01))
    (gm : ∀ i, AEStronglyMeasurable (fun y => g y i) volume)
    (gp : ∀ y, g (y + planeDir 0) = g y)
    (g2 : ∀ i, Memℒp (fun y => g y i) 2 (volume.restrict strip01))
    (rep : ∀ v : PlaneCoord → ι → ℝ, IsCyl v →
      (∑ i, ∫ y in strip01, u y i * (adj (Dinf L κ)).applySmooth v y i) =
        ∑ i, ∫ y in strip01, g y i * v y i) :
    (Dinf L κ).WeakEquation univ u g := by
  have lu := locInt_vec um up u2
  have lg := locInt_vec gm gp g2
  refine ⟨lu, lg, fun b φ hφ => ?_⟩
  obtain ⟨R, hR⟩ := hφ.2.1.isBounded.exists_norm_le
  set N : ℤ := ⌈|R|⌉ with hN
  have hRN : R ≤ N := (le_abs_self R).trans (Int.le_ceil _)
  have far : ∀ y : PlaneCoord, ∀ i : Fin 2, R < |y i| → y ∉ tsupport φ := by
    intro y i hy hm
    exact absurd ((abs_coord_le y i).trans (hR y hm)) (not_le.2 hy)
  have zphi : ∀ y : PlaneCoord, ∀ i : Fin 2, R < |y i| → φ y = 0 := fun y i hy =>
    image_eq_zero_of_nmem_tsupport (far y i hy)
  have c0 : ∀ (y : PlaneCoord) (n : ℤ), (y + (n : ℝ) • planeDir 0 : PlaneCoord) 0 = y 0 + n :=
    fun y n => coord_add_smul y n
  have c1 : ∀ (y : PlaneCoord) (n : ℤ), (y + (n : ℝ) • planeDir 0 : PlaneCoord) 1 = y 1 := by
    intro y n
    simp [planeDir, EuclideanSpace.single_apply]
  set ψ : PlaneCoord → ℝ := fun y => ∑' n : ℤ, φ (y + (n : ℝ) • planeDir 0) with hψ
  have loc : ∀ (a : ℝ) (t : Finset ℤ), (∀ n : ℤ, -R - a - 1 ≤ n → (n:ℝ) ≤ R - a + 1 → n ∈ t) →
      ∀ z : PlaneCoord, |z 0 - a| < 1 → ψ z = ∑ n ∈ t, φ (z + (n : ℝ) • planeDir 0) := by
    intro a t ht z hz
    refine tsum_eq_sum fun n hn => ?_
    by_contra h
    have h2 : |z 0 + n| ≤ R := by
      by_contra h3
      exact h (zphi _ 0 (by rw [c0]; exact not_le.1 h3))
    obtain ⟨h4, h5⟩ := abs_le.1 h2
    obtain ⟨h6, h7⟩ := abs_lt.1 hz
    exact hn (ht n (by linarith) (by linarith))
  have window : ∀ a : ℝ, ∃ t : Finset ℤ,
      ∀ n : ℤ, -R - a - 1 ≤ n → (n:ℝ) ≤ R - a + 1 → n ∈ t := by
    intro a
    refine ⟨Finset.Icc ⌊-R - a - 1⌋ ⌈R - a + 1⌉, fun n h1 h2 => Finset.mem_Icc.2 ⟨?_, ?_⟩⟩
    · exact_mod_cast (Int.floor_le _).trans h1
    · exact_mod_cast h2.trans (Int.le_ceil _)
  have ψs : ContDiff ℝ ∞ ψ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    obtain ⟨t, ht⟩ := window (y 0)
    have o : IsOpen {z : PlaneCoord | |z 0 - y 0| < 1} :=
      isOpen_lt ((continuous_coord 0).sub continuous_const).abs continuous_const
    have s : ContDiff ℝ ∞ fun z => ∑ n ∈ t, φ (z + (n : ℝ) • planeDir 0) :=
      ContDiff.sum fun n _ => (contDiff_infty.2 hφ.1).comp (contDiff_id.add contDiff_const)
    refine s.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [o.mem_nhds (show |y 0 - y 0| < 1 by simp)] with z hz
    exact loc (y 0) t ht z hz
  have ψp : ∀ y, ψ (y + planeDir 0) = ψ y := by
    intro y
    have e : ∀ n : ℤ, φ (y + planeDir 0 + (n : ℝ) • planeDir 0) =
        (fun m : ℤ => φ (y + (m : ℝ) • planeDir 0)) (Equiv.addRight (1:ℤ) n) := by
      intro n
      simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one, add_smul, one_smul]
      congr 1
      abel
    simp only [hψ, e]
    exact (Equiv.addRight (1:ℤ)).tsum_eq fun m : ℤ => φ (y + (m : ℝ) • planeDir 0)
  have ψz : ∀ y : PlaneCoord, R + 1 ≤ |y 1| → ψ y = 0 := by
    intro y hy
    simp only [hψ]
    have : ∀ n : ℤ, φ (y + (n : ℝ) • planeDir 0) = 0 := fun n =>
      zphi _ 1 (by rw [c1]; linarith)
    simp only [this, tsum_zero]
  set v : PlaneCoord → ι → ℝ := unit b ψ with hv
  have vc : IsCyl v := by
    refine ⟨contDiff_pi.2 fun i => ?_, fun y => ?_, R + 1, fun y hy => ?_⟩
    · by_cases h : i = b
      · simp only [hv, unit, if_pos h]
        exact ψs
      · simp only [hv, unit, if_neg h]
        exact contDiff_const
    · funext i
      simp only [hv, unit, ψp]
    · funext i
      simp [hv, unit, ψz y hy]
  have key := rep v vc
  have rhs : (∑ i, ∫ y in strip01, g y i * v y i) = ∫ y in strip01, g y b * ψ y := by
    rw [Finset.sum_eq_single b]
    · simp [hv, unit]
    · intro i _ hi
      simp [hv, unit, hi]
    · exact fun h => absurd (Finset.mem_univ b) h
  set A : PlaneCoord → ι → ℝ := (adj (Dinf L κ)).applySmooth (unit b φ) with hA
  have Ac : Continuous A :=
    continuous_applySmooth_of_support isOpen_univ (smoothElliptic_adj isOpen_univ hP)
      (contDiff_unit b hφ.1) (subset_univ _)
  have Az : ∀ y ∉ tsupport φ, A y = 0 := fun y hy =>
    support_applySmooth _ _ fun h => hy (tsupport_unit b φ h)
  have Acs : ∀ a, HasCompactSupport fun y => A y a := by
    intro a
    refine HasCompactSupport.intro (K := tsupport φ) hφ.2.1 fun y hy => ?_
    rw [Az y hy]
    rfl
  set t : Finset ℤ := Finset.Icc (-N - 3) (N + 3) with ht
  have tmem : ∀ y : PlaneCoord, |y 0| ≤ R → ⌊y 0⌋ ∈ t := by
    intro y hy
    obtain ⟨h1, h2⟩ := abs_le.1 hy
    refine Finset.mem_Icc.2 ⟨Int.le_floor.2 ?_, ?_⟩
    · push_cast
      linarith
    · have : (⌊y 0⌋ : ℝ) ≤ (N : ℝ) + 3 := by
        have := Int.floor_le (y 0)
        linarith
      exact_mod_cast this
  have tz : ∀ y : PlaneCoord, ⌊y 0⌋ ∉ t → y ∉ tsupport φ := by
    intro y hy hm
    refine hy (tmem y ?_)
    exact (abs_coord_le y 0).trans (hR y hm)
  have window' : ∀ a : ℝ, 0 ≤ a → a < 1 → ∀ n : ℤ, -R - a - 1 ≤ n → (n:ℝ) ≤ R - a + 1 → n ∈ t := by
    intro a ha ha' n h1 h2
    refine Finset.mem_Icc.2 ⟨?_, ?_⟩
    · have : (-(N:ℝ) - 3) ≤ n := by linarith
      exact_mod_cast this
    · have : (n:ℝ) ≤ (N : ℝ) + 3 := by linarith
      exact_mod_cast this
  have I1 : Integrable fun y => ∑ a, u y a * A y a := by
    refine integrable_finset_sum _ fun a _ => ?_
    have l : LocallyIntegrable (fun y => u y a) volume := locallyIntegrableOn_univ.1
      (locallyIntegrable_periodic (um a) (fun y => congrFun (up y) a) (u2 a))
    have := l.integrable_smul_right_of_hasCompactSupport ((continuous_apply a).comp Ac) (Acs a)
    simpa only [smul_eq_mul, Function.comp_apply] using this
  have I2 : Integrable fun y => g y b * φ y := by
    have l : LocallyIntegrable (fun y => g y b) volume := locallyIntegrableOn_univ.1
      (locallyIntegrable_periodic (gm b) (fun y => congrFun (gp y) b) (g2 b))
    have := l.integrable_smul_right_of_hasCompactSupport (hφ.1 0).continuous hφ.2.1
    simpa only [smul_eq_mul] using this
  have U1 := integral_unfold I1 t fun y hy => by
    simp only [Az y (tz y hy), Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have U2 := integral_unfold I2 t fun y hy => by
    rw [image_eq_zero_of_nmem_tsupport (tz y hy), mul_zero]
  have sumA : ∀ y ∈ strip01, ∀ a, ∑ n ∈ t, A (y + (n : ℝ) • planeDir 0) a =
      (adj (Dinf L κ)).applySmooth v y a := by
    intro y hy a
    have step : ∀ n : ℤ, A (y + (n : ℝ) • planeDir 0) =
        (adj (Dinf L κ)).applySmooth (fun z => unit b φ (z + (n : ℝ) • planeDir 0)) y := by
      intro n
      refine (adj_shift L κ h₁ ((n : ℝ) • planeDir 0) n ?_ (unit b φ) y).symm
      simp [planeDir, EuclideanSpace.single_apply]
    have d : ∀ n ∈ t, Differentiable ℝ fun z => unit b φ (z + (n : ℝ) • planeDir 0) := by
      intro n _
      exact ((contDiff_unit b hφ.1 1).differentiable le_rfl).comp
        (differentiable_id.add_const _)
    have o : IsOpen {z : PlaneCoord | |z 0 - y 0| < 1} :=
      isOpen_lt ((continuous_coord 0).sub continuous_const).abs continuous_const
    have germ : (fun z => ∑ n ∈ t, unit b φ (z + (n : ℝ) • planeDir 0)) =ᶠ[𝓝 y] v := by
      filter_upwards [o.mem_nhds (show |y 0 - y 0| < 1 by simp)] with z hz
      funext i
      rw [Finset.sum_apply]
      by_cases h : i = b
      · simp only [hv, unit, if_pos h]
        exact (loc (y 0) t (window' (y 0) hy.1 hy.2) z hz).symm
      · simp [hv, unit, h]
    rw [← applySmooth_congr _ germ, applySmooth_sum _ t _ d, Finset.sum_apply]
    exact Finset.sum_congr rfl fun n _ => congrFun (step n) a
  have lhs : (∫ y, ∑ a, u y a * A y a) =
      ∑ i, ∫ y in strip01, u y i * (adj (Dinf L κ)).applySmooth v y i := by
    have Av : ∀ i, Memℒp (fun y => (adj (Dinf L κ)).applySmooth v y i) 2
        (volume.restrict strip01) := by
      intro i
      have c : Continuous fun y => (adj (Dinf L κ)).applySmooth v y i := by
        have : (fun y => (adj (Dinf L κ)).applySmooth v y i) = fun y =>
            (-((M0 L (y 0))ᵀ *ᵥ D0 v y) - D1 v y + (N0 L κ (y 0))ᵀ *ᵥ v y -
              (Matrix.of fun i j => _root_.deriv (fun t => M0 L t j i) (y 0)) *ᵥ v y) i := by
          funext y
          rw [adj_Dinf_apply L κ h₁]
        rw [this]
        refine (continuous_apply i).comp ?_
        have d0 : Continuous (D0 v) := (contDiff_D v vc.smooth _).continuous
        have d1 : Continuous (D1 v) := (contDiff_D v vc.smooth _).continuous
        have m0 : ∀ i j, Continuous fun y : PlaneCoord => (M0 L (y 0))ᵀ i j := fun i j =>
          (continuous_M0 L h₁ j i).comp (continuous_coord 0)
        have n0 : ∀ i j, Continuous fun y : PlaneCoord => (N0 L κ (y 0))ᵀ i j := fun i j =>
          (continuous_N0 L κ h₁ j i).comp (continuous_coord 0)
        have m1 : ∀ i j, Continuous fun y : PlaneCoord =>
            (Matrix.of fun i j => _root_.deriv (fun t => M0 L t j i) (y 0)) i j := fun i j =>
          ((contDiff_M0 L h₁ j i).continuous_deriv (by simp)).comp (continuous_coord 0)
        exact (((cont_mulVec m0 d0).neg.sub d1).add (cont_mulVec n0 vc.smooth.continuous)).sub
          (cont_mulVec m1 vc.smooth.continuous)
      refine (memℒp_two_iff_integrable_sq c.aestronglyMeasurable).2 ?_
      refine integrableOn_strip_of_support (c.pow 2) (R := R + 2) fun y hy => ?_
      have z : (adj (Dinf L κ)).applySmooth v y = 0 := by
        have o : IsOpen {z : PlaneCoord | R + 1 < |z 1|} :=
          isOpen_lt continuous_const (continuous_coord 1).abs
        have h0 : v =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [o.mem_nhds (show R + 1 < |y 1| by linarith)] with z hz
          funext i
          simp [hv, unit, ψz z (le_of_lt hz)]
        rw [applySmooth_congr _ h0]
        simp [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet]
      simp [z]
    rw [U1, ← integral_finset_sum _ fun i _ => integrable_mul_L2 (u2 i) (Av i)]
    refine setIntegral_congr_fun measurableSet_strip01 fun y hy => ?_
    have pu : ∀ n : ℤ, u (y + (n : ℝ) • planeDir 0) = u y := fun n => periodic_int up n y
    simp only [pu]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum, sumA y hy a]
  have rhs' : (∫ y, g y b * φ y) = ∫ y in strip01, g y b * ψ y := by
    rw [U2]
    refine setIntegral_congr_fun measurableSet_strip01 fun y hy => ?_
    have pg : ∀ n : ℤ, g (y + (n : ℝ) • planeDir 0) = g y := fun n => periodic_int gp n y
    simp only [pg]
    rw [← Finset.mul_sum]
    congr 1
    exact (loc (y 0) t (window' (y 0) hy.1 hy.2) y (by simp)).symm
  unfold ChartFirstOrder.defect nodeDefectPairing
  simp only [Measure.restrict_univ]
  rw [adjointTest_unit hP b hφ.1, ← hA, lhs, rhs', key, rhs, sub_self]

/-! ### Norms -/

theorem lintegral_sq_eq {μ : Measure PlaneCoord} {f : PlaneCoord → ℝ} (hf : Memℒp f 2 μ) :
    ∫⁻ y, ‖f y‖ₑ ^ (2:ℝ) ∂μ = ENNReal.ofReal (∫ y, f y ^ 2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
    (Eventually.of_forall fun y => sq_nonneg _)]
  refine lintegral_congr fun y => ?_
  have e : ‖f y‖ₑ = ENNReal.ofReal |f y| := by
    rw [← Real.norm_eq_abs, ofReal_norm_eq_enorm]
  rw [e, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]

theorem lintegral_sq_lt_top {μ : Measure PlaneCoord} {f : PlaneCoord → ℝ} (hf : Memℒp f 2 μ) :
    ∫⁻ y, ‖f y‖ₑ ^ (2:ℝ) ∂μ < ⊤ := by
  rw [lintegral_sq_eq hf]
  exact ENNReal.ofReal_lt_top

theorem norm_sq_comp {μ : Measure PlaneCoord} (u : VecL2 ι μ) :
    ‖u‖ ^ 2 = ∑ i, ∫ y, comp' u y i ^ 2 ∂μ := by
  have e : u = vecLp (comp' u) (memℒp_comp' u) := by
    refine Lp.ext ?_
    filter_upwards [(memℒp_toE (memℒp_comp' u)).coeFn_toLp] with y hy
    rw [show (vecLp (comp' u) (memℒp_comp' u) : PlaneCoord → EuclideanSpace ℝ ι) y =
      toE (comp' u) y from hy]
    rfl
  conv_lhs => rw [e]
  exact norm_vecLp_sq _ _

theorem toReal_sqrt_sq {x : ℝ≥0∞} : ((x ^ (1 / (2:ℝ))).toReal) ^ 2 = x.toReal := by
  rw [← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, Real.sq_sqrt ENNReal.toReal_nonneg]

theorem sum_sq_bound {a b c : ι → ℝ} {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hc : ∀ i, 0 ≤ c i) (h : ∑ i, a i ≤ C * (∑ i, b i + ∑ i, c i)) :
    ∑ i, a i ^ 2 ≤ 2 * C ^ 2 * Fintype.card ι * (∑ i, b i ^ 2 + ∑ i, c i ^ 2) := by
  have h1 : ∑ i, a i ^ 2 ≤ (∑ i, a i) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => ha i
  have h2 : (∑ i, a i) ^ 2 ≤ (C * (∑ i, b i + ∑ i, c i)) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => ha i) h 2
  have h3 : (∑ i, b i) ^ 2 ≤ Fintype.card ι * ∑ i, b i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := b)
    simpa using this
  have h4 : (∑ i, c i) ^ 2 ≤ Fintype.card ι * ∑ i, c i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := c)
    simpa using this
  have h5 : (∑ i, b i + ∑ i, c i) ^ 2 ≤ 2 * ((∑ i, b i) ^ 2 + (∑ i, c i) ^ 2) := by
    nlinarith [sq_nonneg (∑ i, b i - ∑ i, c i)]
  calc ∑ i, a i ^ 2 ≤ C ^ 2 * (∑ i, b i + ∑ i, c i) ^ 2 := by
        rw [← mul_pow]
        exact h1.trans h2
    _ ≤ C ^ 2 * (2 * (Fintype.card ι * ∑ i, b i ^ 2 + Fintype.card ι * ∑ i, c i ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (h5.trans ?_) (sq_nonneg _)
        linarith
    _ = 2 * C ^ 2 * Fintype.card ι * (∑ i, b i ^ 2 + ∑ i, c i ^ 2) := by ring

/-- The sum over the discs centred at `(0, n)` is bounded by a multiple of one period. -/
theorem tsum_ball_le {f : PlaneCoord → ℝ≥0∞} (hf : Measurable f)
    (hp : ∀ y, f (y + planeDir 0) = f y) :
    ∑' n : ℤ, ∫⁻ y in ball (pt 0 n) 3, f y ≤ 42 * ∫⁻ y in strip01, f y := by
  set S : Finset ℤ := Finset.Icc (-3) 2 with hS
  set T : ℤ → Set PlaneCoord := fun n => {y | |y 1 - n| < 3} with hT
  have Tm : ∀ n, MeasurableSet (T n) := fun n =>
    (isOpen_lt ((continuous_coord 1).sub continuous_const).abs continuous_const).measurableSet
  have step : ∀ n : ℤ, ∫⁻ y in ball (pt 0 n) 3, f y ≤
      ∑ m ∈ S, ∫⁻ y in slab m, (T n).indicator f y := by
    intro n
    have sub : ball (pt 0 n) 3 ⊆ ⋃ m ∈ S, (slab m ∩ T n) := by
      intro y hy
      rw [mem_ball, dist_eq_norm] at hy
      have h0 : |y 0| < 3 := by
        have h := abs_coord_le (y - pt 0 n) 0
        have e : (y - pt 0 n : PlaneCoord) 0 = y 0 := by
          have : (y - pt 0 (n:ℝ) : PlaneCoord) 0 = y 0 - pt 0 (n:ℝ) 0 := rfl
          rw [this, pt_zero, sub_zero]
        rw [e] at h
        exact lt_of_le_of_lt h hy
      have h1 : |y 1 - n| < 3 := by
        have h := abs_coord_le (y - pt 0 n) 1
        have e : (y - pt 0 n : PlaneCoord) 1 = y 1 - n := by
          have : (y - pt 0 (n:ℝ) : PlaneCoord) 1 = y 1 - pt 0 (n:ℝ) 1 := rfl
          rw [this, pt_one]
        rw [e] at h
        exact lt_of_le_of_lt h hy
      obtain ⟨h2, h3⟩ := abs_lt.1 h0
      refine mem_biUnion (x := ⌊y 0⌋) (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨?_, ?_⟩)) ⟨rfl, h1⟩
      · refine Int.le_floor.2 ?_
        push_cast
        linarith
      · have : ⌊y 0⌋ < 3 := by
          refine Int.floor_lt.2 ?_
          push_cast
          exact h3
        omega
    have disj : Set.PairwiseDisjoint (↑S) fun m => slab m ∩ T n := fun a _ b _ hab =>
      Set.disjoint_left.2 fun y ha hb => hab (ha.1.symm.trans hb.1)
    refine (lintegral_mono_set sub).trans (le_of_eq ?_)
    rw [lintegral_biUnion_finset disj fun m _ => (measurableSet_slab m).inter (Tm n)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [lintegral_indicator (Tm n), Measure.restrict_restrict (Tm n), inter_comm]
  have count : ∀ y, ∑' n : ℤ, (T n).indicator f y ≤ 7 * f y := by
    intro y
    have z : ∀ n ∉ Finset.Icc (⌊y 1⌋ - 3) (⌊y 1⌋ + 3), (T n).indicator f y = 0 := by
      intro n hn
      refine indicator_of_not_mem (fun h => hn ?_) _
      obtain ⟨h1, h2⟩ := abs_lt.1 (show |y 1 - n| < 3 from h)
      have a := Int.floor_le (y 1)
      have b := Int.lt_floor_add_one (y 1)
      refine Finset.mem_Icc.2 ⟨?_, ?_⟩
      · have : (⌊y 1⌋ : ℝ) - 3 < n + 1 := by linarith
        have : ⌊y 1⌋ - 3 < n + 1 := by exact_mod_cast this
        omega
      · have : (n : ℝ) < ⌊y 1⌋ + 4 := by linarith
        have : n < ⌊y 1⌋ + 4 := by exact_mod_cast this
        omega
    rw [tsum_eq_sum z]
    refine (Finset.sum_le_card_nsmul _ _ (f y) fun n _ => indicator_le_self _ _ _).trans ?_
    have card : (Finset.Icc (⌊y 1⌋ - 3) (⌊y 1⌋ + 3)).card = 7 := by
      rw [Int.card_Icc]
      omega
    rw [card, nsmul_eq_mul]
    norm_num
  calc ∑' n : ℤ, ∫⁻ y in ball (pt 0 n) 3, f y
      ≤ ∑' n : ℤ, ∑ m ∈ S, ∫⁻ y in slab m, (T n).indicator f y := ENNReal.tsum_le_tsum step
    _ = ∑ m ∈ S, ∑' n : ℤ, ∫⁻ y in slab m, (T n).indicator f y :=
        tsum_sum fun _ _ => ENNReal.summable
    _ = ∑ m ∈ S, ∫⁻ y in slab m, ∑' n : ℤ, (T n).indicator f y := by
        refine Finset.sum_congr rfl fun m _ => ?_
        exact (lintegral_tsum fun n => (hf.indicator (Tm n)).aemeasurable).symm
    _ ≤ ∑ m ∈ S, 7 * ∫⁻ y in strip01, f y := by
        refine Finset.sum_le_sum fun m _ => ?_
        refine (lintegral_mono fun y => count y).trans ?_
        rw [lintegral_const_mul _ hf, lintegral_slab hp]
    _ = 42 * ∫⁻ y in strip01, f y := by
        have card : S.card = 6 := by rw [hS]; rfl
        rw [Finset.sum_const, card, nsmul_eq_mul, ← mul_assoc]
        norm_num

/-! ### Jets -/

theorem word_aesm {w : List PlaneCoord} {f G : PlaneCoord → ℝ} (h : chartWeakDerivWord univ w f G)
    (hf : AEStronglyMeasurable f volume) : AEStronglyMeasurable G volume := by
  cases w with
  | nil =>
      have e : f =ᵐ[volume] G := by
        have h' : f =ᵐ[volume.restrict univ] G := h
        rwa [Measure.restrict_univ] at h'
      exact hf.congr e
  | cons v w =>
      obtain ⟨m, _, hd⟩ := h
      exact (locallyIntegrableOn_univ.1 hd.2.1).aestronglyMeasurable

theorem word_periodic {w : List PlaneCoord} {f G : PlaneCoord → ℝ}
    (h : chartWeakDerivWord univ w f G) (hf : ∀ y, f (y + planeDir 0) = f y) :
    (fun y => G (y + planeDir 0)) =ᵐ[volume] G := by
  have h' := word_translate isOpen_univ (planeDir 0) (fun _ => by simp) w h
  rw [show (fun x => f (x + planeDir 0)) = f from funext hf] at h'
  have := weakWordUnique_ae univ isOpen_univ _ _ _ _ _ EventuallyEq.rfl h' h
  rwa [Measure.restrict_univ] at this

/-! ### The solution -/

set_option maxHeartbeats 2000000 in
/-- **Solvability of the limit operator on the cylinder** with estimates. -/
theorem cylinder_solve (D : CylindricalEllipticData ι) (k : ℕ) (δb δm : ℝ)
    (hD : D.Admissible k δb δm) (e : D.E) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : PlaneCoord → ι → ℝ, (∀ y, g (y + planeDir 0) = g y) →
      (∀ i, AEStronglyMeasurable (fun y => g y i) volume) →
      ∀ G : ι → ℕ × ℕ → PlaneCoord → ℝ,
      (∀ i, ∀ ab ∈ chartMultiIndices (k - 1),
        chartWeakDerivWord univ (chartDirectionWord ab) (fun y => g y i) (G i ab) ∧
          Memℒp (G i ab) 2 (volume.restrict strip01)) →
      ∃ (u : PlaneCoord → ι → ℝ) (H : ι → ℕ × ℕ → PlaneCoord → ℝ),
        (∀ y, u (y + planeDir 0) = u y) ∧
        (Dinf (D.endData e).limit (σ * D.endWeight δb δm e)).WeakEquation univ u g ∧
        (∀ i, ∀ ab ∈ chartMultiIndices k,
          chartWeakDerivWord univ (chartDirectionWord ab) (fun y => u y i) (H i ab)) ∧
        ∑ i, ∑ ab ∈ chartMultiIndices k, ∫⁻ y in strip01, ‖H i ab y‖ₑ ^ (2:ℝ) ≤
          C * ∑ i, ∑ ab ∈ chartMultiIndices (k - 1), ∫⁻ y in strip01, ‖G i ab y‖ₑ ^ (2:ℝ) := by
  classical
  have hk6 : 6 ≤ k := hD.order
  obtain ⟨h₁, -, -⟩ := end_circle D k δb δm hD e σ hσ
  have hell := (hD.ends e).limit_elliptic
  obtain ⟨K, hK0, hK⟩ := adjoint_estimate D k δb δm hD e σ hσ
  set L := (D.endData e).limit with hL
  set κ := σ * D.endWeight δb δm e with hκ
  have hP : (Dinf L κ).SmoothEllipticOn univ :=
    smoothElliptic_Dinf L κ h₁ fun t ξ h => by
      rw [add_comm]
      exact hell t ξ h
  have rc : ∀ (p : PlaneCoord) (r R : ℝ), 0 < r → r < R → IsChartRelCompact (ball p r) (ball p R) := by
    intro p r R hr hrR
    refine ⟨?_, ?_⟩ <;> rw [closure_ball p hr.ne']
    · exact isCompact_closedBall _ _
    · exact closedBall_subset_ball hrR
  have rcu : ∀ (p : PlaneCoord) (R : ℝ), 0 < R → IsChartRelCompact (ball p R) univ := by
    intro p R hR
    refine ⟨?_, subset_univ _⟩
    rw [closure_ball p hR.ne']
    exact isCompact_closedBall _ _
  have interior := fun p : PlaneCoord =>
    XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.chartInteriorEstimate (Dinf L κ) univ
      isOpen_univ hP k (by omega) (ball p 2) (ball p 3) isOpen_ball isOpen_ball
      (rc p 2 3 two_pos (by norm_num)) (rcu p 3 three_pos)
  obtain ⟨C₂, hC₂, est⟩ := interior 0
  set C₁ : ℝ := Real.sqrt (Fintype.card ι * K) with hC₁
  have hC₁0 : 0 ≤ C₁ := Real.sqrt_nonneg _
  set M : ℝ := 2 * C₂ ^ 2 * Fintype.card ι with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨ENNReal.ofReal M * 42 * (ENNReal.ofReal (C₁ ^ 2) + 1), ?_, fun g gp gm G hG => ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num))
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩)
  set μs := volume.restrict strip01 with hμs
  have h00 : ∀ n : ℕ, (0, 0) ∈ chartMultiIndices n := fun n => by
    simp [chartMultiIndices]
  have g00 : ∀ i, (fun y => g y i) =ᵐ[volume] G i (0, 0) := by
    intro i
    have h : (fun y => g y i) =ᵐ[volume.restrict univ] G i (0, 0) := (hG i (0,0) (h00 _)).1
    rwa [Measure.restrict_univ] at h
  have g2 : ∀ i, Memℒp (fun y => g y i) 2 μs := fun i =>
    (hG i (0,0) (h00 _)).2.ae_eq (ae_restrict_of_ae (g00 i).symm)
  -- periodic representatives of the jet of the datum
  set G' : ι → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y => G i ab (fold y) with hG'
  have G'e : ∀ i, ∀ ab ∈ chartMultiIndices (k-1), G' i ab =ᵐ[volume] G i ab := by
    intro i ab hab
    exact fold_ae (word_periodic (hG i ab hab).1 fun y => congrFun (gp y) i)
  have G'p : ∀ i ab y, G' i ab (y + planeDir 0) = G' i ab y := fun i ab y => by
    simp only [hG', fold_add_period]
  have G'm : ∀ i, ∀ ab ∈ chartMultiIndices (k-1), AEStronglyMeasurable (G' i ab) volume :=
    fun i ab hab => (word_aesm (hG i ab hab).1 (gm i)).congr (G'e i ab hab).symm
  have G'2 : ∀ i, ∀ ab ∈ chartMultiIndices (k-1), Memℒp (G' i ab) 2 μs := fun i ab hab =>
    (hG i ab hab).2.ae_eq (ae_restrict_of_ae (G'e i ab hab).symm)
  -- the `L²` solution
  set F : VecL2 ι μs := vecLp g g2 with hF
  have vm : ∀ v : cylFields ι, ∀ i, Memℒp (fun y => (v.1) y i) 2 μs := by
    intro v i
    have vc : IsCyl v.1 := v.2
    have c : Continuous fun y => v.1 y i := (continuous_apply i).comp vc.smooth.continuous
    obtain ⟨R, hR⟩ := vc.support
    refine (memℒp_two_iff_integrable_sq c.aestronglyMeasurable).2 ?_
    refine integrableOn_strip_of_support (c.pow 2) (R := R) fun y hy => ?_
    simp [hR y hy]
  have Am : ∀ v : cylFields ι, ∀ i, Memℒp (fun y => (adj (Dinf L κ)).applySmooth v.1 y i) 2 μs := by
    intro v i
    have vc : IsCyl v.1 := v.2
    have c : Continuous fun y => (adj (Dinf L κ)).applySmooth v.1 y i :=
      (continuous_apply i).comp (continuous_applySmooth_of_support isOpen_univ
        (smoothElliptic_adj isOpen_univ hP) (fun m => contDiff_infty.1 vc.smooth m)
        (subset_univ _))
    obtain ⟨R, hR⟩ := vc.support
    refine (memℒp_two_iff_integrable_sq c.aestronglyMeasurable).2 ?_
    refine integrableOn_strip_of_support (c.pow 2) (R := R + 1) fun y hy => ?_
    have o : IsOpen {z : PlaneCoord | R < |z 1|} :=
      isOpen_lt continuous_const (continuous_coord 1).abs
    have h0 : v.1 =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [o.mem_nhds (show R < |y 1| by linarith)] with z hz
      exact hR z (le_of_lt hz)
    have z : (adj (Dinf L κ)).applySmooth v.1 y = 0 := by
      rw [applySmooth_congr _ h0]
      simp [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet]
    simp [z]
  have dif : ∀ v : cylFields ι, Differentiable ℝ v.1 := fun v =>
    (IsCyl.smooth v.2).differentiable (by simp)
  let Φ : cylFields ι →ₗ[ℝ] VecL2 ι μs :=
    { toFun := fun v => vecLp _ (Am v)
      map_add' := fun v w => by
        change (memℒp_toE (Am (v + w))).toLp _ =
          (memℒp_toE (Am v)).toLp _ + (memℒp_toE (Am w)).toLp _
        rw [← Memℒp.toLp_add]
        refine Memℒp.toLp_congr _ _ (Eventually.of_forall fun y => ?_)
        change toE ((adj (Dinf L κ)).applySmooth (v.1 + w.1)) y =
          toE ((adj (Dinf L κ)).applySmooth v.1) y + toE ((adj (Dinf L κ)).applySmooth w.1) y
        unfold toE
        rw [applySmooth_add _ (dif v) (dif w), Pi.add_apply, map_add]
      map_smul' := fun c v => by
        change (memℒp_toE (Am (c • v))).toLp _ = c • (memℒp_toE (Am v)).toLp _
        rw [← Memℒp.toLp_const_smul]
        refine Memℒp.toLp_congr _ _ (Eventually.of_forall fun y => ?_)
        change toE ((adj (Dinf L κ)).applySmooth (c • v.1)) y =
          c • toE ((adj (Dinf L κ)).applySmooth v.1) y
        unfold toE
        rw [applySmooth_smul _ _ (dif v), Pi.smul_apply, _root_.map_smul] }
  let Λ : cylFields ι →ₗ[ℝ] ℝ :=
    { toFun := fun v => ⟪F, vecLp v.1 (vm v)⟫
      map_add' := fun v w => by
        have e : vecLp (v + w).1 (vm (v + w)) = vecLp v.1 (vm v) + vecLp w.1 (vm w) := by
          unfold vecLp
          rw [← Memℒp.toLp_add]
          refine Memℒp.toLp_congr _ _ (Eventually.of_forall fun y => ?_)
          change toE (v.1 + w.1) y = toE v.1 y + toE w.1 y
          unfold toE
          rw [Pi.add_apply, map_add]
        change ⟪F, vecLp (v + w).1 (vm (v + w))⟫ =
          ⟪F, vecLp v.1 (vm v)⟫ + ⟪F, vecLp w.1 (vm w)⟫
        rw [e, inner_add_right]
      map_smul' := fun c v => by
        have e : vecLp (c • v).1 (vm (c • v)) = c • vecLp v.1 (vm v) := by
          unfold vecLp
          rw [← Memℒp.toLp_const_smul]
          refine Memℒp.toLp_congr _ _ (Eventually.of_forall fun y => ?_)
          change toE (c • v.1) y = c • toE v.1 y
          unfold toE
          rw [Pi.smul_apply, _root_.map_smul]
        change ⟪F, vecLp (c • v).1 (vm (c • v))⟫ = c * ⟪F, vecLp v.1 (vm v)⟫
        rw [e, inner_smul_right] }
  have est1 : ∀ v : cylFields ι, ‖vecLp v.1 (vm v)‖ ≤ C₁ * ‖Φ v‖ := by
    intro v
    have vc : IsCyl v.1 := v.2
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC₁0 (norm_nonneg _))).1 ?_
    rw [mul_pow, hC₁, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hK0)]
    change _ ≤ _ * ‖vecLp _ (Am v)‖ ^ 2
    rw [norm_vecLp_sq, norm_vecLp_sq]
    set P : PlaneCoord → ι → ℝ := (adj (Dinf L κ)).applySmooth v.1 with hPd
    have iv : ∀ i, Integrable (fun y => v.1 y i ^ 2) μs := fun i => (vm v i).integrable_sq
    have iP : ∀ i, Integrable (fun y => P y i ^ 2) μs := fun i => (Am v i).integrable_sq
    have inorm : Integrable (fun y => ‖v.1 y‖ ^ 2) μs := IsCyl.integrable_sq vc
    have h1 : ∑ i, ∫ y, v.1 y i ^ 2 ∂μs ≤ Fintype.card ι * ∫ y, ‖v.1 y‖ ^ 2 ∂μs := by
      have : ∀ i, ∫ y, v.1 y i ^ 2 ∂μs ≤ ∫ y, ‖v.1 y‖ ^ 2 ∂μs := by
        intro i
        refine integral_mono (iv i) inorm fun y => ?_
        have h := norm_le_pi_norm (v.1 y) i
        rw [Real.norm_eq_abs] at h
        calc v.1 y i ^ 2 = |v.1 y i| ^ 2 := (sq_abs _).symm
          _ ≤ ‖v.1 y‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      refine (Finset.sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have h2 : ∫ y, ‖P y‖ ^ 2 ∂μs ≤ ∑ i, ∫ y, P y i ^ 2 ∂μs := by
      rw [← integral_finset_sum _ fun i _ => iP i]
      refine integral_mono_of_nonneg (Eventually.of_forall fun y => sq_nonneg _)
        (integrable_finset_sum _ fun i _ => iP i) (Eventually.of_forall fun y => ?_)
      have h := sq_norm_le_dot (P y)
      simpa only [dotProduct, ← sq] using h
    calc ∑ i, ∫ y, v.1 y i ^ 2 ∂μs ≤ Fintype.card ι * ∫ y, ‖v.1 y‖ ^ 2 ∂μs := h1
      _ ≤ Fintype.card ι * (K * ∑ i, ∫ y, P y i ^ 2 ∂μs) :=
          mul_le_mul_of_nonneg_left ((hK _ vc).trans (mul_le_mul_of_nonneg_left h2 hK0))
            (Nat.cast_nonneg _)
      _ = Fintype.card ι * K * ∑ i, ∫ y, P y i ^ 2 ∂μs := by ring
  have hΛ : ∀ v, |Λ v| ≤ ‖F‖ * C₁ * ‖Φ v‖ := fun v => by
    refine (abs_real_inner_le_norm F (vecLp v.1 (vm v))).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (est1 v) (norm_nonneg _)
  obtain ⟨us, hus, hrep⟩ := exists_riesz Φ Λ (mul_nonneg (norm_nonneg F) hC₁0) hΛ
  set u : PlaneCoord → ι → ℝ := fun y i => comp' us (fold y) i with hu
  have up : ∀ y, u (y + planeDir 0) = u y := fun y => by
    simp only [hu, fold_add_period]
  have compm : ∀ i, Measurable fun y => comp' us y i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).continuous.measurable.comp
      (Lp.stronglyMeasurable us).measurable
  have um : ∀ i, Measurable fun y => u y i := fun i => (compm i).comp measurable_fold
  have uev : ∀ i, (fun y => u y i) =ᵐ[μs] fun y => comp' us y i := by
    intro i
    refine (ae_restrict_iff' measurableSet_strip01).2 (Eventually.of_forall fun y hy => ?_)
    simp only [hu, fold_of_mem_strip hy]
  have u2 : ∀ i, Memℒp (fun y => u y i) 2 μs := fun i =>
    (memℒp_comp' us i).ae_eq (uev i).symm
  have weak : (Dinf L κ).WeakEquation univ u g := by
    refine weak_of_periodic_tests L κ h₁ hP (fun i => (um i).aestronglyMeasurable) up u2 gm gp g2
      fun v hv => ?_
    have h := hrep ⟨v, hv⟩
    change ⟪us, vecLp _ (Am ⟨v, hv⟩)⟫ = ⟪F, vecLp v (vm ⟨v, hv⟩)⟫ at h
    rw [inner_vecLp, inner_vecLp] at h
    have l : ∀ i, ∫ y in strip01, u y i * (adj (Dinf L κ)).applySmooth v y i =
        ∫ y, comp' us y i * (adj (Dinf L κ)).applySmooth v y i ∂μs := by
      intro i
      refine integral_congr_ae ?_
      filter_upwards [uev i] with y hy
      rw [hy]
    have r : ∀ i, ∫ y in strip01, g y i * v y i = ∫ y, comp' F y i * v y i ∂μs := by
      intro i
      refine integral_congr_ae ?_
      filter_upwards [(memℒp_toE g2).coeFn_toLp] with y hy
      have e : comp' F y i = g y i := by
        have := congrArg (fun z : EuclideanSpace ℝ ι => z i) hy
        exact this
      rw [e]
    simp only [l, r]
    exact h
  -- local jets of the solution
  have gtr : ∀ i, ∀ ab ∈ chartMultiIndices (k-1), ∀ (c : PlaneCoord), c 0 = 0 →
      ∀ p : PlaneCoord,
      chartWeakDerivWord (ball p 3) (chartDirectionWord ab) (fun y => g (y + c) i)
        (fun y => G' i ab (y + c)) ∧ Memℒp (fun y => G' i ab (y + c)) 2
          (volume.restrict (ball p 3)) := by
    intro i ab hab c hc p
    have w0 := word_translate isOpen_univ c (fun _ => by simp) _ (hG i ab hab).1
    have w1 := word_restrict isOpen_univ isOpen_ball (subset_univ (ball p 3)) _ _ _ w0
    have eq : (fun y => G i ab (y + c)) =ᵐ[volume.restrict (ball p 3)] fun y => G' i ab (y + c) :=
      ae_restrict_of_ae (ae_comp_add (G'e i ab hab).symm c)
    have per : ∀ y, G' i ab (y + planeDir 0 + c) = G' i ab (y + c) := fun y => by
      rw [add_right_comm, G'p]
    refine ⟨?_, memℒp_bounded ((G'm i ab hab).comp_quasiMeasurePreserving
      (mp_add c).quasiMeasurePreserving) per (memℒp_shift (G'2 i ab hab) hc) isBounded_ball⟩
    have := word_target w1 eq
    exact this
  have utr : ∀ i, ∀ c : PlaneCoord, c 0 = 0 → ∀ p : PlaneCoord,
      Memℒp (fun y => u (y + c) i) 2 (volume.restrict (ball p 3)) := by
    intro i c hc p
    have per : ∀ y, u (y + planeDir 0 + c) i = u (y + c) i := fun y => by
      rw [add_right_comm, up]
    exact memℒp_bounded ((um i).comp (measurable_id.add_const c)).aestronglyMeasurable per
      (memℒp_shift (u2 i) hc) isBounded_ball
  have hyps : ∀ c : PlaneCoord, c 0 = 0 → ∀ p : PlaneCoord,
      IsChartSobolevVec (ball p 3) 0 2 (fun y => u (y + c)) ∧
      IsChartSobolevVec (ball p 3) (k-1) 2 (fun y => g (y + c)) := by
    intro c hc p
    refine ⟨fun i => ⟨fun _ y => u (y + c) i, fun ab hab => ?_⟩, fun i => ?_⟩
    · have : ab = (0,0) := by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range] at hab
        ext <;> omega
      subst this
      exact ⟨EventuallyEq.rfl, utr i c hc p⟩
    · exact ⟨fun ab y => G' i ab (y + c), fun ab hab => gtr i ab hab c hc p⟩
  have z0 : (0 : PlaneCoord) 0 = 0 := rfl
  have loc : ∀ p : PlaneCoord, IsChartSobolevVec (ball p 2) k 2 u := by
    intro p
    obtain ⟨C, _, h⟩ := interior p
    have h' := hyps 0 z0 p
    simp only [add_zero] at h'
    exact (h u g (weakEquation_mono _ isOpen_univ (subset_univ _) weak) h'.1 h'.2).1
  -- glue them
  set V : ℤ × ℤ → Set PlaneCoord := fun a => ball (pt a.1 a.2) 2 with hV
  have cov : ∀ y : PlaneCoord, ∃ a, y ∈ V a := by
    intro y
    refine ⟨(⌊y 0⌋, ⌊y 1⌋), ?_⟩
    simp only [hV, mem_ball, dist_eq_norm]
    refine (sq_lt_sq₀ (norm_nonneg _) two_pos.le).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have a0 : (y - pt ⌊y 0⌋ ⌊y 1⌋ : PlaneCoord) 0 = Int.fract (y 0) := by
      have : (y - pt (⌊y 0⌋:ℝ) (⌊y 1⌋:ℝ) : PlaneCoord) 0 =
          y 0 - pt (⌊y 0⌋:ℝ) (⌊y 1⌋:ℝ) 0 := rfl
      rw [this, pt_zero]
      rfl
    have a1 : (y - pt ⌊y 0⌋ ⌊y 1⌋ : PlaneCoord) 1 = Int.fract (y 1) := by
      have : (y - pt (⌊y 0⌋:ℝ) (⌊y 1⌋:ℝ) : PlaneCoord) 1 =
          y 1 - pt (⌊y 0⌋:ℝ) (⌊y 1⌋:ℝ) 1 := rfl
      rw [this, pt_one]
      rfl
    rw [a0, a1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have b0 := Int.fract_nonneg (y 0)
    have b1 := Int.fract_nonneg (y 1)
    have c0 := Int.fract_lt_one (y 0)
    have c1 := Int.fract_lt_one (y 1)
    nlinarith
  have glue : ∀ i, ∀ ab ∈ chartMultiIndices k, ∃ H,
      chartWeakDerivWord univ (chartDirectionWord ab) (fun y => u y i) H := by
    intro i ab hab
    have : ∀ a : ℤ × ℤ, ∃ H, chartWeakDerivWord (V a) (chartDirectionWord ab)
        (fun y => u y i) H := by
      intro a
      obtain ⟨J, hJ⟩ := loc (pt a.1 a.2) i
      exact ⟨J ab, (hJ ab hab).1⟩
    choose J hJ using this
    obtain ⟨H, hH, -⟩ := glue_word V (fun _ => isOpen_ball) cov _ _ J hJ
    exact ⟨H, hH⟩
  choose! H hH using glue
  set H' : ι → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y =>
    if h : AEMeasurable (H i ab) volume then h.mk (H i ab) (fold y) else 0 with hH'
  have Hm : ∀ i, ∀ ab ∈ chartMultiIndices k, AEMeasurable (H i ab) volume := fun i ab hab =>
    (word_aesm (hH i ab hab) (um i).aestronglyMeasurable).aemeasurable
  have H'm : ∀ i ab, Measurable (H' i ab) := by
    intro i ab
    by_cases h : AEMeasurable (H i ab) volume
    · simp only [hH', dif_pos h]
      exact h.measurable_mk.comp measurable_fold
    · simp only [hH', dif_neg h]
      exact measurable_const
  have H'p : ∀ i ab y, H' i ab (y + planeDir 0) = H' i ab y := fun i ab y => by
    simp only [hH', fold_add_period]
  have H'e : ∀ i, ∀ ab ∈ chartMultiIndices k, H' i ab =ᵐ[volume] H i ab := by
    intro i ab hab
    have h := Hm i ab hab
    have per := word_periodic (hH i ab hab) fun y => congrFun (up y) i
    have e : H' i ab = fun y => h.mk (H i ab) (fold y) := by
      funext y
      simp only [hH', dif_pos h]
    rw [e]
    exact (ae_fold h.ae_eq_mk.symm).trans (fold_ae per)
  refine ⟨u, H', up, weak, fun i ab hab => word_target (hH i ab hab) (by
    rw [Measure.restrict_univ]
    exact (H'e i ab hab).symm), ?_⟩
  -- the bound
  set c : ℤ → PlaneCoord := fun n => pt 0 n with hc
  have c00 : ∀ n, c n 0 = 0 := fun n => pt_zero _ _
  set NG : ℝ≥0∞ := ∑ i, ∑ ab ∈ chartMultiIndices (k - 1), ∫⁻ y in strip01, ‖G i ab y‖ₑ ^ (2:ℝ)
    with hNG
  set fu : ι → PlaneCoord → ℝ≥0∞ := fun i y => ‖u y i‖ₑ ^ (2:ℝ) with hfu
  set fg : ι → ℕ × ℕ → PlaneCoord → ℝ≥0∞ := fun i ab y => ‖G' i ab y‖ₑ ^ (2:ℝ) with hfg
  have shiftl : ∀ (f : PlaneCoord → ℝ≥0∞) (n : ℤ) (r : ℝ),
      ∫⁻ y in ball (0:PlaneCoord) r, f (y + c n) = ∫⁻ y in ball (c n) r, f y := by
    intro f n r
    have emb : MeasurableEmbedding fun y : PlaneCoord => y + c n :=
      (MeasurableEquiv.addRight (c n)).measurableEmbedding
    have pre : (fun y : PlaneCoord => y + c n) ⁻¹' ball (c n) r = ball 0 r := by
      ext y
      simp [mem_ball, dist_eq_norm]
    have := (mp_add (c n)).setLIntegral_comp_preimage_emb emb f (ball (c n) r)
    rwa [pre] at this
  have perV : ∀ n : ℤ, ∑ i, ∑ ab ∈ chartMultiIndices k,
      ∫⁻ y in ball (0:PlaneCoord) 2, ‖H' i ab (y + c n)‖ₑ ^ (2:ℝ) ≤
      ENNReal.ofReal M * ∑ i, ((∫⁻ y in ball (c n) 3, fu i y) +
        ∑ ab ∈ chartMultiIndices (k-1), ∫⁻ y in ball (c n) 3, fg i ab y) := by
    intro n
    have hy := hyps (c n) (c00 n) 0
    have wk : (Dinf L κ).WeakEquation (ball 0 3) (fun y => u (y + c n)) (fun y => g (y + c n)) :=
      weakEquation_mono _ isOpen_univ (subset_univ _) (weak_shift L κ h₁ hP weak (c00 n))
    obtain ⟨hV2, hnorm⟩ := est _ _ wk hy.1 hy.2
    have jets : ∀ i, HasChartWeakJet (ball (0:PlaneCoord) 2) k 2 (fun y => u (y + c n) i)
        (fun ab y => H' i ab (y + c n)) := by
      intro i ab hab
      obtain ⟨J, hJ⟩ := hV2 i
      have w0 := word_translate isOpen_univ (c n) (fun _ => by simp) _ (hH i ab hab)
      have w1 := word_restrict isOpen_univ isOpen_ball (subset_univ (ball (0:PlaneCoord) 2))
        _ _ _ w0
      have eq : (fun y => H i ab (y + c n)) =ᵐ[volume.restrict (ball 0 2)]
          fun y => H' i ab (y + c n) := ae_restrict_of_ae (ae_comp_add (H'e i ab hab).symm (c n))
      have w2 := word_target w1 eq
      refine ⟨w2, ?_⟩
      have u12 := weakWordUnique_ae _ isOpen_ball _ _ _ _ _ EventuallyEq.rfl (hJ ab hab).1 w2
      exact (hJ ab hab).2.ae_eq u12
    set A : ι → ℝ≥0∞ := fun i => chartJetNormPow (ball (0:PlaneCoord) 2) k 2
      (fun ab y => H' i ab (y + c n)) with hA
    set B : ι → ℝ≥0∞ := fun i => chartJetNormPow (ball (0:PlaneCoord) 3) 0 2
      (fun _ y => u (y + c n) i) with hB
    set E : ι → ℝ≥0∞ := fun i => chartJetNormPow (ball (0:PlaneCoord) 3) (k-1) 2
      (fun ab y => G' i ab (y + c n)) with hE
    have t2 : (2 : ℝ≥0∞).toReal = 2 := rfl
    have mi0 : chartMultiIndices 0 = {(0,0)} := rfl
    have Bv : ∀ i, B i = ∫⁻ y in ball (c n) 3, fu i y := by
      intro i
      simp only [hB, chartJetNormPow, mi0, Finset.sum_singleton, t2]
      exact shiftl (fu i) n 3
    have Ev : ∀ i, E i = ∑ ab ∈ chartMultiIndices (k-1), ∫⁻ y in ball (c n) 3, fg i ab y := by
      intro i
      simp only [hE, chartJetNormPow, t2]
      exact Finset.sum_congr rfl fun ab _ => shiftl (fg i ab) n 3
    have Av : ∀ i, A i = ∑ ab ∈ chartMultiIndices k,
        ∫⁻ y in ball (0:PlaneCoord) 2, ‖H' i ab (y + c n)‖ₑ ^ (2:ℝ) := by
      intro i
      simp only [hA, chartJetNormPow, t2]
      rfl
    have fin : ∀ (U : Set PlaneCoord) (m : ℕ) (f : PlaneCoord → ℝ) (J : ℕ × ℕ → PlaneCoord → ℝ),
        HasChartWeakJet U m 2 f J → chartJetNormPow U m 2 J ≠ ⊤ := by
      intro U m f J hJ
      refine (ENNReal.sum_lt_top.2 fun ab hab => ?_).ne
      exact lintegral_sq_lt_top (hJ ab hab).2
    have Bj : ∀ i, HasChartWeakJet (ball (0:PlaneCoord) 3) 0 2 (fun y => u (y + c n) i)
        (fun _ y => u (y + c n) i) := by
      intro i ab hab
      have : ab = (0,0) := by rw [mi0] at hab; exact Finset.mem_singleton.1 hab
      subst this
      exact ⟨EventuallyEq.rfl, utr i (c n) (c00 n) 0⟩
    have Ej : ∀ i, HasChartWeakJet (ball (0:PlaneCoord) 3) (k-1) 2 (fun y => g (y + c n) i)
        (fun ab y => G' i ab (y + c n)) := fun i ab hab => gtr i ab hab (c n) (c00 n) 0
    have Af : ∀ i, A i ≠ ⊤ := fun i => fin _ _ _ _ (jets i)
    have Bf : ∀ i, B i ≠ ⊤ := fun i => fin _ _ _ _ (Bj i)
    have Ef : ∀ i, E i ≠ ⊤ := fun i => fin _ _ _ _ (Ej i)
    have nA : ∀ i, chartSobolevNorm (ball (0:PlaneCoord) 2) k 2 (fun y => u (y + c n) i) =
        (A i ^ (1 / (2:ℝ))).toReal := fun i => by
      rw [norm_eq_jet isOpen_ball (jets i), t2]
    have nB : ∀ i, chartSobolevNorm (ball (0:PlaneCoord) 3) 0 2 (fun y => u (y + c n) i) =
        (B i ^ (1 / (2:ℝ))).toReal := fun i => by
      rw [norm_eq_jet isOpen_ball (Bj i), t2]
    have nE : ∀ i, chartSobolevNorm (ball (0:PlaneCoord) 3) (k-1) 2 (fun y => g (y + c n) i) =
        (E i ^ (1 / (2:ℝ))).toReal := fun i => by
      rw [norm_eq_jet isOpen_ball (Ej i), t2]
    unfold chartSobolevNormVec at hnorm
    simp only [nA, nB, nE] at hnorm
    have sq := sum_sq_bound (ι := ι) hC₂.le (fun _ => ENNReal.toReal_nonneg)
      (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg) hnorm
    simp only [toReal_sqrt_sq] at sq
    rw [← ENNReal.toReal_sum fun i _ => Af i, ← ENNReal.toReal_sum fun i _ => Bf i,
      ← ENNReal.toReal_sum fun i _ => Ef i, ← ENNReal.toReal_add
        (ENNReal.sum_lt_top.2 fun i _ => (Bf i).lt_top).ne
        (ENNReal.sum_lt_top.2 fun i _ => (Ef i).lt_top).ne] at sq
    have key : ∑ i, A i ≤ ENNReal.ofReal M * (∑ i, B i + ∑ i, E i) := by
      have f1 : ∑ i, A i ≠ ⊤ := (ENNReal.sum_lt_top.2 fun i _ => (Af i).lt_top).ne
      have f2 : ∑ i, B i + ∑ i, E i ≠ ⊤ := ENNReal.add_ne_top.2
        ⟨(ENNReal.sum_lt_top.2 fun i _ => (Bf i).lt_top).ne,
          (ENNReal.sum_lt_top.2 fun i _ => (Ef i).lt_top).ne⟩
      rw [← ENNReal.ofReal_toReal f1, ← ENNReal.ofReal_toReal f2, ← ENNReal.ofReal_mul hM0]
      exact ENNReal.ofReal_le_ofReal sq
    rw [← Finset.sum_add_distrib] at key
    simpa only [Av, Bv, Ev] using key
  have strip_le : ∀ (f : PlaneCoord → ℝ≥0∞),
      ∫⁻ y in strip01, f y ≤ ∑' n : ℤ, ∫⁻ y in ball (0:PlaneCoord) 2, f (y + c n) := by
    intro f
    have sub : strip01 ⊆ ⋃ n : ℤ, ball (c n) 2 := by
      intro y hy
      refine mem_iUnion.2 ⟨round (y 1), ?_⟩
      rw [mem_ball, dist_eq_norm]
      refine (sq_lt_sq₀ (norm_nonneg _) two_pos.le).1 ?_
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      have a0 : (y - c (round (y 1)) : PlaneCoord) 0 = y 0 := by
        have : (y - c (round (y 1)) : PlaneCoord) 0 = y 0 - c (round (y 1)) 0 := rfl
        rw [this, c00, sub_zero]
      have a1 : (y - c (round (y 1)) : PlaneCoord) 1 = y 1 - round (y 1) := by
        have : (y - c (round (y 1)) : PlaneCoord) 1 = y 1 - c (round (y 1)) 1 := rfl
        rw [this, hc]
        simp only [pt_one]
      rw [a0, a1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs]
      have h1 := abs_sub_round (y 1)
      have h2 : |y 1 - round (y 1)| ^ 2 ≤ (1/2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h3 : y 0 ^ 2 ≤ 1 := by
        have := hy.1
        have := hy.2
        nlinarith
      nlinarith
    refine (lintegral_mono_set sub).trans ((lintegral_iUnion_le _ _).trans (le_of_eq ?_))
    exact tsum_congr fun n => (shiftl f n 2).symm
  have mfu : ∀ i, Measurable (fu i) := fun i => (um i).enorm.pow_const _
  have pfu : ∀ i y, fu i (y + planeDir 0) = fu i y := fun i y => by
    simp only [hfu, up]
  have fgm : ∀ i, ∀ ab ∈ chartMultiIndices (k-1), ∑' n : ℤ, ∫⁻ y in ball (c n) 3, fg i ab y ≤
      42 * ∫⁻ y in strip01, ‖G i ab y‖ₑ ^ (2:ℝ) := by
    intro i ab hab
    have h := (G'm i ab hab).aemeasurable
    set Gm : PlaneCoord → ℝ := fun y => h.mk (G' i ab) (fold y) with hGm
    have e1 : Gm =ᵐ[volume] G' i ab := by
      have a := ae_fold h.ae_eq_mk.symm
      have b : (fun y => G' i ab (fold y)) = G' i ab := by
        funext y
        have : fold (fold y) = fold y := by
          have hm : fold y ∈ strip01 := by
            have : (fold y) 0 = Int.fract (y 0) := by
              unfold fold
              have : (y - (⌊y 0⌋ : ℝ) • planeDir 0 : PlaneCoord) 0 = y 0 - (⌊y 0⌋ : ℝ) := by
                simp [planeDir, EuclideanSpace.single_apply]
              rw [this]
              rfl
            exact ⟨this ▸ Int.fract_nonneg _, this ▸ Int.fract_lt_one _⟩
          exact fold_of_mem_strip hm
        simp only [hG', this]
      rwa [b] at a
    have mG : Measurable Gm := h.measurable_mk.comp measurable_fold
    have pG : ∀ y, ‖Gm (y + planeDir 0)‖ₑ ^ (2:ℝ) = ‖Gm y‖ₑ ^ (2:ℝ) := fun y => by
      simp only [hGm, fold_add_period]
    have b1 : ∀ n : ℤ, ∫⁻ y in ball (c n) 3, fg i ab y =
        ∫⁻ y in ball (c n) 3, ‖Gm y‖ₑ ^ (2:ℝ) := by
      intro n
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [e1] with y hy
      simp only [hfg, hy]
    have b2 : ∫⁻ y in strip01, ‖Gm y‖ₑ ^ (2:ℝ) = ∫⁻ y in strip01, ‖G i ab y‖ₑ ^ (2:ℝ) := by
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [e1.trans (G'e i ab hab)] with y hy
      rw [hy]
    simp only [b1, ← b2]
    exact tsum_ball_le (mG.enorm.pow_const _) pG
  have ubound : ∑ i, ∫⁻ y in strip01, fu i y ≤ ENNReal.ofReal (C₁ ^ 2) * NG := by
    have F2 : ‖F‖ ^ 2 = ∑ i, ∫ y, g y i ^ 2 ∂μs := norm_vecLp_sq g g2
    have l1 : ∑ i, ∫⁻ y in strip01, fu i y = ENNReal.ofReal (‖us‖ ^ 2) := by
      rw [norm_sq_comp, ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← lintegral_sq_eq (memℒp_comp' us i)]
      refine lintegral_congr_ae ?_
      filter_upwards [uev i] with y hy
      simp only [hfu, hy]
    have l2 : ENNReal.ofReal (‖F‖ ^ 2) ≤ NG := by
      rw [F2, ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← lintegral_sq_eq (g2 i)]
      refine le_trans (le_of_eq (lintegral_congr_ae (ae_restrict_of_ae ?_)))
        (Finset.single_le_sum (f := fun ab => ∫⁻ y in strip01, ‖G i ab y‖ₑ ^ (2:ℝ))
          (fun _ _ => zero_le') (h00 (k-1)))
      filter_upwards [g00 i] with y hy
      rw [hy]
    rw [l1]
    have : ‖us‖ ^ 2 ≤ C₁ ^ 2 * ‖F‖ ^ 2 := by
      rw [← mul_pow, mul_comm C₁]
      exact pow_le_pow_left₀ (norm_nonneg _) hus 2
    refine (ENNReal.ofReal_le_ofReal this).trans ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    exact mul_le_mul_left' l2 _
  have total : ∑ i, ∑ ab ∈ chartMultiIndices k, ∫⁻ y in strip01, ‖H' i ab y‖ₑ ^ (2:ℝ) ≤
      ∑' n : ℤ, ∑ i, ∑ ab ∈ chartMultiIndices k,
        ∫⁻ y in ball (0:PlaneCoord) 2, ‖H' i ab (y + c n)‖ₑ ^ (2:ℝ) := by
    rw [tsum_sum fun _ _ => ENNReal.summable]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [tsum_sum fun _ _ => ENNReal.summable]
    exact Finset.sum_le_sum fun ab _ => strip_le fun y => ‖H' i ab y‖ₑ ^ (2:ℝ)
  refine total.trans ((ENNReal.tsum_le_tsum perV).trans ?_)
  rw [ENNReal.tsum_mul_left, mul_assoc, mul_assoc]
  refine mul_le_mul_left' ?_ _
  rw [tsum_sum fun _ _ => ENNReal.summable]
  have per_i : ∀ i, ∑' n : ℤ, ((∫⁻ y in ball (c n) 3, fu i y) +
      ∑ ab ∈ chartMultiIndices (k-1), ∫⁻ y in ball (c n) 3, fg i ab y) ≤
      42 * ((∫⁻ y in strip01, fu i y) +
        ∑ ab ∈ chartMultiIndices (k-1), ∫⁻ y in strip01, ‖G i ab y‖ₑ ^ (2:ℝ)) := by
    intro i
    rw [ENNReal.tsum_add, tsum_sum fun _ _ => ENNReal.summable, mul_add, Finset.mul_sum]
    exact add_le_add (tsum_ball_le (mfu i) (pfu i)) (Finset.sum_le_sum fun ab hab => fgm i ab hab)
  refine (Finset.sum_le_sum fun i _ => per_i i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  refine mul_le_mul_left' ?_ _
  rw [add_mul, one_mul]
  exact add_le_add_right ubound _

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
end
