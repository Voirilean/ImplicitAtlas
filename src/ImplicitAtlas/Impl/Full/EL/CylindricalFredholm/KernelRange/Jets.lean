import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange.Weak
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.Jets

/-!
# Higher order estimate for the translation invariant operator

By induction on the order: `∂_s` commutes with `P = ∂_s + A - κ`, and the equation expresses
`∂_t f` through `P f`, `∂_s f` and `f`.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange
open ImplicitAtlas.Full.EL MeasureTheory Filter Set Matrix
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (extWd_congr extWd_unique extMem_idx extWd_comm)
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (weakMultiplier)
open scoped ENNReal Topology ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "μs" => Measure.restrict (volume : Measure PlaneCoord) strip01

/-! ### `L²` of one period -/

theorem l2_congr {f g : PlaneCoord → ℝ} (h : f =ᵐ[volume.restrict univ] g) : l2 f = l2 g := by
  rw [Measure.restrict_univ] at h
  unfold l2
  rw [eLpNorm_congr_ae (ae_restrict_of_ae h)]

theorem l2_add_le {f g : PlaneCoord → ℝ} (hf : Memℒp f 2 μs) (hg : Memℒp g 2 μs) :
    l2 (fun y => f y + g y) ≤ l2 f + l2 g := by
  unfold l2
  rw [← ENNReal.toReal_add hf.2.ne hg.2.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.2.ne, hg.2.ne⟩)
    (eLpNorm_add_le hf.1 hg.1 one_le_two)

theorem l2_neg (f : PlaneCoord → ℝ) : l2 (fun y => -f y) = l2 f := by
  unfold l2
  rw [show (fun y => -f y) = -f from rfl, eLpNorm_neg]

theorem l2_sub_le {f g : PlaneCoord → ℝ} (hf : Memℒp f 2 μs) (hg : Memℒp g 2 μs) :
    l2 (fun y => f y - g y) ≤ l2 f + l2 g := by
  simp only [sub_eq_add_neg]
  refine (l2_add_le hf hg.neg).trans (le_of_eq ?_)
  rw [show (-g) = (fun y => -g y) from rfl, l2_neg]

theorem l2_sum_le {α : Type*} (s : Finset α) {f : α → PlaneCoord → ℝ}
    (hf : ∀ a ∈ s, Memℒp (f a) 2 μs) : l2 (fun y => ∑ a ∈ s, f a y) ≤ ∑ a ∈ s, l2 (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l2]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self _ _)
    have h2 : ∀ b ∈ s, Memℒp (f b) 2 μs := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    refine (l2_add_le h1 (memℒp_finset_sum _ h2)).trans ?_
    exact add_le_add le_rfl (ih h2)

theorem l2_le_mul {f g : PlaneCoord → ℝ} {B : ℝ} (hB : 0 ≤ B) (hf : AEStronglyMeasurable f μs)
    (hg : Memℒp g 2 μs) (h : ∀ y, |f y| ≤ B * |g y|) : Memℒp f 2 μs ∧ l2 f ≤ B * l2 g := by
  have h' : ∀ᵐ y ∂μs, ‖f y‖ ≤ B * ‖g y‖ := Eventually.of_forall h
  refine ⟨hg.of_le_mul hf h', ?_⟩
  unfold l2
  have := eLpNorm_le_mul_eLpNorm_of_ae_le_mul h' 2
  have t := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.2.ne) this
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] at t

theorem l2_evalTerms {S : Finset (ℕ × ℕ)} {E : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    {K : ℝ} (hK : 0 ≤ K) (hE : AEStronglyMeasurable E μs) (hG : ∀ cd ∈ S, Memℒp (G cd) 2 μs)
    (h : ∀ y, |E y| ≤ K * ∑ cd ∈ S, |G cd y|) :
    Memℒp E 2 μs ∧ l2 E ≤ K * ∑ cd ∈ S, l2 (G cd) := by
  have hs : Memℒp (fun y => ∑ cd ∈ S, |G cd y|) 2 μs :=
    memℒp_finset_sum _ fun cd hcd => (hG cd hcd).norm
  have a := l2_le_mul hK hE hs (fun y => (h y).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) hK))
  refine ⟨a.1, a.2.trans (mul_le_mul_of_nonneg_left ?_ hK)⟩
  refine (l2_sum_le S fun cd hcd => (hG cd hcd).norm).trans (Finset.sum_le_sum fun cd _ => ?_)
  unfold l2
  rw [eLpNorm_norm]

/-- A bounded periodic matrix acting on a family of `L²` functions. -/
theorem l2_mulVec {m : ℝ → Matrix ι ι ℝ} (hc : ∀ j k, Continuous fun t => m t j k)
    (hp : Function.Periodic m 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : ι → PlaneCoord → ℝ, (∀ k, Memℒp (v k) 2 μs) → ∀ i,
      Memℒp (fun y => ∑ k, m (y 0) i k * v k y) 2 μs ∧
      l2 (fun y => ∑ k, m (y 0) i k * v k y) ≤ B * ∑ k, l2 (v k) := by
  have bd : ∀ i k, ∃ B : ℝ, 0 ≤ B ∧ ∀ t, |m t i k| ≤ B := fun i k =>
    exists_bound_periodic (hc i k).abs (fun t => by simp only [hp t])
  choose B hB0 hB using bd
  refine ⟨∑ i, ∑ k, B i k, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hB0 _ _,
    fun v hv i => ?_⟩
  have term : ∀ k, Memℒp (fun y => m (y 0) i k * v k y) 2 μs ∧
      l2 (fun y => m (y 0) i k * v k y) ≤ B i k * l2 (v k) := by
    intro k
    refine l2_le_mul (hB0 i k) ?_ (hv k) fun y => ?_
    · exact ((hc i k).comp (continuous_coord 0)).aestronglyMeasurable.mul (hv k).1
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hB i k _) (abs_nonneg _)
  refine ⟨memℒp_finset_sum _ fun k _ => (term k).1, ?_⟩
  refine (l2_sum_le _ fun k _ => (term k).1).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => (term k).2.trans
    (mul_le_mul_of_nonneg_right ?_ (l2_nonneg _))
  exact (Finset.single_le_sum (f := fun k => B i k) (fun _ _ => hB0 _ _) (Finset.mem_univ k)).trans
    (Finset.single_le_sum (f := fun i => ∑ k, B i k)
      (fun _ _ => Finset.sum_nonneg fun _ _ => hB0 _ _) (Finset.mem_univ i))

/-! ### Coefficients depending on the angle only -/

theorem smoothOnAll_angle {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    SmoothOnAll univ (fun y : PlaneCoord => a (y 0)) := fun m =>
  (contDiff_infty.1 (ha.comp (contDiff_coord 0)) m).contDiffOn

theorem derBdd_angle {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hp : Function.Periodic a 1) (n : ℕ) :
    DerBdd univ (fun _ => 1) n (fun y : PlaneCoord => a (y 0)) := by
  intro m _
  set g : PlaneCoord → ℝ := fun y => a (y 0) with hg
  have gs : ContDiff ℝ ∞ g := ha.comp (contDiff_coord 0)
  have cont : Continuous fun t : ℝ => ‖iteratedFDeriv ℝ m g (t • planeDir 0)‖ :=
    (((contDiff_infty.1 gs m).continuous_iteratedFDeriv le_rfl).comp
      (continuous_id.smul continuous_const)).norm
  have shift : ∀ (c : PlaneCoord), (fun z => g (z + c)) = g → ∀ x,
      iteratedFDeriv ℝ m g (x + c) = iteratedFDeriv ℝ m g x := by
    intro c hc x
    rw [← iteratedFDeriv_comp_add_right, hc]
  have e0 : (fun z => g (z + planeDir 0)) = g := by
    funext z
    have : (z + planeDir 0 : PlaneCoord) 0 = z 0 + 1 := by
      simp [planeDir, EuclideanSpace.single_apply]
    simp only [hg, this, hp (z 0)]
  have e1 : ∀ c : ℝ, (fun z => g (z + c • planeDir 1)) = g := by
    intro c
    funext z
    have : (z + c • planeDir 1 : PlaneCoord) 0 = z 0 := by
      simp [planeDir, EuclideanSpace.single_apply]
    simp only [hg, this]
  have per : Function.Periodic (fun t : ℝ => ‖iteratedFDeriv ℝ m g (t • planeDir 0)‖) 1 := by
    intro t
    show ‖iteratedFDeriv ℝ m g ((t + 1) • planeDir 0)‖ = _
    rw [add_smul, one_smul, shift _ e0]
  obtain ⟨K, hK0, hK⟩ := exists_bound_periodic cont per
  refine ⟨K, hK0, fun x _ => ?_⟩
  have ex : x = x 0 • planeDir 0 + x 1 • planeDir 1 := by
    ext i
    fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]
  rw [mul_one]
  conv_lhs => rw [ex]
  rw [shift _ (e1 (x 1))]
  exact hK (x 0)

theorem weak_angle {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {g g' : PlaneCoord → ℝ}
    (h : chartWeakDeriv univ (planeDir 1) g g') :
    chartWeakDeriv univ (planeDir 1) (fun y => a (y 0) * g y) (fun y => a (y 0) * g' y) := by
  have w := weakMultiplier univ isOpen_univ (planeDir 1) (fun y => a (y 0)) g g'
    (smoothOnAll_angle ha) h
  have z : ∀ x : PlaneCoord, fderiv ℝ (fun y : PlaneCoord => a (y 0)) x (planeDir 1) = 0 := by
    intro x
    have hd : HasFDerivAt (fun y : PlaneCoord => a (y 0))
        ((deriv a (x 0)) • (EuclideanSpace.proj 0 : PlaneCoord →L[ℝ] ℝ)) x :=
      (((ha.differentiable (by simp)) (x 0)).hasDerivAt).comp_hasFDerivAt x
        (EuclideanSpace.proj 0 : PlaneCoord →L[ℝ] ℝ).hasFDerivAt
    rw [hd.fderiv]
    simp [planeDir, EuclideanSpace.single_apply]
  simpa only [z, mul_zero, add_zero] using w

theorem weak_sum {v : PlaneCoord} {α : Type*} (s : Finset α) {f g : α → PlaneCoord → ℝ}
    (h : ∀ a ∈ s, chartWeakDeriv univ v (f a) (g a)) :
    chartWeakDeriv univ v (fun y => ∑ a ∈ s, f a y) (fun y => ∑ a ∈ s, g a y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact weakConst univ v 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact weakAdd isOpen_univ (h a (Finset.mem_insert_self _ _))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-! ### The induction -/

/-- The sum of the `L²` norms of a jet. -/
def jn (n : ℕ) (F : ι → ℕ × ℕ → PlaneCoord → ℝ) : ℝ :=
  ∑ i, ∑ ab ∈ chartMultiIndices n, l2 (F i ab)

/-- `P f` computed from the first order part of a jet of `f`. -/
def PJ (L : EndLimit ι) (κ : ℝ) (F : ι → ℕ × ℕ → PlaneCoord → ℝ) (i : ι) : PlaneCoord → ℝ :=
  Pw L κ (fun k => F k (0, 0)) (fun k => F k (1, 0)) (fun k => F k (0, 1)) i

theorem jn_nonneg (n : ℕ) (F : ι → ℕ × ℕ → PlaneCoord → ℝ) : 0 ≤ jn n F :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => l2_nonneg _

theorem le_jn {n : ℕ} (F : ι → ℕ × ℕ → PlaneCoord → ℝ) (i : ι) {ab : ℕ × ℕ}
    (h : ab.1 + ab.2 ≤ n) : l2 (F i ab) ≤ jn n F :=
  (Finset.single_le_sum (f := fun ab => l2 (F i ab)) (fun _ _ => l2_nonneg _)
    (extMem_idx.mpr h)).trans
    (Finset.single_le_sum (f := fun i => ∑ ab ∈ chartMultiIndices n, l2 (F i ab))
      (fun _ _ => Finset.sum_nonneg fun _ _ => l2_nonneg _) (Finset.mem_univ i))

theorem jn_le {n : ℕ} {F : ι → ℕ × ℕ → PlaneCoord → ℝ} {D : ℝ}
    (h : ∀ i, ∀ ab : ℕ × ℕ, ab.1 + ab.2 ≤ n → l2 (F i ab) ≤ D) :
    jn n F ≤ (∑ _i : ι, ∑ _ab ∈ chartMultiIndices n, (1:ℝ)) * D := by
  unfold jn
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ab hab => ?_
  rw [one_mul]
  exact h i ab (extMem_idx.mp hab)

theorem jn_mono {n m : ℕ} (h : n ≤ m) (F : ι → ℕ × ℕ → PlaneCoord → ℝ) : jn n F ≤ jn m F :=
  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hab => extMem_idx.mpr ((extMem_idx.mp hab).trans h)) fun _ _ _ => l2_nonneg _

theorem jn_shift {n : ℕ} (F : ι → ℕ × ℕ → PlaneCoord → ℝ) (d : ℕ × ℕ) (hd : d.1 + d.2 = 1) :
    jn n (fun i ab => F i (ab + d)) ≤
      (∑ _i : ι, ∑ _ab ∈ chartMultiIndices n, (1:ℝ)) * jn (n + 1) F := by
  refine jn_le fun i ab hab => le_jn F i ?_
  simp only [Prod.fst_add, Prod.snd_add]
  omega

/-- The higher order estimate on the cylinder. -/
theorem jet_cylinder (L : EndLimit ι) (κ : ℝ) (h₁ : ∀ t, (L.a₁ t).det ≠ 0)
    (h₀ : ∀ t, (L.a₀ t).det ≠ 0) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ f : PlaneCoord → ι → ℝ, IsCyl f →
      (∫ y in strip01, ‖f y‖ ^ 2) ≤ K * (∫ y in strip01, ‖Pop L κ f y‖ ^ 2) ∧
      (∫ y in strip01, ‖D1 f y‖ ^ 2) ≤ K * (∫ y in strip01, ‖Pop L κ f y‖ ^ 2)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R → ∀ (f : ι → PlaneCoord → ℝ)
      (F H : ι → ℕ × ℕ → PlaneCoord → ℝ),
      (∀ i, IsWordJet univ (n + 1) (f i) (F i)) →
      (∀ i, ∀ ab : ℕ × ℕ, ab.1 + ab.2 ≤ n + 1 → Cyl2 R (F i ab)) →
      (∀ i, IsWordJet univ n (PJ L κ F i) (H i)) →
      (∀ i, ∀ ab : ℕ × ℕ, ab.1 + ab.2 ≤ n → Memℒp (H i ab) 2 μs) →
      jn (n + 1) F ≤ C * jn n H := by
  have M0det : ∀ t, (M0 L t).det ≠ 0 := by
    intro t
    rw [M0, det_mul, det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero (inv_ne_zero (h₁ t)) (h₀ t)
  have inv1 : ∀ a b, ContDiff ℝ ∞ fun t => (L.a₁ t)⁻¹ a b := fun a b =>
    contDiffOn_univ.1 (contDiffOn_inv (m := L.a₁) (U := univ) (n := ∞)
      (fun a b => (L.smooth_a₁.2 a b).contDiffOn) (fun t _ => h₁ t) a b)
  have sM0 : ∀ a b, ContDiff ℝ ∞ fun t => M0 L t a b := fun a b => by
    simp only [M0, Matrix.mul_apply]
    exact ContDiff.sum fun l _ => (inv1 a l).mul (L.smooth_a₀.2 l b)
  have sN0 : ∀ a b, ContDiff ℝ ∞ fun t => N0 L κ t a b := fun a b => by
    simp only [N0, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply]
    exact (ContDiff.sum fun l _ => (inv1 a l).mul (L.smooth_b.2 l b)).sub contDiff_const
  set Mi : ℝ → Matrix ι ι ℝ := fun t => (M0 L t)⁻¹ with hMi
  set Q : ℝ → Matrix ι ι ℝ := fun t => Mi t * N0 L κ t with hQ
  have sMi : ∀ a b, ContDiff ℝ ∞ fun t => Mi t a b := fun a b =>
    contDiffOn_univ.1 (contDiffOn_inv (m := M0 L) (U := univ) (n := ∞)
      (fun a b => (sM0 a b).contDiffOn) (fun t _ => M0det t) a b)
  have sQ : ∀ a b, ContDiff ℝ ∞ fun t => Q t a b := fun a b => by
    simp only [hQ, Matrix.mul_apply]
    exact ContDiff.sum fun l _ => (sMi a l).mul (sN0 l b)
  have pMi : Function.Periodic Mi 1 := fun t => by simp only [hMi, periodic_M0 L t]
  have pQ : Function.Periodic Q 1 := fun t => by simp only [hQ, pMi t, periodic_N0 L κ t]
  -- solving the equation for `∂_t`
  have solve : ∀ (F : ι → ℕ × ℕ → PlaneCoord → ℝ) (i : ι) (y : PlaneCoord),
      F i (1, 0) y = (∑ k, Mi (y 0) i k * (PJ L κ F k y + (-1) * F k (0, 1) y)) +
        ∑ l, (-(Q (y 0) i l)) * F l (0, 0) y := by
    intro F i y
    set g0 : ι → ℝ := fun k => F k (1, 0) y with hg0
    set v : ι → ℝ := fun k => F k (0, 0) y with hv
    have e : (fun k => PJ L κ F k y + (-1) * F k (0, 1) y) =
        M0 L (y 0) *ᵥ g0 + N0 L κ (y 0) *ᵥ v := by
      funext k
      simp only [PJ, Pw, Pi.add_apply, mulVec, dotProduct, hg0, hv]
      ring
    have s1 : (∑ k, Mi (y 0) i k * (PJ L κ F k y + (-1) * F k (0, 1) y)) =
        (Mi (y 0) *ᵥ (M0 L (y 0) *ᵥ g0 + N0 L κ (y 0) *ᵥ v)) i := by
      rw [← e]
      rfl
    have s2 : (∑ l, (-(Q (y 0) i l)) * F l (0, 0) y) = -((Q (y 0) *ᵥ v) i) := by
      simp only [mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib, hv]
    rw [s1, s2, mulVec_add, mulVec_mulVec, mulVec_mulVec]
    rw [show Mi (y 0) * M0 L (y 0) = 1 from
      nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (M0det _)), one_mulVec]
    show g0 i = g0 i + (Q (y 0) *ᵥ v) i + -((Q (y 0) *ᵥ v) i)
    ring
  induction n with
  | zero =>
    obtain ⟨BM, hBM, bM⟩ := l2_mulVec (fun a b => (sMi a b).continuous) pMi
    obtain ⟨BN, hBN, bN⟩ := l2_mulVec (continuous_N0 L κ h₁) (periodic_N0 L κ)
    set c : ℝ := (Fintype.card ι : ℝ) with hc
    have c0 : 0 ≤ c := Nat.cast_nonneg _
    set D : ℝ := Real.sqrt K + BM * (c * (1 + Real.sqrt K + BN * (c * Real.sqrt K))) with hD
    have sK := Real.sqrt_nonneg K
    have inner0 : 0 ≤ 1 + Real.sqrt K + BN * (c * Real.sqrt K) :=
      add_nonneg (add_nonneg zero_le_one sK) (mul_nonneg hBN (mul_nonneg c0 sK))
    have D0' : 0 ≤ D := add_nonneg sK (mul_nonneg hBM (mul_nonneg c0 inner0))
    set N : ℝ := ∑ _i : ι, ∑ _ab ∈ chartMultiIndices 1, (1:ℝ) with hN
    have N0' : 0 ≤ N := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_one
    refine ⟨N * D, mul_nonneg N0' D0', fun R hR f F H hF hC hH hHm => ?_⟩
    rw [mul_assoc]
    refine jn_le fun i ab hab => ?_
    set S : ℝ := jn 0 H with hS
    have S0 : 0 ≤ S := jn_nonneg _ _
    have d0 : ∀ i, chartWeakDeriv univ (planeDir 0) (F i (0, 0)) (F i (1, 0)) := fun i =>
      (hF i).step isOpen_univ (m := (0, 0)) (m' := (1, 0)) (extMem_idx.mpr (by norm_num))
        (extMem_idx.mpr (by norm_num)) (word_x (0, 0))
    have d1 : ∀ i, chartWeakDeriv univ (planeDir 1) (F i (0, 0)) (F i (0, 1)) := fun i =>
      (hF i).step isOpen_univ (m := (0, 0)) (m' := (0, 1)) (extMem_idx.mpr (by norm_num))
        (extMem_idx.mpr (by norm_num)) (word_y (0, 0) rfl)
    have eH : ∀ j, PJ L κ F j =ᵐ[volume.restrict univ] H j (0, 0) := fun j => (hH j).ae_zero
    have sumH : ∑ j, l2 (H j (0, 0)) = S := by
      rw [hS]
      unfold jn
      refine Finset.sum_congr rfl fun j _ => ?_
      have : chartMultiIndices 0 = {(0, 0)} := by decide
      rw [this, Finset.sum_singleton]
    have sumP : ∑ j, l2 (PJ L κ F j) = S := by
      rw [← sumH]
      exact Finset.sum_congr rfl fun j _ => l2_congr (eH j)
    have w := weak_cylinder L κ h₁ hK0 hK hR (fun k => F k (0, 0)) (fun k => F k (1, 0))
      (fun k => F k (0, 1)) (fun k => hC k (0, 0) (by norm_num))
      (fun k => hC k (1, 0) (by norm_num)) (fun k => hC k (0, 1) (by norm_num)) d0 d1
    have w0 : ∀ k, l2 (F k (0, 0)) ≤ Real.sqrt K * S := fun k => by
      have := (w k).1
      rwa [show (∑ j, l2 (Pw L κ (fun k => F k (0, 0)) (fun k => F k (1, 0))
        (fun k => F k (0, 1)) j)) = S from sumP] at this
    have w1 : ∀ k, l2 (F k (0, 1)) ≤ Real.sqrt K * S := fun k => by
      have := (w k).2
      rwa [show (∑ j, l2 (Pw L κ (fun k => F k (0, 0)) (fun k => F k (1, 0))
        (fun k => F k (0, 1)) j)) = S from sumP] at this
    have le0 : Real.sqrt K * S ≤ D * S := by
      refine mul_le_mul_of_nonneg_right ?_ S0
      rw [hD]
      exact le_add_of_nonneg_right (mul_nonneg hBM (mul_nonneg c0 inner0))
    have w10 : l2 (F i (1, 0)) ≤ D * S := by
      have m01 : ∀ k, Memℒp (F k (0, 1)) 2 μs := fun k => (hC k (0, 1) (by norm_num)).memℒp
      have m00 : ∀ k, Memℒp (F k (0, 0)) 2 μs := fun k => (hC k (0, 0) (by norm_num)).memℒp
      have mH : ∀ k, Memℒp (H k (0, 0)) 2 μs := fun k => hHm k (0, 0) (by norm_num)
      set v : ι → PlaneCoord → ℝ := fun k y =>
        H k (0, 0) y - F k (0, 1) y - ∑ l, N0 L κ (y 0) k l * F l (0, 0) y with hv
      have mv : ∀ k, Memℒp (v k) 2 μs := fun k => ((mH k).sub (m01 k)).sub (bN _ m00 k).1
      have bv : ∀ k, l2 (v k) ≤ (1 + Real.sqrt K + BN * (c * Real.sqrt K)) * S := by
        intro k
        have a1 := l2_sub_le ((mH k).sub (m01 k)) (bN _ m00 k).1
        have a2 := l2_sub_le (mH k) (m01 k)
        have a3 : l2 (H k (0, 0)) ≤ S := by
          rw [← sumH]
          exact Finset.single_le_sum (f := fun j => l2 (H j (0, 0))) (fun _ _ => l2_nonneg _)
            (Finset.mem_univ k)
        have a4 : ∑ l, l2 (F l (0, 0)) ≤ c * (Real.sqrt K * S) := by
          refine (Finset.sum_le_sum fun l _ => w0 l).trans (le_of_eq ?_)
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have a5 := (bN _ m00 k).2.trans (mul_le_mul_of_nonneg_left a4 hBN)
        have a6 := w1 k
        have e : (1 + Real.sqrt K + BN * (c * Real.sqrt K)) * S =
            S + Real.sqrt K * S + BN * (c * (Real.sqrt K * S)) := by ring
        rw [e]
        exact a1.trans (add_le_add (a2.trans (add_le_add a3 a6)) a5)
      have e : F i (1, 0) =ᵐ[volume.restrict univ] fun y => ∑ k, Mi (y 0) i k * v k y := by
        have : ∀ᵐ y ∂(volume.restrict (univ : Set PlaneCoord)), ∀ k,
            PJ L κ F k y = H k (0, 0) y := eventually_all.2 eH
        filter_upwards [this] with y hy
        rw [solve F i y]
        have : ∀ k, v k y = (PJ L κ F k y + (-1) * F k (0, 1) y) -
            ∑ l, N0 L κ (y 0) k l * F l (0, 0) y := by
          intro k
          simp only [hv, hy k]
          ring
        simp only [this, mul_sub, Finset.sum_sub_distrib]
        rw [sub_eq_add_neg]
        congr 1
        simp only [hQ, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, neg_mul,
          Finset.sum_neg_distrib, mul_assoc]
        rw [Finset.sum_comm]
      rw [l2_congr e]
      refine (bM v mv i).2.trans ?_
      have a : ∑ k, l2 (v k) ≤ c * ((1 + Real.sqrt K + BN * (c * Real.sqrt K)) * S) := by
        refine (Finset.sum_le_sum fun k _ => bv k).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_left a hBM).trans ?_
      have e2 : BM * (c * ((1 + Real.sqrt K + BN * (c * Real.sqrt K)) * S)) =
          (BM * (c * (1 + Real.sqrt K + BN * (c * Real.sqrt K)))) * S := by ring
      rw [e2, hD]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left sK) S0
    obtain ⟨a, b⟩ := ab
    have : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
      simp only at hab
      omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (w0 i).trans le0
    · exact w10
    · exact (w1 i).trans le0
  | succ n ih =>
    obtain ⟨C, hC0, ih⟩ := ih
    -- bounds for the coefficients
    have bdA : ∀ (i k : ι), ∀ ab : ℕ × ℕ, ab.1 + ab.2 ≤ n + 1 → ∃ B : ℝ, 0 ≤ B ∧
        ∀ (G : ℕ × ℕ → PlaneCoord → ℝ) (x : PlaneCoord),
          |evalTerms (termsXY (fun y => Mi (y 0) i k) ab.2 ab.1) G x| ≤
            B * ∑ cd ∈ chartMultiIndices (n + 1), |G cd x| := by
      intro i k ab hab
      obtain ⟨B, hB, h⟩ := productJet_bound (U := univ) isOpen_univ (w := fun _ => 1)
        (a := fun y => Mi (y 0) i k) (fun _ => zero_le_one) (smoothOnAll_angle (sMi i k)) (n + 1)
        (derBdd_angle (sMi i k) (fun t => by simp only [pMi t]) (n + 1)) (extMem_idx.mpr hab)
      exact ⟨B, hB, fun G x => by simpa using h G x (mem_univ x)⟩
    have bdQ : ∀ (i k : ι), ∀ ab : ℕ × ℕ, ab.1 + ab.2 ≤ n + 1 → ∃ B : ℝ, 0 ≤ B ∧
        ∀ (G : ℕ × ℕ → PlaneCoord → ℝ) (x : PlaneCoord),
          |evalTerms (termsXY (fun y => -(Q (y 0) i k)) ab.2 ab.1) G x| ≤
            B * ∑ cd ∈ chartMultiIndices (n + 1), |G cd x| := by
      intro i k ab hab
      have s : ContDiff ℝ ∞ fun t => -(Q t i k) := (sQ i k).neg
      obtain ⟨B, hB, h⟩ := productJet_bound (U := univ) isOpen_univ (w := fun _ => 1)
        (a := fun y => -(Q (y 0) i k)) (fun _ => zero_le_one) (smoothOnAll_angle s) (n + 1)
        (derBdd_angle s (fun t => by simp only [pQ t]) (n + 1)) (extMem_idx.mpr hab)
      exact ⟨B, hB, fun G x => by simpa using h G x (mem_univ x)⟩
    have bdA' : ∀ (i k : ι) (ab : ℕ × ℕ), ∃ B : ℝ, 0 ≤ B ∧ (ab.1 + ab.2 ≤ n + 1 →
        ∀ (G : ℕ × ℕ → PlaneCoord → ℝ) (x : PlaneCoord),
          |evalTerms (termsXY (fun y => Mi (y 0) i k) ab.2 ab.1) G x| ≤
            B * ∑ cd ∈ chartMultiIndices (n + 1), |G cd x|) := by
      intro i k ab
      by_cases h : ab.1 + ab.2 ≤ n + 1
      · obtain ⟨B, hB, hb⟩ := bdA i k ab h
        exact ⟨B, hB, fun _ => hb⟩
      · exact ⟨0, le_rfl, fun h' => absurd h' h⟩
    have bdQ' : ∀ (i k : ι) (ab : ℕ × ℕ), ∃ B : ℝ, 0 ≤ B ∧ (ab.1 + ab.2 ≤ n + 1 →
        ∀ (G : ℕ × ℕ → PlaneCoord → ℝ) (x : PlaneCoord),
          |evalTerms (termsXY (fun y => -(Q (y 0) i k)) ab.2 ab.1) G x| ≤
            B * ∑ cd ∈ chartMultiIndices (n + 1), |G cd x|) := by
      intro i k ab
      by_cases h : ab.1 + ab.2 ≤ n + 1
      · obtain ⟨B, hB, hb⟩ := bdQ i k ab h
        exact ⟨B, hB, fun _ => hb⟩
      · exact ⟨0, le_rfl, fun h' => absurd h' h⟩
    choose BA hBA0 hBA using bdA'
    choose BQ hBQ0 hBQ using bdQ'
    set NS : ℝ := ∑ _i : ι, ∑ _ab ∈ chartMultiIndices (n + 1), (1:ℝ) with hNS
    have NS0 : 0 ≤ NS := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_one
    set NH : ℝ := ∑ _i : ι, ∑ _ab ∈ chartMultiIndices n, (1:ℝ) with hNH
    have NH0 : 0 ≤ NH := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_one
    set C' : ℝ := C * NH with hC'
    have C'0 : 0 ≤ C' := mul_nonneg hC0 NH0
    set SB : ℝ := ∑ i, ∑ ab ∈ chartMultiIndices (n + 1), ∑ k, (BA i k ab + BQ i k ab) with hSB
    have SB0 : 0 ≤ SB := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => add_nonneg (hBA0 _ _ _) (hBQ0 _ _ _)
    set c : ℝ := (Fintype.card ι : ℝ) with hc
    set D : ℝ := C + C' + SB * (1 + C' + C) with hD
    have D0' : 0 ≤ D := add_nonneg (add_nonneg hC0 C'0)
      (mul_nonneg SB0 (add_nonneg (add_nonneg zero_le_one C'0) hC0))
    set N : ℝ := ∑ _i : ι, ∑ _ab ∈ chartMultiIndices (n + 1 + 1), (1:ℝ) with hN
    have N0' : 0 ≤ N := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_one
    refine ⟨N * D, mul_nonneg N0' D0', fun R hR f F H hF hC hH hHm => ?_⟩
    rw [mul_assoc]
    refine jn_le fun i ab hab => ?_
    set S : ℝ := jn (n + 1) H with hS
    have S0 : 0 ≤ S := jn_nonneg _ _
    -- restriction to the lower order
    have low : jn (n + 1) F ≤ C * S := by
      refine (ih R hR f F H (fun i => (hF i).mono (by omega)) (fun i ab h => hC i ab (by omega))
        (fun i => (hH i).mono (by omega)) (fun i ab h => hHm i ab (by omega))).trans ?_
      exact mul_le_mul_of_nonneg_left (jn_mono (by omega) H) hC0
    -- the derivative in `s`
    set F' : ι → ℕ × ℕ → PlaneCoord → ℝ := fun i ab => F i (ab + (0, 1)) with hF'def
    set H' : ι → ℕ × ℕ → PlaneCoord → ℝ := fun i ab => H i (ab + (0, 1)) with hH'def
    have jF' : ∀ i, IsWordJet univ (n + 1) (F i (0, 1)) (F' i) := by
      intro i
      have := (hF i).shift isOpen_univ 1
      rwa [if_neg (by decide : (1 : Fin 2) ≠ 0)] at this
    have jH' : ∀ i, IsWordJet univ n (H i (0, 1)) (H' i) := by
      intro i
      have := (hH i).shift isOpen_univ 1
      rwa [if_neg (by decide : (1 : Fin 2) ≠ 0)] at this
    have comm : ∀ i, PJ L κ F' i =ᵐ[volume.restrict univ] H i (0, 1) := by
      intro i
      have s00 : ∀ k, chartWeakDeriv univ (planeDir 0) (F k (0, 0)) (F k (1, 0)) := fun k =>
        (hF k).step isOpen_univ (m := (0, 0)) (m' := (1, 0)) (extMem_idx.mpr (by norm_num))
          (extMem_idx.mpr (by simp)) (word_x (0, 0))
      have t00 : ∀ k, chartWeakDeriv univ (planeDir 1) (F k (0, 0)) (F k (0, 1)) := fun k =>
        (hF k).step isOpen_univ (m := (0, 0)) (m' := (0, 1)) (extMem_idx.mpr (by norm_num))
          (extMem_idx.mpr (by simp)) (word_y (0, 0) rfl)
      have s01 : ∀ k, chartWeakDeriv univ (planeDir 0) (F k (0, 1)) (F k (1, 1)) := fun k =>
        (hF k).step isOpen_univ (m := (0, 1)) (m' := (1, 1)) (extMem_idx.mpr (by simp))
          (extMem_idx.mpr (show 1 + 1 ≤ n + 1 + 1 by omega)) (word_x (0, 1))
      have t01 : chartWeakDeriv univ (planeDir 1) (F i (0, 1)) (F i (0, 2)) :=
        (hF i).step isOpen_univ (m := (0, 1)) (m' := (0, 2)) (extMem_idx.mpr (by simp))
          (extMem_idx.mpr (show 0 + 2 ≤ n + 1 + 1 by omega)) (word_y (0, 1) rfl)
      have t10 : ∀ k, chartWeakDeriv univ (planeDir 1) (F k (1, 0)) (F k (1, 1)) := fun k =>
        extWd_comm (s00 k) (t00 k) (s01 k)
      have d : chartWeakDeriv univ (planeDir 1) (PJ L κ F i) (PJ L κ F' i) := by
        have a := weakAdd isOpen_univ (weakAdd isOpen_univ t01
          (weak_sum Finset.univ fun k _ => weak_angle (sM0 i k) (t10 k)))
          (weak_sum Finset.univ fun k _ => weak_angle (sN0 i k) (t00 k))
        have e0 : ((0, 0) : ℕ × ℕ) + (0, 1) = (0, 1) := rfl
        have e1 : ((1, 0) : ℕ × ℕ) + (0, 1) = (1, 1) := rfl
        have e2 : ((0, 1) : ℕ × ℕ) + (0, 1) = (0, 2) := rfl
        have eq : PJ L κ F' i = fun y => F i (0, 2) y + ∑ k, M0 L (y 0) i k * F k (1, 1) y +
            ∑ k, N0 L κ (y 0) i k * F k (0, 1) y := by
          funext y
          simp only [PJ, Pw, hF'def, e0, e1, e2]
        rw [eq]
        exact a
      have d' : chartWeakDeriv univ (planeDir 1) (PJ L κ F i) (H i (0, 1)) :=
        extWd_congr ((hH i).step isOpen_univ (m := (0, 0)) (m' := (0, 1))
          (extMem_idx.mpr (by norm_num)) (extMem_idx.mpr (by simp)) (word_y (0, 0) rfl))
          (hH i).ae_zero.symm Filter.EventuallyEq.rfl
      exact extWd_unique isOpen_univ d d'
    have high : jn (n + 1) F' ≤ C' * S := by
      refine (ih R hR (fun i => F i (0, 1)) F' H' jF' (fun i ab h => hC i _ (by
          simp only [Prod.fst_add, Prod.snd_add]; omega))
        (fun i => (jH' i).congr_fun (comm i).symm) (fun i ab h => hHm i _ (by
          simp only [Prod.fst_add, Prod.snd_add]; omega))).trans ?_
      rw [hC', mul_assoc]
      exact mul_le_mul_of_nonneg_left (jn_shift H (0, 1) rfl) hC0
    -- the derivative in `t`
    have ang : ∀ i, ∀ ab : ℕ × ℕ, ab.1 + ab.2 ≤ n + 1 →
        l2 (F i (ab + (1, 0))) ≤ SB * ((1 + C' + C) * S) := by
      intro i ab hab'
      have jG : IsWordJet univ (n + 1) (F i (1, 0)) (fun ab => F i (ab + (1, 0))) := by
        have := (hF i).shift isOpen_univ 0
        rwa [if_pos rfl] at this
      set Z : ι → ℕ × ℕ → PlaneCoord → ℝ := fun k cd x => H k cd x + (-1) * F' k cd x with hZ
      have jZ : ∀ k, IsWordJet univ (n + 1) (fun x => PJ L κ F k x + (-1) * F k (0, 1) x) (Z k) :=
        fun k => (hH k).add isOpen_univ ((jF' k).smul isOpen_univ (-1))
      set J : ℕ × ℕ → PlaneCoord → ℝ := fun ab x =>
        (∑ k, evalTerms (termsXY (fun y => Mi (y 0) i k) ab.2 ab.1) (Z k) x) +
          ∑ l, evalTerms (termsXY (fun y => -(Q (y 0) i l)) ab.2 ab.1) (F l) x with hJ
      have jJ : IsWordJet univ (n + 1) (F i (1, 0)) J := by
        have a := IsWordJet.sum isOpen_univ Finset.univ _ _ fun k (_ : k ∈ Finset.univ) =>
          (jZ k).mul isOpen_univ (smoothOnAll_angle (sMi i k))
        have b := IsWordJet.sum isOpen_univ Finset.univ _ _ fun l (_ : l ∈ Finset.univ) =>
          ((hF l).mono (show n + 1 ≤ n + 1 + 1 by omega)).mul isOpen_univ
            (smoothOnAll_angle ((sQ i l).neg))
        refine (a.add isOpen_univ b).congr_fun ?_
        have : ∀ᵐ y ∂(volume.restrict (univ : Set PlaneCoord)), ∀ l, f l y = F l (0, 0) y :=
          eventually_all.2 fun l => (hF l).ae_zero
        filter_upwards [this] with y hy
        simp only [hy]
        exact (solve F i y).symm
      have eq : F i (ab + (1, 0)) =ᵐ[volume.restrict univ] J ab :=
        weakWordUnique_ae univ isOpen_univ _ _ _ _ _ Filter.EventuallyEq.rfl
          (jG ab (extMem_idx.mpr hab')) (jJ ab (extMem_idx.mpr hab'))
      rw [l2_congr eq]
      have mF : ∀ k, ∀ cd ∈ chartMultiIndices (n + 1), Memℒp (F k cd) 2 μs := fun k cd h =>
        (hC k cd (by have := extMem_idx.mp h; omega)).memℒp
      have mF' : ∀ k, ∀ cd ∈ chartMultiIndices (n + 1), Memℒp (F' k cd) 2 μs := fun k cd h =>
        (hC k _ (by
          have := extMem_idx.mp h
          simp only [Prod.fst_add, Prod.snd_add]
          omega)).memℒp
      have mZ : ∀ k, ∀ cd ∈ chartMultiIndices (n + 1), Memℒp (Z k cd) 2 μs := fun k cd h =>
        (hHm k cd (extMem_idx.mp h)).add ((mF' k cd h).const_mul (-1))
      have meas : ∀ (a : PlaneCoord → ℝ), SmoothOnAll univ a →
          ∀ G : ℕ × ℕ → PlaneCoord → ℝ, (∀ cd ∈ chartMultiIndices (n + 1), Memℒp (G cd) 2 μs) →
          AEStronglyMeasurable (evalTerms (termsXY a ab.2 ab.1) G) μs := by
        intro a ha G hG
        have : ∀ L : List LeibnizTerm, (∀ t ∈ L, Continuous t.1) →
            (∀ t ∈ L, t.2 ∈ chartMultiIndices (n + 1)) →
            AEStronglyMeasurable (evalTerms L G) μs := by
          intro L
          induction L with
          | nil =>
            intro _ _
            have : evalTerms ([] : List LeibnizTerm) G = fun _ => 0 := by
              funext x
              simp [evalTerms]
            rw [this]
            exact aestronglyMeasurable_const
          | cons t L ihL =>
            intro c1 c2
            have : evalTerms (t :: L) G = fun x => t.1 x * G t.2 x + evalTerms L G x := by
              funext x
              simp [evalTerms]
            rw [this]
            exact ((c1 t (List.mem_cons_self _ _)).aestronglyMeasurable.mul
              (hG t.2 (c2 t (List.mem_cons_self _ _))).1).add
              (ihL (fun s hs => c1 s (List.mem_cons_of_mem _ hs))
                fun s hs => c2 s (List.mem_cons_of_mem _ hs))
        refine this _ (fun t ht => ?_) fun t ht => ?_
        · exact continuous_iff_continuousOn_univ.2 (smooth_termsXY isOpen_univ ha ab.2 ab.1 t ht 0).continuousOn
        · have hi := index_termsXY a ab.2 ab.1 t ht
          exact extMem_idx.mpr (by omega)
      have tA : ∀ k, Memℒp (evalTerms (termsXY (fun y => Mi (y 0) i k) ab.2 ab.1) (Z k)) 2 μs ∧
          l2 (evalTerms (termsXY (fun y => Mi (y 0) i k) ab.2 ab.1) (Z k)) ≤
            BA i k ab * ((1 + C') * S) := by
        intro k
        have a := l2_evalTerms (hBA0 i k ab)
          (meas _ (smoothOnAll_angle (sMi i k)) (Z k) (mZ k)) (mZ k)
          (hBA i k ab hab' (Z k))
        refine ⟨a.1, a.2.trans (mul_le_mul_of_nonneg_left ?_ (hBA0 _ _ _))⟩
        have s1 : ∑ cd ∈ chartMultiIndices (n + 1), l2 (Z k cd) ≤
            (∑ cd ∈ chartMultiIndices (n + 1), l2 (H k cd)) +
              ∑ cd ∈ chartMultiIndices (n + 1), l2 (F' k cd) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun cd h => ?_
          refine (l2_add_le (hHm k cd (extMem_idx.mp h)) ((mF' k cd h).const_mul (-1))).trans
            (add_le_add le_rfl (le_of_eq ?_))
          simp only [neg_one_mul, l2_neg]
        have s2 : ∑ cd ∈ chartMultiIndices (n + 1), l2 (H k cd) ≤ S :=
          Finset.single_le_sum (f := fun k => ∑ cd ∈ chartMultiIndices (n + 1), l2 (H k cd))
            (fun _ _ => Finset.sum_nonneg fun _ _ => l2_nonneg _) (Finset.mem_univ k)
        have s3 : ∑ cd ∈ chartMultiIndices (n + 1), l2 (F' k cd) ≤ C' * S :=
          (Finset.single_le_sum (f := fun k => ∑ cd ∈ chartMultiIndices (n + 1), l2 (F' k cd))
            (fun _ _ => Finset.sum_nonneg fun _ _ => l2_nonneg _) (Finset.mem_univ k)).trans high
        refine s1.trans ((add_le_add s2 s3).trans (le_of_eq ?_))
        ring
      have tQ : ∀ l, Memℒp (evalTerms (termsXY (fun y => -(Q (y 0) i l)) ab.2 ab.1) (F l)) 2 μs ∧
          l2 (evalTerms (termsXY (fun y => -(Q (y 0) i l)) ab.2 ab.1) (F l)) ≤
            BQ i l ab * (C * S) := by
        intro l
        have a := l2_evalTerms (hBQ0 i l ab)
          (meas _ (smoothOnAll_angle ((sQ i l).neg)) (F l) (mF l)) (mF l)
          (hBQ i l ab hab' (F l))
        refine ⟨a.1, a.2.trans (mul_le_mul_of_nonneg_left ?_ (hBQ0 _ _ _))⟩
        exact (Finset.single_le_sum (f := fun k => ∑ cd ∈ chartMultiIndices (n + 1), l2 (F k cd))
          (fun _ _ => Finset.sum_nonneg fun _ _ => l2_nonneg _) (Finset.mem_univ l)).trans low
      have total : l2 (J ab) ≤ (∑ k, BA i k ab * ((1 + C') * S)) + ∑ l, BQ i l ab * (C * S) := by
        refine (l2_add_le (memℒp_finset_sum _ fun k _ => (tA k).1)
          (memℒp_finset_sum _ fun l _ => (tQ l).1)).trans (add_le_add ?_ ?_)
        · exact (l2_sum_le _ fun k _ => (tA k).1).trans (Finset.sum_le_sum fun k _ => (tA k).2)
        · exact (l2_sum_le _ fun l _ => (tQ l).1).trans (Finset.sum_le_sum fun l _ => (tQ l).2)
      refine total.trans ?_
      have part : ∑ k, (BA i k ab + BQ i k ab) ≤ SB := by
        refine (Finset.single_le_sum
          (f := fun ab => ∑ k, (BA i k ab + BQ i k ab))
          (fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (hBA0 _ _ _) (hBQ0 _ _ _))
          (extMem_idx.mpr hab')).trans ?_
        exact Finset.single_le_sum
          (f := fun i => ∑ ab ∈ chartMultiIndices (n + 1), ∑ k, (BA i k ab + BQ i k ab))
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            add_nonneg (hBA0 _ _ _) (hBQ0 _ _ _)) (Finset.mem_univ i)
      have e1 : (1 + C') * S ≤ (1 + C' + C) * S :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC0) S0
      have e2 : C * S ≤ (1 + C' + C) * S :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (add_nonneg zero_le_one C'0)) S0
      have W0 : 0 ≤ (1 + C' + C) * S :=
        mul_nonneg (add_nonneg (add_nonneg zero_le_one C'0) hC0) S0
      refine le_trans ?_ (mul_le_mul_of_nonneg_right part W0)
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [add_mul (BA i k ab) (BQ i k ab)]
      exact add_le_add (mul_le_mul_of_nonneg_left e1 (hBA0 _ _ _))
        (mul_le_mul_of_nonneg_left e2 (hBQ0 _ _ _))
    -- conclusion
    have SBS : 0 ≤ SB * ((1 + C' + C) * S) :=
      mul_nonneg SB0 (mul_nonneg (add_nonneg (add_nonneg zero_le_one C'0) hC0) S0)
    have DS : D * S = C * S + C' * S + SB * ((1 + C' + C) * S) := by
      rw [hD]
      ring
    rw [DS]
    obtain ⟨a, b⟩ := ab
    simp only at hab
    by_cases h : a + b ≤ n + 1
    · refine ((le_jn F i (ab := (a, b)) h).trans low).trans ?_
      linarith [mul_nonneg C'0 S0]
    · rcases Nat.eq_zero_or_pos b with hb | hb
      · have e : ((a, b) : ℕ × ℕ) = (a - 1, 0) + (1, 0) := by
          simp only [Prod.mk_add_mk, Prod.mk.injEq]
          omega
        rw [e]
        refine (ang i (a - 1, 0) (show a - 1 + 0 ≤ n + 1 by omega)).trans ?_
        linarith [mul_nonneg hC0 S0, mul_nonneg C'0 S0]
      · have e : ((a, b) : ℕ × ℕ) = (a, b - 1) + (0, 1) := by
          simp only [Prod.mk_add_mk, Prod.mk.injEq]
          omega
        rw [e]
        refine ((le_jn F' i (ab := (a, b - 1)) (show a + (b - 1) ≤ n + 1 by omega)).trans
          high).trans ?_
        linarith [mul_nonneg hC0 S0]

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange
end
