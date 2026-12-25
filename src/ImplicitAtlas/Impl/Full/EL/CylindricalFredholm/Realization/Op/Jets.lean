import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Specs.Full.EL.SectionBanach
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.WeakMultiplier.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Extension.Basic
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.Local

/-!
# Weak derivative jets without integrability conditions

Coefficients with weighted bounds on all derivatives, their Leibniz expansions against jets of weak
derivatives on an open set (not necessarily relatively compact), and the translation and shift of
such jets.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op

open MeasureTheory Set Filter
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (weakMultiplier)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (extWd_congr extWd_unique extLocInt_congr extMem_idx extWd_comm extWord_unique extWord_append)
open scoped ENNReal Topology ContDiff

/-! ## Coefficients -/

def SmoothOnAll (U : Set PlaneCoord) (a : PlaneCoord → ℝ) : Prop :=
  ∀ m : ℕ, ContDiffOn ℝ m a U

/-- All derivatives of order at most `n` are bounded by multiples of the weight `w` on `U`. -/
def DerBdd (U : Set PlaneCoord) (w : PlaneCoord → ℝ) (n : ℕ) (a : PlaneCoord → ℝ) : Prop :=
  ∀ m ≤ n, ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ U, ‖iteratedFDeriv ℝ m a x‖ ≤ K * w x

theorem SmoothOnAll.dir {U : Set PlaneCoord} (hU : IsOpen U) {a : PlaneCoord → ℝ}
    (ha : SmoothOnAll U a) (v : PlaneCoord) : SmoothOnAll U (fun x => fderiv ℝ a x v) := fun m =>
  ((ha (m + 1)).fderiv_of_isOpen hU (by exact_mod_cast le_rfl)).clm_apply contDiffOn_const

theorem DerBdd.mono {U w n n' a} (h : DerBdd U w n a) (hn : n' ≤ n) : DerBdd U w n' a :=
  fun m hm => h m (hm.trans hn)

theorem DerBdd.dir {U : Set PlaneCoord} (hU : IsOpen U) {w a : PlaneCoord → ℝ} {n : ℕ}
    (ha : SmoothOnAll U a) (h : DerBdd U w (n + 1) a) (v : PlaneCoord) :
    DerBdd U w n (fun x => fderiv ℝ a x v) := by
  intro m hm
  obtain ⟨K, hK, hb⟩ := h (m + 1) (by omega)
  refine ⟨‖v‖ * K, mul_nonneg (norm_nonneg _) hK, fun x hx => ?_⟩
  have hc : ContDiffAt ℝ m (fderiv ℝ a) x :=
    ((ha (m + 1)).fderiv_of_isOpen hU (by exact_mod_cast le_rfl)).contDiffAt (hU.mem_nhds hx)
  refine (norm_iteratedFDeriv_clm_apply_const (c := v) hc le_rfl).trans ?_
  rw [norm_iteratedFDeriv_fderiv, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb x hx) (norm_nonneg _)

theorem DerBdd.uniform {U w n a} (hw : ∀ x, 0 ≤ w x) (h : DerBdd U w n a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m ≤ n, ∀ x ∈ U, ‖iteratedFDeriv ℝ m a x‖ ≤ K * w x := by
  choose K hK hb using fun m : Fin (n + 1) => h m (by omega)
  refine ⟨∑ m, K m, Finset.sum_nonneg fun m _ => hK m, fun m hm x hx => ?_⟩
  exact (hb ⟨m, by omega⟩ x hx).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ => hK i) (Finset.mem_univ _)) (hw x))

theorem DerBdd.mul {U : Set PlaneCoord} (hU : IsOpen U) {w1 w2 a b : PlaneCoord → ℝ} {n : ℕ}
    (ha : SmoothOnAll U a) (hb : SmoothOnAll U b) (hw1 : ∀ x, 0 ≤ w1 x) (hw2 : ∀ x, 0 ≤ w2 x)
    (h1 : DerBdd U w1 n a) (h2 : DerBdd U w2 n b) :
    DerBdd U (fun x => w1 x * w2 x) n (fun x => a x * b x) := by
  intro m hm
  obtain ⟨K1, hK1, hb1⟩ := h1.uniform hw1
  obtain ⟨K2, hK2, hb2⟩ := h2.uniform hw2
  refine ⟨∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (K1 * K2),
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hK1 hK2),
    fun x hx => ?_⟩
  have e : ∀ (f : PlaneCoord → ℝ) (j : ℕ),
      iteratedFDerivWithin ℝ j f U x = iteratedFDeriv ℝ j f x := fun f j =>
    iteratedFDerivWithin_of_isOpen j hU hx
  rw [← e]
  refine (norm_iteratedFDerivWithin_mul_le (N := (m : WithTop ℕ∞)) (ha m) (hb m)
    hU.uniqueDiffOn hx le_rfl).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [e, e]
  calc (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i a x‖ * ‖iteratedFDeriv ℝ (m - i) b x‖
      ≤ (m.choose i : ℝ) * (K1 * w1 x) * (K2 * w2 x) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hb1 i (by omega) x hx) (Nat.cast_nonneg _))
          (hb2 (m - i) (by omega) x hx) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hK1 (hw1 x)))
    _ = (m.choose i : ℝ) * (K1 * K2) * (w1 x * w2 x) := by ring

/-- The exponential of an affine function is bounded by itself with all derivatives. -/
theorem derBdd_exp (U : Set PlaneCoord) (L : PlaneCoord →L[ℝ] ℝ) (c : ℝ) (n : ℕ) :
    DerBdd U (fun x => Real.exp (L x + c)) n (fun x => Real.exp (L x + c)) := by
  intro m _
  refine ⟨‖L‖ ^ m, by positivity, fun x _ => ?_⟩
  set h : ℝ → ℝ := fun t => Real.exp c * Real.exp t with hh
  have e : (fun x => Real.exp (L x + c)) = h ∘ L := by
    funext y
    simp [hh, Real.exp_add, mul_comm]
  have hsm : ContDiff ℝ (m : WithTop ℕ∞) h := contDiff_const.mul Real.contDiff_exp
  rw [e, L.iteratedFDeriv_comp_right hsm x le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hd : deriv h = h := by
    funext t
    exact ((Real.hasDerivAt_exp t).const_mul (Real.exp c)).deriv
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
    Function.iterate_fixed hd]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity)
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)),
    ← Real.exp_add, add_comm]
  exact congrFun e x

/-! ## Leibniz expansions -/

abbrev LeibnizTerm : Type := (PlaneCoord → ℝ) × (ℕ × ℕ)

def evalTerms (L : List LeibnizTerm) (G : ℕ × ℕ → PlaneCoord → ℝ) : PlaneCoord → ℝ :=
  fun x => (L.map fun t => t.1 x * G t.2 x).sum

def stepTerms (v : PlaneCoord) (e : ℕ × ℕ → ℕ × ℕ) (L : List LeibnizTerm) : List LeibnizTerm :=
  (L.map fun t => (t.1, e t.2)) ++ L.map fun t => (fun x => fderiv ℝ t.1 x v, t.2)

def termsY (a : PlaneCoord → ℝ) : ℕ → List LeibnizTerm
  | 0 => [(a, (0, 0))]
  | j + 1 => stepTerms (planeDir 1) (fun m => (m.1, m.2 + 1)) (termsY a j)

def termsXY (a : PlaneCoord → ℝ) (j : ℕ) : ℕ → List LeibnizTerm
  | 0 => termsY a j
  | i + 1 => stepTerms (planeDir 0) (fun m => (m.1 + 1, m.2)) (termsXY a j i)

theorem smooth_step {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {e : ℕ × ℕ → ℕ × ℕ} {L : List LeibnizTerm} (hL : ∀ t ∈ L, SmoothOnAll U t.1) :
    ∀ t ∈ stepTerms v e L, SmoothOnAll U t.1 := by
  intro t ht
  simp only [stepTerms, List.mem_append, List.mem_map] at ht
  obtain ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ := ht
  · exact hL s hs
  · exact (hL s hs).dir hU v

theorem smooth_termsY {U : Set PlaneCoord} (hU : IsOpen U) {a : PlaneCoord → ℝ}
    (ha : SmoothOnAll U a) (j : ℕ) : ∀ t ∈ termsY a j, SmoothOnAll U t.1 := by
  induction j with
  | zero =>
    intro t ht
    simp only [termsY, List.mem_singleton] at ht
    subst ht
    exact ha
  | succ j ih => exact smooth_step hU ih

theorem smooth_termsXY {U : Set PlaneCoord} (hU : IsOpen U) {a : PlaneCoord → ℝ}
    (ha : SmoothOnAll U a) (j i : ℕ) : ∀ t ∈ termsXY a j i, SmoothOnAll U t.1 := by
  induction i with
  | zero => exact smooth_termsY hU ha j
  | succ i ih => exact smooth_step hU ih

theorem bdd_step {U : Set PlaneCoord} (hU : IsOpen U) {w : PlaneCoord → ℝ} {v : PlaneCoord}
    {e : ℕ × ℕ → ℕ × ℕ} {L : List LeibnizTerm} {n : ℕ} (hs : ∀ t ∈ L, SmoothOnAll U t.1)
    (hL : ∀ t ∈ L, DerBdd U w (n + 1) t.1) :
    ∀ t ∈ stepTerms v e L, DerBdd U w n t.1 := by
  intro t ht
  simp only [stepTerms, List.mem_append, List.mem_map] at ht
  obtain ⟨s, hs', rfl⟩ | ⟨s, hs', rfl⟩ := ht
  · exact (hL s hs').mono (Nat.le_succ n)
  · exact (hL s hs').dir hU (hs s hs') v

theorem bdd_termsY {U : Set PlaneCoord} (hU : IsOpen U) {w a : PlaneCoord → ℝ}
    (ha : SmoothOnAll U a) (j : ℕ) :
    ∀ n, DerBdd U w (n + j) a → ∀ t ∈ termsY a j, DerBdd U w n t.1 := by
  induction j with
  | zero =>
    intro n h t ht
    simp only [termsY, List.mem_singleton] at ht
    subst ht
    exact h
  | succ j ih =>
    intro n h
    have h' : DerBdd U w (n + 1 + j) a := by
      rwa [show n + 1 + j = n + (j + 1) by omega]
    exact bdd_step hU (smooth_termsY hU ha j) (ih (n + 1) h')

theorem bdd_termsXY {U : Set PlaneCoord} (hU : IsOpen U) {w a : PlaneCoord → ℝ}
    (ha : SmoothOnAll U a) (j i : ℕ) :
    ∀ n, DerBdd U w (n + i + j) a → ∀ t ∈ termsXY a j i, DerBdd U w n t.1 := by
  induction i with
  | zero => exact fun n h => bdd_termsY hU ha j n h
  | succ i ih =>
    intro n h
    have h' : DerBdd U w (n + 1 + i + j) a := by
      rwa [show n + 1 + i + j = n + (i + 1) + j by omega]
    exact bdd_step hU (smooth_termsXY hU ha j i) (ih (n + 1) h')

theorem index_termsY (a : PlaneCoord → ℝ) (j : ℕ) :
    ∀ t ∈ termsY a j, t.2.1 = 0 ∧ t.2.2 ≤ j := by
  induction j with
  | zero =>
    intro t ht
    simp only [termsY, List.mem_singleton] at ht
    subst ht
    exact ⟨rfl, le_rfl⟩
  | succ j ih =>
    intro t ht
    simp only [termsY, stepTerms, List.mem_append, List.mem_map] at ht
    obtain ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ := ht
    · exact ⟨(ih s hs).1, Nat.succ_le_succ (ih s hs).2⟩
    · exact ⟨(ih s hs).1, (ih s hs).2.trans (Nat.le_succ j)⟩

theorem index_termsXY (a : PlaneCoord → ℝ) (j i : ℕ) :
    ∀ t ∈ termsXY a j i, t.2.1 ≤ i ∧ t.2.2 ≤ j := by
  induction i with
  | zero =>
    intro t ht
    have h := index_termsY a j t ht
    exact ⟨h.1.le, h.2⟩
  | succ i ih =>
    intro t ht
    simp only [termsXY, stepTerms, List.mem_append, List.mem_map] at ht
    obtain ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ := ht
    · exact ⟨Nat.succ_le_succ (ih s hs).1, (ih s hs).2⟩
    · exact ⟨(ih s hs).1.trans (Nat.le_succ i), (ih s hs).2⟩

/-! ## Weak derivative calculus -/

theorem weakConst (U : Set PlaneCoord) (v : PlaneCoord) (c : ℝ) :
    chartWeakDeriv U v (fun _ => c) (fun _ => 0) := by
  refine ⟨(locallyIntegrable_const c).locallyIntegrableOn U,
    (locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn U, fun φ hφ => ?_⟩
  have h0 : ∫ x, fderiv ℝ φ x v = 0 := by
    have hcd : Continuous fun x => fderiv ℝ φ x v :=
      ((hφ.1 1).continuous_fderiv le_rfl).clm_apply continuous_const
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ : PlaneCoord => (1 : ℝ)) (g := φ) (v := v)
      (by simp) (by
        simpa using hcd.integrable_of_hasCompactSupport (hφ.2.1.fderiv_apply (𝕜 := ℝ) v))
      (by simpa using (hφ.1 0).continuous.integrable_of_hasCompactSupport hφ.2.1)
      (differentiable_const _) ((hφ.1 1).differentiable le_rfl)
    simpa using h
  have h1 : ∫ x in U, fderiv ℝ φ x v = ∫ x, fderiv ℝ φ x v := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have : fderiv ℝ φ x = 0 := by
      by_contra hh
      exact hx (hφ.2.2 (support_fderiv_subset ℝ hh))
    simp [this]
  rw [integral_mul_left, h1, h0]
  simp

theorem weakAdd {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {f g F G : PlaneCoord → ℝ} (hf : chartWeakDeriv U v f F) (hg : chartWeakDeriv U v g G) :
    chartWeakDeriv U v (fun x => f x + g x) (fun x => F x + G x) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, ?_⟩
  intro φ hφ
  have hd := test_fderiv hφ v
  simp only [add_mul]
  rw [integral_add (hd.integrableOn_mul hU hf.1) (hd.integrableOn_mul hU hg.1),
    integral_add (hφ.integrableOn_mul hU hf.2.1) (hφ.integrableOn_mul hU hg.2.1),
    hf.2.2 φ hφ, hg.2.2 φ hφ, neg_add]

theorem weakSmul {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord} (c : ℝ)
    {f F : PlaneCoord → ℝ} (hf : chartWeakDeriv U v f F) :
    chartWeakDeriv U v (fun x => c * f x) (fun x => c * F x) := by
  have h := weakMultiplier U hU v (fun _ => c) f F (fun _ => contDiffOn_const) hf
  simpa using h

/-- One application of the product rule to a Leibniz expansion. -/
theorem weakEval {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {e : ℕ × ℕ → ℕ × ℕ} {G : ℕ × ℕ → PlaneCoord → ℝ} (L : List LeibnizTerm)
    (hs : ∀ t ∈ L, SmoothOnAll U t.1)
    (hG : ∀ t ∈ L, chartWeakDeriv U v (G t.2) (G (e t.2))) :
    chartWeakDeriv U v (evalTerms L G) (evalTerms (stepTerms v e L) G) := by
  have e2 : evalTerms (stepTerms v e L) G = fun x => (L.map fun t =>
      t.1 x * G (e t.2) x + G t.2 x * fderiv ℝ t.1 x v).sum := by
    funext x
    simp only [evalTerms, stepTerms, List.map_append, List.sum_append, List.map_map,
      Function.comp_def]
    rw [← List.sum_map_add]
    exact congrArg List.sum (List.map_congr_left fun t _ => by ring)
  rw [e2]
  clear e2
  induction L with
  | nil => simpa [evalTerms] using weakConst U v 0
  | cons t L ih =>
    have h1 := weakMultiplier U hU v t.1 (G t.2) (G (e t.2)) (hs t (List.mem_cons_self _ _))
      (hG t (List.mem_cons_self _ _))
    have h2 := ih (fun s h => hs s (List.mem_cons_of_mem _ h))
      (fun s h => hG s (List.mem_cons_of_mem _ h))
    simpa only [evalTerms, List.map_cons, List.sum_cons] using weakAdd hU h1 h2

/-! ## Jets of weak derivatives -/

/-- A family of weak derivatives of `f` along all words of length at most `n`. -/
def IsWordJet (U : Set PlaneCoord) (n : ℕ) (f : PlaneCoord → ℝ)
    (F : ℕ × ℕ → PlaneCoord → ℝ) : Prop :=
  ∀ ab ∈ chartMultiIndices n, chartWeakDerivWord U (chartDirectionWord ab) f (F ab)

theorem word_x (m : ℕ × ℕ) :
    chartDirectionWord (m.1 + 1, m.2) = planeDir 0 :: chartDirectionWord m := by
  simp [chartDirectionWord, List.replicate_succ]

theorem word_y (m : ℕ × ℕ) (h : m.1 = 0) :
    chartDirectionWord (m.1, m.2 + 1) = planeDir 1 :: chartDirectionWord m := by
  simp [chartDirectionWord, h, List.replicate_succ]

theorem IsWordJet.mono {U n n' f F} (h : IsWordJet U n f F) (hn : n' ≤ n) :
    IsWordJet U n' f F := fun ab hab =>
  h ab (extMem_idx.mpr ((extMem_idx.mp hab).trans hn))

theorem IsWordJet.ae_zero {U n f F} (h : IsWordJet U n f F) : f =ᵐ[volume.restrict U] F (0, 0) :=
  h (0, 0) (extMem_idx.mpr (Nat.zero_le n))

theorem IsWordJet.congr_fun {U n f f' F} (h : IsWordJet U n f F)
    (hf : f =ᵐ[volume.restrict U] f') : IsWordJet U n f' F := fun ab hab =>
  chartWeakDerivWord_congr U _ hf _ |>.mp (h ab hab)

/-- Consecutive entries of a jet are weak derivatives of each other. -/
theorem IsWordJet.step {U n f F} (hU : IsOpen U) (h : IsWordJet U n f F) {v : PlaneCoord}
    {m m' : ℕ × ℕ} (hm : m ∈ chartMultiIndices n) (hm' : m' ∈ chartMultiIndices n)
    (hw : chartDirectionWord m' = v :: chartDirectionWord m) :
    chartWeakDeriv U v (F m) (F m') := by
  have hb := h m' hm'
  rw [hw] at hb
  obtain ⟨c, hc, hd⟩ := hb
  have e := weakWordUnique_ae U hU _ f f (F m) c Filter.EventuallyEq.rfl (h m hm) hc
  exact extWd_congr hd e.symm Filter.EventuallyEq.rfl

/-- The product of a jet with a smooth coefficient. -/
theorem IsWordJet.mul {U n f F} (hU : IsOpen U) (h : IsWordJet U n f F) {a : PlaneCoord → ℝ}
    (ha : SmoothOnAll U a) :
    IsWordJet U n (fun x => a x * f x) (fun ab => evalTerms (termsXY a ab.2 ab.1) F) := by
  have hy : ∀ j, j ≤ n → chartWeakDerivWord U (chartDirectionWord (0, j))
      (fun x => a x * f x) (evalTerms (termsY a j) F) := by
    intro j
    induction j with
    | zero =>
      intro _
      show (fun x => a x * f x) =ᵐ[volume.restrict U] evalTerms (termsY a 0) F
      filter_upwards [h.ae_zero] with x hx
      simp [evalTerms, termsY, hx]
    | succ j ih =>
      intro hj
      have hw : chartDirectionWord (0, j + 1) = planeDir 1 :: chartDirectionWord (0, j) :=
        word_y (0, j) rfl
      rw [hw]
      refine ⟨evalTerms (termsY a j) F, ih (by omega),
        weakEval hU (termsY a j) (smooth_termsY hU ha j) fun t ht => ?_⟩
      have hi := index_termsY a j t ht
      exact h.step hU (extMem_idx.mpr (by omega))
        (extMem_idx.mpr (show t.2.1 + (t.2.2 + 1) ≤ n by omega)) (word_y t.2 hi.1)
  have hxy : ∀ i j, i + j ≤ n → chartWeakDerivWord U (chartDirectionWord (i, j))
      (fun x => a x * f x) (evalTerms (termsXY a j i) F) := by
    intro i
    induction i with
    | zero =>
      intro j hj
      exact hy j (by omega)
    | succ i ih =>
      intro j hj
      have hw : chartDirectionWord (i + 1, j) = planeDir 0 :: chartDirectionWord (i, j) :=
        word_x (i, j)
      rw [hw]
      refine ⟨evalTerms (termsXY a j i) F, ih j (by omega),
        weakEval hU (termsXY a j i) (smooth_termsXY hU ha j i) fun t ht => ?_⟩
      have hi := index_termsXY a j i t ht
      exact h.step hU (extMem_idx.mpr (by omega))
        (extMem_idx.mpr (show t.2.1 + 1 + t.2.2 ≤ n by omega)) (word_x t.2)
  exact fun ab hab => hxy ab.1 ab.2 (extMem_idx.mp hab)

theorem word_add {U : Set PlaneCoord} (hU : IsOpen U) (w : List PlaneCoord)
    {f g F G : PlaneCoord → ℝ} (hf : chartWeakDerivWord U w f F)
    (hg : chartWeakDerivWord U w g G) :
    chartWeakDerivWord U w (fun x => f x + g x) (fun x => F x + G x) := by
  induction w generalizing F G with
  | nil => exact Filter.EventuallyEq.add hf hg
  | cons v w ih =>
    obtain ⟨h1, hw1, hd1⟩ := hf
    obtain ⟨h2, hw2, hd2⟩ := hg
    exact ⟨_, ih hw1 hw2, weakAdd hU hd1 hd2⟩

theorem word_smul {U : Set PlaneCoord} (hU : IsOpen U) (c : ℝ) (w : List PlaneCoord)
    {f F : PlaneCoord → ℝ} (hf : chartWeakDerivWord U w f F) :
    chartWeakDerivWord U w (fun x => c * f x) (fun x => c * F x) := by
  induction w generalizing F with
  | nil =>
    change f =ᵐ[volume.restrict U] F at hf
    show (fun x => c * f x) =ᵐ[volume.restrict U] fun x => c * F x
    filter_upwards [hf] with x hx
    rw [hx]
  | cons v w ih =>
    obtain ⟨h1, hw1, hd1⟩ := hf
    exact ⟨_, ih hw1, weakSmul hU c hd1⟩

theorem IsWordJet.add {U n f g F G} (hU : IsOpen U) (hf : IsWordJet U n f F)
    (hg : IsWordJet U n g G) :
    IsWordJet U n (fun x => f x + g x) (fun ab x => F ab x + G ab x) := fun ab hab =>
  word_add hU _ (hf ab hab) (hg ab hab)

theorem IsWordJet.smul {U n f F} (hU : IsOpen U) (c : ℝ) (hf : IsWordJet U n f F) :
    IsWordJet U n (fun x => c * f x) (fun ab x => c * F ab x) := fun ab hab =>
  word_smul hU c _ (hf ab hab)

theorem IsWordJet.zero (U : Set PlaneCoord) (n : ℕ) :
    IsWordJet U n (fun _ => 0) (fun _ _ => 0) := by
  intro ab _
  generalize chartDirectionWord ab = w
  induction w with
  | nil => exact Filter.EventuallyEq.rfl
  | cons v w ih => exact ⟨_, ih, weakConst U v 0⟩

theorem IsWordJet.sum {α : Type*} {U n} (hU : IsOpen U) (s : Finset α)
    (f : α → PlaneCoord → ℝ) (F : α → ℕ × ℕ → PlaneCoord → ℝ)
    (h : ∀ a ∈ s, IsWordJet U n (f a) (F a)) :
    IsWordJet U n (fun x => ∑ a ∈ s, f a x) (fun ab x => ∑ a ∈ s, F a ab x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact IsWordJet.zero U n
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add hU
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- The jet of a constant function. -/
def constJet (c : ℝ) : ℕ × ℕ → PlaneCoord → ℝ :=
  fun ab _ => if ab = (0, 0) then c else 0

theorem IsWordJet.const (U : Set PlaneCoord) (n : ℕ) (c : ℝ) :
    IsWordJet U n (fun _ => c) (constJet c) := by
  have key : ∀ (w : List PlaneCoord), w ≠ [] →
      chartWeakDerivWord U w (fun _ => c) (fun _ => 0) := by
    intro w
    induction w with
    | nil => exact fun h => absurd rfl h
    | cons v w ih =>
      intro _
      cases w with
      | nil => exact ⟨fun _ => c, Filter.EventuallyEq.rfl, weakConst U v c⟩
      | cons v' w => exact ⟨fun _ => 0, ih (by simp), weakConst U v 0⟩
  intro ab _
  by_cases h : ab = (0, 0)
  · subst h
    show (fun _ => c) =ᵐ[volume.restrict U] constJet c (0, 0)
    exact Filter.EventuallyEq.of_eq (funext fun _ => by simp [constJet])
  · have hw : chartDirectionWord ab ≠ [] := by
      intro hw
      apply h
      simp only [chartDirectionWord, List.append_eq_nil, List.replicate_eq_nil] at hw
      exact Prod.ext hw.1 hw.2
    have e : constJet c ab = fun _ => 0 := funext fun _ => by simp only [constJet, if_neg h]
    rw [e]
    exact key _ hw

/-- Shifting a jet by a unit multi-index gives a jet of a first derivative. -/
theorem IsWordJet.shift {U n f G} (hU : IsOpen U) (hG : IsWordJet U (n + 1) f G) (d : Fin 2) :
    IsWordJet U n (G (if d = 0 then (1, 0) else (0, 1)))
      (fun ab => G (ab + if d = 0 then (1, 0) else (0, 1))) := by
  have word : ∀ a b : ℕ, a + b ≤ n + 1 → chartWeakDerivWord U
    (List.replicate a (planeDir 0) ++ List.replicate b (planeDir 1)) f (G (a, b)) :=
    fun a b h => hG (a, b) (extMem_idx.mpr h)
  intro ab hab
  obtain ⟨a, b⟩ := ab
  have h : a + b ≤ n := extMem_idx.mp hab
  unfold chartDirectionWord
  fin_cases d
  · show chartWeakDerivWord U (List.replicate a (planeDir 0) ++ List.replicate b (planeDir 1))
      (G (1, 0)) (G (a + 1, b))
    have hP : ∀ b, b ≤ n + 1 → chartWeakDerivWord U (List.replicate b (planeDir 1)) f
        (G (0, b)) := fun b hb => by simpa using word 0 b (by omega)
    have hPQ : ∀ b, b ≤ n → chartWeakDeriv U (planeDir 0) (G (0, b)) (G (1, b)) := by
      intro b hb
      have h1 : chartWeakDerivWord U (planeDir 0 :: List.replicate b (planeDir 1)) f
          (G (1, b)) := word 1 b (by omega)
      obtain ⟨m, hm, hd⟩ := h1
      exact extWd_congr hd (extWord_unique hU _ f _ _ hm (hP b (by omega)))
        (EventuallyEq.refl _ _)
    have hPP : ∀ b, b ≤ n → chartWeakDeriv U (planeDir 1) (G (0, b)) (G (0, b + 1)) := by
      intro b hb
      have h1 := hP (b + 1) (by omega)
      rw [List.replicate_succ] at h1
      obtain ⟨m, hm, hd⟩ := h1
      exact extWd_congr hd (extWord_unique hU _ f _ _ hm (hP b (by omega)))
        (EventuallyEq.refl _ _)
    have hQ : ∀ b, b ≤ n → chartWeakDerivWord U (List.replicate b (planeDir 1)) (G (1, 0))
        (G (1, b)) := by
      intro b
      induction b with
      | zero => exact fun _ => EventuallyEq.refl _ _
      | succ b ih =>
        intro hb
        rw [List.replicate_succ]
        exact ⟨G (1, b), ih (by omega),
          extWd_comm (hPQ b (by omega)) (hPP b (by omega)) (hPQ (b + 1) hb)⟩
    have h1 := word (a + 1) b (by omega)
    rw [List.replicate_succ', List.append_assoc] at h1
    obtain ⟨m, hm, hd⟩ := (extWord_append _ _ _ _).mp h1
    have hm' : m =ᵐ[volume.restrict U] G (1, b) :=
      extWord_unique hU _ f _ _ hm (word 1 b (by omega))
    exact (extWord_append _ _ _ _).mpr
      ⟨G (1, b), hQ b (by omega), (chartWeakDerivWord_congr U _ hm' _).mp hd⟩
  · show chartWeakDerivWord U (List.replicate a (planeDir 0) ++ List.replicate b (planeDir 1))
      (G (0, 1)) (G (a, b + 1))
    have h1 := word a (b + 1) (by omega)
    rw [List.replicate_succ', ← List.append_assoc] at h1
    obtain ⟨m, hm, hd⟩ := (extWord_append _ _ _ _).mp h1
    have h01 : chartWeakDerivWord U [planeDir 1] f (G (0, 1)) := by
      simpa using word 0 1 (by omega)
    have hm' : m =ᵐ[volume.restrict U] G (0, 1) := extWord_unique hU _ f _ _ hm h01
    exact (chartWeakDerivWord_congr U _ hm' _).mp hd

/-! ## Translations -/

theorem setIntegral_translate {U : Set PlaneCoord} (hUm : MeasurableSet U) (c : PlaneCoord)
    (hinv : ∀ x, x + c ∈ U ↔ x ∈ U) (F : PlaneCoord → ℝ) :
    ∫ x in U, F (x + c) = ∫ y in U, F y := by
  rw [← integral_indicator hUm, ← integral_indicator hUm,
    ← integral_add_right_eq_self (U.indicator F) c]
  congr 1
  funext x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx, indicator_of_mem ((hinv x).2 hx)]
  · rw [indicator_of_not_mem hx, indicator_of_not_mem (fun h => hx ((hinv x).1 h))]

theorem ae_translate {U : Set PlaneCoord} (c : PlaneCoord) (hinv : ∀ x, x + c ∈ U ↔ x ∈ U)
    {f g : PlaneCoord → ℝ} (h : f =ᵐ[volume.restrict U] g) (hUm : MeasurableSet U) :
    (fun x => f (x + c)) =ᵐ[volume.restrict U] fun x => g (x + c) := by
  have hp : (fun x : PlaneCoord => x + c) ⁻¹' U = U := by
    ext x
    exact hinv x
  have hm := (measurePreserving_add_right (volume : Measure PlaneCoord) c).restrict_preimage hUm
  rw [hp] at hm
  exact hm.quasiMeasurePreserving.ae_eq_comp h

theorem locInt_translate {U : Set PlaneCoord} (hU : IsOpen U) (c : PlaneCoord)
    (hinv : ∀ x, x + c ∈ U ↔ x ∈ U) {g : PlaneCoord → ℝ}
    (hg : LocallyIntegrableOn g U volume) :
    LocallyIntegrableOn (fun x => g (x + c)) U volume :=
  (locallyIntegrableOn_iff hU.isLocallyClosed).mpr fun K hK hKc => by
    have hK' : IsCompact ((fun x => x + c) '' K) := hKc.image (continuous_add_right c)
    have hsub : (fun x => x + c) '' K ⊆ U := by
      rintro _ ⟨x, hx, rfl⟩
      exact (hinv x).2 (hK hx)
    have h := hg.integrableOn_compact_subset hsub hK'
    have := ((measurePreserving_add_right (volume : Measure PlaneCoord) c).integrableOn_comp_preimage
      (Homeomorph.addRight c).measurableEmbedding).2 h
    rwa [Set.preimage_image_eq _ (add_left_injective c)] at this

theorem weakDeriv_translate {U : Set PlaneCoord} (hU : IsOpen U) (c : PlaneCoord)
    (hinv : ∀ x, x + c ∈ U ↔ x ∈ U) {v : PlaneCoord} {f g : PlaneCoord → ℝ}
    (h : chartWeakDeriv U v f g) :
    chartWeakDeriv U v (fun x => f (x + c)) (fun x => g (x + c)) := by
  refine ⟨locInt_translate hU c hinv h.1, locInt_translate hU c hinv h.2.1, fun φ hφ => ?_⟩
  set ψ : PlaneCoord → ℝ := fun x => φ (x - c) with hψ
  have hψt : IsChartTestFunction U ψ := by
    have hK : IsCompact ((fun x => x + c) '' tsupport φ) :=
      hφ.2.1.image (continuous_add_right c)
    have hs : tsupport ψ ⊆ (fun x => x + c) '' tsupport φ := by
      refine closure_minimal (fun x hx => ?_) hK.isClosed
      exact ⟨x - c, subset_tsupport φ hx, sub_add_cancel x c⟩
    refine ⟨fun m => (hφ.1 m).comp (contDiff_id.sub contDiff_const),
      hK.of_isClosed_subset (isClosed_tsupport ψ) hs, hs.trans ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (hinv x).2 (hφ.2.2 hx)
  have hfd : ∀ y, fderiv ℝ ψ y = fderiv ℝ φ (y - c) := by
    intro y
    have h1 := (((hφ.1 1).differentiable le_rfl) (y - c)).hasFDerivAt
    have h2 := h1.comp y ((hasFDerivAt_id y).sub_const c)
    exact h2.fderiv.trans (ContinuousLinearMap.comp_id _)
  have e1 : (∫ x in U, f (x + c) * fderiv ℝ φ x v) = ∫ y in U, f y * fderiv ℝ ψ y v := by
    rw [← setIntegral_translate hU.measurableSet c hinv (fun y => f y * fderiv ℝ ψ y v)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hfd, add_sub_cancel_right]
  have e2 : (∫ x in U, g (x + c) * φ x) = ∫ y in U, g y * ψ y := by
    rw [← setIntegral_translate hU.measurableSet c hinv (fun y => g y * ψ y)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hψ, add_sub_cancel_right]
  rw [e1, e2]
  exact h.2.2 ψ hψt

theorem word_translate {U : Set PlaneCoord} (hU : IsOpen U) (c : PlaneCoord)
    (hinv : ∀ x, x + c ∈ U ↔ x ∈ U) (w : List PlaneCoord) {f g : PlaneCoord → ℝ}
    (h : chartWeakDerivWord U w f g) :
    chartWeakDerivWord U w (fun x => f (x + c)) (fun x => g (x + c)) := by
  induction w generalizing g with
  | nil => exact ae_translate c hinv h hU.measurableSet
  | cons v w ih =>
    obtain ⟨m, hm, hd⟩ := h
    exact ⟨_, ih hm, weakDeriv_translate hU c hinv hd⟩

/-- The entries of a jet of a periodic function are periodic. -/
theorem IsWordJet.periodic {U n f F} (hU : IsOpen U) (h : IsWordJet U n f F) (c : PlaneCoord)
    (hinv : ∀ x, x + c ∈ U ↔ x ∈ U)
    (hf : (fun x => f (x + c)) =ᵐ[volume.restrict U] f) {ab : ℕ × ℕ}
    (hab : ab ∈ chartMultiIndices n) :
    (fun x => F ab (x + c)) =ᵐ[volume.restrict U] F ab :=
  weakWordUnique_ae U hU _ _ _ _ _ hf (word_translate hU c hinv _ (h ab hab)) (h ab hab)

/-! ## Pointwise bounds -/

theorem evalTerms_bound {U : Set PlaneCoord} {w : PlaneCoord → ℝ} (hw : ∀ x, 0 ≤ w x)
    (n : ℕ) (L : List LeibnizTerm) (hb : ∀ t ∈ L, DerBdd U w 0 t.1)
    (hi : ∀ t ∈ L, t.2 ∈ chartMultiIndices n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ F : ℕ × ℕ → PlaneCoord → ℝ, ∀ x ∈ U,
      |evalTerms L F x| ≤ K * w x * ∑ ab ∈ chartMultiIndices n, |F ab x| := by
  induction L with
  | nil =>
    refine ⟨0, le_rfl, fun F x _ => ?_⟩
    simp [evalTerms]
  | cons t L ih =>
    obtain ⟨K, hK, hKb⟩ := ih (fun s h => hb s (List.mem_cons_of_mem _ h))
      (fun s h => hi s (List.mem_cons_of_mem _ h))
    obtain ⟨B, hB, hBb⟩ := hb t (List.mem_cons_self _ _) 0 le_rfl
    refine ⟨B + K, add_nonneg hB hK, fun F x hx => ?_⟩
    have h1 : |t.1 x * F t.2 x| ≤ B * w x * ∑ ab ∈ chartMultiIndices n, |F ab x| := by
      rw [abs_mul]
      refine mul_le_mul ?_ (Finset.single_le_sum (f := fun ab => |F ab x|)
        (fun _ _ => abs_nonneg _) (hi t (List.mem_cons_self _ _))) (abs_nonneg _)
        (mul_nonneg hB (hw x))
      have := hBb x hx
      rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    have e : evalTerms (t :: L) F x = t.1 x * F t.2 x + evalTerms L F x := by
      simp [evalTerms]
    rw [e, add_mul, add_mul]
    exact (abs_add _ _).trans (add_le_add h1 (hKb F x hx))

/-- The entries of the product jet are bounded by the weight times the sum of the jet. -/
theorem productJet_bound {U : Set PlaneCoord} (hU : IsOpen U) {w a : PlaneCoord → ℝ}
    (hw : ∀ x, 0 ≤ w x) (ha : SmoothOnAll U a) (n : ℕ) (hb : DerBdd U w n a)
    {ab : ℕ × ℕ} (hab : ab ∈ chartMultiIndices n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ F : ℕ × ℕ → PlaneCoord → ℝ, ∀ x ∈ U,
      |evalTerms (termsXY a ab.2 ab.1) F x| ≤
        K * w x * ∑ cd ∈ chartMultiIndices n, |F cd x| := by
  have h := extMem_idx.mp hab
  refine evalTerms_bound hw n _ ?_ ?_
  · exact bdd_termsXY hU ha ab.2 ab.1 0 (hb.mono (by omega))
  · intro t ht
    have hi := index_termsXY a ab.2 ab.1 t ht
    exact extMem_idx.mpr (by omega)

theorem evalTerms_aemeasurable {U : Set PlaneCoord} (hUm : MeasurableSet U)
    (L : List LeibnizTerm) (hs : ∀ t ∈ L, ContinuousOn t.1 U)
    (F : ℕ × ℕ → PlaneCoord → ℝ)
    (hF : ∀ t ∈ L, AEStronglyMeasurable (F t.2) (volume.restrict U)) :
    AEStronglyMeasurable (evalTerms L F) (volume.restrict U) := by
  induction L with
  | nil =>
    have e : evalTerms [] F = fun _ => (0 : ℝ) := by
      funext x
      simp [evalTerms]
    rw [e]
    exact aestronglyMeasurable_const
  | cons t L ih =>
    have e : evalTerms (t :: L) F = fun x => t.1 x * F t.2 x + evalTerms L F x := by
      funext x
      simp [evalTerms]
    rw [e]
    exact (((hs t (List.mem_cons_self _ _)).aestronglyMeasurable hUm).mul
      (hF t (List.mem_cons_self _ _))).add
      (ih (fun s h => hs s (List.mem_cons_of_mem _ h))
        (fun s h => hF s (List.mem_cons_of_mem _ h)))

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
