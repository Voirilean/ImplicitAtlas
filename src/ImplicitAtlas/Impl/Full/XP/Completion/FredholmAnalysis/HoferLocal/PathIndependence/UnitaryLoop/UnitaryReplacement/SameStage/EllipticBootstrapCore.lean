import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Impl.Full.EL.WeakDerivatives.Uniqueness
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.JetAlgebra
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.JetNorm
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.WeakMultiplier.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.InteriorEstimate
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Estimate.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Base.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Extension.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz.Basic

/-!
# Local Euclidean elliptic bootstrap for convergent first-order Cauchy–Riemann systems

On a ball `B₀ = Metric.ball y₀ R₀ ⊆ PlaneCoord`, given a family of `d × d` matrix-valued functions
`u_s ∈ W^{m+1,2}(B₀)` (`4 ≤ m`) converging uniformly to `1` as `s → s₀` and solving a first-order
elliptic PDE
```
∂_1 u_s + A_s ∂_0 u_s = u_s B₂_s - B₁_s u_s
```
where `A_s → A_{s₀}` in `W^{m,2}(B₀)` with `A_{s₀}` continuous and `(A_{s₀} y₀)² = -1`, and
`B₁_s, B₂_s → B₀` in `W^{m,2}(B₀)`, we prove that there is a smaller radius `r > 0` such that
`u_s → 1` in `W^{m,2}(Metric.ball y₀ r)`.

The proof uses `chartInteriorEstimate` once for the constant-coefficient operator `∂_1 + J_c ∂_0`
on the unit ball `B_{7/8}(0) ⋐ B_1(0)`, transports it to any ball `B_r(y₀)` by exact 2D scaling,
absorbs `(J_c - A_s) ∂_0` into the left-hand side for `r` small and `s` near `s₀`, and bootstraps
order by order `n = 0, …, m` using `chartWeakLeibnizMultiAllocated` and `W^{m,2} ↪ C^{m-2}`,
`W^{m-1,2} ↪ C¹`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage

open MeasureTheory Filter Metric Set Topology
open scoped ENNReal Pointwise

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.InteriorEstimate
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative
  (representativeEmbedding)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local
  (chartInteriorEstimate)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Base
  (weakDeriv_mono weakWord_mono sobolev_mono)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap
  (fderiv_comm locInt_congr deriv_congr)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (extClassical_weak)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz

/-! ### Section 1: Weak derivative algebra & constant-coefficient elliptic operator -/

section WeakHelpers

private theorem memℒp_mul_of_ae_bound {μ : Measure PlaneCoord} {a b : PlaneCoord → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (ha : AEStronglyMeasurable a μ) (hb : Memℒp b 2 μ) (hbd : ∀ᵐ x ∂μ, |a x| ≤ M) :
    Memℒp (fun x => a x * b x) 2 μ := by
  refine ⟨ha.mul hb.aestronglyMeasurable, ?_⟩
  have hle : eLpNorm (fun x => a x * b x) 2 μ ≤ ENNReal.ofReal M * eLpNorm b 2 μ := by
    have h1 : eLpNorm (fun x => a x * b x) 2 μ ≤ eLpNorm (fun x => M * ‖b x‖) 2 μ := by
      refine eLpNorm_mono_ae (hbd.mono fun x hx => ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hM (abs_nonneg _))]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    have hsm := eLpNorm_const_smul M (fun x => ‖b x‖) (p := 2) (μ := μ)
    simpa only [smul_eq_mul, Real.enorm_eq_ofReal hM, eLpNorm_norm] using h1.trans hsm.le
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb.eLpNorm_lt_top)

private theorem eLpNorm_finset_sum_le' {ι : Type*} (S : Finset ι) {μ : Measure PlaneCoord}
    (f : ι → PlaneCoord → ℝ) (hf : ∀ i ∈ S, AEStronglyMeasurable (f i) μ) :
    eLpNorm (fun x => ∑ i ∈ S, f i x) 2 μ ≤ ∑ i ∈ S, eLpNorm (f i) 2 μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    have hS_meas : AEStronglyMeasurable (fun x => ∑ i ∈ S, f i x) μ :=
      Finset.aestronglyMeasurable_sum S fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (eLpNorm_add_le (hf a (Finset.mem_insert_self a S)) hS_meas (by norm_num)).trans
      (add_le_add_left (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) _)

private theorem expTwo : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩

private theorem directionTest' {U : Set PlaneCoord} {φ : PlaneCoord → ℝ}
    (hφ : IsChartTestFunction U φ) (v : PlaneCoord) :
    IsChartTestFunction U (fun x => fderiv ℝ φ x v) := by
  have hs : tsupport (fun x => fderiv ℝ φ x v) ⊆ tsupport φ := by
    refine closure_minimal (fun x hx => ?_) isClosed_closure
    exact support_fderiv_subset ℝ fun hzero => hx (by simp [hzero])
  refine ⟨fun m => ((hφ.1 (m + 1)).fderiv_right (by exact_mod_cast le_rfl)).clm_apply contDiff_const,
    hφ.2.1.of_isClosed_subset isClosed_closure hs, hs.trans hφ.2.2⟩

/-- Commutation of weak first derivatives on an open set. -/
theorem chartWeakDeriv_comm {U : Set PlaneCoord} {v w : PlaneCoord}
    {f fv fw fvw : PlaneCoord → ℝ}
    (hv : chartWeakDeriv U v f fv) (hw : chartWeakDeriv U w f fw)
    (hvw : chartWeakDeriv U w fv fvw) :
    chartWeakDeriv U v fw fvw := by
  refine ⟨hw.2.1, hvw.2.1, fun φ hφ => ?_⟩
  have hφv : IsChartTestFunction U (fun x => fderiv ℝ φ x v) := directionTest' hφ v
  have hφw : IsChartTestFunction U (fun x => fderiv ℝ φ x w) := directionTest' hφ w
  have h1 := hw.2.2 _ hφv
  have h2 := hv.2.2 _ hφw
  have h3 := hvw.2.2 φ hφ
  have hcomm : (fun x => f x * fderiv ℝ (fun y => fderiv ℝ φ y v) x w) =
      (fun x => f x * fderiv ℝ (fun y => fderiv ℝ φ y w) x v) := by
    funext x
    rw [fderiv_comm (contDiff_infty.mpr hφ.1) v w x]
  have h4 : ∫ x in U, fw x * fderiv ℝ φ x v =
      -(∫ x in U, f x * fderiv ℝ (fun y => fderiv ℝ φ y v) x w) := by
    linarith
  rw [h4, hcomm, h2, h3]
  ring

/-- Pushing a `planeDir 1` derivative past `a` `planeDir 0` derivatives in a weak jet. -/
theorem weakJet_deriv_step {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasChartWeakJet U (k + 1) 2 f G)
    (a b : ℕ) (hab : a + b ≤ k) :
    chartWeakDeriv U (planeDir 0) (G (a, b)) (G (a + 1, b)) ∧
    chartWeakDeriv U (planeDir 1) (G (a, b)) (G (a, b + 1)) := by
  have hmem : ∀ x y, x + y ≤ k + 1 → (x, y) ∈ chartMultiIndices (k + 1) := by
    intro x y hxy
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have h0 : ∀ a' b', a' + b' ≤ k → chartWeakDeriv U (planeDir 0) (G (a', b')) (G (a' + 1, b')) := by
    intro a' b' h'
    have hstep := (hG (a' + 1, b') (hmem (a' + 1) b' (by omega))).1
    change ∃ h, chartWeakDerivWord U (chartDirectionWord (a', b')) f h ∧
      chartWeakDeriv U (planeDir 0) h (G (a' + 1, b')) at hstep
    obtain ⟨h, hh, hd⟩ := hstep
    have hae := weakWordUnique_ae U hU (chartDirectionWord (a', b')) f f h (G (a', b'))
      EventuallyEq.rfl hh (hG (a', b') (hmem a' b' (by omega))).1
    exact deriv_congr hd hae EventuallyEq.rfl
  refine ⟨h0 a b hab, ?_⟩
  induction a with
  | zero =>
    have hstep := (hG (0, b + 1) (hmem 0 (b + 1) (by omega))).1
    change ∃ h, chartWeakDerivWord U (chartDirectionWord (0, b)) f h ∧
      chartWeakDeriv U (planeDir 1) h (G (0, b + 1)) at hstep
    obtain ⟨h, hh, hd⟩ := hstep
    have hae := weakWordUnique_ae U hU (chartDirectionWord (0, b)) f f h (G (0, b))
      EventuallyEq.rfl hh (hG (0, b) (hmem 0 b (by omega))).1
    exact deriv_congr hd hae EventuallyEq.rfl
  | succ a ih =>
    have h1 := ih (by omega)
    have h2 := h0 a b (by omega)
    have h3 := h0 a (b + 1) (by omega)
    exact chartWeakDeriv_comm h1 h2 h3

/-- If `G` is a `W^{k+1,2}` weak jet of `f`, then `(a, b) ↦ G (a + 1, b)` is a `W^{k,2}` weak jet
of `G (1, 0)` and `(a, b) ↦ G (a, b + 1)` is a `W^{k,2}` weak jet of `G (0, 1)`. -/
theorem weakJet_shift {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasChartWeakJet U (k + 1) 2 f G) :
    HasChartWeakJet U k 2 (G (1, 0)) (fun ab => G (ab.1 + 1, ab.2)) ∧
    HasChartWeakJet U k 2 (G (0, 1)) (fun ab => G (ab.1, ab.2 + 1)) := by
  have hmem : ∀ x y, x + y ≤ k + 1 → (x, y) ∈ chartMultiIndices (k + 1) := by
    intro x y hxy
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have hbuild : ∀ (δ₀ δ₁ : ℕ) (hδ : δ₀ + δ₁ = 1) (a b : ℕ), a + b ≤ k →
      chartWeakDerivMulti U (a, b) (G (δ₀, δ₁)) (G (a + δ₀, b + δ₁)) := by
    intro δ₀ δ₁ hδ a b hab
    induction a with
    | zero =>
      induction b with
      | zero =>
        simp only [zero_add]
        exact EventuallyEq.rfl
      | succ b ihb =>
        have hstep := (weakJet_deriv_step hU hG δ₀ (b + δ₁) (by omega)).2
        have hih : chartWeakDerivMulti U (0, b) (G (δ₀, δ₁)) (G (δ₀, b + δ₁)) := by
          simpa only [zero_add] using ihb (by omega)
        have hgoal : chartWeakDerivMulti U (0, b + 1) (G (δ₀, δ₁)) (G (δ₀, b + δ₁ + 1)) :=
          ⟨G (δ₀, b + δ₁), hih, hstep⟩
        simpa only [zero_add, show b + 1 + δ₁ = b + δ₁ + 1 by omega] using hgoal
    | succ a iha =>
      have hstep := (weakJet_deriv_step hU hG (a + δ₀) (b + δ₁) (by omega)).1
      have hgoal : chartWeakDerivMulti U (a + 1, b) (G (δ₀, δ₁)) (G (a + δ₀ + 1, b + δ₁)) :=
        ⟨G (a + δ₀, b + δ₁), iha (by omega), hstep⟩
      simpa only [show a + 1 + δ₀ = a + δ₀ + 1 by omega] using hgoal
  refine ⟨fun ab hab => ?_, fun ab hab => ?_⟩
  · have hle : ab.1 + ab.2 ≤ k := (Finset.mem_filter.mp hab).2
    exact ⟨hbuild 1 0 rfl ab.1 ab.2 hle, (hG (ab.1 + 1, ab.2) (hmem _ _ (by omega))).2⟩
  · have hle : ab.1 + ab.2 ≤ k := (Finset.mem_filter.mp hab).2
    exact ⟨hbuild 0 1 rfl ab.1 ab.2 hle, (hG (ab.1, ab.2 + 1) (hmem _ _ (by omega))).2⟩

/-- Linearity of `chartWeakDeriv` for finite sums. -/
theorem chartWeakDeriv_finset_sum {ι : Type*} (s : Finset ι) {U : Set PlaneCoord} (hU : IsOpen U)
    {v : PlaneCoord} (f g : ι → PlaneCoord → ℝ)
    (h : ∀ i ∈ s, chartWeakDeriv U v (f i) (g i)) :
    chartWeakDeriv U v (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hz : LocallyIntegrableOn (fun _ : PlaneCoord => (0 : ℝ)) U volume :=
      fun _ _ => ⟨Set.univ, Filter.univ_mem, integrable_zero _ _ _⟩
    exact ⟨hz, hz, fun φ _ => by simp⟩
  | @insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hadd : chartWeakDeriv U v (fun x => f a x + ∑ i ∈ s, f i x)
        (fun x => g a x + ∑ i ∈ s, g i x) := by
      refine ⟨h1.1.add h2.1, h1.2.1.add h2.2.1, fun φ hφ => ?_⟩
      have hd := directionTest' hφ v
      simp only [add_mul]
      rw [integral_add (hd.integrableOn_mul hU h1.1) (hd.integrableOn_mul hU h2.1),
        integral_add (hφ.integrableOn_mul hU h1.2.1) (hφ.integrableOn_mul hU h2.2.1),
        h1.2.2 φ hφ, h2.2.2 φ hφ, neg_add]
    simpa only [Finset.sum_insert ha] using hadd

/-- Linearity of `chartWeakDerivMulti` for finite sums. -/
theorem chartWeakDerivMulti_finset_sum {ι : Type*} (s : Finset ι) {U : Set PlaneCoord}
    (hU : IsOpen U) (α : ℕ × ℕ) (f g : ι → PlaneCoord → ℝ)
    (h : ∀ i ∈ s, chartWeakDerivMulti U α (f i) (g i)) :
    chartWeakDerivMulti U α (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (zeroJet U (α.1 + α.2) 2 α (by
      simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega)).1
  | @insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hword : ∀ (w : List PlaneCoord) (f₁ f₂ g₁ g₂ : PlaneCoord → ℝ),
        chartWeakDerivWord U w f₁ g₁ → chartWeakDerivWord U w f₂ g₂ →
        chartWeakDerivWord U w (fun x => f₁ x + f₂ x) (fun x => g₁ x + g₂ x) := by
      intro w
      induction w with
      | nil => intro _ _ _ _ h1 h2; exact h1.add h2
      | cons v w ihw =>
        intro f₁ f₂ g₁ g₂ ⟨k₁, hk₁, hd₁⟩ ⟨k₂, hk₂, hd₂⟩
        refine ⟨fun x => k₁ x + k₂ x, ihw _ _ _ _ hk₁ hk₂, ?_⟩
        refine ⟨hd₁.1.add hd₂.1, hd₁.2.1.add hd₂.2.1, fun φ hφ => ?_⟩
        have hd := directionTest' hφ v
        simp only [add_mul]
        rw [integral_add (hd.integrableOn_mul hU hd₁.1) (hd.integrableOn_mul hU hd₂.1),
          integral_add (hφ.integrableOn_mul hU hd₁.2.1) (hφ.integrableOn_mul hU hd₂.2.1),
          hd₁.2.2 φ hφ, hd₂.2.2 φ hφ, neg_add]
    simpa only [Finset.sum_insert ha] using hword _ _ _ _ _ h1 h2

/-- The constant-coefficient first-order Cauchy–Riemann operator `∂_1 + J_c ∂_0`. -/
def constEllipticOp {d : ℕ} (J_c : Matrix (Fin d) (Fin d) ℝ) : ChartFirstOrder (Fin d) where
  A _ dir := if dir = 0 then J_c else 1
  B _ := 0

theorem constEllipticOp_smoothElliptic {d : ℕ} (J_c : Matrix (Fin d) (Fin d) ℝ)
    (hJ : J_c * J_c = -1) :
    (constEllipticOp J_c).SmoothEllipticOn Set.univ := by
  refine ⟨fun dir i j m => contDiffOn_const, fun i j m => contDiffOn_const, fun x _ ξ hξ => ?_⟩
  have hnorm : 0 < ξ 0 ^ 2 + ξ 1 ^ 2 := by
    by_contra h
    push_neg at h
    have h0 : ξ 0 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
    have h1 : ξ 1 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
    exact hξ (by ext i; fin_cases i <;> assumption)
  let S : Matrix (Fin d) (Fin d) ℝ := (constEllipticOp J_c).symbol x ξ
  have hS : S = ξ 0 • J_c + ξ 1 • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    simp [S, ChartFirstOrder.symbol, constEllipticOp, Fin.sum_univ_two]
  let T : Matrix (Fin d) (Fin d) ℝ :=
    (ξ 0 ^ 2 + ξ 1 ^ 2)⁻¹ • (ξ 1 • (1 : Matrix (Fin d) (Fin d) ℝ) - ξ 0 • J_c)
  have hTS : T * S = 1 := by
    rw [hS]
    simp only [T, Matrix.smul_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hJ, smul_neg, smul_smul]
    ext i j
    simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      Matrix.one_apply, hnorm.ne']
    split_ifs <;> field_simp [hnorm.ne'] <;> ring
  have hST : S * T = 1 := by
    rw [hS]
    simp only [T, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_one, hJ, smul_neg, smul_smul]
    ext i j
    simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      Matrix.one_apply, hnorm.ne']
    split_ifs <;> field_simp [hnorm.ne'] <;> ring
  refine ⟨fun u v huv => ?_, fun w => ⟨T.mulVec w, ?_⟩⟩
  · have hmul : T.mulVec (S.mulVec u) = T.mulVec (S.mulVec v) := congrArg T.mulVec huv
    simpa only [Matrix.mulVec_mulVec, hTS, Matrix.one_mulVec] using hmul
  · change S.mulVec (T.mulVec w) = w
    simp only [Matrix.mulVec_mulVec, hST, Matrix.one_mulVec]

private theorem locallyIntegrableOn_fin_pi {d : ℕ} {U : Set PlaneCoord}
    {f : PlaneCoord → Fin d → ℝ}
    (hf : ∀ i : Fin d, LocallyIntegrableOn (fun x => f x i) U volume) :
    LocallyIntegrableOn f U volume := by
  intro x hx
  have hmem : ∀ i : Fin d, ∃ s ∈ 𝓝[U] x, IntegrableOn (fun y => f y i) s volume := fun i => hf i x hx
  choose s hs hint using hmem
  refine ⟨⋂ i : Fin d, s i, Filter.iInter_mem.mpr hs, ?_⟩
  have hsum : f = fun y => ∑ i : Fin d, f y i • (Pi.single i (1 : ℝ) : Fin d → ℝ) := by
    funext y; funext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  exact integrable_finset_sum _ fun i _ => ((hint i).mono_set (Set.iInter_subset s i)).smul_const _

private theorem locallyIntegrableOn_finset_sum' {ι : Type*} (S : Finset ι) {U : Set PlaneCoord}
    {f : ι → PlaneCoord → ℝ}
    (hf : ∀ i ∈ S, LocallyIntegrableOn (f i) U volume) :
    LocallyIntegrableOn (fun x => ∑ i ∈ S, f i x) U volume := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro x _
    exact ⟨Set.univ, Filter.univ_mem, by simp [IntegrableOn]⟩
  | @insert a S ha ih =>
    have h1 := hf a (Finset.mem_insert_self a S)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha] using h1.add h2

/-- A `W^{1,2}` vector function solves the weak equation of `constEllipticOp J_c` with its
weak derivative combination `∂_1 v + J_c ∂_0 v`. -/
theorem constEllipticOp_weakEquation {d : ℕ} (J_c : Matrix (Fin d) (Fin d) ℝ)
    {U : Set PlaneCoord} (hU : IsOpen U)
    {v dv0 dv1 : PlaneCoord → Fin d → ℝ}
    (h0 : chartWeakDerivVec U (planeDir 0) v dv0)
    (h1 : chartWeakDerivVec U (planeDir 1) v dv1) :
    (constEllipticOp J_c).WeakEquation U v (fun x => dv1 x + J_c.mulVec (dv0 x)) := by
  have hv_loc : LocallyIntegrableOn v U volume :=
    locallyIntegrableOn_fin_pi fun i => (h0 i).1
  have hη_loc : LocallyIntegrableOn (fun x => dv1 x + J_c.mulVec (dv0 x)) U volume := by
    refine locallyIntegrableOn_fin_pi fun i => (h1 i).2.1.add ?_
    simp only [Matrix.mulVec, dotProduct]
    refine locallyIntegrableOn_finset_sum' _ fun j _ => ?_
    intro x hx
    obtain ⟨s, hs, hi⟩ := (h0 j).2.1 x hx
    exact ⟨s, hs, hi.const_mul (J_c i j)⟩
  refine ⟨hv_loc, hη_loc, fun b φ hφ => ?_⟩
  unfold ChartFirstOrder.defect nodeDefectPairing ChartFirstOrder.adjointTest
  -- Compute the adjoint test explicitly for constant `A` and `B = 0`
  have hadj : ∀ x a,
      (constEllipticOp J_c).formalAdjoint (fun y i => if i = b then φ y else 0) x a =
        -(J_c b a * fderiv ℝ φ x (planeDir 0) +
          (1 : Matrix (Fin d) (Fin d) ℝ) b a * fderiv ℝ φ x (planeDir 1)) := by
    intro x a
    unfold ChartFirstOrder.formalAdjoint
    have hB0 : (∑ c, (constEllipticOp J_c).B x c a * (if c = b then φ x else 0)) = 0 := by
      simp [constEllipticOp]
    rw [hB0, zero_sub, Fin.sum_univ_two]
    congr 1
    have hfd : ∀ (dir : Fin 2),
        fderiv ℝ (fun y => ∑ c, (constEllipticOp J_c).A y dir c a * (if c = b then φ y else 0)) x
          (planeDir dir) =
        (constEllipticOp J_c).A x dir b a * fderiv ℝ φ x (planeDir dir) := by
      intro dir
      have hfun : (fun y => ∑ c, (constEllipticOp J_c).A y dir c a * (if c = b then φ y else 0)) =
          fun y => (constEllipticOp J_c).A x dir b a * φ y := by
        funext y
        simp [constEllipticOp]
      rw [hfun, fderiv_const_mul ((hφ.1 1).differentiable le_rfl x)]
      rfl
    rw [hfd 0, hfd 1]
    simp [constEllipticOp]
  have hL : (∫ x in U, ∑ a, v x a *
        (constEllipticOp J_c).formalAdjoint (fun y i => if i = b then φ y else 0) x a) =
      ∫ x in U, (dv1 x b + (J_c.mulVec (dv0 x)) b) * φ x := by
    have hrew : (fun x => ∑ a, v x a *
        (constEllipticOp J_c).formalAdjoint (fun y i => if i = b then φ y else 0) x a) =
        fun x => ∑ a, (-(J_c b a * (v x a * fderiv ℝ φ x (planeDir 0))) +
          -((1 : Matrix (Fin d) (Fin d) ℝ) b a * (v x a * fderiv ℝ φ x (planeDir 1)))) := by
      funext x
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hadj x a]
      ring
    rw [hrew, integral_finset_sum]
    · have hterm : ∀ a : Fin d,
          (∫ x in U, -(J_c b a * (v x a * fderiv ℝ φ x (planeDir 0))) +
            -((1 : Matrix (Fin d) (Fin d) ℝ) b a * (v x a * fderiv ℝ φ x (planeDir 1)))) =
          J_c b a * (∫ x in U, dv0 x a * φ x) +
            (1 : Matrix (Fin d) (Fin d) ℝ) b a * (∫ x in U, dv1 x a * φ x) := by
        intro a
        have hi0 : IntegrableOn (fun x => -(J_c b a * (v x a * fderiv ℝ φ x (planeDir 0)))) U volume :=
          (((directionTest' hφ (planeDir 0)).integrableOn_mul hU (h0 a).1).const_mul (J_c b a)).neg
        have hi1 : IntegrableOn (fun x => -((1 : Matrix (Fin d) (Fin d) ℝ) b a *
            (v x a * fderiv ℝ φ x (planeDir 1)))) U volume :=
          (((directionTest' hφ (planeDir 1)).integrableOn_mul hU (h1 a).1).const_mul
            ((1 : Matrix (Fin d) (Fin d) ℝ) b a)).neg
        rw [integral_add hi0 hi1, integral_neg, integral_neg, integral_mul_left,
          integral_mul_left, (h0 a).2.2 φ hφ, (h1 a).2.2 φ hφ]
        ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have h1sum : (∑ a : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) b a * ∫ x in U, dv1 x a * φ x) =
          ∫ x in U, dv1 x b * φ x := by
        simp [Matrix.one_apply]
      have h0sum : (∑ a : Fin d, J_c b a * ∫ x in U, dv0 x a * φ x) =
          ∫ x in U, (J_c.mulVec (dv0 x)) b * φ x := by
        simp_rw [← integral_mul_left]
        rw [← integral_finset_sum]
        · refine setIntegral_congr_fun hU.measurableSet fun x _ => ?_
          simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
        · intro a _
          exact (hφ.integrableOn_mul hU (h0 a).2.1).const_mul _
      rw [h1sum, h0sum, add_comm, ← integral_add]
      · refine setIntegral_congr_fun hU.measurableSet fun x _ => by ring
      · exact hφ.integrableOn_mul hU (h1 b).2.1
      · have : (fun x => (J_c.mulVec (dv0 x)) b * φ x) =
            fun x => ∑ a, J_c b a * (dv0 x a * φ x) := by
          funext x; simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => by ring
        rw [this]
        exact integrable_finset_sum _ fun a _ => (hφ.integrableOn_mul hU (h0 a).2.1).const_mul _
    · intro a _
      have hi0 := ((directionTest' hφ (planeDir 0)).integrableOn_mul hU (h0 a).1).const_mul (J_c b a)
      have hi1 := ((directionTest' hφ (planeDir 1)).integrableOn_mul hU (h1 a).1).const_mul
        ((1 : Matrix (Fin d) (Fin d) ℝ) b a)
      exact hi0.neg.add hi1.neg
  convert sub_eq_zero.mpr hL

end WeakHelpers

/-! ### Section 2: Exact 2D affine rescaling on balls -/

section Rescale

/-- Pull back a function from `ball y₀ r` to `ball 0 1` via `x ↦ y₀ + r • x`. -/
def ballRescale (y₀ : PlaneCoord) (r : ℝ) (f : PlaneCoord → ℝ) (x : PlaneCoord) : ℝ :=
  f (y₀ + r • x)

private theorem mapsTo_ballRescale (y₀ : PlaneCoord) {r : ℝ} (hr : 0 < r) :
    MapsTo (fun x : PlaneCoord => y₀ + r • x) (ball 0 1) (ball y₀ r) := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
  rw [Metric.mem_ball, dist_zero_right] at hx
  nlinarith

private theorem preimage_ballRescale (y₀ : PlaneCoord) {r : ℝ} (hr : 0 < r) :
    (fun x : PlaneCoord => y₀ + r • x) ⁻¹' (ball y₀ r) = ball 0 1 := by
  ext x
  simp only [mem_preimage, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero,
    norm_smul, Real.norm_of_nonneg hr.le]
  exact mul_lt_iff_lt_one_right hr

private theorem map_ballRescale_volume (y₀ : PlaneCoord) {r : ℝ} (hr : 0 < r) :
    Measure.map (fun x : PlaneCoord => y₀ + r • x) volume =
      ENNReal.ofReal (r⁻¹ ^ 2) • volume := by
  have hm : Measurable (fun x : PlaneCoord => y₀ + r • x) :=
    (measurable_const_add y₀).comp (measurable_const_smul r)
  ext s hs
  rw [Measure.map_apply hm hs, Measure.smul_apply, smul_eq_mul]
  have hpre : (fun x : PlaneCoord => y₀ + r • x) ⁻¹' s =
      r⁻¹ • ((fun z : PlaneCoord => y₀ + z) ⁻¹' s) := by
    ext x
    simp only [mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr.ne'), inv_inv]
  rw [hpre, Measure.addHaar_smul volume r⁻¹, measure_preimage_add volume y₀ s]
  have hdim : Module.finrank ℝ PlaneCoord = 2 := by
    simp [PlaneCoord, finrank_euclideanSpace_fin]
  simp [hdim, abs_of_pos (inv_pos.mpr hr), abs_of_pos (inv_pos.mpr (sq_pos_of_pos hr)),
    ENNReal.ofReal_pow (inv_pos.mpr hr).le]

private theorem map_ballRescale_restrict (y₀ : PlaneCoord) {r : ℝ} (hr : 0 < r) :
    Measure.map (fun x : PlaneCoord => y₀ + r • x) (volume.restrict (ball 0 1)) =
      ENNReal.ofReal (r⁻¹ ^ 2) • volume.restrict (ball y₀ r) := by
  have hm : Measurable (fun x : PlaneCoord => y₀ + r • x) :=
    (measurable_const_add y₀).comp (measurable_const_smul r)
  ext s hs
  rw [Measure.map_apply hm hs, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (hm hs), Measure.restrict_apply hs]
  have hpre : (fun x : PlaneCoord => y₀ + r • x) ⁻¹' s ∩ ball 0 1 =
      (fun x : PlaneCoord => y₀ + r • x) ⁻¹' (s ∩ ball y₀ r) := by
    ext x
    simp only [Set.mem_inter_iff, mem_preimage]
    have hp : x ∈ ball 0 1 ↔ y₀ + r • x ∈ ball y₀ r := by
      rw [← preimage_ballRescale y₀ hr]; rfl
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hp.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hp.mpr h2⟩⟩
  rw [hpre]
  have hvol := congrArg (fun μ : Measure PlaneCoord => μ (s ∩ ball y₀ r)) (map_ballRescale_volume y₀ hr)
  dsimp only at hvol
  rw [Measure.map_apply hm (hs.inter isOpen_ball.measurableSet), Measure.smul_apply] at hvol
  simpa only [smul_eq_mul] using hvol

theorem setIntegral_ballRescale (y₀ : PlaneCoord) {r : ℝ} (hr : 0 < r) (g : PlaneCoord → ℝ) :
    (∫ x in ball 0 1, g (y₀ + r • x)) = r⁻¹ ^ 2 * ∫ y in ball y₀ r, g y := by
  let e : PlaneCoord ≃ᵐ PlaneCoord :=
    ((Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft y₀)).toMeasurableEquiv
  have he : ∀ x, e x = y₀ + r • x := fun _ => rfl
  have h1 := integral_map_equiv e g (μ := volume.restrict (ball 0 1))
  have hmap : Measure.map e (volume.restrict (ball 0 1)) =
      ENNReal.ofReal (r⁻¹ ^ 2) • volume.restrict (ball y₀ r) := map_ballRescale_restrict y₀ hr
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul] at h1
  simpa only [he] using h1.symm

theorem setLIntegral_ballRescale (y₀ : PlaneCoord) {r : ℝ} (hr : 0 < r) (g : PlaneCoord → ℝ≥0∞) :
    (∫⁻ x in ball 0 1, g (y₀ + r • x)) = ENNReal.ofReal (r⁻¹ ^ 2) * ∫⁻ y in ball y₀ r, g y := by
  let e : PlaneCoord ≃ᵐ PlaneCoord :=
    ((Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft y₀)).toMeasurableEquiv
  have he : ∀ x, e x = y₀ + r • x := fun _ => rfl
  have h1 := lintegral_map_equiv g e (μ := volume.restrict (ball 0 1))
  have hmap : Measure.map e (volume.restrict (ball 0 1)) =
      ENNReal.ofReal (r⁻¹ ^ 2) • volume.restrict (ball y₀ r) := map_ballRescale_restrict y₀ hr
  rw [hmap, lintegral_smul_measure] at h1
  simpa only [he] using h1.symm

theorem eLpNorm_ballRescale (y₀ : PlaneCoord) {r : ℝ} (hr : 0 < r) (f : PlaneCoord → ℝ) :
    eLpNorm (ballRescale y₀ r f) 2 (volume.restrict (ball 0 1)) =
      ENNReal.ofReal r⁻¹ * eLpNorm f 2 (volume.restrict (ball y₀ r)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, one_div]
  simp only [ballRescale, Real.enorm_eq_ofReal_abs]
  have hlin' : (∫⁻ x in ball 0 1, ENNReal.ofReal |f (y₀ + r • x)| ^ (2 : ℝ)) =
      ENNReal.ofReal (r⁻¹ ^ 2) * ∫⁻ y in ball y₀ r, ENNReal.ofReal |f y| ^ (2 : ℝ) :=
    setLIntegral_ballRescale y₀ hr (fun y => ENNReal.ofReal |f y| ^ (2 : ℝ))
  rw [hlin', ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  congr 1
  rw [ENNReal.ofReal_rpow_of_pos (sq_pos_of_pos (inv_pos.mpr hr))]
  congr 1
  rw [show (r⁻¹ ^ 2 : ℝ) = r⁻¹ ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul (inv_pos.mpr hr).le]
  norm_num

theorem memℒp_ballRescale (y₀ : PlaneCoord) {r : ℝ} (hr : 0 < r) {f : PlaneCoord → ℝ}
    (hf : Memℒp f 2 (volume.restrict (ball y₀ r))) :
    Memℒp (ballRescale y₀ r f) 2 (volume.restrict (ball 0 1)) := by
  refine ⟨?_, ?_⟩
  · let e : PlaneCoord ≃ᵐ PlaneCoord :=
      ((Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft y₀)).toMeasurableEquiv
    have hmap : Measure.map e (volume.restrict (ball 0 1)) =
        ENNReal.ofReal (r⁻¹ ^ 2) • volume.restrict (ball y₀ r) := map_ballRescale_restrict y₀ hr
    have hac : Measure.map e (volume.restrict (ball 0 1)) ≪ volume.restrict (ball y₀ r) := by
      rw [hmap]; exact Measure.smul_absolutelyContinuous
    exact hf.aestronglyMeasurable.mono_ac hac |>.comp_measurable e.measurable
  · rw [eLpNorm_ballRescale y₀ hr f]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top

/-- Weak derivative transformation under `ballRescale y₀ r`. -/
theorem chartWeakDeriv_ballRescale (y₀ : PlaneCoord) {r : ℝ} (hr : 0 < r)
    {v : PlaneCoord} {f g : PlaneCoord → ℝ}
    (h : chartWeakDeriv (ball y₀ r) v f g) :
    chartWeakDeriv (ball 0 1) v (ballRescale y₀ r f) (fun x => r * ballRescale y₀ r g x) := by
  have hloc : ∀ {h₀ : PlaneCoord → ℝ}, LocallyIntegrableOn h₀ (ball y₀ r) volume →
      LocallyIntegrableOn (ballRescale y₀ r h₀) (ball 0 1) volume := by
    intro h₀ hh₀
    rw [locallyIntegrableOn_iff isOpen_ball.isLocallyClosed]
    intro K hK hKc
    have hK' : IsCompact ((fun x => y₀ + r • x) '' K) :=
      hKc.image (continuous_const.add (continuous_const.smul continuous_id))
    have hK'sub : (fun x => y₀ + r • x) '' K ⊆ ball y₀ r := by
      rintro _ ⟨x, hx, rfl⟩; exact mapsTo_ballRescale y₀ hr (hK hx)
    have hint := hh₀.integrableOn_compact_subset hK'sub hK'
    have hsm : IntegrableOn (fun x => (ball y₀ r).indicator h₀ (y₀ + r • x)) K volume := by
      have hi1 : Integrable (fun y => ((fun x => y₀ + r • x) '' K).indicator h₀ y) volume :=
        (integrable_indicator_iff hK'.measurableSet).mpr hint
      have hi2 : Integrable (fun x => ((fun x => y₀ + r • x) '' K).indicator h₀ (y₀ + r • x)) volume :=
        (hi1.comp_add_left y₀).comp_smul hr.ne'
      refine (hi2.integrableOn (s := K)).congr_fun (fun x hx => ?_) hKc.measurableSet
      rw [indicator_of_mem (mem_image_of_mem _ hx), indicator_of_mem (mapsTo_ballRescale y₀ hr (hK hx))]
    refine hsm.congr_fun (fun x hx => ?_) hKc.measurableSet
    simp [ballRescale, indicator_of_mem (mapsTo_ballRescale y₀ hr (hK hx))]
  refine ⟨hloc h.1, ?_, fun φ hφ => ?_⟩
  · intro x hx
    obtain ⟨s, hs, hi⟩ := hloc h.2.1 x hx
    exact ⟨s, hs, hi.const_mul r⟩
  · let ψ : PlaneCoord → ℝ := fun y => φ (r⁻¹ • (y - y₀))
    have hψ_aff : ∀ m : ℕ, ContDiff ℝ m (fun y : PlaneCoord => r⁻¹ • (y - y₀)) := fun m =>
      contDiff_const.smul (contDiff_id.sub contDiff_const)
    have hψ_test : IsChartTestFunction (ball y₀ r) ψ := by
      refine ⟨fun m => (hφ.1 m).comp (hψ_aff m), ?_, ?_⟩
      · let hhomeo : Homeomorph PlaneCoord PlaneCoord :=
          (Homeomorph.subRight y₀).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))
        have hsupp : Function.support ψ = hhomeo ⁻¹' Function.support φ := by
          ext y; simp [ψ, hhomeo, Function.mem_support, sub_eq_add_neg]
        have hcomp : IsCompact (hhomeo ⁻¹' tsupport φ) :=
          hhomeo.isClosedEmbedding.isCompact_preimage hφ.2.1
        refine HasCompactSupport.of_support_subset_isCompact hcomp ?_
        rw [hsupp]
        exact preimage_mono subset_closure
      · have hcl : tsupport ψ ⊆ (fun y => r⁻¹ • (y - y₀)) ⁻¹' tsupport φ := by
          refine closure_minimal (fun y hy => ?_)
            (isClosed_tsupport φ |>.preimage (hψ_aff 0).continuous)
          exact subset_tsupport φ hy
        refine hcl.trans fun y hy => ?_
        have hmem := hφ.2.2 hy
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le] at hmem
        rw [Metric.mem_ball, dist_eq_norm]
        have hmul : r * (r⁻¹ * ‖y - y₀‖) < r * 1 := mul_lt_mul_of_pos_left hmem hr
        rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, mul_one] at hmul
    have hfd_ψ : ∀ x : PlaneCoord,
        fderiv ℝ ψ (y₀ + r • x) v = r⁻¹ * fderiv ℝ φ x v := by
      intro x
      have h1 : HasFDerivAt (fun y : PlaneCoord => r⁻¹ • (y - y₀))
          (r⁻¹ • ContinuousLinearMap.id ℝ PlaneCoord) (y₀ + r • x) := by
        simpa using (hasFDerivAt_id (y₀ + r • x) |>.sub_const y₀).const_smul r⁻¹
      have hval : r⁻¹ • ((y₀ + r • x) - y₀) = x := by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      have h2 := ((hφ.1 1).differentiable le_rfl x).hasFDerivAt
      rw [← hval] at h2
      have hcomp := h2.comp (y₀ + r • x) h1
      show fderiv ℝ (φ ∘ fun y => r⁻¹ • (y - y₀)) (y₀ + r • x) v = r⁻¹ * fderiv ℝ φ x v
      rw [hcomp.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply, _root_.map_smul, smul_eq_mul, hval]
    have hψ_val : ∀ x : PlaneCoord, ψ (y₀ + r • x) = φ x := by
      intro x; simp [ψ, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne']
    have hL : (∫ x in ball 0 1, ballRescale y₀ r f x * fderiv ℝ φ x v) =
        r * (r⁻¹ ^ 2 * ∫ y in ball y₀ r, f y * fderiv ℝ ψ y v) := by
      rw [← setIntegral_ballRescale y₀ hr (fun y => f y * fderiv ℝ ψ y v), ← integral_mul_left]
      refine setIntegral_congr_fun isOpen_ball.measurableSet fun x _ => ?_
      simp only [ballRescale, hfd_ψ x]
      field_simp [hr.ne']
    have hR : (∫ x in ball 0 1, (r * ballRescale y₀ r g x) * φ x) =
        r * (r⁻¹ ^ 2 * ∫ y in ball y₀ r, g y * ψ y) := by
      rw [← setIntegral_ballRescale y₀ hr (fun y => g y * ψ y), ← integral_mul_left]
      refine setIntegral_congr_fun isOpen_ball.measurableSet fun x _ => ?_
      simp only [ballRescale, hψ_val x]
      ring
    rw [hL, hR, h.2.2 ψ hψ_test]
    ring

end Rescale

/-! ### Section 3: Fixed cutoff, scale-invariant `W^{1,2}` estimate, and absorption -/

section LinearStep

private theorem exists_unit_cutoff :
    ∃ χ : PlaneCoord → ℝ, (∀ m : ℕ, ContDiff ℝ m χ) ∧
      (∀ x ∈ closedBall (0 : PlaneCoord) (1 / 2), χ x = 1) ∧
      (∀ x ∉ ball (0 : PlaneCoord) (3 / 4), χ x = 0) ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) := by
  let b : ContDiffBump (0 : PlaneCoord) :=
    { rIn := 1 / 2
      rOut := 3 / 4
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  refine ⟨b, fun m => b.contDiff.of_le (by exact_mod_cast le_top),
    fun x hx => b.one_of_mem_closedBall hx,
    fun x hx => b.zero_of_le_dist (by rw [Metric.mem_ball] at hx; dsimp only [b]; linarith),
    fun x => ⟨b.nonneg, b.le_one⟩⟩

/-- On an open set `U`, `eLpNorm` of a weak jet component `(a, b)` is bounded by `chartSobolevNorm`. -/
theorem eLpNorm_le_chartSobolevNorm {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasChartWeakJet U k 2 f G) {ab : ℕ × ℕ} (hab : ab ∈ chartMultiIndices k) :
    (eLpNorm (G ab) 2 (volume.restrict U)).toReal ≤ chartSobolevNorm U k 2 f := by
  have hb := (jetNormBounds U hU k 2 expTwo G (fun cd hcd => (hG cd hcd).2)).1 ab hab
  have hn : chartSobolevNorm U k 2 f = (chartJetNormPow U k 2 G ^ (1 / (2 : ℝ≥0∞).toReal)).toReal := by
    unfold chartSobolevNorm chartSobolevENorm
    rw [weakJetNormAgreement_ae U hU k 2 f G hG]
  rwa [hn]

/-- Conversely, `chartSobolevNorm` is bounded by the sum of `eLpNorm`s of the weak jet. -/
theorem chartSobolevNorm_le_sum_eLpNorm {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasChartWeakJet U k 2 f G) :
    chartSobolevNorm U k 2 f ≤
      ∑ ab ∈ chartMultiIndices k, (eLpNorm (G ab) 2 (volume.restrict U)).toReal := by
  have hb := (jetNormBounds U hU k 2 expTwo G (fun cd hcd => (hG cd hcd).2)).2
  have hn : chartSobolevNorm U k 2 f = (chartJetNormPow U k 2 G ^ (1 / (2 : ℝ≥0∞).toReal)).toReal := by
    unfold chartSobolevNorm chartSobolevENorm
    rw [weakJetNormAgreement_ae U hU k 2 f G hG]
  rwa [hn]

/-- `chartSobolevNormVec` equals the sum of component `chartSobolevNorm`s. -/
theorem chartSobolevNormVec_eq_sum {d : ℕ} (U : Set PlaneCoord) (k : ℕ)
    (v : PlaneCoord → Fin d → ℝ) :
    chartSobolevNormVec U k 2 v = ∑ i : Fin d, chartSobolevNorm U k 2 (fun x => v x i) := rfl

/-- Scale-invariant `W^{1,2}` a priori bound for `∂_1 + A_s ∂_0` on small balls `B_r(y₀)` when
`‖J_c - A_s‖_{L∞(B_r)}` is sufficiently small. -/
theorem linear_step_tendsto {d : ℕ} {X : Type*} [TopologicalSpace X] {s₀ : X}
    (J_c : Matrix (Fin d) (Fin d) ℝ) (hJ : J_c * J_c = -1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (y₀ : PlaneCoord) (r : ℝ), 0 < r →
      ∀ (A : X → PlaneCoord → Matrix (Fin d) (Fin d) ℝ),
        (∀ s i j, AEStronglyMeasurable (fun y => A s y i j) (volume.restrict (ball y₀ r))) →
        (∀ᶠ s in 𝓝 s₀, ∀ᵐ y ∂(volume.restrict (ball y₀ r)),
          ∀ i j, |A s y i j - J_c i j| ≤ ε₀) →
      ∀ (v dv0 dv1 : X → PlaneCoord → Fin d → ℝ),
        (∀ s, chartWeakDerivVec (ball y₀ r) (planeDir 0) (v s) (dv0 s)) →
        (∀ s, chartWeakDerivVec (ball y₀ r) (planeDir 1) (v s) (dv1 s)) →
        (∀ s i, Memℒp (fun y => v s y i) 2 (volume.restrict (ball y₀ r))) →
        (∀ s i, Memℒp (fun y => dv0 s y i) 2 (volume.restrict (ball y₀ r))) →
        (∀ s i, Memℒp (fun y => dv1 s y i) 2 (volume.restrict (ball y₀ r))) →
        (∀ i, Tendsto (fun s => (eLpNorm (fun y => v s y i) 2 (volume.restrict (ball y₀ r))).toReal)
          (𝓝 s₀) (𝓝 0)) →
        (∀ i, Tendsto (fun s => (eLpNorm (fun y => dv1 s y i + ((A s y).mulVec (dv0 s y)) i) 2
          (volume.restrict (ball y₀ r))).toReal) (𝓝 s₀) (𝓝 0)) →
        ∀ i,
          Tendsto (fun s => (eLpNorm (fun y => dv0 s y i) 2 (volume.restrict (ball y₀ (r / 2)))).toReal)
            (𝓝 s₀) (𝓝 0) ∧
          Tendsto (fun s => (eLpNorm (fun y => dv1 s y i) 2 (volume.restrict (ball y₀ (r / 2)))).toReal)
            (𝓝 s₀) (𝓝 0) := by
  have hrel1 : IsChartRelCompact (ball (0 : PlaneCoord) (7 / 8)) (ball (0 : PlaneCoord) 1) := by
    rw [IsChartRelCompact, closure_ball (0 : PlaneCoord) (by norm_num)]
    exact ⟨isCompact_closedBall _ _, closedBall_subset_ball (by norm_num)⟩
  have hrel2 : IsChartRelCompact (ball (0 : PlaneCoord) 1) Set.univ := by
    rw [IsChartRelCompact, closure_ball (0 : PlaneCoord) one_ne_zero]
    exact ⟨isCompact_closedBall _ _, subset_univ _⟩
  obtain ⟨C₁, hC₁, hest⟩ := chartInteriorEstimate (constEllipticOp J_c) Set.univ isOpen_univ
    (constEllipticOp_smoothElliptic J_c hJ) 1 le_rfl (ball 0 (7 / 8)) (ball 0 1)
    isOpen_ball isOpen_ball hrel1 hrel2
  obtain ⟨χ, hχ_smooth, hχ_one, hχ_zero, hχ_bounds⟩ := exists_unit_cutoff
  -- Bound on `|∂_d χ|` on all of `PlaneCoord` (vanishes outside `closedBall 0 1`)
  have hχ_deriv_zero_out : ∀ x ∉ ball (0 : PlaneCoord) (7 / 8), fderiv ℝ χ x = 0 := by
    intro x hx
    have hopen : IsOpen (closedBall (0 : PlaneCoord) (3 / 4))ᶜ :=
      isOpen_compl_iff.mpr Metric.isClosed_ball
    have hx' : x ∈ (closedBall (0 : PlaneCoord) (3 / 4))ᶜ := by
      intro hmem
      exact hx (closedBall_subset_ball (by norm_num) hmem)
    have hev : χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hx'] with z hz
      exact hχ_zero z fun h => hz (ball_subset_closedBall h)
    rw [hev.fderiv_eq, fderiv_const]; rfl
  have hχ_deriv_bound : ∃ Mχ : ℝ, 0 ≤ Mχ ∧ ∀ (d' : Fin 2) (x : PlaneCoord),
      |fderiv ℝ χ x (planeDir d')| ≤ Mχ := by
    have hcont : ∀ d' : Fin 2, Continuous (fun x => |fderiv ℝ χ x (planeDir d')|) := fun d' =>
      (((hχ_smooth 1).continuous_fderiv le_rfl).clm_apply continuous_const).abs
    obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : PlaneCoord) 1).exists_bound_of_continuousOn
      (hcont 0).continuousOn
    obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : PlaneCoord) 1).exists_bound_of_continuousOn
      (hcont 1).continuousOn
    refine ⟨max 0 (max M0 M1), le_max_left _ _, fun d' x => ?_⟩
    by_cases hx : x ∈ ball (0 : PlaneCoord) (7 / 8)
    · have hxc : x ∈ closedBall (0 : PlaneCoord) 1 :=
        ball_subset_closedBall (ball_subset_ball (by norm_num : (7 / 8 : ℝ) ≤ 1) hx)
      fin_cases d'
      · have h0b : |fderiv ℝ χ x (planeDir 0)| ≤ M0 := by simpa [Real.norm_eq_abs] using hM0 x hxc
        exact h0b.trans ((le_max_left _ _).trans (le_max_right _ _))
      · have h1b : |fderiv ℝ χ x (planeDir 1)| ≤ M1 := by simpa [Real.norm_eq_abs] using hM1 x hxc
        exact h1b.trans ((le_max_right _ _).trans (le_max_right _ _))
    · rw [hχ_deriv_zero_out x hx, ContinuousLinearMap.zero_apply, abs_zero]
      exact le_max_left _ _
  obtain ⟨Mχ, hMχ0, hMχ⟩ := hχ_deriv_bound
  have hχ_deriv_zero_in : ∀ x ∈ ball (0 : PlaneCoord) (1 / 2), fderiv ℝ χ x = 0 := by
    intro x hx
    have hev : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with z hz
      exact hχ_one z (ball_subset_closedBall hz)
    rw [hev.fderiv_eq, fderiv_const]; rfl
  let M_J : ℝ := ∑ i : Fin d, ∑ j : Fin d, |J_c i j|
  have hMJ0 : 0 ≤ M_J := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set ε₀ : ℝ := 1 / (2 * C₁ * ((d : ℝ) + 1)) with hε₀_def
  have hε₀ : 0 < ε₀ := by positivity
  refine ⟨ε₀, hε₀, ?_⟩
  intro y₀ r hr A hAmeas hA v dv0 dv1 h0 h1 hvL2 hdv0L2 hdv1L2 hv_tend hres_tend
  -- Helper: L² norm of a function vanishing outside `ball 0 (7/8)` is the same on `ball 0 (7/8)` and `ball 0 1`
  have hl2_eq_78 : ∀ (g : PlaneCoord → ℝ), (∀ x ∉ ball (0 : PlaneCoord) (7 / 8), g x = 0) →
      eLpNorm g 2 (volume.restrict (ball 0 1)) = eLpNorm g 2 (volume.restrict (ball 0 (7 / 8))) := by
    intro g hg
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num),
      eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    congr 1
    rw [← lintegral_indicator isOpen_ball.measurableSet, ← lintegral_indicator isOpen_ball.measurableSet]
    congr 1; funext x
    by_cases hx : x ∈ ball (0 : PlaneCoord) (7 / 8)
    · rw [indicator_of_mem (ball_subset_ball (by norm_num) hx), indicator_of_mem hx]
    · by_cases hx1 : x ∈ ball (0 : PlaneCoord) 1
      · simp [indicator_of_mem hx1, indicator_of_not_mem hx, hg x hx]
      · simp [indicator_of_not_mem hx1, indicator_of_not_mem hx]
  -- Helper: L² norm on `ball y₀ (r / 2)` is bounded by L² norm of `r * ballRescale` on `ball 0 (1 / 2)`
  have hl2_half : ∀ (g : PlaneCoord → ℝ),
      eLpNorm g 2 (volume.restrict (ball y₀ (r / 2))) =
        eLpNorm (fun x => r * ballRescale y₀ r g x) 2 (volume.restrict (ball 0 (1 / 2))) := by
    intro g
    have hr2 : 0 < r / 2 := half_pos hr
    have h1 := eLpNorm_ballRescale y₀ hr2 g
    have h2 : eLpNorm (fun x => r * ballRescale y₀ r g x) 2 (volume.restrict (ball 0 (1 / 2))) =
        ENNReal.ofReal r * eLpNorm (ballRescale y₀ r g) 2 (volume.restrict (ball 0 (1 / 2))) := by
      have := eLpNorm_const_smul r (ballRescale y₀ r g) (p := 2) (μ := volume.restrict (ball 0 (1 / 2)))
      simpa only [smul_eq_mul, Real.enorm_eq_ofReal hr.le] using this
    rw [h2]
    -- Change of variables `ball 0 (1 / 2)` via `x ↦ (1 / 2) • z` from `ball 0 1`
    have h3 : eLpNorm (ballRescale y₀ r g) 2 (volume.restrict (ball 0 (1 / 2))) =
        ENNReal.ofReal (1 / 2) * eLpNorm (ballRescale y₀ (r / 2) g) 2 (volume.restrict (ball 0 1)) := by
      have hsc := eLpNorm_ballRescale (0 : PlaneCoord) (show (0 : ℝ) < 1 / 2 by norm_num) (ballRescale y₀ r g)
      have heq : ballRescale (0 : PlaneCoord) (1 / 2) (ballRescale y₀ r g) = ballRescale y₀ (r / 2) g := by
        funext x; simp [ballRescale, smul_smul]; ring_nf
      rw [heq] at hsc
      rw [hsc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [h3, h1, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hr.le,
      ← ENNReal.ofReal_mul (by positivity)]
    have hmul : r * (1 / 2) * (r / 2)⁻¹ = 1 := by field_simp [hr.ne']
    rw [hmul, ENNReal.ofReal_one, one_mul]
  -- Core per-`s` inequality when `A s` is within `ε₀` of `J_c` a.e. on `ball y₀ r`
  have hbound : ∀ᶠ s in 𝓝 s₀,
      (∑ i : Fin d, (eLpNorm (fun y => dv0 s y i) 2 (volume.restrict (ball y₀ (r / 2)))).toReal) +
      (∑ i : Fin d, (eLpNorm (fun y => dv1 s y i) 2 (volume.restrict (ball y₀ (r / 2)))).toReal) ≤
      (4 * C₁ + 2) * (1 + Mχ * ((d : ℝ) + M_J + (d : ℝ) * (d : ℝ) * ε₀)) * r⁻¹ *
        (∑ i : Fin d, (eLpNorm (fun y => v s y i) 2 (volume.restrict (ball y₀ r))).toReal) +
      (4 * C₁ + 2) *
        (∑ i : Fin d, (eLpNorm (fun y => dv1 s y i + ((A s y).mulVec (dv0 s y)) i) 2
          (volume.restrict (ball y₀ r))).toReal) := by
    -- Transform `hA` to `ball 0 1`
    have hA_ae_unit : ∀ᶠ s in 𝓝 s₀, ∀ᵐ x ∂(volume.restrict (ball 0 1)),
        ∀ i j, |A s (y₀ + r • x) i j - J_c i j| ≤ ε₀ := by
      filter_upwards [hA] with s hs
      let e : PlaneCoord ≃ᵐ PlaneCoord :=
        ((Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft y₀)).toMeasurableEquiv
      have hmap : Measure.map e (volume.restrict (ball 0 1)) =
          ENNReal.ofReal (r⁻¹ ^ 2) • volume.restrict (ball y₀ r) := map_ballRescale_restrict y₀ hr
      have hac : Measure.map e (volume.restrict (ball 0 1)) ≪ volume.restrict (ball y₀ r) := by
        rw [hmap]; exact Measure.smul_absolutelyContinuous
      exact ae_of_ae_map e.measurable.aemeasurable (hac hs)
    filter_upwards [hA, hA_ae_unit] with s hAs_r hAs
    let vr : PlaneCoord → Fin d → ℝ := fun x i => ballRescale y₀ r (fun y => v s y i) x
    let dv0r : PlaneCoord → Fin d → ℝ := fun x i => r * ballRescale y₀ r (fun y => dv0 s y i) x
    let dv1r : PlaneCoord → Fin d → ℝ := fun x i => r * ballRescale y₀ r (fun y => dv1 s y i) x
    let w : PlaneCoord → Fin d → ℝ := fun x i => χ x * vr x i
    let dw0 : PlaneCoord → Fin d → ℝ := fun x i =>
      χ x * dv0r x i + vr x i * fderiv ℝ χ x (planeDir 0)
    let dw1 : PlaneCoord → Fin d → ℝ := fun x i =>
      χ x * dv1r x i + vr x i * fderiv ℝ χ x (planeDir 1)
    have hvrL2 : ∀ i, Memℒp (fun x => vr x i) 2 (volume.restrict (ball 0 1)) :=
      fun i => memℒp_ballRescale y₀ hr (hvL2 s i)
    have hdv0rL2 : ∀ i, Memℒp (fun x => dv0r x i) 2 (volume.restrict (ball 0 1)) :=
      fun i => (memℒp_ballRescale y₀ hr (hdv0L2 s i)).const_mul r
    have hdv1rL2 : ∀ i, Memℒp (fun x => dv1r x i) 2 (volume.restrict (ball 0 1)) :=
      fun i => (memℒp_ballRescale y₀ hr (hdv1L2 s i)).const_mul r
    have hwL2 : ∀ i, Memℒp (fun x => w x i) 2 (volume.restrict (ball 0 1)) := fun i =>
      memℒp_mul_of_ae_bound zero_le_one (hχ_smooth 0).continuous.aestronglyMeasurable (hvrL2 i)
        (Eventually.of_forall fun x => by rw [abs_of_nonneg (hχ_bounds x).1]; exact (hχ_bounds x).2)
    have hdw0L2 : ∀ i, Memℒp (fun x => dw0 x i) 2 (volume.restrict (ball 0 1)) := fun i =>
      (memℒp_mul_of_ae_bound zero_le_one (hχ_smooth 0).continuous.aestronglyMeasurable (hdv0rL2 i)
        (Eventually.of_forall fun x => by rw [abs_of_nonneg (hχ_bounds x).1]; exact (hχ_bounds x).2)).add
      (by
        have h := memℒp_mul_of_ae_bound hMχ0
          (((hχ_smooth 1).continuous_fderiv le_rfl).clm_apply continuous_const).aestronglyMeasurable
          (hvrL2 i) (Eventually.of_forall fun x => hMχ 0 x)
        simpa only [mul_comm] using h)
    have hdw1L2 : ∀ i, Memℒp (fun x => dw1 x i) 2 (volume.restrict (ball 0 1)) := fun i =>
      (memℒp_mul_of_ae_bound zero_le_one (hχ_smooth 0).continuous.aestronglyMeasurable (hdv1rL2 i)
        (Eventually.of_forall fun x => by rw [abs_of_nonneg (hχ_bounds x).1]; exact (hχ_bounds x).2)).add
      (by
        have h := memℒp_mul_of_ae_bound hMχ0
          (((hχ_smooth 1).continuous_fderiv le_rfl).clm_apply continuous_const).aestronglyMeasurable
          (hvrL2 i) (Eventually.of_forall fun x => hMχ 1 x)
        simpa only [mul_comm] using h)
    have hdw0_weak : chartWeakDerivVec (ball 0 1) (planeDir 0) w dw0 := fun i =>
      weakMultiplier (ball 0 1) isOpen_ball (planeDir 0) χ _ _
        (fun m => (hχ_smooth m).contDiffOn) (chartWeakDeriv_ballRescale y₀ hr (h0 s i))
    have hdw1_weak : chartWeakDerivVec (ball 0 1) (planeDir 1) w dw1 := fun i =>
      weakMultiplier (ball 0 1) isOpen_ball (planeDir 1) χ _ _
        (fun m => (hχ_smooth m).contDiffOn) (chartWeakDeriv_ballRescale y₀ hr (h1 s i))
    have hweq := constEllipticOp_weakEquation J_c isOpen_ball hdw0_weak hdw1_weak
    have hw_sob0 : IsChartSobolevVec (ball 0 1) 0 2 w := fun i =>
      ⟨fun _ => fun x => w x i, fun ab hab => by
        obtain ⟨a, b⟩ := ab
        have h00 : a = 0 ∧ b = 0 := by simp only [chartMultiIndices, Finset.mem_filter] at hab; omega
        obtain ⟨rfl, rfl⟩ := h00
        exact ⟨EventuallyEq.rfl, hwL2 i⟩⟩
    have hη_L2 : ∀ i, Memℒp (fun x => dw1 x i + (J_c.mulVec (dw0 x)) i) 2 (volume.restrict (ball 0 1)) := by
      intro i
      refine (hdw1L2 i).add ?_
      simp only [Matrix.mulVec, dotProduct]
      exact memℒp_finset_sum _ fun j _ => (hdw0L2 j).const_mul (J_c i j)
    have hη_sob0 : IsChartSobolevVec (ball 0 1) 0 2 (fun x => dw1 x + J_c.mulVec (dw0 x)) := fun i =>
      ⟨fun _ => fun x => dw1 x i + (J_c.mulVec (dw0 x)) i, fun ab hab => by
        obtain ⟨a, b⟩ := ab
        have h00 : a = 0 ∧ b = 0 := by simp only [chartMultiIndices, Finset.mem_filter] at hab; omega
        obtain ⟨rfl, rfl⟩ := h00
        exact ⟨EventuallyEq.rfl, hη_L2 i⟩⟩
    obtain ⟨hw_sob1, hmain⟩ := hest w (fun x => dw1 x + J_c.mulVec (dw0 x)) hweq hw_sob0 hη_sob0
    -- Build explicit 1-jet of `w · i` on `ball 0 (7/8)` to compare `L²` of `dw0, dw1` with `chartSobolevNorm`
    have hjet_w : ∀ i, HasChartWeakJet (ball 0 (7 / 8)) 1 2 (fun x => w x i)
        (fun ab => if ab = (0, 0) then fun x => w x i
          else if ab = (1, 0) then fun x => dw0 x i else fun x => dw1 x i) := by
      intro i ab hab
      have hsub : ball (0 : PlaneCoord) (7 / 8) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
      obtain ⟨a, b⟩ := ab
      have hle : a + b ≤ 1 := (Finset.mem_filter.mp hab).2
      have ha : a ≤ 1 := by omega
      have hb : b ≤ 1 := by omega
      interval_cases a <;> interval_cases b
      · exact ⟨EventuallyEq.rfl, (hwL2 i).mono_measure (Measure.restrict_mono hsub le_rfl)⟩
      · simp only [Prod.mk.injEq, zero_ne_one, and_false, ↓reduceIte, one_ne_zero, and_true]
        exact ⟨⟨fun x => w x i, EventuallyEq.rfl, weakDeriv_mono hsub (hdw1_weak i)⟩,
          (hdw1L2 i).mono_measure (Measure.restrict_mono hsub le_rfl)⟩
      · simp only [Prod.mk.injEq, one_ne_zero, false_and, ↓reduceIte, and_self]
        exact ⟨⟨fun x => w x i, EventuallyEq.rfl, weakDeriv_mono hsub (hdw0_weak i)⟩,
          (hdw0L2 i).mono_measure (Measure.restrict_mono hsub le_rfl)⟩
      · omega
    have hmem10 : (1, 0) ∈ chartMultiIndices 1 := by
      simp [chartMultiIndices]
    have hmem01 : (0, 1) ∈ chartMultiIndices 1 := by
      simp [chartMultiIndices]
    have hmem00 : (0, 0) ∈ chartMultiIndices 0 := by
      simp [chartMultiIndices]
    let G0 : ℝ := ∑ i : Fin d, (eLpNorm (fun x => dw0 x i) 2 (volume.restrict (ball 0 1))).toReal
    let G1 : ℝ := ∑ i : Fin d, (eLpNorm (fun x => dw1 x i) 2 (volume.restrict (ball 0 1))).toReal
    have hG0_le : G0 ≤ chartSobolevNormVec (ball 0 (7 / 8)) 1 2 w := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h78 := hl2_eq_78 (fun x => dw0 x i) fun x hx => by
        simp [dw0, hχ_zero x (fun h => hx (ball_subset_ball (by norm_num) h)), hχ_deriv_zero_out x hx]
      rw [h78]
      simpa using eLpNorm_le_chartSobolevNorm isOpen_ball (hjet_w i) hmem10
    have hG1_le : G1 ≤ chartSobolevNormVec (ball 0 (7 / 8)) 1 2 w := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h78 := hl2_eq_78 (fun x => dw1 x i) fun x hx => by
        simp [dw1, hχ_zero x (fun h => hx (ball_subset_ball (by norm_num) h)), hχ_deriv_zero_out x hx]
      rw [h78]
      simpa using eLpNorm_le_chartSobolevNorm isOpen_ball (hjet_w i) hmem01
    -- Express `chartSobolevNormVec (ball 0 1) 0 2` as sum of L² norms
    have hsob0_eq : ∀ (f : PlaneCoord → Fin d → ℝ),
        (∀ i, Memℒp (fun x => f x i) 2 (volume.restrict (ball 0 1))) →
        chartSobolevNormVec (ball 0 1) 0 2 f ≤
          ∑ i : Fin d, (eLpNorm (fun x => f x i) 2 (volume.restrict (ball 0 1))).toReal := by
      intro f hf
      refine Finset.sum_le_sum fun i _ => ?_
      have hjet : HasChartWeakJet (ball 0 1) 0 2 (fun x => f x i) (fun _ => fun x => f x i) := by
        intro ab hab
        obtain ⟨a, b⟩ := ab
        have h00 : a = 0 ∧ b = 0 := by simp only [chartMultiIndices, Finset.mem_filter] at hab; omega
        obtain ⟨rfl, rfl⟩ := h00
        exact ⟨EventuallyEq.rfl, hf i⟩
      have hle := chartSobolevNorm_le_sum_eLpNorm isOpen_ball hjet
      have hcard : chartMultiIndices 0 = {(0, 0)} := by decide
      rwa [hcard, Finset.sum_singleton] at hle
    have hV0_le : chartSobolevNormVec (ball 0 1) 0 2 w ≤
        r⁻¹ * ∑ i : Fin d, (eLpNorm (fun y => v s y i) 2 (volume.restrict (ball y₀ r))).toReal := by
      refine (hsob0_eq w hwL2).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : eLpNorm (fun x => w x i) 2 (volume.restrict (ball 0 1)) ≤
          eLpNorm (fun x => vr x i) 2 (volume.restrict (ball 0 1)) := by
        refine eLpNorm_mono fun x => ?_
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_bounds x).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hχ_bounds x).2
      have h2 := ENNReal.toReal_mono (hvrL2 i).eLpNorm_lt_top.ne h1
      rw [eLpNorm_ballRescale y₀ hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_pos.mpr hr).le] at h2
      exact h2
    -- Bound the RHS `∑ i, ‖dw1 · i + (J_c dw0) · i‖_{L²(B₁)}` via the exact 3-term split!
    have hRHS_le : chartSobolevNormVec (ball 0 1) 0 2 (fun x => dw1 x + J_c.mulVec (dw0 x)) ≤
        (∑ i : Fin d, (eLpNorm (fun y => dv1 s y i + ((A s y).mulVec (dv0 s y)) i) 2
          (volume.restrict (ball y₀ r))).toReal) +
        (d : ℝ) * ε₀ * G0 +
        Mχ * ((d : ℝ) + M_J + (d : ℝ) * (d : ℝ) * ε₀) * r⁻¹ *
          (∑ i : Fin d, (eLpNorm (fun y => v s y i) 2 (volume.restrict (ball y₀ r))).toReal) := by
      refine (hsob0_eq _ hη_L2).trans ?_
      let Vsum : ℝ := ∑ i : Fin d, (eLpNorm (fun y => v s y i) 2 (volume.restrict (ball y₀ r))).toReal
      have hVsum0 : 0 ≤ Vsum := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
      have hG00 : 0 ≤ G0 := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
      -- Bound each component `i` using pointwise a.e. triangle inequality!
      have hcomp : ∀ i : Fin d,
          (eLpNorm (fun x => dw1 x i + (J_c.mulVec (dw0 x)) i) 2 (volume.restrict (ball 0 1))).toReal ≤
          (eLpNorm (fun y => dv1 s y i + ((A s y).mulVec (dv0 s y)) i) 2
            (volume.restrict (ball y₀ r))).toReal +
          ε₀ * G0 +
          Mχ * (1 + ∑ j : Fin d, (|J_c i j| + ε₀)) * r⁻¹ * Vsum := by
        intro i
        let res_i : PlaneCoord → ℝ := fun y => dv1 s y i + ((A s y).mulVec (dv0 s y)) i
        let term1 : PlaneCoord → ℝ := fun x => r * ballRescale y₀ r res_i x
        let term2 : PlaneCoord → ℝ := fun x => ∑ j : Fin d, ε₀ * |dw0 x j|
        let term3 : PlaneCoord → ℝ := fun x =>
          Mχ * |vr x i| + ∑ j : Fin d, (|J_c i j| + ε₀) * Mχ * |vr x j|
        have hae_le : ∀ᵐ x ∂(volume.restrict (ball 0 1)),
            ‖dw1 x i + (J_c.mulVec (dw0 x)) i‖ ≤ ‖term1 x‖ + ‖term2 x‖ + ‖term3 x‖ := by
          filter_upwards [hAs] with x hxA
          have hid : dw1 x i + (J_c.mulVec (dw0 x)) i =
              χ x * term1 x +
              (∑ j : Fin d, (J_c i j - A s (y₀ + r • x) i j) * dw0 x j) +
              (vr x i * fderiv ℝ χ x (planeDir 1) +
                ∑ j : Fin d, A s (y₀ + r • x) i j * (vr x j * fderiv ℝ χ x (planeDir 0))) := by
            simp only [dw1, dw0, dv1r, dv0r, term1, res_i, ballRescale, Matrix.mulVec, dotProduct]
            have hsum_eq : (∑ j : Fin d, J_c i j * (χ x * (r * dv0 s (y₀ + r • x) j) +
                vr x j * fderiv ℝ χ x (planeDir 0))) =
              χ x * (r * ∑ j : Fin d, A s (y₀ + r • x) i j * dv0 s (y₀ + r • x) j) +
              (∑ j : Fin d, (J_c i j - A s (y₀ + r • x) i j) *
                (χ x * (r * dv0 s (y₀ + r • x) j) + vr x j * fderiv ℝ χ x (planeDir 0))) +
              (∑ j : Fin d, A s (y₀ + r • x) i j * (vr x j * fderiv ℝ χ x (planeDir 0))) := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ => by ring
            rw [hsum_eq]
            ring
          rw [hid]
          have h1 : ‖χ x * term1 x‖ ≤ ‖term1 x‖ := by
            rw [norm_mul, Real.norm_of_nonneg (hχ_bounds x).1]
            exact mul_le_of_le_one_left (norm_nonneg _) (hχ_bounds x).2
          have h2 : ‖∑ j : Fin d, (J_c i j - A s (y₀ + r • x) i j) * dw0 x j‖ ≤ ‖term2 x‖ := by
            refine (norm_sum_le _ _).trans ?_
            have hnn : 0 ≤ term2 x := Finset.sum_nonneg fun j _ => mul_nonneg hε₀.le (abs_nonneg _)
            rw [Real.norm_of_nonneg hnn]
            refine Finset.sum_le_sum fun j _ => ?_
            rw [Real.norm_eq_abs, abs_mul, abs_sub_comm]
            exact mul_le_mul_of_nonneg_right (hxA i j) (abs_nonneg _)
          have h3 : ‖vr x i * fderiv ℝ χ x (planeDir 1) +
              ∑ j : Fin d, A s (y₀ + r • x) i j * (vr x j * fderiv ℝ χ x (planeDir 0))‖ ≤ ‖term3 x‖ := by
            have hnn : 0 ≤ term3 x := add_nonneg (mul_nonneg hMχ0 (abs_nonneg _))
              (Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (by linarith [abs_nonneg (J_c i j)]) hMχ0) (abs_nonneg _))
            rw [Real.norm_of_nonneg hnn]
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [Real.norm_eq_abs, abs_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right (hMχ 1 x) (abs_nonneg _)
            · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
              rw [Real.norm_eq_abs, abs_mul, abs_mul]
              have hAb : |A s (y₀ + r • x) i j| ≤ |J_c i j| + ε₀ := by
                have := hxA i j
                linarith [abs_sub_abs_le_abs_sub (A s (y₀ + r • x) i j) (J_c i j)]
              calc |A s (y₀ + r • x) i j| * (|vr x j| * |fderiv ℝ χ x (planeDir 0)|)
                  ≤ (|J_c i j| + ε₀) * (|vr x j| * Mχ) :=
                    mul_le_mul hAb (mul_le_mul_of_nonneg_left (hMχ 0 x) (abs_nonneg _))
                      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by linarith [abs_nonneg (J_c i j)])
                _ = (|J_c i j| + ε₀) * Mχ * |vr x j| := by ring
          exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
        have hterm1_mem : Memℒp term1 2 (volume.restrict (ball 0 1)) := by
          have hres_mem : Memℒp res_i 2 (volume.restrict (ball y₀ r)) := by
            refine (hdv1L2 s i).add ?_
            simp only [Matrix.mulVec, dotProduct]
            refine memℒp_finset_sum _ fun j _ => ?_
            have hAb : ∀ᵐ y ∂(volume.restrict (ball y₀ r)), |A s y i j| ≤ |J_c i j| + ε₀ := by
              filter_upwards [hAs_r] with y hy
              linarith [abs_sub_abs_le_abs_sub (A s y i j) (J_c i j), hy i j]
            exact memℒp_mul_of_ae_bound (by linarith [abs_nonneg (J_c i j)]) (hAmeas s i j) (hdv0L2 s j) hAb
          exact (memℒp_ballRescale y₀ hr hres_mem).const_mul r
        have hterm2_mem : Memℒp term2 2 (volume.restrict (ball 0 1)) :=
          memℒp_finset_sum _ fun j _ => (hdw0L2 j).norm.const_mul ε₀
        have hterm3_mem : Memℒp term3 2 (volume.restrict (ball 0 1)) :=
          ((hvrL2 i).norm.const_mul Mχ).add
            (memℒp_finset_sum _ fun j _ => (hvrL2 j).norm.const_mul ((|J_c i j| + ε₀) * Mχ))
        have hle_e : eLpNorm (fun x => dw1 x i + (J_c.mulVec (dw0 x)) i) 2 (volume.restrict (ball 0 1)) ≤
            eLpNorm (fun x => ‖term1 x‖ + ‖term2 x‖ + ‖term3 x‖) 2 (volume.restrict (ball 0 1)) := by
          refine eLpNorm_mono_ae (hae_le.mono fun x hx => ?_)
          exact hx.trans_eq (Real.norm_of_nonneg (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))).symm
        have htri1 := eLpNorm_add_le (hterm1_mem.norm.aestronglyMeasurable.add hterm2_mem.norm.aestronglyMeasurable)
          hterm3_mem.norm.aestronglyMeasurable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        have htri2 := eLpNorm_add_le hterm1_mem.norm.aestronglyMeasurable hterm2_mem.norm.aestronglyMeasurable
          (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        have hle_all : eLpNorm (fun x => dw1 x i + (J_c.mulVec (dw0 x)) i) 2 (volume.restrict (ball 0 1)) ≤
            eLpNorm term1 2 (volume.restrict (ball 0 1)) +
            eLpNorm term2 2 (volume.restrict (ball 0 1)) +
            eLpNorm term3 2 (volume.restrict (ball 0 1)) := by
          simpa only [eLpNorm_norm] using hle_e.trans (htri1.trans (add_le_add_right htri2 _))
        have htoR := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hterm1_mem.eLpNorm_lt_top.ne, hterm2_mem.eLpNorm_lt_top.ne⟩,
            hterm3_mem.eLpNorm_lt_top.ne⟩) hle_all
        rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hterm1_mem.eLpNorm_lt_top.ne, hterm2_mem.eLpNorm_lt_top.ne⟩)
            hterm3_mem.eLpNorm_lt_top.ne,
          ENNReal.toReal_add hterm1_mem.eLpNorm_lt_top.ne hterm2_mem.eLpNorm_lt_top.ne] at htoR
        -- Bound each of the 3 `toReal` pieces
        have hb1 : (eLpNorm term1 2 (volume.restrict (ball 0 1))).toReal =
            (eLpNorm res_i 2 (volume.restrict (ball y₀ r))).toReal := by
          have hsm := eLpNorm_const_smul r (ballRescale y₀ r res_i) (p := 2) (μ := volume.restrict (ball 0 1))
          change (eLpNorm (r • ballRescale y₀ r res_i) 2 (volume.restrict (ball 0 1))).toReal = _
          rw [hsm, Real.enorm_eq_ofReal hr.le, eLpNorm_ballRescale y₀ hr, ← mul_assoc,
            ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one, one_mul]
        have hb2 : (eLpNorm term2 2 (volume.restrict (ball 0 1))).toReal ≤ ε₀ * G0 := by
          have hsum := eLpNorm_finset_sum_le' (Finset.univ : Finset (Fin d))
            (fun j x => ε₀ * |dw0 x j|)
            (fun j _ => ((hdw0L2 j).norm.const_mul ε₀).aestronglyMeasurable)
          have htop : (∑ j : Fin d, eLpNorm (fun x => ε₀ * |dw0 x j|) 2 (volume.restrict (ball 0 1))) ≠ ⊤ :=
            ENNReal.sum_ne_top.mpr fun j _ => ((hdw0L2 j).norm.const_mul ε₀).eLpNorm_lt_top.ne
          refine (ENNReal.toReal_mono htop hsum).trans ?_
          rw [ENNReal.toReal_sum
              (f := fun j => eLpNorm (fun x => ε₀ * |dw0 x j|) 2 (volume.restrict (ball 0 1)))
              (fun j _ => ((hdw0L2 j).norm.const_mul ε₀).eLpNorm_lt_top.ne),
            Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => le_of_eq ?_
          have hsm := eLpNorm_const_smul ε₀ (fun x => ‖dw0 x j‖) (p := 2) (μ := volume.restrict (ball 0 1))
          change (eLpNorm (ε₀ • fun x => ‖dw0 x j‖) 2 (volume.restrict (ball 0 1))).toReal = _
          rw [hsm, Real.enorm_eq_ofReal hε₀.le, eLpNorm_norm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hε₀.le]
        have hb3 : (eLpNorm term3 2 (volume.restrict (ball 0 1))).toReal ≤
            Mχ * (1 + ∑ j : Fin d, (|J_c i j| + ε₀)) * r⁻¹ * Vsum := by
          have hvr_toR : ∀ j : Fin d,
              (eLpNorm (fun x => |vr x j|) 2 (volume.restrict (ball 0 1))).toReal ≤ r⁻¹ * Vsum := by
            intro j
            have h1 : (eLpNorm (fun x => |vr x j|) 2 (volume.restrict (ball 0 1))).toReal =
                r⁻¹ * (eLpNorm (fun y => v s y j) 2 (volume.restrict (ball y₀ r))).toReal := by
              rw [show (fun x => |vr x j|) = fun x => ‖vr x j‖ from rfl, eLpNorm_norm,
                eLpNorm_ballRescale y₀ hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_pos.mpr hr).le]
            rw [h1]
            exact mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun l => (eLpNorm (fun y => v s y l) 2 (volume.restrict (ball y₀ r))).toReal)
                (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j))
              (inv_pos.mpr hr).le
          have h3a := eLpNorm_add_le ((hvrL2 i).norm.const_mul Mχ).aestronglyMeasurable
            (memℒp_finset_sum (Finset.univ : Finset (Fin d)) fun j _ =>
              (hvrL2 j).norm.const_mul ((|J_c i j| + ε₀) * Mχ)).aestronglyMeasurable
            (by norm_num : (1 : ℝ≥0∞) ≤ 2)
          have h3b := eLpNorm_finset_sum_le' (Finset.univ : Finset (Fin d))
            (fun j x => (|J_c i j| + ε₀) * Mχ * |vr x j|)
            (fun j _ => ((hvrL2 j).norm.const_mul ((|J_c i j| + ε₀) * Mχ)).aestronglyMeasurable)
          have h3top : eLpNorm (fun x => Mχ * |vr x i|) 2 (volume.restrict (ball 0 1)) +
              ∑ j : Fin d, eLpNorm (fun x => (|J_c i j| + ε₀) * Mχ * |vr x j|) 2 (volume.restrict (ball 0 1)) ≠ ⊤ :=
            ENNReal.add_ne_top.mpr ⟨((hvrL2 i).norm.const_mul Mχ).eLpNorm_lt_top.ne,
              ENNReal.sum_ne_top.mpr fun j _ => ((hvrL2 j).norm.const_mul _).eLpNorm_lt_top.ne⟩
          have htoR3 := ENNReal.toReal_mono h3top (h3a.trans (add_le_add_left h3b _))
          rw [ENNReal.toReal_add
              (a := eLpNorm (fun x => Mχ * |vr x i|) 2 (volume.restrict (ball 0 1)))
              (b := ∑ j : Fin d, eLpNorm (fun x => (|J_c i j| + ε₀) * Mχ * |vr x j|) 2 (volume.restrict (ball 0 1)))
              ((hvrL2 i).norm.const_mul Mχ).eLpNorm_lt_top.ne
              (ENNReal.sum_ne_top.mpr fun j _ => ((hvrL2 j).norm.const_mul _).eLpNorm_lt_top.ne),
            ENNReal.toReal_sum
              (f := fun j => eLpNorm (fun x => (|J_c i j| + ε₀) * Mχ * |vr x j|) 2 (volume.restrict (ball 0 1)))
              (fun j _ => ((hvrL2 j).norm.const_mul _).eLpNorm_lt_top.ne)] at htoR3
          refine htoR3.trans ?_
          have hpart1 : (eLpNorm (fun x => Mχ * |vr x i|) 2 (volume.restrict (ball 0 1))).toReal ≤
              Mχ * (r⁻¹ * Vsum) := by
            have hsm := eLpNorm_const_smul Mχ (fun x => |vr x i|) (p := 2) (μ := volume.restrict (ball 0 1))
            change (eLpNorm (Mχ • fun x => |vr x i|) 2 (volume.restrict (ball 0 1))).toReal ≤ _
            rw [hsm, Real.enorm_eq_ofReal hMχ0, ENNReal.toReal_mul, ENNReal.toReal_ofReal hMχ0]
            exact mul_le_mul_of_nonneg_left (hvr_toR i) hMχ0
          have hpart2 : (∑ j : Fin d, (eLpNorm (fun x => (|J_c i j| + ε₀) * Mχ * |vr x j|) 2
              (volume.restrict (ball 0 1))).toReal) ≤
              (∑ j : Fin d, (|J_c i j| + ε₀) * Mχ) * (r⁻¹ * Vsum) := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun j _ => ?_
            have hc : 0 ≤ (|J_c i j| + ε₀) * Mχ := mul_nonneg (by linarith [abs_nonneg (J_c i j)]) hMχ0
            have hsm := eLpNorm_const_smul ((|J_c i j| + ε₀) * Mχ) (fun x => |vr x j|) (p := 2)
              (μ := volume.restrict (ball 0 1))
            change (eLpNorm (((|J_c i j| + ε₀) * Mχ) • fun x => |vr x j|) 2 (volume.restrict (ball 0 1))).toReal ≤ _
            rw [hsm, Real.enorm_eq_ofReal hc, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]
            exact mul_le_mul_of_nonneg_left (hvr_toR j) hc
          have hlin : Mχ * (r⁻¹ * Vsum) + (∑ j : Fin d, (|J_c i j| + ε₀) * Mχ) * (r⁻¹ * Vsum) =
              Mχ * (1 + ∑ j : Fin d, (|J_c i j| + ε₀)) * r⁻¹ * Vsum := by
            rw [← Finset.sum_mul]
            ring
          linarith
        linarith
      -- Sum `hcomp` over `i : Fin d`
      have hsum_all := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcomp i
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_all
      have hconst_sum : (∑ _i : Fin d, ε₀ * G0) = (d : ℝ) * ε₀ * G0 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      -- Clean up the `Vsum` coefficient
      have hcoef : (∑ i : Fin d, Mχ * (1 + ∑ j : Fin d, (|J_c i j| + ε₀)) * r⁻¹ * Vsum) =
          Mχ * ((d : ℝ) + M_J + (d : ℝ) * (d : ℝ) * ε₀) * r⁻¹ * Vsum := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, M_J]
        ring
      rw [hconst_sum, hcoef] at hsum_all
      exact hsum_all
    -- Absorb `C₁ * d * ε₀ * G0 ≤ (1 / 2) * G0` into LHS!
    have hVsum0 : 0 ≤ ∑ i : Fin d, (eLpNorm (fun y => v s y i) 2 (volume.restrict (ball y₀ r))).toReal :=
      Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hRsum0 : 0 ≤ ∑ i : Fin d, (eLpNorm (fun y => dv1 s y i + ((A s y).mulVec (dv0 s y)) i) 2
        (volume.restrict (ball y₀ r))).toReal :=
      Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hG00 : 0 ≤ G0 := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hG10 : 0 ≤ G1 := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hCd : C₁ * ((d : ℝ) * ε₀) ≤ 1 / 2 := by
      rw [hε₀_def]
      have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      have hle : (d : ℝ) ≤ (d : ℝ) + 1 := by linarith
      calc C₁ * ((d : ℝ) * (1 / (2 * C₁ * ((d : ℝ) + 1))))
          = (d : ℝ) / (2 * ((d : ℝ) + 1)) := by field_simp [hC₁.ne', hd1.ne']; ring
        _ ≤ ((d : ℝ) + 1) / (2 * ((d : ℝ) + 1)) := div_le_div_of_nonneg_right hle (by positivity)
        _ = 1 / 2 := by field_simp [hd1.ne']; ring
    let K : ℝ := 1 + Mχ * ((d : ℝ) + M_J + (d : ℝ) * (d : ℝ) * ε₀)
    have hK0 : 0 ≤ K := by positivity
    let Vsum : ℝ := ∑ i : Fin d, (eLpNorm (fun y => v s y i) 2 (volume.restrict (ball y₀ r))).toReal
    let Rsum : ℝ := ∑ i : Fin d, (eLpNorm (fun y => dv1 s y i + ((A s y).mulVec (dv0 s y)) i) 2
        (volume.restrict (ball y₀ r))).toReal
    have hG0_main : G0 ≤ C₁ * (K * r⁻¹ * Vsum + Rsum) + (1 / 2) * G0 := by
      have h1 : G0 ≤ C₁ * (r⁻¹ * Vsum + (Rsum + (d : ℝ) * ε₀ * G0 +
          Mχ * ((d : ℝ) + M_J + (d : ℝ) * (d : ℝ) * ε₀) * r⁻¹ * Vsum)) :=
        hG0_le.trans (hmain.trans (mul_le_mul_of_nonneg_left (add_le_add hV0_le hRHS_le) hC₁.le))
      have h2 : C₁ * ((d : ℝ) * ε₀ * G0) ≤ (1 / 2) * G0 := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hCd hG00
      have h3 : C₁ * (r⁻¹ * Vsum + (Rsum + (d : ℝ) * ε₀ * G0 +
          Mχ * ((d : ℝ) + M_J + (d : ℝ) * (d : ℝ) * ε₀) * r⁻¹ * Vsum)) =
          C₁ * (K * r⁻¹ * Vsum + Rsum) + C₁ * ((d : ℝ) * ε₀ * G0) := by
        simp only [K]; ring
      linarith
    have hG0_fin : G0 ≤ 2 * C₁ * (K * r⁻¹ * Vsum + Rsum) := by linarith
    have hG1_fin : G1 ≤ 2 * C₁ * (K * r⁻¹ * Vsum + Rsum) := by
      have h1 : G1 ≤ C₁ * (K * r⁻¹ * Vsum + Rsum) + (1 / 2) * G0 := by
        have h1' : G1 ≤ C₁ * (r⁻¹ * Vsum + (Rsum + (d : ℝ) * ε₀ * G0 +
            Mχ * ((d : ℝ) + M_J + (d : ℝ) * (d : ℝ) * ε₀) * r⁻¹ * Vsum)) :=
          hG1_le.trans (hmain.trans (mul_le_mul_of_nonneg_left (add_le_add hV0_le hRHS_le) hC₁.le))
        have h2 : C₁ * ((d : ℝ) * ε₀ * G0) ≤ (1 / 2) * G0 := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hCd hG00
        have h3 : C₁ * (r⁻¹ * Vsum + (Rsum + (d : ℝ) * ε₀ * G0 +
            Mχ * ((d : ℝ) + M_J + (d : ℝ) * (d : ℝ) * ε₀) * r⁻¹ * Vsum)) =
            C₁ * (K * r⁻¹ * Vsum + Rsum) + C₁ * ((d : ℝ) * ε₀ * G0) := by
          simp only [K]; ring
        linarith
      linarith
    -- Relate `ball y₀ (r / 2)` back to `G0` and `G1` via `hl2_half`
    have hhalf0 : (∑ i : Fin d, (eLpNorm (fun y => dv0 s y i) 2 (volume.restrict (ball y₀ (r / 2)))).toReal) ≤ G0 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hl2_half]
      have h1 : eLpNorm (fun x => r * ballRescale y₀ r (fun y => dv0 s y i) x) 2
            (volume.restrict (ball 0 (1 / 2))) =
          eLpNorm (fun x => dw0 x i) 2 (volume.restrict (ball 0 (1 / 2))) := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
        simp [dw0, dv0r, hχ_one x (ball_subset_closedBall hx), hχ_deriv_zero_in x hx]
      rw [h1]
      exact ENNReal.toReal_mono (hdw0L2 i).eLpNorm_lt_top.ne
        (eLpNorm_mono_measure _ (Measure.restrict_mono (ball_subset_ball (by norm_num)) le_rfl))
    have hhalf1 : (∑ i : Fin d, (eLpNorm (fun y => dv1 s y i) 2 (volume.restrict (ball y₀ (r / 2)))).toReal) ≤ G1 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hl2_half]
      have h1 : eLpNorm (fun x => r * ballRescale y₀ r (fun y => dv1 s y i) x) 2
            (volume.restrict (ball 0 (1 / 2))) =
          eLpNorm (fun x => dw1 x i) 2 (volume.restrict (ball 0 (1 / 2))) := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
        simp [dw1, dv1r, hχ_one x (ball_subset_closedBall hx), hχ_deriv_zero_in x hx]
      rw [h1]
      exact ENNReal.toReal_mono (hdw1L2 i).eLpNorm_lt_top.ne
        (eLpNorm_mono_measure _ (Measure.restrict_mono (ball_subset_ball (by norm_num)) le_rfl))
    have hfin : G0 + G1 ≤ (4 * C₁ + 2) * K * r⁻¹ * Vsum + (4 * C₁ + 2) * Rsum := by
      have hKV : 0 ≤ K * r⁻¹ * Vsum := by positivity
      nlinarith
    linarith
  -- Conclude `Tendsto` to `0` for every component `i` by squeeze theorem!
  have hRHS_tend : Tendsto (fun s =>
      (4 * C₁ + 2) * (1 + Mχ * ((d : ℝ) + M_J + (d : ℝ) * (d : ℝ) * ε₀)) * r⁻¹ *
        (∑ i : Fin d, (eLpNorm (fun y => v s y i) 2 (volume.restrict (ball y₀ r))).toReal) +
      (4 * C₁ + 2) *
        (∑ i : Fin d, (eLpNorm (fun y => dv1 s y i + ((A s y).mulVec (dv0 s y)) i) 2
          (volume.restrict (ball y₀ r))).toReal)) (𝓝 s₀) (𝓝 0) := by
    have hv_sum : Tendsto (fun s => ∑ i : Fin d, (eLpNorm (fun y => v s y i) 2
        (volume.restrict (ball y₀ r))).toReal) (𝓝 s₀) (𝓝 0) := by
      simpa using tendsto_finset_sum Finset.univ fun i _ => hv_tend i
    have hr_sum : Tendsto (fun s => ∑ i : Fin d, (eLpNorm (fun y => dv1 s y i + ((A s y).mulVec (dv0 s y)) i) 2
        (volume.restrict (ball y₀ r))).toReal) (𝓝 s₀) (𝓝 0) := by
      simpa using tendsto_finset_sum Finset.univ fun i _ => hres_tend i
    simpa using (tendsto_const_nhds.mul hv_sum).add (tendsto_const_nhds.mul hr_sum)
  intro i
  constructor
  · refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ hRHS_tend
    filter_upwards [hbound] with s hs
    have h1 : (eLpNorm (fun y => dv0 s y i) 2 (volume.restrict (ball y₀ (r / 2)))).toReal ≤
        ∑ j : Fin d, (eLpNorm (fun y => dv0 s y j) 2 (volume.restrict (ball y₀ (r / 2)))).toReal :=
      Finset.single_le_sum (f := fun j => (eLpNorm (fun y => dv0 s y j) 2 (volume.restrict (ball y₀ (r / 2)))).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ j : Fin d, (eLpNorm (fun y => dv1 s y j) 2 (volume.restrict (ball y₀ (r / 2)))).toReal :=
      Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    linarith
  · refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ hRHS_tend
    filter_upwards [hbound] with s hs
    have h1 : (eLpNorm (fun y => dv1 s y i) 2 (volume.restrict (ball y₀ (r / 2)))).toReal ≤
        ∑ j : Fin d, (eLpNorm (fun y => dv1 s y j) 2 (volume.restrict (ball y₀ (r / 2)))).toReal :=
      Finset.single_le_sum (f := fun j => (eLpNorm (fun y => dv1 s y j) 2 (volume.restrict (ball y₀ (r / 2)))).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ j : Fin d, (eLpNorm (fun y => dv0 s y j) 2 (volume.restrict (ball y₀ (r / 2)))).toReal :=
      Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    linarith

end LinearStep

/-! ### Section 4: Sobolev `L∞` bounds, Leibniz commutator splitting, and nonlinear bootstrap -/

section NonlinearBootstrap

/-- For `ChartSobolevPointwiseCondition k l 2` and `V ⋐ U`, every weak derivative of order `≤ l`
of a `W^{k,2}(U)` function is bounded a.e. on `V` by `C * chartSobolevNorm U k 2 f`. -/
theorem exists_ae_deriv_bound {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : IsChartRelCompact V U) (k l : ℕ) (hkl : ChartSobolevPointwiseCondition k l 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : PlaneCoord → ℝ) (G : ℕ × ℕ → PlaneCoord → ℝ),
      HasChartWeakJet U k 2 f G →
      ∀ ab : ℕ × ℕ, ab.1 + ab.2 ≤ l →
        ∀ᵐ y ∂(volume.restrict V), |G ab y| ≤ C * chartSobolevNorm U k 2 f := by
  obtain ⟨C, hC, hint⟩ := interiorChartEstimate U hU k l 2 expTwo hkl V hV hVU
  refine ⟨C, hC, fun f G hG ab hab => ?_⟩
  have hf_sob : IsChartSobolev U k 2 f := ⟨G, hG⟩
  obtain ⟨F, hFc, haeF⟩ := representativeEmbedding U hU k l 2 expTwo hkl f hf_sob
  have hF_jet : HasChartWeakJet U k 2 F G := fun cd hcd =>
    ⟨by
      have hcongr : ∀ (w : List PlaneCoord) (g₁ g₂ h : PlaneCoord → ℝ),
          g₁ =ᵐ[volume.restrict U] g₂ → chartWeakDerivWord U w g₁ h → chartWeakDerivWord U w g₂ h := by
        intro w
        induction w with
        | nil => intro g₁ g₂ h h12 h1; exact h12.symm.trans h1
        | cons v w ih =>
          intro g₁ g₂ h h12 ⟨k', hk', hd⟩
          exact ⟨k', ih _ _ _ h12 hk', hd⟩
      exact hcongr _ f F (G cd) haeF (hG cd hcd).1,
      (hG cd hcd).2⟩
  have hN_eq : chartSobolevNorm U k 2 F = chartSobolevNorm U k 2 f := by
    unfold chartSobolevNorm chartSobolevENorm
    rw [weakJetNormAgreement_ae U hU k 2 F G hF_jet, weakJetNormAgreement_ae U hU k 2 f G hG]
  have hiter_cd : ∀ n : ℕ, n ≤ l →
      ContDiffOn ℝ ((l - n : ℕ) : WithTop ℕ∞) (iteratedFDeriv ℝ n F) U := by
    intro n
    induction n with
    | zero =>
      intro _
      have heq : iteratedFDeriv ℝ 0 F =
          (continuousMultilinearCurryFin0 ℝ PlaneCoord ℝ).symm ∘ F := by
        funext x; ext m; simp
      rw [heq, Nat.sub_zero]
      exact (continuousMultilinearCurryFin0 ℝ PlaneCoord ℝ).symm.contDiff.comp_contDiffOn hFc
    | succ n ih =>
      intro hn
      have hfd : ContDiffOn ℝ ((l - (n + 1) : ℕ) : WithTop ℕ∞) (fderiv ℝ (iteratedFDeriv ℝ n F)) U :=
        (ih (by omega)).fderiv_of_isOpen hU (by exact_mod_cast (by omega : l - (n + 1) + 1 ≤ l - n))
      have heq : iteratedFDeriv ℝ (n + 1) F =
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => PlaneCoord) ℝ).symm ∘
            fderiv ℝ (iteratedFDeriv ℝ n F) := by
        funext x
        exact iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := F) (n := n) |> fun h => congrFun h x
      rw [heq]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => PlaneCoord) ℝ
        ).symm.contDiff.comp_contDiffOn hfd
  -- Classical derivative `chartWordDeriv (chartDirectionWord ab) F` agrees with `G ab` a.e. on `U`!
  have hcl_weak : ∀ (n : ℕ) (m : Fin n → PlaneCoord), n ≤ l →
      chartWeakDerivWord U (List.ofFn m) F (fun x => iteratedFDeriv ℝ n F x m) := by
    intro n
    induction n with
    | zero =>
      intro m _
      simp only [List.ofFn_zero, iteratedFDeriv_zero_apply]
      exact EventuallyEq.rfl
    | succ n ih =>
      intro m hn
      rw [List.ofFn_succ]
      refine ⟨fun x => iteratedFDeriv ℝ n F x (fun i => m i.succ), ih (fun i => m i.succ) (by omega), ?_⟩
      -- Classical derivative of `C¹` function is its weak derivative on `U`!
      have hiter1 : ContDiffOn ℝ (1 : ℕ) (iteratedFDeriv ℝ n F) U :=
        (hiter_cd n (by omega)).of_le (by exact_mod_cast (by omega : 1 ≤ l - n))
      have hg_cont : ContDiffOn ℝ (1 : ℕ) (fun x => iteratedFDeriv ℝ n F x (fun i => m i.succ)) U :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => PlaneCoord) ℝ (fun i => m i.succ)
          ).contDiff.comp_contDiffOn hiter1
      have hfd : ∀ x ∈ U, fderiv ℝ (fun y => iteratedFDeriv ℝ n F y (fun i => m i.succ)) x (m 0) =
          iteratedFDeriv ℝ (n + 1) F x m := by
        intro x hx
        have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ n F) x :=
          (hiter1.differentiableOn le_rfl x hx).differentiableAt (hU.mem_nhds hx)
        rw [iteratedFDeriv_succ_apply_left, fderiv_continuousMultilinear_apply_const_apply hdiff]
        rfl
      have hcw := extClassical_weak (v := m 0) hU hg_cont
      refine deriv_congr hcw EventuallyEq.rfl ?_
      filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
      exact hfd x hx
  have hab_k : ab ∈ chartMultiIndices k := by
    have hlk : l ≤ k := by
      unfold ChartSobolevPointwiseCondition at hkl
      have : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [this] at hkl
      by_contra hlt; push_neg at hlt
      have hle : (k : ℝ) - (l : ℝ) ≤ 0 := by
        have : (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast hlt.le
        linarith
      nlinarith
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  -- Express `chartDirectionWord ab` as `List.ofFn m` with `‖m i‖ = 1`
  let n : ℕ := ab.1 + ab.2
  let m : Fin n → PlaneCoord := fun i => if i.val < ab.1 then planeDir 0 else planeDir 1
  have hword : chartDirectionWord ab = List.ofFn m := by
    apply List.ext_getElem
    · simp [chartDirectionWord, n]
    · intro i hi1 hi2
      simp only [chartDirectionWord, List.getElem_append, List.length_replicate,
        List.getElem_replicate, List.getElem_ofFn, m]
      split_ifs <;> rfl
  have hae_deriv : G ab =ᵐ[volume.restrict U] fun x => iteratedFDeriv ℝ n F x m := by
    have h1 := (hF_jet ab hab_k).1
    unfold chartWeakDerivMulti at h1
    rw [hword] at h1
    exact weakWordUnique_ae U hU (List.ofFn m) F F (G ab) _ EventuallyEq.rfl h1 (hcl_weak n m hab)
  have hVU_sub : V ⊆ U := subset_closure.trans hVU.2
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hVU_sub hae_deriv,
    ae_restrict_mem hV.measurableSet] with y hy hyV
  rw [hy]
  have hbound := (hint F ⟨G, hF_jet⟩ hFc y (subset_closure hyV)).2 n hab
  rw [hN_eq] at hbound
  have hnorm_m : ∏ i : Fin n, ‖m i‖ = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [m]
    split_ifs <;> simp [planeDir, EuclideanSpace.norm_single]
  have hle := (iteratedFDeriv ℝ n F y).le_opNorm m
  rw [hnorm_m, mul_one, Real.norm_eq_abs] at hle
  exact hle.trans hbound

/-- For `leibnizAllocations 2 a b`, every allocation `ω` has `ω 0 + ω 1 = (a, b)`, and
`(fun _ => ...)` with `ω 0 = (0, 0)` occurs with multiplicity `1`! -/
theorem multiLeibnizJet_two_split (G₀ G₁ : ℕ × ℕ → PlaneCoord → ℝ) (α : ℕ × ℕ) (y : PlaneCoord) :
    multiLeibnizJet 2 ![G₀, G₁] α y =
      G₀ (0, 0) y * G₁ α y +
      (((leibnizAllocations 2 α.1 α.2).filter (fun ω => ω 0 ≠ (0, 0))).map
        (fun ω => G₀ (ω 0) y * G₁ (ω 1) y)).sum := by
  have hsum : ∀ a b ω, ω ∈ leibnizAllocations 2 a b → ω 0 = (0, 0) →
      ω = fun i : Fin 2 => if i = 0 then (0, 0) else (a, b) := by
    intro a b ω hω h0
    have hf := (allocationFacts 2 a b).2 ω hω
    simp only [Fin.sum_univ_two, h0, zero_add] at hf
    funext i; fin_cases i
    · exact h0
    · exact Prod.ext hf.1 hf.2
  have hcnt : ∀ a b : ℕ,
      ((leibnizAllocations 2 a b).filter (fun ω => decide (ω 0 = (0, 0)))).length = 1 := by
    intro a b
    have hstep : ∀ (d : Fin 2) (L : List (Fin 2 → ℕ × ℕ)),
        ((extendAllocations 2 d L).filter (fun ω => decide (ω 0 = (0, 0)))).length =
          (L.filter (fun ω => decide (ω 0 = (0, 0)))).length := by
      intro d L
      induction L with
      | nil => rfl
      | cons ω L ih =>
        simp only [extendAllocations, List.flatMap_cons, List.filter_append, List.length_append,
          List.ofFn_succ, Fin.val_zero, Fin.succ_zero_eq_one, List.ofFn_zero, List.filter_cons,
          List.filter_nil, List.length_nil, add_zero]
        have h0ne : decide ((bumpAllocation d 0 ω) 0 = (0, 0)) = false := by
          rw [decide_eq_false_iff_not]
          simp only [bumpAllocation, ↓reduceIte, ne_eq, Prod.mk.injEq]
          fin_cases d <;> simp
        have h1eq : (bumpAllocation d 1 ω) 0 = ω 0 := by
          simp [bumpAllocation]
        have htail : ((L.flatMap fun ω => [bumpAllocation d 0 ω, bumpAllocation d 1 ω]).filter
            (fun ω => decide (ω 0 = (0, 0)))).length =
            (L.filter (fun ω => decide (ω 0 = (0, 0)))).length := by
          simpa only [extendAllocations, List.ofFn_succ, Fin.val_zero, Fin.succ_zero_eq_one,
            List.ofFn_zero] using ih
        rw [h0ne, h1eq, htail]
        cases decide (ω 0 = (0, 0)) <;>
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil, zero_add, add_comm]
    induction a with
    | zero =>
      induction b with
      | zero => rfl
      | succ b ihb => exact (hstep 1 _).trans ihb
    | succ a iha => exact (hstep 0 _).trans iha
  -- Split `leibnizAllocations 2 α.1 α.2` into `ω 0 = (0, 0)` and `ω 0 ≠ (0, 0)`
  have hsplit : ∀ (L : List (Fin 2 → ℕ × ℕ)) (f : (Fin 2 → ℕ × ℕ) → ℝ),
      (L.map f).sum = ((L.filter (fun ω => decide (ω 0 = (0, 0)))).map f).sum +
        ((L.filter (fun ω => decide (ω 0 ≠ (0, 0)))).map f).sum := by
    intro L f
    induction L with
    | nil => simp
    | cons ω L ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      by_cases h : ω 0 = (0, 0)
      · have h1 : decide (ω 0 = (0, 0)) = true := decide_eq_true h
        have h2 : decide (ω 0 ≠ (0, 0)) = false := decide_eq_false (not_not.mpr h)
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ih, add_assoc]
      · have h1 : decide (ω 0 = (0, 0)) = false := decide_eq_false h
        have h2 : decide (ω 0 ≠ (0, 0)) = true := decide_eq_true h
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ih]
        ring
  unfold multiLeibnizJet
  have hprod : ∀ ω : Fin 2 → ℕ × ℕ, (∏ i : Fin 2, ![G₀, G₁] i (ω i) y) = G₀ (ω 0) y * G₁ (ω 1) y :=
    fun ω => by simp [Fin.prod_univ_two]
  simp_rw [hprod]
  rw [hsplit]
  congr 1
  -- The filtered list `ω 0 = (0, 0)` has length 1 and every element equals `![(0, 0), α]`!
  let L0 := (leibnizAllocations 2 α.1 α.2).filter (fun ω => decide (ω 0 = (0, 0)))
  have hlen : L0.length = 1 := hcnt α.1 α.2
  rcases List.length_eq_one.mp hlen with ⟨ω₀, hω₀⟩
  have hmem : ω₀ ∈ L0 := by rw [hω₀]; simp
  have hmem' := List.mem_filter.mp hmem
  have heq := hsum α.1 α.2 ω₀ hmem'.1 (of_decide_eq_true hmem'.2)
  change (L0.map _).sum = _
  rw [hω₀, heq]
  simp

/-- Helper: `L∞`-bounded times `L² → 0` tends to `0` in `L²`. -/
theorem eLpNorm_mul_tendsto_zero_of_bdd_left {X : Type*} [TopologicalSpace X] {s₀ : X}
    {V : Set PlaneCoord} {a b : X → PlaneCoord → ℝ}
    (ha_meas : ∀ s, AEStronglyMeasurable (a s) (volume.restrict V))
    (hb_mem : ∀ s, Memℒp (b s) 2 (volume.restrict V))
    (ha_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ s in 𝓝 s₀, ∀ᵐ y ∂(volume.restrict V), |a s y| ≤ M)
    (hb_tend : Tendsto (fun s => (eLpNorm (b s) 2 (volume.restrict V)).toReal) (𝓝 s₀) (𝓝 0)) :
    Tendsto (fun s => (eLpNorm (fun y => a s y * b s y) 2 (volume.restrict V)).toReal) (𝓝 s₀) (𝓝 0) := by
  obtain ⟨M, hM0, hMa⟩ := ha_bdd
  refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
    (by simpa using (tendsto_const_nhds (x := M)).mul hb_tend)
  filter_upwards [hMa] with s hs
  have hle : eLpNorm (fun y => a s y * b s y) 2 (volume.restrict V) ≤
      ENNReal.ofReal M * eLpNorm (b s) 2 (volume.restrict V) := by
    have h1 : eLpNorm (fun y => a s y * b s y) 2 (volume.restrict V) ≤
        eLpNorm (fun y => M * ‖b s y‖) 2 (volume.restrict V) := by
      refine eLpNorm_mono_ae ?_
      filter_upwards [hs] with y hy
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hM0 (abs_nonneg _))]
      exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
    have hsm := eLpNorm_const_smul M (fun y => ‖b s y‖) (p := 2) (μ := volume.restrict V)
    simpa only [smul_eq_mul, Real.enorm_eq_ofReal hM0, eLpNorm_norm] using h1.trans hsm.le
  have htoR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hb_mem s).eLpNorm_lt_top.ne) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0] at htoR

/-- Helper: `L²`-bounded times `L∞ → 0` tends to `0` in `L²`. -/
theorem eLpNorm_mul_tendsto_zero_of_bdd_right {X : Type*} [TopologicalSpace X] {s₀ : X}
    {V : Set PlaneCoord} {a b : X → PlaneCoord → ℝ}
    (ha_mem : ∀ s, Memℒp (a s) 2 (volume.restrict V))
    (hb_meas : ∀ s, AEStronglyMeasurable (b s) (volume.restrict V))
    (ha_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ s in 𝓝 s₀, (eLpNorm (a s) 2 (volume.restrict V)).toReal ≤ M)
    (hb_tend : ∀ ε > 0, ∀ᶠ s in 𝓝 s₀, ∀ᵐ y ∂(volume.restrict V), |b s y| ≤ ε) :
    Tendsto (fun s => (eLpNorm (fun y => a s y * b s y) 2 (volume.restrict V)).toReal) (𝓝 s₀) (𝓝 0) := by
  obtain ⟨M, hM0, hMa⟩ := ha_bdd
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / (M + 1) with hδdef
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [hMa, hb_tend δ hδ] with s hMs hδs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  have hle : eLpNorm (fun y => a s y * b s y) 2 (volume.restrict V) ≤
      ENNReal.ofReal δ * eLpNorm (a s) 2 (volume.restrict V) := by
    have h1 : eLpNorm (fun y => a s y * b s y) 2 (volume.restrict V) ≤
        eLpNorm (fun y => δ * ‖a s y‖) 2 (volume.restrict V) := by
      refine eLpNorm_mono_ae ?_
      filter_upwards [hδs] with y hy
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hδ.le (abs_nonneg _)), mul_comm]
      exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
    have hsm := eLpNorm_const_smul δ (fun y => ‖a s y‖) (p := 2) (μ := volume.restrict V)
    simpa only [smul_eq_mul, Real.enorm_eq_ofReal hδ.le, eLpNorm_norm] using h1.trans hsm.le
  have htoR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ha_mem s).eLpNorm_lt_top.ne) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le] at htoR
  calc (eLpNorm (fun y => a s y * b s y) 2 (volume.restrict V)).toReal
      ≤ δ * (eLpNorm (a s) 2 (volume.restrict V)).toReal := htoR
    _ ≤ δ * M := mul_le_mul_of_nonneg_left hMs hδ.le
    _ < δ * (M + 1) := mul_lt_mul_of_pos_left (by linarith) hδ
    _ = ε := by rw [hδdef]; field_simp [show (M + 1 : ℝ) ≠ 0 by positivity]

/-- Helper: `AllocatedHolder` for two factors `f ∈ W^{m,2}(U)` (`m ≥ 4`) and `g ∈ W^{m,2}(U)`
for any multi-index `α` with `|α| ≤ m - 1`, using `L∞ × L²` or `L² × L∞` depending on `|ω 0|`. -/
theorem allocatedHolder_two {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : IsChartRelCompact V U) (m : ℕ) (hm : 4 ≤ m)
    (f g : PlaneCoord → ℝ) (F G : ℕ × ℕ → PlaneCoord → ℝ)
    (hF : HasChartWeakJet U m 2 f F) (hG : HasChartWeakJet U m 2 g G)
    (α : ℕ × ℕ) (hα : α.1 + α.2 ≤ m - 1) :
    AllocatedHolder V 2 2 ![F, G] α
      (fun ω => if (ω 0).1 + (ω 0).2 ≤ m - 2 then ![(⊤ : ℝ≥0∞), (2 : ℝ≥0∞)] else ![(2 : ℝ≥0∞), (⊤ : ℝ≥0∞)]) := by
  have hsub : V ⊆ U := subset_closure.trans hVU.2
  have hcond : ChartSobolevPointwiseCondition m (m - 2) 2 := by
    unfold ChartSobolevPointwiseCondition
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
    have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
    have hsub' : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hsub']; linarith
  obtain ⟨C, hC, hbd⟩ := exists_ae_deriv_bound hU hV hVU m (m - 2) hcond
  have hmem_m : ∀ ab : ℕ × ℕ, ab.1 + ab.2 ≤ m → ab ∈ chartMultiIndices m := by
    intro ab hab
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  intro ω h1 h2
  have hsum : (ω 0).1 + (ω 1).1 ≤ α.1 ∧ (ω 0).2 + (ω 1).2 ≤ α.2 := by
    simpa [Fin.sum_univ_two] using And.intro h1 h2
  by_cases hcase : (ω 0).1 + (ω 0).2 ≤ m - 2
  · simp only [hcase, ↓reduceIte]
    refine ⟨fun i => by fin_cases i <;> simp, ?_, fun i => ?_⟩
    · simp [Fin.sum_univ_two]
    · fin_cases i
      · -- `F (ω 0) ∈ L∞(V)`
        have hL2 := (hF (ω 0) (hmem_m _ (by omega))).2.mono_measure (Measure.restrict_mono hsub le_rfl)
        exact memℒp_top_of_bound hL2.aestronglyMeasurable (C * chartSobolevNorm U m 2 f)
          (by filter_upwards [hbd f F hF (ω 0) hcase] with y hy; rwa [Real.norm_eq_abs])
      · -- `G (ω 1) ∈ L²(V)`
        exact (hG (ω 1) (hmem_m _ (by omega))).2.mono_measure (Measure.restrict_mono hsub le_rfl)
  · simp only [hcase, ↓reduceIte]
    have h1_le : (ω 1).1 + (ω 1).2 ≤ m - 2 := by omega
    refine ⟨fun i => by fin_cases i <;> simp, ?_, fun i => ?_⟩
    · simp [Fin.sum_univ_two]
    · fin_cases i
      · -- `F (ω 0) ∈ L²(V)`
        exact (hF (ω 0) (hmem_m _ (by omega))).2.mono_measure (Measure.restrict_mono hsub le_rfl)
      · -- `G (ω 1) ∈ L∞(V)`
        have hL2 := (hG (ω 1) (hmem_m _ (by omega))).2.mono_measure (Measure.restrict_mono hsub le_rfl)
        exact memℒp_top_of_bound hL2.aestronglyMeasurable (C * chartSobolevNorm U m 2 g)
          (by filter_upwards [hbd g G hG (ω 1) h1_le] with y hy; rwa [Real.norm_eq_abs])

/-- Helper: `L²` convergence to `0` of a finite `List` sum of functions. -/
private theorem eLpNorm_list_sum_tendsto_zero {X ι : Type*} [TopologicalSpace X] {s₀ : X}
    {V : Set PlaneCoord} (L : List ι) (f : ι → X → PlaneCoord → ℝ)
    (hf_mem : ∀ x ∈ L, ∀ s, Memℒp (f x s) 2 (volume.restrict V))
    (hf_tend : ∀ x ∈ L, Tendsto (fun s => (eLpNorm (f x s) 2 (volume.restrict V)).toReal) (𝓝 s₀) (𝓝 0)) :
    Tendsto (fun s => (eLpNorm (fun y => (L.map (fun x => f x s y)).sum) 2
      (volume.restrict V)).toReal) (𝓝 s₀) (𝓝 0) := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    have h0 : (eLpNorm (fun _ : PlaneCoord => (0 : ℝ)) 2 (volume.restrict V)).toReal = 0 := by simp
    simp only [h0]
    exact tendsto_const_nhds
  | cons a L ih =>
    have ha_mem := hf_mem a (List.mem_cons_self a L)
    have ha_tend := hf_tend a (List.mem_cons_self a L)
    have hL_mem : ∀ x ∈ L, ∀ s, Memℒp (f x s) 2 (volume.restrict V) :=
      fun x hx => hf_mem x (List.mem_cons_of_mem a hx)
    have hL_sum_mem : ∀ s, Memℒp (fun y => (L.map (fun x => f x s y)).sum) 2 (volume.restrict V) := by
      intro s
      have hgen : ∀ (M : List ι), (∀ x ∈ M, Memℒp (f x s) 2 (volume.restrict V)) →
          Memℒp (fun y => (M.map (fun x => f x s y)).sum) 2 (volume.restrict V) := by
        intro M
        induction M with
        | nil => intro _; simp [Memℒp.zero]
        | cons b M' ih' =>
          intro hM
          simp only [List.map_cons, List.sum_cons]
          exact (hM b (List.mem_cons_self b M')).add
            (ih' fun x hx => hM x (List.mem_cons_of_mem b hx))
      exact hgen L fun x hx => hL_mem x hx s
    have hih := ih hL_mem (fun x hx => hf_tend x (List.mem_cons_of_mem a hx))
    refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun s => ?_) (by simpa using ha_tend.add hih)
    simp only [List.map_cons, List.sum_cons]
    have htri := eLpNorm_add_le (ha_mem s).aestronglyMeasurable
      (hL_sum_mem s).aestronglyMeasurable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have htoR := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨(ha_mem s).eLpNorm_lt_top.ne, (hL_sum_mem s).eLpNorm_lt_top.ne⟩) htri
    rwa [ENNReal.toReal_add (ha_mem s).eLpNorm_lt_top.ne (hL_sum_mem s).eLpNorm_lt_top.ne] at htoR

/-- Helper: `L²` convergence to `0` of a `Finset` sum of functions. -/
private theorem eLpNorm_finset_sum_tendsto_zero {X ι : Type*} [TopologicalSpace X] {s₀ : X}
    {V : Set PlaneCoord} (S : Finset ι) (f : ι → X → PlaneCoord → ℝ)
    (hf_mem : ∀ x ∈ S, ∀ s, Memℒp (f x s) 2 (volume.restrict V))
    (hf_tend : ∀ x ∈ S, Tendsto (fun s => (eLpNorm (f x s) 2 (volume.restrict V)).toReal) (𝓝 s₀) (𝓝 0)) :
    Tendsto (fun s => (eLpNorm (fun y => ∑ x ∈ S, f x s y) 2
      (volume.restrict V)).toReal) (𝓝 s₀) (𝓝 0) := by
  have heLp_sum : ∀ s, eLpNorm (fun y => ∑ x ∈ S, f x s y) 2 (volume.restrict V) ≤
      ∑ x ∈ S, eLpNorm (f x s) 2 (volume.restrict V) := by
    intro s
    have hgen : ∀ (T : Finset ι), (∀ x ∈ T, AEStronglyMeasurable (f x s) (volume.restrict V)) →
        eLpNorm (fun y => ∑ x ∈ T, f x s y) 2 (volume.restrict V) ≤
          ∑ x ∈ T, eLpNorm (f x s) 2 (volume.restrict V) := by
      intro T
      classical
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | @insert a T ha ih =>
        intro hT
        simp only [Finset.sum_insert ha]
        have hT_meas : AEStronglyMeasurable (fun y => ∑ x ∈ T, f x s y) (volume.restrict V) :=
          Finset.aestronglyMeasurable_sum T fun x hx => hT x (Finset.mem_insert_of_mem hx)
        exact (eLpNorm_add_le (hT a (Finset.mem_insert_self a T)) hT_meas (by norm_num)).trans
          (add_le_add_left (ih fun x hx => hT x (Finset.mem_insert_of_mem hx)) _)
    exact hgen S fun x hx => (hf_mem x hx s).aestronglyMeasurable
  refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun s => ?_)
    (by simpa using tendsto_finset_sum S fun x hx => hf_tend x hx)
  have h1 := heLp_sum s
  have htop : (∑ x ∈ S, eLpNorm (f x s) 2 (volume.restrict V)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun x hx => (hf_mem x hx s).eLpNorm_lt_top.ne
  have htoR := ENNReal.toReal_mono htop h1
  rwa [ENNReal.toReal_sum fun x hx => (hf_mem x hx s).eLpNorm_lt_top.ne] at htoR

/-- Helper: a single Leibniz product term `G_coeff s (ω 0) * Gw s (ω 1 + (δ, 0))` converges to `0`
in `L²(ball y₀ r')` when `G_coeff s` is bounded in `W^{m,2}(ball y₀ R₀)` and `w s → 0` in
`W^{n,2}(ball y₀ rn)` with `|ω 0| + |ω 1| ≤ n ≤ m - 1`, `4 ≤ m`, and `δ = 0` or (`δ = 1 ∧ ω 0 ≠ 0`). -/
private theorem leibniz_term_tendsto_zero {X : Type*} [TopologicalSpace X] {s₀ : X}
    {y₀ : PlaneCoord} {R₀ rn r' : ℝ} (hR₀ : 0 < R₀) (hrn : 0 < rn) (hr' : 0 < r')
    (hr'_lt_rn : r' < rn) (hrn_lt_R₀ : rn < R₀)
    {m n : ℕ} (hm : 4 ≤ m) (hnm : n ≤ m - 1)
    (c w : X → PlaneCoord → ℝ)
    (Gc Gw : X → ℕ × ℕ → PlaneCoord → ℝ)
    (hGc : ∀ s, HasChartWeakJet (ball y₀ R₀) m 2 (c s) (Gc s))
    (hGw : ∀ s, HasChartWeakJet (ball y₀ R₀) (m + 1) 2 (w s) (Gw s))
    (hc_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ s in 𝓝 s₀, chartSobolevNorm (ball y₀ R₀) m 2 (c s) ≤ M)
    (hw_tend : Tendsto (fun s => chartSobolevNorm (ball y₀ rn) n 2 (w s)) (𝓝 s₀) (𝓝 0))
    (ω₀ ω₁ : ℕ × ℕ) (δ : ℕ) (hδ : δ = 0 ∨ (δ = 1 ∧ ω₀ ≠ (0, 0)))
    (hsum : ω₀.1 + ω₀.2 + (ω₁.1 + ω₁.2) ≤ n) :
    Tendsto (fun s => (eLpNorm (fun y => Gc s ω₀ y * Gw s (ω₁.1 + δ, ω₁.2) y) 2
      (volume.restrict (ball y₀ r'))).toReal) (𝓝 s₀) (𝓝 0) := by
  have hr'_R₀ : ball y₀ r' ⊆ ball y₀ R₀ := ball_subset_ball (by linarith)
  have hr'_rn : ball y₀ r' ⊆ ball y₀ rn := ball_subset_ball hr'_lt_rn.le
  have hrn_R₀ : ball y₀ rn ⊆ ball y₀ R₀ := ball_subset_ball hrn_lt_R₀.le
  have hrel_r'R₀ : IsChartRelCompact (ball y₀ r') (ball y₀ R₀) := by
    rw [IsChartRelCompact, closure_ball y₀ hr'.ne']
    exact ⟨isCompact_closedBall _ _, closedBall_subset_ball (by linarith)⟩
  have hrel_r'rn : IsChartRelCompact (ball y₀ r') (ball y₀ rn) := by
    rw [IsChartRelCompact, closure_ball y₀ hr'.ne']
    exact ⟨isCompact_closedBall _ _, closedBall_subset_ball hr'_lt_rn⟩
  have hmem_m : ∀ ab : ℕ × ℕ, ab.1 + ab.2 ≤ m → ab ∈ chartMultiIndices m := fun ab hab => by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have hmem_m1 : ∀ ab : ℕ × ℕ, ab.1 + ab.2 ≤ m + 1 → ab ∈ chartMultiIndices (m + 1) := fun ab hab => by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have hmem_n : ∀ ab : ℕ × ℕ, ab.1 + ab.2 ≤ n → ab ∈ chartMultiIndices n := fun ab hab => by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have hGw_rn : ∀ s, HasChartWeakJet (ball y₀ rn) n 2 (w s) (Gw s) := fun s ab hab =>
    have hle : ab.1 + ab.2 ≤ n := (Finset.mem_filter.mp hab).2
    ⟨weakWord_mono hrn_R₀ _ _ _ (hGw s ab (hmem_m1 ab (by omega))).1,
      (hGw s ab (hmem_m1 ab (by omega))).2.mono_measure (Measure.restrict_mono hrn_R₀ le_rfl)⟩
  have hδ_le : δ ≤ 1 := by rcases hδ with rfl | ⟨rfl, _⟩ <;> omega
  have hω₁δ_le : ω₁.1 + δ + ω₁.2 ≤ n := by
    rcases hδ with rfl | ⟨rfl, hne⟩
    · omega
    · have hω₀_pos : 1 ≤ ω₀.1 + ω₀.2 := by
        by_contra h0; apply hne; exact Prod.ext (by omega) (by omega)
      omega
  obtain ⟨M, hM0, hMc⟩ := hc_bdd
  by_cases hcase : ω₀.1 + ω₀.2 ≤ m - 2
  · -- Case A: `Gc s ω₀` bounded in `L∞(ball y₀ r')` via `W^{m,2} ↪ C^{m-2}`, `Gw s` tends to `0` in `L²`!
    have hcond_m : ChartSobolevPointwiseCondition m (m - 2) 2 := by
      unfold ChartSobolevPointwiseCondition
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
      have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
      have hsub' : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [hsub']; linarith
    obtain ⟨Cm, hCm, hbd_m⟩ := exists_ae_deriv_bound isOpen_ball isOpen_ball hrel_r'R₀ m (m - 2) hcond_m
    refine eLpNorm_mul_tendsto_zero_of_bdd_left
      (fun s => ((hGc s ω₀ (hmem_m ω₀ (by omega))).2.mono_measure
        (Measure.restrict_mono hr'_R₀ le_rfl)).aestronglyMeasurable)
      (fun s => (hGw s (ω₁.1 + δ, ω₁.2) (hmem_m1 _ (by omega))).2.mono_measure
        (Measure.restrict_mono hr'_R₀ le_rfl))
      ⟨Cm * M, mul_nonneg hCm.le hM0, ?_⟩ ?_
    · filter_upwards [hMc] with s hs
      filter_upwards [hbd_m (c s) (Gc s) (hGc s) ω₀ hcase] with y hy
      exact hy.trans (mul_le_mul_of_nonneg_left hs hCm.le)
    · refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun s => ?_) hw_tend
      have hmono := ENNReal.toReal_mono
        ((hGw_rn s (ω₁.1 + δ, ω₁.2) (hmem_n _ hω₁δ_le)).2.eLpNorm_lt_top.ne)
        (eLpNorm_mono_measure (Gw s (ω₁.1 + δ, ω₁.2)) (Measure.restrict_mono hr'_rn le_rfl))
      exact hmono.trans (eLpNorm_le_chartSobolevNorm isOpen_ball (hGw_rn s) (hmem_n _ hω₁δ_le))
  · -- Case B: `|ω₀| = m - 1 = n ≥ 3`, `ω₁ = (0, 0)`; `Gc s ω₀` bounded in `L²`, `Gw s (δ, 0) → 0` in `L∞`!
    have hn_ge3 : 3 ≤ n := by omega
    have hω₁_0 : ω₁.1 + δ + ω₁.2 ≤ 1 := by omega
    have hcond_n1 : ChartSobolevPointwiseCondition n 1 2 := by
      unfold ChartSobolevPointwiseCondition
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
      have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn_ge3
      norm_num; linarith
    obtain ⟨Cn, hCn, hbd_n⟩ := exists_ae_deriv_bound isOpen_ball isOpen_ball hrel_r'rn n 1 hcond_n1
    refine eLpNorm_mul_tendsto_zero_of_bdd_right
      (fun s => (hGc s ω₀ (hmem_m ω₀ (by omega))).2.mono_measure
        (Measure.restrict_mono hr'_R₀ le_rfl))
      (fun s => ((hGw s (ω₁.1 + δ, ω₁.2) (hmem_m1 _ (by omega))).2.mono_measure
        (Measure.restrict_mono hr'_R₀ le_rfl)).aestronglyMeasurable)
      ⟨M, hM0, ?_⟩ ?_
    · filter_upwards [hMc] with s hs
      have hmono := ENNReal.toReal_mono
        ((hGc s ω₀ (hmem_m ω₀ (by omega))).2.eLpNorm_lt_top.ne)
        (eLpNorm_mono_measure (Gc s ω₀) (Measure.restrict_mono hr'_R₀ le_rfl))
      exact (hmono.trans (eLpNorm_le_chartSobolevNorm isOpen_ball (hGc s) (hmem_m ω₀ (by omega)))).trans hs
    · intro ε hε
      filter_upwards [hw_tend.eventually (Iio_mem_nhds (div_pos hε hCn))] with s hs
      filter_upwards [hbd_n (w s) (Gw s) (hGw_rn s) (ω₁.1 + δ, ω₁.2) hω₁_0] with y hy
      have hlt : Cn * chartSobolevNorm (ball y₀ rn) n 2 (w s) < ε := by
        calc Cn * chartSobolevNorm (ball y₀ rn) n 2 (w s)
            < Cn * (ε / Cn) := mul_lt_mul_of_pos_left hs hCn
          _ = ε := mul_div_cancel₀ ε hCn.ne'
      linarith

/-- Single inductive order step of `nonlinear_elliptic_bootstrap`: given `W^{n,2}` convergence
on `ball y₀ rn` (`n < m`), prove `L²` convergence of all `(α + e_0)` and `(α + e_1)` derivatives
for `|α| = n` on `ball y₀ (r' / 2)` where `r' = rn / 2`. -/
private theorem bootstrap_order_step {d m n : ℕ} (hm : 4 ≤ m) (hn : n ≤ m - 1)
    {X : Type*} [TopologicalSpace X] {s₀ : X}
    {y₀ : PlaneCoord} {R₀ rn r' ε₀ : ℝ}
    (hR₀ : 0 < R₀) (hrn : 0 < rn) (hr' : 0 < r') (hr'rn : r' < rn) (hrnR₀ : rn < R₀)
    (A B₁ B₂ w : X → PlaneCoord → Matrix (Fin d) (Fin d) ℝ)
    (GA GB₁ GB₂ Gw : X → Fin d → Fin d → ℕ × ℕ → PlaneCoord → ℝ)
    (hGA : ∀ s i j, HasChartWeakJet (ball y₀ R₀) m 2 (fun y => A s y i j) (GA s i j))
    (hGB₁ : ∀ s i j, HasChartWeakJet (ball y₀ R₀) m 2 (fun y => B₁ s y i j) (GB₁ s i j))
    (hGB₂ : ∀ s i j, HasChartWeakJet (ball y₀ R₀) m 2 (fun y => B₂ s y i j) (GB₂ s i j))
    (hGw : ∀ s i j, HasChartWeakJet (ball y₀ R₀) (m + 1) 2 (fun y => w s y i j) (Gw s i j))
    (hPDE : ∀ s i j, ∀ᵐ y ∂(volume.restrict (ball y₀ R₀)),
      Gw s i j (0, 1) y + ∑ l : Fin d, A s y i l * Gw s l j (1, 0) y =
        (∑ l : Fin d, w s y i l * B₂ s y l j) - (∑ l : Fin d, B₁ s y i l * w s y l j) +
          (B₂ s y i j - B₁ s y i j))
    (MA MB₁ MB₂ : ℝ) (hMA0 : 0 ≤ MA) (hMB₁0 : 0 ≤ MB₁) (hMB₂0 : 0 ≤ MB₂)
    (hMA : ∀ᶠ s in 𝓝 s₀, ∀ i j, chartSobolevNorm (ball y₀ R₀) m 2 (fun y => A s y i j) ≤ MA)
    (hMB₁ : ∀ᶠ s in 𝓝 s₀, ∀ i j, chartSobolevNorm (ball y₀ R₀) m 2 (fun y => B₁ s y i j) ≤ MB₁)
    (hMB₂ : ∀ᶠ s in 𝓝 s₀, ∀ i j, chartSobolevNorm (ball y₀ R₀) m 2 (fun y => B₂ s y i j) ≤ MB₂)
    (hBdiff_tend : ∀ i j (ab : ℕ × ℕ), ab ∈ chartMultiIndices m →
      Tendsto (fun s => (eLpNorm (fun y => GB₂ s i j ab y - GB₁ s i j ab y) 2
        (volume.restrict (ball y₀ R₀))).toReal) (𝓝 s₀) (𝓝 0))
    (hA_r' : ∀ᶠ s in 𝓝 s₀, ∀ᵐ y ∂(volume.restrict (ball y₀ r')),
      ∀ i j', |A s y i j' - A s₀ y₀ i j'| ≤ ε₀)
    (hlin : ∀ (z₀ : PlaneCoord) (r : ℝ), 0 < r →
      ∀ (A' : X → PlaneCoord → Matrix (Fin d) (Fin d) ℝ),
      (∀ s i j, AEStronglyMeasurable (fun y => A' s y i j) (volume.restrict (ball z₀ r))) →
      (∀ᶠ s in 𝓝 s₀, ∀ᵐ y ∂(volume.restrict (ball z₀ r)), ∀ i j, |A' s y i j - A s₀ y₀ i j| ≤ ε₀) →
      ∀ (v dv0 dv1 : X → PlaneCoord → Fin d → ℝ),
      (∀ s, chartWeakDerivVec (ball z₀ r) (planeDir 0) (v s) (dv0 s)) →
      (∀ s, chartWeakDerivVec (ball z₀ r) (planeDir 1) (v s) (dv1 s)) →
      (∀ s i, Memℒp (fun y => v s y i) 2 (volume.restrict (ball z₀ r))) →
      (∀ s i, Memℒp (fun y => dv0 s y i) 2 (volume.restrict (ball z₀ r))) →
      (∀ s i, Memℒp (fun y => dv1 s y i) 2 (volume.restrict (ball z₀ r))) →
      (∀ i, Tendsto (fun s => (eLpNorm (fun y => v s y i) 2 (volume.restrict (ball z₀ r))).toReal) (𝓝 s₀) (𝓝 0)) →
      (∀ i, Tendsto (fun s => (eLpNorm (fun y => dv1 s y i + ((A' s y).mulVec (dv0 s y)) i) 2
        (volume.restrict (ball z₀ r))).toReal) (𝓝 s₀) (𝓝 0)) →
      ∀ i,
        Tendsto (fun s => (eLpNorm (fun y => dv0 s y i) 2 (volume.restrict (ball z₀ (r / 2)))).toReal) (𝓝 s₀) (𝓝 0) ∧
        Tendsto (fun s => (eLpNorm (fun y => dv1 s y i) 2 (volume.restrict (ball z₀ (r / 2)))).toReal) (𝓝 s₀) (𝓝 0))
    (hih : ∀ i j, Tendsto (fun s => chartSobolevNorm (ball y₀ rn) n 2 (fun y => w s y i j))
      (𝓝 s₀) (𝓝 0))
    (j : Fin d) (α : ℕ × ℕ) (hα : α.1 + α.2 = n) :
    ∀ i : Fin d,
      Tendsto (fun s => (eLpNorm (Gw s i j (α.1 + 1, α.2)) 2
        (volume.restrict (ball y₀ (r' / 2)))).toReal) (𝓝 s₀) (𝓝 0) ∧
      Tendsto (fun s => (eLpNorm (Gw s i j (α.1, α.2 + 1)) 2
        (volume.restrict (ball y₀ (r' / 2)))).toReal) (𝓝 s₀) (𝓝 0) := by
  have hr'_R₀ : ball y₀ r' ⊆ ball y₀ R₀ := ball_subset_ball (by linarith)
  have hr'_rn : ball y₀ r' ⊆ ball y₀ rn := ball_subset_ball hr'rn.le
  have hrn_R₀ : ball y₀ rn ⊆ ball y₀ R₀ := ball_subset_ball hrnR₀.le
  have hrel_r'R₀ : IsChartRelCompact (ball y₀ r') (ball y₀ R₀) := by
    rw [IsChartRelCompact, closure_ball y₀ hr'.ne']
    exact ⟨isCompact_closedBall _ _, closedBall_subset_ball (by linarith)⟩
  have hmem_m : ∀ ab : ℕ × ℕ, ab.1 + ab.2 ≤ m → ab ∈ chartMultiIndices m := fun ab hab => by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have hmem_m1 : ∀ ab : ℕ × ℕ, ab.1 + ab.2 ≤ m + 1 → ab ∈ chartMultiIndices (m + 1) := fun ab hab => by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have hmem_n : ∀ ab : ℕ × ℕ, ab.1 + ab.2 ≤ n → ab ∈ chartMultiIndices n := fun ab hab => by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have hGw_rn : ∀ s i j', HasChartWeakJet (ball y₀ rn) n 2 (fun y => w s y i j') (Gw s i j') :=
    fun s i j' ab hab =>
      have hle : ab.1 + ab.2 ≤ n := (Finset.mem_filter.mp hab).2
      ⟨weakWord_mono hrn_R₀ _ _ _ (hGw s i j' ab (hmem_m1 ab (by omega))).1,
        (hGw s i j' ab (hmem_m1 ab (by omega))).2.mono_measure (Measure.restrict_mono hrn_R₀ le_rfl)⟩
  have hGw_m : ∀ s i j', HasChartWeakJet (ball y₀ R₀) m 2 (fun y => w s y i j') (Gw s i j') :=
    fun s i j' ab hab =>
      have hle : ab.1 + ab.2 ≤ m := (Finset.mem_filter.mp hab).2
      hGw s i j' ab (hmem_m1 ab (by omega))
  have hAmeas : ∀ s i j', AEStronglyMeasurable (fun y => A s y i j') (volume.restrict (ball y₀ r')) := by
    intro s i j'
    have hmem := (hGA s i j' (0, 0) (hmem_m _ (by omega))).2.mono_measure
      (Measure.restrict_mono hr'_R₀ le_rfl)
    have hae := ae_restrict_of_ae_restrict_of_subset hr'_R₀ (hGA s i j' (0, 0) (hmem_m _ (by omega))).1
    exact (hmem.ae_eq (hae.mono fun _ h => h.symm)).aestronglyMeasurable
  -- Prove the residual `Gw s i j (α.1, α.2 + 1) + (A s · * Gw s · j (α.1 + 1, α.2)) i → 0` in `L²(ball y₀ r')`
  have hres_tend : ∀ i : Fin d,
      Tendsto (fun s => (eLpNorm (fun y => Gw s i j (α.1, α.2 + 1) y +
        ((A s y).mulVec (fun l => Gw s l j (α.1 + 1, α.2) y)) i) 2
        (volume.restrict (ball y₀ r'))).toReal) (𝓝 s₀) (𝓝 0) := by
    intro i
    let Lcomm : List (Fin 2 → ℕ × ℕ) :=
      (leibnizAllocations 2 α.1 α.2).filter (fun ω => ω 0 ≠ (0, 0))
    let Lall : List (Fin 2 → ℕ × ℕ) := leibnizAllocations 2 α.1 α.2
    have hres_ae : ∀ s, (fun y => Gw s i j (α.1, α.2 + 1) y +
          ((A s y).mulVec (fun l => Gw s l j (α.1 + 1, α.2) y)) i) =ᵐ[volume.restrict (ball y₀ r')]
        (fun y =>
          (∑ l : Fin d, (Lall.map (fun ω => GB₂ s l j (ω 0) y * Gw s i l (ω 1) y)).sum) +
          (∑ l : Fin d, -((Lall.map (fun ω => GB₁ s i l (ω 0) y * Gw s l j (ω 1) y)).sum)) +
          (GB₂ s i j α y - GB₁ s i j α y) +
          (∑ l : Fin d, -((Lcomm.map (fun ω => GA s i l (ω 0) y * Gw s l j ((ω 1).1 + 1, (ω 1).2) y)).sum))) := by
      intro s
      have hL0 : chartWeakDerivMulti (ball y₀ r') α (Gw s i j (0, 1)) (Gw s i j (α.1, α.2 + 1)) :=
        weakWord_mono hr'_R₀ _ _ _
          ((weakJet_shift isOpen_ball (hGw s i j)).2 α (hmem_m α (by omega))).1
      have hLA : ∀ l : Fin d, chartWeakDerivMulti (ball y₀ r') α
          (fun y => A s y i l * Gw s l j (1, 0) y)
          (multiLeibnizJet 2 ![GA s i l, fun ab => Gw s l j (ab.1 + 1, ab.2)] α) := by
        intro l
        have hsh := (weakJet_shift isOpen_ball (hGw s l j)).1
        have halloc := allocatedHolder_two isOpen_ball isOpen_ball hrel_r'R₀ m hm
          (fun y => A s y i l) (Gw s l j (1, 0)) (GA s i l)
          (fun ab => Gw s l j (ab.1 + 1, ab.2)) (hGA s i l) hsh α (by omega)
        have hleib := (chartWeakLeibnizMultiAllocated (ball y₀ R₀) (ball y₀ r') isOpen_ball
          isOpen_ball hrel_r'R₀ 2 (by norm_num) 2 expTwo (fun _ => m)
          ![fun y => A s y i l, Gw s l j (1, 0)]
          ![GA s i l, fun ab => Gw s l j (ab.1 + 1, ab.2)]
          (fun k => by fin_cases k; exact hGA s i l; exact hsh)
          α (fun _ => by dsimp only; omega) _ halloc).1
        have hprod : (fun y => ∏ k : Fin 2, ![fun y => A s y i l, Gw s l j (1, 0)] k y) =
            fun y => A s y i l * Gw s l j (1, 0) y := by
          funext y; simp [Fin.prod_univ_two]
        rwa [hprod] at hleib
      have hLHS : chartWeakDerivMulti (ball y₀ r') α
          (fun y => Gw s i j (0, 1) y + ∑ l : Fin d, A s y i l * Gw s l j (1, 0) y)
          (fun y => Gw s i j (α.1, α.2 + 1) y +
            ∑ l : Fin d, multiLeibnizJet 2 ![GA s i l, fun ab => Gw s l j (ab.1 + 1, ab.2)] α y) := by
        have hsum := chartWeakDerivMulti_finset_sum Finset.univ isOpen_ball α _ _
          fun l _ => hLA l
        simpa [Fin.sum_univ_two] using chartWeakDerivMulti_finset_sum (Finset.univ : Finset (Fin 2))
          isOpen_ball α
          ![Gw s i j (0, 1), fun y => ∑ l : Fin d, A s y i l * Gw s l j (1, 0) y]
          ![Gw s i j (α.1, α.2 + 1), fun y => ∑ l : Fin d,
            multiLeibnizJet 2 ![GA s i l, fun ab => Gw s l j (ab.1 + 1, ab.2)] α y]
          (fun k _ => by fin_cases k; exact hL0; exact hsum)
      have hRB₂ : ∀ l : Fin d, chartWeakDerivMulti (ball y₀ r') α
          (fun y => w s y i l * B₂ s y l j)
          (multiLeibnizJet 2 ![GB₂ s l j, Gw s i l] α) := by
        intro l
        have halloc := allocatedHolder_two isOpen_ball isOpen_ball hrel_r'R₀ m hm
          (fun y => B₂ s y l j) (fun y => w s y i l) (GB₂ s l j) (Gw s i l)
          (hGB₂ s l j) (hGw_m s i l) α (by omega)
        have hleib := (chartWeakLeibnizMultiAllocated (ball y₀ R₀) (ball y₀ r') isOpen_ball
          isOpen_ball hrel_r'R₀ 2 (by norm_num) 2 expTwo (fun _ => m)
          ![fun y => B₂ s y l j, fun y => w s y i l]
          ![GB₂ s l j, Gw s i l]
          (fun k => by fin_cases k; exact hGB₂ s l j; exact hGw_m s i l)
          α (fun _ => by dsimp only; omega) _ halloc).1
        have hprod : (fun y => ∏ k : Fin 2, ![fun y => B₂ s y l j, fun y => w s y i l] k y) =
            fun y => w s y i l * B₂ s y l j := by
          funext y; simp [Fin.prod_univ_two, mul_comm]
        rwa [hprod] at hleib
      have hRB₁ : ∀ l : Fin d, chartWeakDerivMulti (ball y₀ r') α
          (fun y => -(B₁ s y i l * w s y l j))
          (fun y => -(multiLeibnizJet 2 ![GB₁ s i l, Gw s l j] α y)) := by
        intro l
        have halloc := allocatedHolder_two isOpen_ball isOpen_ball hrel_r'R₀ m hm
          (fun y => B₁ s y i l) (fun y => w s y l j) (GB₁ s i l) (Gw s l j)
          (hGB₁ s i l) (hGw_m s l j) α (by omega)
        have hleib := (chartWeakLeibnizMultiAllocated (ball y₀ R₀) (ball y₀ r') isOpen_ball
          isOpen_ball hrel_r'R₀ 2 (by norm_num) 2 expTwo (fun _ => m)
          ![fun y => B₁ s y i l, fun y => w s y l j]
          ![GB₁ s i l, Gw s l j]
          (fun k => by fin_cases k; exact hGB₁ s i l; exact hGw_m s l j)
          α (fun _ => by dsimp only; omega) _ halloc).1
        have hprod : (fun y => ∏ k : Fin 2, ![fun y => B₁ s y i l, fun y => w s y l j] k y) =
            fun y => B₁ s y i l * w s y l j := by
          funext y; simp [Fin.prod_univ_two]
        rw [hprod] at hleib
        have hneg : ∀ (w : List PlaneCoord) (f g : PlaneCoord → ℝ),
            chartWeakDerivWord (ball y₀ r') w f g →
            chartWeakDerivWord (ball y₀ r') w (fun y => -f y) (fun y => -g y) := by
          intro w
          induction w with
          | nil => intro f g h; exact h.neg
          | cons v w ihw =>
            intro f g ⟨k', hk', hd⟩
            refine ⟨fun y => -k' y, ihw _ _ hk', hd.1.neg, hd.2.1.neg, fun φ hφ => ?_⟩
            simp only [neg_mul, integral_neg, hd.2.2 φ hφ]
        exact hneg _ _ _ hleib
      have hRdiff : chartWeakDerivMulti (ball y₀ r') α
          (fun y => B₂ s y i j - B₁ s y i j)
          (fun y => GB₂ s i j α y - GB₁ s i j α y) := by
        have hJ : HasChartWeakJet (ball y₀ R₀) m 2 (fun y => B₂ s y i j - B₁ s y i j)
            (fun cd y => GB₂ s i j cd y - GB₁ s i j cd y) := by
          simpa only [sub_eq_add_neg] using addJet (ball y₀ R₀) isOpen_ball m 2 expTwo
            (fun y => B₂ s y i j) (fun y => -B₁ s y i j) (GB₂ s i j) (fun cd y => -GB₁ s i j cd y)
            (hGB₂ s i j) (by simpa only [neg_one_mul] using
              (smulJet (ball y₀ R₀) m 2 (-1) (fun y => B₁ s y i j) (GB₁ s i j) (hGB₁ s i j)))
        exact weakWord_mono hr'_R₀ _ _ _ (hJ α (hmem_m α (by omega))).1
      have hRHS : chartWeakDerivMulti (ball y₀ r') α
          (fun y => (∑ l : Fin d, w s y i l * B₂ s y l j) -
            (∑ l : Fin d, B₁ s y i l * w s y l j) + (B₂ s y i j - B₁ s y i j))
          (fun y => (∑ l : Fin d, multiLeibnizJet 2 ![GB₂ s l j, Gw s i l] α y) +
            (∑ l : Fin d, -(multiLeibnizJet 2 ![GB₁ s i l, Gw s l j] α y)) +
            (GB₂ s i j α y - GB₁ s i j α y)) := by
        have h1 := chartWeakDerivMulti_finset_sum Finset.univ isOpen_ball α _ _ fun l _ => hRB₂ l
        have h2 := chartWeakDerivMulti_finset_sum Finset.univ isOpen_ball α _ _ fun l _ => hRB₁ l
        have hfun : (fun y => (∑ l : Fin d, w s y i l * B₂ s y l j) -
              (∑ l : Fin d, B₁ s y i l * w s y l j) + (B₂ s y i j - B₁ s y i j)) =
            fun y => ∑ k : Fin 3, ![fun y => ∑ l, w s y i l * B₂ s y l j,
              fun y => ∑ l, -(B₁ s y i l * w s y l j),
              fun y => B₂ s y i j - B₁ s y i j] k y := by
          funext y; simp [Fin.sum_univ_three, Finset.sum_neg_distrib, sub_eq_add_neg]
        rw [hfun]
        simpa [Fin.sum_univ_three] using chartWeakDerivMulti_finset_sum (Finset.univ : Finset (Fin 3))
          isOpen_ball α
          ![fun y => ∑ l, w s y i l * B₂ s y l j,
            fun y => ∑ l, -(B₁ s y i l * w s y l j),
            fun y => B₂ s y i j - B₁ s y i j]
          ![fun y => ∑ l, multiLeibnizJet 2 ![GB₂ s l j, Gw s i l] α y,
            fun y => ∑ l, -(multiLeibnizJet 2 ![GB₁ s i l, Gw s l j] α y),
            fun y => GB₂ s i j α y - GB₁ s i j α y]
          (fun k _ => by fin_cases k; exact h1; exact h2; exact hRdiff)
      have hae_eq := weakWordUnique_ae (ball y₀ r') isOpen_ball (chartDirectionWord α) _ _ _ _
        (ae_restrict_of_ae_restrict_of_subset hr'_R₀ (hPDE s i j)) hLHS hRHS
      have hGA0 : ∀ l : Fin d, (fun y => A s y i l) =ᵐ[volume.restrict (ball y₀ r')] GA s i l (0, 0) :=
        fun l => ae_restrict_of_ae_restrict_of_subset hr'_R₀ (hGA s i l (0, 0) (hmem_m _ (by omega))).1
      have hGA0_all : ∀ᵐ y ∂(volume.restrict (ball y₀ r')), ∀ l : Fin d, A s y i l = GA s i l (0, 0) y :=
        ae_all_iff.mpr hGA0
      filter_upwards [hae_eq, hGA0_all] with y hy hyA
      have hsplitA : ∀ l : Fin d,
          multiLeibnizJet 2 ![GA s i l, fun ab => Gw s l j (ab.1 + 1, ab.2)] α y =
            A s y i l * Gw s l j (α.1 + 1, α.2) y +
            (Lcomm.map (fun ω => GA s i l (ω 0) y * Gw s l j ((ω 1).1 + 1, (ω 1).2) y)).sum := by
        intro l
        rw [multiLeibnizJet_two_split, ← hyA l]
      have hml : ∀ (G₀ G₁ : ℕ × ℕ → PlaneCoord → ℝ),
          multiLeibnizJet 2 ![G₀, G₁] α y = (Lall.map (fun ω => G₀ (ω 0) y * G₁ (ω 1) y)).sum := by
        intro G₀ G₁
        simp [multiLeibnizJet, Lall, Fin.prod_univ_two]
      simp only [hsplitA, Finset.sum_add_distrib, hml, Finset.sum_neg_distrib] at hy
      simp only [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
      linarith
    have hcond_m : ChartSobolevPointwiseCondition m (m - 2) 2 := by
      unfold ChartSobolevPointwiseCondition
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
      have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
      have hsub' : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [hsub']; linarith
    obtain ⟨Cm', hCm', hbd_m'⟩ := exists_ae_deriv_bound isOpen_ball isOpen_ball hrel_r'R₀ m (m - 2) hcond_m
    have hmem_term : ∀ (c' : Fin d → X → PlaneCoord → ℝ) (Gc' : Fin d → X → ℕ × ℕ → PlaneCoord → ℝ)
        (hGc' : ∀ l s, HasChartWeakJet (ball y₀ R₀) m 2 (c' l s) (Gc' l s))
        (w' : Fin d → X → PlaneCoord → ℝ) (Gw' : Fin d → X → ℕ × ℕ → PlaneCoord → ℝ)
        (hGw' : ∀ l s, HasChartWeakJet (ball y₀ R₀) (m + 1) 2 (w' l s) (Gw' l s))
        (l : Fin d) (ω : Fin 2 → ℕ × ℕ) (hω : ω ∈ Lall) (δ : ℕ) (hδ : δ ≤ 1) (s : X),
        Memℒp (fun y => Gc' l s (ω 0) y * Gw' l s ((ω 1).1 + δ, (ω 1).2) y) 2
          (volume.restrict (ball y₀ r')) := by
      intro c' Gc' hGc' w' Gw' hGw' l ω hω δ hδ s
      have hfacts := (allocationFacts 2 α.1 α.2).2 ω hω
      simp only [Fin.sum_univ_two] at hfacts
      by_cases hcase : (ω 0).1 + (ω 0).2 ≤ m - 2
      · have h2 := (hGw' l s ((ω 1).1 + δ, (ω 1).2) (hmem_m1 _ (by omega))).2.mono_measure
          (Measure.restrict_mono hr'_R₀ le_rfl)
        have h1m := ((hGc' l s (ω 0) (hmem_m _ (by omega))).2.mono_measure
          (Measure.restrict_mono hr'_R₀ le_rfl)).aestronglyMeasurable
        exact memℒp_mul_of_ae_bound (mul_nonneg hCm'.le ENNReal.toReal_nonneg) h1m h2
          (hbd_m' _ _ (hGc' l s) (ω 0) hcase)
      · have h1 := (hGc' l s (ω 0) (hmem_m _ (by omega))).2.mono_measure
          (Measure.restrict_mono hr'_R₀ le_rfl)
        have h2m := ((hGw' l s ((ω 1).1 + δ, (ω 1).2) (hmem_m1 _ (by omega))).2.mono_measure
          (Measure.restrict_mono hr'_R₀ le_rfl)).aestronglyMeasurable
        have hGw_m' : HasChartWeakJet (ball y₀ R₀) m 2 (w' l s) (Gw' l s) := fun ab hab =>
          hGw' l s ab (hmem_m1 ab (by have := (Finset.mem_filter.mp hab).2; omega))
        have h2_le : (ω 1).1 + δ + (ω 1).2 ≤ m - 2 := by omega
        have hmul := memℒp_mul_of_ae_bound (mul_nonneg hCm'.le ENNReal.toReal_nonneg) h2m h1
          (hbd_m' _ _ hGw_m' ((ω 1).1 + δ, (ω 1).2) h2_le)
        simpa only [mul_comm] using hmul
    have hlist_mem : ∀ {L : List (Fin 2 → ℕ × ℕ)} (f : (Fin 2 → ℕ × ℕ) → PlaneCoord → ℝ),
        (∀ ω ∈ L, Memℒp (f ω) 2 (volume.restrict (ball y₀ r'))) →
        Memℒp (fun y => (L.map (fun ω => f ω y)).sum) 2 (volume.restrict (ball y₀ r')) := by
      intro L f hf
      induction L with
      | nil => simp [Memℒp.zero]
      | cons a L ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (hf a (List.mem_cons_self a L)).add (ih fun x hx => hf x (List.mem_cons_of_mem a hx))
    have hp1_mem : ∀ s, Memℒp (fun y => ∑ l : Fin d,
        (Lall.map (fun ω => GB₂ s l j (ω 0) y * Gw s i l (ω 1) y)).sum) 2
        (volume.restrict (ball y₀ r')) := fun s =>
      memℒp_finset_sum _ fun l _ => hlist_mem _ fun ω hω => by
        simpa using hmem_term (fun l s y => B₂ s y l j) (fun l s => GB₂ s l j)
          (fun l s => hGB₂ s l j) (fun l s y => w s y i l) (fun l s => Gw s i l)
          (fun l s => hGw s i l) l ω hω 0 (Nat.zero_le 1) s
    have hp1_tend : Tendsto (fun s => (eLpNorm (fun y => ∑ l : Fin d,
        (Lall.map (fun ω => GB₂ s l j (ω 0) y * Gw s i l (ω 1) y)).sum) 2
        (volume.restrict (ball y₀ r'))).toReal) (𝓝 s₀) (𝓝 0) :=
      eLpNorm_finset_sum_tendsto_zero Finset.univ _
        (fun l _ s => hlist_mem _ fun ω hω => by
          simpa using hmem_term (fun l s y => B₂ s y l j) (fun l s => GB₂ s l j)
            (fun l s => hGB₂ s l j) (fun l s y => w s y i l) (fun l s => Gw s i l)
            (fun l s => hGw s i l) l ω hω 0 (Nat.zero_le 1) s)
        (fun l _ => eLpNorm_list_sum_tendsto_zero Lall _
          (fun ω hω s => by
            simpa using hmem_term (fun l s y => B₂ s y l j) (fun l s => GB₂ s l j)
              (fun l s => hGB₂ s l j) (fun l s y => w s y i l) (fun l s => Gw s i l)
              (fun l s => hGw s i l) l ω hω 0 (Nat.zero_le 1) s)
          (fun ω hω => by
            have hfacts := (allocationFacts 2 α.1 α.2).2 ω hω
            simp only [Fin.sum_univ_two] at hfacts
            simpa using leibniz_term_tendsto_zero hR₀ hrn hr' hr'rn hrnR₀
              hm hn (fun s y => B₂ s y l j) (fun s y => w s y i l)
              (fun s => GB₂ s l j) (fun s => Gw s i l) (fun s => hGB₂ s l j) (fun s => hGw s i l)
              ⟨MB₂, hMB₂0, hMB₂.mono fun s hs => hs l j⟩ (hih i l) (ω 0) (ω 1) 0 (Or.inl rfl)
              (by omega)))
    have hp2_mem : ∀ s, Memℒp (fun y => ∑ l : Fin d,
        -((Lall.map (fun ω => GB₁ s i l (ω 0) y * Gw s l j (ω 1) y)).sum)) 2
        (volume.restrict (ball y₀ r')) := fun s =>
      memℒp_finset_sum _ fun l _ => (hlist_mem _ fun ω hω => by
        simpa using hmem_term (fun l s y => B₁ s y i l) (fun l s => GB₁ s i l)
          (fun l s => hGB₁ s i l) (fun l s y => w s y l j) (fun l s => Gw s l j)
          (fun l s => hGw s l j) l ω hω 0 (Nat.zero_le 1) s).neg
    have heLp_neg : ∀ (g : PlaneCoord → ℝ),
        eLpNorm (fun y => -g y) 2 (volume.restrict (ball y₀ r')) =
          eLpNorm g 2 (volume.restrict (ball y₀ r')) := fun g =>
      eLpNorm_neg g 2 (volume.restrict (ball y₀ r'))
    have hp2_tend : Tendsto (fun s => (eLpNorm (fun y => ∑ l : Fin d,
        -((Lall.map (fun ω => GB₁ s i l (ω 0) y * Gw s l j (ω 1) y)).sum)) 2
        (volume.restrict (ball y₀ r'))).toReal) (𝓝 s₀) (𝓝 0) :=
      eLpNorm_finset_sum_tendsto_zero Finset.univ _
        (fun l _ s => (hlist_mem _ fun ω hω => by
          simpa using hmem_term (fun l s y => B₁ s y i l) (fun l s => GB₁ s i l)
            (fun l s => hGB₁ s i l) (fun l s y => w s y l j) (fun l s => Gw s l j)
            (fun l s => hGw s l j) l ω hω 0 (Nat.zero_le 1) s).neg)
        (fun l _ => by
          simp_rw [heLp_neg]
          exact eLpNorm_list_sum_tendsto_zero Lall _
            (fun ω hω s => by
              simpa using hmem_term (fun l s y => B₁ s y i l) (fun l s => GB₁ s i l)
                (fun l s => hGB₁ s i l) (fun l s y => w s y l j) (fun l s => Gw s l j)
                (fun l s => hGw s l j) l ω hω 0 (Nat.zero_le 1) s)
            (fun ω hω => by
              have hfacts := (allocationFacts 2 α.1 α.2).2 ω hω
              simp only [Fin.sum_univ_two] at hfacts
              simpa using leibniz_term_tendsto_zero hR₀ hrn hr' hr'rn hrnR₀
                hm hn (fun s y => B₁ s y i l) (fun s y => w s y l j)
                (fun s => GB₁ s i l) (fun s => Gw s l j) (fun s => hGB₁ s i l) (fun s => hGw s l j)
                ⟨MB₁, hMB₁0, hMB₁.mono fun s hs => hs i l⟩ (hih l j) (ω 0) (ω 1) 0 (Or.inl rfl)
                (by omega)))
    have hp3_mem : ∀ s, Memℒp (fun y => GB₂ s i j α y - GB₁ s i j α y) 2
        (volume.restrict (ball y₀ r')) := fun s =>
      ((hGB₂ s i j α (hmem_m α (by omega))).2.sub
        (hGB₁ s i j α (hmem_m α (by omega))).2).mono_measure (Measure.restrict_mono hr'_R₀ le_rfl)
    have hp3_tend : Tendsto (fun s => (eLpNorm (fun y => GB₂ s i j α y - GB₁ s i j α y) 2
        (volume.restrict (ball y₀ r'))).toReal) (𝓝 s₀) (𝓝 0) :=
      squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun s =>
        ENNReal.toReal_mono
          (((hGB₂ s i j α (hmem_m α (by omega))).2.sub
            (hGB₁ s i j α (hmem_m α (by omega))).2).eLpNorm_lt_top.ne)
          (eLpNorm_mono_measure _ (Measure.restrict_mono hr'_R₀ le_rfl)))
        (hBdiff_tend i j α (hmem_m α (by omega)))
    have hp4_mem : ∀ s, Memℒp (fun y => ∑ l : Fin d,
        -((Lcomm.map (fun ω => GA s i l (ω 0) y * Gw s l j ((ω 1).1 + 1, (ω 1).2) y)).sum)) 2
        (volume.restrict (ball y₀ r')) := fun s =>
      memℒp_finset_sum _ fun l _ => (hlist_mem _ fun ω hω =>
        hmem_term (fun l s y => A s y i l) (fun l s => GA s i l)
          (fun l s => hGA s i l) (fun l s y => w s y l j) (fun l s => Gw s l j)
          (fun l s => hGw s l j) l ω (List.mem_filter.mp hω).1 1 le_rfl s).neg
    have hp4_tend : Tendsto (fun s => (eLpNorm (fun y => ∑ l : Fin d,
        -((Lcomm.map (fun ω => GA s i l (ω 0) y * Gw s l j ((ω 1).1 + 1, (ω 1).2) y)).sum)) 2
        (volume.restrict (ball y₀ r'))).toReal) (𝓝 s₀) (𝓝 0) :=
      eLpNorm_finset_sum_tendsto_zero Finset.univ _
        (fun l _ s => (hlist_mem _ fun ω hω =>
          hmem_term (fun l s y => A s y i l) (fun l s => GA s i l)
            (fun l s => hGA s i l) (fun l s y => w s y l j) (fun l s => Gw s l j)
            (fun l s => hGw s l j) l ω (List.mem_filter.mp hω).1 1 le_rfl s).neg)
        (fun l _ => by
          simp_rw [heLp_neg]
          exact eLpNorm_list_sum_tendsto_zero Lcomm _
            (fun ω hω s => hmem_term (fun l s y => A s y i l) (fun l s => GA s i l)
              (fun l s => hGA s i l) (fun l s y => w s y l j) (fun l s => Gw s l j)
              (fun l s => hGw s l j) l ω (List.mem_filter.mp hω).1 1 le_rfl s)
            (fun ω hω => by
              have hmem_f := List.mem_filter.mp hω
              have hfacts := (allocationFacts 2 α.1 α.2).2 ω hmem_f.1
              simp only [Fin.sum_univ_two] at hfacts
              exact leibniz_term_tendsto_zero hR₀ hrn hr' hr'rn hrnR₀
                hm hn (fun s y => A s y i l) (fun s y => w s y l j)
                (fun s => GA s i l) (fun s => Gw s l j) (fun s => hGA s i l) (fun s => hGw s l j)
                ⟨MA, hMA0, hMA.mono fun s hs => hs i l⟩ (hih l j) (ω 0) (ω 1) 1
                (Or.inr ⟨rfl, of_decide_eq_true hmem_f.2⟩) (by omega)))
    have h4 := eLpNorm_finset_sum_tendsto_zero (Finset.univ : Finset (Fin 4))
      (f := fun k s y =>
        match k with
        | 0 => ∑ l : Fin d, (Lall.map (fun ω => GB₂ s l j (ω 0) y * Gw s i l (ω 1) y)).sum
        | 1 => ∑ l : Fin d, -((Lall.map (fun ω => GB₁ s i l (ω 0) y * Gw s l j (ω 1) y)).sum)
        | 2 => GB₂ s i j α y - GB₁ s i j α y
        | 3 => ∑ l : Fin d, -((Lcomm.map (fun ω => GA s i l (ω 0) y * Gw s l j ((ω 1).1 + 1, (ω 1).2) y)).sum))
      (fun k _ s => by fin_cases k; exact hp1_mem s; exact hp2_mem s; exact hp3_mem s; exact hp4_mem s)
      (fun k _ => by fin_cases k; exact hp1_tend; exact hp2_tend; exact hp3_tend; exact hp4_tend)
    refine h4.congr fun s => congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
    refine (EventuallyEq.of_eq ?_).trans (hres_ae s).symm
    funext y; simp only [Fin.sum_univ_four]
  exact hlin y₀ r' hr' A hAmeas hA_r'
    (fun s y i => Gw s i j α y)
    (fun s y i => Gw s i j (α.1 + 1, α.2) y)
    (fun s y i => Gw s i j (α.1, α.2 + 1) y)
    (fun s i => weakDeriv_mono hr'_R₀
      (weakJet_deriv_step isOpen_ball (hGw s i j) α.1 α.2 (by omega)).1)
    (fun s i => weakDeriv_mono hr'_R₀
      (weakJet_deriv_step isOpen_ball (hGw s i j) α.1 α.2 (by omega)).2)
    (fun s i => (hGw s i j α (hmem_m1 α (by omega))).2.mono_measure (Measure.restrict_mono hr'_R₀ le_rfl))
    (fun s i => (hGw s i j (α.1 + 1, α.2) (hmem_m1 _ (by omega))).2.mono_measure
      (Measure.restrict_mono hr'_R₀ le_rfl))
    (fun s i => (hGw s i j (α.1, α.2 + 1) (hmem_m1 _ (by omega))).2.mono_measure
      (Measure.restrict_mono hr'_R₀ le_rfl))
    (fun i => squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun s =>
      (ENNReal.toReal_mono ((hGw_rn s i j α (hmem_n α (by omega))).2.eLpNorm_lt_top.ne)
        (eLpNorm_mono_measure _ (Measure.restrict_mono hr'_rn le_rfl))).trans
        (eLpNorm_le_chartSobolevNorm isOpen_ball (hGw_rn s i j) (hmem_n α (by omega))))
      (hih i j))
    hres_tend

/-- **Main local elliptic bootstrap theorem**:
If `w_s ∈ W^{m+1,2}(B₀)` (`4 ≤ m`) converges uniformly to `0` on `B₀ = ball y₀ R₀` and solves
`∂_1 w_s + A_s ∂_0 w_s = w_s B₂_s - B₁_s w_s + (B₂_s - B₁_s)` where `A_s → A_{s₀}`,
`B₁_s → B₀`, `B₂_s → B₀` in `W^{m,2}(B₀)` with `A_{s₀}` continuous and `(A_{s₀} y₀)² = -1`,
then on some smaller ball `ball y₀ r` (`0 < r ≤ R₀`), `w_s → 0` in `W^{m,2}(ball y₀ r)`. -/
theorem nonlinear_elliptic_bootstrap {d m : ℕ} (hm : 4 ≤ m)
    {X : Type*} [TopologicalSpace X] {s₀ : X}
    {y₀ : PlaneCoord} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (A B₁ B₂ w : X → PlaneCoord → Matrix (Fin d) (Fin d) ℝ)
    (hJ : A s₀ y₀ * A s₀ y₀ = -1)
    (hA₀_cont : ∀ i j, ContinuousOn (fun y => A s₀ y i j) (ball y₀ R₀))
    (hA_sob : ∀ s i j, IsChartSobolev (ball y₀ R₀) m 2 (fun y => A s y i j))
    (hB₁_sob : ∀ s i j, IsChartSobolev (ball y₀ R₀) m 2 (fun y => B₁ s y i j))
    (hB₂_sob : ∀ s i j, IsChartSobolev (ball y₀ R₀) m 2 (fun y => B₂ s y i j))
    (hw_sob : ∀ s i j, IsChartSobolev (ball y₀ R₀) (m + 1) 2 (fun y => w s y i j))
    (hA_tend : ∀ i j, Tendsto (fun s => chartSobolevNorm (ball y₀ R₀) m 2
      (fun y => A s y i j - A s₀ y i j)) (𝓝 s₀) (𝓝 0))
    (hB₁_tend : ∀ i j, Tendsto (fun s => chartSobolevNorm (ball y₀ R₀) m 2
      (fun y => B₁ s y i j - B₁ s₀ y i j)) (𝓝 s₀) (𝓝 0))
    (hB₂_tend : ∀ i j, Tendsto (fun s => chartSobolevNorm (ball y₀ R₀) m 2
      (fun y => B₂ s y i j - B₁ s₀ y i j)) (𝓝 s₀) (𝓝 0))
    (hw_unif : ∀ ε > 0, ∀ᶠ s in 𝓝 s₀, ∀ y ∈ ball y₀ R₀, ∀ i j, |w s y i j| ≤ ε)
    (hw_pde : ∀ s, ∃ (Gw : Fin d → Fin d → ℕ × ℕ → PlaneCoord → ℝ),
      (∀ i j, HasChartWeakJet (ball y₀ R₀) (m + 1) 2 (fun y => w s y i j) (Gw i j)) ∧
      ∀ i j, ∀ᵐ y ∂(volume.restrict (ball y₀ R₀)),
        Gw i j (0, 1) y + ∑ l : Fin d, A s y i l * Gw l j (1, 0) y =
          (∑ l : Fin d, w s y i l * B₂ s y l j) - (∑ l : Fin d, B₁ s y i l * w s y l j) +
            (B₂ s y i j - B₁ s y i j)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R₀ ∧
      ∀ i j, Tendsto (fun s => chartSobolevNorm (ball y₀ r) m 2 (fun y => w s y i j))
        (𝓝 s₀) (𝓝 0) := by
  obtain ⟨ε₀, hε₀, hlin⟩ := linear_step_tendsto (X := X) (s₀ := s₀) (A s₀ y₀) hJ
  -- Choose `r₀ ∈ (0, R₀ / 2]` so that `|A s₀ y i j - A s₀ y₀ i j| ≤ ε₀ / 2` on `ball y₀ r₀`
  have hr₀_ex : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ R₀ / 2 ∧
      ∀ y ∈ ball y₀ r₀, ∀ i j, |A s₀ y i j - A s₀ y₀ i j| ≤ ε₀ / 2 := by
    have hnhds : ∀ i j, ∀ᶠ y in 𝓝 y₀, |A s₀ y i j - A s₀ y₀ i j| < ε₀ / 2 := fun i j => by
      have hc := (hA₀_cont i j).continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR₀))
      exact (Metric.tendsto_nhds.mp hc (ε₀ / 2) (half_pos hε₀)).mono fun y hy => by
        simpa [Real.dist_eq] using hy
    have hall : ∀ᶠ y in 𝓝 y₀, ∀ i j, |A s₀ y i j - A s₀ y₀ i j| < ε₀ / 2 :=
      Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => hnhds i j
    obtain ⟨ρ, hρ, hρsub⟩ := Metric.eventually_nhds_iff.mp hall
    refine ⟨min (R₀ / 2) ρ, lt_min (half_pos hR₀) hρ, min_le_left _ _, fun y hy i j => ?_⟩
    have hyρ : dist y y₀ < ρ := lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right _ _)
    exact (hρsub hyρ i j).le
  obtain ⟨r₀, hr₀, hr₀_le, hA₀_close⟩ := hr₀_ex
  have hrel_r₀ : IsChartRelCompact (ball y₀ r₀) (ball y₀ R₀) := by
    rw [IsChartRelCompact, closure_ball y₀ hr₀.ne']
    exact ⟨isCompact_closedBall _ _, closedBall_subset_ball (by linarith)⟩
  -- Sobolev `W^{m,2} ↪ C^{m-2}` bound on `ball y₀ r₀ ⋐ ball y₀ R₀`
  have hcond_m : ChartSobolevPointwiseCondition m (m - 2) 2 := by
    unfold ChartSobolevPointwiseCondition
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
    have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
    have hsub' : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hsub']; linarith
  have hcond_m0 : ChartSobolevPointwiseCondition m 0 2 := by
    unfold ChartSobolevPointwiseCondition
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
    have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
    norm_num; linarith
  obtain ⟨Cm, hCm, hbd_m⟩ := exists_ae_deriv_bound isOpen_ball isOpen_ball hrel_r₀ m (m - 2) hcond_m
  -- Choose jets `GA, GB₁, GB₂, Gw` once and for all!
  choose GA hGA using hA_sob
  choose GB₁ hGB₁ using hB₁_sob
  choose GB₂ hGB₂ using hB₂_sob
  choose Gw hGw hPDE using hw_pde
  -- Show `A s` is eventually within `ε₀` of `A s₀ y₀` a.e. on `ball y₀ r₀`
  have hA_close_r₀ : ∀ᶠ s in 𝓝 s₀, ∀ᵐ y ∂(volume.restrict (ball y₀ r₀)),
      ∀ i j, |A s y i j - A s₀ y₀ i j| ≤ ε₀ := by
    have hdiff_small : ∀ i j, ∀ᶠ s in 𝓝 s₀,
        chartSobolevNorm (ball y₀ R₀) m 2 (fun y => A s y i j - A s₀ y i j) < ε₀ / (2 * Cm) := by
      intro i j
      exact (hA_tend i j).eventually (Iio_mem_nhds (by positivity))
    have hall := Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => hdiff_small i j
    filter_upwards [hall] with s hs
    have hpair : ∀ i j, ∀ᵐ y ∂(volume.restrict (ball y₀ r₀)), |A s y i j - A s₀ y₀ i j| ≤ ε₀ := by
      intro i j
      have hjet_diff : HasChartWeakJet (ball y₀ R₀) m 2 (fun y => A s y i j - A s₀ y i j)
          (fun ab y => GA s i j ab y - GA s₀ i j ab y) := by
        simpa only [sub_eq_add_neg] using addJet (ball y₀ R₀) isOpen_ball m 2 expTwo
          (fun y => A s y i j) (fun y => -(A s₀ y i j)) (GA s i j) (fun ab y => -GA s₀ i j ab y)
          (hGA s i j) (by simpa only [neg_one_mul] using
            (smulJet (ball y₀ R₀) m 2 (-1) (fun y => A s₀ y i j) (GA s₀ i j) (hGA s₀ i j)))
      have h00_mem : (0, 0) ∈ chartMultiIndices m := by simp [chartMultiIndices]
      have hae0 : (fun y => A s y i j - A s₀ y i j) =ᵐ[volume.restrict (ball y₀ R₀)]
          (fun y => GA s i j (0, 0) y - GA s₀ i j (0, 0) y) := (hjet_diff (0, 0) h00_mem).1
      have hsub : ball y₀ r₀ ⊆ ball y₀ R₀ := ball_subset_ball (by linarith)
      filter_upwards [hbd_m _ _ hjet_diff (0, 0) (by omega),
        ae_restrict_of_ae_restrict_of_subset hsub hae0,
        ae_restrict_mem isOpen_ball.measurableSet] with y hybd hy0 hyr₀
      rw [← hy0] at hybd
      have h1 : |A s y i j - A s₀ y i j| ≤ ε₀ / 2 := by
        have hlt : Cm * chartSobolevNorm (ball y₀ R₀) m 2 (fun y => A s y i j - A s₀ y i j) < ε₀ / 2 := by
          calc Cm * chartSobolevNorm (ball y₀ R₀) m 2 (fun y => A s y i j - A s₀ y i j)
              < Cm * (ε₀ / (2 * Cm)) := mul_lt_mul_of_pos_left (hs i j) hCm
            _ = ε₀ / 2 := by field_simp [hCm.ne']; ring
        linarith
      have h2 := hA₀_close y hyr₀ i j
      calc |A s y i j - A s₀ y₀ i j|
          = |(A s y i j - A s₀ y i j) + (A s₀ y i j - A s₀ y₀ i j)| := by ring_nf
        _ ≤ |A s y i j - A s₀ y i j| + |A s₀ y i j - A s₀ y₀ i j| := abs_add_le _ _
        _ ≤ ε₀ / 2 + ε₀ / 2 := add_le_add h1 h2
        _ = ε₀ := add_halves ε₀
    exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hpair i j
  -- Norm bounds on `A s, B₁ s, B₂ s` near `s₀` (since they converge in `W^{m,2}(B₀)`)
  have hsob_bdd : ∀ (F : X → PlaneCoord → ℝ) (F₀ : PlaneCoord → ℝ),
      (∀ s, IsChartSobolev (ball y₀ R₀) m 2 (F s)) →
      IsChartSobolev (ball y₀ R₀) m 2 F₀ →
      Tendsto (fun s => chartSobolevNorm (ball y₀ R₀) m 2 (fun y => F s y - F₀ y)) (𝓝 s₀) (𝓝 0) →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ s in 𝓝 s₀, chartSobolevNorm (ball y₀ R₀) m 2 (F s) ≤ M := by
    intro F F₀ hF hF₀ hFt
    obtain ⟨G₀, hG₀⟩ := hF₀
    let K : ℝ := (chartMultiIndices m).card
    refine ⟨K * (1 + chartSobolevNorm (ball y₀ R₀) m 2 F₀),
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one ENNReal.toReal_nonneg), ?_⟩
    filter_upwards [hFt.eventually (Iio_mem_nhds zero_lt_one)] with s hs
    obtain ⟨Gs, hGs⟩ := hF s
    have hGdiff : HasChartWeakJet (ball y₀ R₀) m 2 (fun y => F s y - F₀ y)
        (fun ab y => Gs ab y - G₀ ab y) := by
      simpa only [sub_eq_add_neg] using addJet (ball y₀ R₀) isOpen_ball m 2 expTwo
        (F s) (fun y => -F₀ y) Gs (fun ab y => -G₀ ab y) hGs
        (by simpa only [neg_one_mul] using smulJet (ball y₀ R₀) m 2 (-1) F₀ G₀ hG₀)
    refine (chartSobolevNorm_le_sum_eLpNorm isOpen_ball hGs).trans ?_
    have hterm : ∀ ab ∈ chartMultiIndices m,
        (eLpNorm (Gs ab) 2 (volume.restrict (ball y₀ R₀))).toReal ≤
          1 + chartSobolevNorm (ball y₀ R₀) m 2 F₀ := by
      intro ab hab
      have hsplit : Gs ab = (fun y => Gs ab y - G₀ ab y) + G₀ ab := by
        funext y; simp only [Pi.add_apply]; ring
      have h1 := eLpNorm_add_le (hGdiff ab hab).2.aestronglyMeasurable
        (hG₀ ab hab).2.aestronglyMeasurable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      rw [← hsplit] at h1
      have htoR := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨(hGdiff ab hab).2.eLpNorm_lt_top.ne, (hG₀ ab hab).2.eLpNorm_lt_top.ne⟩) h1
      rw [ENNReal.toReal_add (hGdiff ab hab).2.eLpNorm_lt_top.ne (hG₀ ab hab).2.eLpNorm_lt_top.ne] at htoR
      have ha := eLpNorm_le_chartSobolevNorm isOpen_ball hGdiff hab
      have hb := eLpNorm_le_chartSobolevNorm isOpen_ball hG₀ hab
      linarith
    calc ∑ ab ∈ chartMultiIndices m, (eLpNorm (Gs ab) 2 (volume.restrict (ball y₀ R₀))).toReal
        ≤ ∑ _ab ∈ chartMultiIndices m, (1 + chartSobolevNorm (ball y₀ R₀) m 2 F₀) :=
          Finset.sum_le_sum hterm
      _ = K * (1 + chartSobolevNorm (ball y₀ R₀) m 2 F₀) := by simp [K]; ring
  -- Extract uniform `W^{m,2}(B₀)` bounds on `A s, B₁ s, B₂ s` near `s₀`
  have hA_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ s in 𝓝 s₀, ∀ i j,
      chartSobolevNorm (ball y₀ R₀) m 2 (fun y => A s y i j) ≤ M := by
    choose Mi hMi0 hMi using fun i j => hsob_bdd (fun s y => A s y i j) (fun y => A s₀ y i j)
      (fun s => ⟨GA s i j, hGA s i j⟩) ⟨GA s₀ i j, hGA s₀ i j⟩ (hA_tend i j)
    refine ⟨∑ i, ∑ j, Mi i j, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hMi0 _ _, ?_⟩
    have hall := Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => hMi i j
    filter_upwards [hall] with s hs i j
    exact (hs i j).trans ((Finset.single_le_sum (f := fun l => Mi i l) (fun _ _ => hMi0 i _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun k => ∑ l, Mi k l) (fun _ _ => Finset.sum_nonneg fun _ _ => hMi0 _ _) (Finset.mem_univ i)))
  have hB₁_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ s in 𝓝 s₀, ∀ i j,
      chartSobolevNorm (ball y₀ R₀) m 2 (fun y => B₁ s y i j) ≤ M := by
    choose Mi hMi0 hMi using fun i j => hsob_bdd (fun s y => B₁ s y i j) (fun y => B₁ s₀ y i j)
      (fun s => ⟨GB₁ s i j, hGB₁ s i j⟩) ⟨GB₁ s₀ i j, hGB₁ s₀ i j⟩ (hB₁_tend i j)
    refine ⟨∑ i, ∑ j, Mi i j, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hMi0 _ _, ?_⟩
    have hall := Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => hMi i j
    filter_upwards [hall] with s hs i j
    exact (hs i j).trans ((Finset.single_le_sum (f := fun l => Mi i l) (fun _ _ => hMi0 i _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun k => ∑ l, Mi k l) (fun _ _ => Finset.sum_nonneg fun _ _ => hMi0 _ _) (Finset.mem_univ i)))
  have hB₂_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ s in 𝓝 s₀, ∀ i j,
      chartSobolevNorm (ball y₀ R₀) m 2 (fun y => B₂ s y i j) ≤ M := by
    choose Mi hMi0 hMi using fun i j => hsob_bdd (fun s y => B₂ s y i j) (fun y => B₁ s₀ y i j)
      (fun s => ⟨GB₂ s i j, hGB₂ s i j⟩) ⟨GB₁ s₀ i j, hGB₁ s₀ i j⟩ (hB₂_tend i j)
    refine ⟨∑ i, ∑ j, Mi i j, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hMi0 _ _, ?_⟩
    have hall := Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => hMi i j
    filter_upwards [hall] with s hs i j
    exact (hs i j).trans ((Finset.single_le_sum (f := fun l => Mi i l) (fun _ _ => hMi0 i _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun k => ∑ l, Mi k l) (fun _ _ => Finset.sum_nonneg fun _ _ => hMi0 _ _) (Finset.mem_univ i)))
  obtain ⟨MA, hMA0, hMA⟩ := hA_bdd
  obtain ⟨MB₁, hMB₁0, hMB₁⟩ := hB₁_bdd
  obtain ⟨MB₂, hMB₂0, hMB₂⟩ := hB₂_bdd
  -- Notice `B₂ s - B₁ s → 0` in `W^{m,2}(ball y₀ R₀)`!
  have hBdiff_tend : ∀ i j (ab : ℕ × ℕ), ab ∈ chartMultiIndices m →
      Tendsto (fun s => (eLpNorm (fun y => GB₂ s i j ab y - GB₁ s i j ab y) 2
        (volume.restrict (ball y₀ R₀))).toReal) (𝓝 s₀) (𝓝 0) := by
    intro i j ab hab
    have hsplit : ∀ s, (fun y => GB₂ s i j ab y - GB₁ s i j ab y) =
        (fun y => GB₂ s i j ab y - GB₁ s₀ i j ab y) + -(fun y => GB₁ s i j ab y - GB₁ s₀ i j ab y) := by
      intro s; funext y; simp only [Pi.add_apply, Pi.neg_apply]; ring
    have h1 : ∀ s, (eLpNorm (fun y => GB₂ s i j ab y - GB₁ s i j ab y) 2
          (volume.restrict (ball y₀ R₀))).toReal ≤
        chartSobolevNorm (ball y₀ R₀) m 2 (fun y => B₂ s y i j - B₁ s₀ y i j) +
        chartSobolevNorm (ball y₀ R₀) m 2 (fun y => B₁ s y i j - B₁ s₀ y i j) := by
      intro s
      have hJ2 : HasChartWeakJet (ball y₀ R₀) m 2 (fun y => B₂ s y i j - B₁ s₀ y i j)
          (fun cd y => GB₂ s i j cd y - GB₁ s₀ i j cd y) := by
        simpa only [sub_eq_add_neg] using addJet (ball y₀ R₀) isOpen_ball m 2 expTwo
          (fun y => B₂ s y i j) (fun y => -B₁ s₀ y i j) (GB₂ s i j) (fun cd y => -GB₁ s₀ i j cd y)
          (hGB₂ s i j) (by simpa only [neg_one_mul] using
            (smulJet (ball y₀ R₀) m 2 (-1) (fun y => B₁ s₀ y i j) (GB₁ s₀ i j) (hGB₁ s₀ i j)))
      have hJ1 : HasChartWeakJet (ball y₀ R₀) m 2 (fun y => B₁ s y i j - B₁ s₀ y i j)
          (fun cd y => GB₁ s i j cd y - GB₁ s₀ i j cd y) := by
        simpa only [sub_eq_add_neg] using addJet (ball y₀ R₀) isOpen_ball m 2 expTwo
          (fun y => B₁ s y i j) (fun y => -B₁ s₀ y i j) (GB₁ s i j) (fun cd y => -GB₁ s₀ i j cd y)
          (hGB₁ s i j) (by simpa only [neg_one_mul] using
            (smulJet (ball y₀ R₀) m 2 (-1) (fun y => B₁ s₀ y i j) (GB₁ s₀ i j) (hGB₁ s₀ i j)))
      have htri := eLpNorm_add_le (hJ2 ab hab).2.aestronglyMeasurable
        (hJ1 ab hab).2.neg.aestronglyMeasurable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      rw [← hsplit s, eLpNorm_neg] at htri
      have htoR := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨(hJ2 ab hab).2.eLpNorm_lt_top.ne, (hJ1 ab hab).2.eLpNorm_lt_top.ne⟩) htri
      rw [ENNReal.toReal_add (hJ2 ab hab).2.eLpNorm_lt_top.ne (hJ1 ab hab).2.eLpNorm_lt_top.ne] at htoR
      linarith [eLpNorm_le_chartSobolevNorm isOpen_ball hJ2 hab,
        eLpNorm_le_chartSobolevNorm isOpen_ball hJ1 hab]
    exact squeeze_zero (fun _ => ENNReal.toReal_nonneg) h1
      (by simpa using (hB₂_tend i j).add (hB₁_tend i j))
  -- Main induction over order `n ≤ m` on shrinking balls `ball y₀ (r₀ / 4 ^ n)`!
  have hind : ∀ n : ℕ, n ≤ m →
      ∀ i j, Tendsto (fun s => chartSobolevNorm (ball y₀ (r₀ / 4 ^ n)) n 2 (fun y => w s y i j))
        (𝓝 s₀) (𝓝 0) := by
    intro n
    induction n with
    | zero =>
      intro _ i j
      simp only [pow_zero, div_one]
      -- `L²` convergence on `ball y₀ r₀` from uniform convergence `hw_unif`!
      have hfin : volume (ball y₀ r₀) ≠ ⊤ := measure_ball_lt_top.ne
      set Vvol : ℝ := (volume (ball y₀ r₀) ^ (1 / (2 : ℝ≥0∞).toReal)).toReal with hVvol
      have hVvol0 : 0 ≤ Vvol := ENNReal.toReal_nonneg
      rw [Metric.tendsto_nhds]
      intro ε hε
      set δ : ℝ := ε / (Vvol + 1) with hδdef
      have hδ : 0 < δ := div_pos hε (by positivity)
      filter_upwards [hw_unif δ hδ] with s hs
      have hnn : 0 ≤ chartSobolevNorm (ball y₀ r₀) 0 2 (fun y => w s y i j) := ENNReal.toReal_nonneg
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
      have hjet0 : HasChartWeakJet (ball y₀ r₀) 0 2 (fun y => w s y i j) (fun _ y => w s y i j) := by
        intro ab hab
        obtain ⟨a, b⟩ := ab
        have h00 : a = 0 ∧ b = 0 := by simp only [chartMultiIndices, Finset.mem_filter] at hab; omega
        obtain ⟨rfl, rfl⟩ := h00
        have hr₀_R₀ : ball y₀ r₀ ⊆ ball y₀ R₀ := ball_subset_ball (by linarith)
        have hmem := (hGw s i j (0, 0) (by simp [chartMultiIndices])).2.mono_measure
          (Measure.restrict_mono hr₀_R₀ le_rfl)
        have hae := ae_restrict_of_ae_restrict_of_subset hr₀_R₀
          (hGw s i j (0, 0) (by simp [chartMultiIndices])).1
        exact ⟨EventuallyEq.rfl, hmem.ae_eq (hae.mono fun _ h => h.symm)⟩
      have hle := chartSobolevNorm_le_sum_eLpNorm isOpen_ball hjet0
      have hcard : chartMultiIndices 0 = {(0, 0)} := by decide
      rw [hcard, Finset.sum_singleton] at hle
      have hl2 : eLpNorm (fun y => w s y i j) 2 (volume.restrict (ball y₀ r₀)) ≤
          ENNReal.ofReal δ * volume (ball y₀ r₀) ^ (1 / (2 : ℝ≥0∞).toReal) := by
        have h1 : ∀ᵐ y ∂(volume.restrict (ball y₀ r₀)), ‖w s y i j‖ ≤ δ := by
          filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
          rw [Real.norm_eq_abs]
          exact hs y (ball_subset_ball (by linarith) hy) i j
        have h2 := eLpNorm_le_of_ae_bound (p := 2) h1
        simpa [Measure.restrict_apply_univ, mul_comm] using h2
      have htoR := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin)) hl2
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le] at htoR
      calc chartSobolevNorm (ball y₀ r₀) 0 2 (fun y => w s y i j)
          ≤ δ * Vvol := hle.trans htoR
        _ < δ * (Vvol + 1) := mul_lt_mul_of_pos_left (by linarith) hδ
        _ = ε := by rw [hδdef]; field_simp [show (Vvol + 1 : ℝ) ≠ 0 by positivity]
    | succ n ih =>
      intro hnm
      have hih := ih (by omega)
      set rn : ℝ := r₀ / 4 ^ n with hrn_def
      have hrn : 0 < rn := by positivity
      have hrn_le : rn ≤ r₀ := by
        rw [hrn_def]
        exact div_le_self hr₀.le (one_le_pow₀ (by norm_num))
      set r' : ℝ := rn / 2 with hr'_def
      have hr' : 0 < r' := half_pos hrn
      have hr'_half_eq : r' / 2 = r₀ / 4 ^ (n + 1) := by
        rw [hr'_def, hrn_def, pow_succ]; ring
      have hr'_r₀ : ball y₀ r' ⊆ ball y₀ r₀ := ball_subset_ball (by linarith)
      have hrn_R₀ : ball y₀ rn ⊆ ball y₀ R₀ := ball_subset_ball (by linarith)
      have hmem_m1 : ∀ ab : ℕ × ℕ, ab.1 + ab.2 ≤ m + 1 → ab ∈ chartMultiIndices (m + 1) := fun ab hab => by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
      have hmem_n : ∀ ab : ℕ × ℕ, ab.1 + ab.2 ≤ n → ab ∈ chartMultiIndices n := fun ab hab => by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
      have hGw_rn : ∀ s i j, HasChartWeakJet (ball y₀ rn) n 2 (fun y => w s y i j) (Gw s i j) :=
        fun s i j ab hab =>
          have hle : ab.1 + ab.2 ≤ n := (Finset.mem_filter.mp hab).2
          ⟨weakWord_mono hrn_R₀ _ _ _ (hGw s i j ab (hmem_m1 ab (by omega))).1,
            (hGw s i j ab (hmem_m1 ab (by omega))).2.mono_measure (Measure.restrict_mono hrn_R₀ le_rfl)⟩
      have hA_r' : ∀ᶠ s in 𝓝 s₀, ∀ᵐ y ∂(volume.restrict (ball y₀ r')),
          ∀ i j', |A s y i j' - A s₀ y₀ i j'| ≤ ε₀ := by
        filter_upwards [hA_close_r₀] with s hs
        exact ae_restrict_of_ae_restrict_of_subset hr'_r₀ hs
      -- Step 1: Apply `bootstrap_order_step` for every column `j` and `α` with `|α| = n`!
      have hstep : ∀ (j : Fin d) (α : ℕ × ℕ), α.1 + α.2 = n →
          ∀ i : Fin d,
            Tendsto (fun s => (eLpNorm (Gw s i j (α.1 + 1, α.2)) 2
              (volume.restrict (ball y₀ (r' / 2)))).toReal) (𝓝 s₀) (𝓝 0) ∧
            Tendsto (fun s => (eLpNorm (Gw s i j (α.1, α.2 + 1)) 2
              (volume.restrict (ball y₀ (r' / 2)))).toReal) (𝓝 s₀) (𝓝 0) :=
        fun j α hα =>
          bootstrap_order_step hm (by omega) hR₀ hrn hr' (by linarith) (by linarith)
            A B₁ B₂ w GA GB₁ GB₂ Gw hGA hGB₁ hGB₂ hGw hPDE
            MA MB₁ MB₂ hMA0 hMB₁0 hMB₂0 hMA hMB₁ hMB₂ hBdiff_tend hA_r' hlin hih j α hα
      -- Step 2: Combine all `β ∈ chartMultiIndices (n + 1)` on `ball y₀ (r₀ / 4 ^ (n + 1))`!
      intro i j
      rw [← hr'_half_eq]
      have hr'2_R₀ : ball y₀ (r' / 2) ⊆ ball y₀ R₀ := ball_subset_ball (by linarith)
      have hr'2_rn : ball y₀ (r' / 2) ⊆ ball y₀ rn := ball_subset_ball (by linarith)
      have hGw_r'2 : ∀ s, HasChartWeakJet (ball y₀ (r' / 2)) (n + 1) 2 (fun y => w s y i j) (Gw s i j) :=
        fun s β hβ =>
          have hle : β.1 + β.2 ≤ n + 1 := (Finset.mem_filter.mp hβ).2
          ⟨weakWord_mono hr'2_R₀ _ _ _ (hGw s i j β (hmem_m1 β (by omega))).1,
            (hGw s i j β (hmem_m1 β (by omega))).2.mono_measure (Measure.restrict_mono hr'2_R₀ le_rfl)⟩
      refine squeeze_zero (fun _ => ENNReal.toReal_nonneg)
        (fun s => chartSobolevNorm_le_sum_eLpNorm isOpen_ball (hGw_r'2 s)) ?_
      have hterm : ∀ β ∈ chartMultiIndices (n + 1),
          Tendsto (fun s => (eLpNorm (Gw s i j β) 2 (volume.restrict (ball y₀ (r' / 2)))).toReal)
            (𝓝 s₀) (𝓝 0) := by
        intro β hβ
        have hle : β.1 + β.2 ≤ n + 1 := (Finset.mem_filter.mp hβ).2
        by_cases hlow : β.1 + β.2 ≤ n
        · refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun s => ?_) (hih i j)
          exact (ENNReal.toReal_mono ((hGw_rn s i j β (hmem_n β hlow)).2.eLpNorm_lt_top.ne)
            (eLpNorm_mono_measure _ (Measure.restrict_mono hr'2_rn le_rfl))).trans
            (eLpNorm_le_chartSobolevNorm isOpen_ball (hGw_rn s i j) (hmem_n β hlow))
        · have heq : β.1 + β.2 = n + 1 := by omega
          rcases β with ⟨a, b⟩
          simp only at heq
          cases a with
          | zero =>
            cases b with
            | zero => omega
            | succ b => exact (hstep j (0, b) (by omega) i).2
          | succ a => exact (hstep j (a, b) (by omega) i).1
      simpa using tendsto_finset_sum (chartMultiIndices (n + 1)) hterm
  refine ⟨r₀ / 4 ^ m, by positivity, ?_, hind m le_rfl⟩
  exact (div_le_self hr₀.le (one_le_pow₀ (by norm_num))).trans (by linarith)

end NonlinearBootstrap

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
end
