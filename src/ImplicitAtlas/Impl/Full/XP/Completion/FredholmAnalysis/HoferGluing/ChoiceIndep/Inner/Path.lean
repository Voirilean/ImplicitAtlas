import ImplicitAtlas.Specs.Full.EL.FloerGluingChoiceIndepSplit
import ImplicitAtlas.Specs.Full.EL.FloerGluingLinearSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferAlgebra.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Formula.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.L2Lower.Basic

/-!
# C.13.5, C.13.22–24: Path-homotopy reduction for auxiliary inner-product independence

Proves `FloerGluingInnerIndep` assuming the analytic kernel-approximation estimate
`FloerGluingLinearSurj`:
1. Linear interpolation `I(τ) = (1 - τ) I₁ + τ I₂` of two positive-definite auxiliary inner
   products on `Aux n` is uniformly equivalent to `I₁` with constants `0 < α ≤ 1 ≤ β`.
2. On a fixed gluing diagram `d` with `d.L2Sub = ⊤` and stabilization `S₁`, the `B_τ`-orthogonal
   projections `π_τ` onto the finite-dimensional stabilized kernel `K₃` depend continuously on
   `τ ∈ [0, 1]` via the inverse Gram matrix `G(τ)⁻¹`.
3. Combining the uniform `L²` lower bound (`Linear.L2Lower.proved`) with kernel approximation at
   `ε = (α / (2 β)) c`, every `κ(τ) = π_τ ∘ preglueKernel` is injective hence bijective for all
   `τ ∈ [0, 1]`.
4. By `HoferAlgebra.det_pos_of_path`, `det (κ₁⁻¹ ∘ κ₂) > 0`, so `Φ₁` satisfies the gluing formula
   for `(S₂, κ₂)` as well, yielding `Φ₁ = Φ₂` by `FloerGluingFormulaUnique`.
-/

noncomputable section

open scoped TensorProduct

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Inner

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferAlgebra
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Formula
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.L2Lower

/-! ### 1. Linear interpolation and uniform equivalence of `AuxInnerProduct` -/

section AuxInnerInterp

/-- Linear interpolation `I(τ) = (1 - τ) I₁ + τ I₂` on `Aux n` for `τ ∈ [0, 1]`. -/
def interpAuxInner {n : ℕ} (I₁ I₂ : AuxInnerProduct n) (τ : Interval) : AuxInnerProduct n where
  inner := (1 - τ.val) • I₁.inner + τ.val • I₂.inner
  symm a b := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, I₁.symm, I₂.symm]
  nonneg a := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    exact add_nonneg
      (mul_nonneg (sub_nonneg.mpr τ.property.2) (I₁.nonneg a))
      (mul_nonneg τ.property.1 (I₂.nonneg a))
  pos a := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    constructor
    · intro h
      have h1 : 0 ≤ (1 - τ.val) * I₁.inner a a :=
        mul_nonneg (sub_nonneg.mpr τ.property.2) (I₁.nonneg a)
      have h2 : 0 ≤ τ.val * I₂.inner a a :=
        mul_nonneg τ.property.1 (I₂.nonneg a)
      have hz1 : (1 - τ.val) * I₁.inner a a = 0 := by linarith
      have hz2 : τ.val * I₂.inner a a = 0 := by linarith
      by_cases ht : τ.val = 0
      · have h10 : 1 - τ.val ≠ 0 := by linarith
        exact (I₁.pos a).mp ((mul_eq_zero.mp hz1).resolve_left h10)
      · exact (I₂.pos a).mp ((mul_eq_zero.mp hz2).resolve_left ht)
    · rintro rfl
      rw [(I₁.pos 0).mpr rfl, (I₂.pos 0).mpr rfl]
      ring

private lemma auxInner_eq_sum {n : ℕ} (I : AuxInnerProduct n) (a b : Aux n) :
    I.inner a b = ∑ i : Fin n, ∑ j : Fin n,
      a i * b j * I.inner (Pi.single i (1 : ℝ) : Aux n) (Pi.single j (1 : ℝ) : Aux n) := by
  have ha : a = ∑ i : Fin n, a i • (Pi.single i (1 : ℝ) : Aux n) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hb : b = ∑ j : Fin n, b j • (Pi.single j (1 : ℝ) : Aux n) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [ha, hb]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma continuous_auxInner_diag {n : ℕ} (I : AuxInnerProduct n) :
    Continuous (fun a : Aux n => I.inner a a) := by
  have h : (fun a : Aux n => I.inner a a) = fun a =>
      ∑ i : Fin n, ∑ j : Fin n,
        a i * a j * I.inner (Pi.single i (1 : ℝ) : Aux n) (Pi.single j (1 : ℝ) : Aux n) := by
    funext a
    exact auxInner_eq_sum I a a
  rw [h]
  refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
  exact (((continuous_apply i).mul (continuous_apply j)).mul continuous_const)

private lemma auxInner_bounds {n : ℕ} (I : AuxInnerProduct n) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ a : Aux n, m * ‖a‖ ^ 2 ≤ I.inner a a ∧ I.inner a a ≤ M * ‖a‖ ^ 2 := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, 1, one_pos, one_pos, fun a => ?_⟩
    have ha : a = 0 := Subsingleton.elim a 0
    rw [ha, (I.pos 0).mpr rfl, norm_zero]
    norm_num
  · have hpos_n : 0 < n := Nat.pos_of_ne_zero hn
    let S : Set (Aux n) := Metric.sphere 0 1
    have hS_comp : IsCompact S := isCompact_sphere (0 : Aux n) 1
    have hS_nonempty : S.Nonempty := by
      refine ⟨Pi.single ⟨0, hpos_n⟩ (1 : ℝ), ?_⟩
      simp [S, Metric.mem_sphere, dist_zero_right, Pi.norm_single]
    have hcont : ContinuousOn (fun a : Aux n => I.inner a a) S :=
      (continuous_auxInner_diag I).continuousOn
    obtain ⟨a_min, ha_min_mem, ha_min⟩ := hS_comp.exists_isMinOn hS_nonempty hcont
    obtain ⟨a_max, ha_max_mem, ha_max⟩ := hS_comp.exists_isMaxOn hS_nonempty hcont
    have hm_pos : 0 < I.inner a_min a_min := by
      refine lt_of_le_of_ne (I.nonneg a_min) ?_
      intro h0
      have ha0 : a_min = 0 := (I.pos a_min).mp h0.symm
      have hnorm : ‖a_min‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using ha_min_mem
      rw [ha0, norm_zero] at hnorm
      norm_num at hnorm
    have hM_pos : 0 < I.inner a_max a_max :=
      lt_of_lt_of_le hm_pos (ha_max ha_min_mem)
    refine ⟨I.inner a_min a_min, I.inner a_max a_max, hm_pos, hM_pos, fun a => ?_⟩
    by_cases ha : a = 0
    · subst ha
      simp [(I.pos 0).mpr rfl]
    · have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
      let u : Aux n := ‖a‖⁻¹ • a
      have hu : u ∈ S := by
        simp [S, Metric.mem_sphere, dist_zero_right, u, norm_smul, abs_of_pos (inv_pos.mpr hna),
          inv_mul_cancel₀ hna.ne']
      have ha_eq : a = ‖a‖ • u := by
        simp [u, smul_smul, mul_inv_cancel₀ hna.ne']
      have hhom : I.inner a a = ‖a‖ ^ 2 * I.inner u u := by
        conv_lhs => rw [ha_eq]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
      rw [hhom]
      have hle1 : I.inner a_min a_min ≤ I.inner u u := ha_min hu
      have hle2 : I.inner u u ≤ I.inner a_max a_max := ha_max hu
      constructor
      · nlinarith [sq_nonneg ‖a‖]
      · nlinarith [sq_nonneg ‖a‖]

/-- Two positive-definite inner products on `Aux n` are uniformly comparable along their linear
interpolation `interpAuxInner I₁ I₂ τ`. -/
lemma interpAuxInner_equiv {n : ℕ} (I₁ I₂ : AuxInnerProduct n) :
    ∃ α β : ℝ, 0 < α ∧ α ≤ 1 ∧ 1 ≤ β ∧
      ∀ (τ : Interval) (a : Aux n),
        α * I₁.inner a a ≤ (interpAuxInner I₁ I₂ τ).inner a a ∧
        (interpAuxInner I₁ I₂ τ).inner a a ≤ β * I₁.inner a a := by
  obtain ⟨m₁, M₁, hm₁, hM₁, h1⟩ := auxInner_bounds I₁
  obtain ⟨m₂, M₂, hm₂, hM₂, h2⟩ := auxInner_bounds I₂
  let α : ℝ := min 1 (m₂ / M₁)
  let β : ℝ := max 1 (M₂ / m₁)
  have hα_pos : 0 < α := lt_min one_pos (div_pos hm₂ hM₁)
  have hα_le : α ≤ 1 := min_le_left _ _
  have hβ_ge : 1 ≤ β := le_max_left _ _
  refine ⟨α, β, hα_pos, hα_le, hβ_ge, fun τ a => ?_⟩
  have hlow2 : (m₂ / M₁) * I₁.inner a a ≤ I₂.inner a a := by
    have h1u := (h1 a).2
    have h2l := (h2 a).1
    have hdiv : I₁.inner a a / M₁ ≤ ‖a‖ ^ 2 := (div_le_iff₀ hM₁).mpr (by linarith)
    calc (m₂ / M₁) * I₁.inner a a = m₂ * (I₁.inner a a / M₁) := by ring
      _ ≤ m₂ * ‖a‖ ^ 2 := mul_le_mul_of_nonneg_left hdiv hm₂.le
      _ ≤ I₂.inner a a := h2l
  have hupp2 : I₂.inner a a ≤ (M₂ / m₁) * I₁.inner a a := by
    have h1l := (h1 a).1
    have h2u := (h2 a).2
    have hdiv : ‖a‖ ^ 2 ≤ I₁.inner a a / m₁ := (le_div_iff₀ hm₁).mpr (by linarith)
    calc I₂.inner a a ≤ M₂ * ‖a‖ ^ 2 := h2u
      _ ≤ M₂ * (I₁.inner a a / m₁) := mul_le_mul_of_nonneg_left hdiv hM₂.le
      _ = (M₂ / m₁) * I₁.inner a a := by ring
  have hα_le2 : α ≤ m₂ / M₁ := min_le_right _ _
  have hβ_ge2 : M₂ / m₁ ≤ β := le_max_right _ _
  have hI1 : 0 ≤ I₁.inner a a := I₁.nonneg a
  have ht0 : 0 ≤ τ.val := τ.property.1
  have ht1 : 0 ≤ 1 - τ.val := sub_nonneg.mpr τ.property.2
  change α * I₁.inner a a ≤ (1 - τ.val) * I₁.inner a a + τ.val * I₂.inner a a ∧
    (1 - τ.val) * I₁.inner a a + τ.val * I₂.inner a a ≤ β * I₁.inner a a
  constructor
  · have h1' : α * I₁.inner a a ≤ I₁.inner a a := by nlinarith
    have h2' : α * I₁.inner a a ≤ I₂.inner a a :=
      le_trans (mul_le_mul_of_nonneg_right hα_le2 hI1) hlow2
    nlinarith
  · have h1' : I₁.inner a a ≤ β * I₁.inner a a := by nlinarith
    have h2' : I₂.inner a a ≤ β * I₁.inner a a :=
      le_trans hupp2 (mul_le_mul_of_nonneg_right hβ_ge2 hI1)
    nlinarith

end AuxInnerInterp

/-! ### 2. Continuous family of `B_τ`-orthogonal projections via Gram matrix -/

section GramProjection

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}

private lemma gluedL2Inner_symm (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (u v : Aux n × d.glued.W) :
    gluedL2Inner d hL2 I u v = gluedL2Inner d hL2 I v u := by
  unfold gluedL2Inner
  rw [I.symm, d.inner_symm]

private lemma gluedL2Inner_add_left (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (u₁ u₂ v : Aux n × d.glued.W) :
    gluedL2Inner d hL2 I (u₁ + u₂) v =
      gluedL2Inner d hL2 I u₁ v + gluedL2Inner d hL2 I u₂ v := by
  have hsum : (⟨(u₁ + u₂).2, hL2.symm ▸ Submodule.mem_top⟩ : d.L2Sub) =
      ⟨u₁.2, hL2.symm ▸ Submodule.mem_top⟩ + ⟨u₂.2, hL2.symm ▸ Submodule.mem_top⟩ := by
    ext; rfl
  simp only [gluedL2Inner, Prod.fst_add, map_add, LinearMap.add_apply, hsum]
  ring

private lemma gluedL2Inner_smul_left (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (c : ℝ) (u v : Aux n × d.glued.W) :
    gluedL2Inner d hL2 I (c • u) v = c * gluedL2Inner d hL2 I u v := by
  have hsm : (⟨(c • u).2, hL2.symm ▸ Submodule.mem_top⟩ : d.L2Sub) =
      c • ⟨u.2, hL2.symm ▸ Submodule.mem_top⟩ := by
    ext; rfl
  simp only [gluedL2Inner, Prod.smul_fst, _root_.map_smul, LinearMap.smul_apply, smul_eq_mul, hsm]
  ring

private lemma gluedL2Inner_sub_left (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (u₁ u₂ v : Aux n × d.glued.W) :
    gluedL2Inner d hL2 I (u₁ - u₂) v =
      gluedL2Inner d hL2 I u₁ v - gluedL2Inner d hL2 I u₂ v := by
  rw [sub_eq_add_neg, gluedL2Inner_add_left, ← neg_one_smul ℝ u₂, gluedL2Inner_smul_left]
  ring

private lemma gluedL2Inner_sub_right (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (u v₁ v₂ : Aux n × d.glued.W) :
    gluedL2Inner d hL2 I u (v₁ - v₂) =
      gluedL2Inner d hL2 I u v₁ - gluedL2Inner d hL2 I u v₂ := by
  rw [gluedL2Inner_symm, gluedL2Inner_sub_left, gluedL2Inner_symm, gluedL2Inner_symm d hL2 I v₂ u]

private lemma gluedL2Inner_nonneg (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (u : Aux n × d.glued.W) :
    0 ≤ gluedL2Inner d hL2 I u u :=
  add_nonneg (I.nonneg u.1) (d.inner_nonneg _)

private lemma gluedL2Inner_pos (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (u : Aux n × d.glued.W) :
    gluedL2Inner d hL2 I u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have h1 : 0 ≤ I.inner u.1 u.1 := I.nonneg u.1
    have h2 : 0 ≤ d.inner ⟨u.2, hL2.symm ▸ Submodule.mem_top⟩
        ⟨u.2, hL2.symm ▸ Submodule.mem_top⟩ := d.inner_nonneg _
    have hu1 : I.inner u.1 u.1 = 0 := by unfold gluedL2Inner at h; linarith
    have hu2 : d.inner ⟨u.2, hL2.symm ▸ Submodule.mem_top⟩
        ⟨u.2, hL2.symm ▸ Submodule.mem_top⟩ = 0 := by unfold gluedL2Inner at h; linarith
    exact Prod.ext ((I.pos u.1).mp hu1) (congrArg Subtype.val ((d.inner_pos _).mp hu2))
  · rintro rfl
    have h1 : I.inner 0 0 = 0 := (I.pos 0).mpr rfl
    have h2 : d.inner ⟨0, hL2.symm ▸ Submodule.mem_top⟩
        ⟨0, hL2.symm ▸ Submodule.mem_top⟩ = 0 :=
      (d.inner_pos ⟨0, hL2.symm ▸ Submodule.mem_top⟩).mpr (Subtype.ext rfl)
    simp [gluedL2Inner, h1, h2]

private lemma gluedL2Inner_sum_left {ι : Type*} (s : Finset ι)
    (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (f : ι → Aux n × d.glued.W) (v : Aux n × d.glued.W) :
    gluedL2Inner d hL2 I (∑ i ∈ s, f i) v = ∑ i ∈ s, gluedL2Inner d hL2 I (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 := gluedL2Inner_smul_left d hL2 I 0 0 v
    simpa using h0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, gluedL2Inner_add_left, ih, Finset.sum_insert ha]

private lemma gluedL2Inner_interp (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I₁ I₂ : AuxInnerProduct n) (τ : Interval) (u v : Aux n × d.glued.W) :
    gluedL2Inner d hL2 (interpAuxInner I₁ I₂ τ) u v =
      (1 - τ.val) * gluedL2Inner d hL2 I₁ u v + τ.val * gluedL2Inner d hL2 I₂ u v := by
  simp only [gluedL2Inner, interpAuxInner, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

private lemma gluedL2NormSq_interp_equiv (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I₁ I₂ : AuxInnerProduct n) {α β : ℝ} (hα1 : α ≤ 1) (hβ1 : 1 ≤ β)
    (hI : ∀ (τ : Interval) (a : Aux n),
      α * I₁.inner a a ≤ (interpAuxInner I₁ I₂ τ).inner a a ∧
      (interpAuxInner I₁ I₂ τ).inner a a ≤ β * I₁.inner a a)
    (τ : Interval) (v : Aux n × d.glued.W) :
    α * gluedL2NormSq d hL2 I₁ v ≤ gluedL2NormSq d hL2 (interpAuxInner I₁ I₂ τ) v ∧
    gluedL2NormSq d hL2 (interpAuxInner I₁ I₂ τ) v ≤ β * gluedL2NormSq d hL2 I₁ v := by
  have hd : 0 ≤ d.inner ⟨v.2, hL2.symm ▸ Submodule.mem_top⟩ ⟨v.2, hL2.symm ▸ Submodule.mem_top⟩ :=
    d.inner_nonneg _
  have hIa := hI τ v.1
  unfold gluedL2NormSq gluedL2Inner
  constructor <;> nlinarith

/-- Gram matrix of a finite basis `b` of `stabilizedKernel d.glued.op L₃` under `gluedL2Inner`. -/
private def gramMatrix (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (L₃ : Aux n →ₗ[ℝ] d.glued.Y) (I : AuxInnerProduct n) {r : ℕ}
    (b : Basis (Fin r) ℝ (stabilizedKernel d.glued.op L₃)) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => gluedL2Inner d hL2 I (b i).val (b j).val

private lemma gramMatrix_det_ne_zero (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (L₃ : Aux n →ₗ[ℝ] d.glued.Y) (I : AuxInnerProduct n) {r : ℕ}
    (b : Basis (Fin r) ℝ (stabilizedKernel d.glued.op L₃)) :
    (gramMatrix d hL2 L₃ I b).det ≠ 0 := by
  set G := gramMatrix d hL2 L₃ I b
  have hinj : Function.Injective (Matrix.mulVecLin G) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    let z : stabilizedKernel d.glued.op L₃ := ∑ j, c j • b j
    have hzval : z.val = ∑ j, c j • (b j).val := by
      rw [Submodule.coe_sum]
      exact Finset.sum_congr rfl fun j _ => rfl
    have hzz : gluedL2Inner d hL2 I z.val z.val = 0 := by
      rw [hzval, gluedL2Inner_sum_left]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [gluedL2Inner_smul_left, gluedL2Inner_symm, gluedL2Inner_sum_left]
      have hrow : (∑ j, gluedL2Inner d hL2 I (c j • (b j).val) (b i).val) = (G.mulVec c) i := by
        simp only [Matrix.mulVec, dotProduct, G, gramMatrix, Matrix.of_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [gluedL2Inner_smul_left, gluedL2Inner_symm]
        ring
      rw [hrow]
      have hi : (G.mulVec c) i = 0 := congrFun hc i
      rw [hi, mul_zero]
    have hz0 : z = 0 := Subtype.ext ((gluedL2Inner_pos d hL2 I z.val).mp hzz)
    have hrepr := congrArg b.repr hz0
    funext i
    have hi := congrFun (congrArg DFunLike.coe hrepr) i
    simpa [z, map_sum, map_smul, Finsupp.coe_finset_sum, Finsupp.coe_smul,
      Finsupp.single_apply] using hi
  have hunit : IsUnit (Matrix.toLin' G).det :=
    LinearEquiv.isUnit_det' (LinearEquiv.ofBijective (Matrix.toLin' G)
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩)
  rw [LinearMap.det_toLin'] at hunit
  exact hunit.ne_zero

/-- Explicit `B_I`-orthogonal projection onto `stabilizedKernel d.glued.op L₃` via the inverse
Gram matrix of `b`. -/
private def gramProj (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (L₃ : Aux n →ₗ[ℝ] d.glued.Y) (I : AuxInnerProduct n) {r : ℕ}
    (b : Basis (Fin r) ℝ (stabilizedKernel d.glued.op L₃)) :
    (Aux n × d.glued.W) →ₗ[ℝ] stabilizedKernel d.glued.op L₃ where
  toFun v :=
    ∑ j : Fin r,
      ((gramMatrix d hL2 L₃ I b)⁻¹.mulVec (fun i => gluedL2Inner d hL2 I v (b i).val) j) • b j
  map_add' u v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_smul]
    congr 1
    have hr : (fun i => gluedL2Inner d hL2 I (u + v) (b i).val) =
        (fun i => gluedL2Inner d hL2 I u (b i).val) +
        (fun i => gluedL2Inner d hL2 I v (b i).val) := by
      funext i
      exact gluedL2Inner_add_left d hL2 I u v (b i).val
    rw [hr, Matrix.mulVec_add, Pi.add_apply]
  map_smul' c v := by
    simp only [RingHom.id_apply, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hr : (fun i => gluedL2Inner d hL2 I (c • v) (b i).val) =
        c • (fun i => gluedL2Inner d hL2 I v (b i).val) := by
      funext i
      exact gluedL2Inner_smul_left d hL2 I c v (b i).val
    rw [hr, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

private lemma gramProj_ortho (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (L₃ : Aux n →ₗ[ℝ] d.glued.Y) (I : AuxInnerProduct n) {r : ℕ}
    (b : Basis (Fin r) ℝ (stabilizedKernel d.glued.op L₃))
    (v : Aux n × d.glued.W) (z : stabilizedKernel d.glued.op L₃) :
    gluedL2Inner d hL2 I (v - (gramProj d hL2 L₃ I b v).val) z.val = 0 := by
  set G := gramMatrix d hL2 L₃ I b
  have hGdet : IsUnit G.det := isUnit_iff_ne_zero.mpr (gramMatrix_det_ne_zero d hL2 L₃ I b)
  have hbasis : ∀ i : Fin r,
      gluedL2Inner d hL2 I (v - (gramProj d hL2 L₃ I b v).val) (b i).val = 0 := by
    intro i
    rw [gluedL2Inner_sub_left]
    let rhs : Fin r → ℝ := fun k => gluedL2Inner d hL2 I v (b k).val
    have hproj_val : (gramProj d hL2 L₃ I b v).val =
        ∑ j : Fin r, (G⁻¹.mulVec rhs j) • (b j).val := by
      simp only [gramProj, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun _ _ => rfl
    rw [hproj_val, gluedL2Inner_sum_left]
    have hcalc : (∑ j : Fin r, gluedL2Inner d hL2 I ((G⁻¹.mulVec rhs j) • (b j).val) (b i).val) =
        (G.mulVec (G⁻¹.mulVec rhs)) i := by
      simp only [Matrix.mulVec, dotProduct, G, gramMatrix, Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [gluedL2Inner_smul_left, gluedL2Inner_symm]
      ring
    rw [hcalc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hGdet, Matrix.one_mulVec]
    exact sub_self (rhs i)
  have hz : z.val = ∑ i : Fin r, (b.repr z i) • (b i).val := by
    have h1 : z = ∑ i : Fin r, (b.repr z i) • b i := (b.sum_repr z).symm
    conv_lhs => rw [h1]
    rw [Submodule.coe_sum]
    exact Finset.sum_congr rfl fun _ _ => rfl
  rw [gluedL2Inner_symm, hz, gluedL2Inner_sum_left]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [gluedL2Inner_smul_left, gluedL2Inner_symm, hbasis i, mul_zero]

private lemma gramProj_unique (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (L₃ : Aux n →ₗ[ℝ] d.glued.Y) (I : AuxInnerProduct n) {r : ℕ}
    (b : Basis (Fin r) ℝ (stabilizedKernel d.glued.op L₃))
    (v : Aux n × d.glued.W) (w : stabilizedKernel d.glued.op L₃)
    (hw : ∀ z : stabilizedKernel d.glued.op L₃, gluedL2Inner d hL2 I (v - w.val) z.val = 0) :
    gramProj d hL2 L₃ I b v = w := by
  let diff : stabilizedKernel d.glued.op L₃ := gramProj d hL2 L₃ I b v - w
  have h1 := gramProj_ortho d hL2 L₃ I b v diff
  have h2 := hw diff
  have hdiff : gluedL2Inner d hL2 I diff.val diff.val = 0 := by
    have hsub : (v - w.val) - (v - (gramProj d hL2 L₃ I b v).val) = diff.val := by
      change (v - w.val) - (v - (gramProj d hL2 L₃ I b v).val) =
        (gramProj d hL2 L₃ I b v).val - w.val
      abel
    calc gluedL2Inner d hL2 I diff.val diff.val
        = gluedL2Inner d hL2 I ((v - w.val) - (v - (gramProj d hL2 L₃ I b v).val)) diff.val := by
            rw [hsub]
      _ = gluedL2Inner d hL2 I (v - w.val) diff.val -
            gluedL2Inner d hL2 I (v - (gramProj d hL2 L₃ I b v).val) diff.val :=
            gluedL2Inner_sub_left d hL2 I _ _ _
      _ = 0 := by rw [h2, h1, sub_self]
  have hd0 : diff = 0 := Subtype.ext ((gluedL2Inner_pos d hL2 I diff.val).mp hdiff)
  exact sub_eq_zero.mp hd0

private lemma gramProj_pythagoras (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (L₃ : Aux n →ₗ[ℝ] d.glued.Y) (I : AuxInnerProduct n) {r : ℕ}
    (b : Basis (Fin r) ℝ (stabilizedKernel d.glued.op L₃))
    (v : Aux n × d.glued.W) (z : stabilizedKernel d.glued.op L₃) :
    gluedL2NormSq d hL2 I (v - z.val) =
      gluedL2NormSq d hL2 I (v - (gramProj d hL2 L₃ I b v).val) +
      gluedL2NormSq d hL2 I ((gramProj d hL2 L₃ I b v).val - z.val) := by
  set p := gramProj d hL2 L₃ I b v
  have hsplit : v - z.val = (v - p.val) + (p.val - z.val) := by abel
  have horth : gluedL2Inner d hL2 I (v - p.val) (p.val - z.val) = 0 :=
    gramProj_ortho d hL2 L₃ I b v (p - z)
  unfold gluedL2NormSq
  rw [hsplit, gluedL2Inner_add_left, gluedL2Inner_symm d hL2 I (v - p.val),
    gluedL2Inner_add_left, gluedL2Inner_symm d hL2 I (p.val - z.val) ((v - p.val) + (p.val - z.val)),
    gluedL2Inner_add_left, gluedL2Inner_symm d hL2 I (p.val - z.val) (v - p.val), horth]
  ring

private lemma continuous_gramProj_apply (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (L₃ : Aux n →ₗ[ℝ] d.glued.Y) (I₁ I₂ : AuxInnerProduct n) {r : ℕ}
    (b : Basis (Fin r) ℝ (stabilizedKernel d.glued.op L₃)) (v : Aux n × d.glued.W) :
    Continuous (fun τ : Interval => gramProj d hL2 L₃ (interpAuxInner I₁ I₂ τ) b v) := by
  let G : Interval → Matrix (Fin r) (Fin r) ℝ :=
    fun τ => gramMatrix d hL2 L₃ (interpAuxInner I₁ I₂ τ) b
  have hG_cont : Continuous G := by
    rw [continuous_pi_iff]
    intro i
    rw [continuous_pi_iff]
    intro j
    have hij : (fun τ : Interval => G τ i j) = fun τ =>
        (1 - τ.val) * gluedL2Inner d hL2 I₁ (b i).val (b j).val +
        τ.val * gluedL2Inner d hL2 I₂ (b i).val (b j).val := by
      funext τ
      exact gluedL2Inner_interp d hL2 I₁ I₂ τ (b i).val (b j).val
    rw [hij]
    exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  have hGinv_cont : Continuous (fun τ : Interval => (G τ)⁻¹) := by
    have hinv_eq : (fun τ : Interval => (G τ)⁻¹) =
        fun τ => (G τ).det⁻¹ • (G τ).adjugate := by
      funext τ
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hinv_eq]
    exact (hG_cont.matrix_det.inv₀ fun τ =>
      gramMatrix_det_ne_zero d hL2 L₃ (interpAuxInner I₁ I₂ τ) b).smul hG_cont.matrix_adjugate
  have hrhs_cont : Continuous (fun τ : Interval =>
      fun i : Fin r => gluedL2Inner d hL2 (interpAuxInner I₁ I₂ τ) v (b i).val) := by
    rw [continuous_pi_iff]
    intro i
    have hi : (fun τ : Interval => gluedL2Inner d hL2 (interpAuxInner I₁ I₂ τ) v (b i).val) =
        fun τ => (1 - τ.val) * gluedL2Inner d hL2 I₁ v (b i).val +
          τ.val * gluedL2Inner d hL2 I₂ v (b i).val := by
      funext τ
      exact gluedL2Inner_interp d hL2 I₁ I₂ τ v (b i).val
    rw [hi]
    exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  change Continuous (fun τ : Interval =>
    ∑ j : Fin r,
      ((G τ)⁻¹.mulVec (fun i => gluedL2Inner d hL2 (interpAuxInner I₁ I₂ τ) v (b i).val) j) • b j)
  refine continuous_finset_sum Finset.univ fun j _ => ?_
  have hcoeff : Continuous (fun τ : Interval =>
      (G τ)⁻¹.mulVec (fun i => gluedL2Inner d hL2 (interpAuxInner I₁ I₂ τ) v (b i).val) j) := by
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finset_sum Finset.univ fun i _ => ?_
    exact (((continuous_apply i).comp ((continuous_apply j).comp hGinv_cont)).mul
      ((continuous_apply i).comp hrhs_cont))
  exact hcoeff.smul continuous_const

/-- A pointwise-continuous family of linear maps from a finite-dimensional normed space is
continuous in operator norm. -/
private lemma continuous_clm_of_finiteDimensional {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {X : Type*} [TopologicalSpace X]
    (γ : X → (E →L[ℝ] F)) (hpt : ∀ e : E, Continuous (fun x => γ x e)) :
    Continuous γ := by
  let b := Module.finBasis ℝ E
  have hsum : γ = fun x =>
      ∑ i, (b.coord i).toContinuousLinearMap.smulRight (γ x (b i)) := by
    funext x
    ext v
    simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap']
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    rfl
  rw [hsum]
  refine continuous_finset_sum _ fun i _ => ?_
  exact (ContinuousLinearMap.smulRightL ℝ E F (b.coord i).toContinuousLinearMap).continuous.comp
    (hpt (b i))

end GramProjection

/-! ### 3. Main reduction: `FloerGluingLinearSurj → FloerGluingInnerIndep` -/

/-- Determinant of `joinedFrame κ₂ k₁ k₂` relative to `joinedFrame κ₁ k₁ k₂`. -/
private lemma joinedFrame_det_equiv {A B C : Type}
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup C] [Module ℝ C] [FiniteDimensional ℝ C]
    (κ₁ κ₂ : (A × B) ≃ₗ[ℝ] C) (k₁ : DetFrame.Frame A) (k₂ : DetFrame.Frame B) :
    (joinedFrame κ₂ k₁ k₂).det (joinedFrame κ₁ k₁ k₂) =
      LinearMap.det (κ₂.symm.toLinearMap ∘ₗ κ₁.toLinearMap) := by
  have hpush : ∀ κ : (A × B) ≃ₗ[ℝ] C,
      joinedFrame κ k₁ k₂ = DetFrame.push (joinedFrame (LinearEquiv.refl ℝ (A × B)) k₁ k₂) κ := by
    intro κ
    ext i
    unfold joinedFrame DetFrame.push
    simp only [Basis.reindex_apply, Basis.map_apply, Equiv.symm_trans_apply, finCongr_symm,
      finCongr_apply, LinearEquiv.refl_apply]
    rfl
  rw [hpush κ₂, hpush κ₁, det_push_push]

set_option maxHeartbeats 800000 in
/-- Auxiliary inner product independence reduced to `FloerGluingLinearSurj`. -/
theorem inner_indep_of_surj (hSurj : FloerGluingLinearSurj) : FloerGluingInnerIndep := by
  intro hFormula hPreglue hLinear T p q r k δ m₁ m₂ hm A C₁ C₂ I₁ I₂ M
  obtain ⟨α, β, hα_pos, hα1, hβ1, hI_equiv⟩ := interpAuxInner_equiv I₁ I₂
  obtain ⟨c, L_low, hc_pos, hL_low⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.L2Lower.proved
      m₁ m₂ hm A C₁ C₂ I₁
  let ε : ℝ := (α / (2 * β)) * c
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hε_pos : 0 < ε := mul_pos (div_pos hα_pos (by linarith)) hc_pos
  obtain ⟨L_surj, hL_surj⟩ := hSurj m₁ m₂ hm A C₁ C₂ I₁ ε hε_pos
  obtain ⟨L_pre, hL_pre⟩ := hPreglue.1 m₁ m₂ hm A
  obtain ⟨L_lin, hL_lin⟩ := hLinear m₁ m₂ hm A C₁ C₂ I₁
  let L : ℝ := max M (max L_pre (max L_lin (max L_low L_surj)))
  have hM : M ≤ L := le_max_left _ _
  have hpre : L_pre ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
  have hlin : L_lin ≤ L :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hlow : L_low ≤ L :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hsurj : L_surj ≤ L :=
    le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  obtain ⟨d, hd, hL2⟩ := hL_pre L hpre
  obtain ⟨S₁, κ₁, hM₁, hG₁⟩ := hL_lin L d hd hL2 hlin
  -- Unpack `S₁.Matches C₁ C₂ I₁` cleanly by destructuring `S₁`
  rcases S₁ with ⟨n₁, n₂, L₁, L₂, L₃, surj₁, surj₂, surj₃, away₁, away₂, away₃,
    e, e_apply, Λ_glued, innerF, innerF_symm, innerF_nonneg, innerF_pos,
    kernel_le, proj, proj_mem, proj_ortho⟩
  rcases hM₁ with ⟨hn₁, hn₂, hL₁_eq, hL₂_eq, hIF_eq⟩
  dsimp only at hn₁ hn₂ hL₁_eq hL₂_eq hIF_eq κ₁ hG₁
  subst hn₁ hn₂
  cases eq_of_heq hL₁_eq
  cases eq_of_heq hL₂_eq
  cases eq_of_heq hIF_eq
  let S₁ : FloerStabilization d :=
    ⟨C₁.n, C₂.n, C₁.L, C₂.L, L₃, surj₁, surj₂, surj₃, away₁, away₂, away₃,
      e, e_apply, Λ_glued, I₁.inner, innerF_symm, innerF_nonneg, innerF_pos,
      kernel_le, proj, proj_mem, proj_ortho⟩
  have hGluedStab : IsGluedStab d C₁ C₂ L₃ e := ⟨away₃, e_apply, Λ_glued⟩
  have hApprox := (hL_surj L d hd hL2 hsurj L₃ e hGluedStab).2
  have hLower := hL_low L d hd hL2 hlow e e_apply
  -- Finite-dimensional kernel spaces
  haveI : FiniteDimensional ℝ (stabilizedKernel m₁.op C₁.L) :=
    stabilized_finite m₁.op C₁.L m₁.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel m₂.op C₂.L) :=
    stabilized_finite m₂.op C₂.L m₂.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel d.glued.op L₃) :=
    stabilized_finite d.glued.op L₃ d.glued.fredholm
  let b := Module.finBasis ℝ (stabilizedKernel d.glued.op L₃)
  -- Linear pregluing map `P : K₁ × K₂ → Aux (C₁.n + C₂.n) × d.glued.W`
  let P : (stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L) →ₗ[ℝ]
      (Aux (C₁.n + C₂.n) × d.glued.W) :=
    { toFun := fun x => d.preglueKernel e C₁.L C₂.L x
      map_add' := fun x y => by
        simp only [FloerGluingDiagram.preglueKernel]
        apply Prod.ext
        · change e.toLinearMap (x.1.val.1 + y.1.val.1, x.2.val.1 + y.2.val.1) =
            e.toLinearMap (x.1.val.1, x.2.val.1) + e.toLinearMap (y.1.val.1, y.2.val.1)
          rw [← map_add]; rfl
        · change d.preglue (x.1.val.2 + y.1.val.2, x.2.val.2 + y.2.val.2) =
            d.preglue (x.1.val.2, x.2.val.2) + d.preglue (y.1.val.2, y.2.val.2)
          rw [← map_add]; rfl
      map_smul' := fun s x => by
        simp only [FloerGluingDiagram.preglueKernel, RingHom.id_apply]
        apply Prod.ext
        · change e.toLinearMap (s • x.1.val.1, s • x.2.val.1) =
            s • e.toLinearMap (x.1.val.1, x.2.val.1)
          rw [← map_smul]; rfl
        · change d.preglue (s • x.1.val.2, s • x.2.val.2) =
            s • d.preglue (x.1.val.2, x.2.val.2)
          rw [← map_smul]; rfl }
  -- Path `γ : Interval → (K₁ × K₂ →L[ℝ] K₃)`
  let γ : Interval →
      ((stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L) →L[ℝ]
        stabilizedKernel d.glued.op L₃) :=
    fun τ => ((gramProj d hL2 L₃ (interpAuxInner I₁ I₂ τ) b).comp P).toContinuousLinearMap
  have hγ_cont : Continuous γ :=
    continuous_clm_of_finiteDimensional γ fun x =>
      continuous_gramProj_apply d hL2 L₃ I₁ I₂ b (P x)
  have hfinrank : Module.finrank ℝ (stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L) =
      Module.finrank ℝ (stabilizedKernel d.glued.op L₃) := κ₁.finrank_eq
  have hγ_bij : ∀ τ : Interval, Function.Bijective (γ τ) := by
    intro τ
    have hinj : Function.Injective (γ τ).toLinearMap := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      by_contra hx0
      have hnx : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
      obtain ⟨z, hz⟩ := hApprox x
      have hlow_x : c * ‖x‖ ^ 2 ≤ gluedL2NormSq d hL2 I₁ (P x) := hLower x
      have heq_px := gluedL2NormSq_interp_equiv d hL2 I₁ I₂ hα1 hβ1 hI_equiv τ (P x)
      have heq_diff := gluedL2NormSq_interp_equiv d hL2 I₁ I₂ hα1 hβ1 hI_equiv τ (P x - z.val)
      have hpyth := gramProj_pythagoras d hL2 L₃ (interpAuxInner I₁ I₂ τ) b (P x) z
      have hproj0 : gramProj d hL2 L₃ (interpAuxInner I₁ I₂ τ) b (P x) = 0 := hx
      have hnorm_p : gluedL2NormSq d hL2 (interpAuxInner I₁ I₂ τ)
          (P x - (gramProj d hL2 L₃ (interpAuxInner I₁ I₂ τ) b (P x)).val) =
          gluedL2NormSq d hL2 (interpAuxInner I₁ I₂ τ) (P x) := by
        rw [hproj0, Submodule.coe_zero, sub_zero]
      have hle_pyth : gluedL2NormSq d hL2 (interpAuxInner I₁ I₂ τ) (P x) ≤
          gluedL2NormSq d hL2 (interpAuxInner I₁ I₂ τ) (P x - z.val) := by
        rw [← hnorm_p]
        have hnonneg : 0 ≤ gluedL2NormSq d hL2 (interpAuxInner I₁ I₂ τ)
            ((gramProj d hL2 L₃ (interpAuxInner I₁ I₂ τ) b (P x)).val - z.val) :=
          gluedL2Inner_nonneg d hL2 _ _
        linarith
      have hupper : gluedL2NormSq d hL2 (interpAuxInner I₁ I₂ τ) (P x - z.val) ≤
          (α / 2) * (c * ‖x‖ ^ 2) := by
        calc gluedL2NormSq d hL2 (interpAuxInner I₁ I₂ τ) (P x - z.val)
            ≤ β * gluedL2NormSq d hL2 I₁ (P x - z.val) := heq_diff.2
          _ ≤ β * (ε * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hz hβ_pos.le
          _ = (α / 2) * (c * ‖x‖ ^ 2) := by
              dsimp only [ε]
              field_simp [hβ_pos.ne']
              ring
      have hlower : α * (c * ‖x‖ ^ 2) ≤ gluedL2NormSq d hL2 (interpAuxInner I₁ I₂ τ) (P x) :=
        le_trans (mul_le_mul_of_nonneg_left hlow_x hα_pos.le) heq_px.1
      have hpos_acx : 0 < α * (c * ‖x‖ ^ 2) := mul_pos hα_pos (mul_pos hc_pos hnx)
      linarith
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hinj⟩
  -- Endpoint `τ = 0`: `γ 0 = κ₁`
  have hI_zero : interpAuxInner I₁ I₂ ⟨0, by norm_num⟩ = I₁ := by
    cases I₁
    simp only [interpAuxInner]
    congr 1
    ext a b
    simp
  have hI_one : interpAuxInner I₁ I₂ ⟨1, Set.right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)⟩ = I₂ := by
    cases I₂
    simp only [interpAuxInner]
    congr 1
    ext a b
    simp
  let f : (stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L) ≃L[ℝ]
      stabilizedKernel d.glued.op L₃ := κ₁.toContinuousLinearEquiv
  have hγ0 : γ ⟨0, by norm_num⟩ = f.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
    change (gramProj d hL2 L₃ (interpAuxInner I₁ I₂ ⟨0, by norm_num⟩) b (P x) :
      Aux (C₁.n + C₂.n) × d.glued.W) = (κ₁ x).val
    rw [hI_zero]
    have huniq := gramProj_unique d hL2 L₃ I₁ b (P x) (κ₁ x) fun z => by
      have hgx : (κ₁ x).val = proj (P x) := hG₁ x
      rw [hgx]
      exact proj_ortho x z
    exact congrArg Subtype.val huniq
  -- Endpoint `τ = 1`: build `κ₂` and `S₂`
  let κ₂ : (stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L) ≃ₗ[ℝ]
      stabilizedKernel d.glued.op L₃ :=
    LinearEquiv.ofBijective
      (γ ⟨1, Set.right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)⟩).toLinearMap
      (hγ_bij ⟨1, Set.right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)⟩)
  let g : (stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L) ≃L[ℝ]
      stabilizedKernel d.glued.op L₃ := κ₂.toContinuousLinearEquiv
  have hγ1 : γ ⟨1, Set.right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)⟩ =
      g.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun x => rfl
  have hdet_pos : 0 < LinearMap.det (κ₁.symm.toLinearMap ∘ₗ κ₂.toLinearMap) :=
    det_pos_of_path f g γ hγ_cont hγ_bij hγ0 hγ1
  let proj₂ : (Aux (C₁.n + C₂.n) × d.glued.W) →ₗ[ℝ] (Aux (C₁.n + C₂.n) × d.glued.W) :=
    (LinearMap.ker (stabilizedValue d.glued.op L₃)).subtype.comp (gramProj d hL2 L₃ I₂ b)
  let S₂ : FloerStabilization d :=
    { n₁ := C₁.n
      n₂ := C₂.n
      L₁ := C₁.L
      L₂ := C₂.L
      L₃ := L₃
      surj₁ := surj₁
      surj₂ := surj₂
      surj₃ := surj₃
      away₁ := away₁
      away₂ := away₂
      away₃ := away₃
      e := e
      e_apply := e_apply
      Λ_glued := Λ_glued
      innerF := I₂.inner
      innerF_symm := I₂.symm
      innerF_nonneg := I₂.nonneg
      innerF_pos := I₂.pos
      kernel_le := kernel_le
      proj := proj₂
      proj_mem := fun x => (gramProj d hL2 L₃ I₂ b (P x)).property
      proj_ortho := fun x z => gramProj_ortho d hL2 L₃ I₂ b (P x) z }
  have hG₂ : S₂.Glued κ₂ := by
    intro x
    change (gramProj d hL2 L₃ (interpAuxInner I₁ I₂
      ⟨1, Set.right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)⟩) b (P x)).val =
      (gramProj d hL2 L₃ I₂ b (P x)).val
    rw [hI_one]
  obtain ⟨Φ₁, hΦ₁, _⟩ := hFormula d S₁ κ₁
  obtain ⟨Φ₂, hΦ₂, huniq₂⟩ := hFormula d S₂ κ₂
  have hdet_rev : 0 < LinearMap.det (κ₂.symm.toLinearMap ∘ₗ κ₁.toLinearMap) :=
    det_symm_comp_pos κ₁ κ₂ hdet_pos
  have hΦ₁_for_S₂ : FloerGluingFormula d S₂ κ₂ Φ₁ := by
    intro k₁ f₁ k₂ f₂ x₁ x₂
    have hframe := stabilizationScalar_symm_one_frameChange d.glued.op d.glued.fredholm L₃ surj₃
      (joinedFrame κ₁ k₁ k₂) (joinedFrame κ₂ k₁ k₂)
      (joinedFrame e f₁ f₂) (joinedFrame e f₁ f₂)
    have hker_det : (joinedFrame κ₂ k₁ k₂).det (joinedFrame κ₁ k₁ k₂) =
        LinearMap.det (κ₂.symm.toLinearMap ∘ₗ κ₁.toLinearMap) :=
      joinedFrame_det_equiv κ₁ κ₂ k₁ k₂
    have haux_det : (joinedFrame e f₁ f₂).det (joinedFrame e f₁ f₂) = 1 := Basis.det_self _
    have hc_pos : 0 < ((joinedFrame κ₂ k₁ k₂).det (joinedFrame κ₁ k₁ k₂) *
        (joinedFrame e f₁ f₂).det (joinedFrame e f₁ f₂))⁻¹ := by
      rw [hker_det, haux_det, mul_one]
      exact inv_pos.mpr hdet_rev
    dsimp only [S₂]
    rw [hframe, (Φ₁ (x₁ ⊗ₜ[ℤ] x₂)).property.1 _ _ hc_pos]
    exact hΦ₁ k₁ f₁ k₂ f₂ x₁ x₂
  have hEqΦ : Φ₁ = Φ₂ := huniq₂ Φ₁ hΦ₁_for_S₂
  exact ⟨L, d, S₁, S₂, κ₁, κ₂, Φ₁, Φ₂, hM, hd, hL2,
    ⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩, hG₁, hΦ₁,
    ⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩, hG₂, hΦ₂, hEqΦ⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Inner

end
