import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bounded Hölder classes `C^{m,α}` on the plane

`HC α m f C` says that all partial derivatives of `f` up to order `m` are bounded by `C` and
`α`-Hölder with constant `C`. The classes are closed under products, composition with smooth
maps and rescaling, with explicit dependence on the bounds.
-/

noncomputable section
open Set Metric
open scoped ContDiff

namespace ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth

variable {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The partial derivative in the direction `e`. -/
def pd (e : ℂ) (f : ℂ → G) : ℂ → G := fun z => fderiv ℝ f z e

/-- Bounded by `C` and `α`-Hölder with constant `C`. -/
structure HolBd (α : ℝ) (f : ℂ → G) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  bound : ∀ z, ‖f z‖ ≤ C
  holder : ∀ z w, ‖f z - f w‖ ≤ C * ‖z - w‖ ^ α

/-- All partial derivatives up to order `m` satisfy `HolBd α · C`. -/
def HC (α : ℝ) : ℕ → (ℂ → G) → ℝ → Prop
  | 0, f, C => HolBd α f C
  | m + 1, f, C => HolBd α f C ∧ Differentiable ℝ f ∧ HC α m (pd 1 f) C ∧ HC α m (pd Complex.I f) C

variable {α : ℝ}

theorem HolBd.mono {f : ℂ → G} {C D : ℝ} (h : HolBd α f C) (hCD : C ≤ D) : HolBd α f D :=
  ⟨h.nonneg.trans hCD, fun z => (h.bound z).trans hCD, fun z w =>
    (h.holder z w).trans (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg (norm_nonneg _) _))⟩

theorem HC.holBd {m : ℕ} {f : ℂ → G} {C : ℝ} (h : HC α m f C) : HolBd α f C := by
  cases m with
  | zero => exact h
  | succ m => exact h.1

theorem HC.mono {m : ℕ} {f : ℂ → G} {C D : ℝ} (h : HC α m f C) (hCD : C ≤ D) : HC α m f D := by
  induction m generalizing f with
  | zero => exact HolBd.mono h hCD
  | succ m ih => exact ⟨h.1.mono hCD, h.2.1, ih h.2.2.1, ih h.2.2.2⟩

theorem HC.pred {m : ℕ} {f : ℂ → G} {C : ℝ} (h : HC α (m + 1) f C) : HC α m f C := by
  induction m generalizing f with
  | zero => exact h.1
  | succ m ih => exact ⟨h.1, h.2.1, ih h.2.2.1, ih h.2.2.2⟩

theorem holBd_const (c : G) : HolBd α (fun _ : ℂ => c) ‖c‖ :=
  ⟨norm_nonneg _, fun _ => le_rfl, fun z w => by
    rw [sub_self, norm_zero]
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)⟩

theorem pd_const (e : ℂ) (c : G) : pd e (fun _ : ℂ => c) = fun _ => 0 := by
  funext z
  simp [pd]

theorem HC.zero (m : ℕ) {C : ℝ} (hC : 0 ≤ C) : HC α m (fun _ : ℂ => (0 : G)) C := by
  have h0 : HolBd α (fun _ : ℂ => (0 : G)) C :=
    (holBd_const (0 : G)).mono (by simpa using hC)
  induction m with
  | zero => exact h0
  | succ m ih =>
    refine ⟨h0, differentiable_const _, ?_, ?_⟩ <;> rw [pd_const] <;> exact ih

theorem HC.const (m : ℕ) (c : G) : HC α m (fun _ : ℂ => c) ‖c‖ := by
  cases m with
  | zero => exact holBd_const c
  | succ m =>
    refine ⟨holBd_const c, differentiable_const _, ?_, ?_⟩ <;> rw [pd_const] <;>
      exact HC.zero m (norm_nonneg _)

theorem HolBd.add {f g : ℂ → G} {C D : ℝ} (hf : HolBd α f C) (hg : HolBd α g D) :
    HolBd α (fun z => f z + g z) (C + D) := by
  refine ⟨add_nonneg hf.nonneg hg.nonneg,
    fun z => (norm_add_le _ _).trans (add_le_add (hf.bound z) (hg.bound z)), fun z w => ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf.holder z w) (hg.holder z w))

theorem pd_add (e : ℂ) {f g : ℂ → G} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    pd e (fun z => f z + g z) = fun z => pd e f z + pd e g z := by
  funext z
  simp only [pd]
  rw [fderiv_add (hf z) (hg z)]
  rfl

theorem HC.add {m : ℕ} {f g : ℂ → G} {C D : ℝ} (hf : HC α m f C) (hg : HC α m g D) :
    HC α m (fun z => f z + g z) (C + D) := by
  induction m generalizing f g with
  | zero => exact HolBd.add hf hg
  | succ m ih =>
    refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, ?_, ?_⟩
    · rw [pd_add 1 hf.2.1 hg.2.1]; exact ih hf.2.2.1 hg.2.2.1
    · rw [pd_add _ hf.2.1 hg.2.1]; exact ih hf.2.2.2 hg.2.2.2

theorem HolBd.clm (L : G →L[ℝ] H) {f : ℂ → G} {C : ℝ} (hf : HolBd α f C) :
    HolBd α (fun z => L (f z)) (‖L‖ * C) := by
  refine ⟨mul_nonneg (norm_nonneg _) hf.nonneg,
    fun z => L.le_opNorm_of_le (hf.bound z), fun z w => ?_⟩
  rw [← map_sub, mul_assoc]
  exact L.le_opNorm_of_le (hf.holder z w)

theorem pd_clm (e : ℂ) (L : G →L[ℝ] H) {f : ℂ → G} (hf : Differentiable ℝ f) :
    pd e (fun z => L (f z)) = fun z => L (pd e f z) := by
  funext z
  simp only [pd]
  rw [show (fun z => L (f z)) = L ∘ f from rfl, (L.hasFDerivAt.comp z (hf z).hasFDerivAt).fderiv]
  rfl

theorem HC.clm (L : G →L[ℝ] H) {m : ℕ} {f : ℂ → G} {C : ℝ} (hf : HC α m f C) :
    HC α m (fun z => L (f z)) (‖L‖ * C) := by
  induction m generalizing f with
  | zero => exact HolBd.clm L hf
  | succ m ih =>
    refine ⟨hf.1.clm L, L.differentiable.comp hf.2.1, ?_, ?_⟩
    · rw [pd_clm 1 L hf.2.1]; exact ih hf.2.2.1
    · rw [pd_clm _ L hf.2.1]; exact ih hf.2.2.2

theorem HolBd.bilin (B : F →L[ℝ] G →L[ℝ] H) {f : ℂ → F} {g : ℂ → G} {C D : ℝ}
    (hf : HolBd α f C) (hg : HolBd α g D) :
    HolBd α (fun z => B (f z) (g z)) (2 * ‖B‖ * C * D) := by
  have hB := norm_nonneg B
  have hC := hf.nonneg
  have hD := hg.nonneg
  have key : ∀ (x : F) (y : G) (a b : ℝ), ‖x‖ ≤ a → ‖y‖ ≤ b → 0 ≤ a → ‖B x y‖ ≤ ‖B‖ * a * b :=
    fun x y a b hx hy ha => (B.le_opNorm₂ x y).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hx hB) hy (norm_nonneg _) (mul_nonneg hB ha))
  have h0 : 0 ≤ ‖B‖ * C * D := mul_nonneg (mul_nonneg hB hC) hD
  refine ⟨by nlinarith, fun z => ?_, fun z w => ?_⟩
  · have := key _ _ C D (hf.bound z) (hg.bound z) hC
    nlinarith
  · have hp : 0 ≤ ‖z - w‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    have e : B (f z) (g z) - B (f w) (g w) =
        B (f z - f w) (g z) + B (f w) (g z - g w) := by
      rw [map_sub, ContinuousLinearMap.sub_apply, map_sub]
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := key _ _ (C * ‖z - w‖ ^ α) D (hf.holder z w) (hg.bound z) (mul_nonneg hC hp)
    have h2 := key _ _ C (D * ‖z - w‖ ^ α) (hf.bound w) (hg.holder z w) hC
    nlinarith

theorem pd_bilin (e : ℂ) (B : F →L[ℝ] G →L[ℝ] H) {f : ℂ → F} {g : ℂ → G}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    pd e (fun z => B (f z) (g z)) = fun z => B (pd e f z) (g z) + B (f z) (pd e g z) := by
  funext z
  simp only [pd]
  rw [(B.hasFDerivAt_of_bilinear (hf z).hasFDerivAt (hg z).hasFDerivAt).fderiv]
  simp [add_comm]

theorem differentiable_bilin (B : F →L[ℝ] G →L[ℝ] H) {f : ℂ → F} {g : ℂ → G}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    Differentiable ℝ (fun z => B (f z) (g z)) := fun z =>
  (B.hasFDerivAt_of_bilinear (hf z).hasFDerivAt (hg z).hasFDerivAt).differentiableAt

theorem HC.bilin (B : F →L[ℝ] G →L[ℝ] H) {m : ℕ} {f : ℂ → F} {g : ℂ → G} {C D : ℝ}
    (hf : HC α m f C) (hg : HC α m g D) :
    HC α m (fun z => B (f z) (g z)) (2 ^ (m + 1) * ‖B‖ * C * D) := by
  have h0 : 0 ≤ ‖B‖ * C * D :=
    mul_nonneg (mul_nonneg B.opNorm_nonneg hf.holBd.nonneg) hg.holBd.nonneg
  induction m generalizing f g with
  | zero => simpa [HC, pow_one] using HolBd.bilin B hf hg
  | succ m ih =>
    have hp : (2:ℝ) ≤ 2 ^ (m + 1 + 1) := by
      calc (2:ℝ) = 2 ^ 1 := (pow_one _).symm
        _ ≤ 2 ^ (m + 1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hbase : HolBd α (fun z => B (f z) (g z)) (2 ^ (m + 1 + 1) * ‖B‖ * C * D) := by
      refine (HolBd.bilin B hf.1 hg.1).mono ?_
      have := mul_le_mul_of_nonneg_right hp h0
      nlinarith
    have hsum : 2 ^ (m + 1) * ‖B‖ * C * D + 2 ^ (m + 1) * ‖B‖ * C * D =
        2 ^ (m + 1 + 1) * ‖B‖ * C * D := by
      rw [pow_succ (2:ℝ) (m + 1)]
      ring
    refine ⟨hbase, differentiable_bilin B hf.2.1 hg.2.1, ?_, ?_⟩
    · rw [pd_bilin 1 B hf.2.1 hg.2.1, ← hsum]
      exact (ih hf.2.2.1 (HC.pred hg)).add (ih (HC.pred hf) hg.2.2.1)
    · rw [pd_bilin _ B hf.2.1 hg.2.1, ← hsum]
      exact (ih hf.2.2.2 (HC.pred hg)).add (ih (HC.pred hf) hg.2.2.2)

/-- A compactly supported `C¹` map is bounded together with its derivative. -/
theorem exists_bound_of_compact {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → G} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ (∀ x, ‖f x‖ ≤ M) ∧ ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨L, hL⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv le_rfl)
  refine ⟨max M 0, max L 0, le_max_right _ _, le_max_right _ _,
    fun x => (hM x).trans (le_max_left _ _), fun x y => ?_⟩
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ => hf.differentiable le_rfl z) (fun z _ => (hL z).trans (le_max_left _ _))
    (mem_univ y) (mem_univ x)

theorem holBd_of_lip {f : ℂ → G} {M L : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hM : 0 ≤ M)
    (hL : 0 ≤ L) (hb : ∀ z, ‖f z‖ ≤ M) (hl : ∀ z w, ‖f z - f w‖ ≤ L * ‖z - w‖) :
    HolBd α f (2 * M + L) := by
  refine ⟨by positivity, fun z => (hb z).trans (by linarith), fun z w => ?_⟩
  have hp : 0 ≤ ‖z - w‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
  rcases le_total ‖z - w‖ 1 with h | h
  · have : ‖z - w‖ ≤ ‖z - w‖ ^ α := by
      conv_lhs => rw [← Real.rpow_one ‖z - w‖]
      exact Real.rpow_le_rpow_of_exponent_ge_of_imp (norm_nonneg _) h hα1
        (fun _ h1 => absurd h1 one_ne_zero)
    exact (hl z w).trans (mul_le_mul (by linarith) this (norm_nonneg _) (by positivity))
  · have h1 : 1 ≤ ‖z - w‖ ^ α := Real.one_le_rpow h hα
    calc ‖f z - f w‖ ≤ ‖f z‖ + ‖f w‖ := norm_sub_le _ _
      _ ≤ (2 * M + L) * 1 := by linarith [hb z, hb w]
      _ ≤ (2 * M + L) * ‖z - w‖ ^ α := mul_le_mul_of_nonneg_left h1 (by positivity)

theorem contDiff_pd {f : ℂ → G} (hf : ContDiff ℝ ∞ f) (e : ℂ) : ContDiff ℝ ∞ (pd e f) :=
  (hf.fderiv_right (m := ∞) (by rfl)).clm_apply contDiff_const

theorem hasCompactSupport_pd {f : ℂ → G} (hf : HasCompactSupport f) (e : ℂ) :
    HasCompactSupport (pd e f) :=
  (hf.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] G => L e) rfl

/-- Smooth compactly supported functions lie in every class. -/
theorem exists_HC_of_compact (hα : 0 ≤ α) (hα1 : α ≤ 1) (m : ℕ) {f : ℂ → G}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : ∃ C, 0 ≤ C ∧ HC α m f C := by
  have base : ∀ g : ℂ → G, ContDiff ℝ ∞ g → HasCompactSupport g → ∃ C, HolBd α g C := by
    intro g hg hgc
    obtain ⟨M, L, hM, hL, hb, hl⟩ := exists_bound_of_compact (hg.of_le (by
      exact_mod_cast le_top)) hgc
    exact ⟨_, holBd_of_lip hα hα1 hM hL hb hl⟩
  induction m generalizing f with
  | zero =>
    obtain ⟨C, h⟩ := base f hf hc
    exact ⟨C, h.nonneg, h⟩
  | succ m ih =>
    obtain ⟨C, h⟩ := base f hf hc
    obtain ⟨C1, h1, H1⟩ := ih (contDiff_pd hf 1) (hasCompactSupport_pd hc 1)
    obtain ⟨C2, h2, H2⟩ := ih (contDiff_pd hf Complex.I) (hasCompactSupport_pd hc Complex.I)
    have hC := h.nonneg
    refine ⟨C + C1 + C2, by positivity, h.mono (by linarith), hf.differentiable (by
      exact_mod_cast le_top), H1.mono (by linarith), H2.mono (by linarith)⟩

/-- Composition with a smooth compactly supported map, with a linear bound at zero. -/
theorem exists_HC_comp (hα : 0 ≤ α) (m : ℕ) :
    ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ F]
      [FiniteDimensional ℝ H] (Φ : F → H), ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      ∃ K, 0 ≤ K ∧ ∀ (V : ℂ → F) (ε : ℝ), ε ≤ 1 → HC α m V ε →
        HC α m (fun z => Φ (V z) - Φ 0) (K * ε) := by
  induction m with
  | zero =>
    intro H _ _ _ _ Φ hΦ hc
    obtain ⟨M, L, hM, hL, hb, hl⟩ := exists_bound_of_compact (hΦ.of_le (by
      exact_mod_cast le_top)) hc
    refine ⟨L, hL, fun V ε _ hV => ?_⟩
    have hV' : HolBd α V ε := hV
    refine ⟨mul_nonneg hL hV'.nonneg, fun z => ?_, fun z w => ?_⟩
    · refine (hl _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
      rw [sub_zero]; exact hV'.bound z
    · rw [sub_sub_sub_cancel_right, mul_assoc]
      exact (hl _ _).trans (mul_le_mul_of_nonneg_left (hV'.holder z w) hL)
  | succ m ih =>
    intro H _ _ _ _ Φ hΦ hc
    obtain ⟨M, L, hM, hL, hb, hl⟩ := exists_bound_of_compact (hΦ.of_le (by
      exact_mod_cast le_top)) hc
    have hΦ' : ContDiff ℝ ∞ (fderiv ℝ Φ) := hΦ.fderiv_right (m := ∞) (by rfl)
    obtain ⟨K, hK, hKV⟩ := ih (fderiv ℝ Φ) hΦ' (hc.fderiv ℝ)
    let ev : (F →L[ℝ] H) →L[ℝ] F →L[ℝ] H := ContinuousLinearMap.id ℝ (F →L[ℝ] H)
    let P : ℝ := 2 ^ (m + 1) * ‖ev‖ * (K + ‖fderiv ℝ Φ 0‖)
    have hP : 0 ≤ P := by positivity
    refine ⟨L + P, add_nonneg hL hP, fun V ε hε hV => ?_⟩
    have hV0 : HolBd α V ε := hV.1
    have hε0 := hV0.nonneg
    have hdV : Differentiable ℝ V := hV.2.1
    have hdΦ : Differentiable ℝ Φ := hΦ.differentiable (by exact_mod_cast le_top)
    have hbase : HolBd α (fun z => Φ (V z) - Φ 0) (L * ε) := by
      refine ⟨mul_nonneg hL hε0, fun z => ?_, fun z w => ?_⟩
      · refine (hl _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
        rw [sub_zero]; exact hV0.bound z
      · rw [sub_sub_sub_cancel_right, mul_assoc]
        exact (hl _ _).trans (mul_le_mul_of_nonneg_left (hV0.holder z w) hL)
    have hD : HC α m (fun z => fderiv ℝ Φ (V z)) (K + ‖fderiv ℝ Φ 0‖) := by
      have h1 := hKV V ε hε (HC.pred hV)
      have h2 := (h1.mono (mul_le_of_le_one_right hK hε)).add
        (HC.const (α := α) m (fderiv ℝ Φ 0))
      simpa only [sub_add_cancel] using h2
    have hpd : ∀ e : ℂ, pd e (fun z => Φ (V z) - Φ 0) =
        fun z => ev (fderiv ℝ Φ (V z)) (pd e V z) := by
      intro e
      funext z
      simp only [pd]
      have h := (((hdΦ (V z)).hasFDerivAt.comp z (hdV z).hasFDerivAt).sub_const (Φ 0)).fderiv
      rw [show (fun z => Φ (V z) - Φ 0) = fun x => (Φ ∘ V) x - Φ 0 from rfl, h]
      rfl
    have hder : ∀ e : ℂ, HC α m (pd e V) ε → HC α m (pd e fun z => Φ (V z) - Φ 0)
        ((L + P) * ε) := by
      intro e he
      rw [hpd e]
      refine (HC.bilin ev hD he).mono ?_
      have : 2 ^ (m + 1) * ‖ev‖ * (K + ‖fderiv ℝ Φ 0‖) * ε = P * ε := rfl
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) hε0
    exact ⟨hbase.mono (mul_le_mul_of_nonneg_right (by linarith) hε0),
      (hdΦ.comp hdV).sub_const _, hder 1 hV.2.2.1, hder _ hV.2.2.2⟩

/-- A cutoff times the increment of a rescaled map is small. -/
theorem exists_HC_rescale (hα : 0 ≤ α) (hα1 : α ≤ 1) (m : ℕ) :
    ∀ (χ : ℂ → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∃ K, 0 ≤ K ∧ ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (W : ℂ → G) (C : ℝ)
        (z₀ : ℂ) (r : ℝ), 0 < r → r ≤ 1 → HC α m W C →
          HC α m (fun z => χ z • (W (z₀ + r • z) - W z₀)) (K * C * r ^ α) := by
  have base : ∀ (χ : ℂ → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∃ K, 0 ≤ K ∧ ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (W : ℂ → G) (C : ℝ)
        (z₀ : ℂ) (r : ℝ), 0 < r → r ≤ 1 → HolBd α W C →
          HolBd α (fun z => χ z • (W (z₀ + r • z) - W z₀)) (K * C * r ^ α) := by
    intro χ hχ hc
    obtain ⟨Cχ, hCχ, h⟩ := exists_HC_of_compact hα hα1 0 hχ hc
    have hχ0 : HolBd α χ Cχ := h
    obtain ⟨R0, hR0⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
    let R := max R0 1
    have hR : (1:ℝ) ≤ R := le_max_right _ _
    have hsupp : ∀ z, χ z ≠ 0 → ‖z‖ ≤ R := by
      intro z hz
      have := hR0 (subset_tsupport _ hz)
      rw [mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    have hRa : (1:ℝ) ≤ R ^ α := Real.one_le_rpow hR hα
    refine ⟨Cχ * (R ^ α + 1), by positivity, ?_⟩
    intro G _ _ W C z₀ r hr hr1 hW
    have hC := hW.nonneg
    have hra : 0 ≤ r ^ α := Real.rpow_nonneg hr.le _
    have hnr : ∀ z : ℂ, ‖r • z‖ = r * ‖z‖ := fun z => by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
    have hg1 : ∀ z, χ z ≠ 0 → ‖W (z₀ + r • z) - W z₀‖ ≤ C * R ^ α * r ^ α := by
      intro z hz
      refine (hW.holder _ _).trans ?_
      rw [add_sub_cancel_left, hnr, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC
      rw [mul_comm (R ^ α), ← Real.mul_rpow hr.le (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left (hsupp z hz) hr.le) hα
    have hg2 : ∀ z w, ‖(W (z₀ + r • z) - W z₀) - (W (z₀ + r • w) - W z₀)‖ ≤
        C * r ^ α * ‖z - w‖ ^ α := by
      intro z w
      rw [sub_sub_sub_cancel_right]
      refine (hW.holder _ _).trans ?_
      rw [add_sub_add_left_eq_sub, ← smul_sub, hnr, Real.mul_rpow hr.le (norm_nonneg _),
        mul_assoc]
    have hK : 0 ≤ Cχ * (R ^ α + 1) * C * r ^ α := by positivity
    have hstep : ∀ z w, χ z ≠ 0 →
        ‖χ z • (W (z₀ + r • z) - W z₀) - χ w • (W (z₀ + r • w) - W z₀)‖ ≤
          Cχ * (R ^ α + 1) * C * r ^ α * ‖z - w‖ ^ α := by
      intro z w hz
      have hp : 0 ≤ ‖z - w‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
      have key : ∀ (x y : ℝ) (u v : G), x • u - y • v = (x - y) • u + y • (u - v) := by
        intro x y u v
        rw [sub_smul, smul_sub]; abel
      rw [key]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      have h1 := mul_le_mul (hχ0.holder z w) (hg1 z hz) (norm_nonneg _) (mul_nonneg hCχ hp)
      have h2 := mul_le_mul (hχ0.bound w) (hg2 z w) (norm_nonneg _) hCχ
      nlinarith
    refine ⟨hK, fun z => ?_, fun z w => ?_⟩
    · by_cases hz : χ z = 0
      · rw [hz, zero_smul, norm_zero]; exact hK
      · rw [norm_smul]
        have := mul_le_mul (hχ0.bound z) (hg1 z hz) (norm_nonneg _) hCχ
        have h3 : 0 ≤ Cχ * C * r ^ α := by positivity
        nlinarith
    · by_cases hz : χ z = 0
      · by_cases hw : χ w = 0
        · rw [hz, hw, zero_smul, zero_smul, sub_zero, norm_zero]
          exact mul_nonneg hK (Real.rpow_nonneg (norm_nonneg _) _)
        · rw [norm_sub_rev, norm_sub_rev z]
          exact hstep w z hw
      · exact hstep z w hz
  induction m with
  | zero =>
    intro χ hχ hc
    obtain ⟨K, hK, h⟩ := base χ hχ hc
    exact ⟨K, hK, fun W C z₀ r hr hr1 hW => h W C z₀ r hr hr1 hW⟩
  | succ m ih =>
    intro χ hχ hc
    obtain ⟨K0, hK0, h0⟩ := base χ hχ hc
    obtain ⟨K, hK, hi⟩ := ih χ hχ hc
    obtain ⟨K1, hK1, hi1⟩ := ih (pd 1 χ) (contDiff_pd hχ 1) (hasCompactSupport_pd hc 1)
    obtain ⟨K2, hK2, hi2⟩ := ih (pd Complex.I χ) (contDiff_pd hχ _) (hasCompactSupport_pd hc _)
    obtain ⟨Cχ, hCχ, hχm⟩ := exists_HC_of_compact hα hα1 m hχ hc
    let P : ℝ := 2 ^ (m + 1) * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖
    refine ⟨K0 + K + K1 + K2 + 2 ^ (m + 1) * Cχ, by positivity, ?_⟩
    intro G _ _ W C z₀ r hr hr1 hW
    have hC := hW.1.nonneg
    have hra : 0 ≤ r ^ α := Real.rpow_nonneg hr.le _
    have hrra : r ≤ r ^ α := by
      conv_lhs => rw [← Real.rpow_one r]
      exact Real.rpow_le_rpow_of_exponent_ge hr hr1 hα1
    have hχd : Differentiable ℝ χ := hχ.differentiable (by exact_mod_cast le_top)
    have hWd : Differentiable ℝ W := hW.2.1
    have haff : ∀ z : ℂ, HasFDerivAt (fun z : ℂ => z₀ + r • z) (r • ContinuousLinearMap.id ℝ ℂ) z :=
      fun z => ((hasFDerivAt_id z).const_smul r).const_add z₀
    have hgd : ∀ z, HasFDerivAt (fun z => W (z₀ + r • z) - W z₀)
        ((fderiv ℝ W (z₀ + r • z)).comp (r • ContinuousLinearMap.id ℝ ℂ)) z := fun z =>
      ((hWd _).hasFDerivAt.comp z (haff z)).sub_const _
    let B : ℝ →L[ℝ] G →L[ℝ] G := ContinuousLinearMap.lsmul ℝ ℝ
    have hB : ‖B‖ ≤ 1 := by
      refine B.opNorm_le_bound zero_le_one fun c => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      rw [one_mul]
      exact (norm_smul c v).le
    have hsmul : ∀ (f : ℂ → ℝ) (g : ℂ → G) (a b : ℝ), HC α m f a → HC α m g b →
        HC α m (fun z => f z • g z) (2 ^ (m + 1) * a * b) := by
      intro f g a b hf hg
      refine (HC.bilin B hf hg).mono ?_
      have ha := hf.holBd.nonneg
      have hb := hg.holBd.nonneg
      have : 2 ^ (m + 1) * ‖B‖ ≤ (2:ℝ) ^ (m + 1) * 1 := by gcongr
      rw [mul_one] at this
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this ha) hb
    have hK' : 0 ≤ K0 + K + K1 + K2 + 2 ^ (m + 1) * Cχ := by positivity
    refine ⟨(h0 W C z₀ r hr hr1 hW.1).mono ?_, ?_, ?_⟩
    · gcongr
      have : (0:ℝ) ≤ 2 ^ (m + 1) * Cχ := by positivity
      linarith
    · exact fun z => ((hχd z).hasFDerivAt.smul (hgd z)).differentiableAt
    have main : ∀ (e : ℂ) (K' : ℝ), 0 ≤ K' →
        HC α m (fun z => pd e χ z • (W (z₀ + r • z) - W z₀)) (K' * C * r ^ α) →
        HC α m (pd e W) C → K' ≤ K1 + K2 →
        HC α m (pd e fun z => χ z • (W (z₀ + r • z) - W z₀))
          ((K0 + K + K1 + K2 + 2 ^ (m + 1) * Cχ) * C * r ^ α) := by
      intro e K' hK'0 h1 hWe hle
      have hpd : pd e (fun z => χ z • (W (z₀ + r • z) - W z₀)) = fun z =>
          pd e χ z • (W (z₀ + r • z) - W z₀) +
          ((r • ContinuousLinearMap.id ℝ G : G →L[ℝ] G) (χ z • (pd e W (z₀ + r • z) - pd e W z₀)) +
            χ z • (r • pd e W z₀)) := by
        funext z
        simp only [pd]
        rw [((hχd z).hasFDerivAt.smul (hgd z)).fderiv]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_id', id_eq, map_smul]
        module
      rw [hpd]
      have h2 := (hi (pd e W) C z₀ r hr hr1 hWe).clm (r • ContinuousLinearMap.id ℝ G)
      have h3 := hsmul χ (fun _ => r • pd e W z₀) Cχ ‖r • pd e W z₀‖ hχm (HC.const m _)
      have hr' : ‖(r • ContinuousLinearMap.id ℝ G : G →L[ℝ] G)‖ ≤ r := by
        refine ContinuousLinearMap.opNorm_le_bound _ hr.le fun v => ?_
        rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, norm_smul,
          Real.norm_of_nonneg hr.le]
      have hc0 : ‖r • pd e W z₀‖ ≤ C * r ^ α := by
        rw [norm_smul, Real.norm_of_nonneg hr.le, mul_comm]
        exact mul_le_mul (hWe.holBd.bound _) hrra hr.le hC
      refine (h1.add (h2.add h3)).mono ?_
      have h4 : ‖(r • ContinuousLinearMap.id ℝ G : G →L[ℝ] G)‖ * (K * C * r ^ α) ≤
          K * C * r ^ α := by
        refine mul_le_of_le_one_left (by positivity) (hr'.trans hr1)
      have h5 : 2 ^ (m + 1) * Cχ * ‖r • pd e W z₀‖ ≤ 2 ^ (m + 1) * Cχ * (C * r ^ α) :=
        mul_le_mul_of_nonneg_left hc0 (by positivity)
      have h6 : 0 ≤ K0 * (C * r ^ α) := by positivity
      have h7 : K' * (C * r ^ α) ≤ (K1 + K2) * (C * r ^ α) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
      nlinarith
    exact ⟨main 1 K1 hK1 (hi1 W C z₀ r hr hr1 (HC.pred hW)) hW.2.2.1 (by linarith),
      main _ K2 hK2 (hi2 W C z₀ r hr hr1 (HC.pred hW)) hW.2.2.2 (by linarith)⟩

end ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth
end
