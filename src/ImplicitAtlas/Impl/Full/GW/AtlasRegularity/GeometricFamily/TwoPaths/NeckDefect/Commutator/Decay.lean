import ImplicitAtlas.Specs.Full.GW.AtlasFamilyNeck
import ImplicitAtlas.Specs.Full.GW.AtlasPlumbing
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Surface
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge.NeckAux
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise.EndInvert
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Commutator.Transport

/-!
# Exponential Decay of Derivatives on the Neck (Pardon B.7.3–4)

Proves:
1. Local `eventuallyEq_iteratedFDeriv`, `norm_iteratedFDeriv_one'`, bilinear Leibniz bound
   `norm_iteratedFDeriv_bilinear_le` for `ContDiffAt ℝ ∞`, and inductive composition decay bound
   `norm_iteratedFDeriv_comp_decay`.
2. Exact exponential decay `‖iteratedFDeriv ℝ m disc y‖ ≤ C * Real.exp (-y 1)` via
   `disc = Complex.exp ∘ discLin`.
3. Smoothness of the branch logarithm `branchLog g j b : ℂ → I.V` on `Metric.ball 0 1`
   with `branchLog g j b 0 = 0`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyNeck ImplicitAtlas.Full.GW.AtlasPlumbing
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Basic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open Set Filter AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Commutator

set_option maxHeartbeats 800000

variable {I : Context} {g : G I}

/-! ### 1. General `iteratedFDeriv` local congruence, bilinear & composition decay bounds -/

theorem eventuallyEq_iteratedFDeriv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {x : E} (h : f =ᶠ[𝓝 x] g) (m : ℕ) :
    iteratedFDeriv ℝ m f x = iteratedFDeriv ℝ m g x := by
  induction m generalizing x with
  | zero =>
    ext v
    simp [iteratedFDeriv_zero_apply, h.self_of_nhds]
  | succ m ih =>
    have h' : iteratedFDeriv ℝ m f =ᶠ[𝓝 x] iteratedFDeriv ℝ m g :=
      h.eventuallyEq_nhds.mono fun y hy => ih hy
    ext v
    rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left, h'.fderiv_eq]

theorem norm_iteratedFDeriv_one' {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 1 f x‖ = ‖fderiv ℝ f x‖ := by
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]

/-- Pointwise additivity of `iteratedFDeriv` for `ContDiffAt ℝ (l : ℕ)` functions. -/
private theorem iteratedFDeriv_add_at {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (l : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f₁ f₂ : E → F} {x : E},
      ContDiffAt ℝ (l : ℕ) f₁ x → ContDiffAt ℝ (l : ℕ) f₂ x →
      iteratedFDeriv ℝ l (fun z => f₁ z + f₂ z) x =
        iteratedFDeriv ℝ l f₁ x + iteratedFDeriv ℝ l f₂ x := by
  intro l
  induction l with
  | zero =>
    intro F _ _ f₁ f₂ x _ _
    ext m
    simp [iteratedFDeriv_zero_apply]
  | succ l ih =>
    intro F _ _ f₁ f₂ x hf₁ hf₂
    ext m
    simp only [ContinuousMultilinearMap.add_apply, iteratedFDeriv_succ_apply_left]
    have hne : (((l + 1 : ℕ) : WithTop ℕ∞)) ≠ ∞ := by simp
    have hev₁ : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ((l + 1 : ℕ) : WithTop ℕ∞) f₁ z := hf₁.eventually hne
    have hev₂ : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ((l + 1 : ℕ) : WithTop ℕ∞) f₂ z := hf₂.eventually hne
    have hle : ((l : ℕ) : WithTop ℕ∞) ≤ ((l + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast Nat.le_succ l
    have heq : iteratedFDeriv ℝ l (fun z => f₁ z + f₂ z) =ᶠ[𝓝 x]
        fun z => iteratedFDeriv ℝ l f₁ z + iteratedFDeriv ℝ l f₂ z := by
      filter_upwards [hev₁, hev₂] with z h1 h2
      exact ih (h1.of_le hle) (h2.of_le hle)
    rw [heq.fderiv_eq]
    have h1l : (1 : WithTop ℕ∞) + (l : ℕ) ≤ ((l + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (show 1 + l ≤ l + 1 by omega)
    have hd₁ : DifferentiableAt ℝ (iteratedFDeriv ℝ l f₁) x :=
      (hf₁.iteratedFDeriv_right (m := 1) h1l).differentiableAt le_rfl
    have hd₂ : DifferentiableAt ℝ (iteratedFDeriv ℝ l f₂) x :=
      (hf₂.iteratedFDeriv_right (m := 1) h1l).differentiableAt le_rfl
    rw [fderiv_add hd₁ hd₂]
    simp

/-- Bilinear Leibniz bound on `iteratedFDeriv` at a point `x` for `ContDiffAt ℝ ∞`,
parameterized by an explicit bilinear norm bound `C` to avoid higher-order operator-norm synthesis. -/
theorem norm_iteratedFDeriv_bilinear_le :
    ∀ (l : ℕ), ∀ {E E₁ E₂ E₃ : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
      [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
      [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
      (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {C : ℝ} (_hC : 0 ≤ C)
      (_hB : ∀ u v, ‖B u v‖ ≤ C * ‖u‖ * ‖v‖)
      {f : E → E₁} {h : E → E₂} {x : E},
      ContDiffAt ℝ ∞ f x → ContDiffAt ℝ ∞ h x →
      ‖iteratedFDeriv ℝ l (fun z => B (f z) (h z)) x‖ ≤
        C * ∑ i ∈ Finset.range (l + 1),
          (l.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (l - i) h x‖ := by
  intro l
  induction l with
  | zero =>
    intro E E₁ E₂ E₃ _ _ _ _ _ _ _ _ B C _hC hB f h x _ _
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
      one_mul, Nat.sub_zero, norm_iteratedFDeriv_zero]
    linarith [hB (f x) (h x)]
  | succ l ih =>
    intro E E₁ E₂ E₃ _ _ _ _ _ _ _ _ B C hC hB f h x hf hh
    rw [← norm_iteratedFDeriv_fderiv]
    let B₁ : E₁ →L[ℝ] (E →L[ℝ] E₂) →L[ℝ] (E →L[ℝ] E₃) :=
      (ContinuousLinearMap.compL ℝ E E₂ E₃).comp B
    let B₂ : E₂ →L[ℝ] (E →L[ℝ] E₁) →L[ℝ] (E →L[ℝ] E₃) :=
      (ContinuousLinearMap.compL ℝ E E₁ E₃).comp B.flip
    have hB₁ : ∀ u L, ‖B₁ u L‖ ≤ C * ‖u‖ * ‖L‖ := by
      intro u L
      have hBu : ‖B u‖ ≤ C * ‖u‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg u)) fun v => hB u v
      calc ‖(B u).comp L‖ ≤ ‖B u‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (C * ‖u‖) * ‖L‖ := mul_le_mul_of_nonneg_right hBu (norm_nonneg L)
    have hB₂ : ∀ v L, ‖B₂ v L‖ ≤ C * ‖v‖ * ‖L‖ := by
      intro v L
      have hBv : ‖B.flip v‖ ≤ C * ‖v‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg v)) fun u => by
          calc ‖B.flip v u‖ = ‖B u v‖ := rfl
            _ ≤ C * ‖u‖ * ‖v‖ := hB u v
            _ = C * ‖v‖ * ‖u‖ := by ring
      calc ‖(B.flip v).comp L‖ ≤ ‖B.flip v‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (C * ‖v‖) * ‖L‖ := mul_le_mul_of_nonneg_right hBv (norm_nonneg L)
    have hev_f : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z :=
      ((hf.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
        fun z hz => hz.differentiableAt le_rfl
    have hev_h : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ h z :=
      ((hh.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
        fun z hz => hz.differentiableAt le_rfl
    have hev_fd : fderiv ℝ (fun z => B (f z) (h z)) =ᶠ[𝓝 x]
        fun z => B₁ (f z) (fderiv ℝ h z) + B₂ (h z) (fderiv ℝ f z) := by
      filter_upwards [hev_f, hev_h] with z hzf hzh
      have hBf : HasFDerivAt (fun w => B (f w)) (B.comp (fderiv ℝ f z)) z :=
        B.hasFDerivAt.comp z hzf.hasFDerivAt
      have hclm := hBf.clm_apply hzh.hasFDerivAt
      rw [hclm.fderiv]
      ext v
      simp [B₁, B₂]
    rw [eventuallyEq_iteratedFDeriv hev_fd l]
    have hf' : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (m := ∞) (by simp)
    have hh' : ContDiffAt ℝ ∞ (fderiv ℝ h) x := hh.fderiv_right (m := ∞) (by simp)
    have h1_cd : ContDiffAt ℝ ∞ (fun z => B₁ (f z) (fderiv ℝ h z)) x :=
      B₁.isBoundedBilinearMap.contDiff.comp_contDiffAt x (hf.prod hh')
    have h2_cd : ContDiffAt ℝ ∞ (fun z => B₂ (h z) (fderiv ℝ f z)) x :=
      B₂.isBoundedBilinearMap.contDiff.comp_contDiffAt x (hh.prod hf')
    rw [iteratedFDeriv_add_at l (h1_cd.of_le (by exact_mod_cast le_top))
      (h2_cd.of_le (by exact_mod_cast le_top))]
    have hb1 := ih B₁ hC hB₁ hf hh'
    have hb2 := ih B₂ hC hB₂ hh hf'
    -- Reindex the second sum via `i ↦ l - i`
    have hreidx : ∑ i ∈ Finset.range (l + 1),
        (l.choose i : ℝ) * ‖iteratedFDeriv ℝ i h x‖ * ‖iteratedFDeriv ℝ (l - i) (fderiv ℝ f) x‖ =
      ∑ j ∈ Finset.range (l + 1),
        (l.choose j : ℝ) * ‖iteratedFDeriv ℝ (j + 1) f x‖ * ‖iteratedFDeriv ℝ (l - j) h x‖ := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjl : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.add_sub_cancel, Nat.choose_symm hjl, show l - (l - j) = j by omega,
        norm_iteratedFDeriv_fderiv]
      ring
    have hsum_comb :
        (∑ i ∈ Finset.range (l + 1),
          (l.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (l - i) (fderiv ℝ h) x‖) +
        (∑ i ∈ Finset.range (l + 1),
          (l.choose i : ℝ) * ‖iteratedFDeriv ℝ i h x‖ * ‖iteratedFDeriv ℝ (l - i) (fderiv ℝ f) x‖) =
        ∑ i ∈ Finset.range (l + 2),
          ((l + 1).choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (l + 1 - i) h x‖ := by
      rw [hreidx]
      have hS1 : ∑ i ∈ Finset.range (l + 1),
          (l.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (l - i) (fderiv ℝ h) x‖ =
        (l.choose 0 : ℝ) * ‖iteratedFDeriv ℝ 0 f x‖ * ‖iteratedFDeriv ℝ (l + 1) h x‖ +
        ∑ i ∈ Finset.range l,
          (l.choose (i + 1) : ℝ) * ‖iteratedFDeriv ℝ (i + 1) f x‖ * ‖iteratedFDeriv ℝ (l - i) h x‖ := by
        rw [Finset.sum_range_succ', add_comm]
        simp only [Nat.sub_zero, norm_iteratedFDeriv_fderiv]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hil : i < l := Finset.mem_range.mp hi
        rw [show l - (i + 1) + 1 = l - i by omega]
      have hS2 : ∑ j ∈ Finset.range (l + 1),
          (l.choose j : ℝ) * ‖iteratedFDeriv ℝ (j + 1) f x‖ * ‖iteratedFDeriv ℝ (l - j) h x‖ =
        (∑ i ∈ Finset.range l,
          (l.choose i : ℝ) * ‖iteratedFDeriv ℝ (i + 1) f x‖ * ‖iteratedFDeriv ℝ (l - i) h x‖) +
        (l.choose l : ℝ) * ‖iteratedFDeriv ℝ (l + 1) f x‖ * ‖iteratedFDeriv ℝ 0 h x‖ := by
        rw [Finset.sum_range_succ, Nat.sub_self]
      have hRHS : ∑ i ∈ Finset.range (l + 2),
          ((l + 1).choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (l + 1 - i) h x‖ =
        (((l + 1).choose 0 : ℝ) * ‖iteratedFDeriv ℝ 0 f x‖ * ‖iteratedFDeriv ℝ (l + 1) h x‖ +
          ∑ i ∈ Finset.range l,
            ((l + 1).choose (i + 1) : ℝ) * ‖iteratedFDeriv ℝ (i + 1) f x‖ * ‖iteratedFDeriv ℝ (l - i) h x‖) +
        ((l + 1).choose (l + 1) : ℝ) * ‖iteratedFDeriv ℝ (l + 1) f x‖ * ‖iteratedFDeriv ℝ 0 h x‖ := by
        rw [Finset.sum_range_succ, Nat.sub_self, Finset.sum_range_succ', Nat.sub_zero]
        have hmid : ∑ i ∈ Finset.range l,
            ((l + 1).choose (i + 1) : ℝ) * ‖iteratedFDeriv ℝ (i + 1) f x‖ * ‖iteratedFDeriv ℝ (l + 1 - (i + 1)) h x‖ =
          ∑ i ∈ Finset.range l,
            ((l + 1).choose (i + 1) : ℝ) * ‖iteratedFDeriv ℝ (i + 1) f x‖ * ‖iteratedFDeriv ℝ (l - i) h x‖ :=
          Finset.sum_congr rfl fun i _ => by rw [Nat.succ_sub_succ_eq_sub]
        rw [hmid]; ring
      rw [hS1, hS2, hRHS]
      have hmid_add : (∑ i ∈ Finset.range l,
          (l.choose (i + 1) : ℝ) * ‖iteratedFDeriv ℝ (i + 1) f x‖ * ‖iteratedFDeriv ℝ (l - i) h x‖) +
        (∑ i ∈ Finset.range l,
          (l.choose i : ℝ) * ‖iteratedFDeriv ℝ (i + 1) f x‖ * ‖iteratedFDeriv ℝ (l - i) h x‖) =
        ∑ i ∈ Finset.range l,
          ((l + 1).choose (i + 1) : ℝ) * ‖iteratedFDeriv ℝ (i + 1) f x‖ * ‖iteratedFDeriv ℝ (l - i) h x‖ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.choose_succ_succ, Nat.cast_add]; ring
      simp only [Nat.choose_zero_right, Nat.choose_self]
      linarith
    calc ‖iteratedFDeriv ℝ l (fun z => B₁ (f z) (fderiv ℝ h z)) x +
            iteratedFDeriv ℝ l (fun z => B₂ (h z) (fderiv ℝ f z)) x‖
        ≤ ‖iteratedFDeriv ℝ l (fun z => B₁ (f z) (fderiv ℝ h z)) x‖ +
            ‖iteratedFDeriv ℝ l (fun z => B₂ (h z) (fderiv ℝ f z)) x‖ := norm_add_le _ _
      _ ≤ C * (∑ i ∈ Finset.range (l + 1),
              (l.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (l - i) (fderiv ℝ h) x‖) +
            C * (∑ i ∈ Finset.range (l + 1),
              (l.choose i : ℝ) * ‖iteratedFDeriv ℝ i h x‖ * ‖iteratedFDeriv ℝ (l - i) (fderiv ℝ f) x‖) :=
            add_le_add hb1 hb2
      _ = C * ((∑ i ∈ Finset.range (l + 1),
              (l.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (l - i) (fderiv ℝ h) x‖) +
            (∑ i ∈ Finset.range (l + 1),
              (l.choose i : ℝ) * ‖iteratedFDeriv ℝ i h x‖ * ‖iteratedFDeriv ℝ (l - i) (fderiv ℝ f) x‖)) := by ring
      _ = _ := by rw [hsum_comb]

/-- Inductive composition decay bound: if `F`'s derivatives of orders `1..l` at `γ y` are `≤ M`
and `γ`'s derivatives of orders `1..l` at `y` are `≤ A * t` (`0 ≤ t ≤ 1`, `1 ≤ A`), then
`‖iteratedFDeriv ℝ l (F ∘ γ) y‖ ≤ K * M * A ^ l * t` for a universal constant `K` depending only on `l`. -/
theorem norm_iteratedFDeriv_comp_decay :
    ∀ (l : ℕ), 1 ≤ l →
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup G] [NormedSpace ℝ G]
      {F : E → G} {γ : PlaneCoord → E} {y : PlaneCoord} {M A t : ℝ},
      0 ≤ M → 1 ≤ A → 0 ≤ t → t ≤ 1 →
      ContDiffAt ℝ ∞ F (γ y) → ContDiffAt ℝ ∞ γ y →
      (∀ m, 1 ≤ m → m ≤ l → ‖iteratedFDeriv ℝ m F (γ y)‖ ≤ M) →
      (∀ m, 1 ≤ m → m ≤ l → ‖iteratedFDeriv ℝ m γ y‖ ≤ A * t) →
      ‖iteratedFDeriv ℝ l (F ∘ γ) y‖ ≤ K * M * A ^ l * t
  | 0, h => absurd h (by omega)
  | 1, _ => by
    refine ⟨1, zero_le_one, ?_⟩
    intro E G _ _ _ _ F γ y M A t hM hA ht ht1 hF hγ hFb hγb
    rw [norm_iteratedFDeriv_one',
      fderiv_comp y (hF.differentiableAt (by exact_mod_cast le_top))
        (hγ.differentiableAt (by exact_mod_cast le_top))]
    have h1 := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ F (γ y)) (fderiv ℝ γ y)
    have hF1 : ‖fderiv ℝ F (γ y)‖ ≤ M := by
      simpa [norm_iteratedFDeriv_one'] using hFb 1 le_rfl le_rfl
    have hγ1 : ‖fderiv ℝ γ y‖ ≤ A * t := by
      simpa [norm_iteratedFDeriv_one'] using hγb 1 le_rfl le_rfl
    calc ‖(fderiv ℝ F (γ y)).comp (fderiv ℝ γ y)‖
        ≤ ‖fderiv ℝ F (γ y)‖ * ‖fderiv ℝ γ y‖ := h1
      _ ≤ M * (A * t) := mul_le_mul hF1 hγ1 (norm_nonneg _) hM
      _ = 1 * M * A ^ 1 * t := by ring
  | l + 2, _ => by
    have hih : ∀ i : Fin (l + 1), ∃ K : ℝ, 0 ≤ K ∧
        ∀ {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
          [NormedAddCommGroup G] [NormedSpace ℝ G]
          {F : E → G} {γ : PlaneCoord → E} {y : PlaneCoord} {M A t : ℝ},
          0 ≤ M → 1 ≤ A → 0 ≤ t → t ≤ 1 →
          ContDiffAt ℝ ∞ F (γ y) → ContDiffAt ℝ ∞ γ y →
          (∀ m, 1 ≤ m → m ≤ i.1 + 1 → ‖iteratedFDeriv ℝ m F (γ y)‖ ≤ M) →
          (∀ m, 1 ≤ m → m ≤ i.1 + 1 → ‖iteratedFDeriv ℝ m γ y‖ ≤ A * t) →
          ‖iteratedFDeriv ℝ (i.1 + 1) (F ∘ γ) y‖ ≤ K * M * A ^ (i.1 + 1) * t :=
      fun i => norm_iteratedFDeriv_comp_decay (i.1 + 1) (Nat.succ_pos i.1)
    choose K_arr hK_nn hK_bound using hih
    refine ⟨1 + ∑ i : Fin (l + 1), ((l + 1).choose (i.1 + 1) : ℝ) * K_arr i,
      add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hK_nn i)),
      ?_⟩
    intro E G _ _ _ _ F γ y M A t hM hA ht ht1 hF hγ hFb hγb
    rw [← norm_iteratedFDeriv_fderiv]
    have hcont_γ : ContinuousAt γ y := hγ.continuousAt
    have hev_F : ∀ᶠ x in 𝓝 (γ y), DifferentiableAt ℝ F x :=
      ((hF.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
        fun x hx => hx.differentiableAt le_rfl
    have hev_γ : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ γ z :=
      ((hγ.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
        fun z hz => hz.differentiableAt le_rfl
    have hev_fd : fderiv ℝ (F ∘ γ) =ᶠ[𝓝 y] fun z =>
        ContinuousLinearMap.compL ℝ PlaneCoord E G (fderiv ℝ F (γ z)) (fderiv ℝ γ z) := by
      filter_upwards [hcont_γ.eventually hev_F, hev_γ] with z hzF hzγ
      exact fderiv_comp z hzF hzγ
    rw [eventuallyEq_iteratedFDeriv hev_fd (l + 1)]
    have hF'_sm : ContDiffAt ℝ ∞ ((fderiv ℝ F) ∘ γ) y :=
      (hF.fderiv_right (m := ∞) (by simp)).comp y hγ
    have hγ'_sm : ContDiffAt ℝ ∞ (fderiv ℝ γ) y :=
      hγ.fderiv_right (m := ∞) (by simp)
    have hbil := norm_iteratedFDeriv_bilinear_le (l + 1)
      (ContinuousLinearMap.compL ℝ PlaneCoord E G) zero_le_one
      (fun u v => by simpa using ContinuousLinearMap.opNorm_comp_le u v)
      hF'_sm hγ'_sm
    have hA_pow : ∀ k₁ k₂, k₁ ≤ k₂ → A ^ k₁ ≤ A ^ k₂ := fun k₁ k₂ hk =>
      pow_le_pow_right₀ hA hk
    have hsum_le : ∑ i ∈ Finset.range (l + 2),
        ((l + 1).choose i : ℝ) * ‖iteratedFDeriv ℝ i ((fderiv ℝ F) ∘ γ) y‖ *
          ‖iteratedFDeriv ℝ (l + 1 - i) (fderiv ℝ γ) y‖ ≤
        (1 + ∑ i : Fin (l + 1), ((l + 1).choose (i.1 + 1) : ℝ) * K_arr i) *
          M * A ^ (l + 2) * t := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
        norm_iteratedFDeriv_zero, Function.comp_apply, norm_iteratedFDeriv_fderiv]
      have hterm0 : ‖fderiv ℝ F (γ y)‖ * ‖iteratedFDeriv ℝ (l + 2) γ y‖ ≤
          1 * M * A ^ (l + 2) * t := by
        have h1 : ‖fderiv ℝ F (γ y)‖ ≤ M := by
          simpa [norm_iteratedFDeriv_one'] using hFb 1 le_rfl (by omega)
        have h2 : ‖iteratedFDeriv ℝ (l + 2) γ y‖ ≤ A * t := hγb (l + 2) (by omega) le_rfl
        have hA1 : A ≤ A ^ (l + 2) := by
          simpa using hA_pow 1 (l + 2) (by omega)
        calc ‖fderiv ℝ F (γ y)‖ * ‖iteratedFDeriv ℝ (l + 2) γ y‖
            ≤ M * (A * t) := mul_le_mul h1 h2 (norm_nonneg _) hM
          _ ≤ M * (A ^ (l + 2) * t) := by gcongr
          _ = 1 * M * A ^ (l + 2) * t := by ring
      have hrest : ∑ i ∈ Finset.range (l + 1),
          ((l + 1).choose (i + 1) : ℝ) * ‖iteratedFDeriv ℝ (i + 1) ((fderiv ℝ F) ∘ γ) y‖ *
            ‖iteratedFDeriv ℝ (l + 1 - (i + 1) + 1) γ y‖ ≤
          (∑ i : Fin (l + 1), ((l + 1).choose (i.1 + 1) : ℝ) * K_arr i) *
            M * A ^ (l + 2) * t := by
        rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        have hF'_b : ∀ m, 1 ≤ m → m ≤ i.1 + 1 → ‖iteratedFDeriv ℝ m (fderiv ℝ F) (γ y)‖ ≤ M := by
          intro m hm1 hml
          rw [norm_iteratedFDeriv_fderiv]
          exact hFb (m + 1) (by omega) (by omega)
        have hγ_sub : ∀ m, 1 ≤ m → m ≤ i.1 + 1 → ‖iteratedFDeriv ℝ m γ y‖ ≤ A * t :=
          fun m hm1 hml => hγb m hm1 (by omega)
        have hi_bound := hK_bound i hM hA ht ht1 (hF.fderiv_right (m := ∞) (by simp)) hγ hF'_b hγ_sub
        have hγ_rem : ‖iteratedFDeriv ℝ (l + 1 - (i.1 + 1) + 1) γ y‖ ≤ A := by
          have := hγb (l + 1 - (i.1 + 1) + 1) (by omega) (by omega)
          calc ‖iteratedFDeriv ℝ (l + 1 - (i.1 + 1) + 1) γ y‖
              ≤ A * t := this
            _ ≤ A * 1 := mul_le_mul_of_nonneg_left ht1 (by linarith)
            _ = A := mul_one A
        have hpow : A ^ (i.1 + 1) * A ≤ A ^ (l + 2) := by
          rw [← pow_succ]
          exact hA_pow (i.1 + 2) (l + 2) (by omega)
        calc ((l + 1).choose (i.1 + 1) : ℝ) * ‖iteratedFDeriv ℝ (i.1 + 1) ((fderiv ℝ F) ∘ γ) y‖ *
              ‖iteratedFDeriv ℝ (l + 1 - (i.1 + 1) + 1) γ y‖
            ≤ ((l + 1).choose (i.1 + 1) : ℝ) * (K_arr i * M * A ^ (i.1 + 1) * t) * A := by
              have hnn1 : 0 ≤ ((l + 1).choose (i.1 + 1) : ℝ) := Nat.cast_nonneg _
              have hnn2 : 0 ≤ K_arr i * M * A ^ (i.1 + 1) * t :=
                mul_nonneg (mul_nonneg (mul_nonneg (hK_nn i) hM) (pow_nonneg (by linarith) _)) ht
              exact mul_le_mul (mul_le_mul_of_nonneg_left hi_bound hnn1) hγ_rem (norm_nonneg _)
                (mul_nonneg hnn1 hnn2)
          _ = ((l + 1).choose (i.1 + 1) : ℝ) * K_arr i * M * (A ^ (i.1 + 1) * A) * t := by ring
          _ ≤ ((l + 1).choose (i.1 + 1) : ℝ) * K_arr i * M * A ^ (l + 2) * t := by
              have hnn : 0 ≤ ((l + 1).choose (i.1 + 1) : ℝ) * K_arr i * M :=
                mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hK_nn i)) hM
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hnn) ht
      have hsum_nn : (1 + ∑ i : Fin (l + 1), ((l + 1).choose (i.1 + 1) : ℝ) * K_arr i) *
          M * A ^ (l + 2) * t =
          (∑ i : Fin (l + 1), ((l + 1).choose (i.1 + 1) : ℝ) * K_arr i) * M * A ^ (l + 2) * t +
          1 * M * A ^ (l + 2) * t := by
        ring
      rw [hsum_nn]
      exact add_le_add hrest hterm0
    simpa only [one_mul] using le_trans hbil (by simpa only [one_mul] using hsum_le)

/-! ### 2. Exact exponential decay of `disc` and all its derivatives -/

/-- The affine-linear exponent `L_disc : PlaneCoord →L[ℝ] ℂ` with `disc y = Complex.exp (L_disc y)`. -/
def discLin : PlaneCoord →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => ((-y 1 : ℝ) : ℂ) + ((-(2 * Real.pi * y 0) : ℝ) : ℂ) * Complex.I
      map_add' := fun y₁ y₂ => by
        apply Complex.ext <;> (simp; try ring)
      map_smul' := fun c y => by
        apply Complex.ext <;> (simp; try ring) }

theorem disc_eq_exp_discLin (y : PlaneCoord) : disc y = Complex.exp (discLin y) := by
  apply Complex.ext
  · simp [disc, endToDisc_zero, discLin, Complex.exp_re, Real.cos_neg]
  · simp [disc, endToDisc_one, discLin, Complex.exp_im, Real.sin_neg]

theorem contDiff_disc : ContDiff ℝ ∞ disc := by
  have heq : disc = Complex.exp ∘ discLin := funext disc_eq_exp_discLin
  rw [heq]
  have hexp : ContDiff ℂ ∞ Complex.exp := Complex.contDiff_exp
  exact (hexp.restrict_scalars ℝ).comp discLin.contDiff

theorem norm_disc (y : PlaneCoord) : ‖disc y‖ = Real.exp (-y 1) := by
  rw [disc_eq_exp_discLin, Complex.norm_eq_abs, Complex.abs_exp]
  simp [discLin]

theorem iteratedFDeriv_disc_eq (m : ℕ) (y : PlaneCoord) :
    iteratedFDeriv ℝ m disc y = disc y • iteratedFDeriv ℝ m disc 0 := by
  induction m generalizing y with
  | zero =>
    ext v
    simp [iteratedFDeriv_zero_apply, disc_eq_exp_discLin, map_zero]
  | succ m ih =>
    have h1 : ∀ z, iteratedFDeriv ℝ m disc z = disc z • iteratedFDeriv ℝ m disc 0 := ih
    have hfd_disc : ∀ z, HasFDerivAt disc ((ContinuousLinearMap.mul ℝ ℂ (disc z)).comp discLin) z := by
      intro z
      have heq : disc = Complex.exp ∘ discLin := funext disc_eq_exp_discLin
      rw [heq]
      have hexp : HasFDerivAt Complex.exp (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (discLin z))) (discLin z) := by
        have h := (Complex.hasDerivAt_exp (discLin z)).hasFDerivAt.restrictScalars ℝ
        convert h using 1
        ext w; simp [mul_comm]
      simpa [disc_eq_exp_discLin] using hexp.comp z discLin.hasFDerivAt
    let smulOp : ℂ →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin m => PlaneCoord) ℂ :=
      (ContinuousLinearMap.lsmul ℝ ℂ
        (E := ContinuousMultilinearMap ℝ (fun _ : Fin m => PlaneCoord) ℂ)).flip
        (iteratedFDeriv ℝ m disc 0)
    have hfd_m : ∀ z, HasFDerivAt (iteratedFDeriv ℝ m disc)
        (smulOp.comp ((ContinuousLinearMap.mul ℝ ℂ (disc z)).comp discLin)) z := by
      intro z
      have heq : iteratedFDeriv ℝ m disc = fun w => smulOp (disc w) := by
        ext w v; simp [smulOp, h1 w]
      rw [heq]
      exact smulOp.hasFDerivAt.comp z (hfd_disc z)
    ext v
    rw [iteratedFDeriv_succ_apply_left, ContinuousMultilinearMap.smul_apply,
      iteratedFDeriv_succ_apply_left, (hfd_m y).fderiv, (hfd_m 0).fderiv]
    simp only [smulOp, ContinuousMultilinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply,
      ContinuousLinearMap.mul_apply', disc_eq_exp_discLin, map_zero, Complex.exp_zero, one_mul]
    rw [← smul_assoc]
    rfl

theorem norm_iteratedFDeriv_disc_le (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m ≤ n, ∀ y : PlaneCoord,
      ‖iteratedFDeriv ℝ m disc y‖ ≤ C * Real.exp (-y 1) := by
  refine ⟨1 + ∑ m ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ m disc 0‖,
    by linarith [Finset.sum_nonneg (s := Finset.range (n + 1)) fun m _ => norm_nonneg (iteratedFDeriv ℝ m disc 0)],
    ?_⟩
  intro m hm y
  rw [iteratedFDeriv_disc_eq m y, norm_smul, norm_disc, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hmem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
  have hle : ‖iteratedFDeriv ℝ m disc 0‖ ≤ ∑ k ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ k disc 0‖ :=
    Finset.single_le_sum (f := fun k => ‖iteratedFDeriv ℝ k disc 0‖) (fun k _ => norm_nonneg _) hmem
  linarith

/-! ### 3. Smoothness of branch logarithm `branchLog g j b` on `Metric.ball 0 1` -/

/-- The nodal branch logarithm `t ↦ g.tube.log (g.node j) (g.u 0 (g.c.pair 0 j (inc b t)))`. -/
def branchLog (g : G I) (j : Fin g.D.N) (b : Bool) (t : ℂ) : I.V :=
  g.tube.log (g.node j) (g.u 0 (g.c.pair 0 j (inc b t)))

theorem branchLog_zero (hg : g.Good) (j : Fin g.D.N) (b : Bool) :
    branchLog g j b 0 = 0 := by
  unfold branchLog
  rw [inc_zero]
  have h0 := (hg.2.2.2.1.2.2.2.2.2.1 (g.node j))
  have hlog := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, 0⟩ h0.1).2
  simpa [h0.2.1] using hlog

theorem position_zero_eq_branchLog_disc (hg : g.Good) (j : Fin g.D.N) (b : Bool)
    {y : PlaneCoord} (hy : 0 < y 1) :
    position g 0 j b y = branchLog g j b (disc y) := by
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwide : y ∈ wide ((0 : g.D.P).1 j) := ⟨by linarith, Or.inl rfl⟩
  have hend : g.c.endPt 0 j b y = g.c.pair 0 j (box 0 b y) :=
    ((((hg.2.2.1.2 0 hp0).2.2 j).2.2.2 b).2 y hwide).1
  have hbox : box 0 b y = inc b (disc y) := by
    cases b <;> simp [box, inc]
  unfold position G.flat G.old branchLog
  simp only [show (0 : g.D.P).1 j = 0 from rfl, ↓reduceIte, Fibres.Insert.plane_eta, hend, hbox]

theorem contDiffOn_branchLog (hg : g.Good) (j : Fin g.D.N) (b : Bool) :
    ContDiffOn ℝ ∞ (branchLog g j b) (Metric.ball (0 : ℂ) 1) := by
  letI := I.J.ac.manifold
  haveI : T2Space g.D.S.P.T := g.D.S.P.geom.total_hausdorff
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNglob := hg.2.2.1.1
  have hNloc := hg.2.2.1.2
  have hT := hg.2.2.2.1
  have hTt : IsOpen g.tube.target := hT.2.1
  have hTlog := hT.2.2.2.1
  have hU0 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ (g.u 0 ∘ (g.D.norm 0).ν) :=
    (hg.2.2.2.2.1.2.2 0 hp0).1
  have hLtar : ∀ t : ℂ, ‖t‖ < 1 → (g.node j, g.u 0 (g.c.pair 0 j (inc b t))) ∈ g.tube.target := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      rw [inc_zero]
      have h0 := hT.2.2.2.2.2.1 (g.node j)
      simpa [h0.2.1] using (hT.2.2.2.2.2.2.1 ⟨g.node j, 0⟩ h0.1).1
    · obtain ⟨y, _, _, hy1, hdy⟩ := exists_endToDisc_eq ht0
      have hy_pos : 0 < y 1 := by
        rw [hy1]; exact neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr ht0) ht)
      have hwide : y ∈ wide ((0 : g.D.P).1 j) := ⟨by linarith, Or.inl rfl⟩
      have hend : g.c.endPt 0 j b y = g.c.pair 0 j (inc b t) := by
        have h1 := ((((hNloc 0 hp0).2.2 j).2.2.2 b).2 y hwide).1
        have h0j : (0 : g.D.P).1 j = 0 := rfl
        rw [h0j] at h1
        have hbox : box 0 b y = inc b (disc y) := by cases b <;> simp [box, inc]
        rw [h1, hbox, hdy]
      have hu0 := ((hg.2.2.2.2.1.2.2 0 hp0).2.2.2 j).2 b y ⟨hy_pos.le, Or.inl rfl⟩
      have h1 := (hT.2.2.2.2.2.2.1 ⟨g.node j, g.flat 0 j b (y 1, y 0)⟩ hu0.2.1).1
      rw [← hu0.1, hend] at h1
      exact h1
  intro t ht
  have ht1 : ‖t‖ < 1 := mem_ball_zero_iff.mp ht
  have ht2 : ‖t‖ < 2 := by linarith
  let N0 := g.D.norm 0
  have hQ : IsOpen (g.c.pair 0 j '' ann 0 2) := ((hNloc 0 hp0).2.2 j).2.1
  have hgP : ∀ w ∈ ann 0 2, g.c.xy j (g.c.pair 0 j w).val = w := ((hNloc 0 hp0).2.2 j).2.2.1
  have hg_cont : ContinuousOn (fun q : g.D.C 0 => g.c.xy j q.val) (g.c.pair 0 j '' ann 0 2) :=
    (hNglob j).1.continuousOn.comp continuous_subtype_val.continuousOn
      (by rintro q ⟨w, hw', rfl⟩; exact ⟨0, hp0, w, hw', rfl⟩)
  have hP0 : ContinuousOn (fun w => g.c.pair 0 j w) (ann 0 2) := by
    have h1 : ContinuousOn (fun w : ℂ × ℂ => (g.c.pair 0 j w).val) (ann 0 2) :=
      (hNglob j).2.continuousOn.comp (continuous_const.prod_mk continuous_id).continuousOn
        (fun w hw => ⟨hp0, hw⟩)
    exact continuousOn_iff_continuous_restrict.mpr
      ((continuousOn_iff_continuous_restrict.mp h1).subtype_mk _)
  have hfib : (N0.ν ⁻¹' {g.c.pair 0 j 0}).Finite := by
    have hns : (g.c.pair 0 j 0).val ∉ g.D.reg :=
      ((hNloc 0 hp0).1 (g.c.pair 0 j 0)).mpr ⟨j, rfl, rfl⟩
    obtain ⟨z1, z2, _, hz12⟩ := N0.two_lifts _ hns
    exact (Set.toFinite {z1, z2}).subset (fun q hq => (hz12 q).mp hq)
  obtain ⟨ζ, hζ, haxis⟩ := one_axis N0.ν N0.continuous N0.onto (fun w => g.c.pair 0 j w)
    (fun q => g.c.xy j q.val) hQ hg_cont hgP hP0 hfib b t ht2
  set O : Set N0.surface.carrier := N0.ν ⁻¹' (g.c.pair 0 j '' ann 0 2)
  have hO : IsOpen O := hQ.preimage N0.continuous
  have hm : inc b t ∈ ann 0 2 := inc_mem ht2
  have hζO : ζ ∈ O := ⟨_, hm, hζ.symm⟩
  have hgzs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (fun z => g.c.xy j (N0.ν z).val) O :=
    (hNglob j).1.comp N0.smooth.contMDiffOn (by
      rintro z ⟨w, hw', e⟩; exact ⟨0, hp0, w, hw', congrArg Subtype.val e⟩)
  set f : N0.surface.carrier → ℂ := fun z => cmp b (g.c.xy j (N0.ν z).val)
  have hfs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f O :=
    (contDiff_cmp b).contMDiff.comp_contMDiffOn hgzs
  have hfζ : f ζ = t := by
    change cmp b (g.c.xy j (N0.ν ζ).val) = t
    rw [hζ, hgP _ hm, cmp_inc]
  have hPb : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ)) ∞
      (fun s => (g.c.pair 0 j (inc b s)).val) (Metric.ball 0 2) := by
    have h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, g.D.P × (ℂ × ℂ)) ∞
        (fun s : ℂ => ((0 : g.D.P), inc b s)) :=
      (contDiff_const.prod (contDiff_inc b)).contMDiff
    exact (hNglob j).2.comp h1.contMDiffOn
      (fun s hs => ⟨hp0, inc_mem (mem_ball_zero_iff.mp hs)⟩)
  have heq : (fun z => (N0.ν z).val) =ᶠ[𝓝 ζ] (fun s => (g.c.pair 0 j (inc b s)).val) ∘ f := by
    filter_upwards [hO.mem_nhds hζO, haxis] with z hzO hz0
    obtain ⟨w, hw', e⟩ := hzO
    have hgw : g.c.xy j (N0.ν z).val = w := by rw [← e]; exact hgP w hw'
    have hzero : cmp (!b) w = 0 := by rw [← hgw]; exact hz0
    change (N0.ν z).val = (g.c.pair 0 j (inc b (cmp b (g.c.xy j (N0.ν z).val)))).val
    rw [hgw, inc_cmp hzero, e]
  have hfd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f ζ :=
    (hfs.contMDiffAt (hO.mem_nhds hζO)).mdifferentiableAt (by exact_mod_cast le_top)
  have hPd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ))
      (fun s => (g.c.pair 0 j (inc b s)).val) (f ζ) := by
    have hmem : f ζ ∈ Metric.ball (0 : ℂ) 2 := by rw [hfζ]; exact mem_ball_zero_iff.mpr ht2
    exact (hPb.contMDiffAt (Metric.isOpen_ball.mem_nhds hmem)).mdifferentiableAt
      (by exact_mod_cast le_top)
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f ζ) := by
    intro v w e
    apply N0.immersion ζ
    have e1 := heq.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ)))
    have e2 := mfderiv_comp ζ hPd hfd
    rw [e2] at e1
    exact (DFunLike.congr_fun e1 v).trans ((congrArg _ e).trans (DFunLike.congr_fun e1 w).symm)
  have hbij : Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f ζ) := by
    refine ⟨hinj, ?_⟩
    have key : ∀ F' : ℂ →L[ℝ] ℂ, Function.Injective F' → Function.Surjective F' :=
      fun F' h => LinearMap.surjective_of_injective (f := F'.toLinearMap) h
    exact key (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f ζ) hinj
  obtain ⟨k, hk, hkx, hfk, _⟩ := local_inverse (E := ℂ) (F := ℂ) hO hζO hfs hbij
  rw [hfζ] at hk hkx hfk
  have hsmooth : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞
      (fun s => g.tube.log (g.node j) (g.u 0 (N0.ν (k s)))) t := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ (fun s => g.u 0 (N0.ν (k s))) t :=
      (hU0.contMDiffAt (x := k t)).comp t hk
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, I.V).prod 𝓘(ℝ, I.V)) ∞
        (fun s => (g.node j, g.u 0 (N0.ν (k s)))) t := contMDiffAt_const.prod_mk h1
    have hmem : (g.node j, g.u 0 (N0.ν (k t))) ∈ g.tube.target := by
      rw [hkx, hζ]; exact hLtar t ht1
    have h3 := (hTlog.contMDiffAt (hTt.mem_nhds hmem)).comp t h2
    exact (fibre_iff (g.node j) (fun s => g.tube.log (g.node j) (g.u 0 (N0.ν (k s)))) t).mp h3
  have hev : branchLog g j b =ᶠ[𝓝 t] fun s => g.tube.log (g.node j) (g.u 0 (N0.ν (k s))) := by
    have hkO : ∀ᶠ s in 𝓝 t, k s ∈ O ∧ cmp (!b) (g.c.xy j (N0.ν (k s)).val) = 0 := by
      have h1 : Tendsto k (𝓝 t) (𝓝 ζ) := by
        have := hk.continuousAt.tendsto
        rwa [hkx] at this
      exact h1.eventually (Filter.Eventually.and (hO.mem_nhds hζO) haxis)
    filter_upwards [hkO, hfk] with s hs hfs'
    obtain ⟨⟨w, hw', e⟩, hz0⟩ := hs
    have hgw : g.c.xy j (N0.ν (k s)).val = w := by rw [← e]; exact hgP w hw'
    have hzero : cmp (!b) w = 0 := by rw [← hgw]; exact hz0
    have hcs : cmp b w = s := by rw [← hgw]; exact hfs'
    have hν : N0.ν (k s) = g.c.pair 0 j (inc b s) := by
      have hinc : inc b s = w := by rw [← hcs]; exact inc_cmp hzero
      rw [hinc]; exact e.symm
    change g.tube.log (g.node j) (g.u 0 (g.c.pair 0 j (inc b s))) =
      g.tube.log (g.node j) (g.u 0 (N0.ν (k s)))
    rw [hν]
  exact ((contMDiffAt_iff_contDiffAt.mp hsmooth).congr_of_eventuallyEq hev).contDiffWithinAt

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Commutator
