import Mathlib

/-!
# Smooth dependence of solutions of an autonomous ODE

Mathlib at this revision gives no differentiable dependence on the initial value.  It is obtained
here from the implicit function theorem on `C([-1,1], E)`: the composition operator of a smooth
map is smooth, and the Picard equation `γ = x + τ ∫ v ∘ γ` has an invertible derivative in `γ`
at `τ = 0`.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ImplicitAtlas.Impl.Full.MC.GradientFlowExistence

/-- The reference time interval. -/
abbrev Time : Type := ↥(Set.Icc (-1 : ℝ) 1)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise application of a family of linear maps. -/
def mulOp (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] :
    C(Time, E →L[ℝ] F) →L[ℝ] C(Time, E) →L[ℝ] C(Time, F) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (A : C(Time, E →L[ℝ] F)) (h : C(Time, E)) =>
        (⟨fun s => A s (h s), A.continuous.clm_apply h.continuous⟩ : C(Time, F)))
      (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)
      (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp))
    1 (fun A h => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg h))).mpr fun s => ?_
      exact ((A s).le_opNorm (h s)).trans
        (mul_le_mul (A.norm_coe_le_norm s) (h.norm_coe_le_norm s) (norm_nonneg _)
          (norm_nonneg _)))

theorem mulOp_apply {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : C(Time, E →L[ℝ] F)) (h : C(Time, E)) (s : Time) : mulOp E F A h s = A s (h s) := rfl

/-- Composition with a continuous map. -/
def compOp {F : Type} [NormedAddCommGroup F] (f : E → F) (hf : Continuous f) (γ : C(Time, E)) :
    C(Time, F) := ⟨fun s => f (γ s), hf.comp γ.continuous⟩

theorem hasFDerivAt_compOp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F)
    (hf : Continuous f) (hf1 : ContDiff ℝ 1 f) (γ : C(Time, E)) :
    HasFDerivAt (compOp f hf)
      (mulOp E F (compOp (fderiv ℝ f) (hf1.continuous_fderiv le_rfl) γ)) γ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hK : IsCompact (range γ) := isCompact_range γ.continuous
  have huc := hK.uniformContinuousAt_of_continuousAt (fderiv ℝ f)
    (fun a _ => (hf1.continuous_fderiv le_rfl).continuousAt) (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_uniformity_dist.mp huc
  filter_upwards [Metric.ball_mem_nhds (0 : C(Time, E)) hδ] with h hh
  rw [mem_ball_zero_iff] at hh
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg h))).mpr fun s => ?_
  have hmem : γ s + h s ∈ Metric.ball (γ s) δ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact (h.norm_coe_le_norm s).trans_lt hh
  have hbound : ∀ x ∈ Metric.ball (γ s) δ, ‖fderiv ℝ f x - fderiv ℝ f (γ s)‖ ≤ ε := by
    intro x hx
    have hd : dist (γ s) x < δ := by rw [dist_comm]; exact hx
    have := hsub hd (mem_range_self s)
    rw [← dist_eq_norm, dist_comm]
    exact le_of_lt this
  have key := (convex_ball (γ s) δ).norm_image_sub_le_of_norm_fderiv_le'
    (φ := fderiv ℝ f (γ s)) (fun x _ => (hf1.differentiable le_rfl) x) hbound
    (Metric.mem_ball_self hδ) hmem
  rw [add_sub_cancel_left] at key
  exact key.trans (mul_le_mul_of_nonneg_left (h.norm_coe_le_norm s) hε.le)

theorem contDiff_mulOp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun A : C(Time, E →L[ℝ] F) => mulOp E F A) := by
  have h : IsBoundedLinearMap ℝ (fun A : C(Time, E →L[ℝ] F) => mulOp E F A) :=
    { map_add := fun a b => by
        refine ContinuousLinearMap.ext fun h => ?_
        refine ContinuousMap.ext fun s => ?_
        rfl
      map_smul := fun c a => by
        refine ContinuousLinearMap.ext fun h => ?_
        refine ContinuousMap.ext fun s => ?_
        rfl
      bound := ⟨1, one_pos, fun A => by
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun h => ?_
        refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg h))).mpr
          fun s => ?_
        exact ((A s).le_opNorm (h s)).trans
          (mul_le_mul (A.norm_coe_le_norm s) (h.norm_coe_le_norm s) (norm_nonneg _)
            (norm_nonneg _))⟩ }
  exact h.contDiff

theorem contDiff_compOp (n : ℕ) : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : ContDiff ℝ ∞ f), ContDiff ℝ n (compOp f hf.continuous) := by
  induction n with
  | zero =>
    intro F _ _ f hf
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun γ =>
      (hasFDerivAt_compOp f hf.continuous (hf.of_le (by exact_mod_cast le_top)) γ).continuousAt
  | succ n ih =>
    intro F _ _ f hf
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast le_top)
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun γ => (hasFDerivAt_compOp f hf.continuous hf1 γ).differentiableAt,
      fun h => absurd h (WithTop.natCast_ne_top n), ?_⟩
    have hD : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by exact_mod_cast le_rfl)
    have hfd : fderiv ℝ (compOp f hf.continuous) =
        fun γ => mulOp E F (compOp (fderiv ℝ f) hD.continuous γ) :=
      funext fun γ => (hasFDerivAt_compOp f hf.continuous hf1 γ).fderiv
    rw [hfd]
    exact contDiff_mulOp.comp (ih (E →L[ℝ] F) (fderiv ℝ f) hD)

theorem contDiff_compOp_top {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (compOp f hf.continuous) :=
  contDiff_infty.mpr fun n => contDiff_compOp n F f hf

/-- Constant curves. -/
def constOp : E →L[ℝ] C(Time, E) :=
  LinearMap.mkContinuous
    { toFun := fun x => ContinuousMap.const Time x
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
    1 (fun x => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun _ => le_rfl)

theorem constOp_apply (x : E) (s : Time) : constOp x s = x := rfl

/-- The extension of a curve by constants. -/
def extend (γ : C(Time, E)) : ℝ → E := fun r => γ (projIcc (-1) 1 (by norm_num) r)

theorem continuous_extend (γ : C(Time, E)) : Continuous (extend γ) :=
  γ.continuous.comp continuous_projIcc

theorem extend_of_mem (γ : C(Time, E)) {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) :
    extend γ r = γ ⟨r, hr⟩ := by
  unfold extend
  rw [projIcc_of_mem (by norm_num) hr]

variable [CompleteSpace E]

/-- The primitive vanishing at time zero. -/
def integOp : C(Time, E) →L[ℝ] C(Time, E) :=
  LinearMap.mkContinuous
    { toFun := fun g => ⟨fun s => ∫ r in (0 : ℝ)..(s : ℝ), extend g r,
        (intervalIntegral.continuous_primitive
          (fun a b => (continuous_extend g).intervalIntegrable a b) 0).comp continuous_subtype_val⟩
      map_add' := fun g h => by
        ext s
        change (∫ r in (0 : ℝ)..(s : ℝ), extend (g + h) r) =
          (∫ r in (0 : ℝ)..(s : ℝ), extend g r) + ∫ r in (0 : ℝ)..(s : ℝ), extend h r
        rw [← intervalIntegral.integral_add ((continuous_extend g).intervalIntegrable _ _)
          ((continuous_extend h).intervalIntegrable _ _)]
        rfl
      map_smul' := fun c g => by
        ext s
        change (∫ r in (0 : ℝ)..(s : ℝ), extend (c • g) r) =
          c • ∫ r in (0 : ℝ)..(s : ℝ), extend g r
        rw [← intervalIntegral.integral_smul]
        rfl }
    1 (fun g => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun s => ?_
      change ‖∫ r in (0 : ℝ)..(s : ℝ), extend g r‖ ≤ ‖g‖
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := ‖g‖) (fun r _ => g.norm_coe_le_norm _)).trans ?_
      have hs : |(s : ℝ) - 0| ≤ 1 := by
        rw [sub_zero, abs_le]
        exact ⟨s.2.1, s.2.2⟩
      exact (mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans_eq (mul_one _))

theorem integOp_apply (g : C(Time, E)) (s : Time) :
    integOp g s = ∫ r in (0 : ℝ)..(s : ℝ), extend g r := rfl

/-- The shear which is the derivative of the Picard map at `τ = 0`. -/
def shear (w : C(Time, E)) : (ℝ × E × C(Time, E)) ≃L[ℝ] (ℝ × E × C(Time, E)) :=
  let τ : (ℝ × E × C(Time, E)) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (E × C(Time, E))
  let x : (ℝ × E × C(Time, E)) →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ E C(Time, E)).comp (ContinuousLinearMap.snd ℝ ℝ (E × C(Time, E)))
  let γ : (ℝ × E × C(Time, E)) →L[ℝ] C(Time, E) :=
    (ContinuousLinearMap.snd ℝ E C(Time, E)).comp (ContinuousLinearMap.snd ℝ ℝ (E × C(Time, E)))
  ContinuousLinearEquiv.equivOfInverse
    (τ.prod (x.prod (γ - constOp.comp x - τ.smulRight w)))
    (τ.prod (x.prod (γ + constOp.comp x + τ.smulRight w)))
    (fun p => by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      change p.2.2 - constOp p.2.1 - p.1 • w + constOp p.2.1 + p.1 • w = p.2.2
      abel)
    (fun p => by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      change p.2.2 + constOp p.2.1 + p.1 • w - constOp p.2.1 - p.1 • w = p.2.2
      abel)

set_option maxHeartbeats 1000000 in
/-- **Smooth local solutions** of `γ = x + τ ∫ v ∘ γ`, jointly in `(τ, x)`. -/
theorem exists_smooth_solution (v : E → E) (hv : ContDiff ℝ ∞ v) (x0 : E) :
    ∃ σ : ℝ × E → C(Time, E), ∃ O : Set (ℝ × E), IsOpen O ∧ (0, x0) ∈ O ∧ ContDiffOn ℝ ∞ σ O ∧
      σ (0, x0) = constOp x0 ∧
      ∀ p ∈ O, σ p = constOp p.2 + p.1 • integOp (compOp v hv.continuous (σ p)) := by
  set Φ : ℝ × E × C(Time, E) → ℝ × E × C(Time, E) := fun p =>
    (p.1, p.2.1, p.2.2 - constOp p.2.1 - p.1 • integOp (compOp v hv.continuous p.2.2)) with hΦdef
  set p0 : ℝ × E × C(Time, E) := (0, x0, constOp x0) with hp0
  set w := integOp (compOp v hv.continuous (constOp x0)) with hw
  have hcomp : ContDiff ℝ ∞ (compOp v hv.continuous) := contDiff_compOp_top v hv
  have hΦ : ContDiff ℝ ∞ Φ :=
    contDiff_fst.prod (contDiff_snd.fst.prod
      ((contDiff_snd.snd.sub (constOp.contDiff.comp contDiff_snd.fst)).sub
        (contDiff_fst.smul (integOp.contDiff.comp (hcomp.comp contDiff_snd.snd)))))
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hd : HasFDerivAt Φ (shear w : (ℝ × E × C(Time, E)) →L[ℝ] (ℝ × E × C(Time, E))) p0 := by
    have h1 : HasFDerivAt (fun p : ℝ × E × C(Time, E) => p.1)
        (ContinuousLinearMap.fst ℝ ℝ (E × C(Time, E))) p0 := hasFDerivAt_fst
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := p0) (E := ℝ) (F := E × C(Time, E))).fst
    have h3 := (hasFDerivAt_snd (𝕜 := ℝ) (p := p0) (E := ℝ) (F := E × C(Time, E))).snd
    have h4 := constOp.hasFDerivAt.comp p0 h2
    have h5 := integOp.hasFDerivAt.comp p0
      ((hcomp.differentiable hn p0.2.2).hasFDerivAt.comp p0 h3)
    have h7 : HasFDerivAt (fun p : ℝ × E × C(Time, E) =>
          p.1 • integOp (compOp v hv.continuous p.2.2))
        ((ContinuousLinearMap.fst ℝ ℝ (E × C(Time, E))).smulRight w) p0 := by
      refine (h1.smul h5).congr_fderiv ?_
      have h0 : p0.1 = 0 := rfl
      refine ContinuousLinearMap.ext fun q => ?_
      rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, h0, zero_smul, zero_add]
      rfl
    have h6 := h1.prod (h2.prod ((h3.sub h4).sub h7))
    refine h6.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun q => ?_
    rfl
  have hΦat : ContDiffAt ℝ ∞ Φ p0 := hΦ.contDiffAt
  have hΦp0 : Φ p0 = (0, x0, 0) := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change constOp x0 - constOp x0 - (0 : ℝ) • w = 0
    rw [sub_self, zero_smul, sub_zero]
  have hstrict := hΦat.hasStrictFDerivAt' hd hn
  set e := hstrict.toPartialHomeomorph Φ with he
  have hecoe : (e : ℝ × E × C(Time, E) → ℝ × E × C(Time, E)) = Φ :=
    hstrict.toPartialHomeomorph_coe
  have hsrc : p0 ∈ e.source := hstrict.mem_toPartialHomeomorph_source
  have htgt : Φ p0 ∈ e.target := hstrict.image_mem_toPartialHomeomorph_target
  have hgp0 : e.symm (Φ p0) = p0 := by
    have := e.left_inv hsrc
    rwa [hecoe] at this
  set W : Set (ℝ × E × C(Time, E)) := {p | fderiv ℝ Φ p ∈ range
    ((↑) : ((ℝ × E × C(Time, E)) ≃L[ℝ] (ℝ × E × C(Time, E))) →
      (ℝ × E × C(Time, E)) →L[ℝ] (ℝ × E × C(Time, E)))} with hWdef
  have hWo : IsOpen W :=
    (ContinuousLinearEquiv.isOpen (𝕜 := ℝ)).preimage (hΦ.continuous_fderiv hn)
  have hp0W : p0 ∈ W := ⟨shear w, hd.fderiv.symm⟩
  set S := e.target ∩ e.symm ⁻¹' W with hS
  have hSo : IsOpen S := e.isOpen_inter_preimage_symm hWo
  have hSp0 : Φ p0 ∈ S := ⟨htgt, by rw [mem_preimage, hgp0]; exact hp0W⟩
  have hsm : ∀ q ∈ S, ContDiffAt ℝ ∞ e.symm q := by
    intro q hq
    obtain ⟨L, hL⟩ := hq.2
    refine e.contDiffAt_symm (f₀' := L) hq.1 ?_ ?_
    · rw [hL, hecoe]
      exact (hΦ.differentiable hn _).hasFDerivAt
    · rw [hecoe]
      exact hΦ.contDiffAt
  set ι : ℝ × E → ℝ × E × C(Time, E) := fun p => (p.1, p.2, 0) with hι
  have hιs : ContDiff ℝ ∞ ι := contDiff_fst.prod (contDiff_snd.prod contDiff_const)
  have hι0 : ι (0, x0) = Φ p0 := hΦp0.symm
  refine ⟨fun p => (e.symm (ι p)).2.2, ι ⁻¹' S, hSo.preimage hιs.continuous, ?_, ?_, ?_, ?_⟩
  · rw [mem_preimage, hι0]
    exact hSp0
  · intro p hp
    have : ContDiffAt ℝ ∞ (e.symm ∘ ι) p := (hsm (ι p) hp).comp p hιs.contDiffAt
    exact this.snd.snd.contDiffWithinAt
  · change (e.symm (ι (0, x0))).2.2 = constOp x0
    rw [hι0, hgp0]
  · intro p hp
    have hp' : Φ (e.symm (ι p)) = ι p := by
      have := e.right_inv hp.1
      rwa [hecoe] at this
    have e1 : (e.symm (ι p)).1 = p.1 := congrArg Prod.fst hp'
    have e2 : (e.symm (ι p)).2.1 = p.2 := congrArg (fun q => q.2.1) hp'
    have e3 : (e.symm (ι p)).2.2 - constOp (e.symm (ι p)).2.1 -
        (e.symm (ι p)).1 • integOp (compOp v hv.continuous (e.symm (ι p)).2.2) = 0 :=
      congrArg (fun q => q.2.2) hp'
    rw [e1, e2, sub_sub, sub_eq_zero] at e3
    exact e3

/-- A solution of the Picard equation is, after rescaling time, an integral curve. -/
theorem hasDerivAt_of_solution (v : E → E) (hv : Continuous v) {τ : ℝ} (hτ : τ ≠ 0) (x : E)
    (γ : C(Time, E)) (h : γ = constOp x + τ • integOp (compOp v hv γ)) (t : ℝ)
    (ht : t / τ ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t => extend γ (t / τ)) (v (extend γ (t / τ))) t := by
  have hg : Continuous (fun r => v (extend γ r)) := hv.comp (continuous_extend γ)
  have hloc : ∀ s ∈ Ioo (-1 : ℝ) 1,
      extend γ s = x + τ • ∫ r in (0 : ℝ)..s, v (extend γ r) := by
    intro s hs
    have hs' : s ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hs
    rw [extend_of_mem γ hs']
    have := congrArg (fun c : C(Time, E) => c ⟨s, hs'⟩) h
    exact this
  have hder : HasDerivAt (extend γ) (τ • v (extend γ (t / τ))) (t / τ) := by
    have h1 := ((hg.integral_hasStrictDerivAt 0 (t / τ)).hasDerivAt.const_smul τ).const_add x
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hloc s hs
  have h2 : HasDerivAt (fun t : ℝ => t / τ) (1 / τ) t := (hasDerivAt_id t).div_const τ
  have h3 := hder.scomp t h2
  rw [smul_smul, one_div_mul_cancel hτ, one_smul] at h3
  exact h3

end ImplicitAtlas.Impl.Full.MC.GradientFlowExistence
