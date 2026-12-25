import ImplicitAtlas.Impl.Full.MC.SmaleTransversality.Fields

/-!
# The perturbation in a level band above a critical value

Given a gradient flow `F` of `f` and a band `(c, c + 4ε]` without critical values, we construct a
finite dimensional family of compatible almost complex structures whose gradient flows agree
with `F` outside the band and move the unstable leaves at level `c + 3ε` by a family of maps
that is submersive in the parameter.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Bundle

set_option maxHeartbeats 2000000

namespace ImplicitAtlas.Impl.Full.MC.SmaleTransversality

open ImplicitAtlas.Full ImplicitAtlas.Full.MC
open ImplicitAtlas.Impl.Full.MC.GradientFlowExistence

attribute [local instance 2000] t2_normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] [CompactSpace X]
  [T2Space X]
variable (M : GW.ClosedSymplectic E X)

/-- A gradient flow exists for every compatible `J`. -/
theorem exists_gradientFlow (J : CompatibleJ M) (f : X → ℝ)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) : Nonempty (GradientFlow J f) := by
  obtain ⟨φ⟩ := exists_smoothFlow (fun x => MC.gradient J f x) (contMDiff_gradient M J f hf)
  exact ⟨{ act := φ.act
           initial := φ.initial
           compose := φ.compose
           smooth := φ.smooth
           solves := fun x => (gradientLine_iff M J f _).mpr (φ.integral x) }⟩

theorem monotone_flow (J : CompatibleJ M) (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (F : GradientFlow J f) (x : X) : Monotone (fun t => f (F.act t x)) := by
  have hd : ∀ t, HasDerivAt (fun s => f (F.act s x)) (gsq M J f (F.act t x)) t :=
    fun t => (gflow M J f F).hasDerivAt_comp hf x t
  exact monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => by
    rw [(hd t).deriv]
    exact gsq_nonneg M J f _

/-- Backward orbits cross a band without critical points. -/
theorem exists_crossing (J : CompatibleJ M) (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (F : GradientFlow J f) (α β : ℝ) (hcrit : ∀ q ∈ criticalLocus E f, f q ∉ Icc α β)
    (x : X) (a : ℝ) (ha : α ≤ a) (hx : f x ∈ Icc a β) :
    ∃ T ≤ (0 : ℝ), f (F.act T x) = a := by
  have hmono := monotone_flow M J f hf F x
  have hcont : Continuous fun t => f (F.act t x) :=
    hf.continuous.comp ((gflow M J f F).smooth.continuous.comp
      (continuous_id.prod_mk continuous_const))
  have h0 : f (F.act 0 x) = f x := by rw [F.initial]
  have hex : ∃ t ≤ (0 : ℝ), f (F.act t x) ≤ a := by
    by_contra hne
    push_neg at hne
    have hK : IsCompact (f ⁻¹' Icc α β) := (isClosed_Icc.preimage hf.continuous).isCompact
    have hxK : x ∈ f ⁻¹' Icc α β := ⟨ha.trans hx.1, hx.2⟩
    obtain ⟨y0, hy0, hmin⟩ := hK.exists_isMinOn ⟨x, hxK⟩
      (continuous_gsq M J f hf).continuous.continuousOn
    set δ := gsq M J f y0 with hδ
    have hδpos : 0 < δ := by
      rcases (gsq_nonneg M J f y0).lt_or_eq with h | h
      · exact h
      · exact absurd hy0 (hcrit y0 ((gsq_eq_zero_iff M J f hf y0).mp h.symm))
    have hmem : ∀ t ≤ (0 : ℝ), F.act t x ∈ f ⁻¹' Icc α β := by
      intro t ht
      refine ⟨ha.trans (hne t ht).le, ?_⟩
      have h := hmono ht
      simp only at h
      rw [h0] at h
      exact h.trans hx.2
    set T : ℝ := -((f x - a) / δ + 1) with hT
    have hfx : 0 ≤ f x - a := sub_nonneg.mpr hx.1
    have hT0 : T < 0 := by
      rw [hT]
      have := div_nonneg hfx hδpos.le
      linarith
    have hd : ∀ t, HasDerivAt (fun s => f (F.act s x)) (gsq M J f (F.act t x)) t :=
      fun t => (gflow M J f F).hasDerivAt_comp hf x t
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (fun t => f (F.act t x))
      (fun t => gsq M J f (F.act t x)) hT0 hcont.continuousOn fun t _ => hd t
    have hge : δ ≤ gsq M J f (F.act c x) := hmin (hmem c hc.2.le)
    rw [he] at hge
    have hlt := hne T hT0.le
    rw [h0, zero_sub, le_div_iff₀ (by linarith : (0 : ℝ) < -T)] at hge
    have e : δ * -T = (f x - a) + δ := by
      rw [hT, neg_neg, mul_add, mul_one, mul_div_cancel₀ _ hδpos.ne']
    rw [e] at hge
    linarith
  obtain ⟨t, ht, hle⟩ := hex
  obtain ⟨T, hT, he⟩ := intermediate_value_Icc ht hcont.continuousOn
    (show a ∈ Icc (f (F.act t x)) (f (F.act 0 x)) from ⟨hle, h0 ▸ hx.1⟩)
  exact ⟨T, hT.2, he⟩

/-! ### Cut-offs -/

section Cut

variable (c ε : ℝ)

/-- Cut-off equal to one on the band `[c + ε/2, c + 7ε/2]`. -/
def rho (s : ℝ) : ℝ :=
  Real.smoothTransition ((s - (c + ε / 4)) / (ε / 4)) *
    Real.smoothTransition ((c + 15 * ε / 4 - s) / (ε / 4))

/-- Smooth step from `0` below `c + 3ε/2` to `1` above `c + 5ε/2`. -/
def beta (s : ℝ) : ℝ := Real.smoothTransition ((s - (c + 3 * ε / 2)) / ε)

theorem contDiff_rho : ContDiff ℝ ∞ (rho c ε) := by
  unfold rho
  exact (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

theorem contDiff_beta : ContDiff ℝ ∞ (beta c ε) := by
  unfold beta
  exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem rho_nonneg (s : ℝ) : 0 ≤ rho c ε s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem rho_le_one (s : ℝ) : rho c ε s ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

theorem rho_one (hε : 0 < ε) {s : ℝ} (hs : s ∈ Icc (c + ε / 2) (c + 7 * ε / 2)) :
    rho c ε s = 1 := by
  unfold rho
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
  · rw [le_div_iff₀ (by linarith)]; linarith [hs.2]
  · rw [le_div_iff₀ (by linarith)]; linarith [hs.1]

theorem rho_zero (hε : 0 < ε) {s : ℝ} (hs : s ≤ c + ε / 4 ∨ c + 15 * ε / 4 ≤ s) :
    rho c ε s = 0 := by
  unfold rho
  rcases hs with h | h
  · rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · rw [mul_comm, Real.smoothTransition.zero_of_nonpos, zero_mul]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

theorem beta_zero (hε : 0 < ε) {s : ℝ} (hs : s ≤ c + 3 * ε / 2) : beta c ε s = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)

theorem beta_one (hε : 0 < ε) {s : ℝ} (hs : c + 5 * ε / 2 ≤ s) : beta c ε s = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hε]; linarith)

end Cut

/-- The data of a band above the level `c` without critical values. -/
structure Band where
  J : CompatibleJ M
  f : X → ℝ
  hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f
  F : GradientFlow J f
  c : ℝ
  ε : ℝ
  hε : 0 < ε
  gap : ∀ q ∈ criticalLocus E f, f q ≤ c ∨ c + 4 * ε < f q
  m : ℕ
  W : Fin m → ∀ x : X, TangentSpace 𝓘(ℝ, E) x
  hW : ∀ i, SmoothField (W i)
  span : ∀ x : X, Submodule.span ℝ (Set.range fun i => (show E from W i x)) = ⊤

namespace Band

variable {M} (D : Band M)

/-- The window of levels on which the normalised gradient has unit speed. -/
def window : Set X := D.f ⁻¹' Ioo (D.c + D.ε / 2) (D.c + 7 * D.ε / 2)

theorem isOpen_window : IsOpen D.window := isOpen_Ioo.preimage D.hf.continuous

theorem gsq_pos {x : X} (hx : x ∈ D.window) : 0 < gsq M D.J D.f x := by
  rcases (gsq_nonneg M D.J D.f x).lt_or_eq with h | h
  · exact h
  have hc := (gsq_eq_zero_iff M D.J D.f D.hf x).mp h.symm
  have h1 := hx.1
  have h2 := hx.2
  have := D.hε
  rcases D.gap x hc with h3 | h3 <;> linarith

/-- The normalised and cut off gradient. -/
def unit (x : X) : TangentSpace 𝓘(ℝ, E) x :=
  (rho D.c D.ε (D.f x) / gsq M D.J D.f x) • MC.gradient D.J D.f x

theorem smooth_unit : SmoothField D.unit := by
  intro x0
  have hε := D.hε
  have hg := contMDiff_gradient M D.J D.f D.hf
  have hsq := continuous_gsq M D.J D.f D.hf
  by_cases h0 : x0 ∈ criticalLocus E D.f
  · have hz : ∀ᶠ y in 𝓝 x0, rho D.c D.ε (D.f y) = 0 := by
      rcases D.gap x0 h0 with h | h
      · have h' : ∀ᶠ y in 𝓝 x0, D.f y < D.c + D.ε / 4 :=
          D.hf.continuous.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by linarith))
        filter_upwards [h'] with y hy
        exact rho_zero _ _ hε (Or.inl hy.le)
      · have h' : ∀ᶠ y in 𝓝 x0, D.c + 15 * D.ε / 4 < D.f y :=
          D.hf.continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by linarith))
        filter_upwards [h'] with y hy
        exact rho_zero _ _ hε (Or.inr hy.le)
    refine (smoothField_zero (E := E) x0).congr_of_eventuallyEq ?_
    filter_upwards [hz] with y hy
    refine congrArg (fun v => (⟨y, v⟩ : TangentBundle 𝓘(ℝ, E) X)) ?_
    show (rho D.c D.ε (D.f y) / gsq M D.J D.f y) • MC.gradient D.J D.f y = 0
    rw [hy, zero_div, zero_smul]
  · have hne : gsq M D.J D.f x0 ≠ 0 := fun h => h0 ((gsq_eq_zero_iff M D.J D.f D.hf x0).mp h)
    have hs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
        (fun y => rho D.c D.ε (D.f y) / gsq M D.J D.f y) x0 := by
      have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y => rho D.c D.ε (D.f y)) x0 :=
        (contDiff_rho D.c D.ε).contMDiff.contMDiffAt.comp x0 (D.hf x0)
      exact h1.div₀ (hsq x0) hne
    have h := contMDiffAt_add_smul (IN := 𝓘(ℝ, E))
      (P := fun x => (⟨x, (0 : TangentSpace 𝓘(ℝ, E) x)⟩ : TangentBundle 𝓘(ℝ, E) X)) hg
      (n0 := x0) (smoothField_zero x0) hs
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    exact congrArg (fun v => (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) X)) (zero_add (M := E) _).symm

theorem df_unit (x : X) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f x (D.unit x) : ℝ) = rho D.c D.ε (D.f x) := by
  unfold unit
  rw [_root_.map_smul]
  change (rho D.c D.ε (D.f x) / gsq M D.J D.f x) * gsq M D.J D.f x = _
  by_cases h : gsq M D.J D.f x = 0
  · have hc := (gsq_eq_zero_iff M D.J D.f D.hf x).mp h
    have hz : rho D.c D.ε (D.f x) = 0 := by
      have hε := D.hε
      rcases D.gap x hc with h1 | h1
      · exact rho_zero _ _ hε (Or.inl (by linarith))
      · exact rho_zero _ _ hε (Or.inr (by linarith))
    rw [hz, zero_div, zero_mul]
  · rw [div_mul_cancel₀ _ h]

/-- The vector fields tangent to the levels. -/
def Z (i : Fin D.m) (x : X) : TangentSpace 𝓘(ℝ, E) x :=
  rho D.c D.ε (D.f x) • D.W i x +
    (-(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f x (D.W i x) : ℝ)) • D.unit x

theorem smooth_df (i : Fin D.m) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun x => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f x (D.W i x) : ℝ)) := by
  intro x0
  have h := contMDiffAt_omega M (IN := 𝓘(ℝ, E))
    (P := fun x => (⟨x, AN.hamiltonianField M.symp D.f x⟩ : TangentBundle 𝓘(ℝ, E) X))
    (Q := fun x => D.W i x) (n0 := x0) (contMDiff_hamiltonian M D.f D.hf x0) (D.hW i x0)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  exact (AN.hamiltonianField_spec M.symp D.f x (D.W i x)).symm

theorem smooth_Z (i : Fin D.m) : SmoothField (D.Z i) := by
  have h1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x => rho D.c D.ε (D.f x)) :=
    (contDiff_rho D.c D.ε).contMDiff.comp D.hf
  exact smoothField_add (smoothField_smul (D.hW i) h1)
    (smoothField_smul D.smooth_unit (D.smooth_df i).neg)

theorem df_Z (i : Fin D.m) (x : X) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f x (D.Z i x) : ℝ) = (0 : ℝ) := by
  unfold Z
  rw [map_add, _root_.map_smul, _root_.map_smul]
  change rho D.c D.ε (D.f x) * (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f x (D.W i x)) +
    (-(show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f x (D.W i x))) *
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f x (D.unit x)) = 0
  rw [D.df_unit]
  ring

/-- On the window every level tangent vector is a combination of the fields. -/
theorem span_Z {x : X} (hx : x ∈ D.window) (v : E)
    (hv : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f x (show TangentSpace 𝓘(ℝ, E) x from v) : ℝ) = (0 : ℝ)) :
    ∃ a : Fin D.m → ℝ, (∑ i, a i • (show E from D.Z i x)) = v := by
  have hr : rho D.c D.ε (D.f x) = 1 := rho_one _ _ D.hε ⟨hx.1.le, hx.2.le⟩
  have hvm : v ∈ Submodule.span ℝ (Set.range fun i => (show E from D.W i x)) := by
    rw [D.span x]; trivial
  obtain ⟨a, ha⟩ := (mem_span_range_iff_exists_fun ℝ).mp hvm
  refine ⟨a, ?_⟩
  set L : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f x with hL
  have hZ : ∀ i, (show E from D.Z i x) =
      (show E from D.W i x) + (-(L (show E from D.W i x))) • (show E from D.unit x) := by
    intro i
    show rho D.c D.ε (D.f x) • (show E from D.W i x) +
      (-(L (show E from D.W i x))) • (show E from D.unit x) = _
    rw [hr, one_smul]
  have h0 : ∑ i, a i * L (show E from D.W i x) = 0 := by
    have h : L v = 0 := hv
    rw [← ha, map_sum] at h
    simpa only [_root_.map_smul, smul_eq_mul] using h
  calc ∑ i, a i • (show E from D.Z i x)
      = ∑ i, (a i • (show E from D.W i x) +
          (-(a i * L (show E from D.W i x))) • (show E from D.unit x)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hZ, smul_add, smul_smul, mul_neg]
    _ = v := by
        rw [Finset.sum_add_distrib, ha, ← Finset.sum_smul, Finset.sum_neg_distrib, h0, neg_zero,
          zero_smul, add_zero]

/-! ### The flows -/

def φ : SmoothFlow D.unit := Classical.choice (exists_smoothFlow D.unit D.smooth_unit)

def θ (i : Fin D.m) : SmoothFlow (D.Z i) :=
  Classical.choice (exists_smoothFlow (D.Z i) (D.smooth_Z i))

/-- Parameters. -/
abbrev P := EuclideanSpace ℝ (Fin D.m)

/-- The composed level preserving flow. -/
def Θ (t : D.P) (x : X) : X := compFlow D.θ (List.finRange D.m) t x

/-- The inverse of `Θ t`. -/
def Θi (t : D.P) (x : X) : X := compFlow D.θ (List.finRange D.m).reverse (-t) x

theorem Θ_zero (x : X) : D.Θ 0 x = x := compFlow_zero D.θ _ x

theorem Θi_Θ (t : D.P) (x : X) : D.Θi t (D.Θ t x) = x := compFlow_inv_left D.θ _ t x

theorem Θ_Θi (t : D.P) (x : X) : D.Θ t (D.Θi t x) = x := compFlow_inv_right D.θ _ t x

theorem f_Θ (t : D.P) (x : X) : D.f (D.Θ t x) = D.f x :=
  compFlow_level D.θ D.hf D.df_Z _ t x

theorem f_Θi (t : D.P) (x : X) : D.f (D.Θi t x) = D.f x :=
  compFlow_level D.θ D.hf D.df_Z _ (-t) x

theorem smooth_Θ : ContMDiff (𝓘(ℝ, D.P).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
    (fun z : D.P × X => D.Θ z.1 z.2) := compFlow_smooth D.θ _

theorem smooth_Θi : ContMDiff (𝓘(ℝ, D.P).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
    (fun z : D.P × X => D.Θi z.1 z.2) :=
  (compFlow_smooth D.θ (List.finRange D.m).reverse).comp
    (contMDiff_fst.neg.prod_mk contMDiff_snd)

/-- The reference level. -/
def c' : ℝ := D.c + 2 * D.ε

/-- Projection along the normalised gradient to the reference level. -/
def proj (x : X) : X := D.φ.act (D.c' - D.f x) x

theorem smooth_proj : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ D.proj :=
  D.φ.smooth.comp (((contMDiff_const (c := D.c')).sub D.hf).prod_mk contMDiff_id)

theorem f_shift {x : X} {r : ℝ} (hx : D.f x ∈ Icc (D.c + D.ε / 2) (D.c + 7 * D.ε / 2))
    (hr : D.f x + r ∈ Icc (D.c + D.ε / 2) (D.c + 7 * D.ε / 2)) :
    D.f (D.φ.act r x) = D.f x + r :=
  D.φ.level_add D.hf D.df_unit (rho_nonneg _ _) (rho_le_one _ _)
    (fun s hs => rho_one _ _ D.hε hs) x r hx hr

theorem c'_mem : D.c' ∈ Icc (D.c + D.ε / 2) (D.c + 7 * D.ε / 2) := by
  have := D.hε
  unfold c'
  constructor <;> linarith

theorem f_proj {x : X} (hx : D.f x ∈ Icc (D.c + D.ε / 2) (D.c + 7 * D.ε / 2)) :
    D.f (D.proj x) = D.c' := by
  have h := D.f_shift hx (r := D.c' - D.f x) (by rw [add_sub_cancel]; exact D.c'_mem)
  rw [add_sub_cancel] at h
  exact h

/-- The holonomy change. -/
def Ψ (t : D.P) (x : X) : X := D.φ.act (D.f x - D.c') (D.Θ (beta D.c D.ε (D.f x) • t) (D.proj x))

theorem smooth_Ψ : ContMDiff (𝓘(ℝ, D.P).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
    (fun z : D.P × X => D.Ψ z.1 z.2) := by
  have h1 : ContMDiff (𝓘(ℝ, D.P).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun z : D.P × X => D.f z.2 - D.c') := (D.hf.comp contMDiff_snd).sub contMDiff_const
  have h2 : ContMDiff (𝓘(ℝ, D.P).prod 𝓘(ℝ, E)) 𝓘(ℝ, D.P) ∞
      (fun z : D.P × X => beta D.c D.ε (D.f z.2) • z.1) :=
    ((contDiff_beta D.c D.ε).contMDiff.comp (D.hf.comp contMDiff_snd)).smul contMDiff_fst
  exact D.φ.smooth.comp (h1.prod_mk (D.smooth_Θ.comp (h2.prod_mk
    (D.smooth_proj.comp contMDiff_snd))))

theorem f_Ψ (t : D.P) {x : X} (hx : D.f x ∈ Icc (D.c + D.ε / 2) (D.c + 7 * D.ε / 2)) :
    D.f (D.Ψ t x) = D.f x := by
  have h1 : D.f (D.Θ (beta D.c D.ε (D.f x) • t) (D.proj x)) = D.c' := by
    rw [D.f_Θ, D.f_proj hx]
  have h := D.f_shift (x := D.Θ (beta D.c D.ε (D.f x) • t) (D.proj x)) (r := D.f x - D.c')
    (by rw [h1]; exact D.c'_mem) (by rw [h1, add_sub_cancel]; exact hx)
  unfold Ψ
  rw [h, h1, add_sub_cancel]

/-! ### The perturbing field -/

/-- Auxiliary family whose derivative in the second variable is the perturbing field. -/
def H (t : D.P) (y : X) (s : ℝ) : X :=
  D.φ.act (D.f y - D.c') (D.Θ (beta D.c D.ε s • t)
    (D.Θi (beta D.c D.ε (D.f y) • t) (D.proj y)))

theorem H_self (t : D.P) (y : X) : D.H t y (D.f y) = y := by
  unfold H proj
  rw [D.Θ_Θi, ← D.φ.compose, sub_add_sub_cancel, sub_self, D.φ.initial]

theorem smooth_H (t : D.P) : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
    (fun z : X × ℝ => D.H t z.1 z.2) := by
  have h1 : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : X × ℝ => D.f z.1 - D.c') := (D.hf.comp contMDiff_fst).sub contMDiff_const
  have h2 : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, D.P) ∞
      (fun z : X × ℝ => beta D.c D.ε z.2 • t) :=
    ((contDiff_beta D.c D.ε).contMDiff.comp contMDiff_snd).smul contMDiff_const
  have h3 : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, D.P) ∞
      (fun z : X × ℝ => beta D.c D.ε (D.f z.1) • t) :=
    ((contDiff_beta D.c D.ε).contMDiff.comp (D.hf.comp contMDiff_fst)).smul contMDiff_const
  have h4 : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
      (fun z : X × ℝ => D.Θi (beta D.c D.ε (D.f z.1) • t) (D.proj z.1)) :=
    D.smooth_Θi.comp (h3.prod_mk (D.smooth_proj.comp contMDiff_fst))
  exact D.φ.smooth.comp (h1.prod_mk (D.smooth_Θ.comp (h2.prod_mk h4)))

/-- The perturbing field, before rescaling by the squared gradient. -/
def Yl (t : D.P) (y : X) : TangentSpace 𝓘(ℝ, E) y :=
  mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (D.H t y) (D.f y) (1 : ℝ)

theorem smooth_Yl (t : D.P) : SmoothField (D.Yl t) := by
  intro y0
  refine (Bundle.contMDiffAt_section (IB := 𝓘(ℝ, E)) (F := E)
    (E := (TangentSpace 𝓘(ℝ, E) : X → Type _)) (D.Yl t) y0).mpr ?_
  have h := ContMDiffAt.mfderiv (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E)) (m := ∞)
    (n := ∞) (x₀ := y0) (fun y s => D.H t y s) D.f ((D.smooth_H t) (y0, D.f y0)) (D.hf y0)
    (le_of_eq rfl)
  have h1 := h.clm_apply (contMDiffAt_const (c := (1 : ℝ)))
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : X → Type _) y0 with he
  have hb : ∀ᶠ y in 𝓝 y0, y ∈ e.baseSet :=
    e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ _)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hb] with y hy
  have e0 : D.H t y0 (D.f y0) = y0 := D.H_self t y0
  have e1 : D.H t y (D.f y) = y := D.H_self t y
  have key : ∀ a b : X, a = y0 → b = y → ∀ w : E,
      (e ⟨y, w⟩).2 = (trivializationAt E (TangentSpace 𝓘(ℝ, E) : X → Type _) a
        ).continuousLinearMapAt ℝ b w := by
    rintro a b rfl rfl w
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply, if_pos hy]
  show (e ⟨y, D.Yl t y⟩).2 = inTangentCoordinates 𝓘(ℝ, ℝ) 𝓘(ℝ, E) D.f
    (fun y => D.H t y (D.f y)) (fun y => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (D.H t y) (D.f y)) y0 y 1
  unfold inTangentCoordinates ContinuousLinearMap.inCoordinates
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hs : ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) (D.f y0)).symmL ℝ (D.f y)
      (1 : ℝ)) = (1 : ℝ) := by
    rw [TangentBundle.symmL_model_space]
    rfl
  rw [hs]
  exact key _ _ e0 e1 _

theorem Yl_zero_of (t : D.P) {y : X}
    (hy : D.f y < D.c + 3 * D.ε / 2 ∨ D.c + 5 * D.ε / 2 < D.f y) : D.Yl t y = 0 := by
  have hε := D.hε
  have hconst : D.H t y =ᶠ[𝓝 (D.f y)] fun _ => D.H t y (D.f y) := by
    rcases hy with h | h
    · filter_upwards [Iio_mem_nhds h] with s hs
      unfold H
      rw [beta_zero _ _ hε hs.le, beta_zero _ _ hε h.le]
    · filter_upwards [Ioi_mem_nhds h] with s hs
      unfold H
      rw [beta_one _ _ hε hs.le, beta_one _ _ hε h.le]
  unfold Yl
  rw [hconst.mfderiv_eq, mfderiv_const]
  rfl

theorem df_Yl (t : D.P) (y : X) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f y (D.Yl t y) : ℝ) = (0 : ℝ) := by
  have hε := D.hε
  by_cases hy : y ∈ D.window
  swap
  · have h : D.f y < D.c + 3 * D.ε / 2 ∨ D.c + 5 * D.ε / 2 < D.f y := by
      by_contra hne
      push_neg at hne
      exact hy ⟨by linarith [hne.1], by linarith [hne.2]⟩
    rw [D.Yl_zero_of t h, map_zero]
  have hw : D.f y ∈ Icc (D.c + D.ε / 2) (D.c + 7 * D.ε / 2) := ⟨hy.1.le, hy.2.le⟩
  have hconst : (D.f ∘ D.H t y) = fun _ => D.f y := by
    funext s
    have h1 : D.f (D.Θ (beta D.c D.ε s • t)
        (D.Θi (beta D.c D.ε (D.f y) • t) (D.proj y))) = D.c' := by
      rw [D.f_Θ, D.f_Θi, D.f_proj hw]
    have h := D.f_shift (x := D.Θ (beta D.c D.ε s • t)
      (D.Θi (beta D.c D.ε (D.f y) • t) (D.proj y))) (r := D.f y - D.c')
      (by rw [h1]; exact D.c'_mem) (by rw [h1, add_sub_cancel]; exact hw)
    show D.f (D.H t y s) = D.f y
    unfold H
    rw [h, h1, add_sub_cancel]
  have hHs : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (D.H t y) (D.f y) := by
    have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (D.H t y) :=
      (D.smooth_H t).comp ((contMDiff_const (c := y)).prod_mk contMDiff_id)
    exact (h _).mdifferentiableAt (by exact_mod_cast le_top)
  have hfd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f (D.H t y (D.f y)) :=
    (D.hf _).mdifferentiableAt (by exact_mod_cast le_top)
  have h := mfderiv_comp (D.f y) hfd hHs
  rw [hconst, mfderiv_const] at h
  have h' := DFunLike.congr_fun h (1 : ℝ)
  have key : ∀ z : X, z = y → ∀ w : E,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f z w : ℝ) = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f y w : ℝ) := by
    rintro z rfl w
    rfl
  exact (key _ (D.H_self t y) (D.Yl t y)).symm.trans h'.symm

/-- The field added to the gradient. -/
def Y (t : D.P) (y : X) : TangentSpace 𝓘(ℝ, E) y := gsq M D.J D.f y • D.Yl t y

theorem smooth_Y (t : D.P) : SmoothField (D.Y t) :=
  smoothField_smul (D.smooth_Yl t) (continuous_gsq M D.J D.f D.hf)

/-- The region where nothing changes. -/
def U : Set X := {y | D.f y < D.c + 5 * D.ε / 4 ∨ D.c + 11 * D.ε / 4 < D.f y}

theorem isOpen_U : IsOpen D.U :=
  (isOpen_lt D.hf.continuous continuous_const).union (isOpen_lt continuous_const D.hf.continuous)

theorem Yl_U (t : D.P) {y : X} (hy : y ∈ D.U) : D.Yl t y = 0 := by
  have hε := D.hε
  refine D.Yl_zero_of t ?_
  rcases hy with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

theorem Y_U (t : D.P) {y : X} (hy : y ∈ D.U) : D.Y t y = 0 := by
  unfold Y
  rw [D.Yl_U t hy, smul_zero]

theorem crit_U : criticalLocus E D.f ⊆ D.U := by
  intro q hq
  have hε := D.hε
  rcases D.gap q hq with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- The unit field of the perturbed flow. -/
def unit' (t : D.P) (y : X) : TangentSpace 𝓘(ℝ, E) y := D.unit y + D.Yl t y

theorem smooth_unit' (t : D.P) : SmoothField (D.unit' t) :=
  smoothField_add D.smooth_unit (D.smooth_Yl t)

theorem df_unit' (t : D.P) {y : X} (hy : y ∈ D.window) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f y (D.unit' t y) : ℝ) = (1 : ℝ) := by
  unfold unit'
  rw [map_add]
  change (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f y (D.unit y)) +
    (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f y (D.Yl t y)) = (1 : ℝ)
  have h1 : (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f y (D.unit y)) = rho D.c D.ε (D.f y) :=
    D.df_unit y
  have h2 : (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f y (D.Yl t y)) = 0 := D.df_Yl t y
  rw [h1, h2, add_zero]
  exact rho_one _ _ D.hε ⟨hy.1.le, hy.2.le⟩

def φ' (t : D.P) : SmoothFlow (D.unit' t) :=
  Classical.choice (exists_smoothFlow (D.unit' t) (D.smooth_unit' t))

theorem gradient_unit {y : X} (hy : y ∈ D.window) :
    (show E from MC.gradient D.J D.f y) = gsq M D.J D.f y • (show E from D.unit y) := by
  have hr : rho D.c D.ε (D.f y) = 1 := rho_one _ _ D.hε ⟨hy.1.le, hy.2.le⟩
  show _ = gsq M D.J D.f y •
    ((rho D.c D.ε (D.f y) / gsq M D.J D.f y) • (show E from MC.gradient D.J D.f y))
  rw [hr, smul_smul, mul_one_div_cancel (D.gsq_pos hy).ne', one_smul]

/-- The lifted curve is a flow line of the perturbed unit field. -/
theorem curve (t : D.P) {w : X} (hw : D.f w = D.c') :
    IsIntegralCurveOn (fun s => D.φ.act (s - D.c') (D.Θ (beta D.c D.ε s • t) w)) (D.unit' t)
      (Ioo (D.c + D.ε / 2) (D.c + 7 * D.ε / 2)) := by
  intro s hs
  set u : ℝ → X := fun s => D.Θ (beta D.c D.ε s • t) w with hu
  have hus : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ u :=
    D.smooth_Θ.comp (((contDiff_beta D.c D.ε).contMDiff.smul
      (contMDiff_const (c := t))).prod_mk (contMDiff_const (c := w)))
  have hud : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u s :=
    (hus s).mdifferentiableAt (by exact_mod_cast le_top)
  set u' : E := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u s (1 : ℝ) with hu'
  have huD : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u s ((1 : ℝ →L[ℝ] ℝ).smulRight u') := by
    refine hud.hasMFDerivAt.congr_mfderiv ?_
    refine ContinuousLinearMap.ext_ring ?_
    exact (one_smul ℝ u').symm
  have hr : HasDerivAt (fun s => s - D.c') 1 s := (hasDerivAt_id' s).sub_const D.c'
  have h := D.φ.hasMFDerivAt_along hr huD
  refine h.congr_mfderiv ?_
  refine congrArg ((1 : ℝ →L[ℝ] ℝ).smulRight) ?_
  have hsI : s ∈ Icc (D.c + D.ε / 2) (D.c + 7 * D.ε / 2) := ⟨hs.1.le, hs.2.le⟩
  have hfu : D.f (u s) = D.c' := by rw [hu]; simp only [D.f_Θ, hw]
  set γ : X := D.φ.act (s - D.c') (u s) with hγ
  have hfγ : D.f γ = s := by
    have h := D.f_shift (x := u s) (r := s - D.c') (by rw [hfu]; exact D.c'_mem)
      (by rw [hfu, add_sub_cancel]; exact hsI)
    rw [h, hfu, add_sub_cancel]
  have hprojγ : D.proj γ = u s := by
    unfold proj
    rw [hfγ, hγ, ← neg_sub s D.c', D.φ.neg_act]
  have hH : D.H t γ = D.φ.act (s - D.c') ∘ u := by
    funext τ
    unfold H
    rw [hfγ, hprojγ, hu]
    show D.φ.act (s - D.c') (D.Θ (beta D.c D.ε τ • t)
      (D.Θi (beta D.c D.ε s • t) (D.Θ (beta D.c D.ε s • t) w))) = _
    rw [D.Θi_Θ]
    rfl
  have hYl : (show E from D.Yl t γ) =
      (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.φ.act (s - D.c')) (u s) u') := by
    have h1 := mfderiv_comp s (D.φ.mdiff_act (s - D.c') (u s)) hud
    rw [← hH] at h1
    have h2 := DFunLike.congr_fun h1 (1 : ℝ)
    have key : ∀ a : ℝ, a = s →
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (D.H t γ) a (1 : ℝ) : E) =
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (D.H t γ) s (1 : ℝ) : E) := by
      rintro a rfl
      rfl
    exact (key _ hfγ).trans h2
  rw [one_smul]
  show (show E from D.unit γ) +
      (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.φ.act (s - D.c')) (u s) u') =
    (show E from D.unit γ) + (show E from D.Yl t γ)
  rw [hYl]

/-- Following the perturbed flow down from level `f x` undoes the holonomy change. -/
theorem descend (t : D.P) {x : X} (hx : D.f x ∈ Ico (D.c + 5 * D.ε / 2) (D.c + 7 * D.ε / 2)) :
    (D.φ' t).act (D.c + D.ε - D.f x) (D.Ψ t x) = D.φ.act (D.c + D.ε - D.f x) x := by
  have hε := D.hε
  have hxI : D.f x ∈ Icc (D.c + D.ε / 2) (D.c + 7 * D.ε / 2) :=
    ⟨by linarith [hx.1], hx.2.le⟩
  have hfw : D.f (D.proj x) = D.c' := D.f_proj hxI
  have h1 : D.f x ∈ Ioo (D.c + D.ε / 2) (D.c + 7 * D.ε / 2) :=
    ⟨by linarith [hx.1], hx.2⟩
  have h2 : D.c + D.ε ∈ Ioo (D.c + D.ε / 2) (D.c + 7 * D.ε / 2) :=
    ⟨by linarith, by linarith⟩
  have h := (D.φ' t).eq_of_integral (D.smooth_unit' t) h1 (D.curve t hfw) _ h2
  simp only at h
  have e1 : D.φ.act (D.f x - D.c') (D.Θ (beta D.c D.ε (D.f x) • t) (D.proj x)) = D.Ψ t x := rfl
  have e2 : D.φ.act (D.c + D.ε - D.c') (D.Θ (beta D.c D.ε (D.c + D.ε) • t) (D.proj x)) =
      D.φ.act (D.c + D.ε - D.f x) x := by
    rw [beta_zero _ _ hε (by linarith), zero_smul, D.Θ_zero]
    unfold proj
    rw [← D.φ.compose, sub_add_sub_cancel]
  rw [e1, e2] at h
  exact h.symm

end Band

end ImplicitAtlas.Impl.Full.MC.SmaleTransversality
