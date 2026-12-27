import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep
import ImplicitAtlas.Impl.Full.DM.StableComponents.Basic

/-!
# Gromov basis, choice independence (A): unstable rational components cannot map into a small ball

For any point `x` in a closed symplectic manifold `(X, ω)` with an `ω`-tame almost complex
structure `J`, there is an open neighborhood `U ∋ x` such that no unstable rational component `K`
of any stable `J`-holomorphic map `c : StableMap J β g n` can map entirely into `U`.

## Proof outline
1. In an extended coordinate chart `φ` around `x` composed with a linear equivalence
   `e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)`, `J` is represented by a `C^∞` family of endomorphisms
   `Je` with `Je w ∘ Je w = -id`. Choose a small ball `B(z₀, δ)` on which `‖fderiv ℝ Je w‖ ≤ C`
   and `δ ≤ 1 / (2 * C)`.
2. For any `J`-holomorphic map `v` into `B(0, δ)` on an open subset of `ℂ`, Clairaut's theorem gives
   `Δ v = (dJe(v_t)) v_s - (dJe(v_s)) v_t`, hence `Δ (‖v‖²) ≥ ‖v_s‖² + ‖v_t‖² ≥ 0`.
3. A Hopf-barrier strong maximum principle shows that a subharmonic `C²` function on a compact
   connected Riemann surface is constant. Thus `‖v‖²` is constant on `K`, forcing `dv = 0` on `K`,
   so `u ∘ ν` is constant on `K`.
4. Adapting `ImplicitAtlas.Full.DM.Impl.StableComponents.noUnstableRational_of_isStable`, the
   scalings of the unstable rational component `K ≃ ℂP¹` fixing its ≤ 2 special points extend by
   the identity outside `K` to infinitely many distinct automorphisms of the domain preserving
   markings and `u`, contradicting `c.stable`.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.AN.RiemannSphere
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceConstant

/-! ### Part 1: Laplacian and Hopf strong maximum principle on `ℂ` -/

/-- The coordinate Laplacian `∂²h/∂s² + ∂²h/∂t²` of a function `h : ℂ → ℝ`. -/
def laplacian (h : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ (fun w => fderiv ℝ h w 1) z 1 +
    fderiv ℝ (fun w => fderiv ℝ h w Complex.I) z Complex.I

/-- At an interior local maximum of a `C²` function `f : ℝ → ℝ`, the second derivative is `≤ 0`. -/
private lemma snd_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {a : ℝ}
    (hmax : IsLocalMax f a) (hf : ContDiffAt ℝ 2 f a) :
    deriv (deriv f) a ≤ 0 := by
  by_contra hpos
  push_neg at hpos
  have hf1 : ContDiffAt ℝ 1 (deriv f) a := by
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) a := hf.fderiv_right (by norm_num)
    have heq : deriv f = fun x => fderiv ℝ f x 1 := by
      funext x; rw [fderiv_deriv]
    rw [heq]
    exact hfd.clm_apply contDiffAt_const
  have hd2 : HasDerivAt (deriv f) (deriv (deriv f) a) a :=
    (hf1.differentiableAt le_rfl).hasDerivAt
  have hd1_zero : deriv f a = 0 := hmax.deriv_eq_zero
  -- By the definition of `HasDerivAt`, `deriv f t > 0` for `t ∈ (a, a + η)`.
  have hslope : Tendsto (fun t => (t - a)⁻¹ * (deriv f t - deriv f a)) (𝓝[≠] a)
      (𝓝 (deriv (deriv f) a)) := by
    have h1 : Tendsto (fun t => slope (deriv f) a t) (𝓝[≠] a) (𝓝 (deriv (deriv f) a)) :=
      hasDerivAt_iff_tendsto_slope.mp hd2
    simpa [slope_def_field, div_eq_inv_mul, mul_comm] using h1
  have hev_slope : ∀ᶠ t in 𝓝[≠] a, 0 < (t - a)⁻¹ * (deriv f t - deriv f a) :=
    hslope.eventually (Ioi_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff] at hev_slope
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hev_slope
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.eventually_nhds_iff.mp hmax
  -- `f` is `C²` on a neighborhood of `a`, hence differentiable on a small ball around `a`.
  have hdiff_ev : ∀ᶠ t in 𝓝 a, DifferentiableAt ℝ f t :=
    (hf.eventually (by simp)).mono (fun _ ht => ht.differentiableAt (by norm_num))
  obtain ⟨ε₃, hε₃, hball₃⟩ := Metric.eventually_nhds_iff.mp hdiff_ev
  set η : ℝ := min (min ε₁ ε₂) ε₃ / 2 with hη_def
  have hη : 0 < η := by positivity
  have hmono : StrictMonoOn f (Icc a (a + η)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a (a + η))
    · intro t ht
      refine (hball₃ ?_).continuousAt.continuousWithinAt
      rw [Real.dist_eq, abs_lt]
      have h1 : η < ε₃ := by
        have : min (min ε₁ ε₂) ε₃ ≤ ε₃ := min_le_right _ _
        linarith [hη_def]
      constructor <;> linarith [ht.1, ht.2]
    · intro t ht
      rw [interior_Icc] at ht
      have hta : 0 < t - a := sub_pos.mpr ht.1
      have htne : t ≠ a := ne_of_gt ht.1
      have hdist : dist t a < ε₁ := by
        rw [Real.dist_eq, abs_of_pos hta]
        have : min (min ε₁ ε₂) ε₃ ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
        linarith [ht.2, hη_def]
      have hpos' : 0 < (t - a)⁻¹ * (deriv f t - deriv f a) := hball₁ hdist htne
      rw [hd1_zero, sub_zero] at hpos'
      nlinarith [inv_pos.mpr hta]
  have hlt : f a < f (a + η) := hmono (left_mem_Icc.mpr (by linarith))
    (right_mem_Icc.mpr (by linarith)) (by linarith)
  have hle : f (a + η) ≤ f a := by
    apply hball₂
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη]
    have : min (min ε₁ ε₂) ε₃ ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
    linarith [hη_def]
  linarith

/-- Directional second derivative along `v : ℂ` equals the `1D` second derivative of `t ↦ h (z + t • v)`. -/
private lemma snd_fderiv_eq_deriv_deriv {h : ℂ → ℝ} {z : ℂ} (v : ℂ)
    (hh : ContDiffAt ℝ 2 h z) :
    fderiv ℝ (fun w => fderiv ℝ h w v) z v = deriv (deriv (fun t : ℝ => h (z + t • v))) 0 := by
  let γ : ℝ → ℂ := fun t => z + t • v
  have hγ_diff : ∀ t : ℝ, HasDerivAt γ v t := by
    intro t
    simpa using (hasDerivAt_const t z).add ((hasDerivAt_id t).smul_const v)
  have hγ0 : γ 0 = z := by simp [γ]
  have hh_ev : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ h w :=
    (hh.eventually (by simp)).mono (fun _ hw => hw.differentiableAt (by norm_num))
  have hγ_tend : Tendsto γ (𝓝 0) (𝓝 z) := by
    simpa [hγ0] using (hγ_diff 0).continuousAt.tendsto
  have hderiv_ev : deriv (fun t : ℝ => h (γ t)) =ᶠ[𝓝 0] fun t => fderiv ℝ h (γ t) v := by
    filter_upwards [hγ_tend.eventually hh_ev] with t ht
    exact ((ht.hasFDerivAt.comp_hasDerivAt t (hγ_diff t))).deriv
  have h1 : deriv (deriv (fun t : ℝ => h (γ t))) 0 =
      deriv (fun t => fderiv ℝ h (γ t) v) 0 := hderiv_ev.deriv_eq
  rw [h1]
  have hfv : DifferentiableAt ℝ (fun w => fderiv ℝ h w v) z := by
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ h) z := hh.fderiv_right (by norm_num)
    exact ((hfd.clm_apply contDiffAt_const).differentiableAt le_rfl)
  have hfv0 : HasFDerivAt (fun w => fderiv ℝ h w v)
      (fderiv ℝ (fun w => fderiv ℝ h w v) z) (γ 0) := by
    rw [hγ0]; exact hfv.hasFDerivAt
  have hcomp := hfv0.comp_hasDerivAt 0 (hγ_diff 0)
  exact hcomp.deriv.symm

/-- At an interior local maximum of a `C²` function `h : ℂ → ℝ`, `laplacian h z ≤ 0`. -/
private lemma laplacian_nonpos_of_isLocalMax {h : ℂ → ℝ} {z : ℂ}
    (hmax : IsLocalMax h z) (hh : ContDiffAt ℝ 2 h z) :
    laplacian h z ≤ 0 := by
  have hdir : ∀ v : ℂ, fderiv ℝ (fun w => fderiv ℝ h w v) z v ≤ 0 := by
    intro v
    rw [snd_fderiv_eq_deriv_deriv v hh]
    let γ : ℝ → ℂ := fun t => z + t • v
    have hγ0 : γ 0 = z := by simp [γ]
    have hγ_cont : ContinuousAt γ 0 := by
      have : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
      exact this.continuousAt
    have hγ_cd : ContDiffAt ℝ 2 γ 0 :=
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
    have hmax' : IsLocalMax h (γ 0) := by rwa [hγ0]
    have hh' : ContDiffAt ℝ 2 h (γ 0) := by rwa [hγ0]
    have hmax1 : IsLocalMax (fun t : ℝ => h (γ t)) 0 :=
      hmax'.comp_tendsto hγ_cont.tendsto
    have hh1 : ContDiffAt ℝ 2 (fun t : ℝ => h (γ t)) 0 :=
      hh'.comp 0 hγ_cd
    exact snd_deriv_nonpos_of_isLocalMax hmax1 hh1
  unfold laplacian
  linarith [hdir 1, hdir Complex.I]

/-- Linearity of `laplacian` for `C²` functions. -/
private lemma laplacian_add_const_mul {h w : ℂ → ℝ} {z : ℂ} (ε : ℝ)
    (hh : ContDiffAt ℝ 2 h z) (hw : ContDiffAt ℝ 2 w z) :
    laplacian (fun u => h u + ε * w u) z = laplacian h z + ε * laplacian w z := by
  have hdir : ∀ v : ℂ,
      fderiv ℝ (fun u => fderiv ℝ (fun y => h y + ε * w y) u v) z v =
        fderiv ℝ (fun u => fderiv ℝ h u v) z v + ε * fderiv ℝ (fun u => fderiv ℝ w u v) z v := by
    intro v
    have h1 : ∀ᶠ u in 𝓝 z, DifferentiableAt ℝ h u :=
      (hh.eventually (by simp)).mono (fun _ hu => hu.differentiableAt (by norm_num))
    have h2 : ∀ᶠ u in 𝓝 z, DifferentiableAt ℝ w u :=
      (hw.eventually (by simp)).mono (fun _ hu => hu.differentiableAt (by norm_num))
    have hev : (fun u => fderiv ℝ (fun y => h y + ε * w y) u v) =ᶠ[𝓝 z]
        (fun u => fderiv ℝ h u v + ε * fderiv ℝ w u v) := by
      filter_upwards [h1, h2] with u hu1 hu2
      have := (hu1.hasFDerivAt.add (hu2.hasFDerivAt.const_mul ε)).fderiv
      rw [this]
      simp
    rw [hev.fderiv_eq]
    have d1 : DifferentiableAt ℝ (fun u => fderiv ℝ h u v) z :=
      ((hh.fderiv_right (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl
    have d2 : DifferentiableAt ℝ (fun u => fderiv ℝ w u v) z :=
      ((hw.fderiv_right (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl
    rw [(d1.hasFDerivAt.add (d2.hasFDerivAt.const_mul ε)).fderiv]
    simp
  unfold laplacian
  rw [hdir 1, hdir Complex.I]
  ring

/-- The Hopf barrier `z ↦ exp (-α ‖z - p'‖²) - exp (-α r'²)` has explicit Laplacian
`4 α (α ‖z - p'‖² - 1) exp (-α ‖z - p'‖²)`. -/
private lemma laplacian_hopfBarrier (p' : ℂ) (α r' : ℝ) (z : ℂ) :
    laplacian (fun u : ℂ => Real.exp (-α * ‖u - p'‖ ^ 2) - Real.exp (-α * r' ^ 2)) z =
      4 * α * (α * ‖z - p'‖ ^ 2 - 1) * Real.exp (-α * ‖z - p'‖ ^ 2) := by
  let g : ℂ → ℝ := fun u => Real.exp (-α * ‖u - p'‖ ^ 2) - Real.exp (-α * r' ^ 2)
  have hsq_eq : ∀ u : ℂ, ‖u - p'‖ ^ 2 = (u.re - p'.re) ^ 2 + (u.im - p'.im) ^ 2 := by
    intro u
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  have hg_cd : ContDiff ℝ ∞ g := by
    have hsq : ContDiff ℝ ∞ (fun u : ℂ => ‖u - p'‖ ^ 2) := by
      have : (fun u : ℂ => ‖u - p'‖ ^ 2) = fun u => (u.re - p'.re) ^ 2 + (u.im - p'.im) ^ 2 :=
        funext hsq_eq
      rw [this]
      exact ((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add
        ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)
    exact (Real.contDiff_exp.comp (contDiff_const.mul hsq)).sub contDiff_const
  have hg2 : ContDiffAt ℝ 2 g z := (hg_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  -- Compute 1D second derivatives along `1` and `I`.
  have h1 : fderiv ℝ (fun w => fderiv ℝ g w 1) z 1 =
      (4 * α ^ 2 * (z.re - p'.re) ^ 2 - 2 * α) * Real.exp (-α * ‖z - p'‖ ^ 2) := by
    rw [snd_fderiv_eq_deriv_deriv 1 hg2]
    set a : ℝ := z.re - p'.re
    set b : ℝ := z.im - p'.im
    have hnorm : ‖z - p'‖ ^ 2 = a ^ 2 + b ^ 2 := hsq_eq z
    have hfun : (fun t : ℝ => g (z + t • (1 : ℂ))) =
        fun t : ℝ => Real.exp (-α * ((a + t) ^ 2 + b ^ 2)) - Real.exp (-α * r' ^ 2) := by
      funext t
      simp only [g, hsq_eq]
      congr 1; congr 1; congr 1
      simp only [a, b, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im]
      ring
    rw [hfun]
    have hd1 : deriv (fun t : ℝ => Real.exp (-α * ((a + t) ^ 2 + b ^ 2)) - Real.exp (-α * r' ^ 2)) =
        fun t : ℝ => (-2 * α * (a + t)) * Real.exp (-α * ((a + t) ^ 2 + b ^ 2)) := by
      funext t
      have hinner : HasDerivAt (fun s : ℝ => -α * ((a + s) ^ 2 + b ^ 2)) (-2 * α * (a + t)) t := by
        have h_at : HasDerivAt (fun s : ℝ => a + s) 1 t := by
          simpa using (hasDerivAt_const t a).add (hasDerivAt_id t)
        have h_sq : HasDerivAt (fun s : ℝ => (a + s) ^ 2 + b ^ 2) (2 * (a + t) * 1) t := by
          simpa using (h_at.pow 2).add (hasDerivAt_const t (b ^ 2))
        convert h_sq.const_mul (-α) using 1; ring
      have hexp := (hinner.exp).sub (hasDerivAt_const t (Real.exp (-α * r' ^ 2)))
      rw [hexp.deriv]; ring
    rw [hd1]
    have hinner0 : HasDerivAt (fun s : ℝ => -α * ((a + s) ^ 2 + b ^ 2)) (-2 * α * (a + 0)) 0 := by
      have h_at : HasDerivAt (fun s : ℝ => a + s) 1 0 := by
        simpa using (hasDerivAt_const 0 a).add (hasDerivAt_id 0)
      have h_sq : HasDerivAt (fun s : ℝ => (a + s) ^ 2 + b ^ 2) (2 * (a + 0) * 1) 0 := by
        simpa using (h_at.pow 2).add (hasDerivAt_const 0 (b ^ 2))
      convert h_sq.const_mul (-α) using 1; ring
    have hlin0 : HasDerivAt (fun s : ℝ => -2 * α * (a + s)) (-2 * α) 0 := by
      have h_at : HasDerivAt (fun s : ℝ => a + s) 1 0 := by
        simpa using (hasDerivAt_const 0 a).add (hasDerivAt_id 0)
      convert h_at.const_mul (-2 * α) using 1; ring
    have hprod := hlin0.mul hinner0.exp
    rw [hprod.deriv, hnorm]
    ring
  have h2 : fderiv ℝ (fun w => fderiv ℝ g w Complex.I) z Complex.I =
      (4 * α ^ 2 * (z.im - p'.im) ^ 2 - 2 * α) * Real.exp (-α * ‖z - p'‖ ^ 2) := by
    rw [snd_fderiv_eq_deriv_deriv Complex.I hg2]
    set a : ℝ := z.re - p'.re
    set b : ℝ := z.im - p'.im
    have hnorm : ‖z - p'‖ ^ 2 = a ^ 2 + b ^ 2 := hsq_eq z
    have hfun : (fun t : ℝ => g (z + t • Complex.I)) =
        fun t : ℝ => Real.exp (-α * (a ^ 2 + (b + t) ^ 2)) - Real.exp (-α * r' ^ 2) := by
      funext t
      simp only [g, hsq_eq]
      congr 1; congr 1; congr 1
      simp only [a, b, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      ring
    rw [hfun]
    have hd1 : deriv (fun t : ℝ => Real.exp (-α * (a ^ 2 + (b + t) ^ 2)) - Real.exp (-α * r' ^ 2)) =
        fun t : ℝ => (-2 * α * (b + t)) * Real.exp (-α * (a ^ 2 + (b + t) ^ 2)) := by
      funext t
      have hinner : HasDerivAt (fun s : ℝ => -α * (a ^ 2 + (b + s) ^ 2)) (-2 * α * (b + t)) t := by
        have h_bt : HasDerivAt (fun s : ℝ => b + s) 1 t := by
          simpa using (hasDerivAt_const t b).add (hasDerivAt_id t)
        have h_sq : HasDerivAt (fun s : ℝ => a ^ 2 + (b + s) ^ 2) (2 * (b + t) * 1) t := by
          simpa using (hasDerivAt_const t (a ^ 2)).add (h_bt.pow 2)
        convert h_sq.const_mul (-α) using 1; ring
      have hexp := (hinner.exp).sub (hasDerivAt_const t (Real.exp (-α * r' ^ 2)))
      rw [hexp.deriv]; ring
    rw [hd1]
    have hinner0 : HasDerivAt (fun s : ℝ => -α * (a ^ 2 + (b + s) ^ 2)) (-2 * α * (b + 0)) 0 := by
      have h_bt : HasDerivAt (fun s : ℝ => b + s) 1 0 := by
        simpa using (hasDerivAt_const 0 b).add (hasDerivAt_id 0)
      have h_sq : HasDerivAt (fun s : ℝ => a ^ 2 + (b + s) ^ 2) (2 * (b + 0) * 1) 0 := by
        simpa using (hasDerivAt_const 0 (a ^ 2)).add (h_bt.pow 2)
      convert h_sq.const_mul (-α) using 1; ring
    have hlin0 : HasDerivAt (fun s : ℝ => -2 * α * (b + s)) (-2 * α) 0 := by
      have h_bt : HasDerivAt (fun s : ℝ => b + s) 1 0 := by
        simpa using (hasDerivAt_const 0 b).add (hasDerivAt_id 0)
      convert h_bt.const_mul (-2 * α) using 1; ring
    have hprod := hlin0.mul hinner0.exp
    rw [hprod.deriv, hnorm]
    ring
  have hnorm : ‖z - p'‖ ^ 2 = (z.re - p'.re) ^ 2 + (z.im - p'.im) ^ 2 := hsq_eq z
  unfold laplacian
  change fderiv ℝ (fun w => fderiv ℝ g w 1) z 1 +
    fderiv ℝ (fun w => fderiv ℝ g w Complex.I) z Complex.I = _
  rw [h1, h2, hnorm]
  ring

set_option maxHeartbeats 400000 in
/-- Local Hopf strong maximum principle on an open set `W ⊆ ℂ`: if `h` is `C²` on `W`,
satisfies `laplacian h ≥ 0` on `W`, `h ≤ M` on `W`, and `h w₀ = M` at `w₀ ∈ W`, then `h ≡ M`
on a ball around `w₀`. -/
private lemma strong_max_principle_local {W : Set ℂ} (hW : IsOpen W) {h : ℂ → ℝ}
    (hh : ContDiffOn ℝ 2 h W) {w₀ : ℂ} (hw₀ : w₀ ∈ W) {M : ℝ}
    (hle : ∀ w ∈ W, h w ≤ M) (heq : h w₀ = M)
    (hsub : ∀ w ∈ W, 0 ≤ laplacian h w) :
    ∃ r > 0, Metric.ball w₀ r ⊆ W ∧ ∀ w ∈ Metric.ball w₀ r, h w = M := by
  obtain ⟨R, hR, hballR⟩ := Metric.isOpen_iff.mp hW w₀ hw₀
  refine ⟨R / 4, by positivity, (Metric.ball_subset_ball (by linarith)).trans hballR, ?_⟩
  intro p hp
  by_contra hne
  have hpW : p ∈ W := hballR (Metric.ball_subset_ball (by linarith) hp)
  have hp_lt : h p < M := lt_of_le_of_ne (hle p hpW) hne
  -- Find a closest point `q` to `p` in `S_cl = closedBall w₀ (R/2) ∩ {h = M}`.
  have hcb_sub : Metric.closedBall w₀ (R / 2) ⊆ W :=
    (Metric.closedBall_subset_ball (by linarith)).trans hballR
  let S_cl : Set ℂ := Metric.closedBall w₀ (R / 2) ∩ {z | h z = M}
  have hS_ne : S_cl.Nonempty := ⟨w₀, Metric.mem_closedBall_self (by positivity), heq⟩
  have hS_comp : IsCompact S_cl := by
    have hcont : ContinuousOn h (Metric.closedBall w₀ (R / 2)) :=
      (hh.continuousOn).mono hcb_sub
    have hclosed : IsClosed {z : Metric.closedBall w₀ (R / 2) | h z.1 = M} :=
      isClosed_eq hcont.restrict continuous_const
    have hcomp_sub : IsCompact ((Subtype.val : Metric.closedBall w₀ (R / 2) → ℂ) ''
        {z : Metric.closedBall w₀ (R / 2) | h z.1 = M}) := by
      haveI : CompactSpace (Metric.closedBall w₀ (R / 2)) :=
        isCompact_iff_compactSpace.mp (isCompact_closedBall w₀ (R / 2))
      exact hclosed.isCompact.image continuous_subtype_val
    convert hcomp_sub using 1
    ext z
    simp [S_cl, and_comm]
  obtain ⟨q, hqS, hqmin⟩ := hS_comp.exists_isMinOn hS_ne
    (continuous_id.dist continuous_const).continuousOn
  set r : ℝ := dist q p
  have hr_pos : 0 < r := by
    rw [dist_pos]
    intro hqp
    exact hne (hqp ▸ hqS.2)
  have hr_lt : r < R / 4 := by
    have h1 : r ≤ dist w₀ p := hqmin ⟨Metric.mem_closedBall_self (by positivity), heq⟩
    have h2 : dist w₀ p < R / 4 := by simpa [dist_comm] using hp
    linarith
  -- Every point in `Metric.ball p r` satisfies `h z < M`.
  have hball_lt : ∀ z ∈ Metric.ball p r, h z < M := by
    intro z hz
    have hz_cb : z ∈ Metric.closedBall w₀ (R / 2) := by
      rw [Metric.mem_closedBall]
      have h1 : dist z p < r := hz
      have h2 : dist p w₀ < R / 4 := hp
      linarith [dist_triangle z p w₀]
    have hzW : z ∈ W := hcb_sub hz_cb
    refine lt_of_le_of_ne (hle z hzW) ?_
    intro hzeq
    have : r ≤ dist z p := hqmin ⟨hz_cb, hzeq⟩
    linarith [Metric.mem_ball.mp hz]
  -- Tangent inner ball centered at `p' = (p + q) / 2` of radius `r' = r / 2`.
  set p' : ℂ := (p + q) / 2
  set r' : ℝ := r / 2 with hr'_def
  have hr'_pos : 0 < r' := by positivity
  have hqp' : ‖q - p'‖ = r' := by
    have : q - p' = ((1 / 2 : ℝ) : ℂ) * (q - p) := by simp [p']; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
    ring
  -- Parallelogram law: every `z ∈ closedBall p' r' \ {q}` lies in `ball p r`.
  have hcb_p'_lt : ∀ z ∈ Metric.closedBall p' r', z ≠ q → h z < M := by
    intro z hz hzq
    apply hball_lt
    rw [Metric.mem_ball, dist_eq_norm]
    have hpara : ‖z - p‖ ^ 2 + ‖z - q‖ ^ 2 = 2 * ‖z - p'‖ ^ 2 + 2 * ‖q - p'‖ ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, p', Complex.add_re,
        Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
      ring
    have hz1 : ‖z - p'‖ ≤ r' := by simpa [dist_eq_norm] using hz
    have hz2 : 0 < ‖z - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzq)
    have hr2 : r = 2 * r' := by linarith [hr'_def]
    have hz1_sq : ‖z - p'‖ ^ 2 ≤ r' ^ 2 := by nlinarith [norm_nonneg (z - p')]
    have hz2_sq : 0 < ‖z - q‖ ^ 2 := sq_pos_of_pos hz2
    have hsq : ‖z - p‖ ^ 2 < r ^ 2 := by
      nlinarith [hpara, hz1_sq, hz2_sq, hqp', hr2]
    nlinarith [norm_nonneg (z - p)]
  -- Small closed ball `D = closedBall q (r'/2)` around `q` lies in `W`.
  set D : Set ℂ := Metric.closedBall q (r' / 2)
  have hD_sub : D ⊆ W := by
    intro z hz
    apply hballR
    rw [Metric.mem_ball]
    have h1 : dist z q ≤ r' / 2 := hz
    have h2 : dist q p = r := rfl
    have h3 : dist p w₀ < R / 4 := hp
    linarith [dist_triangle z q p, dist_triangle z p w₀, hr'_def]
  -- Hopf barrier on `D`.
  set α : ℝ := 8 / (r' ^ 2)
  have hα_pos : 0 < α := by positivity
  let w_bar : ℂ → ℝ := fun u => Real.exp (-α * ‖u - p'‖ ^ 2) - Real.exp (-α * r' ^ 2)
  have hw_cd : ContDiff ℝ ∞ w_bar := by
    have hsq : ContDiff ℝ ∞ (fun u : ℂ => ‖u - p'‖ ^ 2) := by
      have : (fun u : ℂ => ‖u - p'‖ ^ 2) = fun u => (u.re - p'.re) ^ 2 + (u.im - p'.im) ^ 2 := by
        funext u; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      rw [this]
      exact ((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add
        ((Complex.imCLM.contDiff.sub contDiff_const).pow 2)
    exact (Real.contDiff_exp.comp (contDiff_const.mul hsq)).sub contDiff_const
  have hw_le_one : ∀ u : ℂ, w_bar u ≤ 1 := by
    intro u
    have h1 : Real.exp (-α * ‖u - p'‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖u - p'‖])
    dsimp only [w_bar]
    linarith [Real.exp_pos (-α * r' ^ 2)]
  -- Choose `ε > 0` so that `h + ε * w_bar < M` on `∂ D`.
  let Γ₁ : Set ℂ := {z : ℂ | dist z q = r' / 2 ∧ dist z p' ≤ r'}
  have hε_ex : ∃ ε > 0, ∀ z ∈ Γ₁, h z + ε * w_bar z < M := by
    by_cases hΓ : Γ₁.Nonempty
    · have hΓ_comp : IsCompact Γ₁ := by
        refine IsCompact.of_isClosed_subset (isCompact_closedBall q (r' / 2)) ?_ ?_
        · exact (isClosed_eq (continuous_id.dist continuous_const) continuous_const).inter
            (isClosed_le (continuous_id.dist continuous_const) continuous_const)
        · intro z hz; exact le_of_eq hz.1
      have hΓ_sub : Γ₁ ⊆ W := fun z hz => hD_sub (le_of_eq hz.1)
      obtain ⟨z₁, hz₁, hz₁_max⟩ := hΓ_comp.exists_isMaxOn hΓ (hh.continuousOn.mono hΓ_sub)
      have hz₁_lt : h z₁ < M := hcb_p'_lt z₁ hz₁.2 (by
        intro hqeq; simp [Γ₁, hqeq] at hz₁; linarith)
      refine ⟨(M - h z₁) / 2, by linarith, fun z hz => ?_⟩
      have hz_le : h z ≤ h z₁ := hz₁_max hz
      have hw1 : w_bar z ≤ 1 := hw_le_one z
      have hmul : (M - h z₁) / 2 * w_bar z ≤ (M - h z₁) / 2 * 1 :=
        mul_le_mul_of_nonneg_left hw1 (by linarith)
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hΓ
      exact ⟨1, zero_lt_one, fun z hz => by simp [hΓ] at hz⟩
  obtain ⟨ε, hε_pos, hΓ₁_lt⟩ := hε_ex
  let g : ℂ → ℝ := fun u => h u + ε * w_bar u
  have hg_cont : ContinuousOn g D :=
    (hh.continuousOn.mono hD_sub).add (continuousOn_const.mul hw_cd.continuous.continuousOn)
  have hD_ne : D.Nonempty := ⟨q, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨z_max, hz_max_D, hz_max⟩ := (isCompact_closedBall q (r' / 2)).exists_isMaxOn hD_ne hg_cont
  have hM_le : M ≤ g z_max := by
    have hqD : q ∈ D := Metric.mem_closedBall_self (by positivity)
    have hgq : g q = M := by
      simp only [g, w_bar, hqp', sub_self, mul_zero, add_zero]
      exact hqS.2
    have hle_max : g q ≤ g z_max := hz_max hqD
    linarith
  -- `z_max` cannot lie on the boundary `dist z_max q = r'/2`.
  have hz_int : dist z_max q < r' / 2 := by
    refine lt_of_le_of_ne hz_max_D ?_
    intro hbdry
    by_cases hle' : dist z_max p' ≤ r'
    · have hlt := hΓ₁_lt z_max ⟨hbdry, hle'⟩
      dsimp only [g] at hM_le
      linarith
    · push_neg at hle'
      have hsq_gt : r' ^ 2 < ‖z_max - p'‖ ^ 2 := by
        rw [← dist_eq_norm]
        nlinarith [dist_nonneg (x := z_max) (y := p')]
      have hw_neg : w_bar z_max < 0 := by
        simp only [w_bar, sub_neg]
        exact Real.exp_lt_exp.mpr (by nlinarith)
      have hh_le : h z_max ≤ M := hle z_max (hD_sub hz_max_D)
      dsimp only [g] at hM_le
      nlinarith
  -- Hence `z_max` is an interior local maximum of `g`, so `laplacian g z_max ≤ 0`.
  have hg_lmax : IsLocalMax g z_max := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hz_int)] with u hu
    exact hz_max (Metric.ball_subset_closedBall hu)
  have hh_at : ContDiffAt ℝ 2 h z_max := hh.contDiffAt (hW.mem_nhds (hD_sub hz_max_D))
  have hw_at : ContDiffAt ℝ 2 w_bar z_max := (hw_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have hg_at : ContDiffAt ℝ 2 g z_max := hh_at.add (contDiffAt_const.mul hw_at)
  have hlap_le : laplacian g z_max ≤ 0 := laplacian_nonpos_of_isLocalMax hg_lmax hg_at
  -- On the other hand, `laplacian w_bar z_max > 0`, giving a contradiction.
  have hdist_lb : r' / 2 ≤ ‖z_max - p'‖ := by
    rw [← dist_eq_norm]
    have htri := dist_triangle q z_max p'
    rw [dist_comm q z_max] at htri
    have hqp'_d : dist q p' = r' := by rwa [dist_eq_norm]
    linarith
  have hlap_w : 0 < laplacian w_bar z_max := by
    rw [laplacian_hopfBarrier]
    have hα_term : 1 < α * ‖z_max - p'‖ ^ 2 := by
      have hsq : (r' / 2) ^ 2 ≤ ‖z_max - p'‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (z_max - p')]) hdist_lb
      have hmul : α * (r' / 2) ^ 2 = 2 := by
        simp only [α]
        field_simp [hr'_pos.ne']
        ring
      nlinarith
    have hexp_pos : 0 < Real.exp (-α * ‖z_max - p'‖ ^ 2) := Real.exp_pos _
    nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hα_pos) (sub_pos.mpr hα_term)]
  have hlap_eq : laplacian g z_max = laplacian h z_max + ε * laplacian w_bar z_max :=
    laplacian_add_const_mul ε hh_at hw_at
  have hlap_h : 0 ≤ laplacian h z_max := hsub z_max (hD_sub hz_max_D)
  nlinarith

/-! ### Part 2: Subharmonicity of `‖v‖²` for `Je`-holomorphic maps `v : ℂ → EuclideanSpace ℝ (Fin d)` -/

set_option maxHeartbeats 400000 in
/-- For a `C^∞` map `v : ℂ → V` into a real inner product space `V` satisfying
`v_s + Je(v + z₀) v_t = 0` on an open set `W ⊆ ℂ`, where `Je` is `C^∞` on an open set `V_open`
with `Je² = -Id` and `‖fderiv ℝ Je (v w + z₀)‖ ≤ C`, if `‖v w‖ ≤ 1 / (2 * C)` then
`laplacian (fun u => ‖v u‖ ^ 2) w ≥ ‖fderiv ℝ v w 1‖ ^ 2 + ‖fderiv ℝ v w I‖ ^ 2`. -/
private lemma laplacian_norm_sq_ge {d : ℕ}
    {W : Set ℂ} (hW : IsOpen W)
    {V_open : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V_open)
    {Je : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hJe_cd : ContDiffOn ℝ ∞ Je V_open)
    (hJe_sq : ∀ y ∈ V_open, ∀ ξ, Je y (Je y ξ) = -ξ)
    {z₀ : EuclideanSpace ℝ (Fin d)} {C : ℝ} (hC : 0 < C)
    {v : ℂ → EuclideanSpace ℝ (Fin d)} (hv_cd : ContDiffOn ℝ ∞ v W)
    (hv_mem : ∀ w ∈ W, v w + z₀ ∈ V_open)
    (hv_hol : ∀ w ∈ W, fderiv ℝ v w 1 + Je (v w + z₀) (fderiv ℝ v w Complex.I) = 0)
    (hJe_bd : ∀ w ∈ W, ‖fderiv ℝ Je (v w + z₀)‖ ≤ C)
    (hv_small : ∀ w ∈ W, ‖v w‖ ≤ 1 / (2 * C))
    {w : ℂ} (hw : w ∈ W) :
    ‖fderiv ℝ v w 1‖ ^ 2 + ‖fderiv ℝ v w Complex.I‖ ^ 2 ≤
      laplacian (fun u => ‖v u‖ ^ 2) w := by
  let vs : ℂ → EuclideanSpace ℝ (Fin d) := fun u => fderiv ℝ v u 1
  let vt : ℂ → EuclideanSpace ℝ (Fin d) := fun u => fderiv ℝ v u Complex.I
  have hv_at : ContDiffAt ℝ ∞ v w := hv_cd.contDiffAt (hW.mem_nhds hw)
  have hJe_at : ContDiffAt ℝ ∞ Je (v w + z₀) := hJe_cd.contDiffAt (hV.mem_nhds (hv_mem w hw))
  have hfd_v : ContDiffAt ℝ 1 (fderiv ℝ v) w :=
    hv_at.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)
  have hvs_diff : DifferentiableAt ℝ vs w :=
    (hfd_v.clm_apply contDiffAt_const).differentiableAt le_rfl
  have hvt_diff : DifferentiableAt ℝ vt w :=
    (hfd_v.clm_apply contDiffAt_const).differentiableAt le_rfl
  -- `vs u = - Je (v u + z₀) (vt u)` and `vt u = Je (v u + z₀) (vs u)` on `W`.
  have hvs_eq : ∀ u ∈ W, vs u = -Je (v u + z₀) (vt u) := fun u hu =>
    eq_neg_of_add_eq_zero_left (hv_hol u hu)
  have hvt_eq : ∀ u ∈ W, vt u = Je (v u + z₀) (vs u) := by
    intro u hu
    have h1 := congrArg (Je (v u + z₀)) (hv_hol u hu)
    rw [map_add, map_zero, hJe_sq (v u + z₀) (hv_mem u hu)] at h1
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h1) |>.symm
  -- Differentiate `Je ∘ (v + z₀)` at `w`.
  have hJev_hd : HasFDerivAt (fun u => Je (v u + z₀))
      ((fderiv ℝ Je (v w + z₀)).comp (fderiv ℝ v w)) w := by
    have h1 : HasFDerivAt Je (fderiv ℝ Je (v w + z₀)) (v w + z₀) :=
      (hJe_at.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun u => v u + z₀) (fderiv ℝ v w) w := by
      simpa using (hv_at.differentiableAt (by simp)).hasFDerivAt.add (hasFDerivAt_const z₀ w)
    exact h1.comp w h2
  -- Differentiate `vs u = - Je (v u + z₀) (vt u)` at `w` in direction `1`.
  have hvs_ss : fderiv ℝ vs w 1 =
      -(fderiv ℝ Je (v w + z₀) (vs w) (vt w) + Je (v w + z₀) (fderiv ℝ vt w 1)) := by
    have hev : vs =ᶠ[𝓝 w] fun u => -(Je (v u + z₀) (vt u)) := by
      filter_upwards [hW.mem_nhds hw] with u hu
      exact hvs_eq u hu
    rw [hev.fderiv_eq]
    have hprod := (hJev_hd.clm_apply hvt_diff.hasFDerivAt).neg
    rw [hprod.fderiv]
    simp [vs, vt]
    abel
  -- Differentiate `vt u = Je (v u + z₀) (vs u)` at `w` in direction `I`.
  have hvt_tt : fderiv ℝ vt w Complex.I =
      fderiv ℝ Je (v w + z₀) (vt w) (vs w) + Je (v w + z₀) (fderiv ℝ vs w Complex.I) := by
    have hev : vt =ᶠ[𝓝 w] fun u => Je (v u + z₀) (vs u) := by
      filter_upwards [hW.mem_nhds hw] with u hu
      exact hvt_eq u hu
    rw [hev.fderiv_eq]
    have hprod := hJev_hd.clm_apply hvs_diff.hasFDerivAt
    rw [hprod.fderiv]
    simp [vs, vt]
    abel
  -- Clairaut's theorem: `fderiv ℝ vs w I = fderiv ℝ vt w 1`.
  have hclairaut : fderiv ℝ vs w Complex.I = fderiv ℝ vt w 1 := by
    have hv2 : ContDiffAt ℝ 2 v w := hv_at.of_le (WithTop.coe_le_coe.mpr le_top)
    have hsymm := hv2.isSymmSndFDerivAt (by simp)
    have h1 : fderiv ℝ vs w Complex.I = fderiv ℝ (fderiv ℝ v) w Complex.I 1 := by
      have hfd := (hfd_v.differentiableAt le_rfl).hasFDerivAt.clm_apply
        (hasFDerivAt_const (1 : ℂ) w)
      rw [hfd.fderiv]; simp
    have h2 : fderiv ℝ vt w 1 = fderiv ℝ (fderiv ℝ v) w 1 Complex.I := by
      have hfd := (hfd_v.differentiableAt le_rfl).hasFDerivAt.clm_apply
        (hasFDerivAt_const Complex.I w)
      rw [hfd.fderiv]; simp
    rw [h1, h2]
    exact hsymm.eq Complex.I 1
  -- Therefore `Δ v = (dJe(vt)) vs - (dJe(vs)) vt`.
  have hlap_v : fderiv ℝ vs w 1 + fderiv ℝ vt w Complex.I =
      fderiv ℝ Je (v w + z₀) (vt w) (vs w) - fderiv ℝ Je (v w + z₀) (vs w) (vt w) := by
    rw [hvs_ss, hvt_tt, hclairaut]
    abel
  -- Compute `laplacian (‖v‖²)` at `w`.
  have hdir_sq : ∀ ξ : ℂ,
      fderiv ℝ (fun u => fderiv ℝ (fun y => ‖v y‖ ^ 2) u ξ) w ξ =
        2 * ‖fderiv ℝ v w ξ‖ ^ 2 +
          2 * inner (𝕜 := ℝ) (v w) (fderiv ℝ (fun u => fderiv ℝ v u ξ) w ξ) := by
    intro ξ
    have hev : (fun u => fderiv ℝ (fun y => ‖v y‖ ^ 2) u ξ) =ᶠ[𝓝 w]
        fun u => 2 * inner (𝕜 := ℝ) (v u) (fderiv ℝ v u ξ) := by
      filter_upwards [hW.mem_nhds hw] with u hu
      have hvu : DifferentiableAt ℝ v u :=
        (hv_cd.contDiffAt (hW.mem_nhds hu)).differentiableAt (by simp)
      have hinner := hvu.hasFDerivAt.inner ℝ hvu.hasFDerivAt
      have heq_sq : (fun y => ‖v y‖ ^ 2) = fun y => inner (𝕜 := ℝ) (v y) (v y) := by
        funext y; exact (real_inner_self_eq_norm_sq (v y)).symm
      rw [heq_sq, hinner.fderiv]
      simp [fderivInnerCLM_apply, real_inner_comm, two_mul, mul_comm]
    rw [hev.fderiv_eq]
    have hvu : DifferentiableAt ℝ v w := hv_at.differentiableAt (by simp)
    have hdv : DifferentiableAt ℝ (fun u => fderiv ℝ v u ξ) w :=
      (hfd_v.clm_apply contDiffAt_const).differentiableAt le_rfl
    have hprod := (hvu.hasFDerivAt.inner ℝ hdv.hasFDerivAt).const_mul 2
    rw [hprod.fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, smul_eq_mul]
    rw [real_inner_self_eq_norm_sq]
    ring
  have hlap_sq : laplacian (fun u => ‖v u‖ ^ 2) w =
      2 * (‖vs w‖ ^ 2 + ‖vt w‖ ^ 2) +
        2 * inner (𝕜 := ℝ) (v w) (fderiv ℝ vs w 1 + fderiv ℝ vt w Complex.I) := by
    unfold laplacian
    rw [hdir_sq 1, hdir_sq Complex.I, inner_add_right]
    simp only [vs, vt]
    ring
  -- Bound the inner product term using `‖fderiv ℝ Je (v w + z₀)‖ ≤ C` and `‖v w‖ ≤ 1/(2C)`.
  have hnorm_lap : ‖fderiv ℝ vs w 1 + fderiv ℝ vt w Complex.I‖ ≤ C * (‖vs w‖ ^ 2 + ‖vt w‖ ^ 2) := by
    rw [hlap_v]
    have h1 : ‖fderiv ℝ Je (v w + z₀) (vt w) (vs w)‖ ≤ C * ‖vt w‖ * ‖vs w‖ := by
      calc ‖fderiv ℝ Je (v w + z₀) (vt w) (vs w)‖
          ≤ ‖fderiv ℝ Je (v w + z₀) (vt w)‖ * ‖vs w‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ Je (v w + z₀)‖ * ‖vt w‖) * ‖vs w‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (C * ‖vt w‖) * ‖vs w‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hJe_bd w hw) (norm_nonneg _)) (norm_nonneg _)
        _ = C * ‖vt w‖ * ‖vs w‖ := by ring
    have h2 : ‖fderiv ℝ Je (v w + z₀) (vs w) (vt w)‖ ≤ C * ‖vs w‖ * ‖vt w‖ := by
      calc ‖fderiv ℝ Je (v w + z₀) (vs w) (vt w)‖
          ≤ ‖fderiv ℝ Je (v w + z₀) (vs w)‖ * ‖vt w‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ Je (v w + z₀)‖ * ‖vs w‖) * ‖vt w‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (C * ‖vs w‖) * ‖vt w‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hJe_bd w hw) (norm_nonneg _)) (norm_nonneg _)
        _ = C * ‖vs w‖ * ‖vt w‖ := by ring
    have htri := norm_sub_le (fderiv ℝ Je (v w + z₀) (vt w) (vs w))
      (fderiv ℝ Je (v w + z₀) (vs w) (vt w))
    nlinarith [sq_nonneg (‖vs w‖ - ‖vt w‖)]
  have hinner_bd : |inner (𝕜 := ℝ) (v w) (fderiv ℝ vs w 1 + fderiv ℝ vt w Complex.I)| ≤
      (1 / 2) * (‖vs w‖ ^ 2 + ‖vt w‖ ^ 2) := by
    have hcs : |inner (𝕜 := ℝ) (v w) (fderiv ℝ vs w 1 + fderiv ℝ vt w Complex.I)| ≤
        ‖v w‖ * ‖fderiv ℝ vs w 1 + fderiv ℝ vt w Complex.I‖ := abs_real_inner_le_norm _ _
    have hprod : ‖v w‖ * C ≤ 1 / 2 := by
      have h1 := mul_le_mul_of_nonneg_right (hv_small w hw) hC.le
      have h2 : (1 / (2 * C)) * C = 1 / 2 := by
        calc (1 / (2 * C)) * C = (1 * C) / (2 * C) := by rw [div_mul_eq_mul_div]
          _ = 1 / 2 := mul_div_mul_right 1 2 hC.ne'
      linarith
    calc |inner (𝕜 := ℝ) (v w) (fderiv ℝ vs w 1 + fderiv ℝ vt w Complex.I)|
        ≤ ‖v w‖ * ‖fderiv ℝ vs w 1 + fderiv ℝ vt w Complex.I‖ := hcs
      _ ≤ ‖v w‖ * (C * (‖vs w‖ ^ 2 + ‖vt w‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hnorm_lap (norm_nonneg _)
      _ = (‖v w‖ * C) * (‖vs w‖ ^ 2 + ‖vt w‖ ^ 2) := by ring
      _ ≤ (1 / 2) * (‖vs w‖ ^ 2 + ‖vt w‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hprod (by positivity)
  have hneg : -(1 / 2) * (‖vs w‖ ^ 2 + ‖vt w‖ ^ 2) ≤
      inner (𝕜 := ℝ) (v w) (fderiv ℝ vs w 1 + fderiv ℝ vt w Complex.I) := by
    have := (abs_le.mp hinner_bd).1
    linarith
  rw [hlap_sq]
  simp only [vs, vt] at hneg ⊢
  linarith

/-! ### Part 3: Unstable rational component with constant map contradicts `mapStable` -/

/-- If `K` is an unstable rational component of `A` and `u ∘ A.curve.ν` is constant on `E A K`,
then `mapStable A.curve.analyticAut A.mark u` is false. -/
private lemma not_mapStable_of_const_on_unstableRational {X : Type} {g n : ℕ}
    (A : MarkedCurve g n) (u : A.curve.C → X)
    (K : ConnectedComponents A.curve.N) (hK : unstableRational A K)
    (hconst : ∀ z₁ z₂ : A.curve.N,
      ConnectedComponents.mk z₁ = K → ConnectedComponents.mk z₂ = K →
      u (A.curve.ν z₁) = u (A.curve.ν z₂)) :
    ¬ mapStable A.curve.analyticAut A.mark u := by
  intro hstab
  classical
  have := locallyConnected A
  let U : TopologicalSpace.Opens A.curve.N := ⟨E A K, (isClopen_E A K).2⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 (isClopen_E A K).1.isCompact
  have : ConnectedSpace U := by
    obtain ⟨x, hx⟩ := E_nonempty A K
    have h : IsConnected (E A K) := by
      rw [E_eq_component A K hx]
      exact isConnected_connectedComponent
    exact isConnected_iff_connectedSpace.1 h
  have hg : Module.finrank ℚ (VFC.HQ 1 U) / 2 = 0 := hK.1
  obtain ⟨φ⟩ := DM.Impl.Uniformization.genusZeroUniformization U hg
  let S : Set U := Subtype.val ⁻¹' specialOn A K
  have hSf : S.Finite := hK.2.1.preimage Subtype.val_injective.injOn
  have hS2 : S.ncard ≤ 2 :=
    le_trans (Set.ncard_le_ncard_of_injOn Subtype.val (fun u hu => hu)
      Subtype.val_injective.injOn hK.2.1) hK.2.2
  obtain ⟨p, q, hpq, hsub⟩ := exists_pair (φ '' S) (hSf.image _) ((Set.ncard_image_le hSf).trans hS2)
  obtain ⟨ψ, hp, hq⟩ := exists_normalize p q hpq
  have hc : ∀ k : ℕ, (k : ℂ) + 1 ≠ 0 := fun k => Nat.cast_add_one_ne_zero k
  let τ : ℕ → (U ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ U) := fun k =>
    φ.trans (ψ.trans ((scaleDiffeo _ (hc k)).trans (ψ.symm.trans φ.symm)))
  have hτ : ∀ k (y : U), τ k y = φ.symm (ψ.symm (scaleDiffeo _ (hc k) (ψ (φ y)))) :=
    fun _ _ => rfl
  have hfixS : ∀ k (y : U), y ∈ S → τ k y = y := by
    intro k y hy
    have h : scaleDiffeo _ (hc k) (ψ (φ y)) = ψ (φ y) := by
      rcases hsub ⟨y, hy, rfl⟩ with h | h
      · rw [h, hp]; rfl
      · rw [Set.mem_singleton_iff.1 h, hq]
        show OnePoint.some (((k : ℂ) + 1) * 0) = OnePoint.some 0
        rw [mul_zero]
    rw [hτ, h, ψ.symm_apply_apply, φ.symm_apply_apply]
  have hU : IsClosed (U : Set A.curve.N) := (isClopen_E A K).1
  let F : ℕ → (A.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ A.curve.N) := fun k =>
    extendDiffeo U hU (τ k)
  have hF : ∀ k x, x ∈ A.curve.branchPoints ∨ A.curve.ν x ∈ Set.range A.mark → F k x = x := by
    intro k x hx
    show extendMap U (τ k) x = x
    by_cases hxU : x ∈ U
    · rw [extendMap_of_mem U _ hxU, hfixS k ⟨x, hxU⟩ ⟨hxU, hx⟩]
    · exact extendMap_of_not_mem U _ hxU
  let autSet : Set (Equiv.Perm A.curve.C) :=
    {e | e ∈ A.curve.analyticAut ∧ (∀ i, e (A.mark i) = A.mark i) ∧ ∀ z, u (e z) = u z}
  let Φ : ℕ → autSet := fun k =>
    ⟨(isoOfFix A (F k) (hF k)).hom,
      ⟨F k, isoOfFix_hom_ν A (F k) (hF k)⟩,
      (isoOfFix A (F k) (hF k)).hom_mark,
      by
        intro c
        obtain ⟨z, rfl⟩ := A.curve.ν_surjective c
        rw [isoOfFix_hom_ν]
        by_cases hz : z ∈ U
        · have hFz : F k z ∈ U := by
            show extendMap U (τ k) z ∈ U
            rw [extendMap_of_mem U _ hz]
            exact (τ k ⟨z, hz⟩).2
          exact hconst (F k z) z hFz hz
        · have hFz : F k z = z := extendMap_of_not_mem U _ hz
          rw [hFz]⟩
  have : Infinite U := φ.toEquiv.infinite_iff.2 (inferInstanceAs (Infinite (Option ℂ)))
  have hbad : ((Subtype.val ⁻¹' A.curve.branchPoints : Set U) ∪
      (fun y => ψ (φ y)) ⁻¹' {OnePoint.infty, OnePoint.some 0}).Finite := by
    refine (A.curve.branchPoints_finite.preimage Subtype.val_injective.injOn).union ?_
    exact (Set.toFinite _).preimage
      (fun a _ b _ h => φ.toEquiv.injective (ψ.toEquiv.injective h))
  obtain ⟨y, hy⟩ := hbad.infinite_compl.nonempty
  simp only [Set.compl_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage,
    Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy
  obtain ⟨hyb, hyi, hy0⟩ := hy
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hyi
  have hz0 : z ≠ 0 := fun h => hy0 (by rw [← hz, h])
  have hnb : ∀ k, F k y.val ∉ A.curve.branchPoints := by
    intro k h
    have h1 : F k (F k y.val) = F k y.val := hF k _ (Or.inl h)
    have h2 : F k y.val = y.val := (F k).toEquiv.injective h1
    exact hyb (h2 ▸ h)
  have hinj : Function.Injective Φ := by
    intro k l hkl
    have h : (isoOfFix A (F k) (hF k)).hom (A.curve.ν y.val) =
        (isoOfFix A (F l) (hF l)).hom (A.curve.ν y.val) :=
      congrArg (fun σ : autSet => σ.1 (A.curve.ν y.val)) hkl
    rw [isoOfFix_hom_ν, isoOfFix_hom_ν] at h
    have h1 : F k y.val = F l y.val := by
      by_contra hne
      exact hnb k ⟨_, hne, h⟩
    have e : ∀ m, F m y.val = (τ m y : A.curve.N) := fun m => extendMap_of_mem U _ y.2
    rw [e, e] at h1
    have h2 : τ k y = τ l y := Subtype.ext h1
    rw [hτ, hτ] at h2
    have h3 := ψ.symm.toEquiv.injective (φ.symm.toEquiv.injective h2)
    rw [← hz] at h3
    have h4 : ((k : ℂ) + 1) * z = ((l : ℂ) + 1) * z := OnePoint.coe_injective h3
    exact Nat.cast_injective (R := ℂ) (add_right_cancel (mul_right_cancel₀ hz0 h4))
  haveI : Finite autSet := hstab.to_subtype
  have : Finite ℕ := Finite.of_injective Φ hinj
  exact not_finite ℕ

/-! ### Part 4: Main theorem -/

set_option maxHeartbeats 600000 in
/-- For any point `x` of a closed symplectic manifold `M` with an `ω`-tame `J`, there is an open
neighborhood `U ∋ x` into which no unstable rational component of any stable `J`-holomorphic map
can map completely. -/
theorem proved
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    (M : ClosedSymplectic E X) (J : TameJ M) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ (β : H₂ X) (g n : ℕ) (c : StableMap J β g n)
        (K : ConnectedComponents c.domain.curve.N),
        ImplicitAtlas.Full.DM.unstableRational c.domain K →
          ∃ z : c.domain.curve.N, ConnectedComponents.mk z = K ∧ c.u (c.domain.curve.ν z) ∉ U := by
  letI : IsManifold 𝓘(ℝ, E) ∞ X := J.ac.manifold
  letI : FiniteDimensional ℝ E := J.ac.finite
  set d : ℕ := Module.finrank ℝ E
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((Module.finBasis ℝ E).equivFun.trans
      (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv
  set φ := extChartAt 𝓘(ℝ, E) x with hφ_def
  set y₀ : E := φ x
  set z₀ : EuclideanSpace ℝ (Fin d) := e y₀
  set V_open : Set (EuclideanSpace ℝ (Fin d)) := e.symm ⁻¹' φ.target
  have hV_open : IsOpen V_open := (isOpen_extChartAt_target x).preimage e.symm.continuous
  have hz₀_V : z₀ ∈ V_open := by
    show e.symm (e y₀) ∈ φ.target
    rw [e.symm_apply_apply]
    exact mem_extChartAt_target x
  -- Local chart representation of `J` transported to `EuclideanSpace ℝ (Fin d)`.
  let Jloc : E → (E →L[ℝ] E) := chartRep J.ac.endo x
  have hJloc_cd : ContDiffOn ℝ ∞ Jloc φ.target := contDiffOn_chartRep J.ac.endo J.smooth x
  let Je : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun w => (e.toContinuousLinearMap.comp (Jloc (e.symm w))).comp e.symm.toContinuousLinearMap
  have hJe_cd : ContDiffOn ℝ ∞ Je V_open := by
    -- `L ↦ (e ∘L L) ∘L e⁻¹` is a continuous linear map on `E →L[ℝ] E`.
    let conj : (E →L[ℝ] E) →L[ℝ]
        (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) E (EuclideanSpace ℝ (Fin d))
        |>.flip e.symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.compL ℝ E E (EuclideanSpace ℝ (Fin d)) e.toContinuousLinearMap)
    have hJe_eq : Je = fun w => conj (Jloc (e.symm w)) := by
      funext w; ext ξ; rfl
    rw [hJe_eq]
    exact conj.contDiff.comp_contDiffOn
      (hJloc_cd.comp e.symm.contDiff.contDiffOn (fun _ hw => hw))
  have hJe_sq : ∀ w ∈ V_open, ∀ ξ, Je w (Je w ξ) = -ξ := by
    intro w hw ξ
    set y : E := e.symm w
    have hy : y ∈ φ.target := hw
    set p : X := φ.symm y
    have hp : p ∈ φ.source := φ.map_target hy
    have hφp : φ p = y := φ.right_inv hy
    have hφ_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ p :=
      mdifferentiableAt_extChartAt (by rwa [hφ_def, extChartAt_source] at hp)
    have hψ_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y :=
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x).contMDiffAt
        ((isOpen_extChartAt_target x).mem_nhds hy)).mdifferentiableAt (by simp)
    let Dψ : E → (E →L[ℝ] E) := fun u => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm u
    have hcomp_id : (chartD x p).comp (Dψ y) = ContinuousLinearMap.id ℝ E := by
      have hev : (φ ∘ φ.symm) =ᶠ[𝓝 y] id := by
        filter_upwards [(isOpen_extChartAt_target x).mem_nhds hy] with u hu
        exact φ.right_inv hu
      have h1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ ∘ φ.symm) y =
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ p).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y) :=
        mfderiv_comp y hφ_diff hψ_diff
      have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ ∘ φ.symm) y = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id y :=
        hev.mfderiv_eq
      rw [mfderiv_id] at h2
      exact h1.symm.trans h2
    have hD_inv : ∀ v : E, chartD x p (Dψ y v) = v := fun v => by
      have := DFunLike.congr_fun hcomp_id v
      simpa [ContinuousLinearMap.comp_apply] using this
    have hJloc_sq : ∀ v : E, Jloc y (Jloc y v) = -v := by
      intro v
      set v' : TangentSpace 𝓘(ℝ, E) p := Dψ y v
      have h1 : Jloc y v = chartD x p (show E from J.ac.endo p v') := by
        have := chartRep_apply J.ac.endo x hp v'
        rw [hφp, hD_inv v] at this
        exact this.symm
      have h2 : Jloc y (Jloc y v) = chartD x p (show E from J.ac.endo p (J.ac.endo p v')) := by
        rw [h1]
        have := chartRep_apply J.ac.endo x hp (J.ac.endo p v')
        rw [hφp] at this
        exact this.symm
      rw [h2, J.ac.sq p v', map_neg, hD_inv v]
    change e (Jloc (e.symm w) (e.symm (e (Jloc (e.symm w) (e.symm ξ))))) = -ξ
    rw [e.symm_apply_apply, hJloc_sq, map_neg, e.apply_symm_apply]
  -- Choose `C > 0` and `δ ∈ (0, 1 / (2 * C)]` with `ball z₀ δ ⊆ V_open` and `‖fderiv ℝ Je‖ ≤ C`.
  set C : ℝ := ‖fderiv ℝ Je z₀‖ + 1 with hC_def
  have hC : 0 < C := by positivity
  have hfd_cont : ContinuousAt (fderiv ℝ Je) z₀ :=
    ((hJe_cd.contDiffAt (hV_open.mem_nhds hz₀_V)).fderiv_right (m := 1)
      (WithTop.coe_le_coe.mpr le_top)).continuousAt
  have hev_bd : ∀ᶠ w in 𝓝 z₀, w ∈ V_open ∧ ‖fderiv ℝ Je w‖ ≤ C := by
    have hdist : ∀ᶠ w in 𝓝 z₀, dist (fderiv ℝ Je w) (fderiv ℝ Je z₀) < 1 :=
      Metric.eventually_nhds_iff.mpr (Metric.continuousAt_iff.mp hfd_cont 1 zero_lt_one)
    filter_upwards [hV_open.mem_nhds hz₀_V, hdist] with w hw1 hw2
    refine ⟨hw1, ?_⟩
    have hnorm : ‖fderiv ℝ Je w - fderiv ℝ Je z₀‖ < 1 := hw2
    have htri : ‖fderiv ℝ Je w‖ ≤ ‖fderiv ℝ Je w - fderiv ℝ Je z₀‖ + ‖fderiv ℝ Je z₀‖ := by
      calc ‖fderiv ℝ Je w‖ = ‖(fderiv ℝ Je w - fderiv ℝ Je z₀) + fderiv ℝ Je z₀‖ :=
            congrArg norm (by abel)
        _ ≤ ‖fderiv ℝ Je w - fderiv ℝ Je z₀‖ + ‖fderiv ℝ Je z₀‖ :=
            ContinuousLinearMap.opNorm_add_le _ _
    linarith [hC_def]
  obtain ⟨δ₀, hδ₀, hball_δ₀⟩ := Metric.eventually_nhds_iff.mp hev_bd
  set δ : ℝ := min δ₀ (1 / (2 * C))
  have hδ_pos : 0 < δ := lt_min hδ₀ (by positivity)
  have hδ_le : δ ≤ 1 / (2 * C) := min_le_right _ _
  -- Define the open neighborhood `U ⊆ X`.
  let U : Set X := φ.source ∩ φ ⁻¹' (e ⁻¹' Metric.ball z₀ δ)
  have hU_open : IsOpen U := by
    have h1 : IsOpen (e ⁻¹' Metric.ball z₀ δ) := Metric.isOpen_ball.preimage e.continuous
    exact (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) h1
  have hxU : x ∈ U := by
    refine ⟨mem_extChartAt_source x, ?_⟩
    show e (φ x) ∈ Metric.ball z₀ δ
    exact Metric.mem_ball_self hδ_pos
  refine ⟨U, hU_open, hxU, ?_⟩
  intro β g n c K hK
  haveI : HasGroupoid c.domain.curve.N (contDiffGroupoid ∞ 𝓘(ℝ, ℂ)) :=
    ⟨fun {e₁ e₂} he₁ he₂ => by
      have hmem := (inferInstance : HasGroupoid c.domain.curve.N (contDiffGroupoid ω 𝓘(ℂ, ℂ))).compatible he₁ he₂
      exact ⟨(hmem.1.restrict_scalars ℝ).of_le le_top, (hmem.2.restrict_scalars ℝ).of_le le_top⟩⟩
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ c.domain.curve.N := ⟨⟩
  by_contra h_all
  push_neg at h_all
  -- Define `F : N → EuclideanSpace ℝ (Fin d)` and `h : N → ℝ` on the normalization.
  let F : c.domain.curve.N → EuclideanSpace ℝ (Fin d) :=
    fun z => e (φ (c.u (c.domain.curve.ν z))) - z₀
  let h : c.domain.curve.N → ℝ := fun z => ‖F z‖ ^ 2
  have h_loc := locallyConnected c.domain
  have hEK_clopen : IsClopen (ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K) := isClopen_E c.domain K
  have hEK_ne : (ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K).Nonempty := E_nonempty c.domain K
  have hEK_conn : IsConnected (ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K) := by
    obtain ⟨z₁, hz₁⟩ := hEK_ne
    rw [E_eq_component c.domain K hz₁]
    exact isConnected_connectedComponent
  have hF_cont : ContinuousOn F (ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K) := by
    have hu_cont : Continuous (c.u ∘ c.domain.curve.ν) := c.hol.1.continuous
    have hφ_cont : ContinuousOn (φ ∘ (c.u ∘ c.domain.curve.ν)) (ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K) :=
      (continuousOn_extChartAt x).comp hu_cont.continuousOn (fun z hz => (h_all z hz).1)
    exact (e.continuous.comp_continuousOn hφ_cont).sub continuousOn_const
  have hh_cont : ContinuousOn h (ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K) :=
    (hF_cont.norm).pow 2
  -- Local chart properties for any `p₀ ∈ ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K`: `v = F ∘ ψ.symm` is `C^∞` and `Je`-holomorphic.
  have hchart_props : ∀ p₀ ∈ ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K,
      let ψ := extChartAt 𝓘(ℂ, ℂ) p₀
      let W := ψ.target ∩ ψ.symm ⁻¹' ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K
      let v := fun w => F (ψ.symm w)
      IsOpen W ∧ ψ p₀ ∈ W ∧ ContDiffOn ℝ ∞ v W ∧
        (∀ w ∈ W, v w + z₀ ∈ V_open) ∧
        (∀ w ∈ W, ‖fderiv ℝ Je (v w + z₀)‖ ≤ C) ∧
        (∀ w ∈ W, ‖v w‖ ≤ 1 / (2 * C)) ∧
        (∀ w ∈ W, fderiv ℝ v w 1 + Je (v w + z₀) (fderiv ℝ v w Complex.I) = 0) := by
    intro p₀ hp₀
    set ψ := extChartAt 𝓘(ℂ, ℂ) p₀ with hψ_def
    set W : Set ℂ := ψ.target ∩ ψ.symm ⁻¹' ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K with hW_def
    let v : ℂ → EuclideanSpace ℝ (Fin d) := fun w => F (ψ.symm w)
    have hψ_symm_cd : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ψ.symm ψ.target :=
      contMDiffOn_extChartAt_symm p₀
    have hψ_symm_cont : ContinuousOn ψ.symm ψ.target := hψ_symm_cd.continuousOn
    have hW_open : IsOpen W :=
      hψ_symm_cont.isOpen_inter_preimage (isOpen_extChartAt_target p₀) hEK_clopen.2
    have hw₀_W : ψ p₀ ∈ W := by
      refine ⟨mem_extChartAt_target p₀, ?_⟩
      show ψ.symm (ψ p₀) ∈ ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K
      rw [ψ.left_inv (mem_extChartAt_source p₀)]
      exact hp₀
    have hψ_symm_real : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ.symm W := by
      -- Since `NodalCurve.surface` uses the same `ChartedSpace ℂ`, `extChartAt 𝓘(ℝ, ℂ) p₀ = ψ`.
      have hsymm_eq : (extChartAt 𝓘(ℝ, ℂ) p₀).symm = ψ.symm := rfl
      have htgt_eq : (extChartAt 𝓘(ℝ, ℂ) p₀).target = ψ.target := rfl
      rw [← hsymm_eq]
      exact (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) p₀).mono
        (fun _ hw => by rw [htgt_eq]; exact hw.1)
    have huν_ψ : ContDiffOn ℝ ∞ (fun w => φ (c.u (c.domain.curve.ν (ψ.symm w)))) W := by
      rw [← contMDiffOn_iff_contDiffOn]
      have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ ((c.u ∘ c.domain.curve.ν) ∘ ψ.symm) W :=
        c.hol.1.comp_contMDiffOn hψ_symm_real
      exact (contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := x)).comp h1
        (fun w hw => by
          have := (h_all (ψ.symm w) hw.2).1
          simpa [hφ_def, extChartAt_source] using this)
    have hv_cd : ContDiffOn ℝ ∞ v W :=
      (e.contDiff.comp_contDiffOn huν_ψ).sub contDiffOn_const
    have hv_ball : ∀ w ∈ W, v w + z₀ ∈ Metric.ball z₀ δ := by
      intro w hw
      have := (h_all (ψ.symm w) hw.2).2
      simpa [v, F, sub_add_cancel] using this
    have hv_mem : ∀ w ∈ W, v w + z₀ ∈ V_open := fun w hw =>
      (hball_δ₀ (lt_of_lt_of_le (Metric.mem_ball.mp (hv_ball w hw)) (min_le_left _ _))).1
    have hJe_bd : ∀ w ∈ W, ‖fderiv ℝ Je (v w + z₀)‖ ≤ C := fun w hw =>
      (hball_δ₀ (lt_of_lt_of_le (Metric.mem_ball.mp (hv_ball w hw)) (min_le_left _ _))).2
    have hv_small : ∀ w ∈ W, ‖v w‖ ≤ 1 / (2 * C) := by
      intro w hw
      have h1 : ‖v w‖ < δ := by
        simpa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right] using hv_ball w hw
      linarith
    have hv_hol : ∀ w ∈ W, fderiv ℝ v w 1 + Je (v w + z₀) (fderiv ℝ v w Complex.I) = 0 := by
      intro w hw
      set p : c.domain.curve.N := ψ.symm w
      have hp_EK : p ∈ ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K := hw.2
      have hp_U : c.u (c.domain.curve.ν p) ∈ U := h_all p hp_EK
      have hψ_diff_C : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ.symm w :=
        (hψ_symm_cd.contMDiffAt ((isOpen_extChartAt_target p₀).mem_nhds hw.1)).mdifferentiableAt
          (by simp)
      have hψ_diff_R : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm w :=
        (hψ_symm_real.contMDiffAt (hW_open.mem_nhds hw)).mdifferentiableAt (by simp)
      let DψC : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ.symm w
      let DψR : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm w
      -- `DψR = DψC.restrictScalars ℝ` because `ψ.symm` is `𝓘(ℂ, ℂ)`-holomorphic.
      have hDψ_eq : DψR = DψC.restrictScalars ℝ := by
        have hhasC := hψ_diff_C.hasMFDerivAt
        have hhasR : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm w (DψC.restrictScalars ℝ) := by
          refine ⟨hhasC.1, ?_⟩
          have h := hhasC.2
          simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
            modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
            Set.range_id] at h ⊢
          exact h.restrictScalars ℝ
        exact hhasR.mfderiv
      have hdψ_I : DψR Complex.I = Complex.I * DψR 1 := by
        rw [hDψ_eq]
        change DψC Complex.I = Complex.I * DψC 1
        simpa [smul_eq_mul] using map_smul DψC Complex.I (1 : ℂ)
      -- Express `fderiv ℝ v w` via chain rule.
      have hφ_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (c.u (c.domain.curve.ν p)) :=
        mdifferentiableAt_extChartAt (by simpa [hφ_def, extChartAt_source] using hp_U.1)
      have huν_diff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (c.u ∘ c.domain.curve.ν) p :=
        (c.hol.1 p).mdifferentiableAt (by simp)
      let du : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (c.u ∘ c.domain.curve.ν) p
      have hv_fd : ∀ η : ℂ, fderiv ℝ v w η =
          e (chartD x (c.u (c.domain.curve.ν p)) (du (DψR η))) := by
        intro η
        have hcomp1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ((c.u ∘ c.domain.curve.ν) ∘ ψ.symm) w :=
          huν_diff.comp w hψ_diff_R
        have hcomp2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (φ ∘ ((c.u ∘ c.domain.curve.ν) ∘ ψ.symm)) w =
            (chartD x (c.u (c.domain.curve.ν p))).comp (du.comp DψR) := by
          have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ((c.u ∘ c.domain.curve.ν) ∘ ψ.symm) w = du.comp DψR :=
            mfderiv_comp w (g := c.u ∘ c.domain.curve.ν) (f := ψ.symm) huν_diff hψ_diff_R
          rw [mfderiv_comp w (g := φ) (f := (c.u ∘ c.domain.curve.ν) ∘ ψ.symm) hφ_diff hcomp1, h2]
          rfl
        have hinner : HasFDerivAt (fun u => φ (c.u (c.domain.curve.ν (ψ.symm u))))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (φ ∘ ((c.u ∘ c.domain.curve.ν) ∘ ψ.symm)) w) w := by
          have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E)
              (φ ∘ ((c.u ∘ c.domain.curve.ν) ∘ ψ.symm)) w := hφ_diff.comp w hcomp1
          rw [mfderiv_eq_fderiv]
          exact (mdifferentiableAt_iff_differentiableAt.mp hd).hasFDerivAt
        have hv_hd : HasFDerivAt v
            (e.toContinuousLinearMap.comp
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (φ ∘ ((c.u ∘ c.domain.curve.ν) ∘ ψ.symm)) w)) w := by
          simpa [v, F] using (e.hasFDerivAt.comp w hinner).sub (hasFDerivAt_const z₀ w)
        rw [hv_hd.fderiv, hcomp2]
        rfl
      -- Apply the `J`-holomorphicity equation `normalizedDbar J S ν u p ξ = 0`.
      let ξ : ℂ := DψR 1
      let Jy : E →L[ℝ] E := J.ac.endo (c.u (c.domain.curve.ν p))
      have hbar := c.hol.2 p ξ
      have hbar_sum : du ξ + Jy (du (Complex.I * ξ)) = 0 := by
        change (1 / 2 : ℝ) • (du ξ + Jy (du (Complex.I * ξ))) = 0 at hbar
        exact (smul_eq_zero.mp hbar).resolve_left (by norm_num)
      have happly := congrArg (fun a : E => e (chartD x (c.u (c.domain.curve.ν p)) a)) hbar_sum
      dsimp only at happly
      rw [map_add, map_add, map_zero, map_zero] at happly
      rw [hv_fd 1, hv_fd Complex.I, hdψ_I]
      have hcr := chartRep_apply J.ac.endo x hp_U.1 (du (Complex.I * ξ))
      change chartD x (c.u (c.domain.curve.ν p)) (Jy (du (Complex.I * ξ))) = _ at hcr
      rw [hcr] at happly
      simpa [Je, Jloc, v, F, sub_add_cancel, e.symm_apply_apply, ξ] using happly
    exact ⟨hW_open, hw₀_W, hv_cd, hv_mem, hJe_bd, hv_small, hv_hol⟩
  -- Step A: `h = ‖F‖²` attains its maximum `M_max` on the compact connected component `ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K`
  -- and is constant there by the Hopf strong maximum principle.
  obtain ⟨z_max, hz_max_EK, hz_max⟩ := hEK_clopen.1.isCompact.exists_isMaxOn hEK_ne hh_cont
  set M_max : ℝ := h z_max
  let S_max : Set c.domain.curve.N := {z | z ∈ ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K ∧ h z = M_max}
  have hS_max_ne : S_max.Nonempty := ⟨z_max, hz_max_EK, rfl⟩
  have hS_max_closed : IsClosed S_max := by
    haveI : CompactSpace (ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K) := isCompact_iff_compactSpace.mp hEK_clopen.1.isCompact
    have h1 : IsClosed {z : ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K | h z.1 = M_max} :=
      isClosed_eq hh_cont.restrict continuous_const
    have h2 : IsClosed ((Subtype.val : ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K → c.domain.curve.N) ''
        {z : ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K | h z.1 = M_max}) :=
      hEK_clopen.1.isClosedMap_subtype_val _ h1
    convert h2 using 1
    ext z; simp [S_max, and_comm]
  have hS_max_open : IsOpen S_max := by
    rw [isOpen_iff_mem_nhds]
    intro p₀ ⟨hp₀_EK, hp₀_eq⟩
    obtain ⟨hW_open, hw₀_W, hv_cd, hv_mem, hJe_bd, hv_small, hv_hol⟩ := hchart_props p₀ hp₀_EK
    set ψ := extChartAt 𝓘(ℂ, ℂ) p₀
    set W : Set ℂ := ψ.target ∩ ψ.symm ⁻¹' ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K
    let v : ℂ → EuclideanSpace ℝ (Fin d) := fun w => F (ψ.symm w)
    have hh_cd : ContDiffOn ℝ 2 (fun w => ‖v w‖ ^ 2) W := by
      have : (fun w => ‖v w‖ ^ 2) = fun w => inner (𝕜 := ℝ) (v w) (v w) := by
        funext w; exact (real_inner_self_eq_norm_sq (v w)).symm
      rw [this]
      exact ((hv_cd.of_le (WithTop.coe_le_coe.mpr le_top)).inner ℝ
        (hv_cd.of_le (WithTop.coe_le_coe.mpr le_top)))
    have hle_W : ∀ w ∈ W, ‖v w‖ ^ 2 ≤ M_max := fun w hw => hz_max hw.2
    have heq_w₀ : ‖v (ψ p₀)‖ ^ 2 = M_max := by
      change h (ψ.symm (ψ p₀)) = M_max
      rw [ψ.left_inv (mem_extChartAt_source p₀)]
      exact hp₀_eq
    have hsub_W : ∀ w ∈ W, 0 ≤ laplacian (fun u => ‖v u‖ ^ 2) w := fun w hw =>
      le_trans (by positivity)
        (laplacian_norm_sq_ge hW_open hV_open hJe_cd hJe_sq hC hv_cd hv_mem hv_hol hJe_bd hv_small hw)
    obtain ⟨r, hr_pos, hball_sub, hball_eq⟩ :=
      strong_max_principle_local hW_open hh_cd hw₀_W hle_W heq_w₀ hsub_W
    have hnbhd : ψ.source ∩ ψ ⁻¹' Metric.ball (ψ p₀) r ∈ 𝓝 p₀ := by
      refine IsOpen.mem_nhds ?_ ⟨mem_extChartAt_source p₀, Metric.mem_ball_self hr_pos⟩
      exact (continuousOn_extChartAt p₀).isOpen_inter_preimage
        (isOpen_extChartAt_source p₀) Metric.isOpen_ball
    filter_upwards [hnbhd] with q ⟨hq_src, hq_ball⟩
    have hq_W : ψ q ∈ W := hball_sub hq_ball
    have hq_EK : q ∈ ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K := by
      have := hq_W.2
      rwa [Set.mem_preimage, ψ.left_inv hq_src] at this
    refine ⟨hq_EK, ?_⟩
    have := hball_eq (ψ q) hq_ball
    change h (ψ.symm (ψ q)) = M_max at this
    rwa [ψ.left_inv hq_src] at this
  have hS_max_eq : ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K ⊆ S_max := by
    have hsub_eq : S_max ⊆ ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K := fun _ hz => hz.1
    have hclopen_sub : IsClopen {z : ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K | z.1 ∈ S_max} :=
      ⟨hS_max_closed.preimage continuous_subtype_val, hS_max_open.preimage continuous_subtype_val⟩
    haveI : ConnectedSpace (ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K) := isConnected_iff_connectedSpace.mp hEK_conn
    have hne_sub : {z : ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K | z.1 ∈ S_max}.Nonempty :=
      ⟨⟨z_max, hz_max_EK⟩, hz_max_EK, rfl⟩
    have huniv := hclopen_sub.eq_univ hne_sub
    intro z hz
    have : (⟨z, hz⟩ : ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K) ∈ {w : ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K | w.1 ∈ S_max} := by
      rw [huniv]; trivial
    exact this
  -- Step B: Since `h = ‖F‖² ≡ M_max` on `ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K`, `fderiv ℝ v = 0` in every chart, so `F` is
  -- locally constant, hence constant on connected `ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K`.
  have hF_const : ∀ z₁ z₂ : c.domain.curve.N,
      ConnectedComponents.mk z₁ = K → ConnectedComponents.mk z₂ = K →
      c.u (c.domain.curve.ν z₁) = c.u (c.domain.curve.ν z₂) := by
    obtain ⟨z_ref, hz_ref⟩ := hEK_ne
    let S_F : Set c.domain.curve.N := {z | z ∈ ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K ∧ F z = F z_ref}
    have hF_open : ∀ a : EuclideanSpace ℝ (Fin d), IsOpen {z | z ∈ ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K ∧ F z = a} := by
      intro a
      rw [isOpen_iff_mem_nhds]
      intro p₀ ⟨hp₀_EK, hp₀_eq⟩
      obtain ⟨hW_open, hw₀_W, hv_cd, hv_mem, hJe_bd, hv_small, hv_hol⟩ := hchart_props p₀ hp₀_EK
      set ψ := extChartAt 𝓘(ℂ, ℂ) p₀
      set W : Set ℂ := ψ.target ∩ ψ.symm ⁻¹' ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K
      let v : ℂ → EuclideanSpace ℝ (Fin d) := fun w => F (ψ.symm w)
      -- On `W`, `‖v w‖² = M_max` is constant, so `laplacian (‖v‖²) = 0`, hence `fderiv ℝ v = 0`.
      have hfd_zero : ∀ w ∈ W, fderiv ℝ v w = 0 := by
        intro w hw
        have hconst_sq : (fun u => ‖v u‖ ^ 2) =ᶠ[𝓝 w] fun _ => M_max := by
          filter_upwards [hW_open.mem_nhds hw] with u hu
          exact (hS_max_eq hu.2).2
        have hlap0 : laplacian (fun u => ‖v u‖ ^ 2) w = 0 := by
          have hdir0 : ∀ ξ : ℂ, fderiv ℝ (fun u => fderiv ℝ (fun y => ‖v y‖ ^ 2) u ξ) w ξ = 0 := by
            intro ξ
            have hev1 : (fun u => fderiv ℝ (fun y => ‖v y‖ ^ 2) u ξ) =ᶠ[𝓝 w] fun _ => 0 := by
              filter_upwards [hW_open.mem_nhds hw] with u hu
              have hcu : (fun y => ‖v y‖ ^ 2) =ᶠ[𝓝 u] fun _ => M_max := by
                filter_upwards [hW_open.mem_nhds hu] with y hy
                exact (hS_max_eq hy.2).2
              rw [hcu.fderiv_eq, fderiv_const]
              simp
            rw [hev1.fderiv_eq, fderiv_const]
            simp
          unfold laplacian
          rw [hdir0 1, hdir0 Complex.I, add_zero]
        have hge := laplacian_norm_sq_ge hW_open hV_open hJe_cd hJe_sq hC hv_cd hv_mem hv_hol
          hJe_bd hv_small hw
        rw [hlap0] at hge
        have h1_zero : fderiv ℝ v w 1 = 0 := by
          rw [← norm_eq_zero]
          nlinarith [sq_nonneg ‖fderiv ℝ v w 1‖, sq_nonneg ‖fderiv ℝ v w Complex.I‖]
        have hI_zero : fderiv ℝ v w Complex.I = 0 := by
          rw [← norm_eq_zero]
          nlinarith [sq_nonneg ‖fderiv ℝ v w 1‖, sq_nonneg ‖fderiv ℝ v w Complex.I‖]
        ext η
        have hη : η = η.re • (1 : ℂ) + η.im • Complex.I := by
          apply Complex.ext <;> simp
        rw [hη, map_add, map_smul, map_smul, h1_zero, hI_zero]
        simp
      obtain ⟨r, hr_pos, hball_sub⟩ := Metric.isOpen_iff.mp hW_open (ψ p₀) hw₀_W
      have hv_const_ball : ∀ w ∈ Metric.ball (ψ p₀) r, v w = v (ψ p₀) := by
        intro w hw
        exact (convex_ball (ψ p₀) r).is_const_of_fderivWithin_eq_zero
          (fun u hu => ((hv_cd.contDiffAt (hW_open.mem_nhds (hball_sub hu))).differentiableAt
            (by simp)).differentiableWithinAt)
          (fun u hu => by
            rw [fderivWithin_of_isOpen Metric.isOpen_ball hu]
            exact hfd_zero u (hball_sub hu))
          hw (Metric.mem_ball_self hr_pos)
      have hnbhd : ψ.source ∩ ψ ⁻¹' Metric.ball (ψ p₀) r ∈ 𝓝 p₀ := by
        refine IsOpen.mem_nhds ?_ ⟨mem_extChartAt_source p₀, Metric.mem_ball_self hr_pos⟩
        exact (continuousOn_extChartAt p₀).isOpen_inter_preimage
          (isOpen_extChartAt_source p₀) Metric.isOpen_ball
      filter_upwards [hnbhd] with q ⟨hq_src, hq_ball⟩
      have hq_EK : q ∈ ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K := by
        have := (hball_sub hq_ball).2
        rwa [Set.mem_preimage, ψ.left_inv hq_src] at this
      refine ⟨hq_EK, ?_⟩
      have := hv_const_ball (ψ q) hq_ball
      change F (ψ.symm (ψ q)) = F (ψ.symm (ψ p₀)) at this
      rw [ψ.left_inv hq_src, ψ.left_inv (mem_extChartAt_source p₀)] at this
      exact this.trans hp₀_eq
    have hSF_closed : IsClosed S_F := by
      have h1 : IsClosed {z : ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K | F z.1 = F z_ref} :=
        isClosed_eq hF_cont.restrict continuous_const
      have h2 := hEK_clopen.1.isClosedMap_subtype_val _ h1
      convert h2 using 1
      ext z; simp [S_F, and_comm]
    haveI : ConnectedSpace (ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K) := isConnected_iff_connectedSpace.mp hEK_conn
    have hclopen_F : IsClopen {z : ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K | z.1 ∈ S_F} :=
      ⟨hSF_closed.preimage continuous_subtype_val,
        (hF_open (F z_ref)).preimage continuous_subtype_val⟩
    have huniv_F := hclopen_F.eq_univ ⟨⟨z_ref, hz_ref⟩, hz_ref, rfl⟩
    intro z₁ z₂ hz₁ hz₂
    have h1 : F z₁ = F z_ref := by
      have : (⟨z₁, hz₁⟩ : ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K) ∈ {w : ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K | w.1 ∈ S_F} := by
        rw [huniv_F]; trivial
      exact this.2
    have h2 : F z₂ = F z_ref := by
      have : (⟨z₂, hz₂⟩ : ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K) ∈ {w : ImplicitAtlas.Full.DM.Impl.ElementaryContraction.E c.domain K | w.1 ∈ S_F} := by
        rw [huniv_F]; trivial
      exact this.2
    have hFeq : F z₁ = F z₂ := h1.trans h2.symm
    have hφeq : φ (c.u (c.domain.curve.ν z₁)) = φ (c.u (c.domain.curve.ν z₂)) :=
      e.injective (sub_left_inj.mp hFeq)
    have hleft1 := φ.left_inv (h_all z₁ hz₁).1
    have hleft2 := φ.left_inv (h_all z₂ hz₂).1
    rw [← hleft1, hφeq, hleft2]
  -- Step C: Contradiction with `c.stable`.
  exact not_mapStable_of_const_on_unstableRational c.domain c.u K hK hF_const c.stable

end ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceConstant
