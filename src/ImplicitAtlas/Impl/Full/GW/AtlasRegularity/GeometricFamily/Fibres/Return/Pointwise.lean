import ImplicitAtlas.Specs.Full.GW.AtlasFamilyFibres

/-!
# Pointwise construction and overlap compatibility for `returnForm`

For `p ∈ g.D.Ω` and a `(0,1)`-form `h : g.Form p`, constructs the pulled-back `(0,1)`-form
`returnForm g hg p hp h : g.Form 0` on the central fibre `C̃₀`, proves well-definedness across all
core–core, core–cylinder, and cylinder–cylinder overlaps, verifies the `(0,1)` antilinearity and
nodal vanishing conditions, and verifies the exact `FiberSpaces.Return` formulas on `disk 2` and
on `{y | 0 ≤ y 1}` together with ℝ-linearity in `h`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily

set_option maxHeartbeats 1200000

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return

section Pointwise

variable {I : Context} (g : G I)

/-- The pointwise `(0,1)`-form condition from `G.TargetSq`. -/
def IsZeroOneForm (p : g.D.P) (h : g.Form p) : Prop :=
  ∀ z, let q := (g.D.norm p).ν z
    (∃ l : ℂ →ₗ[ℝ] I.V, h z = ⇑l) ∧
    (q.val ∉ g.D.reg → h z = 0) ∧
    ∀ v : ℂ, h z (Complex.I * v) = -I.J.ac.endo (g.u p q) (h z v)

lemma IsZeroOneForm.map_add {p : g.D.P} {h : g.Form p} (hh : IsZeroOneForm g p h)
    (z : g.D.Riem p) (v₁ v₂ : ℂ) : h z (v₁ + v₂) = h z v₁ + h z v₂ := by
  obtain ⟨l, hl⟩ := (hh z).1
  rw [hl]; exact l.map_add v₁ v₂

lemma IsZeroOneForm.map_smul {p : g.D.P} {h : g.Form p} (hh : IsZeroOneForm g p h)
    (z : g.D.Riem p) (c : ℝ) (v : ℂ) : h z (c • v) = c • h z v := by
  obtain ⟨l, hl⟩ := (hh z).1
  rw [hl]; exact l.map_smul c v

lemma IsZeroOneForm.map_zero {p : g.D.P} {h : g.Form p} (hh : IsZeroOneForm g p h)
    (z : g.D.Riem p) : h z 0 = 0 := by
  obtain ⟨l, hl⟩ := (hh z).1
  rw [hl]; exact l.map_zero

lemma IsZeroOneForm.of_targetSq {p : g.D.P} {h : g.Form p} {r : ℝ}
    (ht : g.TargetSq p h r) : IsZeroOneForm g p h := ht.1

/-! ### Elementary lemmas for `disc` and `box` -/

lemma norm_disc (y : PlaneCoord) : ‖disc y‖ = Real.exp (-y 1) := by
  have h1 : ‖disc y‖ ^ 2 = (Real.exp (-y 1)) ^ 2 := by
    rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]
    simp [disc, endToDisc]
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * y 0)
    nlinarith
  have hnn : 0 ≤ ‖disc y‖ := norm_nonneg _
  have hep : 0 ≤ Real.exp (-y 1) := (Real.exp_pos _).le
  nlinarith

lemma disc_ne_zero (y : PlaneCoord) : disc y ≠ 0 := by
  intro h
  have := norm_disc y
  rw [h, norm_zero] at this
  linarith [Real.exp_pos (-y 1)]

lemma disc_add_int_period (y : PlaneCoord) (n : ℤ) :
    disc (y + (n : ℝ) • planeDir 0) = disc y := by
  have h0 : (y + (n : ℝ) • planeDir 0) 0 = y 0 + (n : ℝ) := by
    simp [planeDir, EuclideanSpace.single_apply]
  have h1 : (y + (n : ℝ) • planeDir 0) 1 = y 1 := by
    simp [planeDir, EuclideanSpace.single_apply]
  apply Complex.ext
  · simp [disc, endToDisc, h0, h1]
    rw [mul_add, mul_comm (2 * Real.pi) (n : ℝ), Real.cos_add_int_mul_two_pi]
  · simp [disc, endToDisc, h0, h1]
    rw [mul_add, mul_comm (2 * Real.pi) (n : ℝ), Real.sin_add_int_mul_two_pi]

lemma box_add_int_period (a : ℂ) (b : Bool) (y : PlaneCoord) (n : ℤ) :
    box a b (y + (n : ℝ) • planeDir 0) = box a b y := by
  simp only [box, disc_add_int_period]

lemma disc_eq_iff (y₁ y₂ : PlaneCoord) :
    disc y₁ = disc y₂ ↔ y₁ 1 = y₂ 1 ∧ ∃ n : ℤ, y₂ = y₁ + (n : ℝ) • planeDir 0 := by
  constructor
  · intro h
    have hnorm : Real.exp (-y₁ 1) = Real.exp (-y₂ 1) := by
      rw [← norm_disc y₁, ← norm_disc y₂, h]
    have hy1 : y₁ 1 = y₂ 1 := by
      have := Real.exp_injective hnorm; linarith
    have hexp_pos : (0 : ℝ) < Real.exp (-y₁ 1) := Real.exp_pos _
    have hre : Real.cos (2 * Real.pi * y₁ 0) = Real.cos (2 * Real.pi * y₂ 0) := by
      have h' := congrArg Complex.re h
      simp [disc, endToDisc, ← hy1] at h'
      exact h'
    have him : Real.sin (2 * Real.pi * y₁ 0) = Real.sin (2 * Real.pi * y₂ 0) := by
      have h' := congrArg Complex.im h
      simp [disc, endToDisc, ← hy1] at h'
      exact h'
    have hexpI : Complex.exp (↑(2 * Real.pi * y₂ 0) * Complex.I) =
        Complex.exp (↑(2 * Real.pi * y₁ 0) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, hre, him]
    rw [Complex.exp_eq_exp_iff_exists_int] at hexpI
    obtain ⟨n, hn⟩ := hexpI
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have h0 : y₂ 0 = y₁ 0 + (n : ℝ) := by
      have hre_n := congrArg Complex.im hn
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, sub_zero, Complex.add_im,
        Complex.intCast_re, Complex.intCast_im, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.re_ofNat, Complex.im_ofNat] at hre_n
      have hmul : 2 * Real.pi * y₂ 0 = 2 * Real.pi * (y₁ 0 + (n : ℝ)) := by linarith
      exact mul_left_cancel₀ h2pi hmul
    refine ⟨hy1, n, ?_⟩
    ext i; fin_cases i
    · simp [planeDir, EuclideanSpace.single_apply, h0]
    · simp [planeDir, EuclideanSpace.single_apply, hy1]
  · rintro ⟨_, n, rfl⟩
    exact (disc_add_int_period y₁ n).symm

lemma box_mem_ann_zero {b : Bool} {y : PlaneCoord} {r : ℝ} (hr : 0 < r)
    (hy : Real.exp (-y 1) < r) : box 0 b y ∈ ann 0 r := by
  have hd : ‖disc y‖ < r := by rw [norm_disc]; exact hy
  cases b <;> simpa [box, ann, hr] using hd

/-! ### Core and cylinder local evaluations -/

/-- Inverse of the bijective ℝ-linear derivative `g.deriv 0 (g.c.patch 0 i) z`. -/
def patchDerivEquiv (hg : g.Good) (i : Fin g.c.m) (z : PlaneCoord) (hz : z ∈ disk 2) :
    PlaneCoord ≃ₗ[ℝ] ℂ :=
  LinearEquiv.ofBijective
    (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch 0 i) z).toLinearMap
    ((((hg.2.1.2 0 hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1).2.2.2.1 i).2 z hz).2)

/-- Inverse of the bijective ℝ-linear derivative `g.deriv 0 (g.c.cyl 0 j b) y`. -/
def cylDerivEquiv (hg : g.Good) (j : Fin g.D.N) (b : Bool) (y : PlaneCoord) (hy : y ∈ wide 0) :
    PlaneCoord ≃ₗ[ℝ] ℂ :=
  LinearEquiv.ofBijective
    (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl 0 j b) y).toLinearMap
    ((((hg.2.2.1.2 0 hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1).2.2 j).2.2.2 b).2 y hy).2.2.1

/-- Local formula on a core disk `disk 2`. -/
def coreEval (hg : g.Good) (p : g.D.P) (h : g.Form p) (i : Fin g.c.m)
    (z : PlaneCoord) (hz : z ∈ disk 2) (w : ℂ) : I.V :=
  let e := patchDerivEquiv g hg i z hz
  let d' := g.deriv p (g.c.patch p i) z
  h (g.c.patch p i z) ((d' (e.symm w) - Complex.I * d' (e.symm (Complex.I * w))) / 2)

/-- Local formula on a cylindrical end/neck `{y | 0 ≤ y 1}`. -/
def cylEval (hg : g.Good) (p : g.D.P) (h : g.Form p) (j : Fin g.D.N) (b : Bool)
    (y : PlaneCoord) (hy : 0 ≤ y 1) (w : ℂ) : I.V :=
  let hyw : y ∈ wide 0 := ⟨by linarith, Or.inl rfl⟩
  let e := cylDerivEquiv g hg j b y hyw
  let d' := g.deriv p (g.c.cyl p j b) y
  let a := p.1 j
  if a ≠ 0 ∧ 6 * length a < y 1 then 0
  else
    let pt := g.tube.pt (g.u p (g.c.endPt p j b y)) (g.u 0 (g.c.endPt 0 j b y))
    let η := pt (h (g.c.cyl p j b y) (d' (e.symm w)))
    if a = 0 then η else g.cut.b (y 1 - 3 * length a) • η

/-! ### Basic properties of `coreEval` and `cylEval` -/

lemma coreEval_deriv (hg : g.Good) (p : g.D.P) (h : g.Form p) (i : Fin g.c.m)
    (z : PlaneCoord) (hz : z ∈ disk 2) (v u : PlaneCoord)
    (hdu : g.deriv 0 (g.c.patch 0 i) z u = Complex.I * g.deriv 0 (g.c.patch 0 i) z v) :
    coreEval g hg p h i z hz (g.deriv 0 (g.c.patch 0 i) z v) =
      h (g.c.patch p i z)
        ((g.deriv p (g.c.patch p i) z v - Complex.I * g.deriv p (g.c.patch p i) z u) / 2) := by
  simp only [coreEval]
  have hv : (patchDerivEquiv g hg i z hz).symm (g.deriv 0 (g.c.patch 0 i) z v) = v := by
    show (patchDerivEquiv g hg i z hz).symm (patchDerivEquiv g hg i z hz v) = v
    exact (patchDerivEquiv g hg i z hz).symm_apply_apply v
  have hu : (patchDerivEquiv g hg i z hz).symm
      (Complex.I * g.deriv 0 (g.c.patch 0 i) z v) = u := by
    rw [← hdu]
    show (patchDerivEquiv g hg i z hz).symm (patchDerivEquiv g hg i z hz u) = u
    exact (patchDerivEquiv g hg i z hz).symm_apply_apply u
  rw [hv, hu]

lemma cylEval_deriv (hg : g.Good) (p : g.D.P) (h : g.Form p) (j : Fin g.D.N) (b : Bool)
    (y : PlaneCoord) (hy : 0 ≤ y 1) (v : PlaneCoord) :
    cylEval g hg p h j b y hy (g.deriv 0 (g.c.cyl 0 j b) y v) =
      if p.1 j ≠ 0 ∧ 6 * length (p.1 j) < y 1 then 0
      else
        let η := g.tube.pt (g.u p (g.c.endPt p j b y)) (g.u 0 (g.c.endPt 0 j b y))
          (h (g.c.cyl p j b y) (g.deriv p (g.c.cyl p j b) y v))
        if p.1 j = 0 then η else g.cut.b (y 1 - 3 * length (p.1 j)) • η := by
  simp only [cylEval]
  have hv : (cylDerivEquiv g hg j b y ⟨by linarith, Or.inl rfl⟩).symm
      (g.deriv 0 (g.c.cyl 0 j b) y v) = v :=
    (cylDerivEquiv g hg j b y ⟨by linarith, Or.inl rfl⟩).symm_apply_apply v
  rw [hv]

lemma coreEval_linear (hg : g.Good) (p : g.D.P) {h : g.Form p} (hh : IsZeroOneForm g p h)
    (i : Fin g.c.m) (z : PlaneCoord) (hz : z ∈ disk 2) :
    ∃ l : ℂ →ₗ[ℝ] I.V, coreEval g hg p h i z hz = ⇑l := by
  obtain ⟨lh, hlh⟩ := (hh (g.c.patch p i z)).1
  let e := patchDerivEquiv g hg i z hz
  let d' : PlaneCoord →ₗ[ℝ] ℂ := (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) z).toLinearMap
  let mI : ℂ →ₗ[ℝ] ℂ := LinearMap.mulLeft ℝ Complex.I
  let L : ℂ →ₗ[ℝ] ℂ := ((1 / 2 : ℝ) • (d'.comp e.symm.toLinearMap -
    mI.comp (d'.comp (e.symm.toLinearMap.comp mI))))
  refine ⟨lh.comp L, ?_⟩
  ext w
  simp only [coreEval, LinearMap.comp_apply, L, LinearMap.smul_apply, LinearMap.sub_apply,
    mI, LinearMap.mulLeft_apply, hlh, G.deriv]
  congr 1
  change (d' (e.symm w) - Complex.I * d' (e.symm (Complex.I * w))) / 2 =
    (1 / 2 : ℝ) • (d' (e.symm w) - Complex.I * d' (e.symm (Complex.I * w)))
  rw [Complex.real_smul]; push_cast; ring

lemma coreEval_antilinear (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) {h : g.Form p}
    (hh : IsZeroOneForm g p h) (i : Fin g.c.m) (z : PlaneCoord) (hz : z ∈ disk 2) (w : ℂ) :
    coreEval g hg p h i z hz (Complex.I * w) =
      -I.J.ac.endo (g.u 0 (g.c.pos 0 i z)) (coreEval g hg p h i z hz w) := by
  let e := patchDerivEquiv g hg i z hz
  let d' := g.deriv p (g.c.patch p i) z
  have hI2 : Complex.I * (Complex.I * w) = -w := by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  have hneg : d' (e.symm (-w)) = -d' (e.symm w) := by
    simp only [map_neg, d', G.deriv]
  have harg : (d' (e.symm (Complex.I * w)) - Complex.I * d' (e.symm (Complex.I * (Complex.I * w)))) / 2 =
      Complex.I * ((d' (e.symm w) - Complex.I * d' (e.symm (Complex.I * w))) / 2) := by
    rw [hI2, hneg]
    linear_combination d' (e.symm (Complex.I * w)) / 2 * Complex.I_sq
  have hu : g.u p (g.c.pos p i z) = g.u 0 (g.c.pos 0 i z) :=
    (hg.2.2.2.2.1.2.2 p hp).2.1 i z hz
  simp only [coreEval]
  rw [harg, (hh (g.c.patch p i z)).2.2, hu]

/-- On a cylinder, `d' ∘ d⁻¹` is ℂ-linear (commutes with multiplication by `Complex.I`). -/
lemma cyl_deriv_comp_I (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (j : Fin g.D.N) (b : Bool)
    (y : PlaneCoord) (hy0 : y ∈ wide 0) (hyp : y ∈ wide (p.1 j)) (w : ℂ) :
    g.deriv p (g.c.cyl p j b) y ((cylDerivEquiv g hg j b y hy0).symm (Complex.I * w)) =
      Complex.I * g.deriv p (g.c.cyl p j b) y ((cylDerivEquiv g hg j b y hy0).symm w) := by
  have h0_mem : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let e := cylDerivEquiv g hg j b y hy0
  let d' := g.deriv p (g.c.cyl p j b) y
  have hj0 : e (planeDir 0) = (2 * Real.pi : ℝ) • (Complex.I * e (planeDir 1)) :=
    ((((hg.2.2.1.2 0 h0_mem).2.2 j).2.2.2 b).2 y hy0).2.2.2.1
  have hjp : d' (planeDir 0) = (2 * Real.pi : ℝ) • (Complex.I * d' (planeDir 1)) :=
    ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 y hyp).2.2.2.1
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hbase1 : e.symm (Complex.I * e (planeDir 1)) = (2 * Real.pi)⁻¹ • planeDir 0 := by
    apply e.injective
    rw [e.apply_symm_apply, map_smul, hj0, smul_smul, inv_mul_cancel₀ h2pi, one_smul]
  have hbase0 : e.symm (Complex.I * e (planeDir 0)) = -(2 * Real.pi) • planeDir 1 := by
    apply e.injective
    rw [e.apply_symm_apply, map_smul, hj0, Complex.real_smul, ← mul_assoc,
      mul_comm Complex.I _, mul_assoc, ← mul_assoc Complex.I, Complex.I_mul_I, neg_one_mul]
    simp [Complex.real_smul]
  set v := e.symm w
  have hv_eq : v = v 0 • planeDir 0 + v 1 • planeDir 1 := by
    ext k; fin_cases k <;> simp [planeDir, EuclideanSpace.single_apply]
  have hw_eq : w = v 0 • e (planeDir 0) + v 1 • e (planeDir 1) := by
    calc w = e v := (e.apply_symm_apply w).symm
      _ = v 0 • e (planeDir 0) + v 1 • e (planeDir 1) := by
          conv_lhs => rw [hv_eq]
          rw [map_add, map_smul, map_smul]
  have hIw : Complex.I * w =
      v 0 • (Complex.I * e (planeDir 0)) + v 1 • (Complex.I * e (planeDir 1)) := by
    rw [hw_eq, mul_add]
    simp only [Complex.real_smul]; ring
  have hL : d' (e.symm (Complex.I * w)) =
      v 0 • (-(2 * Real.pi) • d' (planeDir 1)) + v 1 • ((2 * Real.pi)⁻¹ • d' (planeDir 0)) := by
    rw [hIw, map_add, map_smul, map_smul, hbase0, hbase1]
    simp only [d', G.deriv, map_add, map_smul]
  have hR : Complex.I * d' v =
      v 0 • (Complex.I * d' (planeDir 0)) + v 1 • (Complex.I * d' (planeDir 1)) := by
    conv_lhs => rw [hv_eq]
    have hlin : d' (v 0 • planeDir 0 + v 1 • planeDir 1) =
        v 0 • d' (planeDir 0) + v 1 • d' (planeDir 1) := by
      simp only [d', G.deriv, map_add, map_smul]
    rw [hlin, mul_add]
    simp only [Complex.real_smul]; ring
  show d' (e.symm (Complex.I * w)) = Complex.I * d' v
  rw [hL, hR, hjp]
  simp only [Complex.real_smul]
  push_cast
  have hinv : (2 * (Real.pi : ℂ))⁻¹ * (2 * (Real.pi : ℂ)) = 1 := by
    have : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast h2pi
    exact inv_mul_cancel₀ this
  linear_combination (v 0 : ℂ) * (2 * (Real.pi : ℂ)) * d' (planeDir 1) * (-Complex.I_sq) +
    (v 1 : ℂ) * Complex.I * d' (planeDir 1) * hinv

lemma cylEval_linear (hg : g.Good) (p : g.D.P) {h : g.Form p} (hh : IsZeroOneForm g p h)
    (j : Fin g.D.N) (b : Bool) (y : PlaneCoord) (hy : 0 ≤ y 1) :
    ∃ l : ℂ →ₗ[ℝ] I.V, cylEval g hg p h j b y hy = ⇑l := by
  by_cases hcut : p.1 j ≠ 0 ∧ 6 * length (p.1 j) < y 1
  · refine ⟨0, ?_⟩; ext w; simp [cylEval, hcut]
  · obtain ⟨lh, hlh⟩ := (hh (g.c.cyl p j b y)).1
    let e := cylDerivEquiv g hg j b y ⟨by linarith, Or.inl rfl⟩
    let d' : PlaneCoord →ₗ[ℝ] ℂ := (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) y).toLinearMap
    let pt := (g.tube.pt (g.u p (g.c.endPt p j b y)) (g.u 0 (g.c.endPt 0 j b y))).toLinearMap
    let L₀ := pt.comp (lh.comp (d'.comp e.symm.toLinearMap))
    refine ⟨if p.1 j = 0 then L₀ else g.cut.b (y 1 - 3 * length (p.1 j)) • L₀, ?_⟩
    ext w
    by_cases ha : p.1 j = 0
    · simp only [cylEval, ha, ne_eq, not_true_eq_false, false_and, ite_false, ite_true,
        L₀, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, pt, d', e, hlh, G.deriv,
        LinearEquiv.coe_toLinearMap]
      rfl
    · have hnot : ¬ (6 * length (p.1 j) < y 1) := fun hlt => hcut ⟨ha, hlt⟩
      simp only [cylEval, ha, hnot, and_false, ite_false, L₀, LinearMap.smul_apply,
        LinearMap.comp_apply, ContinuousLinearMap.coe_coe, pt, d', e, hlh, G.deriv,
        LinearEquiv.coe_toLinearMap]
      rfl

lemma cylEval_antilinear (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) {h : g.Form p}
    (hh : IsZeroOneForm g p h) (j : Fin g.D.N) (b : Bool) (y : PlaneCoord) (hy : 0 ≤ y 1)
    (w : ℂ) :
    cylEval g hg p h j b y hy (Complex.I * w) =
      -I.J.ac.endo (g.u 0 (g.c.endPt 0 j b y)) (cylEval g hg p h j b y hy w) := by
  by_cases hcut : p.1 j ≠ 0 ∧ 6 * length (p.1 j) < y 1
  · simp [cylEval, hcut]
  · have hval : valid (p.1 j) (y 1) := by
      refine ⟨hy, ?_⟩
      by_cases ha : p.1 j = 0
      · exact Or.inl ha
      · exact Or.inr (le_of_not_gt fun hlt => hcut ⟨ha, hlt⟩)
    have hy0 : y ∈ wide 0 := ⟨by linarith, Or.inl rfl⟩
    have hyp : y ∈ wide (p.1 j) := ⟨by linarith, by
      rcases hval.2 with ha | hle
      · exact Or.inl ha
      · exact Or.inr (by linarith)⟩
    have htar0 : (g.u 0 (g.c.endPt 0 j b y), g.u p (g.c.endPt p j b y)) ∈ g.tube.target :=
      (((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hval).2.2
    have htar : (g.u p (g.c.endPt p j b y), g.u 0 (g.c.endPt 0 j b y)) ∈ g.tube.target :=
      (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar0).1
    have hptJ := fun v => (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar).2.2.2 v |>.2
    simp only [cylEval, hcut, ite_false]
    rw [cyl_deriv_comp_I g hg hp j b y hy0 hyp w, (hh (g.c.cyl p j b y)).2.2, map_neg, hptJ]
    by_cases ha : p.1 j = 0 <;> simp [ha, map_smul, smul_neg]

/-! ### Overlap compatibilities -/

/-- Helper: if `(c.fromDisk i (0, z)) = (c.fromDisk l (p', w))` with `p' ∈ Ω`, then `p' = 0`. -/
lemma param_eq_zero_of_fromDisk_eq (hg : g.Good) {p' : g.D.P} (hp' : p' ∈ g.D.Ω)
    {q₀ : g.D.C 0} {qp : g.D.C p'} (heq : q₀.val = qp.val) : p' = 0 := by
  have h0_mem : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbase : g.D.base p' = g.D.base 0 := by
    have h1 := q₀.property
    have h2 := qp.property
    simp only [NodalCurveFamily.fibre, mem_preimage, mem_singleton_iff] at h1 h2
    rw [← h2, ← heq, h1]
  have hlinv := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have := congrArg g.D.inv hbase
  rwa [hlinv hp', hlinv h0_mem] at this

/-- Core–core overlap compatibility. -/
lemma coreEval_eq_coreEval (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (h : g.Form p)
    {i l : Fin g.c.m} {z w : PlaneCoord} (hz : z ∈ disk 2) (hw : w ∈ disk 2)
    (heq : g.c.patch 0 i z = g.c.patch 0 l w) (v : ℂ) :
    coreEval g hg p h i z hz v = coreEval g hg p h l w hw v := by
  have h0_mem : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCA := hg.2.1
  have hpos0 : g.c.pos 0 i z = g.c.pos 0 l w := congrArg (g.D.norm 0).ν heq
  have hposp : g.c.pos p i z = g.c.pos p l w :=
    ((hCA.2 p hp).2.2.2.2.1 i z hz l w hw).mpr hpos0
  have hregp : (g.c.pos p i z).val ∈ g.D.reg :=
    ((hCA.2 p hp).2.2.2.1 i).2 z hz |>.1
  have hpatchp : g.c.patch p i z = g.c.patch p l w :=
    (g.D.norm p).unique_lift _ _ hregp hposp
  -- Smooth transition map `τ x := (c.coord l (c.fromDisk i (0, x))).2` near `z`.
  let U_l := g.D.Ω ×ˢ disk 2
  have hopen_l : IsOpen (g.c.fromDisk l '' U_l) := (hCA.1 l).1
  have hlinv_l : LeftInvOn (g.c.coord l) (g.c.fromDisk l) U_l := (hCA.1 l).2.1
  have hsm_i : ContMDiffOn 𝓘(ℝ, g.D.P × PlaneCoord)
      𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ)) ∞ (g.c.fromDisk i) (g.D.Ω ×ˢ disk 2) :=
    (hCA.1 i).2.2.1
  have hsm_cl : ContMDiffOn 𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ))
      𝓘(ℝ, g.D.P × PlaneCoord) ∞ (g.c.coord l) (g.c.fromDisk l '' U_l) :=
    (hCA.1 l).2.2.2
  let f₀ : PlaneCoord → g.D.S.P.T := fun x => g.c.fromDisk i (0, x)
  let τ : PlaneCoord → PlaneCoord := fun x => (g.c.coord l (f₀ x)).2
  have hf₀_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ)) ∞
      f₀ (disk 2) := by
    have hinj : ContMDiff 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, g.D.P × PlaneCoord) ∞
        (fun x : PlaneCoord => ((0 : g.D.P), x)) :=
      (contDiff_const.prod contDiff_id).contMDiff
    exact hsm_i.comp hinj.contMDiffOn (fun x hx => ⟨h0_mem, hx⟩)
  have hf₀_z : f₀ z ∈ g.c.fromDisk l '' U_l :=
    ⟨(0, w), ⟨h0_mem, hw⟩, by simp [f₀, Cover.fromDisk, hpos0]⟩
  have hτ_w : τ z = w := by
    have hfz : f₀ z = g.c.fromDisk l ((0 : g.D.P), w) := by simp [f₀, Cover.fromDisk, hpos0]
    exact (congrArg (fun t => (g.c.coord l t).2) hfz).trans
      (congrArg Prod.snd (@hlinv_l ((0 : g.D.P), w) ⟨h0_mem, hw⟩))
  have hnhds : ∀ᶠ x in 𝓝 z, x ∈ disk 2 ∧ f₀ x ∈ g.c.fromDisk l '' U_l := by
    have hd_open : IsOpen (disk 2) := Metric.isOpen_ball
    have hcont : ContinuousAt f₀ z :=
      (hf₀_sm.contMDiffAt (hd_open.mem_nhds hz)).continuousAt
    exact Filter.inter_mem (hd_open.mem_nhds hz)
      (hcont.preimage_mem_nhds (hopen_l.mem_nhds hf₀_z))
  have hτ_sm : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) ∞ τ z := by
    have h1 := hf₀_sm.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)
    have h2 := hsm_cl.contMDiffAt (hopen_l.mem_nhds hf₀_z)
    have hsnd : ContMDiffAt 𝓘(ℝ, g.D.P × PlaneCoord) 𝓘(ℝ, PlaneCoord) ∞
        (fun q : g.D.P × PlaneCoord => q.2) (g.c.coord l (f₀ z)) :=
      (ContinuousLinearMap.snd ℝ g.D.P PlaneCoord).contDiff.contMDiff.contMDiffAt
    exact hsnd.comp z (h2.comp z h1)
  have hτ_ev0 : (fun x => g.c.patch 0 l (τ x)) =ᶠ[𝓝 z] g.c.patch 0 i := by
    filter_upwards [hnhds] with x ⟨hx, hfx⟩
    obtain ⟨⟨p', x'⟩, ⟨hp', hx'⟩, hEq⟩ := hfx
    have hp0 : p' = 0 := param_eq_zero_of_fromDisk_eq g hg hp' (by simpa [f₀, Cover.fromDisk] using hEq.symm)
    subst hp0
    have hτx : τ x = x' :=
      (congrArg (fun t => (g.c.coord l t).2) hEq.symm).trans
        (congrArg Prod.snd (@hlinv_l ((0 : g.D.P), x') ⟨h0_mem, hx'⟩))
    rw [hτx]
    have hpos_x : g.c.pos 0 l x' = g.c.pos 0 i x := Subtype.ext hEq
    exact (g.D.norm 0).unique_lift _ _ (((hCA.2 0 h0_mem).2.2.2.1 l).2 x' hx' |>.1) hpos_x
  have hτ_evp : (fun x => g.c.patch p l (τ x)) =ᶠ[𝓝 z] g.c.patch p i := by
    filter_upwards [hnhds] with x ⟨hx, hfx⟩
    obtain ⟨⟨p', x'⟩, ⟨hp', hx'⟩, hEq⟩ := hfx
    have hp0 : p' = 0 := param_eq_zero_of_fromDisk_eq g hg hp' (by simpa [f₀, Cover.fromDisk] using hEq.symm)
    subst hp0
    have hτx : τ x = x' :=
      (congrArg (fun t => (g.c.coord l t).2) hEq.symm).trans
        (congrArg Prod.snd (@hlinv_l ((0 : g.D.P), x') ⟨h0_mem, hx'⟩))
    rw [hτx]
    have hpos_x0 : g.c.pos 0 l x' = g.c.pos 0 i x := Subtype.ext hEq
    have hpos_xp : g.c.pos p l x' = g.c.pos p i x :=
      ((hCA.2 p hp).2.2.2.2.1 l x' hx' i x hx).mpr hpos_x0
    exact (g.D.norm p).unique_lift _ _ (((hCA.2 p hp).2.2.2.1 l).2 x' hx' |>.1) hpos_xp
  have hd0_comp : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch 0 i) z =
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch 0 l) w).comp
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) τ z) := by
    rw [← hτ_ev0.mfderiv_eq]
    have hpl := (((hCA.2 0 h0_mem).2.2.2.1 l).1.contMDiffAt
      (Metric.isOpen_ball.mem_nhds hw)).mdifferentiableAt (by simp)
    have hτd := hτ_sm.mdifferentiableAt (by simp)
    rw [← hτ_w] at hpl ⊢
    exact mfderiv_comp z hpl hτd
  have hdp_comp : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) z =
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p l) w).comp
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) τ z) := by
    rw [← hτ_evp.mfderiv_eq]
    have hpl := (((hCA.2 p hp).2.2.2.1 l).1.contMDiffAt
      (Metric.isOpen_ball.mem_nhds hw)).mdifferentiableAt (by simp)
    have hτd := hτ_sm.mdifferentiableAt (by simp)
    rw [← hτ_w] at hpl ⊢
    exact mfderiv_comp z hpl hτd
  -- Now compare `coreEval` at `(i, z)` and `(l, w)`.
  set dτ := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) τ z
  have hinv_eq : ∀ u : ℂ,
      dτ ((patchDerivEquiv g hg i z hz).symm u) = (patchDerivEquiv g hg l w hw).symm u := by
    intro u
    apply (patchDerivEquiv g hg l w hw).injective
    rw [LinearEquiv.apply_symm_apply]
    have h1 : (patchDerivEquiv g hg l w hw) (dτ ((patchDerivEquiv g hg i z hz).symm u)) =
        ((mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch 0 l) w).comp dτ)
          ((patchDerivEquiv g hg i z hz).symm u) := rfl
    rw [h1, ← hd0_comp]
    exact (patchDerivEquiv g hg i z hz).apply_symm_apply u
  have hdp_eq : ∀ u : ℂ,
      g.deriv p (g.c.patch p i) z ((patchDerivEquiv g hg i z hz).symm u) =
      g.deriv p (g.c.patch p l) w ((patchDerivEquiv g hg l w hw).symm u) := by
    intro u
    change (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) z)
        ((patchDerivEquiv g hg i z hz).symm u) = _
    rw [hdp_comp]
    exact congrArg (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p l) w) (hinv_eq u)
  simp only [coreEval, hpatchp, hdp_eq]

/-- On a core–cylinder overlap `patch 0 i z = cyl 0 j b y` with `z ∈ disk 2` and `0 ≤ y 1`,
necessarily `y 1 < 1`. -/
lemma core_cyl_overlap_lt_one (hg : g.Good) {i : Fin g.c.m} {z : PlaneCoord} (hz : z ∈ disk 2)
    {j : Fin g.D.N} {b : Bool} {y : PlaneCoord} (hy : 0 ≤ y 1)
    (heq : g.c.patch 0 i z = g.c.cyl 0 j b y) : y 1 < 1 := by
  have h0_mem : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCA := hg.2.1
  have hNA := hg.2.2.1
  have hdisj := (hCA.2 0 h0_mem).2.2.1
  have hnot_gt : ∀ y' : PlaneCoord, 1 < y' 1 → g.c.endPt 0 j b y' ∉ g.c.disks 0 2 := by
    intro y' hy' hmem
    have hyw : y' ∈ wide 0 := ⟨by linarith, Or.inl rfl⟩
    have hend : g.c.endPt 0 j b y' = g.c.pair 0 j (box 0 b y') :=
      ((((hNA.2 0 h0_mem).2.2 j).2.2.2 b).2 y' hyw).1
    have hbox : box 0 b y' ∈ ann 0 (Real.exp (-1)) :=
      box_mem_ann_zero (Real.exp_pos _) (Real.exp_lt_exp.mpr (by linarith))
    have hmid : g.c.endPt 0 j b y' ∈ g.c.middle 0 (Real.exp (-1)) :=
      ⟨j, box 0 b y', hbox, hend.symm⟩
    exact Set.disjoint_left.mp hdisj hmem hmid
  by_contra hge
  push_neg at hge
  -- Perturb `y` slightly upward in `y 1`: `y' ↦ (endPt 0 j b y').val` stays in `fromDisk i '' (Ω ×ˢ disk 2)`.
  have hopen_i : IsOpen (g.c.fromDisk i '' (g.D.Ω ×ˢ disk 2)) := (hCA.1 i).1
  have hval_mem : (g.c.endPt 0 j b y).val ∈ g.c.fromDisk i '' (g.D.Ω ×ˢ disk 2) := by
    refine ⟨(0, z), ⟨h0_mem, hz⟩, ?_⟩
    simp [Cover.fromDisk, Cover.pos, Cover.endPt, heq]
  have hwide_open : IsOpen (wide 0) := by
    have : wide 0 = {y : PlaneCoord | -(1 : ℝ) / 4 < y 1} := by ext x; simp [wide]
    rw [this]; exact isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hyw : y ∈ wide 0 := ⟨by linarith, Or.inl rfl⟩
  have hcont_end : ContinuousAt (fun y' => (g.c.endPt 0 j b y').val) y := by
    have h1 := ((((hNA.2 0 h0_mem).2.2 j).2.2.2 b).1.contMDiffAt
      (hwide_open.mem_nhds hyw)).continuousAt
    exact (g.D.norm 0).smooth.continuous.continuousAt.comp h1
  have hnhds := hcont_end.preimage_mem_nhds (hopen_i.mem_nhds hval_mem)
  rw [Metric.mem_nhds_iff] at hnhds
  obtain ⟨ε, hε, hball⟩ := hnhds
  let y' : PlaneCoord := y + (ε / 2) • planeDir 1
  have hy'_dist : dist y' y < ε := by
    rw [dist_eq_norm, show y' - y = (ε / 2) • planeDir 1 by simp [y']]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), planeDir, EuclideanSpace.norm_single]
    simp; linarith
  obtain ⟨⟨p', z'⟩, ⟨hp', hz'⟩, hEq'⟩ := hball hy'_dist
  have hp0 : p' = 0 := param_eq_zero_of_fromDisk_eq g hg hp' (by simpa [Cover.fromDisk] using hEq'.symm)
  subst hp0
  have hmem' : g.c.endPt 0 j b y' ∈ g.c.disks 0 2 := ⟨i, z', hz', Subtype.ext hEq'⟩
  have hy'1 : 1 < y' 1 := by
    simp only [y', PiLp.add_apply, PiLp.smul_apply, planeDir, EuclideanSpace.single_apply,
      ite_true, smul_eq_mul, mul_one]
    linarith
  exact hnot_gt y' hy'1 hmem'

/-- Core–cylinder overlap compatibility. -/
lemma coreEval_eq_cylEval (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) {h : g.Form p}
    (hh : IsZeroOneForm g p h) {i : Fin g.c.m} {z : PlaneCoord} (hz : z ∈ disk 2)
    {j : Fin g.D.N} {b : Bool} {y : PlaneCoord} (hy : 0 ≤ y 1)
    (heq : g.c.patch 0 i z = g.c.cyl 0 j b y) (v : ℂ) :
    coreEval g hg p h i z hz v = cylEval g hg p h j b y hy v := by
  have h0_mem : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCA := hg.2.1
  have hNA := hg.2.2.1
  have hy1_lt : y 1 < 1 := core_cyl_overlap_lt_one g hg hz hy heq
  have hy_Ioo : y 1 ∈ Ioo (-(1 : ℝ) / 4) 1 := ⟨by linarith, hy1_lt⟩
  have hy0 : y ∈ wide 0 := ⟨by linarith, Or.inl rfl⟩
  have hyp : y ∈ wide (p.1 j) := ⟨by linarith, by
    by_cases ha : p.1 j = 0
    · exact Or.inl ha
    · have hlen := ((hNA.2 p hp).2.2 j).1 ha
      exact Or.inr (by linarith)⟩
  have hpos0 : g.c.pos 0 i z = g.c.endPt 0 j b y := congrArg (g.D.norm 0).ν heq
  have hposp : g.c.pos p i z = g.c.endPt p j b y :=
    ((hCA.2 p hp).2.2.2.2.2.1 i z hz j b y hy_Ioo).mpr hpos0
  have hpatchp : g.c.patch p i z = g.c.cyl p j b y :=
    (g.D.norm p).unique_lift _ _ (((hCA.2 p hp).2.2.2.1 i).2 z hz |>.1) hposp
  -- Cutoff = 1 and parallel transport = id on the overlap!
  have hnot_cut : ¬ (p.1 j ≠ 0 ∧ 6 * length (p.1 j) < y 1) := by
    rintro ⟨ha, hlt⟩
    have hlen := ((hNA.2 p hp).2.2 j).1 ha
    linarith
  have hcut_one : p.1 j ≠ 0 → g.cut.b (y 1 - 3 * length (p.1 j)) = 1 := fun ha =>
    g.cut.left _ (by have := ((hNA.2 p hp).2.2 j).1 ha; linarith)
  have hu_eq : g.u p (g.c.endPt p j b y) = g.u 0 (g.c.endPt 0 j b y) := by
    rw [← hposp, ← hpos0]; exact (hg.2.2.2.2.1.2.2 p hp).2.1 i z hz
  have hpt_id : ∀ x : I.V,
      g.tube.pt (g.u p (g.c.endPt p j b y)) (g.u 0 (g.c.endPt 0 j b y)) x = x := fun x => by
    rw [hu_eq]; exact (hg.2.2.2.1.2.2.2.2.2.1 _).2.2.2 x
  -- Smooth transition map `τ y' := (c.coord i (c.endPt 0 j b y').val).2` near `y`.
  let U_i := g.D.Ω ×ˢ disk 2
  have hopen_i : IsOpen (g.c.fromDisk i '' U_i) := (hCA.1 i).1
  have hlinv_i : LeftInvOn (g.c.coord i) (g.c.fromDisk i) U_i := (hCA.1 i).2.1
  have hsm_ci : ContMDiffOn 𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ))
      𝓘(ℝ, g.D.P × PlaneCoord) ∞ (g.c.coord i) (g.c.fromDisk i '' U_i) :=
    (hCA.1 i).2.2.2
  let f₀ : PlaneCoord → g.D.S.P.T := fun y' => (g.c.endPt 0 j b y').val
  let τ : PlaneCoord → PlaneCoord := fun y' => (g.c.coord i (f₀ y')).2
  have hwide_open : IsOpen (wide 0) := by
    have : wide 0 = {y' : PlaneCoord | -(1 : ℝ) / 4 < y' 1} := by ext x; simp [wide]
    rw [this]; exact isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hf₀_sm : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ)) ∞ f₀ y :=
    ((g.D.norm 0).smooth.contMDiffAt).comp y
      ((((hNA.2 0 h0_mem).2.2 j).2.2.2 b).1.contMDiffAt (hwide_open.mem_nhds hy0))
  have hf₀_y : f₀ y ∈ g.c.fromDisk i '' U_i :=
    ⟨(0, z), ⟨h0_mem, hz⟩, by simp [f₀, Cover.fromDisk, hpos0]⟩
  have hτ_z : τ y = z := by
    have hfy : f₀ y = g.c.fromDisk i ((0 : g.D.P), z) := by simp [f₀, Cover.fromDisk, hpos0]
    exact (congrArg (fun t => (g.c.coord i t).2) hfy).trans
      (congrArg Prod.snd (@hlinv_i ((0 : g.D.P), z) ⟨h0_mem, hz⟩))
  have hτ_sm : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) ∞ τ y := by
    have hsnd : ContMDiffAt 𝓘(ℝ, g.D.P × PlaneCoord) 𝓘(ℝ, PlaneCoord) ∞
        (fun q : g.D.P × PlaneCoord => q.2) (g.c.coord i (f₀ y)) :=
      (ContinuousLinearMap.snd ℝ g.D.P PlaneCoord).contDiff.contMDiff.contMDiffAt
    exact hsnd.comp y ((hsm_ci.contMDiffAt (hopen_i.mem_nhds hf₀_y)).comp y hf₀_sm)
  have hIoo_nhds : ∀ᶠ y' in 𝓝 y, y' 1 ∈ Ioo (-(1 : ℝ) / 4) 1 :=
    ((isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous).mem_nhds hy_Ioo)
  have hnhds : ∀ᶠ y' in 𝓝 y, y' 1 ∈ Ioo (-(1 : ℝ) / 4) 1 ∧ f₀ y' ∈ g.c.fromDisk i '' U_i :=
    hIoo_nhds.and (hf₀_sm.continuousAt.preimage_mem_nhds (hopen_i.mem_nhds hf₀_y))
  have hτ_ev0 : (fun y' => g.c.patch 0 i (τ y')) =ᶠ[𝓝 y] g.c.cyl 0 j b := by
    filter_upwards [hnhds] with y' ⟨_, hfy'⟩
    obtain ⟨⟨p', z'⟩, ⟨hp', hz'⟩, hEq'⟩ := hfy'
    have hp0 : p' = 0 := param_eq_zero_of_fromDisk_eq g hg hp' (by simpa [f₀, Cover.fromDisk] using hEq'.symm)
    subst hp0
    have hτy' : τ y' = z' :=
      (congrArg (fun t => (g.c.coord i t).2) hEq'.symm).trans
        (congrArg Prod.snd (@hlinv_i ((0 : g.D.P), z') ⟨h0_mem, hz'⟩))
    rw [hτy']
    exact (g.D.norm 0).unique_lift _ _ (((hCA.2 0 h0_mem).2.2.2.1 i).2 z' hz' |>.1) (Subtype.ext hEq')
  have hτ_evp : (fun y' => g.c.patch p i (τ y')) =ᶠ[𝓝 y] g.c.cyl p j b := by
    filter_upwards [hnhds] with y' ⟨hy'I, hfy'⟩
    obtain ⟨⟨p', z'⟩, ⟨hp', hz'⟩, hEq'⟩ := hfy'
    have hp0 : p' = 0 := param_eq_zero_of_fromDisk_eq g hg hp' (by simpa [f₀, Cover.fromDisk] using hEq'.symm)
    subst hp0
    have hτy' : τ y' = z' :=
      (congrArg (fun t => (g.c.coord i t).2) hEq'.symm).trans
        (congrArg Prod.snd (@hlinv_i ((0 : g.D.P), z') ⟨h0_mem, hz'⟩))
    rw [hτy']
    have hpos_p' := ((hCA.2 p hp).2.2.2.2.2.1 i z' hz' j b y' hy'I).mpr (Subtype.ext hEq')
    exact (g.D.norm p).unique_lift _ _ (((hCA.2 p hp).2.2.2.1 i).2 z' hz' |>.1) hpos_p'
  have hd0_comp : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl 0 j b) y =
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch 0 i) z).comp
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) τ y) := by
    rw [← hτ_ev0.mfderiv_eq]
    have hpi := (((hCA.2 0 h0_mem).2.2.2.1 i).1.contMDiffAt
      (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
    have hτd := hτ_sm.mdifferentiableAt (by simp)
    rw [← hτ_z] at hpi ⊢
    exact mfderiv_comp y hpi hτd
  have hdp_comp : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) y =
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) z).comp
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) τ y) := by
    rw [← hτ_evp.mfderiv_eq]
    have hpi := (((hCA.2 p hp).2.2.2.1 i).1.contMDiffAt
      (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
    have hτd := hτ_sm.mdifferentiableAt (by simp)
    rw [← hτ_z] at hpi ⊢
    exact mfderiv_comp y hpi hτd
  set dτ := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) τ y
  have hinv_eq : ∀ u : ℂ,
      dτ ((cylDerivEquiv g hg j b y hy0).symm u) = (patchDerivEquiv g hg i z hz).symm u := by
    intro u
    apply (patchDerivEquiv g hg i z hz).injective
    rw [LinearEquiv.apply_symm_apply]
    have h1 : (patchDerivEquiv g hg i z hz) (dτ ((cylDerivEquiv g hg j b y hy0).symm u)) =
        ((mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch 0 i) z).comp dτ)
          ((cylDerivEquiv g hg j b y hy0).symm u) := rfl
    rw [h1, ← hd0_comp]
    exact (cylDerivEquiv g hg j b y hy0).apply_symm_apply u
  have hdp_eq : ∀ u : ℂ,
      g.deriv p (g.c.patch p i) z ((patchDerivEquiv g hg i z hz).symm u) =
      g.deriv p (g.c.cyl p j b) y ((cylDerivEquiv g hg j b y hy0).symm u) := by
    intro u
    symm
    change (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j b) y)
        ((cylDerivEquiv g hg j b y hy0).symm u) = _
    rw [hdp_comp]
    exact congrArg (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) z) (hinv_eq u)
  have harg : (g.deriv p (g.c.patch p i) z ((patchDerivEquiv g hg i z hz).symm v) -
      Complex.I * g.deriv p (g.c.patch p i) z
        ((patchDerivEquiv g hg i z hz).symm (Complex.I * v))) / 2 =
      g.deriv p (g.c.cyl p j b) y ((cylDerivEquiv g hg j b y hy0).symm v) := by
    rw [hdp_eq v, hdp_eq (Complex.I * v), cyl_deriv_comp_I g hg hp j b y hy0 hyp v]
    linear_combination -g.deriv p (g.c.cyl p j b) y ((cylDerivEquiv g hg j b y hy0).symm v) / 2 * Complex.I_sq
  simp only [coreEval, cylEval, hnot_cut, ite_false]
  rw [hpatchp, harg, hpt_id]
  by_cases ha : p.1 j = 0
  · simp [ha]
  · simp [ha, hcut_one ha]

/-- Cylinder–cylinder overlap compatibility. -/
lemma cylEval_eq_cylEval (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (h : g.Form p)
    {j₁ j₂ : Fin g.D.N} {b₁ b₂ : Bool} {y₁ y₂ : PlaneCoord} (hy₁ : 0 ≤ y₁ 1) (hy₂ : 0 ≤ y₂ 1)
    (heq : g.c.cyl 0 j₁ b₁ y₁ = g.c.cyl 0 j₂ b₂ y₂) (v : ℂ) :
    cylEval g hg p h j₁ b₁ y₁ hy₁ v = cylEval g hg p h j₂ b₂ y₂ hy₂ v := by
  have h0_mem : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNA := hg.2.2.1
  have hy₁w : y₁ ∈ wide 0 := ⟨by linarith, Or.inl rfl⟩
  have hy₂w : y₂ ∈ wide 0 := ⟨by linarith, Or.inl rfl⟩
  have hend1 : g.c.endPt 0 j₁ b₁ y₁ = g.c.pair 0 j₁ (box 0 b₁ y₁) :=
    ((((hNA.2 0 h0_mem).2.2 j₁).2.2.2 b₁).2 y₁ hy₁w).1
  have hend2 : g.c.endPt 0 j₂ b₂ y₂ = g.c.pair 0 j₂ (box 0 b₂ y₂) :=
    ((((hNA.2 0 h0_mem).2.2 j₂).2.2.2 b₂).2 y₂ hy₂w).1
  have hpair : g.c.pair 0 j₁ (box 0 b₁ y₁) = g.c.pair 0 j₂ (box 0 b₂ y₂) := by
    rw [← hend1, ← hend2]; exact congrArg (g.D.norm 0).ν heq
  have hbox1 : box 0 b₁ y₁ ∈ ann 0 2 :=
    box_mem_ann_zero (by norm_num) ((Real.exp_le_one_iff.mpr (by linarith)).trans_lt (by norm_num))
  have hbox2 : box 0 b₂ y₂ ∈ ann 0 2 :=
    box_mem_ann_zero (by norm_num) ((Real.exp_le_one_iff.mpr (by linarith)).trans_lt (by norm_num))
  have hj : j₁ = j₂ := by
    by_contra hne
    have hdisj := (hNA.2 0 h0_mem).2.1 j₁ j₂ hne
    exact Set.disjoint_left.mp hdisj ⟨box 0 b₁ y₁, hbox1, rfl⟩
      ⟨box 0 b₂ y₂, hbox2, hpair.symm⟩
  subst hj
  have hbox_eq : box 0 b₁ y₁ = box 0 b₂ y₂ := by
    have h1 := ((hNA.2 0 h0_mem).2.2 j₁).2.2.1 (box 0 b₁ y₁) hbox1
    have h2 := ((hNA.2 0 h0_mem).2.2 j₁).2.2.1 (box 0 b₂ y₂) hbox2
    rw [← h1, ← h2, hpair]
  have hb : b₁ = b₂ := by
    cases b₁ <;> cases b₂
    · rfl
    · simp [box] at hbox_eq
      exact absurd hbox_eq.1.symm (disc_ne_zero y₂)
    · simp [box] at hbox_eq
      exact absurd hbox_eq.1 (disc_ne_zero y₁)
    · rfl
  subst hb
  have hdisc_eq : disc y₁ = disc y₂ := by
    cases b₁ <;> simpa [box] using hbox_eq
  obtain ⟨hy1_eq, n, hy2_eq⟩ := (disc_eq_iff y₁ y₂).mp hdisc_eq
  by_cases hcut : p.1 j₁ ≠ 0 ∧ 6 * length (p.1 j₁) < y₁ 1
  · simp [cylEval, hcut, ← hy1_eq]
  · have hval1 : valid (p.1 j₁) (y₁ 1) := ⟨hy₁, by
      by_cases ha : p.1 j₁ = 0
      · exact Or.inl ha
      · exact Or.inr (le_of_not_gt fun hlt => hcut ⟨ha, hlt⟩)⟩
    have hwide_open : ∀ q ∈ g.D.Ω, IsOpen (wide (q.1 j₁)) := fun q _ => by
      by_cases ha : q.1 j₁ = 0
      · have : wide (q.1 j₁) = {y : PlaneCoord | -(1 : ℝ) / 4 < y 1} := by ext x; simp [wide, ha]
        rw [this]; exact isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
      · have : wide (q.1 j₁) = {y : PlaneCoord | -(1 : ℝ) / 4 < y 1} ∩
            {y : PlaneCoord | y 1 < 6 * length (q.1 j₁) + 1 / 4} := by ext x; simp [wide, ha]
        rw [this]
        exact (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)
    have hcyl_shift : ∀ q ∈ g.D.Ω, y₁ ∈ wide (q.1 j₁) →
        g.c.cyl q j₁ b₁ y₂ = g.c.cyl q j₁ b₁ y₁ ∧
        mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl q j₁ b₁) y₂ =
        mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl q j₁ b₁) y₁ := by
      intro q hq hyq
      let tr : PlaneCoord → PlaneCoord := fun y => y + (n : ℝ) • planeDir 0
      have htr_ev : (fun y => g.c.cyl q j₁ b₁ (tr y)) =ᶠ[𝓝 y₁] g.c.cyl q j₁ b₁ := by
        filter_upwards [(hwide_open q hq).mem_nhds hyq] with y hy
        have hty : tr y ∈ wide (q.1 j₁) := by
          have h1 : (tr y) 1 = y 1 := by simp [tr, planeDir, EuclideanSpace.single_apply]
          simpa [wide, h1] using hy
        have h1 := ((((hNA.2 q hq).2.2 j₁).2.2.2 b₁).2 (tr y) hty).1
        have h2 := ((((hNA.2 q hq).2.2 j₁).2.2.2 b₁).2 y hy).1
        have hreg := ((((hNA.2 q hq).2.2 j₁).2.2.2 b₁).2 (tr y) hty).2.1
        have hend_eq : g.c.endPt q j₁ b₁ (tr y) = g.c.endPt q j₁ b₁ y := by
          rw [h1, h2, box_add_int_period]
        exact (g.D.norm q).unique_lift _ _ hreg hend_eq
      refine ⟨by simpa [tr, hy2_eq] using htr_ev.self_of_nhds, ?_⟩
      have hmd1 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl q j₁ b₁) (tr y₁) :=
        ((((hNA.2 q hq).2.2 j₁).2.2.2 b₁).1.contMDiffAt
          ((hwide_open q hq).mem_nhds (by
            have h1 : (tr y₁) 1 = y₁ 1 := by simp [tr, planeDir, EuclideanSpace.single_apply]
            exact ⟨by rw [h1]; exact hyq.1, by rw [h1]; exact hyq.2⟩))).mdifferentiableAt
          (by simp)
      have hmd_tr : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) tr y₁ :=
        (contDiff_id.add contDiff_const).contMDiff.contMDiffAt.mdifferentiableAt le_top
      have hd_tr : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) tr y₁ =
          ContinuousLinearMap.id ℝ PlaneCoord := by
        rw [mfderiv_eq_fderiv]
        exact ((hasFDerivAt_id y₁).add_const _).fderiv
      have hcomp := mfderiv_comp y₁ hmd1 hmd_tr
      have hcomp' : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl q j₁ b₁ ∘ tr) y₁ =
          mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl q j₁ b₁) (tr y₁) := by
        rw [hcomp, hd_tr]
        ext w; rfl
      rw [hy2_eq]
      change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl q j₁ b₁) (tr y₁) = _
      rw [← hcomp']
      exact htr_ev.mfderiv_eq
    have hy1p : y₁ ∈ wide (p.1 j₁) := ⟨by linarith, by
      rcases hval1.2 with ha | hle
      · exact Or.inl ha
      · exact Or.inr (by linarith)⟩
    obtain ⟨hcyl0, hd0⟩ := hcyl_shift 0 h0_mem hy₁w
    obtain ⟨hcylp, hdp⟩ := hcyl_shift p hp hy1p
    have hinv_eq : (cylDerivEquiv g hg j₁ b₁ y₂ hy₂w).symm v =
        (cylDerivEquiv g hg j₁ b₁ y₁ hy₁w).symm v := by
      apply (cylDerivEquiv g hg j₁ b₁ y₁ hy₁w).injective
      rw [LinearEquiv.apply_symm_apply]
      have : (cylDerivEquiv g hg j₁ b₁ y₁ hy₁w) ((cylDerivEquiv g hg j₁ b₁ y₂ hy₂w).symm v) =
          (cylDerivEquiv g hg j₁ b₁ y₂ hy₂w) ((cylDerivEquiv g hg j₁ b₁ y₂ hy₂w).symm v) := by
        simp only [cylDerivEquiv, LinearEquiv.ofBijective_apply, ContinuousLinearMap.coe_coe, hd0]
      rw [this, LinearEquiv.apply_symm_apply]
    simp only [cylEval, hcut, ← hy1_eq, ite_false]
    simp only [G.deriv, Cover.endPt, hcyl0, hcylp, hdp, hinv_eq]
    rfl

/-! ### Global definition of `returnForm` and main pointwise properties -/

open Classical in
/-- The pulled-back `(0,1)`-form on `C̃₀`. -/
def returnForm (hg : g.Good) (p : g.D.P) (h : g.Form p) : g.Form 0 :=
  fun z₀ v =>
    if hcore : ∃ i, ∃ z ∈ disk 2, g.c.patch 0 i z = z₀ then
      let i := hcore.choose
      let z := hcore.choose_spec.choose
      let hz := hcore.choose_spec.choose_spec.1
      coreEval g hg p h i z hz v
    else if hcyl : ∃ j b y, 0 ≤ y 1 ∧ g.c.cyl 0 j b y = z₀ then
      let j := hcyl.choose
      let b := hcyl.choose_spec.choose
      let y := hcyl.choose_spec.choose_spec.choose
      let hy := hcyl.choose_spec.choose_spec.choose_spec.1
      cylEval g hg p h j b y hy v
    else 0

lemma returnForm_core (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (h : g.Form p)
    (i : Fin g.c.m) (z : PlaneCoord) (hz : z ∈ disk 2) (v : ℂ) :
    returnForm g hg p h (g.c.patch 0 i z) v = coreEval g hg p h i z hz v := by
  have hcore : ∃ i', ∃ z' ∈ disk 2, g.c.patch 0 i' z' = g.c.patch 0 i z := ⟨i, z, hz, rfl⟩
  simp only [returnForm, dif_pos hcore]
  exact coreEval_eq_coreEval g hg hp h hcore.choose_spec.choose_spec.1 hz
    hcore.choose_spec.choose_spec.2 v

lemma returnForm_cyl (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) {h : g.Form p}
    (hh : IsZeroOneForm g p h) (j : Fin g.D.N) (b : Bool) (y : PlaneCoord) (hy : 0 ≤ y 1)
    (v : ℂ) :
    returnForm g hg p h (g.c.cyl 0 j b y) v = cylEval g hg p h j b y hy v := by
  classical
  unfold returnForm
  split_ifs with hcore hcyl
  · exact coreEval_eq_cylEval g hg hp hh hcore.choose_spec.choose_spec.1 hy
      hcore.choose_spec.choose_spec.2 v
  · exact cylEval_eq_cylEval g hg hp h hcyl.choose_spec.choose_spec.choose_spec.1 hy
      hcyl.choose_spec.choose_spec.choose_spec.2 v
  · exact absurd ⟨j, b, y, hy, rfl⟩ hcyl

lemma returnForm_isZeroOne (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) {h : g.Form p}
    (hh : IsZeroOneForm g p h) : IsZeroOneForm g 0 (returnForm g hg p h) := by
  have h0_mem : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro z₀
  classical
  by_cases hcore : ∃ i, ∃ z ∈ disk 2, g.c.patch 0 i z = z₀
  · obtain ⟨i, z, hz, rfl⟩ := hcore
    have hfun : returnForm g hg p h (g.c.patch 0 i z) = coreEval g hg p h i z hz := by
      ext v; exact returnForm_core g hg hp h i z hz v
    have hreg : (g.c.pos 0 i z).val ∈ g.D.reg :=
      ((hg.2.1.2 0 h0_mem).2.2.2.1 i).2 z hz |>.1
    rw [hfun]
    exact ⟨coreEval_linear g hg p hh i z hz, fun hn => absurd hreg hn,
      coreEval_antilinear g hg hp hh i z hz⟩
  · by_cases hcyl : ∃ j b y, 0 ≤ y 1 ∧ g.c.cyl 0 j b y = z₀
    · obtain ⟨j, b, y, hy, rfl⟩ := hcyl
      have hfun : returnForm g hg p h (g.c.cyl 0 j b y) = cylEval g hg p h j b y hy := by
        ext v; exact returnForm_cyl g hg hp hh j b y hy v
      have hreg : (g.c.endPt 0 j b y).val ∈ g.D.reg :=
        ((((hg.2.2.1.2 0 h0_mem).2.2 j).2.2.2 b).2 y ⟨by linarith, Or.inl rfl⟩).2.1
      rw [hfun]
      exact ⟨cylEval_linear g hg p hh j b y hy, fun hn => absurd hreg hn,
        cylEval_antilinear g hg hp hh j b y hy⟩
    · have hfun : returnForm g hg p h z₀ = 0 := by
        ext v; simp only [returnForm, dif_neg hcore, dif_neg hcyl, Pi.zero_apply]
      rw [hfun]
      exact ⟨⟨0, rfl⟩, fun _ => rfl, fun _ => by simp⟩

lemma returnForm_add (hg : g.Good) (p : g.D.P) (h₁ h₂ : g.Form p) :
    returnForm g hg p (h₁ + h₂) = returnForm g hg p h₁ + returnForm g hg p h₂ := by
  classical
  ext z₀ v
  simp only [returnForm, Pi.add_apply]
  split_ifs
  · rfl
  · simp only [cylEval]
    split_ifs <;> simp [map_add, smul_add]
  · simp

lemma returnForm_smul (hg : g.Good) (p : g.D.P) (c : ℝ) (h : g.Form p) :
    returnForm g hg p (c • h) = c • returnForm g hg p h := by
  classical
  ext z₀ v
  simp only [returnForm, Pi.smul_apply]
  split_ifs
  · rfl
  · simp only [cylEval]
    split_ifs
    · simp only [smul_zero]
    · simp only [Pi.smul_apply, map_smul]
    · simp only [Pi.smul_apply, map_smul]; exact smul_comm _ _ _
  · simp only [smul_zero]

end Pointwise

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return
