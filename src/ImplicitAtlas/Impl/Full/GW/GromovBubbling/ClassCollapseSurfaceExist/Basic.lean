import ImplicitAtlas.Specs.Full.AN.GWModuli
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassBiholo.Prism
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurfaceLocal.Basic
import ImplicitAtlas.Impl.Full.WT.StableInput.Homology
import ImplicitAtlas.Impl.Full.HA.ReliefConvention.OrientationInterior

/-! Existence of the fundamental class of a compact Riemann surface (Hatcher, Theorem 3.26).

A positive triangle in a chart gives, on a compact neighbourhood of the centre, a section of the
orientation sheaf of HA.  Holomorphic changes of chart preserve orientation, so the value of this
section at each point is the local orientation class, and the sections glue to a global class. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Set Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.HA.Impl.ReliefConvention
open ImplicitAtlas.Full.XP.SheafImages
open ImplicitAtlas.Full.WT
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassBiholo
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurfaceLocal.Basic
open scoped Manifold ContDiff

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurfaceExist.Basic

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

variable {S : NormalizingSurface}

/-! ### Triangles in a chart -/

theorem tri_mul (m : ℂ) (v : Fin 3 → ℂ) (p : stdSimplex ℝ (Fin 3)) :
    tri (fun i => m * v i) p = m * tri v p := by
  show p.1 0 • (m * v 0) + p.1 1 • (m * v 1) + p.1 2 • (m * v 2) =
    m * (p.1 0 • v 0 + p.1 1 • v 1 + p.1 2 • v 2)
  simp only [Complex.real_smul]
  ring

theorem tri_sub (v : Fin 3 → ℂ) (c : ℂ) (p : stdSimplex ℝ (Fin 3)) :
    tri (fun i => v i - c) p = tri v p - c := by
  have h : ((p.1 0 : ℝ) : ℂ) + (p.1 1 : ℂ) + (p.1 2 : ℂ) = 1 := by exact_mod_cast sum_three p
  show p.1 0 • (v 0 - c) + p.1 1 • (v 1 - c) + p.1 2 • (v 2 - c) =
    (p.1 0 • v 0 + p.1 1 • v 1 + p.1 2 • v 2) - c
  simp only [Complex.real_smul]
  linear_combination (-c) * h

/-- The singular triangle of the chart `e` with base point `u` and vertex offsets `v`. -/
noncomputable def tsimp (e : PartialHomeomorph S.carrier ℂ) (u : ℂ) (v : Fin 3 → ℂ)
    (h : ∀ p, u + tri v p ∈ e.target) : Simplex 2 S.carrier :=
  ⟨fun p => e.symm (u + tri v p),
    e.continuousOn_symm.comp_continuous
      (continuous_const.add (continuous_tri (fun _ => v) continuous_const id continuous_id)) h⟩

theorem symm_mem_compl (e : PartialHomeomorph S.carrier ℂ) {y : S.carrier}
    {z : ℂ} (hz : z ∈ e.target) (hne : z ≠ e y) : e.symm z ∈ ({y}ᶜ : Set S.carrier) := by
  intro h
  apply hne
  rw [← Set.mem_singleton_iff.1 h, e.right_inv hz]

theorem abs_re_im {z : ℂ} {c : ℝ} (h : ‖z‖ ≤ c) : |z.re| ≤ c ∧ |z.im| ≤ c :=
  ⟨(Complex.abs_re_le_abs z).trans h, (Complex.abs_im_le_abs z).trans h⟩

theorem good_base_sub (a : ℂ) (ha : ‖a‖ ≤ 1 / 8) : Good (fun i => base i - a) := by
  obtain ⟨hr, hi⟩ := abs_re_im ha
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  obtain ⟨i1, i2⟩ := abs_le.1 hi
  have b0 : base 0 = 1 := rfl
  have b1 : base 1 = ((-(1/2) : ℝ) : ℂ) + Complex.I := rfl
  have b2 : base 2 = ((-(1/2) : ℝ) : ℂ) - Complex.I := rfl
  refine ⟨?_, ?_, ?_⟩
  · show 0 < cross (base 0 - a) (base 1 - a)
    have e : cross (base 0 - a) (base 1 - a) = 1 - a.re - 3 / 2 * a.im := by
      rw [b0, b1]
      simp only [cross, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
        Complex.one_im]
      ring
    rw [e]
    linarith
  · show 0 < cross (base 1 - a) (base 2 - a)
    have e : cross (base 1 - a) (base 2 - a) = 1 + 2 * a.re := by
      rw [b1, b2]
      simp only [cross, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [e]
    linarith
  · show 0 < cross (base 2 - a) (base 0 - a)
    have e : cross (base 2 - a) (base 0 - a) = 1 - a.re + 3 / 2 * a.im := by
      rw [b0, b2]
      simp only [cross, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
        Complex.one_im]
      ring
    rw [e]
    linarith

theorem norm_base_le (i : Fin 3) : ‖base i‖ ≤ 3 / 2 := by
  have h : ‖((-(1/2) : ℝ) : ℂ)‖ = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  fin_cases i
  · show ‖(1 : ℂ)‖ ≤ 3 / 2
    rw [norm_one]
    norm_num
  · show ‖((-(1/2) : ℝ) : ℂ) + Complex.I‖ ≤ 3 / 2
    refine (norm_add_le _ _).trans ?_
    rw [h, Complex.norm_eq_abs Complex.I, Complex.abs_I]
    norm_num
  · show ‖((-(1/2) : ℝ) : ℂ) - Complex.I‖ ≤ 3 / 2
    refine (norm_sub_le _ _).trans ?_
    rw [h, Complex.norm_eq_abs Complex.I, Complex.abs_I]
    norm_num

/-- A small reference triangle is a positive triangle containing its base point. -/
theorem base_mem_local (y : S.carrier) (r : ℝ) (hr : 0 < r)
    (h : ∀ p, chartAt ℂ y y + tri (r • base) p ∈ (chartAt ℂ y).target)
    (hc : Finsupp.single (tsimp (chartAt ℂ y) (chartAt ℂ y y) (r • base) h) (1 : ℤ) ∈
      relCycles ({y}ᶜ : Set S.carrier) 2) :
    relClass (Finsupp.single (tsimp (chartAt ℂ y) (chartAt ℂ y y) (r • base) h) (1 : ℤ)) hc ∈
      localOrientationClasses S y := by
  set w : ℂ := chartAt ℂ y y with hw
  set a : ℂ := w + r • base 0 with ha
  set b : ℂ := w + r • base 1 with hb
  set c : ℂ := w + r • base 2 with hc'
  have tm : ∀ p, triangleMap a b c p = w + tri (r • base) p := by
    intro p
    rw [triangle_translate w a b c p]
    congr 1
    have e : (![a - w, b - w, c - w] : Fin 3 → ℂ) = r • base := by
      funext i
      fin_cases i
      · show a - w = r • base 0
        rw [ha, add_sub_cancel_left]
      · show b - w = r • base 1
        rw [hb, add_sub_cancel_left]
      · show c - w = r • base 2
        rw [hc', add_sub_cancel_left]
    rw [e]
  have pos : IsPositiveTriangle a b c := by
    have e : ((starRingEnd ℂ) (b - a) * (c - a)).im = 3 * r ^ 2 := by
      have b0 : base 0 = 1 := rfl
      have b1 : base 1 = ((-(1/2) : ℝ) : ℂ) + Complex.I := rfl
      have b2 : base 2 = ((-(1/2) : ℝ) : ℂ) - Complex.I := rfl
      rw [ha, hb, hc', b0, b1, b2]
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
        Complex.sub_im, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        smul_eq_mul, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.one_re, Complex.one_im]
      ring
    show 0 < ((starRingEnd ℂ) (b - a) * (c - a)).im
    rw [e]
    positivity
  have int : w ∈ interior (convexHull ℝ ({a, b, c} : Set ℂ)) := by
    refine mem_interior.2 ⟨ball w (r / 8), ?_, isOpen_ball, mem_ball_self (by positivity)⟩
    intro z hz
    set q : ℂ := r⁻¹ • (z - w) with hq
    have zq : z = w + r • q := by
      rw [hq, smul_inv_smul₀ hr.ne']
      abel
    have qn : ‖q‖ ≤ 1 / 8 := by
      rw [hq, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr]
      have := mem_ball_iff_norm.1 hz
      linarith
    obtain ⟨hre, him⟩ := abs_re_im qn
    obtain ⟨r1, r2⟩ := abs_le.1 hre
    obtain ⟨i1, i2⟩ := abs_le.1 him
    set α : ℝ := (2 * q.re + 1) / 3 with hα
    set β : ℝ := (1 - q.re) / 3 + q.im / 2 with hβ
    set γ : ℝ := (1 - q.re) / 3 - q.im / 2 with hγ
    have key : z = ∑ i : Fin 3, (![α, β, γ] i) • (![a, b, c] i) := by
      rw [Fin.sum_univ_three, zq]
      show w + r • q = α • a + β • b + γ • c
      have b0 : base 0 = 1 := rfl
      have b1 : base 1 = ((-(1/2) : ℝ) : ℂ) + Complex.I := rfl
      have b2 : base 2 = ((-(1/2) : ℝ) : ℂ) - Complex.I := rfl
      rw [ha, hb, hc', b0, b1, b2, hα, hβ, hγ]
      refine Complex.ext ?_ ?_
      · simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
        ring
      · simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
        ring
    rw [key]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) ?_ (fun i _ => ?_)
    · fin_cases i
      · show 0 ≤ α
        rw [hα]
        linarith
      · show 0 ≤ β
        rw [hβ]
        linarith
      · show 0 ≤ γ
        rw [hγ]
        linarith
    · rw [Fin.sum_univ_three]
      show α + β + γ = 1
      rw [hα, hβ, hγ]
      ring
    · refine subset_convexHull ℝ _ ?_
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  refine ⟨_, a, b, c, hc, pos, int, fun p => ?_, fun p => ?_, rfl⟩
  · rw [tm]
    exact h p
  · show (chartAt ℂ y).symm (w + tri (r • base) p) = (chartAt ℂ y).symm (triangleMap a b c p)
    rw [tm]

/-- A positive triangle of any chart represents the local orientation class. -/
theorem chart_change (x y : S.carrier) (u : ℂ) (v : Fin 3 → ℂ) (hy : y ∈ (chartAt ℂ x).source)
    (hu : chartAt ℂ x y = u) (hg : Good v) (C : Set ℂ) (hC : Convex ℝ C) (huC : u ∈ C)
    (hCt : C ⊆ (chartAt ℂ x).target) (hv : ∀ p, u + tri v p ∈ C)
    (σ : Simplex 2 S.carrier) (hσ : ∀ p, σ p = (chartAt ℂ x).symm (u + tri v p))
    (hc : Finsupp.single σ (1 : ℤ) ∈ relCycles ({y}ᶜ : Set S.carrier) 2) :
    relClass (Finsupp.single σ 1) hc ∈ localOrientationClasses S y := by
  set e := chartAt ℂ x with he
  set e' := chartAt ℂ y with he'
  set u' : ℂ := e' y with hu'
  have huT : u ∈ e.target := hCt huC
  have esym : e.symm u = y := by
    rw [← hu]
    exact e.left_inv hy
  have hy' : y ∈ e'.source := mem_chart_source ℂ y
  have huT' : u' ∈ e'.target := e'.map_source hy'
  have esym' : e'.symm u' = y := e'.left_inv hy'
  set φ : ℂ → ℂ := fun z => e' (e.symm z) with hφ
  set ψ : ℂ → ℂ := fun z => e (e'.symm z) with hψ
  have φu : φ u = u' := by
    show e' (e.symm u) = u'
    rw [esym]
  have me := mdifferentiable_chart (I := 𝓘(ℂ, ℂ)) x
  have me' := mdifferentiable_chart (I := 𝓘(ℂ, ℂ)) y
  rw [← he] at me
  rw [← he'] at me'
  have d1 : DifferentiableAt ℂ φ u := by
    have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e.symm u :=
      me.2.mdifferentiableAt (e.open_target.mem_nhds huT)
    have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e' (e.symm u) :=
      me'.1.mdifferentiableAt (e'.open_source.mem_nhds (by rw [esym]; exact hy'))
    exact mdifferentiableAt_iff_differentiableAt.1 (h2.comp u h1)
  have d2 : DifferentiableAt ℂ ψ u' := by
    have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e'.symm u' :=
      me'.2.mdifferentiableAt (e'.open_target.mem_nhds huT')
    have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e (e'.symm u') :=
      me.1.mdifferentiableAt (e.open_source.mem_nhds (by rw [esym']; exact hy))
    exact mdifferentiableAt_iff_differentiableAt.1 (h2.comp u' h1)
  set O : Set ℂ := e.target ∩ e.symm ⁻¹' e'.source with hO
  have Oopen : IsOpen O := e.symm.isOpen_inter_preimage e'.open_source
  have uO : u ∈ O := ⟨huT, show e.symm u ∈ e'.source by rw [esym]; exact hy'⟩
  set d : ℂ := deriv φ u with hd
  have dne : d ≠ 0 := by
    have comp : HasDerivAt (ψ ∘ φ) (deriv ψ u' * d) u := by
      have h2 := d2.hasDerivAt
      rw [← φu] at h2 ⊢
      exact h2.comp u d1.hasDerivAt
    have idd : HasDerivAt (ψ ∘ φ) 1 u := by
      refine (hasDerivAt_id u).congr_of_eventuallyEq ?_
      filter_upwards [Oopen.mem_nhds uO] with z hz
      show e (e'.symm (e' (e.symm z))) = z
      rw [e'.left_inv hz.2, e.right_inv hz.1]
    have h := comp.unique idd
    intro h0
    rw [h0, mul_zero] at h
    exact zero_ne_one h
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 e'.open_target u' huT'
  have dpos : 0 < ‖d‖ := norm_pos_iff.2 dne
  have small : ∀ᶠ h in 𝓝 (0 : ℂ), u + h ∈ O ∧ ‖φ (u + h) - φ u - h • d‖ ≤ ‖d‖ / 2 * ‖h‖ ∧
      ‖φ (u + h) - u'‖ < ρ ∧ ‖d * h‖ < ρ := by
    have t0 : Filter.Tendsto (fun h : ℂ => u + h) (𝓝 0) (𝓝 u) := by
      have := (continuous_const.add continuous_id : Continuous fun h : ℂ => u + h).tendsto 0
      simpa using this
    have a1 : ∀ᶠ h in 𝓝 (0 : ℂ), u + h ∈ O := t0.eventually (Oopen.mem_nhds uO)
    have a2 : ∀ᶠ h in 𝓝 (0 : ℂ), ‖φ (u + h) - φ u - h • d‖ ≤ ‖d‖ / 2 * ‖h‖ :=
      (hasDerivAt_iff_isLittleO_nhds_zero.1 d1.hasDerivAt).def (by positivity)
    have a3 : ∀ᶠ h in 𝓝 (0 : ℂ), ‖φ (u + h) - u'‖ < ρ := by
      have := (d1.continuousAt.tendsto.comp t0).eventually (Metric.ball_mem_nhds (φ u) hρ)
      filter_upwards [this] with h hh
      rw [← φu]
      exact mem_ball_iff_norm.1 hh
    have a4 : ∀ᶠ h in 𝓝 (0 : ℂ), ‖d * h‖ < ρ := by
      have c : Continuous fun h : ℂ => ‖d * h‖ := (continuous_const.mul continuous_id).norm
      have := c.tendsto 0
      rw [mul_zero, norm_zero] at this
      exact this.eventually (gt_mem_nhds hρ)
    filter_upwards [a1, a2, a3, a4] with h h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.1 small
  set t : ℝ := min 1 (δ / (‖v‖ + 1)) with ht
  have tpos : 0 < t := lt_min one_pos (div_pos hδ (by positivity))
  have t1 : t ≤ 1 := min_le_left _ _
  have hsm : ∀ p, dist ((t : ℂ) * tri v p) 0 < δ := by
    intro p
    rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg tpos.le]
    have h1 : ‖tri v p‖ ≤ ‖v‖ := norm_tri_le _ _ (fun i => norm_le_pi_norm v i)
    have h2 : t * (‖v‖ + 1) ≤ δ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    calc t * ‖tri v p‖ ≤ t * ‖v‖ := mul_le_mul_of_nonneg_left h1 tpos.le
      _ < δ := by linarith
  have hne : ∀ (p : stdSimplex ℝ (Fin 3)) (k : Fin 3), p.1 k = 0 → (t : ℂ) * tri v p ≠ 0 :=
    fun p k hk => mul_ne_zero (by exact_mod_cast tpos.ne') (tri_ne_zero hg p k hk)
  -- shrink the triangle inside the first chart
  have coef : ∀ s : unitInterval, 0 < (1 - (s : ℝ)) + s * t := fun s => convex_pos s.2 tpos
  have coef1 : ∀ s : unitInterval, (1 - (s : ℝ)) + s * t ≤ 1 := fun s => by
    have := mul_le_mul_of_nonneg_left t1 s.2.1
    linarith
  have inC : ∀ (s : unitInterval) p, u + tri (((1 - (s : ℝ)) + s * t) • v) p ∈ C := by
    intro s p
    set c : ℝ := (1 - (s : ℝ)) + s * t with hcdef
    have m := hC huC (hv p) (sub_nonneg.2 (coef1 s)) (coef s).le (by ring : (1 - c) + c = 1)
    have eq : (1 - c) • u + c • (u + tri v p) = u + tri (c • v) p := by
      rw [tri_smul, smul_add, sub_smul, one_smul]
      abel
    rwa [eq] at m
  have inT : ∀ p, u + tri (t • v) p ∈ e.target := by
    intro p
    have := inC 1 p
    rw [show (1 - ((1 : unitInterval) : ℝ)) + ((1 : unitInterval) : ℝ) * t = t by simp] at this
    exact hCt this
  have tri_t : ∀ p, tri (t • v) p = (t : ℂ) * tri v p := fun p => by
    rw [tri_smul, Complex.real_smul]
  have hT : ∀ (p : stdSimplex ℝ (Fin 3)) (k : Fin 3), p.1 k = 0 →
      tsimp e u (t • v) inT p ∈ ({y}ᶜ : Set S.carrier) := by
    intro p k hk
    refine symm_mem_compl e (inT p) ?_
    rw [hu, tri_t]
    exact fun h => hne p k hk (add_right_eq_self.1 h)
  have cT := mem_relCycles_of_boundary (tsimp e u (t • v) inT) hT
  have step1 : relClass (Finsupp.single σ 1) hc =
      relClass (Finsupp.single (tsimp e u (t • v) inT) 1) cT := by
    let H : C(unitInterval × stdSimplex ℝ (Fin 3), S.carrier) :=
      ⟨fun z => e.symm (u + tri (((1 - (z.1 : ℝ)) + z.1 * t) • v) z.2),
        e.continuousOn_symm.comp_continuous (continuous_const.add (continuous_tri
          (fun z : unitInterval × stdSimplex ℝ (Fin 3) => ((1 - (z.1 : ℝ)) + z.1 * t) • v)
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
            ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).smul
              continuous_const) (fun z => z.2) continuous_snd))
          (fun z => hCt (inC z.1 z.2))⟩
    refine class_eq_of_homotopy H (fun s p k hk => ?_) σ (tsimp e u (t • v) inT)
      (fun p => ?_) (fun p => ?_) hc cT
    · refine symm_mem_compl e (hCt (inC s p)) ?_
      rw [hu, tri_smul]
      intro h
      have h' := add_right_eq_self.1 h
      rcases smul_eq_zero.1 h' with h0 | h0
      · exact (coef s).ne' h0
      · exact tri_ne_zero hg p k hk h0
    · show σ p = e.symm (u + tri (((1 - ((0 : unitInterval) : ℝ)) +
        ((0 : unitInterval) : ℝ) * t) • v) p)
      rw [hσ p, show (1 - ((0 : unitInterval) : ℝ)) + ((0 : unitInterval) : ℝ) * t = 1 by simp,
        one_smul]
    · show e.symm (u + tri (t • v) p) = e.symm (u + tri (((1 - ((1 : unitInterval) : ℝ)) +
        ((1 : unitInterval) : ℝ) * t) • v) p)
      rw [show (1 - ((1 : unitInterval) : ℝ)) + ((1 : unitInterval) : ℝ) * t = t by simp]
  -- change the chart
  set v1 : Fin 3 → ℂ := fun i => (d * (t : ℂ)) * v i with hv1
  have g1 : Good v1 := good_mul hg (mul_ne_zero dne (by exact_mod_cast tpos.ne'))
  have tri1 : ∀ p, tri v1 p = d * ((t : ℂ) * tri v p) := fun p => by
    rw [hv1, tri_mul, mul_assoc]
  have in1 : ∀ p, u' + tri v1 p ∈ ball u' ρ := by
    intro p
    rw [mem_ball_iff_norm, add_sub_cancel_left, tri1]
    exact (hsmall (hsm p)).2.2.2
  have cv : ∀ (s : unitInterval) p, u' + ((1 - (s : ℝ)) • (φ (u + (t : ℂ) * tri v p) - u') +
      (s : ℝ) • (d * ((t : ℂ) * tri v p))) ∈ ball u' ρ := by
    intro s p
    have a : φ (u + (t : ℂ) * tri v p) - u' ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff]
      exact (hsmall (hsm p)).2.2.1
    have b : d * ((t : ℂ) * tri v p) ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff]
      exact (hsmall (hsm p)).2.2.2
    have m := (convex_ball (0 : ℂ) ρ) a b (sub_nonneg.2 s.2.2) s.2.1 (by ring)
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    exact mem_ball_zero_iff.1 m
  have inT1 : ∀ p, u' + tri v1 p ∈ e'.target := fun p => hball (in1 p)
  have h1 : ∀ (p : stdSimplex ℝ (Fin 3)) (k : Fin 3), p.1 k = 0 →
      tsimp e' u' v1 inT1 p ∈ ({y}ᶜ : Set S.carrier) := by
    intro p k hk
    refine symm_mem_compl e' (inT1 p) ?_
    exact fun h => tri_ne_zero g1 p k hk (add_right_eq_self.1 h)
  have c1 := mem_relCycles_of_boundary (tsimp e' u' v1 inT1) h1
  have step2 : relClass (Finsupp.single (tsimp e u (t • v) inT) 1) cT =
      relClass (Finsupp.single (tsimp e' u' v1 inT1) 1) c1 := by
    have inO : ∀ p : stdSimplex ℝ (Fin 3), u + (t : ℂ) * tri v p ∈ O :=
      fun p => (hsmall (hsm p)).1
    have hcont : Continuous fun p : stdSimplex ℝ (Fin 3) => (t : ℂ) * tri v p :=
      continuous_const.mul (continuous_tri (fun _ => v) continuous_const id continuous_id)
    have φcont : ContinuousOn φ O := by
      refine e'.continuousOn.comp (e.continuousOn_symm.mono inter_subset_left) ?_
      intro z hz
      exact hz.2
    have φc : Continuous fun p : stdSimplex ℝ (Fin 3) => φ (u + (t : ℂ) * tri v p) :=
      φcont.comp_continuous (continuous_const.add hcont) inO
    let H : C(unitInterval × stdSimplex ℝ (Fin 3), S.carrier) :=
      ⟨fun z => e'.symm (u' + ((1 - (z.1 : ℝ)) • (φ (u + (t : ℂ) * tri v z.2) - u') +
          (z.1 : ℝ) • (d * ((t : ℂ) * tri v z.2)))),
        e'.continuousOn_symm.comp_continuous (continuous_const.add
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
              ((φc.comp continuous_snd).sub continuous_const)).add
            ((continuous_subtype_val.comp continuous_fst).smul
              (continuous_const.mul (hcont.comp continuous_snd)))))
          (fun z => hball (cv z.1 z.2))⟩
    refine class_eq_of_homotopy H (fun s p k hk => ?_) (tsimp e u (t • v) inT)
      (tsimp e' u' v1 inT1) (fun p => ?_) (fun p => ?_) cT c1
    · refine symm_mem_compl e' (hball (cv s p)) ?_
      rw [← hu']
      intro h
      have h' := add_right_eq_self.1 h
      set k0 : ℂ := (t : ℂ) * tri v p with hk0
      have kne : k0 ≠ 0 := hne p k hk
      have knorm : 0 < ‖k0‖ := norm_pos_iff.2 kne
      have rb := (hsmall (hsm p)).2.1
      rw [← hk0, φu, smul_eq_mul, mul_comm k0 d] at rb
      set rr : ℂ := φ (u + k0) - u' - d * k0 with hrr
      have eq : d * k0 = -((1 - (s : ℝ)) • rr) := by
        have : (1 - (s : ℝ)) • (φ (u + k0) - u') + (s : ℝ) • (d * k0) =
            d * k0 + (1 - (s : ℝ)) • rr := by
          rw [hrr]
          simp only [Complex.real_smul]
          push_cast
          ring
        rw [this] at h'
        exact eq_neg_of_add_eq_zero_left h'
      have n1 : ‖d * k0‖ ≤ ‖rr‖ := by
        rw [eq, norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 s.2.2)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [s.2.1])
      rw [norm_mul] at n1
      have n2 : ‖d‖ * ‖k0‖ ≤ ‖d‖ / 2 * ‖k0‖ := n1.trans rb
      have := mul_pos dpos knorm
      nlinarith
    · show e.symm (u + tri (t • v) p) = e'.symm (u' + ((1 - ((0 : unitInterval) : ℝ)) •
        (φ (u + (t : ℂ) * tri v p) - u') + ((0 : unitInterval) : ℝ) •
          (d * ((t : ℂ) * tri v p))))
      have z0 : ((0 : unitInterval) : ℝ) = 0 := rfl
      rw [z0, sub_zero, one_smul, zero_smul, add_zero, add_sub_cancel, tri_t]
      exact (e'.left_inv (inO p).2).symm
    · show e'.symm (u' + tri v1 p) = e'.symm (u' + ((1 - ((1 : unitInterval) : ℝ)) •
        (φ (u + (t : ℂ) * tri v p) - u') + ((1 : unitInterval) : ℝ) •
          (d * ((t : ℂ) * tri v p))))
      have z1 : ((1 : unitInterval) : ℝ) = 1 := rfl
      rw [z1, sub_self, zero_smul, one_smul, zero_add, tri1]
  -- deform to the reference triangle in the second chart
  have joined := join_base g1
  set P := joined.somePath with hP
  have gP : ∀ s, Good (P s) := fun s => joined.somePath_mem s
  have bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ s i, ‖P s i‖ ≤ M := by
    have : IsCompact (Set.range P) := isCompact_range P.continuous
    obtain ⟨M, hM⟩ := this.isBounded.exists_norm_le
    exact ⟨max M 0, le_max_right _ _, fun s i =>
      (norm_le_pi_norm (P s) i).trans ((hM _ ⟨s, rfl⟩).trans (le_max_left _ _))⟩
  obtain ⟨M, M0, hM⟩ := bound
  set r : ℝ := min 1 (ρ / (M + 1)) with hr
  have rpos : 0 < r := lt_min one_pos (div_pos hρ (by linarith))
  have r1 : r ≤ 1 := min_le_left _ _
  have inP : ∀ s p, u' + tri (r • P s) p ∈ ball u' ρ := by
    intro s p
    rw [mem_ball_iff_norm, add_sub_cancel_left, tri_smul, norm_smul, Real.norm_of_nonneg rpos.le]
    have h1 : ‖tri (P s) p‖ ≤ M := norm_tri_le _ _ (hM s)
    have h2 : r * (M + 1) ≤ ρ := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
    calc r * ‖tri (P s) p‖ ≤ r * M := mul_le_mul_of_nonneg_left h1 rpos.le
      _ < ρ := by linarith
  have coefr : ∀ s : unitInterval, 0 < (1 - (s : ℝ)) + s * r := fun s => convex_pos s.2 rpos
  have coefr1 : ∀ s : unitInterval, (1 - (s : ℝ)) + s * r ≤ 1 := fun s => by
    have := mul_le_mul_of_nonneg_left r1 s.2.1
    linarith
  have inS : ∀ (s : unitInterval) p, u' + tri (((1 - (s : ℝ)) + s * r) • v1) p ∈ ball u' ρ := by
    intro s p
    set c : ℝ := (1 - (s : ℝ)) + s * r with hcdef
    have m := (convex_ball u' ρ) (mem_ball_self hρ) (in1 p) (sub_nonneg.2 (coefr1 s))
      (coefr s).le (by ring : (1 - c) + c = 1)
    have eq : (1 - c) • u' + c • (u' + tri v1 p) = u' + tri (c • v1) p := by
      rw [tri_smul, smul_add, sub_smul, one_smul]
      abel
    rwa [eq] at m
  have inT2 : ∀ p, u' + tri (r • v1) p ∈ e'.target := by
    intro p
    have := inS 1 p
    rw [show (1 - ((1 : unitInterval) : ℝ)) + ((1 : unitInterval) : ℝ) * r = r by simp] at this
    exact hball this
  have inT3 : ∀ p, u' + tri (r • base) p ∈ e'.target := by
    intro p
    have := inP 1 p
    rw [hP, Path.target] at this
    exact hball this
  have avoid : ∀ (w : Fin 3 → ℂ) (hw : ∀ p, u' + tri w p ∈ e'.target), Good w →
      ∀ (p : stdSimplex ℝ (Fin 3)) (k : Fin 3), p.1 k = 0 →
        tsimp e' u' w hw p ∈ ({y}ᶜ : Set S.carrier) := by
    intro w hw gw p k hk
    refine symm_mem_compl e' (hw p) ?_
    exact fun h => tri_ne_zero gw p k hk (add_right_eq_self.1 h)
  have gbase : Good (r • base) := good_smul (by
    have := gP 1
    rwa [hP, Path.target] at this) rpos
  have c2 := mem_relCycles_of_boundary _ (avoid _ inT2 (good_smul g1 rpos))
  have c3 := mem_relCycles_of_boundary _ (avoid _ inT3 gbase)
  have step3 : relClass (Finsupp.single (tsimp e' u' v1 inT1) 1) c1 =
      relClass (Finsupp.single (tsimp e' u' (r • v1) inT2) 1) c2 := by
    let H : C(unitInterval × stdSimplex ℝ (Fin 3), S.carrier) :=
      ⟨fun z => e'.symm (u' + tri (((1 - (z.1 : ℝ)) + z.1 * r) • v1) z.2),
        e'.continuousOn_symm.comp_continuous (continuous_const.add (continuous_tri
          (fun z : unitInterval × stdSimplex ℝ (Fin 3) => ((1 - (z.1 : ℝ)) + z.1 * r) • v1)
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
            ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).smul
              continuous_const) (fun z => z.2) continuous_snd))
          (fun z => hball (inS z.1 z.2))⟩
    refine class_eq_of_homotopy H (fun s p k hk => ?_) _ _ (fun p => ?_) (fun p => ?_) c1 c2
    · exact avoid _ (fun q => hball (inS s q)) (good_smul g1 (coefr s)) p k hk
    · show e'.symm (u' + tri v1 p) = e'.symm (u' + tri (((1 - ((0 : unitInterval) : ℝ)) +
        ((0 : unitInterval) : ℝ) * r) • v1) p)
      rw [show (1 - ((0 : unitInterval) : ℝ)) + ((0 : unitInterval) : ℝ) * r = 1 by simp,
        one_smul]
    · show e'.symm (u' + tri (r • v1) p) = e'.symm (u' + tri (((1 - ((1 : unitInterval) : ℝ)) +
        ((1 : unitInterval) : ℝ) * r) • v1) p)
      rw [show (1 - ((1 : unitInterval) : ℝ)) + ((1 : unitInterval) : ℝ) * r = r by simp]
  have step4 : relClass (Finsupp.single (tsimp e' u' (r • v1) inT2) 1) c2 =
      relClass (Finsupp.single (tsimp e' u' (r • base) inT3) 1) c3 := by
    let H : C(unitInterval × stdSimplex ℝ (Fin 3), S.carrier) :=
      ⟨fun z => e'.symm (u' + tri (r • P z.1) z.2),
        e'.continuousOn_symm.comp_continuous (continuous_const.add (continuous_tri
          (fun z : unitInterval × stdSimplex ℝ (Fin 3) => r • P z.1)
          ((P.continuous.comp continuous_fst).const_smul r) (fun z => z.2) continuous_snd))
          (fun z => hball (inP z.1 z.2))⟩
    refine class_eq_of_homotopy H (fun s p k hk => ?_) _ _ (fun p => ?_) (fun p => ?_) c2 c3
    · exact avoid _ (fun q => hball (inP s q)) (good_smul (gP s) rpos) p k hk
    · show e'.symm (u' + tri (r • v1) p) = e'.symm (u' + tri (r • P 0) p)
      rw [P.source]
    · show e'.symm (u' + tri (r • base) p) = e'.symm (u' + tri (r • P 1) p)
      rw [P.target]
  rw [step1, step2, step3, step4]
  exact base_mem_local y r rpos inT3 c3

/-! ### Comparison of the two models of singular chains -/

section Chains

variable {X : Type} [TopologicalSpace X]

/-- Barycentric coordinates of a point of the topological simplex. -/
noncomputable def ptInv (n : ℕ) : C(Pt n, stdSimplex ℝ (Fin (n + 1))) where
  toFun p := ⟨fun i => ((p.1 i : NNReal) : ℝ), fun i => (p.1 i).2, by
    have h : (∑ i : Fin (n + 1), (p.1 i : NNReal)) = 1 := p.2
    show ∑ i : Fin (n + 1), ((p.1 i : NNReal) : ℝ) = 1
    rw [← NNReal.coe_sum, h, NNReal.coe_one]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtype_val)

theorem ptInv_simplexMap (n : ℕ) (x : stdSimplex ℝ (Fin (n + 1))) :
    ptInv n (simplexMap n x) = x := by
  exact Subtype.ext (funext fun _ => rfl)

theorem simplexMap_ptInv (n : ℕ) (p : Pt n) : simplexMap n (ptInv n p) = p := by
  exact Subtype.ext (funext fun _ => NNReal.coe_injective rfl)

/-- AN chains of an HA chain. -/
noncomputable def toAN (n : ℕ) : singularChain ℤ X n →ₗ[ℤ] Chain n X :=
  chainMap (TopCat.of X) n

/-- HA chains of an AN chain. -/
noncomputable def toHA (n : ℕ) : Chain n X →ₗ[ℤ] singularChain ℤ X n :=
  show (Simplex n X →₀ ℤ) →ₗ[ℤ] (C(Pt n, X) →₀ ℤ) from
    Finsupp.lmapDomain ℤ ℤ (fun τ => τ.comp (ptInv n))

theorem toAN_single (n : ℕ) (σ : C(Pt n, X)) (a : ℤ) :
    toAN n (single ℤ σ a) = Finsupp.single (σ.comp (simplexMap n)) a :=
  chainMap_single (TopCat.of X) n σ a

theorem toHA_single (n : ℕ) (τ : Simplex n X) (a : ℤ) :
    toHA n (Finsupp.single τ a) = single ℤ (τ.comp (ptInv n)) a :=
  Finsupp.mapDomain_single

theorem toHA_toAN (n : ℕ) (c : singularChain ℤ X n) : toHA n (toAN n c) = c := by
  refine chain_induction ℤ n (P := fun c => toHA n (toAN n c) = c) ?_ ?_ ?_ c
  · simp only [map_zero]
  · intro x y hx hy
    simp only [map_add, hx, hy]
  · intro σ a
    rw [toAN_single, toHA_single]
    congr 1

theorem toAN_toHA (n : ℕ) (c : Chain n X) : toAN n (toHA n c) = c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsingle τ m =>
    rw [toHA_single, toAN_single]
    congr 1

theorem toAN_supp {A : Set X} {n : ℕ} {c : singularChain ℤ X n} (h : c ∈ supp ℤ A n) :
    toAN n c ∈ relChains A n := by
  have le : supp ℤ A n ≤ (relChains A n).comap (toAN n) := by
    refine supp_le_of_single ℤ _ fun σ hσ => ?_
    show toAN n (single ℤ σ 1) ∈ relChains A n
    rw [toAN_single]
    refine Finsupp.single_mem_supported ℤ _ ?_
    rintro _ ⟨q, rfl⟩
    exact hσ ⟨_, rfl⟩
  exact le h

theorem toHA_supp {A : Set X} {n : ℕ} {c : Chain n X} (h : c ∈ relChains A n) :
    toHA n c ∈ supp ℤ A n := by
  have le : relChains A n ≤ (supp ℤ A n).comap (toHA n) := by
    unfold relChains
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨τ, hτ, rfl⟩
    show toHA n (Finsupp.single τ 1) ∈ supp ℤ A n
    rw [toHA_single]
    refine single_mem_supp ℤ ?_ _
    rintro _ ⟨q, rfl⟩
    exact hτ ⟨_, rfl⟩
  exact le h

theorem boundary_toAN (n : ℕ) (c : singularChain ℤ X (n + 1)) :
    boundaryPos n (toAN (n + 1) c) = toAN n (bd ℤ n c) :=
  boundary_chainMap (TopCat.of X) n c

theorem anCyc {A : Set X} {c : singularChain ℤ X 2} (hc : bd ℤ 1 c ∈ supp ℤ A 1) :
    toAN 2 c ∈ relCycles A 2 := by
  show boundaryPos 1 (toAN 2 c) ∈ relChains A 1
  rw [boundary_toAN]
  exact toAN_supp hc

theorem haCyc {A : Set X} {c : singularChain ℤ X 2} (hc : toAN 2 c ∈ relCycles A 2) :
    bd ℤ 1 c ∈ supp ℤ A 1 := by
  have h : boundaryPos 1 (toAN 2 c) ∈ relChains A 1 := hc
  rw [boundary_toAN] at h
  have := toHA_supp h
  rwa [toHA_toAN] at this

theorem cycle_of (A : Set X) (c : singularChain ℤ X 2) (hc : bd ℤ 1 c ∈ supp ℤ A 1) :
    ∃ z : (singularPair ℤ A).cycles 2,
      (singularPair ℤ A).iCycles 2 z = (singularPairProj ℤ A).f 2 c := by
  refine lift_cycle (singularPair ℤ A) 2 _ ?_
  have n2 : (ComplexShape.down ℕ).next 2 = 1 := ChainComplex.next_nat_succ 1
  rw [n2, proj_d]
  exact (proj_eq_zero ℤ A 1 _).2 hc

/-- The HA relative class of a relative cycle. -/
noncomputable def haCls (A : Set X) (c : singularChain ℤ X 2) (hc : bd ℤ 1 c ∈ supp ℤ A 1) :
    (singularPair ℤ A).homology 2 :=
  (singularPair ℤ A).homologyπ 2 (cycle_of A c hc).choose

theorem haCls_surj (A : Set X) (a : (singularPair ℤ A).homology 2) :
    ∃ c : singularChain ℤ X 2, ∃ hc : bd ℤ 1 c ∈ supp ℤ A 1, a = haCls A c hc := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
    (inferInstance : Epi ((singularPair ℤ A).homologyπ 2)) a
  obtain ⟨c, hcz⟩ := proj_surjective ℤ A 2 ((singularPair ℤ A).iCycles 2 z)
  have hd : (singularPair ℤ A).d 2 1 ((singularPair ℤ A).iCycles 2 z) = 0 :=
    ConcreteCategory.congr_hom ((singularPair ℤ A).iCycles_d 2 1) z
  have hc : bd ℤ 1 c ∈ supp ℤ A 1 := by
    refine (proj_eq_zero ℤ A 1 _).1 ?_
    rw [← proj_d, hcz]
    exact hd
  refine ⟨c, hc, ?_⟩
  refine congrArg _ ((ModuleCat.mono_iff_injective ((singularPair ℤ A).iCycles 2)).mp
    inferInstance ?_)
  rw [(cycle_of A c hc).choose_spec, hcz]

theorem haCls_eq_of_an {A : Set X} {c c' : singularChain ℤ X 2} (hc : bd ℤ 1 c ∈ supp ℤ A 1)
    (hc' : bd ℤ 1 c' ∈ supp ℤ A 1)
    (h : relClass (toAN 2 c) (anCyc hc) = relClass (toAN 2 c') (anCyc hc')) :
    haCls A c hc = haCls A c' hc' := by
  have h2 : toAN 2 c - toAN 2 c' ∈ relBoundaries A 2 :=
    (Submodule.Quotient.eq ((relBoundaries A 2).comap (relCycles A 2).subtype)).1 h
  obtain ⟨β, hβ, α, hα, sum⟩ := Submodule.mem_sup.1 h2
  obtain ⟨b, rfl⟩ := hβ
  have hb : boundaryPos 2 b = toAN 2 (bd ℤ 2 (toHA 3 b)) := by
    rw [← boundary_toAN, toAN_toHA]
  have key : c - c' = bd ℤ 2 (toHA 3 b) + toHA 2 α := by
    have := congrArg (toHA 2) sum
    rw [map_add, map_sub, toHA_toAN, toHA_toAN] at this
    rw [← this]
    congr 1
    show toHA 2 (boundaryPos 2 b) = _
    rw [hb, toHA_toAN]
  have hp : (singularPairProj ℤ A).f 2 c - (singularPairProj ℤ A).f 2 c' =
      (singularPair ℤ A).d 3 2 ((singularPairProj ℤ A).f 3 (toHA 3 b)) := by
    rw [proj_d, ← map_sub, key, map_add, (proj_eq_zero ℤ A 2 _).2 (toHA_supp hα), add_zero]
  unfold haCls
  rw [← sub_eq_zero, ← map_sub, homologyπ_eq_zero]
  refine ⟨(singularPairProj ℤ A).f 3 (toHA 3 b), ?_⟩
  rw [map_sub, (cycle_of A c hc).choose_spec, (cycle_of A c' hc').choose_spec]
  exact hp.symm

theorem an_eq_of_haCls {A : Set X} {c c' : singularChain ℤ X 2} (hc : bd ℤ 1 c ∈ supp ℤ A 1)
    (hc' : bd ℤ 1 c' ∈ supp ℤ A 1) (h : haCls A c hc = haCls A c' hc') :
    relClass (toAN 2 c) (anCyc hc) = relClass (toAN 2 c') (anCyc hc') := by
  unfold haCls at h
  rw [← sub_eq_zero, ← map_sub, homologyπ_eq_zero] at h
  obtain ⟨w, hw⟩ := h
  rw [map_sub, (cycle_of A c hc).choose_spec, (cycle_of A c' hc').choose_spec] at hw
  obtain ⟨b, rfl⟩ := proj_surjective ℤ A 3 w
  rw [proj_d, ← map_sub] at hw
  have hs : c - c' - bd ℤ 2 b ∈ supp ℤ A 2 := by
    refine (proj_eq_zero ℤ A 2 _).1 ?_
    rw [map_sub, ← hw, sub_self]
  refine (Submodule.Quotient.eq _).2 ?_
  show toAN 2 c - toAN 2 c' ∈ relBoundaries A 2
  have e : toAN 2 c - toAN 2 c' = boundary 3 (toAN 3 b) + toAN 2 (c - c' - bd ℤ 2 b) := by
    show _ = boundaryPos 2 (toAN 3 b) + _
    rw [boundary_toAN, map_sub, map_sub]
    abel
  rw [e]
  exact Submodule.add_mem_sup ⟨_, rfl⟩ (toAN_supp hs)

theorem haCls_res (A B : Set X) (hAB : Set.MapsTo (ContinuousMap.id X) A B)
    (c : singularChain ℤ X 2) (hc : bd ℤ 1 c ∈ supp ℤ A 1) (hc' : bd ℤ 1 c ∈ supp ℤ B 1) :
    HomologicalComplex.homologyMap (pairMap ℤ A B (ContinuousMap.id X) hAB) 2 (haCls A c hc) =
      haCls B c hc' := by
  set φ := pairMap ℤ A B (ContinuousMap.id X) hAB with hφ
  have nat (z : (singularPair ℤ A).cycles 2) :
      HomologicalComplex.homologyMap φ 2 ((singularPair ℤ A).homologyπ 2 z) =
        (singularPair ℤ B).homologyπ 2 (HomologicalComplex.cyclesMap φ 2 z) :=
    congrArg (fun g : (singularPair ℤ A).cycles 2 ⟶ (singularPair ℤ B).homology 2 => g z)
      (HomologicalComplex.homologyπ_naturality φ 2)
  have iN (z : (singularPair ℤ A).cycles 2) :
      (singularPair ℤ B).iCycles 2 (HomologicalComplex.cyclesMap φ 2 z) =
        φ.f 2 ((singularPair ℤ A).iCycles 2 z) :=
    congrArg (fun g : (singularPair ℤ A).cycles 2 ⟶ (singularPair ℤ B).X 2 => g z)
      (HomologicalComplex.cyclesMap_i φ 2)
  have pm : φ.f 2 ((singularPairProj ℤ A).f 2 c) = (singularPairProj ℤ B).f 2 c := by
    have h := pairMap_proj ℤ A B (ContinuousMap.id X) hAB
    have h2 := congrArg (fun g : (singularFunctor ℤ).obj (TopCat.of X) ⟶ singularPair ℤ B =>
      g.f 2 c) h
    have pid : push ℤ 2 (ContinuousMap.id X) c = c := by
      refine chain_induction ℤ 2 (P := fun c => push ℤ 2 (ContinuousMap.id X) c = c) ?_ ?_ ?_ c
      · simp only [map_zero]
      · intro x y hx hy
        simp only [map_add, hx, hy]
      · intro σ a
        rw [push_single, ContinuousMap.id_comp]
    change φ.f 2 ((singularPairProj ℤ A).f 2 c) =
      (singularPairProj ℤ B).f 2 (push ℤ 2 (ContinuousMap.id X) c) at h2
    rwa [pid] at h2
  unfold haCls
  rw [nat]
  refine congrArg _ ((ModuleCat.mono_iff_injective ((singularPair ℤ B).iCycles 2)).mp
    inferInstance ?_)
  rw [iN, (cycle_of A c hc).choose_spec, (cycle_of B c hc').choose_spec, pm]

end Chains

/-! ### Gluing -/

theorem eucCharts : EucCharts 2 S.carrier := by
  intro x
  set e := chartAt ℂ x with he
  set w : ℂ := e x with hw
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 e.open_target w
    (e.map_source (mem_chart_source ℂ x))
  let iso : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
  let f : PartialHomeomorph (EuclideanSpace ℝ (Fin 2)) S.carrier :=
    (iso.toPartialHomeomorph.trans (PartialHomeomorph.univBall w ρ)).trans e.symm
  have hsrc : f.source = Set.univ := by
    refine Set.eq_univ_of_forall fun z => ?_
    have m : PartialHomeomorph.univBall w ρ (iso z) ∈ ball w ρ := by
      rw [← PartialHomeomorph.univBall_target w hρ]
      exact (PartialHomeomorph.univBall w ρ).map_source (by simp)
    exact ⟨⟨Set.mem_univ _, by simp⟩, hball m⟩
  have emb : IsOpenEmbedding f := f.to_isOpenEmbedding hsrc
  refine ⟨⟨f, emb.continuous⟩, emb, ?_⟩
  show e.symm (PartialHomeomorph.univBall w ρ (iso 0)) = x
  have i0 : iso 0 = 0 := map_zero Complex.orthonormalBasisOneI.repr.symm
  rw [i0, PartialHomeomorph.univBall_apply_zero]
  exact e.left_inv (mem_chart_source ℂ x)

/-- The local section around `x`: an open neighbourhood and a section over it all of whose values
are local orientation classes. -/
theorem local_section (x : S.carrier) :
    ∃ W : Opens S.carrier, x ∈ W ∧ ∃ s : (orientationOpen ℤ 2 S.carrier).obj W,
      ∀ (y : S.carrier) (hy : y ∈ W), ∃ c : singularChain ℤ S.carrier 2,
        ∃ hc : bd ℤ 1 c ∈ supp ℤ ({y}ᶜ : Set S.carrier) 1,
          evP ℤ 2 W y hy s = haCls ({y}ᶜ) c hc ∧
          relClass (toAN 2 c) (anCyc hc) ∈ localOrientationClasses S y := by
  set e := chartAt ℂ x with he
  set w : ℂ := e x with hw
  have hx : x ∈ e.source := mem_chart_source ℂ x
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 e.open_target w (e.map_source hx)
  set R : ℝ := ρ / 2 with hR
  have Rpos : 0 < R := by positivity
  set v : Fin 3 → ℂ := R • base with hv
  set r : ℝ := ρ / 16 with hr
  have rpos : 0 < r := by positivity
  have inB : ∀ p, w + tri v p ∈ ball w ρ := by
    intro p
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    have : ‖tri v p‖ ≤ R * (3 / 2) := by
      refine norm_tri_le _ _ fun i => ?_
      rw [hv, Pi.smul_apply, norm_smul, Real.norm_of_nonneg Rpos.le]
      exact mul_le_mul_of_nonneg_left (norm_base_le i) Rpos.le
    have : R * (3 / 2) < ρ := by
      rw [hR]
      linarith
    linarith
  have inT : ∀ p, w + tri v p ∈ e.target := fun p => hball (inB p)
  have cB : closedBall w r ⊆ ball w ρ := by
    refine closedBall_subset_ball ?_
    rw [hr]
    linarith
  have good_at : ∀ z ∈ closedBall w r, Good (fun i => v i - (z - w)) := by
    intro z hz
    have q : ‖R⁻¹ • (z - w)‖ ≤ 1 / 8 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg Rpos.le, inv_mul_le_iff₀ Rpos]
      have := mem_closedBall_iff_norm.1 hz
      rw [hr] at this
      rw [hR]
      linarith
    have g := good_smul (good_base_sub _ q) Rpos
    have eq : (R • fun i => base i - R⁻¹ • (z - w)) = fun i => v i - (z - w) := by
      funext i
      rw [Pi.smul_apply, smul_sub, smul_inv_smul₀ Rpos.ne', hv, Pi.smul_apply]
    rwa [eq] at g
  set σ : Simplex 2 S.carrier := tsimp e w v inT with hσ
  set c : singularChain ℤ S.carrier 2 := single ℤ (σ.comp (ptInv 2)) 1 with hc
  have toc : toAN 2 c = Finsupp.single σ 1 := by
    rw [hc, toAN_single]
    congr 1
  set K : KSet S.carrier := ⟨e.symm '' closedBall w r,
    (isCompact_closedBall w r).image_of_continuousOn
      (e.continuousOn_symm.mono (cB.trans hball))⟩ with hK
  have anK : Finsupp.single σ (1 : ℤ) ∈ relCycles (K.1ᶜ : Set S.carrier) 2 := by
    refine mem_relCycles_of_boundary σ fun p k hk hmem => ?_
    obtain ⟨z, hz, hzp⟩ := hmem
    have zT : z ∈ e.target := hball (cB hz)
    have eq : z = w + tri v p := by
      have := congrArg e hzp
      rw [e.right_inv zT] at this
      exact this.trans (e.right_inv (inT p))
    refine tri_ne_zero (good_at z hz) p k hk ?_
    rw [tri_sub, eq, add_sub_cancel_left, sub_self]
  have hcK : bd ℤ 1 c ∈ supp ℤ (K.1ᶜ : Set S.carrier) 1 := haCyc (by rw [toc]; exact anK)
  set W : Opens S.carrier := ⟨e.source ∩ e ⁻¹' ball w r,
    e.isOpen_inter_preimage isOpen_ball⟩ with hW
  have WK : (W : Set S.carrier) ⊆ K.1 := by
    intro y hy
    exact ⟨e y, ball_subset_closedBall hy.2, e.left_inv hy.1⟩
  have xW : x ∈ W := ⟨hx, mem_ball_self rpos⟩
  set α : (orientationK ℤ 2 S.carrier).obj K := haCls (K.1ᶜ) c hcK with hα
  obtain ⟨s, hs⟩ := inside_mk (orientationK ℤ 2 S.carrier) W
    (fun K' => ((orientationK ℤ 2 S.carrier).res K K'.1 (K'.2.trans WK)).hom α)
    (fun K' L h => ConcreteCategory.congr_hom
      ((orientationK ℤ 2 S.carrier).res_comp K K'.1 L.1 (K'.2.trans WK) h) α)
  refine ⟨W, xW, s, fun y hy => ?_⟩
  have yK : ({y} : Set S.carrier) ⊆ K.1 := singleton_subset_iff.mpr (WK hy)
  have mono : Set.MapsTo (ContinuousMap.id S.carrier) (K.1ᶜ) ({y}ᶜ) :=
    fun z hz h => hz (yK h)
  have hcy : bd ℤ 1 c ∈ supp ℤ ({y}ᶜ : Set S.carrier) 1 := by
    have le : supp ℤ (K.1ᶜ : Set S.carrier) 1 ≤ supp ℤ ({y}ᶜ : Set S.carrier) 1 :=
      supp_le_of_single ℤ _ fun τ hτ =>
        single_mem_supp ℤ (hτ.trans (compl_subset_compl.mpr yK)) _
    exact le hcK
  refine ⟨c, hcy, ?_, ?_⟩
  · have h1 := hs ⟨{y}, isCompact_singleton⟩ (singleton_subset_iff.mpr hy)
    refine h1.trans ?_
    exact haCls_res (K.1ᶜ) ({y}ᶜ) mono c hcK hcy
  · have anY : Finsupp.single σ (1 : ℤ) ∈ relCycles ({y}ᶜ : Set S.carrier) 2 := by
      rw [← toc]
      exact anCyc hcy
    have goal : relClass (toAN 2 c) (anCyc hcy) = relClass (Finsupp.single σ 1) anY := by
      refine congrArg (Submodule.Quotient.mk (p := (relBoundaries ({y}ᶜ : Set S.carrier) 2).comap
        (relCycles ({y}ᶜ : Set S.carrier) 2).subtype)) (Subtype.ext toc)
    rw [goal]
    set u : ℂ := e y with hu
    have uc : u ∈ closedBall w r := ball_subset_closedBall hy.2
    have pt : ∀ p, u + tri (fun i => v i - (u - w)) p = w + tri v p := by
      intro p
      rw [tri_sub]
      ring
    refine chart_change x y u (fun i => v i - (u - w)) hy.1 rfl (good_at u uc) (ball w ρ)
      (convex_ball w ρ) (cB uc) hball (fun p => ?_) σ (fun p => ?_) anY
    · rw [pt]
      exact inB p
    · show e.symm (w + tri v p) = e.symm (u + tri (fun i => v i - (u - w)) p)
      rw [pt]

theorem proved : ∀ S : NormalizingSurface,
    ∃ c : Homology 2 S.carrier, IsFundamentalClass S c := by
  intro S
  have hX : EucCharts 2 S.carrier := eucCharts
  choose W hxW s hs using fun x : S.carrier => local_section x
  have compat : ∀ a b, ((orientationOpen ℤ 2 S.carrier).res (W a) (W a ⊓ W b) inf_le_left).hom
      (s a) = ((orientationOpen ℤ 2 S.carrier).res (W b) (W a ⊓ W b) inf_le_right).hom (s b) := by
    intro a b
    rw [← sub_eq_zero]
    refine section_zero hX _ _ fun y hy => ?_
    obtain ⟨c, hc, ec, mc⟩ := hs a y hy.1
    obtain ⟨c', hc', ec', mc'⟩ := hs b y hy.2
    rw [map_sub, sub_eq_zero]
    refine (evP_res inf_le_left y hy (s a)).trans (ec.trans ?_)
    refine Eq.trans ?_ ((evP_res inf_le_right y hy (s b)).trans ec').symm
    exact haCls_eq_of_an hc hc' (ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurfaceLocal.Basic.proved S y mc mc')
  have cover : (⨆ x, W x) = ⊤ :=
    top_unique fun x _ => Opens.mem_iSup.mpr ⟨x, hxW x⟩
  obtain ⟨t, ht⟩ := sheaf_glue (orientationOpen ℤ 2 S.carrier) (orientation_sheaf hX) W ⊤ cover
    (fun _ => le_top) s compat
  set G := orientationK ℤ 2 S.carrier with hG
  set U : KSet S.carrier := ⟨Set.univ, isCompact_univ⟩ with hU
  have US : U.1 ⊆ ((⊤ : Opens S.carrier) : Set S.carrier) := fun _ _ => trivial
  obtain ⟨c0, h0, e0⟩ := haCls_surj (U.1ᶜ : Set S.carrier) ((insideπ G ⊤ U US).hom t)
  have h0' : bd ℤ 1 c0 ∈ supp ℤ (∅ : Set S.carrier) 1 := by
    have le : supp ℤ (U.1ᶜ : Set S.carrier) 1 ≤ supp ℤ (∅ : Set S.carrier) 1 :=
      supp_le_of_single ℤ _ fun τ hτ =>
        single_mem_supp ℤ (hτ.trans (fun z hz => (hz (Set.mem_univ z)).elim)) _
    exact le h0
  refine ⟨relClass (toAN 2 c0) (anCyc h0'), fun y => ?_⟩
  have yU : ({y} : Set S.carrier) ⊆ U.1 := Set.subset_univ _
  have mono : Set.MapsTo (ContinuousMap.id S.carrier) (U.1ᶜ) ({y}ᶜ) :=
    fun z hz h => hz (yU h)
  have h0y : bd ℤ 1 c0 ∈ supp ℤ ({y}ᶜ : Set S.carrier) 1 := by
    have le : supp ℤ (∅ : Set S.carrier) 1 ≤ supp ℤ ({y}ᶜ : Set S.carrier) 1 :=
      supp_le_of_single ℤ _ fun τ hτ =>
        single_mem_supp ℤ (hτ.trans (Set.empty_subset _)) _
    exact le h0'
  obtain ⟨c, hc, ec, mc⟩ := hs y y (hxW y)
  have value : haCls ({y}ᶜ) c0 h0y = haCls ({y}ᶜ) c hc := by
    have v1 : evP ℤ 2 ⊤ y trivial t = haCls ({y}ᶜ) c0 h0y := by
      have r := ConcreteCategory.congr_hom (insideπ_res G ⊤ U ⟨{y}, isCompact_singleton⟩ US yU) t
      refine r.symm.trans ?_
      change (G.res U ⟨{y}, isCompact_singleton⟩ yU).hom ((insideπ G ⊤ U US).hom t) = _
      rw [e0]
      exact haCls_res (U.1ᶜ) ({y}ᶜ) mono c0 h0 h0y
    have v2 : evP ℤ 2 ⊤ y trivial t = haCls ({y}ᶜ) c hc := by
      have r := evP_res (R := ℤ) (n := 2) (le_top : W y ≤ ⊤) y (hxW y) t
      refine r.symm.trans ?_
      exact (congrArg (evP ℤ 2 (W y) y (hxW y)) (ht y)).trans ec
    exact v1.symm.trans v2
  have an := an_eq_of_haCls h0y hc value
  have abs : absToRel ({y}ᶜ : Set S.carrier) 2 (relClass (toAN 2 c0) (anCyc h0')) =
      relClass (toAN 2 c0) (anCyc h0y) :=
    absToRel_class _ _ _ _
  rw [abs, an]
  exact mc

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurfaceExist.Basic

end
