import ImplicitAtlas.Impl.Full.MC.SmaleTransversality.Perturb

/-!
# The perturbed flow: agreement outside the band, transport of unstable leaves, and
submersivity of the holonomy change in the parameter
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
  [T2Space X] {M : GW.ClosedSymplectic E X}

namespace Band

variable (D : Band M)

theorem mdiff_proj (w : X) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) D.proj w :=
  (D.smooth_proj w).mdifferentiableAt (by exact_mod_cast le_top)

theorem proj_deriv (w : X) (u : E) :
    (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) D.proj w u) =
      (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.φ.act (D.c' - D.f w)) w u) -
        (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f w u) • (show E from D.unit (D.proj w)) := by
  set r : X → ℝ := fun w => D.c' - D.f w with hr
  have hfd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f w :=
    (D.hf w).mdifferentiableAt (by exact_mod_cast le_top)
  have hrd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) r w :=
    mdifferentiableAt_const.sub hfd
  have hdr : (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) r w u) =
      -(show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f w u) := by
    have h := (hasMFDerivAt_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℝ)) D.c' w).sub hfd.hasMFDerivAt
    have e' := DFunLike.congr_fun h.mfderiv u
    refine e'.trans ?_
    change (0 : ℝ) - (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f w u) = _
    rw [zero_sub]
  have hpair : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (fun w => (r w, w)) w :=
    hrd.prod_mk mdifferentiableAt_id
  have hjoint : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E)
      (fun z : ℝ × X => D.φ.act z.1 z.2) (r w, w) :=
    (D.φ.smooth _).mdifferentiableAt (by exact_mod_cast le_top)
  have h := mfderiv_comp (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (f := fun w => (r w, w)) w hjoint hpair
  have h' := DFunLike.congr_fun h u
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) D.proj w u : E) =
    (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) (fun z : ℝ × X => D.φ.act z.1 z.2) (r w, w)
      (mfderiv 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (fun w => (r w, w)) w u) : E) at h'
  have h2 : (mfderiv 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (fun w => (r w, w)) w u : ℝ × E) =
      (-(show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f w u), u) := by
    refine (DFunLike.congr_fun (hrd.mfderiv_prod mdifferentiableAt_id) u).trans ?_
    rw [mfderiv_id]
    exact Prod.ext hdr rfl
  rw [h', h2]
  have h3 := D.φ.mfderiv_joint (r w, w) (-(show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f w u)) u
  refine h3.trans ?_
  have key : ∀ (a : ℝ) (x y : E), (-a) • x + y = y - a • x := fun a x y => by
    rw [neg_smul, neg_add_eq_sub]
  exact key _ _ _

/-- The kernel of the derivative of the projection is spanned by the unit field. -/
theorem proj_ker (w : X) (u : E) (hu : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) D.proj w u : E) = 0) :
    u = (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f w u) • (show E from D.unit w) := by
  set r := D.c' - D.f w with hr
  set κ : ℝ := (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f w u) with hκ
  have h := D.proj_deriv w u
  rw [hu] at h
  have h1 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.φ.act r) w u : E) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.φ.act r) w (κ • (show E from D.unit w)) : E) := by
    have h2 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.φ.act r) w (κ • (show E from D.unit w)) : E) =
        κ • (show E from D.unit (D.proj w)) := by
      have h3 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.φ.act r) w (κ • (show E from D.unit w)) : E) =
          κ • (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.φ.act r) w (D.unit w) : E) := _root_.map_smul _ _ _
      rw [h3]
      exact congrArg (fun z : E => κ • z) (D.φ.push r w)
    rw [h2]
    exact sub_eq_zero.mp h.symm
  have h4 := congrArg (fun z : E =>
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.φ.act (-r)) (D.φ.act r w) z : E)) h1
  exact (D.φ.inv_deriv r w u).symm.trans (h4.trans (D.φ.inv_deriv r w _))

theorem window_crit : ∀ q ∈ criticalLocus E D.f,
    D.f q ∉ Icc (D.c + D.ε / 2) (D.c + 7 * D.ε / 2) := by
  intro q hq h
  have := D.hε
  rcases D.gap q hq with h' | h' <;> linarith [h.1, h.2]

/-- The perturbed flow associated with a parameter. -/
theorem perturbed (t : D.P) : ∃ (J' : CompatibleJ M) (F' : GradientFlow J' D.f),
    (∀ (y : X) (t0 : ℝ), (∀ s ∈ uIcc 0 t0, D.F.act s y ∈ D.U) →
      ∀ᶠ z in 𝓝 y, F'.act t0 z = D.F.act t0 z) ∧
    (∀ (y : X) (t0 : ℝ), (∀ s ∈ uIcc 0 t0, F'.act s y ∈ D.U) →
      ∀ᶠ z in 𝓝 y, D.F.act t0 z = F'.act t0 z) ∧
    (∀ y ∈ D.U, ∀ v : TangentSpace 𝓘(ℝ, E) y,
      (J'.val.ac.endo y v : E) = D.J.val.ac.endo y v) ∧
    (∀ x, D.f x = D.c + 3 * D.ε → ∀ p ∈ criticalLocus E D.f,
      (x ∈ unstable D.F p ↔ D.Ψ t x ∈ unstable F' p) ∧
      (x ∈ unstable D.F p → ∀ v : E,
        (show TangentSpace 𝓘(ℝ, E) x from v) ∈ decSub M D.J D.f D.F atBot x →
        (show TangentSpace 𝓘(ℝ, E) (D.Ψ t x) from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.Ψ t) x v) ∈
          decSub M J' D.f F' atBot (D.Ψ t x))) := by
  have hε := D.hε
  have hdY : ∀ y, (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f y (D.Y t y)) = (0 : ℝ) := by
    intro y
    unfold Y
    rw [_root_.map_smul]
    change gsq M D.J D.f y * (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f y (D.Yl t y)) = 0
    rw [D.df_Yl, mul_zero]
  obtain ⟨J', hgrad, hJ⟩ := exists_shear M D.J D.f D.hf (D.Y t) (D.smooth_Y t) hdY D.U
    D.isOpen_U D.crit_U (fun y hy => D.Y_U t hy)
  obtain ⟨F'⟩ := exists_gradientFlow M J' D.f D.hf
  have hgU : ∀ y ∈ D.U, (show E from MC.gradient D.J D.f y) = (MC.gradient J' D.f y : E) := by
    intro y hy
    rw [hgrad y]
    have h : (show E from D.Y t y) = 0 := D.Y_U t hy
    change _ = (show E from MC.gradient D.J D.f y) + (show E from D.Y t y)
    rw [h, add_zero]
  have agree : ∀ (y : X) (t0 : ℝ), (∀ s ∈ uIcc 0 t0, D.F.act s y ∈ D.U) →
      ∀ᶠ z in 𝓝 y, F'.act t0 z = D.F.act t0 z := fun y t0 h =>
    (gflow M D.J D.f D.F).eq_near (gflow M J' D.f F') (contMDiff_gradient M J' D.f D.hf)
      D.isOpen_U hgU y t0 h
  have agree' : ∀ (y : X) (t0 : ℝ), (∀ s ∈ uIcc 0 t0, F'.act s y ∈ D.U) →
      ∀ᶠ z in 𝓝 y, D.F.act t0 z = F'.act t0 z := fun y t0 h =>
    (gflow M J' D.f F').eq_near (gflow M D.J D.f D.F) (contMDiff_gradient M D.J D.f D.hf)
      D.isOpen_U (fun y hy => (hgU y hy).symm) y t0 h
  have hJU : ∀ y ∈ D.U, ∀ v : TangentSpace 𝓘(ℝ, E) y,
      (J'.val.ac.endo y v : E) = D.J.val.ac.endo y v :=
    fun y hy v => hJ y (D.Y_U t hy) v
  refine ⟨J', F', agree, agree', hJU, fun x hx p hp => ?_⟩
  have hgsq' : ∀ y, gsq M J' D.f y = gsq M D.J D.f y := by
    intro y
    unfold gsq
    have e : MC.gradient J' D.f y = MC.gradient D.J D.f y + D.Y t y := hgrad y
    rw [e, map_add]
    exact (congrArg₂ (fun a b : ℝ => a + b) rfl (hdY y)).trans (add_zero _)
  have hxw : D.f x ∈ Icc (D.c + D.ε / 2) (D.c + 7 * D.ε / 2) := by
    rw [hx]; constructor <;> linarith
  have hΨx : D.f (D.Ψ t x) = D.c + 3 * D.ε := by rw [D.f_Ψ t hxw, hx]
  obtain ⟨T, hT0, hT⟩ := exists_crossing M J' D.f D.hf F' _ _ D.window_crit (D.Ψ t x) (D.c + D.ε)
    (by linarith) ⟨by rw [hΨx]; linarith, by rw [hΨx]; linarith⟩
  obtain ⟨S, hS0, hS⟩ := exists_crossing M D.J D.f D.hf D.F _ _ D.window_crit x (D.c + D.ε)
    (by linarith) ⟨by rw [hx]; linarith, by rw [hx]; linarith⟩
  set h : X → X := fun z => F'.act T (D.Ψ t z) with hh
  have hΨs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (D.Ψ t) :=
    D.smooth_Ψ.comp ((contMDiff_const (c := t)).prod_mk contMDiff_id)
  have hhs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ h := ((gflow M J' D.f F').smooth_act T).comp hΨs
  have hSs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (D.F.act S) := (gflow M D.J D.f D.F).smooth_act S
  have hnear : ∀ᶠ z in 𝓝 x, D.f z ∈ Ioo (D.c + 11 * D.ε / 4) (D.c + 13 * D.ε / 4) ∧
      D.f (h z) ∈ Ioo (D.c + 3 * D.ε / 4) (D.c + 5 * D.ε / 4) ∧
      D.f (D.F.act S z) ∈ Ioo (D.c + 3 * D.ε / 4) (D.c + 5 * D.ε / 4) := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
    · exact D.hf.continuous.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (by rw [hx]; constructor <;> linarith))
    · have hc : Continuous fun z => D.f (h z) := D.hf.continuous.comp hhs.continuous
      refine hc.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ?_)
      rw [hh]
      simp only [hT]
      constructor <;> linarith
    · have hc : Continuous fun z => D.f (D.F.act S z) := D.hf.continuous.comp hSs.continuous
      refine hc.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ?_)
      rw [hS]
      constructor <;> linarith
  -- both flows cross the band along the normalised flow
  have hFz : ∀ z, D.f z ∈ Ioo (D.c + 11 * D.ε / 4) (D.c + 13 * D.ε / 4) →
      D.f (D.F.act S z) ∈ Ioo (D.c + 3 * D.ε / 4) (D.c + 5 * D.ε / 4) →
      D.F.act S z = D.φ.act (D.f (D.F.act S z) - D.f z) z := by
    intro z hz hz'
    refine (gflow M D.J D.f D.F).reparam D.φ D.smooth_unit D.hf D.isOpen_window
      (gsq M D.J D.f) (fun y hy => D.gradient_unit hy) (fun y hy => ?_) z S fun s hs => ?_
    · rw [D.df_unit]
      exact rho_one _ _ hε ⟨hy.1.le, hy.2.le⟩
    rw [uIcc_of_ge hS0] at hs
    have hm := monotone_flow M D.J D.f D.hf D.F z
    have h1 := hm hs.1
    have h2 := hm hs.2
    simp only [D.F.initial] at h1 h2
    refine ⟨?_, ?_⟩
    · show D.c + D.ε / 2 < D.f (D.F.act s z)
      linarith [hz'.1]
    · show D.f (D.F.act s z) < D.c + 7 * D.ε / 2
      linarith [hz.2]
  have hhz : ∀ z, D.f z ∈ Ioo (D.c + 11 * D.ε / 4) (D.c + 13 * D.ε / 4) →
      D.f (h z) ∈ Ioo (D.c + 3 * D.ε / 4) (D.c + 5 * D.ε / 4) →
      h z = D.φ.act (D.f (h z) - D.f z) z := by
    intro z hz hz'
    have hzw : D.f z ∈ Icc (D.c + D.ε / 2) (D.c + 7 * D.ε / 2) :=
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hΨz : D.f (D.Ψ t z) = D.f z := D.f_Ψ t hzw
    have h1 : h z = (D.φ' t).act (D.f (h z) - D.f (D.Ψ t z)) (D.Ψ t z) := by
      refine (gflow M J' D.f F').reparam (D.φ' t) (D.smooth_unit' t) D.hf D.isOpen_window
        (gsq M D.J D.f) (fun y hy => ?_) (fun y hy => D.df_unit' t hy) (D.Ψ t z) T
        fun s hs => ?_
      · have e : (MC.gradient J' D.f y : E) =
            (show E from MC.gradient D.J D.f y) + (show E from D.Y t y) := hgrad y
        show (MC.gradient J' D.f y : E) = gsq M D.J D.f y •
          ((show E from D.unit y) + (show E from D.Yl t y))
        rw [e, D.gradient_unit hy, smul_add]
        rfl
      rw [uIcc_of_ge hT0] at hs
      have hm := monotone_flow M J' D.f D.hf F' (D.Ψ t z)
      have h1 := hm hs.1
      have h2 := hm hs.2
      simp only [F'.initial] at h1 h2
      have h3 : D.f (F'.act T (D.Ψ t z)) = D.f (h z) := rfl
      exact ⟨by rw [h3] at h1; show D.c + D.ε / 2 < D.f (F'.act s (D.Ψ t z)); linarith [hz'.1],
        by rw [hΨz] at h2; show D.f (F'.act s (D.Ψ t z)) < D.c + 7 * D.ε / 2; linarith [hz.2]⟩
    rw [hΨz] at h1
    set a := D.f (h z) - (D.c + D.ε) with ha
    have hsplit : D.f (h z) - D.f z = a + (D.c + D.ε - D.f z) := by rw [ha]; ring
    have h2 : (D.φ' t).act (D.f (h z) - D.f z) (D.Ψ t z) =
        (D.φ' t).act a (D.φ.act (D.c + D.ε - D.f z) z) := by
      rw [hsplit, (D.φ' t).compose, D.descend t ⟨by linarith [hz.1], by linarith [hz.2]⟩]
    set e := D.φ.act (D.c + D.ε - D.f z) z with he
    have hfe : D.f e = D.c + D.ε := by
      have h := D.f_shift hzw (r := D.c + D.ε - D.f z)
        (by rw [add_sub_cancel]; constructor <;> linarith)
      rwa [add_sub_cancel] at h
    have h3 : (D.φ' t).act a e = D.φ.act a e := by
      refine D.φ.eq_of_mem (D.φ' t) (D.smooth_unit' t)
        (O := D.f ⁻¹' Iio (D.c + 5 * D.ε / 4)) (isOpen_Iio.preimage D.hf.continuous)
        (fun y hy => ?_) e a fun s hs => ?_
      · have h0 : (show E from D.Yl t y) = 0 := D.Yl_U t (Or.inl hy)
        show (show E from D.unit y) = (show E from D.unit y) + (show E from D.Yl t y)
        rw [h0, add_zero]
      have hsb : |s| < D.ε / 4 := by
        have h1 : |s| ≤ |a| := by
          have h := abs_sub_left_of_mem_uIcc hs
          simpa using h
        have h2 : |a| < D.ε / 4 := by
          rw [abs_lt, ha]
          exact ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
        exact h1.trans_lt h2
      rw [abs_lt] at hsb
      have h := D.f_shift (x := e) (r := s) (by rw [hfe]; constructor <;> linarith)
        (by rw [hfe]; constructor <;> linarith [hsb.1, hsb.2])
      show D.f (D.φ.act s e) < D.c + 5 * D.ε / 4
      rw [h, hfe]
      linarith [hsb.2]
    calc h z = (D.φ' t).act (D.f (h z) - D.f z) (D.Ψ t z) := h1
      _ = D.φ.act a e := h2.trans h3
      _ = D.φ.act (D.f (h z) - D.f z) z := by rw [he, ← D.φ.compose, ← hsplit]
  have hproj : ∀ (z y : X), y = D.φ.act (D.f y - D.f z) z → D.proj y = D.proj z := by
    intro z y hy
    have h1 : D.proj y = D.φ.act (D.c' - D.f y) (D.φ.act (D.f y - D.f z) z) :=
      congrArg (D.φ.act (D.c' - D.f y)) hy
    rw [h1, ← D.φ.compose, sub_add_sub_cancel]
    rfl
  have hx0 : D.f x ∈ Ioo (D.c + 11 * D.ε / 4) (D.c + 13 * D.ε / 4) := by
    rw [hx]; constructor <;> linarith
  have hhx : D.f (h x) = D.c + D.ε := hT
  have hhxS : h x = D.F.act S x := by
    rw [hhz x hx0 (by rw [hhx]; constructor <;> linarith),
      hFz x hx0 (by rw [hS]; constructor <;> linarith), hhx, hS]
  set Olow : Set X := D.f ⁻¹' Iio (D.c + 5 * D.ε / 4) with hOlow
  have hOU : Olow ⊆ D.U := fun y hy => Or.inl hy
  have hlow : ∀ s ≤ (0 : ℝ), D.F.act s (h x) ∈ Olow := by
    intro s hs
    have hm := monotone_flow M D.J D.f D.hf D.F (h x) hs
    simp only [D.F.initial] at hm
    show D.f (D.F.act s (h x)) < D.c + 5 * D.ε / 4
    linarith
  have hlow' : ∀ τ ≤ (0 : ℝ), ∀ᶠ z in 𝓝 (h x), F'.act τ z = D.F.act τ z := by
    intro τ hτ
    refine agree (h x) τ fun s hs => hOU (hlow s ?_)
    rw [uIcc_of_ge hτ] at hs
    exact hs.2
  have horbit : ∀ τ ≤ T, F'.act τ (D.Ψ t x) = D.F.act (τ + (S - T)) x := by
    intro τ hτ
    have h1 : F'.act τ (D.Ψ t x) = F'.act (τ - T) (h x) := by
      rw [hh]
      show _ = F'.act (τ - T) (F'.act T (D.Ψ t x))
      rw [← F'.compose, sub_add_cancel]
    rw [h1, (hlow' (τ - T) (by linarith)).self_of_nhds, hhxS, ← D.F.compose]
    congr 1
    ring
  have hmem : x ∈ unstable D.F p ↔ D.Ψ t x ∈ unstable F' p := by
    have he : (fun τ => F'.act τ (D.Ψ t x)) =ᶠ[atBot] fun τ => D.F.act (τ + (S - T)) x := by
      filter_upwards [eventually_le_atBot T] with τ hτ
      exact horbit τ hτ
    show Tendsto (fun τ => D.F.act τ x) atBot (𝓝 p) ↔
      Tendsto (fun τ => F'.act τ (D.Ψ t x)) atBot (𝓝 p)
    rw [tendsto_congr' he]
    constructor
    · intro hl
      exact hl.comp (tendsto_atBot_add_const_right atBot (S - T) tendsto_id)
    · intro hl
      have h2 := hl.comp (tendsto_atBot_add_const_right atBot (-(S - T)) tendsto_id)
      refine h2.congr fun τ => ?_
      show D.F.act (τ + -(S - T) + (S - T)) x = D.F.act τ x
      rw [neg_add_cancel_right]
  refine ⟨hmem, fun hxu v hv => ?_⟩
  -- the derivative of `h` differs from that of `F.act S` by a multiple of the gradient
  have hpx : D.proj ∘ h =ᶠ[𝓝 x] D.proj := by
    filter_upwards [hnear] with z hz
    exact hproj z (h z) (hhz z hz.1 hz.2.1)
  have hpS : D.proj ∘ D.F.act S =ᶠ[𝓝 x] D.proj := by
    filter_upwards [hnear] with z hz
    exact hproj z (D.F.act S z) (hFz z hz.1 hz.2.2)
  have hhd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) h x :=
    (hhs x).mdifferentiableAt (by exact_mod_cast le_top)
  have hSd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (D.F.act S) x :=
    (hSs x).mdifferentiableAt (by exact_mod_cast le_top)
  set dh : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) h x v with hdh
  set dS : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.F.act S) x v with hdS
  have h1 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) D.proj (h x) dh : E) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) D.proj x v := by
    have h2 := mfderiv_comp x (D.mdiff_proj (h x)) hhd
    rw [hpx.mfderiv_eq] at h2
    exact (DFunLike.congr_fun h2 v).symm
  have h1' : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) D.proj (h x) dS : E) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) D.proj x v := by
    have h2 := mfderiv_comp x (D.mdiff_proj (D.F.act S x)) hSd
    rw [hpS.mfderiv_eq] at h2
    have h3 := DFunLike.congr_fun h2 v
    have key : ∀ y : X, y = D.F.act S x → ∀ w : E,
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) D.proj y w : E) =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) D.proj (D.F.act S x) w := by
      rintro y rfl w
      rfl
    exact (key _ hhxS _).trans h3.symm
  have hker : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) D.proj (h x) (dh - dS) : E) = 0 := by
    have h2 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) D.proj (h x) (dh - dS) : E) =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) D.proj (h x) dh : E) -
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) D.proj (h x) dS : E) := map_sub _ _ _
    rw [h2, h1, h1', sub_self]
  have hsplit := D.proj_ker (h x) (dh - dS) hker
  have hhu : Tendsto (fun τ => D.F.act τ (h x)) atBot (𝓝 p) := by
    have h2 := Tendsto.comp hxu (tendsto_atBot_add_const_right atBot S tendsto_id)
    refine h2.congr fun τ => ?_
    show D.F.act (τ + S) x = D.F.act τ (h x)
    rw [hhxS, ← D.F.compose]
  have hunit : (show TangentSpace 𝓘(ℝ, E) (h x) from D.unit (h x)) ∈
      decSub M D.J D.f D.F atBot (h x) :=
    Submodule.smul_mem _ _ (gradient_decaying M D.J D.f D.F D.hf hp hhu)
  have hdSm : (show TangentSpace 𝓘(ℝ, E) (h x) from dS) ∈
      decSub M D.J D.f D.F atBot (h x) := by
    have h2 := decaying_push M D.J D.f D.F S
      (tendsto_atBot_add_const_right atBot S tendsto_id) x v hv
    have key : ∀ y : X, y = D.F.act S x → ∀ w : E,
        (show TangentSpace 𝓘(ℝ, E) (D.F.act S x) from w) ∈ decaying D.F atBot (D.F.act S x) →
        (show TangentSpace 𝓘(ℝ, E) y from w) ∈ decaying D.F atBot y := by
      rintro y rfl w hw
      exact hw
    exact key _ hhxS _ h2
  have hdhm : (show TangentSpace 𝓘(ℝ, E) (h x) from dh) ∈ decSub M D.J D.f D.F atBot (h x) := by
    have e : dh = dS + (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f (h x) (dh - dS)) •
        (show E from D.unit (h x)) := by
      rw [← hsplit, add_sub_cancel]
    have h2 := Submodule.add_mem _ hdSm (Submodule.smul_mem _
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f (h x) (dh - dS)) hunit)
    exact Eq.mp (congrArg (fun w : E => (show TangentSpace 𝓘(ℝ, E) (h x) from w) ∈
      decSub M D.J D.f D.F atBot (h x)) e.symm) h2
  have hdec : decaying F' atBot (h x) = decaying D.F atBot (h x) := by
    refine decaying_congr M D.J D.f D.F J' F' atBot (h x) ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with τ hτ
    exact ⟨hlow' τ hτ, fun w => hJU _ (hOU (hlow τ hτ)) w⟩
  have hdh' : (show TangentSpace 𝓘(ℝ, E) (h x) from dh) ∈ decaying F' atBot (h x) := by
    rw [hdec]; exact hdhm
  have h2 := decaying_push M J' D.f F' (-T)
    (tendsto_atBot_add_const_right atBot (-T) tendsto_id) (h x) dh hdh'
  -- return to the point `Ψ t x`
  set dΨ : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.Ψ t) x v with hdΨ
  have hchain : dh = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F'.act T) (D.Ψ t x) dΨ : E) := by
    have h3 := mfderiv_comp x ((gflow M J' D.f F').mdiff_act T (D.Ψ t x))
      ((hΨs x).mdifferentiableAt (by exact_mod_cast le_top))
    exact DFunLike.congr_fun h3 v
  have hinv : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F'.act (-T)) (h x) dh : E) = dΨ := by
    rw [hchain]
    exact (gflow M J' D.f F').inv_deriv T (D.Ψ t x) dΨ
  have hback : F'.act (-T) (h x) = D.Ψ t x := (gflow M J' D.f F').neg_act T (D.Ψ t x)
  have key : ∀ (y z : X) (a b : E), y = z → a = b →
      (show TangentSpace 𝓘(ℝ, E) y from a) ∈ decaying F' atBot y →
      (show TangentSpace 𝓘(ℝ, E) z from b) ∈ decaying F' atBot z := by
    rintro y z a b rfl rfl h
    exact h
  exact key _ _ _ _ hback hinv h2

/-! ### Submersivity in the parameter -/

theorem contMDiff_Θ_left (w : X) :
    ContMDiff 𝓘(ℝ, D.P) 𝓘(ℝ, E) ∞ (fun t => D.Θ t w) :=
  D.smooth_Θ.comp (contMDiff_id.prod_mk (contMDiff_const (c := w)))

theorem mdiff_Θ_left (w : X) (t : D.P) :
    MDifferentiableAt 𝓘(ℝ, D.P) 𝓘(ℝ, E) (fun t => D.Θ t w) t :=
  (D.contMDiff_Θ_left w t).mdifferentiableAt (by exact_mod_cast le_top)

theorem deriv_Θ_zero (w : X) (τ : D.P) :
    (mfderiv 𝓘(ℝ, D.P) 𝓘(ℝ, E) (fun t => D.Θ t w) 0 τ : E) =
      ∑ i, τ i • (show E from D.Z i w) := by
  have hline : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, D.P) (fun s : ℝ => s • τ) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight τ) := by
    have h : HasDerivAt (fun s : ℝ => s • τ) τ 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const τ
    exact h.hasFDerivAt.hasMFDerivAt
  have h1 := compFlow_line D.θ (List.finRange D.m) τ w
  have hz : (fun s : ℝ => s • τ) 0 = 0 := zero_smul ℝ τ
  have h2 := (D.mdiff_Θ_left w ((fun s : ℝ => s • τ) 0)).hasMFDerivAt.comp (0 : ℝ) hline
  have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h2 h1) (1 : ℝ)
  have key : ∀ t : D.P, t = 0 →
      (mfderiv 𝓘(ℝ, D.P) 𝓘(ℝ, E) (fun t => D.Θ t w) t τ : E) =
        mfderiv 𝓘(ℝ, D.P) 𝓘(ℝ, E) (fun t => D.Θ t w) 0 τ := by
    rintro t rfl
    rfl
  refine (key _ hz).symm.trans ?_
  change (mfderiv 𝓘(ℝ, D.P) 𝓘(ℝ, E) (fun t => D.Θ t w) ((fun s : ℝ => s • τ) 0)
      ((1 : ℝ) • τ) : E) = (1 : ℝ) • (((List.finRange D.m).map
        fun i => τ i • (show E from D.Z i w)).sum) at h3
  rw [one_smul, one_smul] at h3
  rw [h3, Fin.sum_univ_def]

/-- The level preserving family is submersive along the levels near `t = 0`. -/
theorem submersive_Θ : ∀ᶠ t in 𝓝 (0 : D.P), ∀ w ∈ D.f ⁻¹' {D.c'}, ∀ v : E,
    (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f (D.Θ t w) v) = (0 : ℝ) →
    ∃ τ : D.P, (mfderiv 𝓘(ℝ, D.P) 𝓘(ℝ, E) (fun t => D.Θ t w) t τ : E) = v := by
  have hε := D.hε
  have hK : IsCompact (D.f ⁻¹' {D.c'}) := (isClosed_singleton.preimage D.hf.continuous).isCompact
  refine hK.eventually_forall_of_forall_eventually fun w0 hw0 => ?_
  have hw0' : D.f w0 = D.c' := hw0
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : X → Type _) w0 with he
  have hbase : w0 ∈ e.baseSet := mem_baseSet_trivializationAt E _ _
  set G : D.P × X → X := fun p => D.Θ p.1 p.2 with hG
  have hGs : ContMDiff (𝓘(ℝ, D.P).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ G := D.smooth_Θ
  have hG0 : G (0, w0) = w0 := D.Θ_zero w0
  set A1 := inTangentCoordinates 𝓘(ℝ, D.P) 𝓘(ℝ, E) (fun p : D.P × X => p.1)
    (fun p => G p) (fun p => mfderiv 𝓘(ℝ, D.P) 𝓘(ℝ, E) (fun t => D.Θ t p.2) p.1)
    ((0 : D.P), w0) with hA1
  have hA1c : ContinuousAt A1 ((0 : D.P), w0) := by
    have hu : ContMDiffAt ((𝓘(ℝ, D.P).prod 𝓘(ℝ, E)).prod 𝓘(ℝ, D.P)) 𝓘(ℝ, E) ∞
        (Function.uncurry fun (p : D.P × X) (t : D.P) => D.Θ t p.2)
        (((0 : D.P), w0), (0 : D.P)) :=
      (D.smooth_Θ.comp (contMDiff_snd.prod_mk (contMDiff_snd.comp contMDiff_fst))) _
    have h := ContMDiffAt.mfderiv (I := 𝓘(ℝ, D.P)) (I' := 𝓘(ℝ, E))
      (J := 𝓘(ℝ, D.P).prod 𝓘(ℝ, E)) (m := ∞) (n := ∞) (x₀ := ((0 : D.P), w0))
      (fun (p : D.P × X) (t : D.P) => D.Θ t p.2) (fun p => p.1) hu
      contMDiffAt_fst (le_of_eq rfl)
    exact h.continuousAt
  set A2 : D.P × X → E := fun p => (e ⟨G p, D.unit (G p)⟩).2 with hA2
  have hA2c : ContinuousAt A2 ((0 : D.P), w0) := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun y => (e ⟨y, D.unit y⟩).2) w0 :=
      (Bundle.contMDiffAt_section (IB := 𝓘(ℝ, E)) (F := E)
        (E := (TangentSpace 𝓘(ℝ, E) : X → Type _)) D.unit w0).mp (D.smooth_unit w0)
    have h2 : ContinuousAt (fun y => (e ⟨y, D.unit y⟩).2) (G (0, w0)) := by
      rw [hG0]; exact h1.continuousAt
    exact h2.comp hGs.continuous.continuousAt
  set A : D.P × X → (D.P × ℝ) →L[ℝ] E := fun p =>
    (A1 p).comp (ContinuousLinearMap.fst ℝ D.P ℝ) +
      (ContinuousLinearMap.snd ℝ D.P ℝ).smulRight (A2 p) with hA
  have hAc : ContinuousAt A ((0 : D.P), w0) := by
    refine ContinuousAt.add ?_ ?_
    · exact ((ContinuousLinearMap.compL ℝ (D.P × ℝ) D.P E).flip
        (ContinuousLinearMap.fst ℝ D.P ℝ)).continuous.continuousAt.comp hA1c
    · exact ((ContinuousLinearMap.smulRightL ℝ (D.P × ℝ) E)
        (ContinuousLinearMap.snd ℝ D.P ℝ)).continuous.continuousAt.comp hA2c
  have hbaseG : ∀ᶠ p in 𝓝 ((0 : D.P), w0), G p ∈ e.baseSet :=
    hGs.continuous.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds (by rw [hG0]; exact hbase))
  -- coordinates of the two columns
  have hA1v : ∀ p : D.P × X, G p ∈ e.baseSet → ∀ τ : D.P,
      A1 p τ = e.continuousLinearMapAt ℝ (G p)
        (mfderiv 𝓘(ℝ, D.P) 𝓘(ℝ, E) (fun t => D.Θ t p.2) p.1 τ) := by
    intro p hp τ
    have key : ∀ b : X, b = w0 →
        (trivializationAt E (TangentSpace 𝓘(ℝ, E) : X → Type _) b).continuousLinearMapAt ℝ (G p) =
          e.continuousLinearMapAt ℝ (G p) := by
      rintro b rfl
      rfl
    have hs : ((trivializationAt D.P (TangentSpace 𝓘(ℝ, D.P) : D.P → Type _) (0 : D.P)).symmL ℝ p.1
        τ) = τ := by
      rw [TangentBundle.symmL_model_space]
      rfl
    rw [hA1]
    unfold inTangentCoordinates ContinuousLinearMap.inCoordinates
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change (trivializationAt E (TangentSpace 𝓘(ℝ, E) : X → Type _) (G (0, w0))
      ).continuousLinearMapAt ℝ (G p) (mfderiv 𝓘(ℝ, D.P) 𝓘(ℝ, E) (fun t => D.Θ t p.2) p.1
        ((trivializationAt D.P (TangentSpace 𝓘(ℝ, D.P) : D.P → Type _) (0 : D.P)).symmL ℝ p.1 τ)) = _
    rw [hs, key _ hG0]
  have hA2v : ∀ p : D.P × X, G p ∈ e.baseSet →
      A2 p = e.continuousLinearMapAt ℝ (G p) (D.unit (G p)) := by
    intro p hp
    rw [hA2, Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
      if_pos hp]
  have hrho : ∀ w, D.f w ∈ Ioo (D.c + D.ε / 2) (D.c + 7 * D.ε / 2) → ∀ t : D.P,
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f (D.Θ t w) (D.unit (D.Θ t w))) = 1 := by
    intro w hw t
    rw [D.df_unit, D.f_Θ]
    exact rho_one _ _ hε (Ioo_subset_Icc_self hw)
  -- surjectivity at the base point
  have hsurj0 : Function.Surjective (A ((0 : D.P), w0)) := by
    intro u
    have hb0 : G (0, w0) ∈ e.baseSet := by rw [hG0]; exact hbase
    set v : E := e.symmL ℝ w0 u with hv
    set κ : ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f w0 v with hκ
    have hunit1 : (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f w0 (D.unit w0)) = 1 := by
      rw [D.df_unit, hw0']
      exact rho_one _ _ hε D.c'_mem
    have hker : (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f w0 (v - κ • (show E from D.unit w0))) = 0 := by
      have h1 : (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f w0 (v - κ • (show E from D.unit w0))) =
          (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f w0 v) -
            κ * (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f w0 (D.unit w0)) := by
        refine (map_sub _ _ _).trans ?_
        exact congrArg₂ (fun a b : ℝ => a - b) rfl (_root_.map_smul _ _ _)
      rw [h1, hunit1, mul_one, ← hκ, sub_self]
    have hww : w0 ∈ D.window := by
      show D.f w0 ∈ Ioo _ _
      rw [hw0']
      unfold c'
      constructor <;> linarith
    obtain ⟨a, ha⟩ := D.span_Z hww _ hker
    set τ : D.P := (EuclideanSpace.equiv (Fin D.m) ℝ).symm a with hτ
    have hτi : ∀ i, τ i = a i := fun i => rfl
    refine ⟨(τ, κ), ?_⟩
    show A1 (0, w0) τ + κ • A2 (0, w0) = u
    rw [hA1v _ hb0, hA2v _ hb0]
    have h2 : (mfderiv 𝓘(ℝ, D.P) 𝓘(ℝ, E) (fun t => D.Θ t w0) 0 τ : E) =
        v - κ • (show E from D.unit w0) := by
      rw [D.deriv_Θ_zero]
      simp only [hτi]
      exact ha
    have key : ∀ y : X, y = w0 → e.continuousLinearMapAt ℝ y
          (show E from mfderiv 𝓘(ℝ, D.P) 𝓘(ℝ, E) (fun t => D.Θ t w0) 0 τ) +
        κ • e.continuousLinearMapAt ℝ y (show E from D.unit y) = u := by
      rintro y rfl
      rw [h2, ← _root_.map_smul, ← map_add, sub_add_cancel, hv]
      exact e.continuousLinearMapAt_symmL hbase u
    exact key _ hG0
  obtain ⟨R, hR⟩ := (A ((0 : D.P), w0)).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hsurj0)
  set Rc : E →L[ℝ] D.P × ℝ := LinearMap.toContinuousLinearMap R with hRc
  have hunitA : ∀ᶠ p in 𝓝 ((0 : D.P), w0), IsUnit ((A p).comp Rc) := by
    have hc : ContinuousAt (fun p => (A p).comp Rc) ((0 : D.P), w0) :=
      ((ContinuousLinearMap.compL ℝ E (D.P × ℝ) E).flip Rc).continuous.continuousAt.comp hAc
    refine hc.preimage_mem_nhds (Units.isOpen.mem_nhds ?_)
    have h1 : (A ((0 : D.P), w0)).comp Rc = 1 := by
      refine ContinuousLinearMap.ext fun u => ?_
      exact LinearMap.congr_fun hR u
    show IsUnit ((A ((0 : D.P), w0)).comp Rc)
    rw [h1]
    exact isUnit_one
  have hwin : ∀ᶠ p in 𝓝 ((0 : D.P), w0), D.f p.2 ∈ Ioo (D.c + D.ε / 2) (D.c + 7 * D.ε / 2) := by
    refine (D.hf.continuous.comp continuous_snd).continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds ?_)
    show D.f w0 ∈ Ioo _ _
    rw [hw0']
    unfold c'
    constructor <;> linarith
  filter_upwards [hunitA, hbaseG, hwin] with p hu hb hw
  intro v hv
  have hsurj : Function.Surjective (A p) := by
    intro u
    obtain ⟨U, hU⟩ := hu
    refine ⟨Rc ((↑U⁻¹ : E →L[ℝ] E) u), ?_⟩
    have h1 : (A p).comp Rc * (↑U⁻¹ : E →L[ℝ] E) = 1 := by rw [← hU]; exact U.mul_inv
    exact DFunLike.congr_fun h1 u
  obtain ⟨⟨τ, r⟩, h⟩ := hsurj (e.continuousLinearMapAt ℝ (G p) v)
  change A1 p τ + r • A2 p = _ at h
  rw [hA1v p hb, hA2v p hb, ← _root_.map_smul, ← map_add] at h
  set dΘ : E := mfderiv 𝓘(ℝ, D.P) 𝓘(ℝ, E) (fun t => D.Θ t p.2) p.1 τ with hdΘ
  have h2 : dΘ + r • (show E from D.unit (G p)) = v := by
    have h3 := congrArg (e.symmL ℝ (G p)) h
    rwa [e.symmL_continuousLinearMapAt hb, e.symmL_continuousLinearMapAt hb] at h3
  have hfd : (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f (G p) dΘ) = 0 := by
    have hc : (D.f ∘ fun t => D.Θ t p.2) = fun _ => D.f p.2 := funext fun t => D.f_Θ t p.2
    have h3 := mfderiv_comp p.1
      ((D.hf (D.Θ p.1 p.2)).mdifferentiableAt (by exact_mod_cast le_top)) (D.mdiff_Θ_left p.2 p.1)
    rw [hc, mfderiv_const] at h3
    exact (DFunLike.congr_fun h3 τ).symm
  have hr : r = 0 := by
    have h3 := congrArg (fun z : E => (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f (G p) z)) h2
    have h4 : (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f (G p) (dΘ + r • (show E from D.unit (G p)))) =
        (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f (G p) dΘ) +
          r * (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f (G p) (D.unit (G p))) := by
      refine (map_add _ _ _).trans ?_
      exact congrArg₂ (fun a b : ℝ => a + b) rfl (_root_.map_smul _ _ _)
    have h5 : (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f (G p) (D.unit (G p))) = 1 := hrho p.2 hw p.1
    have h3' : (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f (G p)
          (dΘ + r • (show E from D.unit (G p)))) =
        (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f (G p) v) := h3
    have h8 : (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f (G p) dΘ) +
        r * (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f (G p) (D.unit (G p))) = 0 :=
      (h4.symm.trans h3').trans hv
    rw [hfd, h5, zero_add, mul_one] at h8
    exact h8
  refine ⟨τ, ?_⟩
  rw [← h2, hr, zero_smul, add_zero]

/-- The holonomy change is submersive along the levels, near `t = 0`. -/
theorem submersive_Ψ : ∀ᶠ t in 𝓝 (0 : D.P), ∀ z,
    D.f z ∈ Ioo (D.c + 5 * D.ε / 2) (D.c + 7 * D.ε / 2) → ∀ v : E,
    (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f (D.Ψ t z) v) = (0 : ℝ) →
    ∃ τ : D.P, (mfderiv 𝓘(ℝ, D.P) 𝓘(ℝ, E) (fun t => D.Ψ t z) t τ : E) = v := by
  have hε := D.hε
  filter_upwards [D.submersive_Θ] with t ht z hz v hv
  have hzw : D.f z ∈ Icc (D.c + D.ε / 2) (D.c + 7 * D.ε / 2) :=
    ⟨by linarith [hz.1], hz.2.le⟩
  set r := D.f z - D.c' with hr
  set w := D.proj z with hw
  have hfw : D.f w = D.c' := D.f_proj hzw
  have hΨ : (fun t => D.Ψ t z) = D.φ.act r ∘ fun t => D.Θ t w := by
    funext t
    unfold Ψ
    rw [beta_one _ _ hε hz.1.le, one_smul]
    rfl
  set y := D.Ψ t z with hy
  have hfy : D.f y = D.f z := D.f_Ψ t hzw
  have hyw : D.φ.act (-r) y = D.Θ t w := by
    have h : y = D.φ.act r (D.Θ t w) := congrFun hΨ t
    rw [h, D.φ.neg_act]
  set v0 : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.φ.act (-r)) y v with hv0
  have hdf0 : (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f (D.φ.act (-r) y) v0) = 0 := by
    have hev : D.f ∘ D.φ.act (-r) =ᶠ[𝓝 y] fun y' => D.f y' - r := by
      have h1 : ∀ᶠ y' in 𝓝 y, D.f y' ∈ Ioo (D.c + 5 * D.ε / 2) (D.c + 7 * D.ε / 2) :=
        D.hf.continuous.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rw [hfy]; exact hz))
      have h2 : ∀ᶠ y' in 𝓝 y, D.f y' - r ∈ Icc (D.c + D.ε / 2) (D.c + 7 * D.ε / 2) := by
        have h3 : ∀ᶠ y' in 𝓝 y, D.f y' - r ∈ Ioo (D.c + D.ε / 2) (D.c + 7 * D.ε / 2) := by
          refine (D.hf.continuous.sub continuous_const).continuousAt.preimage_mem_nhds
            (isOpen_Ioo.mem_nhds ?_)
          have e : D.f y - r = D.c' := by rw [hfy, hr, sub_sub_cancel]
          rw [e]
          unfold c'
          constructor <;> linarith
        filter_upwards [h3] with y' hy'
        exact Ioo_subset_Icc_self hy'
      filter_upwards [h1, h2] with y' hy1 hy2
      have h := D.f_shift (x := y') (r := -r) ⟨by linarith [hy1.1], hy1.2.le⟩
        (by rw [← sub_eq_add_neg]; exact hy2)
      show D.f (D.φ.act (-r) y') = D.f y' - r
      rw [h, sub_eq_add_neg]
    have h1 := mfderiv_comp y ((D.hf (D.φ.act (-r) y)).mdifferentiableAt
      (by exact_mod_cast le_top)) (D.φ.mdiff_act (-r) y)
    rw [hev.mfderiv_eq] at h1
    have hfd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f y :=
      (D.hf y).mdifferentiableAt (by exact_mod_cast le_top)
    have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y' => D.f y' - r) y =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f y := by
      have h := (hfd.hasMFDerivAt.sub
        (hasMFDerivAt_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℝ)) r y)).mfderiv
      exact h.trans (sub_zero _)
    rw [h2] at h1
    exact (DFunLike.congr_fun h1 v).symm.trans hv
  have key : ∀ a : X, a = D.Θ t w → (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f a v0) = 0 →
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) D.f (D.Θ t w) v0) = 0 := by
    rintro a rfl h
    exact h
  obtain ⟨τ, hτ⟩ := ht w hfw v0 (key _ hyw hdf0)
  refine ⟨τ, ?_⟩
  rw [hΨ]
  have h1 := mfderiv_comp t (D.φ.mdiff_act r (D.Θ t w)) (D.mdiff_Θ_left w t)
  have h2 := DFunLike.congr_fun h1 τ
  refine h2.trans ?_
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.φ.act r) (D.Θ t w)
    (mfderiv 𝓘(ℝ, D.P) 𝓘(ℝ, E) (fun t => D.Θ t w) t τ) : E) = v
  have h3 : (mfderiv 𝓘(ℝ, D.P) 𝓘(ℝ, E) (fun t => D.Θ t w) t τ : E) = v0 := hτ
  have key2 : ∀ a : X, a = D.Θ t w →
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.φ.act r) a v0 : E) = v →
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.φ.act r) (D.Θ t w) v0 : E) = v := by
    rintro a rfl h
    exact h
  have h4 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.φ.act r) (D.φ.act (-r) y) v0 : E) = v := by
    have h := D.φ.inv_deriv (-r) y v
    rw [neg_neg] at h
    exact h
  have h5 := key2 _ hyw h4
  exact (congrArg (fun z : E =>
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.φ.act r) (D.Θ t w) z : E)) h3).trans h5

end Band

end ImplicitAtlas.Impl.Full.MC.SmaleTransversality
