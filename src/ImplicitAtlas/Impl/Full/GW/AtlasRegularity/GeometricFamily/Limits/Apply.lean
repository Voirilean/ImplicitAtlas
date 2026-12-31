import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits.Equation

/-! The limit of solutions solves the equation: the two local instances
(compact pieces and necks) and the global conclusion. -/

noncomputable section
open MeasureTheory Filter Metric Set
open scoped Manifold Topology ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.AtlasFamily

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits

variable {I : Context} {g : G I} {w : W g}

local instance vfinApply (I : Context) : FiniteDimensional ℝ I.V := I.J.ac.finite

local instance manifoldApply (I : Context) : IsManifold 𝓘(ℝ,I.V) ∞ I.X := I.J.ac.manifold

local instance manifoldOneApply (I : Context) : IsManifold 𝓘(ℝ,I.V) 1 I.X :=
  IsManifold.of_le (I := 𝓘(ℝ,I.V)) (M := I.X) (m := 1) (n := ∞) (WithTop.coe_le_coe.2 le_top)

/-- The pointwise equation at the normalisation point `z`. -/
def SolvesAt (w : W g) (p : g.D.P) (ξ : (w.f p).X)
    (hx : ∀ i, (w.pts p ξ i).val ∈ g.D.reg) (z : g.D.Riem p) : Prop :=
  ∀ v : ℂ, gwResidual ((g.D.norm p).surface.j z)
    (⇑(I.J.ac.endo ((w.tuple p ξ).map ((g.D.norm p).ν z))))
    (⇑(mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) (fun l => (w.tuple p ξ).map ((g.D.norm p).ν l)) z))
    (fun a => g.D.S.lam.pullback (w.tuple p ξ).param (g.D.base p) (fun i => (w.pts p ξ i).val)
      (fun i => ⟨hx i,(w.pts p ξ i).property⟩) z ((w.tuple p ξ).map ((g.D.norm p).ν z)) a) v = 0

theorem solves_of_zero {p : g.D.P} {ξ : (w.f p).X} (h : w.ResidueAt p ξ 0) :
    ∃ hx : ∀ i, (w.pts p ξ i).val ∈ g.D.reg,
      ∀ z, ((g.D.norm p).ν z).val ∈ g.D.reg → SolvesAt w p ξ hx z := by
  obtain ⟨hx, -, h3⟩ := h
  refine ⟨hx, fun z hz v => ?_⟩
  have h4 := h3 z hz v
  rw [map_zero] at h4
  exact (LinearEquiv.map_eq_zero_iff _).1 h4.symm

/-- A smooth point of a fibre lies on a unit disk or strictly inside the near half of a
collar. -/
theorem neck_cases (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (q : g.D.C p)
    (hq : q.val ∈ g.D.reg) :
    (∃ i, ∃ z ∈ disk 1, g.c.pos p i z = q) ∨
      ∃ j b, ∃ y : PlaneCoord, 0 < y 1 ∧ (p.1 j ≠ 0 → y 1 ≤ 3 * length (p.1 j)) ∧
        g.c.endPt p j b y = q := by
  by_cases h : q ∈ g.c.core p
  · obtain ⟨i, z, hz, e⟩ := core_subset_disks hg hp h
    exact Or.inl ⟨i, z, hz, e⟩
  right
  have hm : q ∈ g.c.middle p 1 := not_not.1 h
  obtain ⟨j, u, hu, huq⟩ := hm
  refine ⟨j, ?_⟩
  have hprod : u.1 * u.2 = p.1 j := hu.1
  have h1 : ‖u.1‖ < 1 := hu.2.1
  have h2 : ‖u.2‖ < 1 := hu.2.2
  have fin : ∀ b (y : PlaneCoord), 0 < y 1 → (p.1 j ≠ 0 → y 1 ≤ 3 * length (p.1 j)) →
      box (p.1 j) b y = u →
      ∃ b, ∃ y : PlaneCoord, 0 < y 1 ∧ (p.1 j ≠ 0 → y 1 ≤ 3 * length (p.1 j)) ∧
        g.c.endPt p j b y = q := by
    intro b y h0 h3 hb
    have hv : valid (p.1 j) (y 1) := by
      refine ⟨h0.le, ?_⟩
      by_cases ha : p.1 j = 0
      · exact Or.inl ha
      have hL := Data.four_lt_length hg hp ha
      have := h3 ha
      exact Or.inr (by linarith)
    exact ⟨b, y, h0, h3, by rw [endPt_eq hg hp j b (valid_mem_wide hv), hb, huq]⟩
  have pos : ∀ (c : ℂ), c ≠ 0 → ‖c‖ < 1 → 0 < -Real.log ‖c‖ := fun c hc hc1 =>
    neg_pos.2 (Real.log_neg (norm_pos_iff.2 hc) hc1)
  have half : ∀ (c c' : ℂ), c ≠ 0 → c * c' = p.1 j → ‖c'‖ ≤ ‖c‖ → p.1 j ≠ 0 →
      -Real.log ‖c‖ ≤ 3 * length (p.1 j) := by
    intro c c' hc hcc hle ha
    have hc' : c' ≠ 0 := by
      intro h0
      exact ha (by rw [← hcc, h0, mul_zero])
    have e : Real.log ‖p.1 j‖ = Real.log ‖c‖ + Real.log ‖c'‖ := by
      rw [← hcc, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hc) (norm_ne_zero_iff.2 hc')]
    have hm := Real.log_le_log (norm_pos_iff.2 hc') hle
    have h3 : 3 * length (p.1 j) = -Real.log ‖p.1 j‖ / 2 := by unfold length; ring
    rw [h3, e]
    linarith
  have side1 : u.1 ≠ 0 → (p.1 j ≠ 0 → ‖u.2‖ ≤ ‖u.1‖) →
      ∃ b, ∃ y : PlaneCoord, 0 < y 1 ∧ (p.1 j ≠ 0 → y 1 ≤ 3 * length (p.1 j)) ∧
        g.c.endPt p j b y = q := by
    intro hu1 hle
    obtain ⟨y, hy, hy1⟩ := exists_disc_eq hu1
    refine fin true y (by rw [hy1]; exact pos _ hu1 h1)
      (fun ha => by rw [hy1]; exact half _ _ hu1 hprod (hle ha) ha) ?_
    refine Prod.ext (by simp [box, hy]) ?_
    simp only [box, if_true, hy]
    rw [← hprod, mul_div_cancel_left₀ _ hu1]
  have side2 : u.2 ≠ 0 → (p.1 j ≠ 0 → ‖u.1‖ ≤ ‖u.2‖) →
      ∃ b, ∃ y : PlaneCoord, 0 < y 1 ∧ (p.1 j ≠ 0 → y 1 ≤ 3 * length (p.1 j)) ∧
        g.c.endPt p j b y = q := by
    intro hu2 hle
    obtain ⟨y, hy, hy1⟩ := exists_disc_eq hu2
    have hprod' : u.2 * u.1 = p.1 j := by rw [mul_comm]; exact hprod
    refine fin false y (by rw [hy1]; exact pos _ hu2 h2)
      (fun ha => by rw [hy1]; exact half _ _ hu2 hprod' (hle ha) ha) ?_
    refine Prod.ext ?_ (by simp [box, hy])
    simp only [box, Bool.false_eq_true, if_false, hy]
    rw [← hprod, mul_div_cancel_right₀ _ hu2]
  by_cases ha : p.1 j = 0
  · by_cases hu1 : u.1 = 0
    · have hu2 : u.2 ≠ 0 := by
        intro hu2
        have hu0 : u = 0 := Prod.ext hu1 hu2
        exact ((hg.2.2.1.2 p hp).1 q).2 ⟨j, ha, by rw [← huq, hu0]⟩ hq
      exact side2 hu2 (fun h => absurd ha h)
    · exact side1 hu1 (fun h => absurd ha h)
  have hu1 : u.1 ≠ 0 := fun h0 => ha (by rw [← hprod, h0, zero_mul])
  have hu2 : u.2 ≠ 0 := fun h0 => ha (by rw [← hprod, h0, mul_zero])
  by_cases hle : ‖u.2‖ ≤ ‖u.1‖
  · exact side1 hu1 (fun _ => hle)
  · exact side2 hu2 (fun _ => le_of_not_le hle)

/-- A map on the surface is differentiable if its composition with a smooth plane
chart of bijective derivative is differentiable. -/
theorem mdifferentiableAt_of_param {M N EN : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace N] [ChartedSpace EN N]
    {f : M → N} {φ : PlaneCoord → M} {y0 : PlaneCoord}
    (hφ : ContMDiffAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) ∞ φ y0)
    (hb : Function.Bijective (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) φ y0))
    (hf : MDifferentiableAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,EN) (fun y => f (φ y)) y0) :
    MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,EN) f (φ y0) := by
  set c := chartAt ℂ (φ y0) with hc
  set h : PlaneCoord → ℂ := fun y => c (φ y) with hh
  have hφc : ContinuousAt φ y0 := hφ.continuousAt
  have hcd : ContDiffAt ℝ ∞ h y0 := by
    have := (contMDiffAt_iff.1 hφ).2
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
      Function.comp_id, id_eq, modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ,
      extChartAt_coe, Function.comp_def] using this
  have hmd : MDifferentiableAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) φ y0 :=
    hφ.mdifferentiableAt (by exact_mod_cast le_top)
  have hder : mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) φ y0 = fderiv ℝ h y0 := by
    rw [hmd.mfderiv]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, Function.comp_id, id_eq, modelWithCornersSelf_coe, Set.range_id,
      fderivWithin_univ, extChartAt_coe, Function.comp_def]
    rfl
  rw [hder] at hb
  let A : PlaneCoord →ₗ[ℝ] ℂ := (fderiv ℝ h y0).toLinearMap
  have hA : Function.Bijective A := hb
  let e : PlaneCoord ≃L[ℝ] ℂ := (LinearEquiv.ofBijective A hA).toContinuousLinearEquiv
  have hs0 : HasStrictFDerivAt h (fderiv ℝ h y0) y0 :=
    hcd.hasStrictFDerivAt (by exact_mod_cast le_top)
  have he : (e : PlaneCoord →L[ℝ] ℂ) = fderiv ℝ h y0 := ContinuousLinearMap.ext fun _ => rfl
  have hs : HasStrictFDerivAt h (e : PlaneCoord →L[ℝ] ℂ) y0 := by rw [he]; exact hs0
  set ψ := hs.localInverse h e y0 with hψ
  have hψ0 : ψ (h y0) = y0 := hs.localInverse_apply_image
  have hψc : ContinuousAt ψ (h y0) := hs.localInverse_continuousAt
  have hψd : DifferentiableAt ℝ ψ (h y0) := hs.to_localInverse.hasFDerivAt.differentiableAt
  have hr : ∀ᶠ z in 𝓝 (h y0), h (ψ z) = z := hs.eventually_right_inverse
  have hsrc : φ y0 ∈ c.source := mem_chart_source ℂ (φ y0)
  have hcc : ContinuousAt c (φ y0) := c.continuousAt hsrc
  have hφψ : ContinuousAt (fun z => φ (ψ z)) (h y0) :=
    ContinuousAt.comp (g := φ) (f := ψ) (by rw [hψ0]; exact hφc) hψc
  have hev : ∀ᶠ z in 𝓝 (h y0), φ (ψ z) ∈ c.source := by
    refine hφψ.preimage_mem_nhds (c.open_source.mem_nhds ?_)
    rw [hψ0]; exact hsrc
  have hinv : ∀ᶠ x in 𝓝 (φ y0), x ∈ c.source ∧ φ (ψ (c x)) = x := by
    filter_upwards [c.open_source.mem_nhds hsrc, hcc.tendsto.eventually (hr.and hev)]
      with x hx hz
    exact ⟨hx, c.injOn hz.2 hx hz.1⟩
  have hfφ : ContinuousAt (fun y => f (φ y)) y0 := hf.continuousAt
  have hcont : ContinuousAt f (φ y0) := by
    have h1 : ContinuousAt (fun x => f (φ (ψ (c x)))) (φ y0) := by
      refine ContinuousAt.comp (g := fun y => f (φ y)) (f := fun x => ψ (c x)) ?_
        (ContinuousAt.comp (g := ψ) (f := c) hψc hcc)
      change ContinuousAt (fun y => f (φ y)) (ψ (h y0))
      rw [hψ0]; exact hfφ
    refine h1.congr ?_
    filter_upwards [hinv] with x hx
    rw [hx.2]
  refine (mdifferentiableAt_iff _ _).2 ⟨hcont, ?_⟩
  have hG : DifferentiableAt ℝ
      (fun y => extChartAt 𝓘(ℝ,EN) (f (φ y0)) (f (φ y))) y0 := by
    have := ((mdifferentiableAt_iff _ _).1 hf).2
    simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, Function.comp_id, id_eq, modelWithCornersSelf_coe, Set.range_id,
      differentiableWithinAt_univ, Function.comp_def] using this
  have hcomp : DifferentiableAt ℝ
      (fun z => extChartAt 𝓘(ℝ,EN) (f (φ y0)) (f (φ (ψ z)))) (h y0) := by
    refine DifferentiableAt.comp (g := fun y => extChartAt 𝓘(ℝ,EN) (f (φ y0)) (f (φ y)))
      (f := ψ) (h y0) ?_ hψd
    rw [hψ0]; exact hG
  have heq : writtenInExtChartAt 𝓘(ℝ,ℂ) 𝓘(ℝ,EN) (φ y0) f =ᶠ[𝓝 (h y0)]
      fun z => extChartAt 𝓘(ℝ,EN) (f (φ y0)) (f (φ (ψ z))) := by
    have ht : h y0 ∈ c.target := c.map_source hsrc
    have hsymm : ContinuousAt c.symm (h y0) := c.continuousAt_symm ht
    have hs0' : c.symm (h y0) = φ y0 := c.left_inv hsrc
    have h2 : ∀ᶠ z in 𝓝 (h y0), φ (ψ (c (c.symm z))) = c.symm z := by
      have := hsymm.tendsto
      rw [hs0'] at this
      exact (this.eventually hinv).mono fun z hz => hz.2
    filter_upwards [h2, c.open_target.mem_nhds ht] with z hz hzt
    rw [c.right_inv hzt] at hz
    change extChartAt 𝓘(ℝ,EN) (f (φ y0)) (f (c.symm z)) = _
    rw [hz]
  have hpt : extChartAt 𝓘(ℝ,ℂ) (φ y0) (φ y0) = h y0 := rfl
  rw [hpt, ModelWithCorners.range_eq_univ, differentiableWithinAt_univ]
  exact hcomp.congr_of_eventuallyEq heq

/-- Passage to the limit in one planar chart. -/
theorem Data.solves_of_chart (hg : g.Good) {C R : ℝ} (d : Data w C R)
    (hn : ∀ n, PtsOK w (d.p n) (d.ξ n)) (hq : PtsOK w d.q d.η)
    (hx : ∀ n i, (w.pts (d.p n) (d.ξ n) i).val ∈ g.D.reg)
    (hx0 : ∀ i, (w.pts d.q d.η i).val ∈ g.D.reg)
    (heq : ∀ n z, ((g.D.norm (d.p n)).ν z).val ∈ g.D.reg → SolvesAt w (d.p n) (d.ξ n) (hx n) z)
    {Φ : g.D.P × PlaneCoord → g.D.S.P.T} {O : Set (g.D.P × PlaneCoord)} (hO : IsOpen O)
    (hΦ : ContMDiffOn 𝓘(ℝ,g.D.P × PlaneCoord)
      𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)) ∞ Φ O)
    {y0 : PlaneCoord} (h0 : (d.q, y0) ∈ O) (hreg : Φ (d.q, y0) ∈ g.D.reg)
    {φ : ∀ n, PlaneCoord → g.D.Riem (d.p n)} {φ0 : PlaneCoord → g.D.Riem d.q}
    (hφ : ∀ᶠ n in atTop, MDifferentiableAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (φ n) y0 ∧
      Function.Surjective (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (φ n) y0))
    (hφ0 : MDifferentiableAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) φ0 y0 ∧
      Function.Bijective (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) φ0 y0))
    (hΦn : ∀ᶠ n in atTop, (fun y => Φ (d.p n, y)) =ᶠ[𝓝 y0]
      fun y => ((g.D.norm (d.p n)).ν (φ n y)).val)
    (hΦ0 : (fun y => Φ (d.q, y)) =ᶠ[𝓝 y0] fun y => ((g.D.norm d.q).ν (φ0 y)).val)
    {P : ℕ → PlaneCoord → I.X} {P0 : PlaneCoord → I.X}
    (hP : ∀ᶠ n in atTop, P n =ᶠ[𝓝 y0]
      fun y => (w.tuple (d.p n) (d.ξ n)).map ((g.D.norm (d.p n)).ν (φ n y)))
    (hP0 : P0 =ᶠ[𝓝 y0] fun y => (w.tuple d.q d.η).map ((g.D.norm d.q).ν (φ0 y)))
    (hD : ∀ c : PlaneCoord, Tendsto (fun n => (⟨P n y0,
        mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,I.V) (P n) y0 c⟩ : TangentBundle 𝓘(ℝ,I.V) I.X)) atTop
      (𝓝 ⟨P0 y0, mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,I.V) P0 y0 c⟩))
    (hφs : ContMDiffAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) ∞ φ0 y0)
    (hP0d : MDifferentiableAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,I.V) P0 y0) :
    SolvesAt w d.q d.η hx0 (φ0 y0) := by
  intro v
  haveI := g.D.S.P.geom.total
  haveI := g.D.S.P.geom.total_finite
  have hκ : Tendsto (fun n => g.D.S.center.param + w.coeff (d.p n) (d.ξ n)) atTop
      (𝓝 (g.D.S.center.param + w.coeff d.q d.η)) :=
    ((tendsto_clm_of_weak d.weak (w.coeff d.q)).congr fun n => (d.moved n).coeff).const_add _
  have hU : ∀ n, MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V)
      (fun l => (w.tuple (d.p n) (d.ξ n)).map ((g.D.norm (d.p n)).ν l)) (φ n y0) :=
    fun n => ((smooth_map (d.sol n).read).contMDiffAt).mdifferentiableAt (by exact_mod_cast le_top)
  have hU0 : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V)
      (fun l => (w.tuple d.q d.η).map ((g.D.norm d.q).ν l)) (φ0 y0) :=
    mdifferentiableAt_of_param (f := fun l => (w.tuple d.q d.η).map ((g.D.norm d.q).ν l))
      hφs hφ0.2 (hP0d.congr_of_eventuallyEq hP0.symm)
  have hsm : ∀ᶠ n in atTop, ((g.D.norm (d.p n)).ν (φ n y0)).val ∈ g.D.reg := by
    have : Tendsto (fun n => Φ (d.p n, y0)) atTop (𝓝 (Φ (d.q, y0))) :=
      ((hΦ.continuousOn.continuousAt (hO.mem_nhds h0)).tendsto).comp
        (d.lim.prod_mk_nhds tendsto_const_nhds)
    filter_upwards [this.eventually (g.D.S.P.geom.open_smooth.mem_nhds hreg), hΦn] with n h1 h2
    rw [h2.eq_of_nhds] at h1
    exact h1
  refine limit_residual hg g.D.S.P.geom g.D.S.lam d.lim hO hΦ h0 hreg
    (s := fun n => g.D.base (d.p n)) (s0 := g.D.base d.q) (φ := φ) (φ0 := φ0) hφ hφ0 hΦn hΦ0
    (κ := fun n => g.D.S.center.param + w.coeff (d.p n) (d.ξ n))
    (κ0 := g.D.S.center.param + w.coeff d.q d.η) hκ
    (t := fun n i => (w.pts (d.p n) (d.ξ n) i).val)
    (t0 := fun i => (w.pts d.q d.η i).val)
    (fun i => d.pts_tendsto hg hn hq i)
    (fun n i => ⟨hx n i, (w.pts (d.p n) (d.ξ n) i).property⟩)
    (fun i => ⟨hx0 i, (w.pts d.q d.η i).property⟩)
    (U := fun n l => (w.tuple (d.p n) (d.ξ n)).map ((g.D.norm (d.p n)).ν l))
    (U0 := fun l => (w.tuple d.q d.η).map ((g.D.norm d.q).ν l))
    hU hU0 hP hP0 hD ?_ v
  filter_upwards [hsm] with n h1
  exact heq n (φ n y0) h1

/-- The limit satisfies the equation on the compact part. -/
theorem Data.core_solves (hg : g.Good) {C R : ℝ} (d : Data w C R)
    (hn : ∀ n, PtsOK w (d.p n) (d.ξ n)) (hq : PtsOK w d.q d.η)
    (hx : ∀ n i, (w.pts (d.p n) (d.ξ n) i).val ∈ g.D.reg)
    (hx0 : ∀ i, (w.pts d.q d.η i).val ∈ g.D.reg)
    (heq : ∀ n z, ((g.D.norm (d.p n)).ν z).val ∈ g.D.reg → SolvesAt w (d.p n) (d.ξ n) (hx n) z)
    (i : Fin g.c.m) (a0 : PlaneCoord) (ha0 : a0 ∈ disk 1) :
    SolvesAt w d.q d.η hx0 (g.c.patch d.q i a0) := by
  have hT := hg.2.2.2.1
  have hPre := hg.2.2.2.2.1
  have hna0 : ‖a0‖ < 1 := mem_ball_zero_iff.1 ha0
  have ha1 : a0 ∈ disk 2 := mem_ball_zero_iff.2 (by linarith)
  have hreg : ∀ p ∈ g.D.Ω, ∀ y ∈ disk 2, (g.c.pos p i y).val ∈ g.D.reg :=
    fun p hp y hy => (((hg.2.1.2 p hp).2.2.2.1 i).2 y hy).1
  have hpatch : ∀ p ∈ g.D.Ω,
      MDifferentiableAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (g.c.patch p i) a0 ∧
        Function.Bijective (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (g.c.patch p i) a0) := by
    intro p hp
    have h := (hg.2.1.2 p hp).2.2.2.1 i
    exact ⟨(h.1.contMDiffAt (isOpen_ball.mem_nhds ha1)).mdifferentiableAt
      (by exact_mod_cast le_top), (h.2 a0 ha1).2⟩
  let Φ0 : ℝ × PlaneCoord × I.R → I.TX := fun t =>
    ⟨g.u 0 (g.c.pos 0 i t.2.1), (g.frame i t.2.1).symm t.2.2⟩
  let K : ℝ × PlaneCoord × I.R → I.X := fun t => g.tube.exp (Φ0 t).1 (Φ0 t).2
  let D0 : Set (ℝ × PlaneCoord × I.R) := {t | t.2.1 ∈ disk 2}
  have hD0 : IsOpen D0 := isOpen_ball.preimage (continuous_fst.comp continuous_snd)
  have hΦ0s : ContMDiffOn 𝓘(ℝ,ℝ × PlaneCoord × I.R) 𝓘(ℝ,I.V).tangent ∞ Φ0 D0 :=
    (hPre.2.1 i).comp contDiff_snd.contMDiff.contMDiffOn (fun t ht => ⟨ht, mem_univ _⟩)
  let U : Set (ℝ × PlaneCoord × I.R) := D0 ∩ Φ0 ⁻¹' g.tube.source
  have hUo : IsOpen U := hΦ0s.continuousOn.isOpen_inter_preimage hD0 hT.1
  have hK : ContMDiffOn 𝓘(ℝ,ℝ × PlaneCoord × I.R) 𝓘(ℝ,I.V) ∞ K U :=
    hT.2.2.1.comp (hΦ0s.mono inter_subset_left) (fun t ht => ht.2)
  have hid : ∀ p ∈ g.D.Ω, ∀ (v : g.Field p), ∀ y ∈ disk 2,
      K (0, y, g.coreField p v i y)
        = g.tube.exp (g.u p (g.c.pos p i y)) (v (g.c.pos p i y)) := by
    intro p hp v y hy
    change g.tube.exp (g.u 0 (g.c.pos 0 i y))
      ((g.frame i y).symm (g.frame i y (v (g.c.pos p i y)))) = _
    rw [LinearEquiv.symm_apply_apply, (hPre.2.2 p hp).2.1 i y hy]
  have h0 : ((0:ℝ), a0, g.coreField d.q (w.fld d.q d.η) i a0) ∈ U := by
    refine ⟨ha1, ?_⟩
    change (⟨g.u 0 (g.c.pos 0 i a0),
      (g.frame i a0).symm (g.frame i a0 (w.fld d.q d.η (g.c.pos d.q i a0)))⟩ : I.TX)
      ∈ g.tube.source
    rw [LinearEquiv.symm_apply_apply, ← (hPre.2.2 d.q d.baseq.mem).2.1 i a0 ha1]
    exact d.solq _
  let r : ℝ := 1 - ‖a0‖
  have hr : 0 < r := by simp only [r]; linarith
  have hball : ball a0 r ⊆ disk 1 :=
    ball_subset_ball' (by rw [dist_zero_right]; simp only [r]; linarith)
  have hball2 : ∀ y ∈ ball a0 r, y ∈ disk 2 := fun y hy =>
    ball_subset_ball (by norm_num) (hball hy)
  have hb : ∀ᶠ n in atTop,
      Bounded2 (g.coreField (d.p n) (w.fld (d.p n) (d.ξ n)) i) (ball a0 r) (C * R) :=
    Eventually.of_forall fun n => ((d.bounded hg n).1 i).mono hball le_rfl
  have hpt : ∀ y ∈ ball a0 r,
      Tendsto (fun n => g.coreField (d.p n) (w.fld (d.p n) (d.ξ n)) i y) atTop
        (𝓝 (g.coreField d.q (w.fld d.q d.η) i y)) := fun y hy =>
    (d.tendsto_core_zeta hg i y).congr fun n => (d.moved n).core i y (hball2 y hy)
  refine d.solves_of_chart hg hn hq hx hx0 heq (Φ := g.c.fromDisk i)
    (O := g.D.Ω ×ˢ disk 2) ((base_open hg).prod isOpen_ball) (hg.2.1.1 i).2.2.1
    (y0 := a0) ⟨d.baseq.mem, ha1⟩ (hreg d.q d.baseq.mem a0 ha1)
    (φ := fun n => g.c.patch (d.p n) i) (φ0 := g.c.patch d.q i)
    (Eventually.of_forall fun n => ⟨(hpatch _ (d.base n).mem).1,
      (hpatch _ (d.base n).mem).2.surjective⟩)
    (hpatch d.q d.baseq.mem)
    (Eventually.of_forall fun n => Eventually.of_forall fun y => rfl)
    (Eventually.of_forall fun y => rfl)
    (P := fun n y => K (0, y, g.coreField (d.p n) (w.fld (d.p n) (d.ξ n)) i y))
    (P0 := fun y => K (0, y, g.coreField d.q (w.fld d.q d.η) i y))
    (Eventually.of_forall fun n => ?_) ?_
    (fun c => tendsto_tangent_graph (K := K) hUo hK tendsto_const_nhds h0 hr hb hpt c)
    ((((hg.2.1.2 d.q d.baseq.mem).2.2.2.1 i).1).contMDiffAt (isOpen_ball.mem_nhds ha1))
    (mdifferentiableAt_graph_limit (K := K) hUo hK h0 hr hb hpt)
  · filter_upwards [isOpen_ball.mem_nhds ha1] with y hy
    exact hid _ (d.base n).mem _ y hy
  · filter_upwards [isOpen_ball.mem_nhds ha1] with y hy
    exact hid _ d.baseq.mem _ y hy

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits
