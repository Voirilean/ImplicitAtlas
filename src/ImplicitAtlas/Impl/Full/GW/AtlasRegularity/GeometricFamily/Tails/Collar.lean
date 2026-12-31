import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails.NeckEq

/-!
# The collars of a neck

At bounded distance from an end of a neck the preglued map agrees with the central map, so the
logarithmic field, transported to the node, tends to zero with all its derivatives.
-/

noncomputable section

open Set Filter Metric Bundle MeasureTheory
open scoped Topology Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.FibreChart

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails

local instance collarManifold (I : Context) : IsManifold 𝓘(ℝ, I.V) ∞ I.X := I.J.ac.manifold

local instance collarFinite (I : Context) : FiniteDimensional ℝ I.V := I.J.ac.finite

local instance collarTotal (g k : ℕ) (Q : CurvePatch g k) :
    IsManifold 𝓘(ℝ, TotalModel g k) ∞ Q.T := Q.geom.total

theorem disc_eq (y : PlaneCoord) :
    disc y = ((Real.exp (-y 1) * Real.cos (2 * Real.pi * y 0) : ℝ) : ℂ) +
      ((-(Real.exp (-y 1) * Real.sin (2 * Real.pi * y 0)) : ℝ) : ℂ) * Complex.I := by
  have h0 : (disc y).re = Real.exp (-y 1) * Real.cos (2 * Real.pi * y 0) := by
    show endToDisc y 0 = _
    simp [endToDisc]
  have h1 : (disc y).im = -(Real.exp (-y 1) * Real.sin (2 * Real.pi * y 0)) := by
    show endToDisc y 1 = _
    simp [endToDisc]
  rw [← h0, ← h1]
  exact (Complex.re_add_im _).symm

theorem contDiff_disc : ContDiff ℝ ∞ (disc : PlaneCoord → ℂ) := by
  have h0 : ContDiff ℝ ∞ fun y : PlaneCoord => y 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ∞ fun y : PlaneCoord => y 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have he : ContDiff ℝ ∞ fun y : PlaneCoord => Real.exp (-y 1) := Real.contDiff_exp.comp h1.neg
  have ha : ContDiff ℝ ∞ fun y : PlaneCoord => 2 * Real.pi * y 0 := contDiff_const.mul h0
  have hc : ContDiff ℝ ∞ fun y : PlaneCoord =>
      Real.exp (-y 1) * Real.cos (2 * Real.pi * y 0) := he.mul (Real.contDiff_cos.comp ha)
  have hs : ContDiff ℝ ∞ fun y : PlaneCoord =>
      -(Real.exp (-y 1) * Real.sin (2 * Real.pi * y 0)) :=
    (he.mul (Real.contDiff_sin.comp ha)).neg
  rw [show (disc : PlaneCoord → ℂ) = _ from funext disc_eq]
  exact (Complex.ofRealCLM.contDiff.comp hc).add
    ((Complex.ofRealCLM.contDiff.comp hs).mul contDiff_const)

theorem box_mem_two {a : ℂ} {y : PlaneCoord} (b : Bool) (h1 : -1/4 < y 1)
    (h2 : ‖a‖ * Real.exp (y 1) < 1) : box a b y ∈ ann a 2 := by
  have hd := disc_ne_zero y
  have hn1 : ‖disc y‖ < 2 := by
    rw [norm_disc]
    have h3 : (1:ℝ)/4 < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    calc Real.exp (-y 1) < Real.exp (Real.log 2) := Real.exp_lt_exp.2 (by linarith)
      _ = 2 := Real.exp_log two_pos
  have hn2 : ‖a / disc y‖ < 2 := by
    rw [norm_div, norm_disc, Real.exp_neg, div_inv_eq_mul]
    exact h2.trans one_lt_two
  cases b
  · exact ⟨div_mul_cancel₀ a hd, hn2, hn1⟩
  · exact ⟨mul_div_cancel₀ a hd, hn1, hn2⟩

theorem lt_length_of_norm {a : ℂ} (ha : a ≠ 0) {s : ℝ} (h : ‖a‖ * Real.exp s < 1) :
    s < 6 * length a := by
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
  have h1 := Real.log_lt_log (mul_pos hn (Real.exp_pos s)) h
  rw [Real.log_mul hn.ne' (Real.exp_pos s).ne', Real.log_exp, Real.log_one] at h1
  have e : 6 * length a = -Real.log ‖a‖ := by unfold length; ring
  linarith

/-- Necks become long as the gluing parameter tends to zero. -/
theorem length_large {I : Context} (g : G I) (j : Fin g.D.N) (T : ℝ) :
    ∀ᶠ p in 𝓝 (0 : g.D.P), p.1 j = 0 ∨ T < length (p.1 j) := by
  have hc : Continuous fun p : g.D.P => ‖p.1 j‖ :=
    ((continuous_apply j).comp continuous_fst).norm
  have h0 : ‖(0 : g.D.P).1 j‖ = 0 := by
    rw [show (0 : g.D.P).1 j = 0 from rfl, norm_zero]
  have hlt : ‖(0 : g.D.P).1 j‖ < Real.exp (-(6 * T)) := by
    rw [h0]
    exact Real.exp_pos _
  have h : ∀ᶠ p in 𝓝 (0 : g.D.P), ‖p.1 j‖ < Real.exp (-(6 * T)) :=
    (hc.tendsto 0).eventually (Iio_mem_nhds hlt)
  filter_upwards [h] with p hp
  by_cases ha : p.1 j = 0
  · exact Or.inl ha
  refine Or.inr ?_
  have h1 := Real.log_lt_log (norm_pos_iff.2 ha) hp
  rw [Real.log_exp] at h1
  have e : 6 * length (p.1 j) = -Real.log ‖p.1 j‖ := by unfold length; ring
  linarith

/-- The preglued map agrees with the central map on the collars. -/
theorem collar_u {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (b : Bool) {y : PlaneCoord} (hy1 : -1/4 < y 1)
    (hlen : p.1 j = 0 ∨ y 1 ≤ length (p.1 j) - 1) :
    g.u p (g.c.endPt p j b y) = g.u 0 (g.c.endPt 0 j b y) := by
  have h0Ω := zero_mem_dom hg
  have h4 : p.1 j ≠ 0 → 4 < length (p.1 j) := (((hg.2.2.1.2 p hp).2.2 j).1)
  by_cases hs : 0 ≤ y 1
  · have hv : valid (p.1 j) (y 1) := by
      refine ⟨hs, ?_⟩
      by_cases ha : p.1 j = 0
      · exact Or.inl ha
      · have := h4 ha
        have := hlen.resolve_left ha
        exact Or.inr (by linarith)
    have hv0 : valid ((0 : g.D.P).1 j) (y 1) := ⟨hs, Or.inl rfl⟩
    have h1 := ((((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hv).1 :
      g.u p (g.c.endPt p j b y) = g.tube.exp (g.node j) (g.flat p j b (y 1, y 0)))
    have h2 := ((((hg.2.2.2.2.1.2.2 0 h0Ω).2.2.2 j).2 b y hv0).1 :
      g.u 0 (g.c.endPt 0 j b y) = g.tube.exp (g.node j) (g.flat 0 j b (y 1, y 0)))
    have hf0 : g.flat 0 j b (y 1, y 0) = g.old j b (y 1, y 0) := by
      show (if (0 : g.D.P).1 j = 0 then _ else _) = _
      exact if_pos rfl
    have hf : g.flat p j b (y 1, y 0) = g.old j b (y 1, y 0) := by
      obtain ⟨κ, -, -, he, hκ⟩ := flat_eq_smul g p j b (y 1, y 0) (fun ha => by
        have := h4 ha
        have := hlen.resolve_left ha
        show y 1 ≤ 5 * length (p.1 j)
        linarith)
      rw [he, hκ hlen, one_smul]
    rw [h1, h2, hf, hf0]
  · have hs' : y 1 < 0 := not_le.1 hs
    have ha1 : ‖p.1 j‖ * Real.exp (y 1) < 1 := by
      have he : Real.exp (y 1) < 1 := Real.exp_lt_one_iff.2 hs'
      by_cases ha : p.1 j = 0
      · rw [ha, norm_zero, zero_mul]
        exact one_pos
      · have hn : ‖p.1 j‖ ≤ 1 := by
          have h := h4 ha
          unfold length at h
          have hlog : Real.log ‖p.1 j‖ < 0 := by linarith
          exact ((Real.log_neg_iff (norm_pos_iff.2 ha)).1 hlog).le
        calc ‖p.1 j‖ * Real.exp (y 1) ≤ 1 * Real.exp (y 1) :=
              mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le
          _ < 1 := by rwa [one_mul]
    have hbox := box_mem_two b hy1 ha1
    have hyw : y ∈ wide (p.1 j) := by
      refine ⟨hy1, ?_⟩
      by_cases ha : p.1 j = 0
      · exact Or.inl ha
      · have := h4 ha
        exact Or.inr (by linarith)
    have he : g.c.endPt p j b y = g.c.pair p j (box (p.1 j) b y) :=
      (((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 y hyw).1)
    have hnm : g.c.endPt p j b y ∉ g.c.middle p (Real.exp (-1/4)) := by
      rintro ⟨l, w, hw, hwe⟩
      have hr : Real.exp (-1/4) ≤ (2:ℝ) := by
        have : Real.exp (-1/4) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
        linarith
      by_cases hl : l = j
      · subst hl
        have hw2 : w ∈ ann (p.1 l) 2 := ann_mono' hr hw
        have hxy := (((hg.2.2.1.2 p hp).2.2 l).2.2.1)
        have h1 : g.c.pair p l w = g.c.pair p l (box (p.1 l) b y) := hwe.trans he
        have h2 : w = box (p.1 l) b y := by
          have h : g.c.xy l (g.c.pair p l w).val = g.c.xy l (g.c.pair p l (box (p.1 l) b y)).val :=
            congrArg (fun q : g.D.C p => g.c.xy l q.val) h1
          rw [hxy w hw2, hxy _ hbox] at h
          exact h
        have h3 : Real.exp (-1/4) < ‖disc y‖ := by
          rw [norm_disc]
          exact Real.exp_lt_exp.2 (by linarith)
        rw [h2] at hw
        cases b
        · exact lt_asymm h3 hw.2.2
        · exact lt_asymm h3 hw.2.1
      · exact Set.disjoint_left.1 ((hg.2.2.1.2 p hp).2.1 l j hl)
          ⟨w, ann_mono' hr hw, hwe⟩ ⟨_, hbox, he.symm⟩
    obtain ⟨i, z, hz, hze⟩ := (hg.2.1.2 p hp).2.1 hnm
    have hz2 : z ∈ disk 2 := ball_subset_ball one_le_two hz
    have h0 := ((hg.2.1.2 p hp).2.2.2.2.2.1 i z hz2 j b y ⟨hy1, by linarith⟩).1 hze
    rw [← hze, ← h0]
    exact (hg.2.2.2.2.1.2.2 p hp).2.1 i z hz2

/-- On the neck the preglued map stays in the domain of the transport to the node. -/
theorem node_mem_target {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (b : Bool) {y : PlaneCoord} (hv : valid (p.1 j) (y 1)) :
    (g.node j, g.u p (g.c.endPt p j b y)) ∈ g.tube.target := by
  have h := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hv
  have h1 : g.u p (g.c.endPt p j b y) = g.tube.exp (g.node j) (g.flat p j b (y 1, y 0)) := h.1
  have h2 : (⟨g.node j, g.flat p j b (y 1, y 0)⟩ : I.TX) ∈ g.tube.source := h.2.1
  obtain ⟨-, -, -, -, -, -, hsrc, -⟩ := hg.2.2.2.1
  rw [h1]
  exact (hsrc _ h2).1

theorem target_symm {I : Context} (T : Tube I) (hT : T.Good) {x y : I.X}
    (h : (x, y) ∈ T.target) : (y, x) ∈ T.target := by
  obtain ⟨-, -, -, -, -, -, -, htgt⟩ := hT
  exact (htgt x y h).1

/-- The logarithm of one smooth map at another, transported to a node, is smooth. -/
theorem contDiffOn_ptLog {I : Context} {g : G I} (hg : g.Good) (j : Fin g.D.N)
    {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] {s : Set N} (hs : IsOpen s)
    {f h : N → I.X} (hf : ContMDiffOn 𝓘(ℝ, N) 𝓘(ℝ, I.V) ∞ f s)
    (hh : ContMDiffOn 𝓘(ℝ, N) 𝓘(ℝ, I.V) ∞ h s)
    (h1 : ∀ n ∈ s, (f n, h n) ∈ g.tube.target)
    (h2 : ∀ n ∈ s, (f n, g.node j) ∈ g.tube.target) :
    ContDiffOn ℝ ∞ (fun n => g.nodeFrame j
      (g.tube.pt (f n) (g.node j) (g.tube.log (f n) (h n)))) s := by
  obtain ⟨-, -, -, hlog, hpt, -⟩ := hg.2.2.2.1
  have hF1 : ContMDiffOn 𝓘(ℝ, N) 𝓘(ℝ, I.V).tangent ∞
      (fun n => (⟨f n, g.tube.log (f n) (h n)⟩ : I.TX)) s :=
    hlog.comp (hf.prod_mk hh) h1
  have hF2 : ContMDiffOn 𝓘(ℝ, N) 𝓘(ℝ, I.V).tangent ∞
      (fun n => (⟨g.node j, g.tube.pt (f n) (g.node j) (g.tube.log (f n) (h n))⟩ : I.TX)) s :=
    hpt.comp (hF1.prod_mk contMDiffOn_const) h2
  have hc : chartAt I.V (g.node j) ∈ IsManifold.maximalAtlas 𝓘(ℝ, I.V) ∞ I.X :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas I.V (g.node j))
  have hn : g.node j ∈ (chartAt I.V (g.node j)).source := mem_chart_source I.V (g.node j)
  have hrep := contDiffOn_chartVec hc hs hF2 (fun n _ => hn)
  have hmd_c : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (g.node j)) (g.node j) :=
    ((contMDiffOn_of_mem_maximalAtlas hc).mdifferentiableOn (by simp)).mdifferentiableAt
      ((chartAt I.V (g.node j)).open_source.mem_nhds hn)
  have hmd_cs : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (g.node j)).symm
      (chartAt I.V (g.node j) (g.node j)) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hc).mdifferentiableOn (by simp)).mdifferentiableAt
      ((chartAt I.V (g.node j)).open_target.mem_nhds ((chartAt I.V (g.node j)).map_source hn))
  have hev : ((chartAt I.V (g.node j)).symm ∘ chartAt I.V (g.node j)) =ᶠ[𝓝 (g.node j)] id :=
    Filter.eventually_of_mem ((chartAt I.V (g.node j)).open_source.mem_nhds hn)
      (fun x hx => (chartAt I.V (g.node j)).left_inv hx)
  have hcomp : (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (g.node j)).symm
        (chartAt I.V (g.node j) (g.node j))).comp
      (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (g.node j)) (g.node j)) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, I.V) (g.node j)) := by
    rw [← mfderiv_comp (g.node j) hmd_cs hmd_c]
    simpa [mfderiv_id] using hev.mfderiv_eq (I := 𝓘(ℝ, I.V)) (I' := 𝓘(ℝ, I.V))
  let B : I.V →L[ℝ] I.V := mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (chartAt I.V (g.node j)).symm
    (chartAt I.V (g.node j) (g.node j))
  let Φ : I.V →L[ℝ] I.R := LinearMap.toContinuousLinearMap (g.nodeFrame j : I.V →ₗ[ℝ] I.R)
  refine ((Φ.comp B).contDiff.comp_contDiffOn hrep).congr fun n _ => ?_
  exact congrArg (g.nodeFrame j)
    (DFunLike.congr_fun hcomp (g.tube.pt (f n) (g.node j) (g.tube.log (f n) (h n)))).symm

/-- The transported field is smooth on a neighbourhood of the whole neck. -/
theorem neck_smooth {I : Context} {g : G I} (hg : g.Good) (σ : Seq g)
    (hconv : Tendsto σ.tuple atTop (𝓝 g.D.S.center))
    (hmod : ∀ᶠ i in atTop, (σ.tuple i).IsModuliPoint g.D.S.input) (j : Fin g.D.N) :
    ∀ᶠ i in atTop, ∀ b, ∃ W : Set PlaneCoord, IsOpen W ∧
      {y | valid ((σ.p i).1 j) (y 1)} ⊆ W ∧ W ⊆ wide ((σ.p i).1 j) ∧
      ContDiffOn ℝ ∞ (g.neckField (σ.p i) (sfield σ i) j b) W := by
  have hT := hg.2.2.2.1
  have hOd : ∀ x : I.X, (x, x) ∈ g.tube.target := fun x => (tube_zero g.tube hT x).2.1
  filter_upwards [eventually_close hg σ hconv (tube_open g.tube hT) hOd, hmod, σ.hΩ]
    with i hclose hm hΩ
  intro b
  obtain ⟨-, hs, -⟩ := hm
  have hs' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞
      (fun z : g.D.Riem (σ.p i) => σ.map i ((g.D.norm (σ.p i)).ν z)) := hs
  have hu' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞
      (fun z : g.D.Riem (σ.p i) => g.u (σ.p i) ((g.D.norm (σ.p i)).ν z)) :=
    (hg.2.2.2.2.1.2.2 _ hΩ).1
  have hcyl : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (g.c.cyl (σ.p i) j b)
      (wide ((σ.p i).1 j)) := ((((hg.2.2.1.2 (σ.p i) hΩ).2.2 j).2.2.2 b)).1
  have hf : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞
      (fun y => g.u (σ.p i) (g.c.endPt (σ.p i) j b y)) (wide ((σ.p i).1 j)) :=
    hu'.comp_contMDiffOn hcyl
  have hh : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞
      (fun y => σ.map i (g.c.endPt (σ.p i) j b y)) (wide ((σ.p i).1 j)) :=
    hs'.comp_contMDiffOn hcyl
  obtain ⟨W, hW⟩ : ∃ W : Set PlaneCoord, W = wide ((σ.p i).1 j) ∩
      (fun y => g.u (σ.p i) (g.c.endPt (σ.p i) j b y)) ⁻¹'
        ((fun x => (x, g.node j)) ⁻¹' g.tube.target) := ⟨_, rfl⟩
  have hWo : IsOpen W := by
    rw [hW]
    exact hf.continuousOn.isOpen_inter_preimage (isOpen_wide _)
      ((tube_open g.tube hT).preimage (continuous_id.prod_mk continuous_const))
  have hWw : W ⊆ wide ((σ.p i).1 j) := by
    rw [hW]
    exact inter_subset_left
  refine ⟨W, hWo, fun y hy => ?_, hWw, ?_⟩
  · have hyw : y ∈ wide ((σ.p i).1 j) := by
      refine ⟨lt_of_lt_of_le (by norm_num) hy.1, ?_⟩
      rcases hy.2 with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    rw [hW]
    exact ⟨hyw, target_symm g.tube hT (node_mem_target hg hΩ j b hy)⟩
  · refine contDiffOn_ptLog hg j hWo (hf.mono hWw) (hh.mono hWw)
      (fun y _ => hclose _) (fun y hy => ?_)
    rw [hW] at hy
    exact hy.2

/-- All jets of the transported field tend to zero near any point of a collar. -/
theorem collar_jetNull {I : Context} {g : G I} (hg : g.Good) (σ : Seq g)
    (hconv : Tendsto σ.tuple atTop (𝓝 g.D.S.center))
    (hmod : ∀ᶠ i in atTop, (σ.tuple i).IsModuliPoint g.D.S.input) (j : Fin g.D.N) (b : Bool)
    {z0 : PlaneCoord} (hz0 : 0 ≤ z0 1) :
    ∃ r > (0:ℝ), JetNull atTop (fun i => g.neckField (σ.p i) (sfield σ i) j b) (ball z0 r) := by
  have hT := hg.2.2.2.1
  have h0Ω := zero_mem_dom hg
  have hy1c : Continuous fun y : PlaneCoord => y 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  obtain ⟨κ, hκdef⟩ : ∃ κ : g.D.P × PlaneCoord → g.D.S.P.T,
      κ = fun q => (g.c.pair q.1 j (box (q.1.1 j) b q.2)).val := ⟨_, rfl⟩
  obtain ⟨W0, hW0def⟩ : ∃ W0 : Set (g.D.P × PlaneCoord),
      W0 = {q | q.1 ∈ g.D.Ω ∧ -1/4 < q.2 1 ∧ ‖q.1.1 j‖ * Real.exp (q.2 1) < 1} := ⟨_, rfl⟩
  have hac : Continuous fun q : g.D.P × PlaneCoord => q.1.1 j :=
    (continuous_apply j).comp (continuous_fst.comp continuous_fst)
  have hW0 : IsOpen W0 := by
    rw [hW0def]
    refine ((isOpen_dom hg).preimage continuous_fst).inter (IsOpen.inter ?_ ?_)
    · exact isOpen_lt continuous_const (hy1c.comp continuous_snd)
    · exact isOpen_lt (hac.norm.mul (Real.continuous_exp.comp (hy1c.comp continuous_snd)))
        continuous_const
  have hbox : ContDiffOn ℝ ∞ (fun q : g.D.P × PlaneCoord => (q.1, box (q.1.1 j) b q.2)) W0 := by
    have ha : ContDiff ℝ ∞ fun q : g.D.P × PlaneCoord => q.1.1 j :=
      (contDiff_apply ℝ ℂ j).comp (contDiff_fst.comp contDiff_fst)
    have hd : ContDiff ℝ ∞ fun q : g.D.P × PlaneCoord => disc q.2 :=
      contDiff_disc.comp contDiff_snd
    have hq : ContDiff ℝ ∞ fun q : g.D.P × PlaneCoord => q.1.1 j / disc q.2 := by
      simp only [div_eq_mul_inv]
      exact ha.mul (hd.inv fun q => disc_ne_zero q.2)
    refine (contDiff_fst.prod ?_).contDiffOn
    cases b
    · exact hq.prod hd
    · exact hd.prod hq
  have hκ : ContMDiffOn 𝓘(ℝ, g.D.P × PlaneCoord)
      𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ)) ∞ κ W0 := by
    have hpair := (hg.2.2.1.1 j).2
    rw [hκdef]
    refine hpair.comp (contMDiffOn_iff_contDiffOn.2 hbox) (fun q hq => ?_)
    rw [hW0def] at hq
    exact ⟨hq.1, box_mem_two b hq.2.1 hq.2.2⟩
  have hwide : ∀ q ∈ W0, q.2 ∈ wide (q.1.1 j) := by
    intro q hq
    rw [hW0def] at hq
    refine ⟨hq.2.1, ?_⟩
    by_cases ha : q.1.1 j = 0
    · exact Or.inl ha
    · have := lt_length_of_norm ha hq.2.2
      exact Or.inr (by linarith)
  have hpos : ∀ q ∈ W0, (g.c.endPt q.1 j b q.2).val = κ q := by
    intro q hq
    have hΩ : q.1 ∈ g.D.Ω := by
      rw [hW0def] at hq
      exact hq.1
    have he : g.c.endPt q.1 j b q.2 = g.c.pair q.1 j (box (q.1.1 j) b q.2) :=
      (((((hg.2.2.1.2 q.1 hΩ).2.2 j).2.2.2 b).2 q.2 (hwide q hq)).1)
    rw [hκdef]
    exact congrArg Subtype.val he
  have h00 : ((0 : g.D.P), z0) ∈ W0 := by
    rw [hW0def]
    refine ⟨h0Ω, lt_of_lt_of_le (by norm_num) hz0, ?_⟩
    show ‖(0 : g.D.P).1 j‖ * Real.exp (z0 1) < 1
    rw [show (0 : g.D.P).1 j = 0 from rfl, norm_zero, zero_mul]
    exact one_pos
  have hreg : κ (0, z0) ∈ g.D.reg := by
    rw [← hpos _ h00]
    exact (((((hg.2.2.1.2 0 h0Ω).2.2 j).2.2.2 b).2 z0 (hwide _ h00)).2.1)
  obtain ⟨s, hsdef⟩ : ∃ s : Set PlaneCoord, s = {y | -1/4 < y 1 ∧ y 1 < z0 1 + 1} := ⟨_, rfl⟩
  have hs : IsOpen s := by
    rw [hsdef]
    exact (isOpen_lt continuous_const hy1c).inter (isOpen_lt hy1c continuous_const)
  have hz0s : z0 ∈ s := by
    rw [hsdef]
    exact ⟨lt_of_lt_of_le (by norm_num) hz0, lt_add_one _⟩
  have hu : ∀ᶠ i in atTop, ∀ z ∈ s,
      g.u (σ.p i) (g.c.endPt (σ.p i) j b z) = g.u 0 (g.c.endPt 0 j b z) := by
    filter_upwards [σ.hΩ, σ.hp.eventually (length_large g j (z0 1 + 2))] with i hΩ hl z hz
    rw [hsdef] at hz
    refine collar_u hg hΩ j b hz.1 ?_
    rcases hl with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith [hz.2])
  obtain ⟨ρ, hρ, hρs, -, -, hsrc0, hsrc, hsm, hjb, hclose⟩ :=
    patch_data hg σ hconv hmod (fun p y => g.c.endPt p j b y) κ hW0 hκ hpos h00 hreg hs hz0s hu
  obtain ⟨u0, hu0def⟩ : ∃ u0 : PlaneCoord → I.X,
      u0 = fun y => g.u 0 (g.c.endPt 0 j b y) := ⟨_, rfl⟩
  obtain ⟨φ, hφdef⟩ : ∃ φ : PartialHomeomorph I.X I.V, φ = chartAt I.V (u0 z0) := ⟨_, rfl⟩
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, I.V) ∞ I.X := by
    rw [hφdef]
    exact IsManifold.subset_maximalAtlas (chart_mem_atlas I.V (u0 z0))
  have hchart : chartAt I.V (g.u 0 (g.c.endPt 0 j b z0)) = φ := by
    rw [hφdef, hu0def]
  have hsrc0' : ∀ z ∈ ball z0 ρ, u0 z ∈ φ.source := by
    intro z hz
    rw [← hchart, hu0def]
    exact hsrc0 z hz
  have hsrc' : ∀ᶠ i in atTop, ∀ z ∈ ball z0 ρ,
      σ.map i (g.c.endPt (σ.p i) j b z) ∈ φ.source := by
    rw [← hchart]
    exact hsrc
  obtain ⟨h, hhdef⟩ : ∃ h : ℕ → PlaneCoord → I.V,
      h = fun i z => φ (σ.map i (g.c.endPt (σ.p i) j b z)) := ⟨_, rfl⟩
  obtain ⟨h0, hh0def⟩ : ∃ h0 : PlaneCoord → I.V, h0 = fun z => φ (u0 z) := ⟨_, rfl⟩
  have hhd : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (h i) (ball z0 ρ) := by
    rw [hhdef, ← hchart]
    exact hsm
  have hhb : JetBounded atTop h (ball z0 ρ) := by
    rw [hhdef, ← hchart]
    exact hjb
  have hc0 : ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ z ∈ ball z0 ρ, ‖h i z - h0 z‖ ≤ ε := by
    rw [hhdef, hh0def, hu0def, ← hchart]
    exact hclose
  have hball : ball z0 ρ ⊆ wide ((0 : g.D.P).1 j) := by
    intro z hz
    have hz' := hρs hz
    rw [hsdef] at hz'
    exact ⟨hz'.1, Or.inl rfl⟩
  have hu0 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞ u0 (wide ((0 : g.D.P).1 j)) := by
    have hu' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞
        (fun z : g.D.Riem 0 => g.u 0 ((g.D.norm 0).ν z)) := (hg.2.2.2.2.1.2.2 0 h0Ω).1
    have hcyl : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (g.c.cyl 0 j b)
        (wide ((0 : g.D.P).1 j)) := ((((hg.2.2.1.2 0 h0Ω).2.2 j).2.2.2 b)).1
    rw [hu0def]
    exact hu'.comp_contMDiffOn hcyl
  have hu0c : ContinuousOn u0 (ball z0 ρ) := hu0.continuousOn.mono hball
  obtain ⟨U, hUdef⟩ : ∃ U : Set (PlaneCoord × I.V), U = (ball z0 ρ ×ˢ φ.target) ∩
      (fun q => (u0 q.1, φ.symm q.2)) ⁻¹'
        (g.tube.target ∩ (fun w => (w.1, g.node j)) ⁻¹' g.tube.target) := ⟨_, rfl⟩
  have hUo : IsOpen U := by
    have hA : IsOpen (ball z0 ρ ×ˢ φ.target) := isOpen_ball.prod φ.open_target
    have hc : ContinuousOn (fun q : PlaneCoord × I.V => (u0 q.1, φ.symm q.2))
        (ball z0 ρ ×ˢ φ.target) :=
      (hu0c.comp continuousOn_fst fun q hq => hq.1).prod
        (φ.continuousOn_symm.comp continuousOn_snd fun q hq => hq.2)
    rw [hUdef]
    exact hc.isOpen_inter_preimage hA ((tube_open g.tube hT).inter
      ((tube_open g.tube hT).preimage (continuous_fst.prod_mk continuous_const)))
  obtain ⟨Gf, hGdef⟩ : ∃ Gf : PlaneCoord × I.V → I.R, Gf = fun q => g.nodeFrame j
      (g.tube.pt (u0 q.1) (g.node j) (g.tube.log (u0 q.1) (φ.symm q.2))) := ⟨_, rfl⟩
  have hG : ContDiffOn ℝ ∞ Gf U := by
    have hf1 : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.V) 𝓘(ℝ, I.V) ∞
        (fun q : PlaneCoord × I.V => u0 q.1) U := by
      refine hu0.comp contDiff_fst.contMDiff.contMDiffOn (fun q hq => ?_)
      rw [hUdef] at hq
      exact hball hq.1.1
    have hf2 : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.V) 𝓘(ℝ, I.V) ∞
        (fun q : PlaneCoord × I.V => φ.symm q.2) U := by
      refine (contMDiffOn_symm_of_mem_maximalAtlas hφ).comp
        contDiff_snd.contMDiff.contMDiffOn (fun q hq => ?_)
      rw [hUdef] at hq
      exact hq.1.2
    rw [hGdef]
    refine contDiffOn_ptLog hg j hUo hf1 hf2 (fun q hq => ?_) (fun q hq => ?_)
    · rw [hUdef] at hq
      exact hq.2.1
    · rw [hUdef] at hq
      exact hq.2.2
  have hz0b : z0 ∈ ball z0 ρ := mem_ball_self hρ
  have hh0c : ContinuousAt h0 z0 := by
    rw [hh0def]
    exact ContinuousAt.comp (g := φ) (φ.continuousAt (hsrc0' z0 hz0b))
      (hu0c.continuousAt (isOpen_ball.mem_nhds hz0b))
  have hmem : (z0, h0 z0) ∈ U := by
    have hl : φ.symm (h0 z0) = u0 z0 := by
      rw [hh0def]
      exact φ.left_inv (hsrc0' z0 hz0b)
    have hn : (g.node j, u0 z0) ∈ g.tube.target := by
      rw [hu0def]
      exact node_mem_target hg h0Ω j b ⟨hz0, Or.inl rfl⟩
    rw [hUdef]
    refine ⟨⟨hz0b, ?_⟩, ?_, ?_⟩
    · show h0 z0 ∈ φ.target
      rw [hh0def]
      exact φ.map_source (hsrc0' z0 hz0b)
    · show (u0 z0, φ.symm (h0 z0)) ∈ g.tube.target
      rw [hl]
      exact (tube_zero g.tube hT _).2.1
    · show (u0 z0, g.node j) ∈ g.tube.target
      exact target_symm g.tube hT hn
  have hzero : ∀ᶠ w in 𝓝 z0, Gf (w, h0 w) = 0 := by
    filter_upwards [isOpen_ball.mem_nhds hz0b] with w hw
    rw [hGdef, hh0def]
    show g.nodeFrame j (g.tube.pt (u0 w) (g.node j)
      (g.tube.log (u0 w) (φ.symm (φ (u0 w))))) = 0
    rw [φ.left_inv (hsrc0' w hw), (tube_zero g.tube hT _).2.2, LinearEquiv.map_zero,
      LinearEquiv.map_zero]
  obtain ⟨r, hr, hnull⟩ := jetNull_graph hUo hG hh0c hmem hzero hρ hhd hhb hc0
  refine ⟨min r ρ, lt_min hr hρ, ?_⟩
  have hnull' : JetNull atTop (fun i w => Gf (w, h i w)) (ball z0 (min r ρ)) := fun m ε hε =>
    (hnull m ε hε).mono fun i hi w hw => hi w (ball_subset_ball (min_le_left _ _) hw)
  refine JetNull.congr' isOpen_ball hnull' ?_
  filter_upwards [hsrc', hu] with i hi hui z hz
  have hz' : z ∈ ball z0 ρ := ball_subset_ball (min_le_right _ _) hz
  have e : g.u (σ.p i) (g.c.endPt (σ.p i) j b z) = u0 z := by
    rw [hu0def]
    exact hui z (hρs hz')
  rw [hGdef, hhdef]
  show g.nodeFrame j (g.tube.pt (u0 z) (g.node j)
      (g.tube.log (u0 z) (φ.symm (φ (σ.map i (g.c.endPt (σ.p i) j b z)))))) =
    g.nodeFrame j (g.tube.pt (g.u (σ.p i) (g.c.endPt (σ.p i) j b z)) (g.node j)
      (g.tube.log (g.u (σ.p i) (g.c.endPt (σ.p i) j b z))
        (σ.map i (g.c.endPt (σ.p i) j b z))))
  rw [φ.left_inv (hi z hz'), e]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails
