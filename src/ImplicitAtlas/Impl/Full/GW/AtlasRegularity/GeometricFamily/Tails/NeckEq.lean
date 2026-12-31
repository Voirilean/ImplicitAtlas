import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails.Patch

/-!
# The equation for the actual map on a neck

Far from both ends of a neck the curve is close to a node, so the perturbation vanishes there and
the actual map lies in a chart around the image of the node. In that chart it solves the
homogeneous Cauchy-Riemann equation `∂_t β = 2π J(β) ∂_s β`.
-/

noncomputable section

open Set Filter Metric Bundle MeasureTheory
open scoped Topology Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.FibreChart
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails

local instance neckManifold (I : Context) : IsManifold 𝓘(ℝ, I.V) ∞ I.X := I.J.ac.manifold

local instance neckFinite (I : Context) : FiniteDimensional ℝ I.V := I.J.ac.finite

theorem norm_disc (y : PlaneCoord) : ‖disc y‖ = Real.exp (-y 1) := by
  have h : Complex.normSq (disc y) = Real.exp (-y 1) * Real.exp (-y 1) := by
    have h0 : (disc y).re = Real.exp (-y 1) * Real.cos (2 * Real.pi * y 0) := by
      show endToDisc y 0 = _
      simp [endToDisc]
    have h1 : (disc y).im = -(Real.exp (-y 1) * Real.sin (2 * Real.pi * y 0)) := by
      show endToDisc y 1 = _
      simp [endToDisc]
    rw [Complex.normSq_apply, h0, h1]
    have := Real.cos_sq_add_sin_sq (2 * Real.pi * y 0)
    linear_combination (Real.exp (-y 1)) ^ 2 * this
  rw [Complex.norm_eq_abs, Complex.abs_apply, h]
  exact Real.sqrt_mul_self (Real.exp_pos _).le

theorem disc_ne_zero (y : PlaneCoord) : disc y ≠ 0 := by
  rw [← norm_pos_iff, norm_disc]
  exact Real.exp_pos _

theorem isOpen_wide (a : ℂ) : IsOpen (wide a) := by
  have hc : Continuous fun y : PlaneCoord => y 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  by_cases ha : a = 0
  · have : wide a = {y : PlaneCoord | -1/4 < y 1} := by
      ext y
      exact ⟨fun h => h.1, fun h => ⟨h, Or.inl ha⟩⟩
    exact (congrArg IsOpen this).mpr (isOpen_lt continuous_const hc)
  · have : wide a = {y : PlaneCoord | -1/4 < y 1} ∩ {y | y 1 < 6 * length a + 1/4} := by
      ext y
      exact ⟨fun h => ⟨h.1, h.2.resolve_left ha⟩, fun h => ⟨h.1, Or.inr h.2⟩⟩
    exact (congrArg IsOpen this).mpr
      ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const))

/-- The part of a neck at distance more than `T` from both of its ends. -/
def neckReg (a : ℂ) (T : ℝ) : Set PlaneCoord :=
  {y | T < y 1 ∧ (a = 0 ∨ y 1 < 6 * length a - T)}

theorem isOpen_neckReg (a : ℂ) (T : ℝ) : IsOpen (neckReg a T) := by
  have hc : Continuous fun y : PlaneCoord => y 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  refine (isOpen_lt continuous_const hc).inter ?_
  by_cases ha : a = 0
  · have : {y : PlaneCoord | a = 0 ∨ y 1 < 6 * length a - T} = univ :=
      eq_univ_of_forall fun _ => Or.inl ha
    exact (congrArg IsOpen this).mpr isOpen_univ
  · have : {y : PlaneCoord | a = 0 ∨ y 1 < 6 * length a - T} = {y | y 1 < 6 * length a - T} := by
      ext y
      exact ⟨fun h => h.resolve_left ha, Or.inr⟩
    exact (congrArg IsOpen this).mpr (isOpen_lt hc continuous_const)

theorem neckReg_subset_wide {a : ℂ} {T : ℝ} (hT : 0 ≤ T) : neckReg a T ⊆ wide a := by
  intro y hy
  have h1 := hy.1
  refine ⟨by linarith, ?_⟩
  rcases hy.2 with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

theorem ann_mono' {a : ℂ} {r r' : ℝ} (h : r ≤ r') : ann a r ⊆ ann a r' :=
  fun _ hz => ⟨hz.1, hz.2.1.trans_le h, hz.2.2.trans_le h⟩

theorem box_mem_ann_true {a : ℂ} {T : ℝ} {y : PlaneCoord} (hy : y ∈ neckReg a T) :
    box a true y ∈ ann a (Real.exp (-T)) := by
  have hd := disc_ne_zero y
  have h1 := hy.1
  show disc y * (a / disc y) = a ∧ ‖disc y‖ < Real.exp (-T) ∧ ‖a / disc y‖ < Real.exp (-T)
  refine ⟨mul_div_cancel₀ a hd, ?_, ?_⟩
  · rw [norm_disc]
    exact Real.exp_lt_exp.2 (by linarith)
  · rw [norm_div, norm_disc]
    by_cases ha : a = 0
    · rw [ha, norm_zero, zero_div]
      exact Real.exp_pos _
    · have h : y 1 < 6 * length a - T := hy.2.resolve_left ha
      have hn : ‖a‖ = Real.exp (-(6 * length a)) := by
        have e : 6 * length a = -Real.log ‖a‖ := by unfold length; ring
        rw [e, neg_neg, Real.exp_log (norm_pos_iff.2 ha)]
      rw [hn, ← Real.exp_sub]
      exact Real.exp_lt_exp.2 (by linarith)

theorem box_mem_ann {a : ℂ} {T : ℝ} {y : PlaneCoord} (hy : y ∈ neckReg a T) (b : Bool) :
    box a b y ∈ ann a (Real.exp (-T)) := by
  cases b with
  | true => exact box_mem_ann_true hy
  | false =>
    obtain ⟨h1, h2, h3⟩ := box_mem_ann_true hy
    exact ⟨(mul_comm _ _).trans h1, h3, h2⟩

/-- Points of the plumbing collars close to the node stay in a given neighbourhood of it. -/
theorem near_pair {I : Context} {g : G I} (hg : g.Good) (j : Fin g.D.N) {U : Set g.D.S.P.T}
    (hU : IsOpen U) (hn : (g.c.pair 0 j 0).val ∈ U) :
    ∃ r > (0:ℝ), ∀ᶠ p in 𝓝 (0 : g.D.P), p ∈ g.D.Ω → ∀ w ∈ ann (p.1 j) r,
      (g.c.pair p j w).val ∈ U := by
  have hc := (hg.2.2.1.1 j).2.continuousOn
  have h0 : ((0 : ℂ), (0 : ℂ)) ∈ ann ((0 : g.D.P).1 j) 2 := by
    have h := side_mem true (c := 0) (by rw [norm_zero]; exact zero_le_one)
    rw [side_zero] at h
    exact h
  have h := (hc ((0 : g.D.P), ((0 : ℂ), (0 : ℂ))) ⟨zero_mem_dom hg, h0⟩).preimage_mem_nhdsWithin
    (hU.mem_nhds hn)
  obtain ⟨V, hVo, hV0, hV⟩ := mem_nhdsWithin.1 h
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (hVo.mem_nhds hV0)
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 hB
  refine ⟨min r 1, lt_min hr one_pos, ?_⟩
  filter_upwards [hA] with p hp hpΩ w hw
  have hwB : w ∈ B := by
    refine hrB ?_
    rw [mem_ball]
    show dist w ((0 : ℂ), (0 : ℂ)) < r
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
    exact max_lt (hw.2.1.trans_le (min_le_left _ _)) (hw.2.2.trans_le (min_le_left _ _))
  have hw2 : w ∈ ann (p.1 j) 2 :=
    ann_mono' ((min_le_right _ _).trans one_le_two) hw
  exact hV ⟨hAB (mk_mem_prod hp hwB), hpΩ, hw2⟩

theorem eventually_tube_exp {I : Context} (T : Tube I) (hT : T.Good) (x : I.X) {W : Set I.X}
    (hW : IsOpen W) (hx : x ∈ W) : ∀ᶠ v : I.V in 𝓝 0, T.exp x v ∈ W := by
  letI := I.J.ac.manifold
  have h0 := tube_zero T hT x
  obtain ⟨hso, -, hexp, -, -, hzero, -, -⟩ := hT
  have hmk : Continuous fun v : I.V => (⟨x, v⟩ : I.TX) :=
    (FiberBundle.totalSpaceMk_isInducing I.V (TangentSpace 𝓘(ℝ, I.V)) x).continuous
  have hS : IsOpen {v : I.V | (⟨x, v⟩ : I.TX) ∈ T.source} := hso.preimage hmk
  have hc : ContinuousOn (fun v : I.V => T.exp x v)
      {v : I.V | (⟨x, v⟩ : I.TX) ∈ T.source} :=
    hexp.continuousOn.comp hmk.continuousOn (fun v hv => hv)
  have hat : ContinuousAt (fun v : I.V => T.exp x v) 0 :=
    hc.continuousAt (hS.mem_nhds (hzero x).1)
  refine hat.eventually (hW.mem_nhds ?_)
  show T.exp x 0 ∈ W
  rw [h0.1]
  exact hx

/-- On the part of the plumbing collars close to the node the preglued map is close to the image
of the node. -/
theorem neck_u {I : Context} {g : G I} (hg : g.Good) (j : Fin g.D.N) {W : Set I.X}
    (hW : IsOpen W) (hn : g.node j ∈ W) :
    ∃ T0 : ℝ, 1/4 ≤ T0 ∧ ∀ p ∈ g.D.Ω, ∀ w ∈ ann (p.1 j) (Real.exp (-T0)), w ≠ 0 →
      g.u p (g.c.pair p j w) ∈ W := by
  have hec : ∀ᶠ v : I.V in 𝓝 0, g.tube.exp (g.node j) v ∈ W :=
    eventually_tube_exp g.tube hg.2.2.2.1 (g.node j) hW hn
  obtain ⟨ε, hε, hεW⟩ := Metric.eventually_nhds_iff.1 hec
  have hF : ∀ b : Bool, ∀ᶠ c : ℂ in 𝓝 0, ‖chartF g j b c‖ < ε := by
    intro b
    have h := tendsto_chartF hg j b (c := fun c : ℂ => c) (l := 𝓝 0) tendsto_id
    filter_upwards [h.eventually (ball_mem_nhds 0 hε)] with c hc
    rwa [dist_zero_right] at hc
  obtain ⟨δ, hδ, hδF⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hF)
  refine ⟨max (1/4) (-Real.log δ), le_max_left _ _, ?_⟩
  intro p hp w hw hw0
  obtain ⟨b, hb0, hle⟩ := exists_sel hw0
  have h14 : Real.exp (-max (1/4) (-Real.log δ)) ≤ Real.exp (-1/4) := by
    refine Real.exp_le_exp.2 ?_
    have := le_max_left (1/4 : ℝ) (-Real.log δ)
    linarith
  have hδ' : Real.exp (-max (1/4) (-Real.log δ)) ≤ δ := by
    have h := le_max_right (1/4 : ℝ) (-Real.log δ)
    refine (Real.exp_le_exp.2 ?_).trans_eq (Real.exp_log hδ)
    linarith
  have hsel : ‖sel b w‖ < δ := by
    refine lt_of_lt_of_le ?_ hδ'
    cases b
    exacts [hw.2.2, hw.2.1]
  obtain ⟨κ, hκ0, hκ1, -, hu, -⟩ := neck_point hg hp j b (ann_mono' h14 hw) hb0 hle
  rw [hu]
  refine hεW ?_
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hκ0]
  refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hκ1) ?_
  exact hδF (by rwa [dist_zero_right]) b

/-- On the part of the plumbing collars close to the node the actual maps are close to the image
of the node. -/
theorem neck_map {I : Context} {g : G I} (hg : g.Good) (σ : Seq g)
    (hconv : Tendsto σ.tuple atTop (𝓝 g.D.S.center)) (j : Fin g.D.N) {W : Set I.X}
    (hW : IsOpen W) (hn : g.node j ∈ W) :
    ∃ T0 : ℝ, 1/4 ≤ T0 ∧ ∀ᶠ i in atTop, ∀ w ∈ ann ((σ.p i).1 j) (Real.exp (-T0)), w ≠ 0 →
      σ.map i (g.c.pair (σ.p i) j w) ∈ W := by
  haveI := I.M.hausdorff
  haveI := I.M.compact
  obtain ⟨C, hC, hCc, hCW⟩ := exists_mem_nhds_isClosed_subset (hW.mem_nhds hn)
  obtain ⟨T0, hT0, hu⟩ := neck_u hg j (W := interior C) isOpen_interior
    (mem_interior_iff_mem_nhds.2 hC)
  have hcl : closure (interior C) ⊆ W := (closure_minimal interior_subset hCc).trans hCW
  refine ⟨T0, hT0, ?_⟩
  have hO : IsOpen (W ×ˢ W ∪ (closure (interior C))ᶜ ×ˢ (univ : Set I.X)) :=
    (hW.prod hW).union (isClosed_closure.isOpen_compl.prod isOpen_univ)
  have hdiag : ∀ x : I.X, (x, x) ∈ W ×ˢ W ∪ (closure (interior C))ᶜ ×ˢ (univ : Set I.X) := by
    intro x
    by_cases hx : x ∈ W
    · exact Or.inl ⟨hx, hx⟩
    · exact Or.inr ⟨fun h => hx (hcl h), mem_univ _⟩
  filter_upwards [eventually_close hg σ hconv hO hdiag, σ.hΩ] with i hi hΩ w hw hw0
  have h1 := hu (σ.p i) hΩ w hw hw0
  rcases hi (g.c.pair (σ.p i) j w) with h2 | h2
  · exact h2.2
  · exact absurd (subset_closure h1) h2.1

/-- Where the perturbation vanishes, the actual map written in a target chart solves the
homogeneous equation in neck coordinates. -/
theorem neck_chart {I : Context} {g : G I} (hg : g.Good) (σ : Seq g) (j : Fin g.D.N)
    (b : Bool) (φ : PartialHomeomorph I.X I.V) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, I.V) ∞ I.X) :
    ∃ U : Set g.D.S.P.T, IsOpen U ∧ (∀ q, q ∉ g.D.reg → q ∈ U) ∧
      ∀ i, σ.p i ∈ g.D.Ω → (σ.tuple i).IsModuliPoint g.D.S.input →
        ∀ R : Set PlaneCoord, IsOpen R → R ⊆ wide ((σ.p i).1 j) →
          (∀ y ∈ R, (g.c.endPt (σ.p i) j b y).val ∈ U ∧
            σ.map i (g.c.endPt (σ.p i) j b y) ∈ φ.source) →
          ContDiffOn ℝ ∞ (fun y => φ (σ.map i (g.c.endPt (σ.p i) j b y))) R ∧
          ∀ y ∈ R,
            fderiv ℝ (fun y => φ (σ.map i (g.c.endPt (σ.p i) j b y))) y (planeDir 0) =
              (2 * Real.pi) • chartJ I.J φ (φ (σ.map i (g.c.endPt (σ.p i) j b y)))
                (fderiv ℝ (fun y => φ (σ.map i (g.c.endPt (σ.p i) j b y))) y
                  (planeDir 1)) := by
  obtain ⟨U, hUo, hUc, hUz⟩ := g.D.S.lam.zero_near_nodes
  refine ⟨U, hUo, fun q hq => hUc hq, ?_⟩
  intro i hΩ hm R hRo hRw hR
  obtain ⟨hx, hs, -, -, -, -, heq⟩ := hm
  have hs' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞
      (fun z : g.D.Riem (σ.p i) => σ.map i ((g.D.norm (σ.p i)).ν z)) := hs
  have hcylb := (((hg.2.2.1.2 (σ.p i) hΩ).2.2 j).2.2.2 b)
  have hcyl : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (g.c.cyl (σ.p i) j b)
      (wide ((σ.p i).1 j)) := hcylb.1
  have hsm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞
      (fun y => φ (σ.map i (g.c.endPt (σ.p i) j b y))) R :=
    (contMDiffOn_of_mem_maximalAtlas hφ).comp
      (hs'.comp_contMDiffOn (hcyl.mono hRw)) (fun y hy => (hR y hy).2)
  refine ⟨contMDiffOn_iff_contDiffOn.1 hsm, fun y hy => ?_⟩
  obtain ⟨-, -, hrest⟩ := hcylb.2 y (hRw hy)
  have hd := hrest.2.1
  let Z : g.D.Riem (σ.p i) := g.c.cyl (σ.p i) j b y
  let x : I.X := σ.map i ((g.D.norm (σ.p i)).ν Z)
  let Jx : I.V →L[ℝ] I.V := I.J.ac.endo x
  let du : ℂ →L[ℝ] I.V := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V)
    (fun z : g.D.Riem (σ.p i) => σ.map i ((g.D.norm (σ.p i)).ν z)) Z
  let dc : PlaneCoord →L[ℝ] ℂ :=
    mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl (σ.p i) j b) y
  let dφ : I.V →L[ℝ] I.V := mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) φ x
  let w1 : ℂ := dc (planeDir 1)
  let jw : ℂ := (g.D.norm (σ.p i)).surface.j Z w1
  have hd' : dc (planeDir 0) = (2 * Real.pi) • jw := hd
  have hxs : x ∈ φ.source := (hR y hy).2
  have hmd_c : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl (σ.p i) j b) y :=
    (hcyl.contMDiffAt ((isOpen_wide _).mem_nhds (hRw hy))).mdifferentiableAt
      (by exact_mod_cast le_top)
  have hmd_u : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V)
      (fun z : g.D.Riem (σ.p i) => σ.map i ((g.D.norm (σ.p i)).ν z)) Z :=
    (hs' Z).mdifferentiableAt (by exact_mod_cast le_top)
  have hmd_φ : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) φ x :=
    ((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_source.mem_nhds hxs)).mdifferentiableAt (by exact_mod_cast le_top)
  have hf : fderiv ℝ (fun y => φ (σ.map i (g.c.endPt (σ.p i) j b y))) y =
      dφ.comp (du.comp dc) := by
    rw [← mfderiv_eq_fderiv]
    change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V)
      (φ ∘ (fun z : g.D.Riem (σ.p i) => σ.map i ((g.D.norm (σ.p i)).ν z)) ∘
        g.c.cyl (σ.p i) j b) y = _
    rw [mfderiv_comp y hmd_φ (hmd_u.comp y hmd_c), mfderiv_comp y hmd_u hmd_c]
    rfl
  have hU : ((g.D.norm (σ.p i)).ν Z).val ∈ U := (hR y hy).1
  have hL : ∀ w : ℂ, (show I.V from g.D.S.lam.pullback (σ.param i) (g.D.base (σ.p i))
      (fun a => (σ.pts i a).1) (fun a => ⟨hx a, (σ.pts i a).2⟩) Z x w) = 0 := by
    intro w
    unfold AN.NodalPerturbation.pullback
    dsimp only
    split
    · refine (DFunLike.congr_fun (hUz _ _ ?_ x) _).trans rfl
      exact hU
    · rfl
  have hres : (1 / 2 : ℝ) • (du w1 + Jx (du jw)) +
      (show I.V from g.D.S.lam.pullback (σ.param i) (g.D.base (σ.p i))
        (fun a => (σ.pts i a).1) (fun a => ⟨hx a, (σ.pts i a).2⟩) Z x w1) = 0 :=
    heq Z w1
  rw [hL, add_zero, smul_eq_zero] at hres
  have h1 : du w1 = -(Jx (du jw)) :=
    eq_neg_of_add_eq_zero_left (hres.resolve_left (by norm_num))
  have h2 : du jw = Jx (du w1) := by
    rw [h1, map_neg, show Jx (Jx (du jw)) = -(du jw) from I.J.ac.sq x (du jw), neg_neg]
  have hf0 : fderiv ℝ (fun y => φ (σ.map i (g.c.endPt (σ.p i) j b y))) y (planeDir 0) =
      dφ (du (dc (planeDir 0))) := by
    rw [hf]
    rfl
  have hf1 : fderiv ℝ (fun y => φ (σ.map i (g.c.endPt (σ.p i) j b y))) y (planeDir 1) =
      dφ (du w1) := by
    rw [hf]
    rfl
  have hJ : chartJ I.J φ (φ x) (dφ (du w1)) = dφ (Jx (du w1)) :=
    chartJ_mfderiv I.J φ hφ hxs (du w1)
  show fderiv ℝ (fun y => φ (σ.map i (g.c.endPt (σ.p i) j b y))) y (planeDir 0) =
    (2 * Real.pi) • chartJ I.J φ (φ x)
      (fderiv ℝ (fun y => φ (σ.map i (g.c.endPt (σ.p i) j b y))) y (planeDir 1))
  rw [hf0, hf1, hJ, hd', _root_.map_smul, _root_.map_smul, h2]

/-- The actual maps on the neck, far from both ends, written in a chart around the image of the
node. -/
theorem neck_data {I : Context} {g : G I} (hg : g.Good) (σ : Seq g)
    (hconv : Tendsto σ.tuple atTop (𝓝 g.D.S.center))
    (hmod : ∀ᶠ i in atTop, (σ.tuple i).IsModuliPoint g.D.S.input) (j : Fin g.D.N)
    {η : ℝ} (hη : 0 < η) :
    ∃ T0 : ℝ, 1 ≤ T0 ∧ ∀ᶠ i in atTop,
      ContDiffOn ℝ ∞ (fun y => chartAt I.V (g.node j)
        (σ.map i (g.c.endPt (σ.p i) j b y))) (neckReg ((σ.p i).1 j) T0) ∧
      (∀ y ∈ neckReg ((σ.p i).1 j) T0,
        σ.map i (g.c.endPt (σ.p i) j b y) ∈ (chartAt I.V (g.node j)).source ∧
        ‖chartAt I.V (g.node j) (σ.map i (g.c.endPt (σ.p i) j b y)) -
          chartAt I.V (g.node j) (g.node j)‖ < η) ∧
      ∀ y ∈ neckReg ((σ.p i).1 j) T0,
        fderiv ℝ (fun y => chartAt I.V (g.node j)
          (σ.map i (g.c.endPt (σ.p i) j b y))) y (planeDir 0) =
        (2 * Real.pi) • chartJ I.J (chartAt I.V (g.node j))
          (chartAt I.V (g.node j) (σ.map i (g.c.endPt (σ.p i) j b y)))
          (fderiv ℝ (fun y => chartAt I.V (g.node j)
            (σ.map i (g.c.endPt (σ.p i) j b y))) y (planeDir 1)) := by
  obtain ⟨φ, hφdef⟩ : ∃ φ : PartialHomeomorph I.X I.V, φ = chartAt I.V (g.node j) := ⟨_, rfl⟩
  rw [← hφdef]
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, I.V) ∞ I.X := by
    rw [hφdef]
    exact IsManifold.subset_maximalAtlas (chart_mem_atlas I.V (g.node j))
  have hxn : g.node j ∈ φ.source := by
    rw [hφdef]
    exact mem_chart_source I.V (g.node j)
  have hW : IsOpen (φ.source ∩ φ ⁻¹' ball (φ (g.node j)) η) :=
    φ.isOpen_inter_preimage isOpen_ball
  obtain ⟨T1, -, hmap⟩ := neck_map hg σ hconv j hW ⟨hxn, mem_ball_self hη⟩
  obtain ⟨U, hUo, hUc, hchart⟩ := neck_chart hg σ j b φ hφ
  have hUn : (g.c.pair 0 j 0).val ∈ U :=
    hUc _ (((hg.2.2.1.2 0 (zero_mem_dom hg)).1 (g.c.pair 0 j 0)).2 ⟨j, rfl, rfl⟩)
  obtain ⟨r, hr, hnear⟩ := near_pair hg j hUo hUn
  have hT0 : (1:ℝ) ≤ max (max 1 T1) (-Real.log r) :=
    (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨max (max 1 T1) (-Real.log r), hT0, ?_⟩
  have h1 : Real.exp (-max (max 1 T1) (-Real.log r)) ≤ Real.exp (-T1) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    exact (le_max_right _ _).trans (le_max_left _ _)
  have h2 : Real.exp (-max (max 1 T1) (-Real.log r)) ≤ r := by
    have h := le_max_right (max 1 T1) (-Real.log r)
    refine (Real.exp_le_exp.2 ?_).trans_eq (Real.exp_log hr)
    linarith
  filter_upwards [hmap, σ.hp.eventually hnear, σ.hΩ, hmod] with i hmapi hneari hΩ hm
  have hreg : ∀ y ∈ neckReg ((σ.p i).1 j) (max (max 1 T1) (-Real.log r)),
      (g.c.endPt (σ.p i) j b y).val ∈ U ∧
      σ.map i (g.c.endPt (σ.p i) j b y) ∈ φ.source ∩ φ ⁻¹' ball (φ (g.node j)) η := by
    intro y hy
    have hyw := neckReg_subset_wide (zero_le_one.trans hT0) hy
    have he : g.c.endPt (σ.p i) j b y =
        g.c.pair (σ.p i) j (box ((σ.p i).1 j) b y) :=
      (((((hg.2.2.1.2 (σ.p i) hΩ).2.2 j).2.2.2 b).2 y hyw).1)
    have hw := box_mem_ann hy b
    rw [he]
    refine ⟨hneari hΩ _ (ann_mono' h2 hw), hmapi _ (ann_mono' h1 hw) fun h => ?_⟩
    cases b
    · exact disc_ne_zero y (congrArg Prod.snd h)
    · exact disc_ne_zero y (congrArg Prod.fst h)
  have h := hchart i hΩ hm _ (isOpen_neckReg _ _) (neckReg_subset_wide (zero_le_one.trans hT0))
    (fun y hy => ⟨(hreg y hy).1, (hreg y hy).2.1⟩)
  refine ⟨h.1, fun y hy => ⟨(hreg y hy).2.1, ?_⟩, h.2⟩
  have h3 := (hreg y hy).2.2
  rwa [mem_preimage, mem_ball, dist_eq_norm] at h3

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails
