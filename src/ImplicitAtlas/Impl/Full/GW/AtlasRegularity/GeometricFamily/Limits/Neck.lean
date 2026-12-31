import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits.Apply

/-! The equation on the necks, and the limit of solutions is a solution. -/

noncomputable section
open MeasureTheory Filter Metric Set
open scoped Manifold Topology ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.AtlasFamily

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits

variable {I : Context} {g : G I} {w : W g}

local instance vfinNeck (I : Context) : FiniteDimensional ℝ I.V := I.J.ac.finite

local instance manifoldNeck (I : Context) : IsManifold 𝓘(ℝ,I.V) ∞ I.X := I.J.ac.manifold

local instance manifoldOneNeck (I : Context) : IsManifold 𝓘(ℝ,I.V) 1 I.X :=
  IsManifold.of_le (I := 𝓘(ℝ,I.V)) (M := I.X) (m := 1) (n := ∞) (WithTop.coe_le_coe.2 le_top)

theorem flat_eq5 (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (j : Fin g.D.N) (b : Bool)
    (y : PlaneCoord) (h1 : p.1 j ≠ 0 → y 1 ≤ 5 * length (p.1 j)) :
    g.flat p j b (y 1, y 0) = nearScale g p j y • g.old j b (y 1, y 0) := by
  unfold G.flat nearScale
  dsimp only
  by_cases ha : p.1 j = 0
  · rw [if_pos ha, if_pos ha, one_smul]
  have hL := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have h5 : ((y 1, y 0) : ℝ × ℝ).1 ≤ 5 * length (p.1 j) := h1 ha
  rw [if_neg ha, if_neg ha, pregluedBubbleMap_eq_flattened_left h5]
  dsimp only
  by_cases hc1 : y 1 ≤ length (p.1 j) - 1
  · rw [if_pos hc1, g.blend.one_of_one_le _ (by linarith), one_smul]
  rw [if_neg hc1]
  by_cases hc2 : y 1 ≤ length (p.1 j)
  · rw [if_pos hc2]; rfl
  rw [if_neg hc2, g.blend.zero_of_nonpos _ (by linarith), zero_smul]

theorem abs_coord_le (z : PlaneCoord) (i : Fin 2) : |z i| ≤ ‖z‖ := by
  have h := Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k => ‖z k‖ ^ 2)
    (fun k _ => sq_nonneg ‖z k‖) (Finset.mem_univ i))
  rw [Real.sqrt_sq (norm_nonneg _), ← EuclideanSpace.norm_eq, Real.norm_eq_abs] at h
  exact h

theorem window_coord {y0 y : PlaneCoord} (hy : y ∈ ball y0 (min (y0 1 / 2) (1/2))) :
    y0 1 / 2 < y 1 ∧ y 1 < y0 1 + 1/2 := by
  rw [mem_ball_iff_norm] at hy
  have h2 := abs_coord_le (y - y0) 1
  have h3 : (y - y0) 1 = y 1 - y0 1 := rfl
  rw [h3] at h2
  have h4 := abs_le.1 h2
  have h5 := lt_of_lt_of_le hy (min_le_left _ _)
  have h6 := lt_of_lt_of_le hy (min_le_right _ _)
  constructor <;> linarith [h4.1, h4.2]

theorem contDiff_disc : ContDiff ℝ ∞ disc := by
  rw [funext disc_eq_exp]
  have h : ∀ i : Fin 2, ContDiff ℝ ∞ (fun y : PlaneCoord => (y i : ℂ)) := fun i =>
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact ((h 1).neg.sub ((contDiff_const.mul (h 0)).mul contDiff_const)).cexp

theorem contMDiff_fibre (x : I.X) :
    ContMDiff 𝓘(ℝ,I.V) 𝓘(ℝ,I.V).tangent ∞ (fun v : I.V => (⟨x, v⟩ : I.TX)) := by
  intro v0
  set e := trivializationAt I.V (TangentSpace 𝓘(ℝ,I.V)) x
  have hb : x ∈ e.baseSet := mem_baseSet_trivializationAt I.V (TangentSpace 𝓘(ℝ,I.V)) x
  refine (Bundle.contMDiffAt_totalSpace _ _).2 ⟨contMDiffAt_const, ?_⟩
  let L : I.V →L[ℝ] I.V :=
    LinearMap.toContinuousLinearMap (e.continuousLinearMapAt ℝ x).toLinearMap
  have h : (fun v : I.V => (e (⟨x, v⟩ : I.TX)).2) = fun v => L v := by
    funext v
    exact triv_apply (E := I.V) (Y := I.X) (x0 := x) (y := x) hb v
  change ContMDiffAt 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) ∞ (fun v : I.V => (e (⟨x, v⟩ : I.TX)).2) v0
  rw [h]
  exact L.contDiff.contMDiff.contMDiffAt

theorem contMDiffOn_fibre {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] (x : I.X)
    {f : EM → I.V} {s : Set EM} (hs : IsOpen s)
    (h : ContMDiffOn 𝓘(ℝ,EM) 𝓘(ℝ,I.V).tangent ∞ (fun m => (⟨x, f m⟩ : I.TX)) s) :
    ContMDiffOn 𝓘(ℝ,EM) 𝓘(ℝ,I.V) ∞ f s := by
  intro m hm
  set e := trivializationAt I.V (TangentSpace 𝓘(ℝ,I.V)) x
  have hb : x ∈ e.baseSet := mem_baseSet_trivializationAt I.V (TangentSpace 𝓘(ℝ,I.V)) x
  let L : I.V →L[ℝ] I.V := LinearMap.toContinuousLinearMap (e.symmL ℝ x).toLinearMap
  have h2 := ((Bundle.contMDiffAt_totalSpace _ _).1 (h.contMDiffAt (hs.mem_nhds hm))).2
  refine ((L.contDiff.contMDiff.contMDiffAt.comp m h2).congr_of_eventuallyEq
    (Eventually.of_forall fun m' => ?_)).contMDiffWithinAt
  change f m' = L ((e (⟨x, f m'⟩ : I.TX)).2)
  rw [triv_apply (E := I.V) (Y := I.X) (x0 := x) (y := x) hb (f m')]
  exact (e.symmL_continuousLinearMapAt hb (f m')).symm

/-- A window around a point of the near half on which every collar is in its flattened
range, with a converging cut-off parameter. -/
theorem Data.neck_window (hg : g.Good) {C R : ℝ} (d : Data w C R) (j : Fin g.D.N)
    {y0 : PlaneCoord} (h0 : 0 < y0 1)
    (h1 : d.q.1 j ≠ 0 → y0 1 ≤ 3 * length (d.q.1 j)) :
    ∃ (σ : ℕ → ℝ) (σ0 : ℝ), Tendsto σ atTop (𝓝 σ0) ∧
      (∀ᶠ n in atTop, ∀ y ∈ ball y0 (min (y0 1 / 2) (1/2)),
        0 ≤ y 1 ∧ ((d.p n).1 j ≠ 0 → y 1 ≤ 5 * length ((d.p n).1 j)) ∧
          nearScale g (d.p n) j y = g.blend.χ (σ n - y 1)) ∧
      ∀ y ∈ ball y0 (min (y0 1 / 2) (1/2)),
        0 ≤ y 1 ∧ (d.q.1 j ≠ 0 → y 1 ≤ 5 * length (d.q.1 j)) ∧
          nearScale g d.q j y = g.blend.χ (σ0 - y 1) := by
  by_cases ha : d.q.1 j = 0
  · refine ⟨fun _ => y0 1 + 2, y0 1 + 2, tendsto_const_nhds, ?_, ?_⟩
    · have hz : Tendsto (fun n => (d.p n).1 j) atTop (𝓝 0) := by
        have := d.tendsto_coord j
        rwa [ha] at this
      filter_upwards [eventually_le_length hz (y0 1 + 2)] with n hn y hy
      obtain ⟨hy1, hy2⟩ := window_coord hy
      refine ⟨by linarith, fun h => ?_, ?_⟩
      · have := hn h; linarith
      · rw [g.blend.one_of_one_le (y0 1 + 2 - y 1) (by linarith)]
        unfold nearScale
        split_ifs with h
        · rfl
        · exact g.blend.one_of_one_le _ (by have := hn h; linarith)
    · intro y hy
      obtain ⟨hy1, hy2⟩ := window_coord hy
      refine ⟨by linarith, fun h => absurd ha h, ?_⟩
      rw [g.blend.one_of_one_le (y0 1 + 2 - y 1) (by linarith)]
      exact if_pos ha
  · have hL := Data.four_lt_length hg d.baseq.mem ha
    have hlim : Tendsto (fun n => length ((d.p n).1 j)) atTop (𝓝 (length (d.q.1 j))) :=
      (continuousAt_length ha).tendsto.comp (d.tendsto_coord j)
    refine ⟨fun n => length ((d.p n).1 j), length (d.q.1 j), hlim, ?_, ?_⟩
    · filter_upwards [(d.tendsto_coord j).eventually_ne ha,
        hlim.eventually (eventually_gt_nhds
          (by linarith : length (d.q.1 j) - 1/6 < length (d.q.1 j)))] with n hn hl y hy
      obtain ⟨hy1, hy2⟩ := window_coord hy
      have := h1 ha
      exact ⟨by linarith, fun _ => by linarith, if_neg hn⟩
    · intro y hy
      obtain ⟨hy1, hy2⟩ := window_coord hy
      have := h1 ha
      exact ⟨by linarith, fun _ => by linarith, if_neg ha⟩

/-- The limit satisfies the equation on the near half of every collar. -/
theorem Data.neck_solves (hg : g.Good) {C R : ℝ} (d : Data w C R)
    (hn : ∀ n, PtsOK w (d.p n) (d.ξ n)) (hq : PtsOK w d.q d.η)
    (hx : ∀ n i, (w.pts (d.p n) (d.ξ n) i).val ∈ g.D.reg)
    (hx0 : ∀ i, (w.pts d.q d.η i).val ∈ g.D.reg)
    (heq : ∀ n z, ((g.D.norm (d.p n)).ν z).val ∈ g.D.reg → SolvesAt w (d.p n) (d.ξ n) (hx n) z)
    (j : Fin g.D.N) (b : Bool) (y0 : PlaneCoord) (h0y : 0 < y0 1)
    (h1 : d.q.1 j ≠ 0 → y0 1 ≤ 3 * length (d.q.1 j)) :
    SolvesAt w d.q d.η hx0 (g.c.cyl d.q j b y0) := by
  have hT := hg.2.2.2.1
  have hPre := hg.2.2.2.2.1
  have hval : ∀ (a : ℂ), (a ≠ 0 → 4 < length a) → ∀ s : ℝ, 0 ≤ s →
      (a ≠ 0 → s ≤ 5 * length a) → valid a s := by
    intro a hL s hs0 h5
    refine ⟨hs0, ?_⟩
    by_cases ha : a = 0
    · exact Or.inl ha
    have := hL ha
    have := h5 ha
    exact Or.inr (by linarith)
  have hcyl : ∀ p ∈ g.D.Ω, ∀ y ∈ wide (p.1 j),
      MDifferentiableAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (g.c.cyl p j b) y ∧
        Function.Bijective (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (g.c.cyl p j b) y) := by
    intro p hp y hy
    have h := ((hg.2.2.1.2 p hp).2.2 j).2.2.2 b
    exact ⟨(h.1.contMDiffAt ((isOpen_wide _).mem_nhds hy)).mdifferentiableAt
      (by exact_mod_cast le_top), (h.2 y hy).2.2.1⟩
  have hvq : valid (d.q.1 j) (y0 1) := by
    refine hval _ (Data.four_lt_length hg d.baseq.mem) _ h0y.le (fun ha => ?_)
    have := h1 ha
    have := Data.four_lt_length hg d.baseq.mem ha
    linarith
  have hy0w : y0 ∈ wide (d.q.1 j) := valid_mem_wide hvq
  -- the chart of the total space
  let Φ : g.D.P × PlaneCoord → g.D.S.P.T := fun t =>
    (g.c.pair t.1 j (box (t.1.1 j) b t.2)).val
  let O : Set (g.D.P × PlaneCoord) := {t | t.1 ∈ g.D.Ω ∧ -(1/4) < t.2 1 ∧
    ‖t.1.1 j‖ * Real.exp (t.2 1) < Real.exp (1/4)}
  have hc1 : Continuous fun t : g.D.P × PlaneCoord => t.2 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd
  have hca : Continuous fun t : g.D.P × PlaneCoord => t.1.1 j :=
    (continuous_apply j).comp (continuous_fst.comp continuous_fst)
  have hO : IsOpen O := ((base_open hg).preimage continuous_fst).inter
    ((isOpen_lt continuous_const hc1).inter
      (isOpen_lt (hca.norm.mul (Real.continuous_exp.comp hc1)) continuous_const))
  have hbox : ContDiff ℝ ∞ (fun t : g.D.P × PlaneCoord => (t.1, box (t.1.1 j) b t.2)) := by
    have ha : ContDiff ℝ ∞ (fun t : g.D.P × PlaneCoord => t.1.1 j) :=
      contDiff_pi.1 (contDiff_fst.comp contDiff_fst) j
    have hd : ContDiff ℝ ∞ (fun t : g.D.P × PlaneCoord => disc t.2) :=
      contDiff_disc.comp contDiff_snd
    have hqt : ContDiff ℝ ∞ (fun t : g.D.P × PlaneCoord => t.1.1 j / disc t.2) := by
      simp only [div_eq_mul_inv]
      exact ha.mul (hd.inv fun t => disc_ne_zero _)
    refine contDiff_fst.prod ?_
    unfold box
    cases b
    · simp only [Bool.false_eq_true, if_false]
      exact hqt.prod hd
    · simp only [if_true]
      exact hd.prod hqt
  have hΦ : ContMDiffOn 𝓘(ℝ,g.D.P × PlaneCoord)
      𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)) ∞ Φ O := by
    refine (hg.2.2.1.1 j).2.comp hbox.contMDiff.contMDiffOn (fun t ht => ⟨ht.1, ?_⟩)
    have n1 : ‖disc t.2‖ < 2 := by
      rw [norm_disc]
      refine lt_trans (Real.exp_lt_exp.2 ?_) exp_quarter_lt_two
      linarith [ht.2.1]
    have n2 : ‖t.1.1 j / disc t.2‖ < 2 := by
      rw [norm_div, norm_disc, Real.exp_neg, div_inv_eq_mul]
      exact lt_trans ht.2.2 exp_quarter_lt_two
    exact box_mem b n1 n2
  have h0 : (d.q, y0) ∈ O := by
    refine ⟨d.baseq.mem, by change -(1/4) < y0 1; linarith, ?_⟩
    change ‖d.q.1 j‖ * Real.exp (y0 1) < Real.exp (1/4)
    by_cases ha : d.q.1 j = 0
    · rw [ha, norm_zero, zero_mul]; exact Real.exp_pos _
    · have hL := Data.four_lt_length hg d.baseq.mem ha
      have h3 := h1 ha
      rw [norm_eq_exp_length ha, ← Real.exp_add]
      exact Real.exp_lt_exp.2 (by linarith)
  have hreg : Φ (d.q, y0) ∈ g.D.reg := by
    have := ((((hg.2.2.1.2 d.q d.baseq.mem).2.2 j).2.2.2 b).2 y0 hy0w).2.1
    rw [endPt_eq hg d.baseq.mem j b hy0w] at this
    exact this
  obtain ⟨σ, σ0, hσ, hwn, hw0⟩ := d.neck_window hg j h0y h1
  have hr : 0 < min (y0 1 / 2) (1/2 : ℝ) := lt_min (by linarith) (by norm_num)
  -- the map in frame coordinates
  let node : I.X := g.node j
  let f1 : ℝ × PlaneCoord × I.R → I.X := fun t => g.u 0 (g.c.endPt 0 j b t.2.1)
  let V1 : Set (ℝ × PlaneCoord × I.R) := {t | -(1/4) < t.2.1 1}
  have hV1 : IsOpen V1 := isOpen_lt continuous_const
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      (continuous_fst.comp continuous_snd))
  have hu0 : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) ∞ (fun z => g.u 0 ((g.D.norm 0).ν z)) :=
    (hPre.2.2 0 (base_zero hg)).1
  have hf1 : ContMDiffOn 𝓘(ℝ,ℝ × PlaneCoord × I.R) 𝓘(ℝ,I.V) ∞ f1 V1 := by
    refine hu0.comp_contMDiffOn
      ((((hg.2.2.1.2 0 (base_zero hg)).2.2 j).2.2.2 b).1.comp
        (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffOn (fun t ht => ?_))
    have h' : -(1/4 : ℝ) < t.2.1 1 := ht
    exact ⟨by change -1/4 < t.2.1 1; linarith, Or.inl rfl⟩
  let V2 : Set (ℝ × PlaneCoord × I.R) := V1 ∩ (fun t => (node, f1 t)) ⁻¹' g.tube.target
  have hV2 : IsOpen V2 :=
    (continuousOn_const.prod hf1.continuousOn).isOpen_inter_preimage hV1 hT.2.1
  have g1 : ContMDiffOn 𝓘(ℝ,ℝ × PlaneCoord × I.R) 𝓘(ℝ,I.V).tangent ∞
      (fun t => (⟨node, g.tube.log node (f1 t)⟩ : I.TX)) V2 :=
    hT.2.2.2.1.comp ((contMDiffOn_const.prod_mk hf1).mono inter_subset_left) (fun t ht => ht.2)
  have hlogs : ContMDiffOn 𝓘(ℝ,ℝ × PlaneCoord × I.R) 𝓘(ℝ,I.V) ∞
      (fun t => (g.tube.log node (f1 t) : I.V)) V2 := contMDiffOn_fibre node hV2 g1
  let sc : ℝ × PlaneCoord × I.R → I.V := fun t =>
    g.blend.χ (t.1 - t.2.1 1) • (g.tube.log node (f1 t) : I.V)
  have hscal : ContDiff ℝ ∞ (fun t : ℝ × PlaneCoord × I.R => g.blend.χ (t.1 - t.2.1 1)) :=
    g.blend.smooth.comp (contDiff_fst.sub
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp
        (contDiff_fst.comp contDiff_snd)))
  have hsc : ContMDiffOn 𝓘(ℝ,ℝ × PlaneCoord × I.R) 𝓘(ℝ,I.V) ∞ sc V2 :=
    (hscal.contDiffOn.smul hlogs.contDiffOn).contMDiffOn
  have g2 : ContMDiffOn 𝓘(ℝ,ℝ × PlaneCoord × I.R) 𝓘(ℝ,I.V).tangent ∞
      (fun t => (⟨node, sc t⟩ : I.TX)) V2 := (contMDiff_fibre node).comp_contMDiffOn hsc
  let V3 : Set (ℝ × PlaneCoord × I.R) :=
    V2 ∩ (fun t => (⟨node, sc t⟩ : I.TX)) ⁻¹' g.tube.source
  have hV3 : IsOpen V3 := g2.continuousOn.isOpen_inter_preimage hV2 hT.1
  let X : ℝ × PlaneCoord × I.R → I.X := fun t => g.tube.exp node (sc t)
  have hXs : ContMDiffOn 𝓘(ℝ,ℝ × PlaneCoord × I.R) 𝓘(ℝ,I.V) ∞ X V3 :=
    hT.2.2.1.comp (g2.mono inter_subset_left) (fun t ht => ht.2)
  let Ls : I.R →L[ℝ] I.V := LinearMap.toContinuousLinearMap (g.nodeFrame j).symm.toLinearMap
  have g3 : ContMDiff 𝓘(ℝ,ℝ × PlaneCoord × I.R) 𝓘(ℝ,I.V).tangent ∞
      (fun t : ℝ × PlaneCoord × I.R => (⟨node, Ls t.2.2⟩ : I.TX)) :=
    (contMDiff_fibre node).comp (Ls.contDiff.comp (contDiff_snd.comp contDiff_snd)).contMDiff
  let Wt : ℝ × PlaneCoord × I.R → I.TX := fun t => ⟨X t, g.tube.pt node (X t) (Ls t.2.2)⟩
  have hW : ContMDiffOn 𝓘(ℝ,ℝ × PlaneCoord × I.R) 𝓘(ℝ,I.V).tangent ∞ Wt V3 :=
    hT.2.2.2.2.1.comp ((g3.contMDiffOn).prod_mk hXs) (fun t ht => (hT.2.2.2.2.2.2.1 _ ht.2).1)
  let V4 : Set (ℝ × PlaneCoord × I.R) := V3 ∩ Wt ⁻¹' g.tube.source
  have hV4 : IsOpen V4 := hW.continuousOn.isOpen_inter_preimage hV3 hT.1
  let K : ℝ × PlaneCoord × I.R → I.X := fun t => g.tube.exp (Wt t).1 (Wt t).2
  have hK : ContMDiffOn 𝓘(ℝ,ℝ × PlaneCoord × I.R) 𝓘(ℝ,I.V) ∞ K V4 :=
    hT.2.2.1.comp (hW.mono inter_subset_left) (fun t ht => ht.2)
  have hscv : ∀ p ∈ g.D.Ω, ∀ (s : ℝ) (y : PlaneCoord) (c : I.R),
      (p.1 j ≠ 0 → y 1 ≤ 5 * length (p.1 j)) → nearScale g p j y = g.blend.χ (s - y 1) →
      sc (s, y, c) = g.flat p j b (y 1, y 0) := by
    intro p hp s y c h5 hs
    have e : (g.tube.log node (g.u 0 (g.c.endPt 0 j b y)) : I.V) = g.old j b (y 1, y 0) := by
      change _ = g.tube.log (g.node j) (g.u 0 (g.c.endPt 0 j b (plane (y 1) (y 0))))
      rw [plane_coords]
    change g.blend.χ (s - y 1) • (g.tube.log node (g.u 0 (g.c.endPt 0 j b y)) : I.V) = _
    rw [e, ← hs, flat_eq5 hg hp j b y h5]
  have hid : ∀ p ∈ g.D.Ω, ∀ (v : g.Field p) (s : ℝ) (y : PlaneCoord), 0 ≤ y 1 →
      (p.1 j ≠ 0 → y 1 ≤ 5 * length (p.1 j)) → nearScale g p j y = g.blend.χ (s - y 1) →
      Wt (s, y, g.neckField p v j b y)
        = ⟨g.u p (g.c.endPt p j b y), v (g.c.endPt p j b y)⟩ := by
    intro p hp v s y h00 h5 hs
    have hv := hval _ (Data.four_lt_length hg hp) _ h00 h5
    have hXv : X (s, y, g.neckField p v j b y) = g.u p (g.c.endPt p j b y) := by
      change g.tube.exp node (sc (s, y, g.neckField p v j b y)) = _
      rw [hscv p hp s y _ h5 hs]
      exact (neck_value hg hp j b y hv).1.symm
    change (⟨X (s, y, g.neckField p v j b y),
      g.tube.pt node (X (s, y, g.neckField p v j b y))
        ((g.nodeFrame j).symm (g.neckField p v j b y))⟩ : I.TX) = _
    rw [hXv, fld_of_neck hg hp j b v y hv]
  have h0U : (σ0, y0, g.neckField d.q (w.fld d.q d.η) j b y0) ∈ V4 := by
    have hw := hw0 y0 (mem_ball_self hr)
    have hm1 : (σ0, y0, g.neckField d.q (w.fld d.q d.η) j b y0) ∈ V1 := by
      change -(1/4) < y0 1
      linarith
    have hm2 : (σ0, y0, g.neckField d.q (w.fld d.q d.η) j b y0) ∈ V2 :=
      ⟨hm1, (neck_value hg (base_zero hg) j b y0 ⟨h0y.le, Or.inl rfl⟩).2.2.1⟩
    have hm3 : (σ0, y0, g.neckField d.q (w.fld d.q d.η) j b y0) ∈ V3 := by
      refine ⟨hm2, ?_⟩
      change (⟨node, sc (σ0, y0, g.neckField d.q (w.fld d.q d.η) j b y0)⟩ : I.TX)
        ∈ g.tube.source
      rw [hscv d.q d.baseq.mem σ0 y0 _ hw.2.1 hw.2.2]
      exact (neck_value hg d.baseq.mem j b y0 hvq).2.1
    refine ⟨hm3, ?_⟩
    change Wt (σ0, y0, g.neckField d.q (w.fld d.q d.η) j b y0) ∈ g.tube.source
    rw [hid d.q d.baseq.mem _ σ0 y0 hw.1 hw.2.1 hw.2.2]
    exact d.solq _
  have hb : ∀ᶠ n in atTop, Bounded2 (g.neckField (d.p n) (w.fld (d.p n) (d.ξ n)) j b)
      (ball y0 (min (y0 1 / 2) (1/2))) (C * R) := by
    filter_upwards [hwn] with n h
    refine ((d.bounded hg n).2 j b).mono (fun y hy => ?_) le_rfl
    have h' := h y hy
    exact hval _ (Data.four_lt_length hg (d.base n).mem) _ h'.1 h'.2.1
  have hpt : ∀ y ∈ ball y0 (min (y0 1 / 2) (1/2)),
      Tendsto (fun n => g.neckField (d.p n) (w.fld (d.p n) (d.ξ n)) j b y) atTop
        (𝓝 (g.neckField d.q (w.fld d.q d.η) j b y)) := by
    intro y hy
    refine d.neck_tendsto hg j b (hw0 y hy).1 (fun ha => ?_)
    have := (window_coord hy).2
    have := h1 ha
    linarith
  have hΦn : ∀ᶠ n in atTop, (fun y => Φ (d.p n, y)) =ᶠ[𝓝 y0]
      fun y => ((g.D.norm (d.p n)).ν (g.c.cyl (d.p n) j b y)).val := by
    filter_upwards [hwn] with n h
    filter_upwards [ball_mem_nhds y0 hr] with y hy
    have h' := h y hy
    exact congrArg Subtype.val (endPt_eq hg (d.base n).mem j b
      (valid_mem_wide (hval _ (Data.four_lt_length hg (d.base n).mem) _ h'.1 h'.2.1))).symm
  have hΦ0 : (fun y => Φ (d.q, y)) =ᶠ[𝓝 y0]
      fun y => ((g.D.norm d.q).ν (g.c.cyl d.q j b y)).val := by
    filter_upwards [ball_mem_nhds y0 hr] with y hy
    have h' := hw0 y hy
    exact congrArg Subtype.val (endPt_eq hg d.baseq.mem j b
      (valid_mem_wide (hval _ (Data.four_lt_length hg d.baseq.mem) _ h'.1 h'.2.1))).symm
  have hφ : ∀ᶠ n in atTop,
      MDifferentiableAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (g.c.cyl (d.p n) j b) y0 ∧
        Function.Surjective (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (g.c.cyl (d.p n) j b) y0) := by
    filter_upwards [hwn] with n h
    have h' := h y0 (mem_ball_self hr)
    have := hcyl _ (d.base n).mem y0
      (valid_mem_wide (hval _ (Data.four_lt_length hg (d.base n).mem) _ h'.1 h'.2.1))
    exact ⟨this.1, this.2.surjective⟩
  refine d.solves_of_chart hg hn hq hx hx0 heq (Φ := Φ) (O := O) hO hΦ (y0 := y0) h0 hreg
    (φ := fun n => g.c.cyl (d.p n) j b) (φ0 := g.c.cyl d.q j b) hφ
    (hcyl d.q d.baseq.mem y0 hy0w) hΦn hΦ0
    (P := fun n y => K (σ n, y, g.neckField (d.p n) (w.fld (d.p n) (d.ξ n)) j b y))
    (P0 := fun y => K (σ0, y, g.neckField d.q (w.fld d.q d.η) j b y))
    ?_ ?_ (fun c => tendsto_tangent_graph (K := K) hV4 hK hσ h0U hr hb hpt c)
    (((((hg.2.2.1.2 d.q d.baseq.mem).2.2 j).2.2.2 b).1).contMDiffAt
      ((isOpen_wide _).mem_nhds hy0w))
    (mdifferentiableAt_graph_limit (K := K) hV4 hK h0U hr hb hpt)
  · filter_upwards [hwn] with n h
    filter_upwards [ball_mem_nhds y0 hr] with y hy
    have h' := h y hy
    change g.tube.exp (Wt (σ n, y, g.neckField (d.p n) (w.fld (d.p n) (d.ξ n)) j b y)).1
      (Wt (σ n, y, g.neckField (d.p n) (w.fld (d.p n) (d.ξ n)) j b y)).2 = _
    rw [hid _ (d.base n).mem _ _ y h'.1 h'.2.1 h'.2.2]
    rfl
  · filter_upwards [ball_mem_nhds y0 hr] with y hy
    have h' := hw0 y hy
    change g.tube.exp (Wt (σ0, y, g.neckField d.q (w.fld d.q d.η) j b y)).1
      (Wt (σ0, y, g.neckField d.q (w.fld d.q d.η) j b y)).2 = _
    rw [hid _ d.baseq.mem _ _ y h'.1 h'.2.1 h'.2.2]
    rfl

/-- The limit of solutions is a solution. -/
theorem Data.equation (hg : g.Good) {C R : ℝ} (d : Data w C R)
    (hn : ∀ n, PtsOK w (d.p n) (d.ξ n)) (hq : PtsOK w d.q d.η)
    (hE : w.EquationAt d.q) (hEn : ∀ n, w.EquationAt (d.p n))
    (hsol : ∀ n, d.ξ n ∈ w.dom (d.p n) ∧ (w.f (d.p n)).F (d.ξ n) = 0)
    (hη : d.η ∈ w.dom d.q) : (w.f d.q).F d.η = 0 := by
  have h1 : ∀ n, ∃ hx : ∀ i, (w.pts (d.p n) (d.ξ n) i).val ∈ g.D.reg,
      ∀ z, ((g.D.norm (d.p n)).ν z).val ∈ g.D.reg → SolvesAt w (d.p n) (d.ξ n) hx z := by
    intro n
    have h := (hEn n).1 _ (hsol n).1
    rw [(hsol n).2] at h
    exact solves_of_zero h
  choose hx heq using h1
  obtain ⟨hx0, -, h3⟩ := hE.1 d.η hη
  have hform : w.form d.q ((w.f d.q).F d.η) = 0 := by
    funext z
    by_cases hz : ((g.D.norm d.q).ν z).val ∈ g.D.reg
    · have hs : SolvesAt w d.q d.η hx0 z := by
        rcases neck_cases hg d.baseq.mem _ hz with ⟨i, a, ha, e⟩ | ⟨j, b, y, hy0, hy3, e⟩
        · have e1 : (g.D.norm d.q).ν (g.c.patch d.q i a) = (g.D.norm d.q).ν z := e
          have e' : g.c.patch d.q i a = z :=
            (g.D.norm d.q).unique_lift _ _ (by rw [e1]; exact hz) e1
          rw [← e']
          exact d.core_solves hg hn hq hx hx0 heq i a ha
        · have e1 : (g.D.norm d.q).ν (g.c.cyl d.q j b y) = (g.D.norm d.q).ν z := e
          have e' : g.c.cyl d.q j b y = z :=
            (g.D.norm d.q).unique_lift _ _ (by rw [e1]; exact hz) e1
          rw [← e']
          exact d.neck_solves hg hn hq hx hx0 heq j b y hy0 hy3
      funext v
      exact (h3 z hz v).trans ((LinearEquiv.map_eq_zero_iff _).2 (hs v))
    · exact ((d.baseq.spaces.2.2.2.1 ((w.f d.q).F d.η)).1 z).2.1 hz
  exact d.baseq.spaces.2.2.2.2.2 (by rw [hform, map_zero])

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits
