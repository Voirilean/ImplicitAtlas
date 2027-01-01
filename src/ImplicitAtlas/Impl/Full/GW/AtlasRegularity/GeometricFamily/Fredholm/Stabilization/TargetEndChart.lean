import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular.NodeCoord
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.DiscDecay
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.RemDecay
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Local disc chart at a nodal end and `opDiscWord` smoothness

Proves:
1. `opDiscWord_contDiffOn_nat` and `partialWord_comp_disc_nat`: iterated derivatives of `f ∘ disc`
   on cylindrical ends pull back to `opDiscWord w f (disc y)`.
2. `exists_end_disc_chart`: at a nodal end (`p.1 j = 0`), inverting the branch coordinate from
   `exists_nodeCoordData` via the smooth inverse function theorem gives a local smooth disc
   parametrization `Ψ : ℂ → g.D.Riem p` with `g.c.cyl p j b y = Ψ (disc y)` for `y 1 > -log r`.
-/

noncomputable section

set_option maxHeartbeats 1500000

open scoped Manifold ContDiff Topology BigOperators
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
open Set Filter Topology Metric

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization

section TargetEndChart

variable {I : Context} {g : G I} {p : g.D.P}

private theorem smoothLocalInverse_complex (f : ℂ → ℂ) (a₀ : ℂ) (C : ℂ ≃L[ℝ] ℂ)
    (hd : HasFDerivAt f (C : ℂ →L[ℝ] ℂ) a₀)
    (hsm : ∀ᶠ z in 𝓝 a₀, ContDiffAt ℝ ∞ f z)
    (U : Set ℂ) (hU : U ∈ 𝓝 a₀) :
    ∃ e : PartialHomeomorph ℂ ℂ, a₀ ∈ e.source ∧ e.source ⊆ U ∧
      (⇑e = f) ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hfa := hsm.self_of_nhds
  have hstrict : HasStrictFDerivAt f (C : ℂ →L[ℝ] ℂ) a₀ := by
    have h := hfa.hasStrictFDerivAt (by norm_num)
    rwa [hd.fderiv] at h
  let e := hstrict.toPartialHomeomorph f
  have he : ⇑e = f := hstrict.toPartialHomeomorph_coe
  have ha : a₀ ∈ e.source := hstrict.mem_toPartialHomeomorph_source
  have hc : ContinuousAt (fderiv ℝ f) a₀ := (hfa.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hi : ∀ᶠ z in 𝓝 a₀, Function.Injective (fderiv ℝ f z) :=
    hc.preimage_mem_nhds ((ContinuousLinearMap.isOpen_injective (𝕜 := ℝ)).mem_nhds
      (show Function.Injective (fderiv ℝ f a₀) by rw [hd.fderiv]; exact C.injective))
  obtain ⟨W, hW, hWo, haW⟩ := _root_.mem_nhds_iff.mp (show
      {z | ContDiffAt ℝ ∞ f z ∧ Function.Injective (fderiv ℝ f z) ∧ z ∈ U} ∈ 𝓝 a₀ from
    hsm.and (hi.and hU))
  let r := e.restrOpen W hWo
  have hr : r.source = e.source ∩ W := e.restrOpen_source W hWo
  refine ⟨r, by rw [hr]; exact ⟨ha, haW⟩, fun z hz => (hW (show z ∈ W from (hr ▸ hz).2)).2.2,
    he, fun y hy => ?_⟩
  have hz : r.symm y ∈ r.source := r.map_target hy
  have hw : r.symm y ∈ W := (hr ▸ hz).2
  obtain ⟨hs, hi', _⟩ := hW hw
  have hsurj : Function.Surjective (fderiv ℝ f (r.symm y)).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi'
  let D : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ f (r.symm y)).toLinearMap
    ⟨hi', hsurj⟩).toContinuousLinearEquiv
  have hD : HasFDerivAt f (D : ℂ →L[ℝ] ℂ) (r.symm y) :=
    (hs.differentiableAt (by norm_num)).hasFDerivAt
  have hh : ⇑r = f := he
  exact (r.contDiffAt_symm hy (hh ▸ hD) (hh ▸ hs)).contDiffWithinAt

lemma opDiscWord_contDiffOn_nat {r : ℝ} {f : ℂ → ℝ} {n : ℕ}
    (hf : ContDiffOn ℝ (n : WithTop ℕ∞) f (ball 0 r)) :
    ∀ (w : List (Fin 2)), w.length ≤ n →
      ContDiffOn ℝ ((n - w.length : ℕ) : WithTop ℕ∞) (opDiscWord w f) (ball 0 r)
  | [], _ => by simpa [opDiscWord] using hf
  | d :: w, hw => by
    have hlen : w.length ≤ n := by simp at hw; omega
    have ih := opDiscWord_contDiffOn_nat hf w hlen
    have hsucc : ((n - w.length : ℕ) : WithTop ℕ∞) = ((n - (d :: w).length : ℕ) : WithTop ℕ∞) + 1 := by
      have h1 : n - w.length = (n - (d :: w).length) + 1 := by simp at hw ⊢; omega
      rw [h1]; push_cast; rfl
    rw [hsucc] at ih
    exact (ih.fderiv_of_isOpen isOpen_ball (by simp)).clm_apply
      ((contDiffOn_const.mul contDiffOn_id).of_le
        (WithTop.coe_le_coe.mpr (le_top : ((n - (d :: w).length : ℕ) : ℕ∞) ≤ ⊤)))

lemma partialWord_comp_disc_nat {r : ℝ} {f : ℂ → ℝ} {n : ℕ}
    (hf : ContDiffOn ℝ (n : WithTop ℕ∞) f (ball 0 r)) :
    ∀ (w : List (Fin 2)), w.length ≤ n → ∀ y : PlaneCoord, disc y ∈ ball 0 r →
      partialWord w (f ∘ disc) y = opDiscWord w f (disc y)
  | [], _, _, _ => rfl
  | d :: w, hw, y, hy => by
    have hlen : w.length ≤ n := by simp at hw; omega
    have hU : IsOpen (disc ⁻¹' ball 0 r) := isOpen_ball.preimage contDiff_disc.continuous
    have heq : partialWord w (f ∘ disc) =ᶠ[𝓝 y] (fun z => opDiscWord w f (disc z)) := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact partialWord_comp_disc_nat hf w hlen z hz
    have hfd_eq : fderiv ℝ (partialWord w (f ∘ disc)) y =
        fderiv ℝ (fun z => opDiscWord w f (disc z)) y := heq.fderiv_eq
    have hge1 : 1 ≤ n - w.length := by simp at hw; omega
    have hdiff_op : DifferentiableAt ℝ (opDiscWord w f) (disc y) :=
      ((opDiscWord_contDiffOn_nat hf w hlen).contDiffAt
        (isOpen_ball.mem_nhds hy)).differentiableAt (by exact_mod_cast hge1)
    have hcomp : HasFDerivAt (fun z => opDiscWord w f (disc z))
        ((fderiv ℝ (opDiscWord w f) (disc y)).comp (fderiv ℝ disc y)) y := by
      have h1 := hdiff_op.hasFDerivAt
      have h2 := hasFDerivAt_disc y
      rw [h2.fderiv]
      exact h1.comp y h2
    simp only [partialWord, opDiscWord, opDisc, hfd_eq, hcomp.fderiv,
      ContinuousLinearMap.comp_apply, fderiv_disc_planeDir]

/-- Local smooth disc parametrization `Ψ : ℂ → g.D.Riem p` of a nodal end `(j, b)` (`p.1 j = 0`),
satisfying `g.c.cyl p j b y = Ψ (disc y)` for `y 1 > -Real.log r`. -/
theorem exists_end_disc_chart (hg : g.Good) (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (ha : p.1 j = 0) (b : Bool) :
    ∃ (r : ℝ) (Ψ : ℂ → g.D.Riem p), 0 < r ∧ r ≤ 1 ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Ψ (ball 0 r) ∧
      (∀ z ∈ ball 0 r, (g.u p ((g.D.norm p).ν (Ψ z)), g.node j) ∈ g.tube.target) ∧
      (∀ y : PlaneCoord, -Real.log r < y 1 → g.c.cyl p j b y = Ψ (disc y)) := by
  letI := g.D.S.P.geom.total
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ (g.D.Riem p) := (g.D.norm p).surface.smooth
  haveI : CompactSpace (g.D.Riem p) := (g.D.norm p).surface.compact
  haveI : FirstCountableTopology (g.D.Riem p) := ⟨fun x => by
    rw [← (chartAt ℂ x).left_inv (mem_chart_source ℂ x),
      ← (chartAt ℂ x).symm.map_nhds_eq (mem_chart_target ℂ x)]
    infer_instance⟩
  haveI : T2Space g.D.S.P.T := by
    have ht2_prod : T2Space (g.D.S.P.T × I.X) := by
      let gm := g.D.S.input.graphMetric
      have h : @T2Space _ gm.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
        letI : MetricSpace (g.D.S.P.T × I.X) := gm.metric; infer_instance
      rwa [gm.compatible] at h
    refine ⟨fun a₁ a₂ hne => ?_⟩
    obtain ⟨U, V, hUo, hVo, haU, hbV, hdisj⟩ := t2_separation (x := (a₁, g.node j))
      (y := (a₂, g.node j)) fun h => hne (congrArg Prod.fst h)
    exact ⟨(fun t => (t, g.node j)) ⁻¹' U, (fun t => (t, g.node j)) ⁻¹' V,
      hUo.preimage (continuous_id.prod_mk continuous_const),
      hVo.preimage (continuous_id.prod_mk continuous_const), haU, hbV,
      hdisj.preimage _⟩
  let yn : ℕ → PlaneCoord := fun n => plane ((n : ℝ) + 1) 0
  have hyn_wide : ∀ n, yn n ∈ wide (p.1 j) := fun n =>
    ⟨by change -1 / 4 < (n : ℝ) + 1; linarith [Nat.cast_nonneg (α := ℝ) n], Or.inl ha⟩
  obtain ⟨z₀, -, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq (x := fun n => g.c.cyl p j b (yn n)) (fun _ => mem_univ _)
  have hdisc_tend : Tendsto (fun n => disc (yn (φ n))) atTop (𝓝 (0 : ℂ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : (fun n => ‖disc (yn (φ n))‖) = fun n => Real.exp (-((φ n : ℝ) + 1)) := by
      funext n; rw [norm_disc]; rfl
    rw [h1]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds))
  have hbox_tend : Tendsto (fun n => box 0 b (yn (φ n))) atTop (𝓝 (0 : ℂ × ℂ)) := by
    cases b
    · simpa [box] using tendsto_const_nhds.prod_mk_nhds hdisc_tend
    · simpa [box] using hdisc_tend.prod_mk_nhds tendsto_const_nhds
  have hpair_cont : ContinuousOn (fun z : ℂ × ℂ => (g.c.pair p j z).val) (ann 0 2) := by
    have hsm := (hg.2.2.1.1 j).2
    have hmaps : MapsTo (fun z : ℂ × ℂ => (p, z)) (ann 0 2)
        {t : g.D.P × (ℂ × ℂ) | t.1 ∈ g.D.Ω ∧ t.2 ∈ ann (t.1.1 j) 2} :=
      fun z hz => ⟨hp, by rwa [ha]⟩
    exact hsm.continuousOn.comp (continuousOn_const.prod continuousOn_id) hmaps
  have hbox_ann : ∀ n, box 0 b (yn (φ n)) ∈ ann 0 2 := fun n => by
    have hlt : ‖disc (yn (φ n))‖ < 2 := by
      rw [norm_disc]
      have h1 : -yn (φ n) 1 ≤ 0 := by change -((φ n : ℝ) + 1) ≤ 0; linarith
      calc Real.exp (-yn (φ n) 1) ≤ Real.exp 0 := Real.exp_le_exp.mpr h1
        _ = 1 := Real.exp_zero
        _ < 2 := by norm_num
    cases b <;> simp [box, ann, ← Complex.norm_eq_abs, hlt]
  have h0_ann : (0 : ℂ × ℂ) ∈ ann 0 2 := by simp [ann]
  have hval_tend1 : Tendsto (fun n => ((g.D.norm p).ν (g.c.cyl p j b (yn (φ n)))).val)
      atTop (𝓝 ((g.D.norm p).ν z₀).val) :=
    (continuous_subtype_val.comp (g.D.norm p).continuous).continuousAt.tendsto.comp hφ_tend
  have hval_tend2 : Tendsto (fun n => ((g.D.norm p).ν (g.c.cyl p j b (yn (φ n)))).val)
      atTop (𝓝 (g.c.pair p j 0).val) := by
    have heq : (fun n => ((g.D.norm p).ν (g.c.cyl p j b (yn (φ n)))).val) =
        fun n => (g.c.pair p j (box 0 b (yn (φ n)))).val := by
      funext n
      have hcyl := (((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 (yn (φ n)) (hyn_wide (φ n))
      rw [ha] at hcyl; exact congrArg Subtype.val hcyl.1
    rw [heq]
    exact (hpair_cont 0 h0_ann).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hbox_tend (Eventually.of_forall hbox_ann))
  have hν₀ : (g.D.norm p).ν z₀ = g.c.pair p j 0 :=
    Subtype.ext (tendsto_nhds_unique hval_tend1 hval_tend2)
  have hnotreg : ((g.D.norm p).ν z₀).val ∉ g.D.reg :=
    ((hg.2.2.1.2 p hp).1 ((g.D.norm p).ν z₀)).2 ⟨j, ha, hν₀⟩
  obtain ⟨d⟩ := exists_nodeCoordData hg hp hnotreg
  have hdj : d.j = j := by
    by_contra hne
    have hdisj := (hg.2.2.1.2 p hp).2.1 d.j j hne
    have hmem1 : (g.D.norm p).ν z₀ ∈ g.c.pair p d.j '' ann (p.1 d.j) 2 :=
      ⟨0, by rw [d.ha]; exact h0_ann, d.hν₀.symm⟩
    have hmem2 : (g.D.norm p).ν z₀ ∈ g.c.pair p j '' ann (p.1 j) 2 :=
      ⟨0, by rw [ha]; exact h0_ann, hν₀.symm⟩
    exact Set.disjoint_left.mp hdisj hmem1 hmem2
  let φ_c := extChartAt 𝓘(ℝ, ℂ) z₀
  have hdb : d.b = b := by
    have hsrc_ev : ∀ᶠ n in atTop, g.c.cyl p j b (yn (φ n)) ∈ φ_c.source ∧
        φ_c (g.c.cyl p j b (yn (φ n))) - φ_c z₀ ∈ ball 0 d.ρ := by
      have h1 : ∀ᶠ z in 𝓝 z₀, z ∈ φ_c.source :=
        (isOpen_extChartAt_source (I := 𝓘(ℝ, ℂ)) z₀).mem_nhds (mem_extChartAt_source z₀)
      have h2 : ∀ᶠ z in 𝓝 z₀, φ_c z - φ_c z₀ ∈ ball 0 d.ρ := by
        have hcont : ContinuousAt (fun z => φ_c z - φ_c z₀) z₀ :=
          (continuousAt_extChartAt (I := 𝓘(ℝ, ℂ)) z₀).sub continuousAt_const
        exact hcont.preimage_mem_nhds (isOpen_ball.mem_nhds (by simp [d.hρ_pos]))
      exact hφ_tend.eventually (h1.and h2)
    obtain ⟨n, hn_src, hn_ball⟩ := hsrc_ev.exists
    set wn := φ_c (g.c.cyl p j b (yn (φ n))) - φ_c z₀
    have hsym : φ_c.symm (wn + φ_c z₀) = g.c.cyl p j b (yn (φ n)) := by
      simp only [wn, sub_add_cancel]; exact φ_c.left_inv hn_src
    have h1 := d.hpair wn hn_ball
    rw [hsym, hdj] at h1
    have h2 := ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 (yn (φ n)) (hyn_wide (φ n))).1
    rw [ha] at h2
    have hxy_left := ((hg.2.2.1.2 p hp).2.2 j).2.2.1
    rw [ha] at hxy_left
    have hζ_ann : (if d.b then (d.ζ wn, (0 : ℂ)) else (0, d.ζ wn)) ∈ ann 0 2 := by
      have hlt : ‖d.ζ wn‖ < 2 := (d.hζ_lt_exp wn hn_ball).trans (by
        calc Real.exp (-1) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by norm_num)
          _ = 1 := Real.exp_zero
          _ < 2 := by norm_num)
      cases d.b <;> simp [ann, ← Complex.norm_eq_abs, hlt]
    have heq_xy : (if d.b then (d.ζ wn, (0 : ℂ)) else (0, d.ζ wn)) = box 0 b (yn (φ n)) := by
      have h := congrArg (fun q : g.D.C p => g.c.xy j q.val) (h1.symm.trans h2)
      dsimp only at h
      rwa [hxy_left _ hζ_ann, hxy_left _ (hbox_ann n)] at h
    have hdisc_ne : disc (yn (φ n)) ≠ 0 := by
      intro h0; have := norm_disc (yn (φ n)); rw [h0, norm_zero] at this
      exact (Real.exp_pos _).ne this
    cases hdb' : d.b <;> cases hb' : b <;> simp_all [box]
  have hζ_cd0 : ContDiffAt ℝ ∞ d.ζ 0 := d.hζ_sm.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self d.hρ_pos))
  have hζ_fd0 : HasFDerivAt d.ζ (fderiv ℝ d.ζ 0) 0 := (hζ_cd0.differentiableAt (by simp)).hasFDerivAt
  have hζ_inj : Function.Injective (fderiv ℝ d.ζ 0) := by
    intro v₁ v₂ hv_eq
    apply sub_eq_zero.mp
    set v := v₁ - v₂
    have hv : fderiv ℝ d.ζ 0 v = 0 := by rw [map_sub, hv_eq, sub_self]
    by_contra hv0
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have ho := hζ_fd0.isLittleO.bound (show 0 < d.c₁ / 2 by linarith [d.hc₁_pos])
    have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t • v ∈ ball (0 : ℂ) d.ρ ∧
        ‖d.ζ (t • v) - d.ζ 0 - fderiv ℝ d.ζ 0 (t • v)‖ ≤ (d.c₁ / 2) * ‖t • v‖ := by
      have hcont : ContinuousAt (fun t : ℝ => t • v) 0 := continuousAt_id.smul continuousAt_const
      refine Filter.inter_mem
        (hcont.preimage_mem_nhds (isOpen_ball.mem_nhds (by simp [mem_ball_zero_iff, d.hρ_pos]))) ?_
      have hho : ∀ᶠ w : ℂ in 𝓝 0, ‖d.ζ w - d.ζ 0 - fderiv ℝ d.ζ 0 w‖ ≤ (d.c₁ / 2) * ‖w‖ := by
        simpa [sub_zero] using ho
      exact hcont.preimage_mem_nhds (by simpa using hho)
    obtain ⟨δt, hδt_pos, hδt⟩ := Metric.mem_nhds_iff.mp hev
    set t := δt / 2 with ht_def
    have ht_pos : 0 < t := by positivity
    have ht_mem : t ∈ ball (0 : ℝ) δt := by
      rw [mem_ball_zero_iff, Real.norm_of_nonneg ht_pos.le, ht_def]; linarith
    obtain ⟨ht_ball, ht_bnd⟩ := hδt ht_mem
    have hfv : fderiv ℝ d.ζ 0 (t • v) = 0 := by rw [map_smul, hv, smul_zero]
    rw [d.hζ_zero, sub_zero, hfv, sub_zero] at ht_bnd
    have hlo := d.hζ_lower (t • v) ht_ball
    have htv_pos : 0 < ‖t • v‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]; positivity
    nlinarith [d.hc₁_pos]
  let C0 : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ d.ζ 0).toLinearMap hζ_inj).toContinuousLinearEquiv
  obtain ⟨e_inv, h0_src, hsrc_sub, he_coe, he_symm_cd⟩ :=
    smoothLocalInverse_complex d.ζ 0 C0 hζ_fd0
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self d.hρ_pos)) fun w hw =>
        d.hζ_sm.contDiffAt (isOpen_ball.mem_nhds hw))
      (ball 0 d.ρ) (isOpen_ball.mem_nhds (mem_ball_self d.hρ_pos))
  have h0_tgt : (0 : ℂ) ∈ e_inv.target := by
    rw [← d.hζ_zero, ← he_coe]; exact e_inv.map_source h0_src
  let Ψ : ℂ → g.D.Riem p := fun z => φ_c.symm (e_inv.symm z + φ_c z₀)
  have hΨ_md_tgt : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Ψ e_inv.target := by
    refine (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, ℂ)) z₀).comp
      ((contMDiffOn_iff_contDiffOn.mpr he_symm_cd).add contMDiffOn_const) fun z hz => ?_
    exact d.hφ_tgt (e_inv.symm z) (hsrc_sub (e_inv.map_target hz))
  have hΨ0 : Ψ 0 = z₀ := by
    have h1 : e_inv.symm 0 = 0 := by
      have := e_inv.left_inv h0_src; rwa [he_coe, d.hζ_zero] at this
    simp only [Ψ, h1, zero_add]; exact φ_c.left_inv (mem_extChartAt_source z₀)
  have hu0_eq : g.u p ((g.D.norm p).ν (Ψ 0)) = g.node j := by
    rw [hΨ0, hν₀]; exact ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).1 ha
  have h0_tube : (g.u p ((g.D.norm p).ν (Ψ 0)), g.node j) ∈ g.tube.target := by
    rw [hu0_eq]
    have h1 := (hg.2.2.2.1.2.2.2.2.2.1 (g.node j))
    have h2 := (hg.2.2.2.1.2.2.2.2.2.2.1 _ h1.1).1
    rwa [h1.2.1] at h2
  have htube_nhds : {z : ℂ | z ∈ e_inv.target ∧ (g.u p ((g.D.norm p).ν (Ψ z)), g.node j) ∈ g.tube.target} ∈ 𝓝 (0 : ℂ) := by
    have hu_cont : ContinuousAt (fun z => (g.u p ((g.D.norm p).ν (Ψ z)), g.node j)) 0 :=
      (((hg.2.2.2.2.1.2.2 p hp).1.contMDiffAt.comp 0
        (hΨ_md_tgt.contMDiffAt (e_inv.open_target.mem_nhds h0_tgt))).continuousAt).prod continuousAt_const
    exact Filter.inter_mem (e_inv.open_target.mem_nhds h0_tgt)
      (hu_cont.preimage_mem_nhds (hg.2.2.2.1.2.1.mem_nhds h0_tube))
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp htube_nhds
  let r : ℝ := min r₀ 1
  have hr_pos : 0 < r := lt_min hr₀_pos zero_lt_one
  refine ⟨r, Ψ, hr_pos, min_le_right _ _, hΨ_md_tgt.mono fun z hz => (hr₀_sub (ball_subset_ball (min_le_left _ _) hz)).1,
    fun z hz => (hr₀_sub (ball_subset_ball (min_le_left _ _) hz)).2, fun y hy => ?_⟩
  have hy_wide : y ∈ wide (p.1 j) := by
    have hlog_nn : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr_pos.le (min_le_right _ _))
    exact ⟨by linarith, Or.inl ha⟩
  have hdy_ball : disc y ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, norm_disc]
    calc Real.exp (-y 1) < Real.exp (Real.log r) := Real.exp_lt_exp.mpr (by linarith)
      _ = r := Real.exp_log hr_pos
  have hdy_tgt : disc y ∈ e_inv.target := (hr₀_sub (ball_subset_ball (min_le_left _ _) hdy_ball)).1
  have hw_ball : e_inv.symm (disc y) ∈ ball 0 d.ρ := hsrc_sub (e_inv.map_target hdy_tgt)
  have hζw : d.ζ (e_inv.symm (disc y)) = disc y := by
    rw [← he_coe]; exact e_inv.right_inv hdy_tgt
  have h1 := d.hpair (e_inv.symm (disc y)) hw_ball
  rw [hdj, hdb, hζw] at h1
  have h2 := (((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 y hy_wide
  rw [ha] at h2
  have hν_eq : (g.D.norm p).ν (g.c.cyl p j b y) = (g.D.norm p).ν (Ψ (disc y)) := by
    change g.c.endPt p j b y = _
    rw [h2.1, h1]; cases b <;> simp [box]
  exact (g.D.norm p).unique_lift _ _ h2.2.1 hν_eq

end TargetEndChart

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization
