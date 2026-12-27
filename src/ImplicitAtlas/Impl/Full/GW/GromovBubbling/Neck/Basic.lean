import ImplicitAtlas.Specs.Full.GW.GromovBubblingData
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Choice
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck.Coordinates
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck.Limits
import Mathlib.Tactic

/-! Equicontinuity with respect to the universal curve: a rigid limit without energy
concentration (McDuff–Salamon, Theorem 5.3.1). -/
noncomputable section
open scoped Manifold ContDiff ENNReal NNReal Topology
open MeasureTheory Filter

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck

open private stableRange_of_rigid from ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Choice

theorem total_eq {g m : ℕ} (P : CurvePatch g m) (z : P.T) (b : P.B) (h : P.F.proj z = b) :
    P.total z = Quotient.mk (UniversalCurve.setoid (markedRelation g m))
      ⟨P.obj b, (P.realise b).symm ⟨z, h⟩⟩ := by
  subst h
  rfl

theorem total_realise {g m : ℕ} (P : CurvePatch g m) (b : P.B) (x : (P.obj b).val.curve.C) :
    P.total (P.realise b x).val = Quotient.mk (UniversalCurve.setoid (markedRelation g m))
      ⟨P.obj b, x⟩ := by
  rw [total_eq P _ b (P.realise b x).property]
  exact congrArg (fun t => Quotient.mk (UniversalCurve.setoid (markedRelation g m)) ⟨P.obj b, t⟩)
    ((P.realise b).symm_apply_apply x)

/-- A rigid fibre has trivial stabiliser in the group of the patch. -/
theorem stabilizer_trivial {g m : ℕ} (P : CurvePatch g m) (b : P.B)
    (h : Subsingleton (automorphismGroup (markedRelation g m) (P.obj b).val)) (γ : P.G)
    (hγ : γ • b = b) : γ = 1 := by
  have key : ∀ (c : P.B), c = b → ∀ e : MarkedCurve.Iso (P.obj b).val (P.obj c).val,
      ∃ e' : MarkedCurve.Iso (P.obj b).val (P.obj b).val,
        ∀ x, (P.realise c (e.hom x)).val = (P.realise b (e'.hom x)).val := by
    intro c hc e
    subst hc
    exact ⟨e, fun _ => rfl⟩
  obtain ⟨e', he'⟩ := key _ hγ (P.lift γ b)
  have hid : ∀ x, e'.hom x = x := by
    intro x
    have h1 : (⟨e'.hom, ⟨e', rfl⟩, e'.hom_mark⟩ :
        automorphismGroup (markedRelation g m) (P.obj b).val) = 1 := h.elim _ _
    exact congrArg (fun s : automorphismGroup (markedRelation g m) (P.obj b).val =>
      (s : Equiv.Perm ((markedRelation g m).curve (P.obj b).val)) x) h1
  have h2 := (P.full b b (MarkedCurve.Iso.refl (P.obj b).val)).unique
    (y₁ := γ) (y₂ := 1) ⟨hγ, fun x => by
      rw [P.transport γ b x, he' x, hid x]
      rfl⟩ ⟨one_smul _ _, fun x => by
      rw [one_smul]
      rfl⟩
  exact h2

/-- Automorphisms of a fibre with trivial stabiliser act trivially. -/
theorem automorphism_trivial {g m : ℕ} (P : CurvePatch g m) (b : P.B)
    (h : ∀ γ : P.G, γ • b = b → γ = 1) (e : MarkedCurve.Iso (P.obj b).val (P.obj b).val)
    (x : (P.obj b).val.curve.C) : e.hom x = x := by
  obtain ⟨γ, ⟨hγ, ha⟩, -⟩ := P.full b b e
  have h1 := ha x
  rw [h γ hγ, one_smul] at h1
  exact (P.realise b).injective (Subtype.ext h1.symm)

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} (J : TameJ M) {β : H₂ X} {g n ℓ : ℕ}

/-- A holomorphic disc in the smooth part of a fibre gives a holomorphic disc for the map, with
energy bounded by the energy of the points of the domain lying over it. -/
theorem disc_data {a : StableMap J β g n} (L : ExtraMarks a ℓ) (P : CurvePatch g (n + ℓ))
    (hP : CurvePatchHolomorphic P) (b : P.B)
    (e : MarkedCurve.Iso (P.obj b).val L.curve.val) (Φ : ℂ → P.T) (D : Set ℂ) (hD : IsOpen D)
    (hΦ : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g (n + ℓ)) ω Φ D) (hinj : Set.InjOn Φ D)
    (hb : ∀ t ∈ D, P.F.proj (Φ t) = b ∧ Φ t ∈ NodalSmooth P) (v : ℂ → X)
    (hv : ∀ t ∈ D, ∀ h : P.F.proj (Φ t) = b,
      v t = a.u (e.hom ((P.realise b).symm ⟨Φ t, h⟩))) :
    HolomorphicOn J v D ∧ localEnergy J v D ≤
      surfaceEnergy J a.domain.curve.surface (a.u ∘ a.domain.curve.ν)
        {w | ∃ t ∈ D, intoUniversal L.curve (a.domain.curve.ν w) = P.total (Φ t)} := by
  obtain ⟨σ, hσ, hσi, hσν⟩ := exists_lift P hP b Φ D hD hΦ hinj hb
  set σ' : ℂ → a.domain.curve.N := fun t => e.lift ((P.norm b).symm (σ t)) with hσ'
  have hσ'h : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω σ' D :=
    (e.lift.contMDiff.comp (P.norm b).symm.contMDiff).comp_contMDiffOn hσ
  have hσ'i : Set.InjOn σ' D := by
    intro s hs t ht h
    exact hσi hs ht ((P.norm b).symm.injective (e.lift.injective h))
  have hpt : ∀ t ∈ D, ∀ h : P.F.proj (Φ t) = b,
      a.domain.curve.ν (σ' t) = e.hom ((P.realise b).symm ⟨Φ t, h⟩) := by
    intro t ht h
    have h1 : P.realise b ((P.obj b).val.curve.ν ((P.norm b).symm (σ t))) = ⟨Φ t, h⟩ := by
      rw [P.descent, (P.norm b).apply_symm_apply]
      exact Subtype.ext (hσν t ht)
    have h2 : (P.obj b).val.curve.ν ((P.norm b).symm (σ t)) =
        (P.realise b).symm ⟨Φ t, h⟩ := by
      rw [← h1, (P.realise b).symm_apply_apply]
    rw [← h2]
    exact (e.hom_ν _).symm
  have heq : Set.EqOn v ((a.u ∘ a.domain.curve.ν) ∘ σ') D := by
    intro t ht
    rw [hv t ht (hb t ht).1]
    exact congrArg a.u (hpt t ht (hb t ht).1).symm
  have hcr := cr_of_normalization J a.domain.curve.surface a.domain.curve.ν a.u a.hol
  have hhol : HolomorphicOn J ((a.u ∘ a.domain.curve.ν) ∘ σ') D :=
    holomorphicOn_surface J a.domain.curve.surface a.hol.1 hcr hD hσ'h
  refine ⟨holomorphicOn_congr J hD heq hhol, ?_⟩
  rw [localEnergy_congr J hD heq]
  refine (localEnergy_le_surfaceEnergy J a.domain.curve.surface a.hol.1 hcr hD hσ'h hσ'i).trans
    (surfaceEnergy_mono J _ _ ?_)
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨t, ht, ?_⟩
  have h := (hb t ht).1
  have h1 := hpt t ht h
  show intoUniversal L.curve (a.domain.curve.ν (σ' t)) = P.total (Φ t)
  rw [total_eq P (Φ t) b h]
  refine (Quotient.sound (s := UniversalCurve.setoid (markedRelation g (n + ℓ)))
    (a := ⟨P.obj b, (P.realise b).symm ⟨Φ t, h⟩⟩)
    (b := ⟨L.curve, a.domain.curve.ν (σ' t)⟩) ?_).symm
  exact ⟨e.hom, ⟨e, rfl⟩, e.hom_mark, h1.symm⟩

/-- Two sequences of points converging to the same point of a patch, in the same fibres, have the
same limit values when no energy concentrates. -/
theorem local_limit [MetricSpace (PointedClasses g (n + ℓ))] (hL : LocalFacts J)
    (hsr : stableRange g (n + ℓ)) (P : CurvePatch g (n + ℓ)) (hP : CurvePatchHolomorphic P)
    (htc : Continuous P.total) (a : ℕ → StableMap J β g n) (L : ∀ j, ExtraMarks (a j) ℓ)
    (Z W : ∀ j, (a j).domain.curve.C) (y0 : P.T) (zt wt : ℕ → P.T)
    (hzt : Tendsto zt atTop (𝓝 y0)) (hwt : Tendsto wt atTop (𝓝 y0))
    (hfib : ∀ j, P.F.proj (wt j) = P.F.proj (zt j))
    (e : ∀ j, MarkedCurve.Iso (P.obj (P.F.proj (zt j))).val (L j).curve.val)
    (heZ : ∀ j, ∀ h : P.F.proj (zt j) = P.F.proj (zt j),
      (e j).hom ((P.realise _).symm ⟨zt j, h⟩) = Z j)
    (heW : ∀ᶠ j in atTop, ∀ h : P.F.proj (wt j) = P.F.proj (zt j),
      (e j).hom ((P.realise _).symm ⟨wt j, h⟩) = W j)
    (hNC : ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop,
      surfaceEnergy J (a j).domain.curve.surface ((a j).u ∘ (a j).domain.curve.ν)
        {w | dist (intoUniversal (L j).curve ((a j).domain.curve.ν w)) (P.total y0) < δ} ≤ η)
    (Pz Pw : X) (hPz : Tendsto (fun j => (a j).u (Z j)) atTop (𝓝 Pz))
    (hPw : Tendsto (fun j => (a j).u (W j)) atTop (𝓝 Pw)) : Pz = Pw := by
  classical
  haveI := M.compact
  haveI := M.hausdorff
  haveI : T2Space P.T := P.geom.total_hausdorff
  haveI : FirstCountableTopology E := inferInstance
  haveI : FirstCountableTopology X := firstCountable_of_charts E
  obtain ⟨δm, C, hδm, hC, hmv⟩ := hL.meanValue
  obtain ⟨δn, hδn, hneck⟩ := hL.neck
  set η : ℝ≥0∞ := ENNReal.ofReal (min δm δn) with hη
  have hη0 : 0 < η := ENNReal.ofReal_pos.2 (lt_min hδm hδn)
  have hηm : η ≤ ENNReal.ofReal δm := ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hηn : η ≤ ENNReal.ofReal δn := ENNReal.ofReal_le_ofReal (min_le_right _ _)
  obtain ⟨δ, hδ, hE⟩ := hNC η hη0
  -- the maps on the fibres
  set U : ℕ → P.T → X := fun j y =>
    if h : P.F.proj y = P.F.proj (zt j) then (a j).u ((e j).hom ((P.realise _).symm ⟨y, h⟩))
    else (a j).u (Z j) with hU
  have hUv : ∀ j y (h : P.F.proj y = P.F.proj (zt j)),
      U j y = (a j).u ((e j).hom ((P.realise _).symm ⟨y, h⟩)) := fun j y h => dif_pos h
  have hUz : ∀ j, U j (zt j) = (a j).u (Z j) := by
    intro j
    rw [hUv j (zt j) rfl, heZ j rfl]
  have hUw : ∀ᶠ j in atTop, U j (wt j) = (a j).u (W j) := by
    filter_upwards [heW] with j hj
    rw [hUv j (wt j) (hfib j), hj (hfib j)]
  have hUc : ∀ (j) (Φ : ℂ → P.T) (D : Set ℂ), ContinuousOn Φ D →
      (∀ t ∈ D, P.F.proj (Φ t) = P.F.proj (zt j)) → ContinuousOn (fun t => U j (Φ t)) D := by
    intro j Φ D hΦ hfibre
    rw [continuousOn_iff_continuous_restrict]
    have h1 : Continuous fun t : D => (⟨Φ t.1, hfibre t.1 t.2⟩ : P.F.fibre (P.F.proj (zt j))) :=
      (continuousOn_iff_continuous_restrict.1 hΦ).subtype_mk _
    have h2 : Continuous fun t : D => (a j).u ((e j).toHomeomorph
        ((P.realise _).symm ⟨Φ t.1, hfibre t.1 t.2⟩)) :=
      (a j).continuous.comp ((e j).toHomeomorph.continuous.comp
        ((P.realise _).symm.continuous.comp h1))
    refine h2.congr fun t => ?_
    exact (hUv j (Φ t.1) (hfibre t.1 t.2)).symm
  -- energy of the discs lying near the limit point
  have disc : ∀ (Φ : ℕ → ℂ → P.T) (D : ℕ → Set ℂ),
      (∀ᶠ j in atTop, IsOpen (D j) ∧
        ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g (n + ℓ)) ω (Φ j) (D j) ∧ Set.InjOn (Φ j) (D j) ∧
        (∀ t ∈ D j, P.F.proj (Φ j t) = P.F.proj (zt j) ∧ Φ j t ∈ NodalSmooth P) ∧
        ∀ t ∈ D j, dist (P.total (Φ j t)) (P.total y0) < δ) →
      ∀ᶠ j in atTop, HolomorphicOn J (fun t => U j (Φ j t)) (D j) ∧
        localEnergy J (fun t => U j (Φ j t)) (D j) ≤ η := by
    intro Φ D h
    filter_upwards [h, hE] with j hj hjE
    obtain ⟨h1, h2, h3, h4, h5⟩ := hj
    have h := disc_data J (L j) P hP _ (e j) (Φ j) (D j) h1 h2 h3 h4 (fun t => U j (Φ j t))
      (fun t _ ht => hUv j _ ht)
    refine ⟨h.1, h.2.trans (le_trans (surfaceEnergy_mono J _ _ ?_) hjE)⟩
    rintro w ⟨t, ht, hw⟩
    show dist _ (P.total y0) < δ
    rw [hw]
    exact h5 t ht
  have hb0 : Tendsto (fun j => P.F.proj (zt j)) atTop (𝓝 (P.F.proj y0)) :=
    (P.F.proj_continuous.tendsto y0).comp hzt
  by_cases hsm : y0 ∈ NodalSmooth P
  · obtain ⟨Φ, τ, V, B0, r, hr, hVo, hyV, hB0o, hbB0, hτc, hτ0, hΦc, hΦ0, hinv, hfam⟩ :=
      exists_smooth_coords P y0 hsm
    have h1 : ∀ᶠ q : P.B × ℂ in 𝓝 (P.F.proj y0, 0),
        dist (P.total (Φ q.1 q.2)) (P.total y0) < δ := by
      have h2 : ContinuousAt (fun q : P.B × ℂ => P.total (Φ q.1 q.2)) (P.F.proj y0, 0) :=
        htc.continuousAt.comp hΦc
      have h3 := h2.preimage_mem_nhds (Metric.ball_mem_nhds _ hδ)
      simpa only [hΦ0, Set.preimage, Metric.mem_ball] using h3
    rw [nhds_prod_eq] at h1
    obtain ⟨pb, hpb, pt, hpt, hprod⟩ := eventually_prod_iff.1 h1
    obtain ⟨r2, hr2, hr2t⟩ := Metric.eventually_nhds_iff.1 hpt
    set r1 : ℝ := min r r2 with hr1
    have hr1p : 0 < r1 := lt_min hr hr2
    have hr1c : (r1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr1p.ne'
    have hscale : ∀ t ∈ Metric.ball (0 : ℂ) 1, ‖(r1 : ℂ) * t‖ < r1 := by
      intro t ht
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr1p.le]
      rw [mem_ball_zero_iff] at ht
      exact mul_lt_of_lt_one_right hr1p ht
    set v : ℕ → ℂ → X := fun j t => U j (Φ (P.F.proj (zt j)) ((r1 : ℂ) * t)) with hv
    have hvd : ∀ᶠ j in atTop, HolomorphicOn J (v j) (Metric.ball 0 1) ∧
        localEnergy J (v j) (Metric.ball 0 1) ≤ η := by
      refine disc (fun j t => Φ (P.F.proj (zt j)) ((r1 : ℂ) * t)) (fun _ => Metric.ball 0 1) ?_
      filter_upwards [hb0 (hB0o.mem_nhds hbB0), hb0.eventually hpb] with j hj hjb
      have hmap : Set.MapsTo (fun t : ℂ => (r1 : ℂ) * t) (Metric.ball 0 1) (Metric.ball 0 r) := by
        intro t ht
        rw [mem_ball_zero_iff]
        exact lt_of_lt_of_le (hscale t ht) (min_le_left _ _)
      obtain ⟨hf1, hf2, hf3⟩ := hfam _ hj
      refine ⟨Metric.isOpen_ball, ?_, ?_, fun t ht => hf1 _ (hmap ht), fun t ht => ?_⟩
      · exact hf2.comp ((contDiff_const.mul contDiff_id).contMDiff.contMDiffOn) hmap
      · intro s hs t ht h
        exact mul_left_cancel₀ hr1c (hf3 (hmap hs) (hmap ht) h)
      · refine hprod hjb (hr2t ?_)
        rw [dist_zero_right]
        exact lt_of_lt_of_le (hscale t ht) (min_le_right _ _)
    have coord : ∀ (yt : ℕ → P.T), Tendsto yt atTop (𝓝 y0) →
        (∀ j, P.F.proj (yt j) = P.F.proj (zt j)) →
        Tendsto (fun j => τ (yt j) / r1) atTop (𝓝 0) ∧
        ∀ᶠ j in atTop, v j (τ (yt j) / r1) = U j (yt j) := by
      intro yt hyt hfy
      constructor
      · have h := (hτc.tendsto.comp hyt).div_const (r1 : ℂ)
        rwa [hτ0, zero_div] at h
      · filter_upwards [hyt (hVo.mem_nhds hyV)] with j hj
        have h := hinv (yt j) hj
        rw [hfy j] at h
        simp only [hv, mul_div_cancel₀ _ hr1c, h]
    obtain ⟨hz1, hz2⟩ := coord zt hzt (fun _ => rfl)
    obtain ⟨hw1, hw2⟩ := coord wt hwt hfib
    refine disc_limit J hL hδm hC hmv (v := v) (hvd.mono fun j hj => ⟨hj.1, hj.2.trans hηm⟩)
      hz1 hw1 (hPz.congr' ?_) (hPw.congr' ?_)
    · filter_upwards [hz2] with j hj
      rw [hj, hUz j]
    · filter_upwards [hw2, hUw] with j hj hj'
      rw [hj, hj']
  · obtain ⟨m, A, B, hyA, hA0, hAB, hAs, hAi, hBs, hBi, hid⟩ :=
      ImplicitAtlas.Full.DM.Impl.Deformation.nodeNormalForm g (n + ℓ) hsr (P.toData hP) y0 hsm
    have h0t : (0 : ℂ × ℂ × (Fin m → ℂ)) ∈ A.target := hA0 ▸ A.map_source hyA
    have hA0s : A.symm 0 = y0 := by
      rw [← hA0]
      exact A.left_inv hyA
    have h1 : ∀ᶠ q in 𝓝 (0 : ℂ × ℂ × (Fin m → ℂ)), q ∈ A.target ∧
        dist (P.total (A.symm q)) (P.total y0) < δ := by
      have h2 : ContinuousAt (fun q => P.total (A.symm q)) 0 :=
        htc.continuousAt.comp (A.continuousAt_symm h0t)
      have h3 := h2.preimage_mem_nhds (Metric.ball_mem_nhds _ hδ)
      refine Filter.Eventually.and (A.open_target.mem_nhds h0t) ?_
      simpa only [hA0s, Set.preimage, Metric.mem_ball] using h3
    obtain ⟨R, hR, hRt⟩ := Metric.eventually_nhds_iff.1 h1
    set r : ℝ := R / 2 with hr
    have hr0 : 0 < r := half_pos hR
    have hrR : r < R := half_lt_self hR
    have hball : ∀ (x y : ℂ) (s : Fin m → ℂ), ‖x‖ ≤ r → ‖y‖ ≤ r → ‖s‖ ≤ r →
        ((x, y, s) : ℂ × ℂ × (Fin m → ℂ)) ∈ A.target ∧
          dist (P.total (A.symm (x, y, s))) (P.total y0) < δ := by
      intro x y s hx hy hs
      refine hRt ?_
      rw [dist_zero_right, Prod.norm_def, Prod.norm_def]
      exact max_lt (lt_of_le_of_lt hx hrR)
        (max_lt (lt_of_le_of_lt hy hrR) (lt_of_le_of_lt hs hrR))
    have hfibre : ∀ j (q : ℂ × ℂ × (Fin m → ℂ)), q ∈ A.target →
        P.F.proj (zt j) ∈ B.source → (q.1 * q.2.1, q.2.2) = B (P.F.proj (zt j)) →
        P.F.proj (A.symm q) = P.F.proj (zt j) := by
      intro j q hq hbj hqb
      have h2 := hid _ (A.map_target hq)
      rw [A.right_inv hq] at h2
      exact B.injOn (hAB (A.map_target hq)) hbj (h2.trans hqb)
    have hsmooth : ∀ q ∈ A.target, q.1 ≠ 0 ∨ q.2.1 ≠ 0 → A.symm q ∈ NodalSmooth P :=
      fun q hq h0 => mem_smooth_of_node P A B hAB hAi hBs hBi hid hq h0
    -- coordinates of the two sequences
    have hcz : Tendsto (fun j => A (zt j)) atTop (𝓝 0) := by
      have h := (A.continuousAt hyA).tendsto.comp hzt
      rwa [hA0] at h
    have hcw : Tendsto (fun j => A (wt j)) atTop (𝓝 0) := by
      have h := (A.continuousAt hyA).tendsto.comp hwt
      rwa [hA0] at h
    have hgood : ∀ᶠ j in atTop, zt j ∈ A.source ∧ wt j ∈ A.source ∧
        ‖(A (zt j)).2.2‖ ≤ r := by
      have h2 : ∀ᶠ j in atTop, ‖(A (zt j)).2.2‖ ≤ r := by
        have h3 : Tendsto (fun j => ‖(A (zt j)).2.2‖) atTop (𝓝 0) := by
          simpa using ((continuous_snd.comp continuous_snd).tendsto
            (0 : ℂ × ℂ × (Fin m → ℂ)) |>.comp hcz).norm
        exact h3.eventually (Iic_mem_nhds hr0)
      filter_upwards [hzt (A.open_source.mem_nhds hyA), hwt (A.open_source.mem_nhds hyA), h2]
        with j a1 a2 a3 using ⟨a1, a2, a3⟩
    have hsame : ∀ᶠ j in atTop, P.F.proj (zt j) ∈ B.source ∧
        ((A (zt j)).1 * (A (zt j)).2.1, (A (zt j)).2.2) = B (P.F.proj (zt j)) ∧
        (A (wt j)).1 * (A (wt j)).2.1 = (A (zt j)).1 * (A (zt j)).2.1 ∧
        (A (wt j)).2.2 = (A (zt j)).2.2 := by
      filter_upwards [hgood] with j hj
      have h2 := hid _ hj.1
      have h3 := hid _ hj.2.1
      rw [show (P.toData hP).F.proj (wt j) = (P.toData hP).F.proj (zt j) from hfib j, h2] at h3
      exact ⟨hAB hj.1, h2.symm, (congrArg Prod.fst h3).symm, (congrArg Prod.snd h3).symm⟩
    have hfst : Continuous fun q : ℂ × ℂ × (Fin m → ℂ) => q.1 := continuous_fst
    have hsnd : Continuous fun q : ℂ × ℂ × (Fin m → ℂ) => q.2.1 :=
      continuous_fst.comp continuous_snd
    have hxz : Tendsto (fun j => (A (zt j)).1) atTop (𝓝 0) := (hfst.tendsto 0).comp hcz
    have hyz : Tendsto (fun j => (A (zt j)).2.1) atTop (𝓝 0) := (hsnd.tendsto 0).comp hcz
    have hxw : Tendsto (fun j => (A (wt j)).1) atTop (𝓝 0) := (hfst.tendsto 0).comp hcw
    have hyw : Tendsto (fun j => (A (wt j)).2.1) atTop (𝓝 0) := (hsnd.tendsto 0).comp hcw
    by_cases hτ : ∃ᶠ j in atTop, (A (zt j)).1 * (A (zt j)).2.1 = 0
    · -- the fibres keep a node: two branches joined at the node
      obtain ⟨ψ, hψ, hψ0⟩ := extraction_of_frequently_atTop hτ
      have hψt := hψ.tendsto_atTop
      set q : Bool → ℕ → ℂ → ℂ × ℂ × (Fin m → ℂ) := fun i j t =>
        if i then ((r : ℂ) * t, 0, (A (zt j)).2.2) else (0, (r : ℂ) * t, (A (zt j)).2.2) with hq
      have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
      have hnorm : ∀ t ∈ Metric.ball (0 : ℂ) 1, ‖(r : ℂ) * t‖ ≤ r := by
        intro t ht
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        rw [mem_ball_zero_iff] at ht
        exact (mul_le_of_le_one_right hr0.le ht.le)
      have hqt : ∀ i j, ‖(A (zt j)).2.2‖ ≤ r → ∀ t ∈ Metric.ball (0 : ℂ) 1,
          q i j t ∈ A.target ∧ dist (P.total (A.symm (q i j t))) (P.total y0) < δ := by
        intro i j hs t ht
        have h0 : ‖(0 : ℂ)‖ ≤ r := by
          rw [norm_zero]
          exact hr0.le
        cases i
        · exact hball _ _ _ h0 (hnorm t ht) hs
        · exact hball _ _ _ (hnorm t ht) h0 hs
      have hqd : ∀ i j, ContDiff ℂ ω (q i j) := by
        intro i j
        cases i
        · exact contDiff_const.prod ((contDiff_const.mul contDiff_id).prod contDiff_const)
        · exact (contDiff_const.mul contDiff_id).prod (contDiff_const.prod contDiff_const)
      have hqi : ∀ i j, Function.Injective (q i j) := by
        intro i j s t h
        cases i
        · exact mul_left_cancel₀ hrc (congrArg (fun p : ℂ × ℂ × (Fin m → ℂ) => p.2.1) h)
        · exact mul_left_cancel₀ hrc (congrArg (fun p : ℂ × ℂ × (Fin m → ℂ) => p.1) h)
      have hbranch : ∀ i : Bool, ∀ᶠ k in atTop,
          HolomorphicOn J (fun t => U (ψ k) (A.symm (q i (ψ k) t))) (Metric.ball 0 1) ∧
          localEnergy J (fun t => U (ψ k) (A.symm (q i (ψ k) t))) (Metric.ball 0 1) ≤ η := by
        intro i
        have hfull : ∀ᶠ j in atTop, (A (zt j)).1 * (A (zt j)).2.1 = 0 →
            ‖(A (zt j)).2.2‖ ≤ r ∧
            ContinuousOn (fun t => U j (A.symm (q i j t))) (Metric.ball 0 1) ∧
            IsOpen (Metric.ball (0 : ℂ) 1 \ {0}) ∧
            ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g (n + ℓ)) ω (fun t => A.symm (q i j t))
              (Metric.ball 0 1 \ {0}) ∧
            Set.InjOn (fun t => A.symm (q i j t)) (Metric.ball 0 1 \ {0}) ∧
            (∀ t ∈ Metric.ball (0 : ℂ) 1 \ {0},
              P.F.proj (A.symm (q i j t)) = P.F.proj (zt j) ∧ A.symm (q i j t) ∈ NodalSmooth P) ∧
            ∀ t ∈ Metric.ball (0 : ℂ) 1 \ {0},
              dist (P.total (A.symm (q i j t))) (P.total y0) < δ := by
          filter_upwards [hgood, hsame] with j hj hj' h0
          have hs := hj.2.2
          have hmap : Set.MapsTo (q i j) (Metric.ball 0 1) A.target := fun t ht => (hqt i j hs t ht).1
          have hfb : ∀ t ∈ Metric.ball (0 : ℂ) 1,
              P.F.proj (A.symm (q i j t)) = P.F.proj (zt j) := by
            intro t ht
            refine hfibre j _ (hmap ht) hj'.1 (Eq.trans ?_ hj'.2.1)
            rw [h0]
            cases i <;> simp [hq]
          have hsymm : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g (n + ℓ)) ω
              (fun t => A.symm (q i j t)) (Metric.ball 0 1) :=
            hAi.comp (hqd i j).contMDiff.contMDiffOn hmap
          refine ⟨hs, hUc j _ _ hsymm.continuousOn hfb,
            Metric.isOpen_ball.sdiff isClosed_singleton, hsymm.mono Set.diff_subset, ?_,
            fun t ht => ⟨hfb t ht.1, hsmooth _ (hmap ht.1) ?_⟩,
            fun t ht => (hqt i j hs t ht.1).2⟩
          · intro s hs' t ht h
            exact hqi i j (A.symm.injOn (hmap hs'.1) (hmap ht.1) h)
          · have ht0 : (r : ℂ) * t ≠ 0 := mul_ne_zero hrc ht.2
            cases i
            · exact Or.inr ht0
            · exact Or.inl ht0
        have hfullψ : ∀ᶠ k in atTop, _ := hψt.eventually hfull
        have hEψ : ∀ᶠ k in atTop, _ := hψt.eventually hE
        filter_upwards [hfullψ, hEψ] with k hk hkE
        obtain ⟨-, hc, ho, hs, hi, hfb, hd⟩ := hk (hψ0 k)
        have h := disc_data J (L (ψ k)) P hP _ (e (ψ k)) _ _ ho hs hi hfb
          (fun t => U (ψ k) (A.symm (q i (ψ k) t))) (fun t _ ht => hUv (ψ k) _ ht)
        refine holomorphicOn_of_punctured J hL hc h.1 ENNReal.ofReal_lt_top
          (h.2.trans (le_trans (surfaceEnergy_mono J _ _ ?_) hkE))
        rintro w ⟨t, ht, hw⟩
        show dist _ (P.total y0) < δ
        rw [hw]
        exact hd t ht
      -- the values at the node
      set Q : ℕ → X := fun j => U j (A.symm (0, 0, (A (zt j)).2.2)) with hQ
      obtain ⟨q0, -, χ, hχ, hQlim⟩ := (isCompact_univ (X := X)).tendsto_subseq
        (x := fun k => Q (ψ k)) (fun _ => Set.mem_univ _)
      have hχt := hχ.tendsto_atTop
      have side : ∀ (yt : ℕ → P.T), Tendsto yt atTop (𝓝 y0) →
          (∀ᶠ j in atTop, yt j ∈ A.source ∧ (A (yt j)).2.2 = (A (zt j)).2.2) →
          (∀ k, ∀ᶠ j in atTop, j = ψ k →
            (A (yt j)).1 * (A (yt j)).2.1 = 0) →
          (∀ᶠ k in atTop, (A (yt (ψ k))).1 * (A (yt (ψ k))).2.1 = 0) →
          ∀ R : X, Tendsto (fun j => U j (yt j)) atTop (𝓝 R) → R = q0 := by
        intro yt hyt hgy _ hy0 R hRlim
        have hct : Tendsto (fun j => A (yt j)) atTop (𝓝 0) := by
          have h := (A.continuousAt hyA).tendsto.comp hyt
          rwa [hA0] at h
        -- choose the branch containing the points
        set br : ℕ → Bool := fun k => decide ((A (yt (ψ (χ k)))).2.1 = 0) with hbr
        obtain ⟨i, ρ, hρ, hρi⟩ := exists_constant_subseq br
        have hρt := hρ.tendsto_atTop
        have hidx : Tendsto (fun k => ψ (χ (ρ k))) atTop atTop := hψt.comp (hχt.comp hρt)
        set x : ℕ → ℂ := fun k =>
          (if i then (A (yt (ψ (χ (ρ k))))).1 else (A (yt (ψ (χ (ρ k))))).2.1) / r with hx
        have hx0 : Tendsto x atTop (𝓝 0) := by
          have h2 : Tendsto (fun k => if i then (A (yt (ψ (χ (ρ k))))).1
              else (A (yt (ψ (χ (ρ k))))).2.1) atTop (𝓝 0) := by
            cases i
            · exact ((hsnd.tendsto 0).comp hct).comp hidx
            · exact ((hfst.tendsto 0).comp hct).comp hidx
          have h3 := h2.div_const (r : ℂ)
          rwa [zero_div] at h3
        have hpts : ∀ᶠ k in atTop,
            A.symm (q i (ψ (χ (ρ k))) (x k)) = yt (ψ (χ (ρ k))) := by
          filter_upwards [hidx.eventually hgy, (hχt.comp hρt).eventually hy0] with k hk hk0
          have hq' : q i (ψ (χ (ρ k))) (x k) = A (yt (ψ (χ (ρ k)))) := by
            have hbk := hρi k
            simp only [hbr] at hbk
            simp only [hq, hx, mul_div_cancel₀ _ hrc]
            cases i
            · have h2 : (A (yt (ψ (χ (ρ k))))).2.1 ≠ 0 := by simpa using hbk
              have h3 : (A (yt (ψ (χ (ρ k))))).1 = 0 :=
                (mul_eq_zero.1 hk0).resolve_right h2
              exact Prod.ext h3.symm (Prod.ext rfl hk.2.symm)
            · have h2 : (A (yt (ψ (χ (ρ k))))).2.1 = 0 := by simpa using hbk
              exact Prod.ext rfl (Prod.ext h2.symm hk.2.symm)
          rw [hq', A.left_inv hk.1]
        have hzero : ∀ k, A.symm (q i (ψ (χ (ρ k))) 0) =
            A.symm (0, 0, (A (zt (ψ (χ (ρ k))))).2.2) := by
          intro k
          cases i <;> simp [hq]
        refine disc_limit J hL hδm hC hmv
          (v := fun k t => U (ψ (χ (ρ k))) (A.symm (q i (ψ (χ (ρ k))) t)))
          (x := x) (x' := fun _ => 0) (P := R) (Q := q0) ?_ hx0 tendsto_const_nhds ?_ ?_
        · exact ((hχt.comp hρt).eventually (hbranch i)).mono fun k hk => ⟨hk.1, hk.2.trans hηm⟩
        · refine (hRlim.comp hidx).congr' ?_
          filter_upwards [hpts] with k hk
          simp only [Function.comp_apply, hk]
        · refine (hQlim.comp hρt).congr fun k => ?_
          simp only [Function.comp_apply, hQ, hzero k]
      have hz0 : ∀ᶠ k in atTop, (A (zt (ψ k))).1 * (A (zt (ψ k))).2.1 = 0 :=
        Eventually.of_forall hψ0
      have hw0 : ∀ᶠ k in atTop, (A (wt (ψ k))).1 * (A (wt (ψ k))).2.1 = 0 := by
        filter_upwards [hψt.eventually hsame] with k hk
        rw [hk.2.2.1]
        exact hψ0 k
      have hz := side zt hzt (hgood.mono fun j hj => ⟨hj.1, rfl⟩)
        (fun k => Eventually.of_forall fun j hj => hj ▸ hψ0 k) hz0 Pz
        (hPz.congr fun j => (hUz j).symm)
      have hw := side wt hwt (by
          filter_upwards [hgood, hsame] with j hj hj' using ⟨hj.2.1, hj'.2.2.2⟩)
        (fun k => by
          filter_upwards [hsame] with j hj hjk
          rw [hj.2.2.1, hjk]
          exact hψ0 k) hw0 Pw (hPw.congr' (by
            filter_upwards [hUw] with j hj using hj.symm))
      exact hz.trans hw.symm
    · -- the nodes are smoothed: both points lie deep in the neck
      have hτ' : ∀ᶠ j in atTop, (A (zt j)).1 * (A (zt j)).2.1 ≠ 0 := not_frequently.1 hτ
      set τ : ℕ → ℂ := fun j => (A (zt j)).1 * (A (zt j)).2.1 with hτd
      set ρ : ℕ → ℝ := fun j => ‖τ j‖ / r with hρ
      set Φ : ℕ → ℂ → P.T := fun j t => A.symm (t, τ j / t, (A (zt j)).2.2) with hΦ
      set D : ℕ → Set ℂ := fun j => {t | ρ j < ‖t‖ ∧ ‖t‖ < r} with hD
      have hvd : ∀ᶠ j in atTop, HolomorphicOn J (fun t => U j (Φ j t)) (D j) ∧
          localEnergy J (fun t => U j (Φ j t)) (D j) ≤ η := by
        refine disc Φ D ?_
        filter_upwards [hgood, hsame, hτ'] with j hj hj' hj0
        have hρ0 : 0 < ρ j := div_pos (norm_pos_iff.2 hj0) hr0
        have ht0 : ∀ t ∈ D j, t ≠ 0 := fun t ht => norm_pos_iff.1 (hρ0.trans ht.1)
        have hq : ∀ t ∈ D j, ((t, τ j / t, (A (zt j)).2.2) : ℂ × ℂ × (Fin m → ℂ)) ∈ A.target ∧
            dist (P.total (Φ j t)) (P.total y0) < δ := by
          intro t ht
          refine hball _ _ _ ht.2.le ?_ hj.2.2
          rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (ht0 t ht))]
          have h2 := ht.1
          rw [hρ] at h2
          have h3 := (div_lt_iff₀ hr0).1 h2
          rw [mul_comm]
          exact h3.le
        have hDo : IsOpen (D j) :=
          (isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const)
        have hqd : ContDiffOn ℂ ω (fun t : ℂ =>
            ((t, τ j / t, (A (zt j)).2.2) : ℂ × ℂ × (Fin m → ℂ))) (D j) :=
          contDiffOn_id.prod ((contDiffOn_const.div contDiffOn_id ht0).prod contDiffOn_const)
        refine ⟨hDo, hAi.comp hqd.contMDiffOn (fun t ht => (hq t ht).1), ?_,
          fun t ht => ⟨?_, hsmooth _ (hq t ht).1 (Or.inl (ht0 t ht))⟩, fun t ht => (hq t ht).2⟩
        · intro s hs t ht h
          exact congrArg Prod.fst (A.symm.injOn (hq s hs).1 (hq t ht).1 h)
        · refine hfibre j _ (hq t ht).1 hj'.1 (Eq.trans ?_ hj'.2.1)
          exact Prod.ext (mul_div_cancel₀ _ (ht0 t ht)) rfl
      have side : ∀ (yt : ℕ → P.T), Tendsto yt atTop (𝓝 y0) →
          (∀ᶠ j in atTop, yt j ∈ A.source ∧ (A (yt j)).2.2 = (A (zt j)).2.2 ∧
            (A (yt j)).1 * (A (yt j)).2.1 = τ j) →
          Tendsto (fun j => (A (yt j)).1) atTop (𝓝 0) ∧
          (∀ᶠ j in atTop, (A (yt j)).1 ≠ 0) ∧
          Tendsto (fun j => ρ j / ‖(A (yt j)).1‖) atTop (𝓝 0) ∧
          ∀ᶠ j in atTop, U j (Φ j (A (yt j)).1) = U j (yt j) := by
        intro yt hyt hgy
        have hct : Tendsto (fun j => A (yt j)) atTop (𝓝 0) := by
          have h := (A.continuousAt hyA).tendsto.comp hyt
          rwa [hA0] at h
        have hne : ∀ᶠ j in atTop, (A (yt j)).1 ≠ 0 ∧ (A (yt j)).2.1 = τ j / (A (yt j)).1 := by
          filter_upwards [hgy, hτ'] with j hj hj0
          have h0 : (A (yt j)).1 ≠ 0 := by
            intro h
            apply hj0
            show τ j = 0
            rw [← hj.2.2, h, zero_mul]
          refine ⟨h0, ?_⟩
          rw [← hj.2.2, mul_div_cancel_left₀ _ h0]
        refine ⟨(hfst.tendsto 0).comp hct, hne.mono fun j hj => hj.1, ?_, ?_⟩
        · have h2 : Tendsto (fun j => ‖(A (yt j)).2.1‖ / r) atTop (𝓝 0) := by
            have h3 := (((hsnd.tendsto 0).comp hct).norm).div_const r
            simpa using h3
          refine h2.congr' ?_
          filter_upwards [hne] with j hj
          rw [hρ, hj.2, norm_div, div_right_comm]
        · filter_upwards [hgy, hne] with j hj hj'
          have h2 : ((A (yt j)).1, τ j / (A (yt j)).1, (A (zt j)).2.2) = A (yt j) :=
            Prod.ext rfl (Prod.ext hj'.2.symm hj.2.1.symm)
          simp only [hΦ, h2, A.left_inv hj.1]
      obtain ⟨z1, z2, z3, z4⟩ := side zt hzt (hgood.mono fun j hj => ⟨hj.1, rfl, rfl⟩)
      obtain ⟨w1, w2, w3, w4⟩ := side wt hwt (by
        filter_upwards [hgood, hsame] with j hj hj' using ⟨hj.2.1, hj'.2.2.2, hj'.2.2.1⟩)
      refine neck_limit J hneck (v := fun j t => U j (Φ j t)) (ρ := ρ) hr0
        (x := fun j => (A (zt j)).1) (x' := fun j => (A (wt j)).1) ?_ z1 w1 z2 w2 z3 w3
        (hPz.congr' ?_) (hPw.congr' ?_)
      · filter_upwards [hvd, hτ'] with j hj hj0
        exact ⟨div_pos (norm_pos_iff.2 hj0) hr0, hj.1, hj.2.trans hηn⟩
      · filter_upwards [z4] with j hj
        rw [hj, hUz j]
      · filter_upwards [w4, hUw] with j hj hj'
        rw [hj, hj']

theorem proved :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
      [ChartedSpace E X] (M : ClosedSymplectic E X) (D : GraphMetrics X), D.DMCompatible →
    (∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ)) →
    ∀ (J : TameJ M) (β : H₂ X) (g n : ℕ), EnergyFacts J → LocalFacts J →
      ∀ a : ℕ → StableMap J β g n,
      ∀ S : Bubbling.Marked D a, S.Rigid → S.NoConcentration → S.Equicontinuous := by
  intro E X _ _ _ _ M D hD _ J β g n _ hL a S hR hNC
  classical
  haveI := M.compact
  haveI := M.hausdorff
  haveI : FirstCountableTopology X := firstCountable_of_charts E
  letI := D.curves.points g (n + S.ℓ)
  letI := D.curves.curves g (n + S.ℓ)
  intro N hN hdiag
  by_contra hc
  have hbad : ∀ m : ℕ, ∃ᶠ k in atTop, ∃ z w : (a (S.idx k)).domain.curve.C,
      dist (intoUniversal (S.L k).curve z) (intoUniversal (S.L k).curve w) < 1 / (m + 1) ∧
        ((a (S.idx k)).u z, (a (S.idx k)).u w) ∉ N := by
    intro m h
    refine hc ⟨1 / (m + 1), by positivity, ?_⟩
    filter_upwards [h] with k hk z w hd
    by_contra hn
    exact hk ⟨z, w, hd, hn⟩
  obtain ⟨k, hk, hzw⟩ := extraction_forall_of_frequently hbad
  choose z w hd hn using hzw
  have hsr : stableRange g (n + S.ℓ) := stableRange_of_rigid S.C.val hR
  obtain ⟨⟨A, hA⟩, -⟩ := hD
  set x0 : StableClasses g (n + S.ℓ) :=
    DMcoarsePoint (markedRelation g (n + S.ℓ)) S.C with hx0
  set P := A g (n + S.ℓ) hsr x0 with hPdef
  obtain ⟨hPhol, hatlas, -, -⟩ := hA g (n + S.ℓ) hsr
  have hPh : CurvePatchHolomorphic P := hPhol x0
  obtain ⟨-, hT2S, hcP, hT2P, hcoarse, hpatch, -, -⟩ := hatlas
  obtain ⟨⟨b0, hb0⟩, -, -, htc, hto, hbg, -⟩ := hpatch x0
  haveI : T2Space P.B := P.geom.base_hausdorff
  haveI : T2Space P.T := P.geom.total_hausdorff
  haveI : FirstCountableTopology P.T := firstCountable_of_charts (TotalModel g (n + S.ℓ))
  -- pass to convergent subsequences
  set ιz : ℕ → PointedClasses g (n + S.ℓ) := fun m => intoUniversal (S.L (k m)).curve (z m)
    with hιz
  set ιw : ℕ → PointedClasses g (n + S.ℓ) := fun m => intoUniversal (S.L (k m)).curve (w m)
    with hιw
  obtain ⟨p, -, φ1, hφ1, hp⟩ := (isCompact_univ (X := PointedClasses g (n + S.ℓ))).tendsto_subseq
    (x := ιz) (fun _ => Set.mem_univ _)
  obtain ⟨Pz, -, φ2, hφ2, hPz⟩ := (isCompact_univ (X := X)).tendsto_subseq
    (x := fun m => (a (S.idx (k (φ1 m)))).u (z (φ1 m))) (fun _ => Set.mem_univ _)
  obtain ⟨Pw, -, φ3, hφ3, hPw⟩ := (isCompact_univ (X := X)).tendsto_subseq
    (x := fun m => (a (S.idx (k (φ1 (φ2 m))))).u (w (φ1 (φ2 m)))) (fun _ => Set.mem_univ _)
  set φ : ℕ → ℕ := fun m => φ1 (φ2 (φ3 m)) with hφ
  have hφm : StrictMono φ := hφ1.comp (hφ2.comp hφ3)
  have hpz : Tendsto (fun m => ιz (φ m)) atTop (𝓝 p) :=
    hp.comp (hφ2.comp hφ3).tendsto_atTop
  have hpw : Tendsto (fun m => ιw (φ m)) atTop (𝓝 p) := by
    refine hpz.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun m => (hd (φ m)).le) ?_)
    exact (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφm.tendsto_atTop
  have hPz' : Tendsto (fun m => (a (S.idx (k (φ m)))).u (z (φ m))) atTop (𝓝 Pz) :=
    hPz.comp hφ3.tendsto_atTop
  have hPw' : Tendsto (fun m => (a (S.idx (k (φ m)))).u (w (φ m))) atTop (𝓝 Pw) := hPw
  suffices hPQ : Pz = Pw by
    subst hPQ
    obtain ⟨m, hm⟩ := ((hPz'.prod_mk_nhds hPw').eventually (hN.mem_nhds (hdiag rfl))).exists
    exact hn (φ m) hm
  -- the limit point of the universal curve lies over the limit curve
  have hcp : UniversalCurve.coarseProjQuot (markedRelation g (n + S.ℓ)) p = x0 := by
    have h1 := (hcoarse.tendsto p).comp hpz
    have h2 := S.conv.comp (hk.comp hφm).tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  obtain ⟨y0, hy0⟩ : ∃ y0 : P.T, P.total y0 = p := by
    obtain ⟨⟨A', x'⟩, hA'⟩ := Quotient.exists_rep p
    have h1 : DMcoarsePoint (markedRelation g (n + S.ℓ)) (P.obj b0) =
        DMcoarsePoint (markedRelation g (n + S.ℓ)) A' := by
      have h2 : DMcoarsePoint (markedRelation g (n + S.ℓ)) A' = x0 := by
        rw [← hcp, ← hA']
        rfl
      rw [h2]
      exact hb0
    obtain ⟨f, hf, hfm⟩ := (DMcoarsePoint_eq _ _ _).1 h1
    refine ⟨(P.realise b0 (f.symm x')).val, ?_⟩
    rw [total_realise, ← hA']
    exact Quotient.sound (s := UniversalCurve.setoid (markedRelation g (n + S.ℓ)))
      (a := ⟨P.obj b0, f.symm x'⟩) (b := ⟨A', x'⟩) ⟨f, hf, hfm, f.apply_symm_apply x'⟩
  have hrig : Subsingleton (automorphismGroup (markedRelation g (n + S.ℓ)) (P.obj b0).val) := by
    have h1 : DMcoarsePoint (markedRelation g (n + S.ℓ)) (P.obj b0) =
        DMcoarsePoint (markedRelation g (n + S.ℓ)) S.C := hb0
    obtain ⟨f, hf, hfm⟩ := (DMcoarsePoint_eq _ _ _).1 h1
    haveI : Subsingleton (automorphismGroup (markedRelation g (n + S.ℓ)) S.C.val) := hR
    exact (conjugateWith_injective (markedRelation g (n + S.ℓ)) f hf hfm).subsingleton
  -- lift both sequences to the total space
  have hlift : Tendsto (fun m => (ιz (φ m), ιw (φ m))) atTop
      (𝓝 (Prod.map P.total P.total (y0, y0))) := by
    rw [Prod.map_apply, hy0]
    exact hpz.prod_mk_nhds hpw
  obtain ⟨ψ, hψ, t, ht, htf⟩ := exists_lift_seq (hto.prodMap hto) hlift
  have htz : Tendsto (fun j => (t j).1) atTop (𝓝 y0) := (continuous_fst.tendsto _).comp ht
  have htw : Tendsto (fun j => (t j).2) atTop (𝓝 y0) := (continuous_snd.tendsto _).comp ht
  have htotz : ∀ j, P.total (t j).1 = ιz (φ (ψ j)) := fun j => congrArg Prod.fst (htf j)
  have htotw : ∀ j, P.total (t j).2 = ιw (φ (ψ j)) := fun j => congrArg Prod.snd (htf j)
  have hover : ∀ j, ∃ γ : P.G, γ • P.F.proj (t j).1 = P.F.proj (t j).2 := by
    intro j
    refine (hbg _ _).1 ?_
    rw [← P.over, ← P.over, htotz j, htotw j]
    rfl
  choose γ hγ using hover
  obtain ⟨γ1, ψ2, hψ2, hγ1⟩ := exists_constant_subseq γ
  have hψ2t := hψ2.tendsto_atTop
  -- the base point of the lift has trivial stabiliser
  have hby : P.base (P.F.proj y0) = x0 := by
    rw [← P.over, hy0, hcp]
  have hrigy : ∀ γ' : P.G, γ' • P.F.proj y0 = P.F.proj y0 → γ' = 1 := by
    intro γ' h
    obtain ⟨δ, hδ⟩ := (hbg b0 (P.F.proj y0)).1 (hb0.trans hby.symm)
    have h1 : (δ⁻¹ * γ' * δ) • b0 = b0 := by
      rw [mul_smul, mul_smul, hδ, h, ← hδ, inv_smul_smul]
    have h2 := stabilizer_trivial P b0 hrig _ h1
    have h3 := congrArg (fun s => δ * s * δ⁻¹) h2
    simpa [mul_assoc] using h3
  have hbz : Tendsto (fun j => P.F.proj (t (ψ2 j)).1) atTop (𝓝 (P.F.proj y0)) :=
    (P.F.proj_continuous.tendsto y0).comp (htz.comp hψ2t)
  have hbw : Tendsto (fun j => P.F.proj (t (ψ2 j)).2) atTop (𝓝 (P.F.proj y0)) :=
    (P.F.proj_continuous.tendsto y0).comp (htw.comp hψ2t)
  have hγ11 : γ1 = 1 := by
    refine hrigy γ1 ?_
    have h1 : Tendsto (fun j => γ1 • P.F.proj (t (ψ2 j)).1) atTop (𝓝 (γ1 • P.F.proj y0)) :=
      ((P.actB γ1).continuous.tendsto _).comp hbz
    refine tendsto_nhds_unique h1 (hbw.congr fun j => ?_)
    rw [← hγ (ψ2 j), hγ1 j]
  have hfib : ∀ j, P.F.proj (t (ψ2 j)).2 = P.F.proj (t (ψ2 j)).1 := by
    intro j
    rw [← hγ (ψ2 j), hγ1 j, hγ11, one_smul]
  have hstab : ∀ᶠ j in atTop, ∀ γ' : P.G,
      γ' • P.F.proj (t (ψ2 j)).1 = P.F.proj (t (ψ2 j)).1 → γ' = 1 := by
    rw [eventually_all]
    intro γ'
    by_cases h1 : γ' = 1
    · exact Eventually.of_forall fun _ _ => h1
    have h2 : γ' • P.F.proj y0 ≠ P.F.proj y0 := fun h => h1 (hrigy γ' h)
    have h3 : Tendsto (fun j => γ' • P.F.proj (t (ψ2 j)).1) atTop (𝓝 (γ' • P.F.proj y0)) :=
      ((P.actB γ').continuous.tendsto _).comp hbz
    obtain ⟨V, W, hV, hW, hVm, hWm, hVW⟩ := t2_separation h2
    filter_upwards [h3 (hV.mem_nhds hVm), hbz (hW.mem_nhds hWm)] with j hj hj' h
    have hj2 : γ' • P.F.proj (t (ψ2 j)).1 ∈ V := hj
    rw [h] at hj2
    exact absurd hj' (Set.disjoint_left.1 hVW hj2)
  -- isomorphisms from the fibres of the patch to the marked domains
  set K : ℕ → ℕ := fun j => k (φ (ψ (ψ2 j))) with hK
  have hKm : StrictMono K := hk.comp (hφm.comp (hψ.comp hψ2))
  have hiso : ∀ (j : ℕ) (y : P.T) (h : P.F.proj y = P.F.proj (t (ψ2 j)).1)
      (x : (a (S.idx (K j))).domain.curve.C),
      P.total y = intoUniversal (S.L (K j)).curve x →
      ∃ e : MarkedCurve.Iso (P.obj (P.F.proj (t (ψ2 j)).1)).val (S.L (K j)).curve.val,
        e.hom ((P.realise _).symm ⟨y, h⟩) = x := by
    intro j y h x hx
    rw [total_eq P y _ h] at hx
    obtain ⟨f, hf, hfm, hfx⟩ := Quotient.exact hx
    obtain ⟨e, he⟩ := iso_mem_iff.1 hf
    refine ⟨e, ?_⟩
    rw [he]
    exact hfx
  have hez : ∀ j, ∃ e : MarkedCurve.Iso (P.obj (P.F.proj (t (ψ2 j)).1)).val (S.L (K j)).curve.val,
      e.hom ((P.realise _).symm ⟨(t (ψ2 j)).1, rfl⟩) = z (φ (ψ (ψ2 j))) := fun j =>
    hiso j _ rfl _ (htotz (ψ2 j))
  choose e he using hez
  have heW : ∀ᶠ j in atTop, ∀ h : P.F.proj (t (ψ2 j)).2 = P.F.proj (t (ψ2 j)).1,
      (e j).hom ((P.realise _).symm ⟨(t (ψ2 j)).2, h⟩) = w (φ (ψ (ψ2 j))) := by
    filter_upwards [hstab] with j hj h
    obtain ⟨e', he'⟩ := hiso j _ h _ (htotw (ψ2 j))
    have h1 := automorphism_trivial P _ hj (e'.trans (e j).symm)
      ((P.realise _).symm ⟨(t (ψ2 j)).2, h⟩)
    have h2 : (e j).hom.symm (e'.hom ((P.realise _).symm ⟨(t (ψ2 j)).2, h⟩)) =
        (P.realise _).symm ⟨(t (ψ2 j)).2, h⟩ := h1
    have h3 := congrArg (e j).hom h2
    rw [Equiv.apply_symm_apply] at h3
    exact h3.symm.trans he'
  refine local_limit J hL hsr P hPh htc (fun j => a (S.idx (K j))) (fun j => S.L (K j))
    (fun j => z (φ (ψ (ψ2 j)))) (fun j => w (φ (ψ (ψ2 j)))) y0 (fun j => (t (ψ2 j)).1)
    (fun j => (t (ψ2 j)).2) (htz.comp hψ2t) (htw.comp hψ2t) hfib e (fun j h => he j) heW ?_
    Pz Pw (hPz'.comp (hψ.comp hψ2).tendsto_atTop) (hPw'.comp (hψ.comp hψ2).tendsto_atTop)
  intro η hη
  obtain ⟨δ, hδ, h⟩ := hNC η hη
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  have h1 : Tendsto (fun j => ιz (φ (ψ (ψ2 j)))) atTop (𝓝 p) :=
    hpz.comp (hψ.comp hψ2).tendsto_atTop
  have h2 : ∀ᶠ j in atTop, dist (ιz (φ (ψ (ψ2 j)))) p < δ / 2 :=
    h1.eventually (Metric.ball_mem_nhds p (half_pos hδ))
  filter_upwards [h2, hKm.tendsto_atTop.eventually h] with j hj hj'
  refine le_trans (surfaceEnergy_mono J _ _ fun q hq => ?_) (hj' (z (φ (ψ (ψ2 j)))))
  show dist _ (ιz (φ (ψ (ψ2 j)))) < δ
  rw [Set.mem_setOf_eq, hy0] at hq
  calc dist (intoUniversal (S.L (K j)).curve ((a (S.idx (K j))).domain.curve.ν q))
        (ιz (φ (ψ (ψ2 j))))
      ≤ dist (intoUniversal (S.L (K j)).curve ((a (S.idx (K j))).domain.curve.ν q)) p +
        dist p (ιz (φ (ψ (ψ2 j)))) := dist_triangle _ _ _
    _ < δ / 2 + δ / 2 := add_lt_add hq (by rwa [dist_comm])
    _ = δ := add_halves δ

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck.Basic
end
