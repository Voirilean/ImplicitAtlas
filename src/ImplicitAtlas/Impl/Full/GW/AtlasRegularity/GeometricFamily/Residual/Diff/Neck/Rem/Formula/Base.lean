import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Formula.Seam

/-!
# Compactness of the base one-jets

For `p` near `0` the one-jets of the base map `g.flat p j b` over all necks and ends lie in one
compact set.  Its value part is made of the images of the unpreglued maps over a finite cylinder
together with a small ball around the node, so it lies in the domain of the tubular exponential.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyResidualNeckRem
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW.AtlasFamilyFibres
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckGeom
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
open Set Filter
open scoped Topology ContDiff Classical Manifold

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Formula

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

variable {I : Context}

lemma abs_apply_le_norm (x : PlaneCoord) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.abs_le_sqrt ?_
  have h := Finset.single_le_sum (f := fun j : Fin 2 => ‖x j‖ ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)
  simpa only [Real.norm_eq_abs, sq_abs] using h

lemma opNorm_le_of_planeDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : PlaneCoord →L[ℝ] E) {C : ℝ} (hC : 0 ≤ C) (h : ∀ d : Fin 2, ‖L (planeDir d)‖ ≤ C) :
    ‖L‖ ≤ 2 * C := by
  refine L.opNorm_le_bound (by positivity) fun x => ?_
  have hx : x = x 0 • planeDir 0 + x 1 • planeDir 1 := by
    ext i; fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]
  have hn : ∀ i : Fin 2, |x i| ≤ ‖x‖ := fun i => abs_apply_le_norm x i
  have hLx : L x = x 0 • L (planeDir 0) + x 1 • L (planeDir 1) := by
    conv_lhs => rw [hx]
    rw [map_add, map_smul, map_smul]
  rw [hLx]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h0 := mul_le_mul (hn 0) (h 0) (norm_nonneg _) (norm_nonneg x)
  have h1 := mul_le_mul (hn 1) (h 1) (norm_nonneg _) (norm_nonneg x)
  nlinarith

lemma cutoff_deriv_bound (g : G I) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, ‖deriv g.blend.χ t‖ ≤ M := by
  have hc : Continuous (deriv g.blend.χ) :=
    g.blend.smooth.continuous_deriv (by exact_mod_cast le_top)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hM t ht).trans (le_max_left _ _)
  · rw [mem_Icc, not_and_or, not_le, not_le] at ht
    have h0 : deriv g.blend.χ t = 0 := by
      rcases ht with ht | ht
      · have : g.blend.χ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds ht] with s hs using g.blend.zero_of_nonpos s (le_of_lt hs)
        rw [this.deriv_eq, deriv_const]
      · have : g.blend.χ =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds ht] with s hs using g.blend.one_of_one_le s (le_of_lt hs)
        rw [this.deriv_eq, deriv_const]
    rw [h0, norm_zero]
    exact le_max_right _ _

/-- The compactness statement at one node. -/
lemma node_base (g : G I) (hg : g.Good) (j : Fin g.D.N) :
    ∃ (K : Set (JetBase I)) (ρ : ℝ), 0 < ρ ∧ IsCompact K ∧
      Set.prod K (Metric.closedBall (0 : JetField I) ρ) ⊆ psiDom g j ∧
      ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ b : Bool, ∀ y ∈ AtlasFamilyNeck.interior (p.1 j),
        (AtlasFamilyNeck.position g p j b y,
          fderiv ℝ (AtlasFamilyNeck.position g p j b) y) ∈ K := by
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hΩ_open : IsOpen g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- the unpreglued maps
  have hold : ∀ b : Bool, ∃ ε : ℝ, 0 < ε ∧ ContDiffOn ℝ ∞ (oldPlane g j b) {y | -ε < y 1} ∧
      (∀ y : PlaneCoord, -ε < y 1 → oldPlane g j b (y + planeDir 0) = oldPlane g j b y) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ y : PlaneCoord, 0 ≤ y 1 →
        ‖oldPlane g j b y‖ ≤ C * Real.exp (-y 1) ∧
        ‖fderiv ℝ (oldPlane g j b) y‖ ≤ 2 * C := by
    intro b
    obtain ⟨ε, hε0, _, hsm, hper, C, hC0, hdec⟩ := oldPlane_smooth_and_decay g hg j b
    refine ⟨ε, hε0, hsm, hper, C, hC0, fun y hy => ⟨(hdec y hy).1, ?_⟩⟩
    refine opNorm_le_of_planeDir _ hC0 fun d => ?_
    have h1 : ‖fderiv ℝ (oldPlane g j b) y (planeDir d)‖ ≤ C * Real.exp (-y 1) :=
      (hdec y hy).2 [d] (by simp) (by simp; omega)
    exact h1.trans (mul_le_of_le_one_right hC0 (Real.exp_le_one_iff.2 (by linarith)))
  have hC : ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Bool) (y : PlaneCoord), 0 ≤ y 1 →
      ‖oldPlane g j b y‖ ≤ C * Real.exp (-y 1) ∧ ‖fderiv ℝ (oldPlane g j b) y‖ ≤ 2 * C := by
    obtain ⟨_, _, _, _, C₁, hC₁, h₁⟩ := hold true
    obtain ⟨_, _, _, _, C₂, hC₂, h₂⟩ := hold false
    refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), fun b y hy => ?_⟩
    cases b
    · exact ⟨(h₂ y hy).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le),
        (h₂ y hy).2.trans (by linarith [le_max_right C₁ C₂])⟩
    · exact ⟨(h₁ y hy).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le),
        (h₁ y hy).2.trans (by linarith [le_max_left C₁ C₂])⟩
  obtain ⟨C, hC0, hd⟩ := hC
  have hold_dom : ∀ (b : Bool) (y : PlaneCoord), 0 ≤ y 1 →
      oldPlane g j b y ∈ expDom g (g.node j) := by
    intro b y hy
    have hpre := ((hg.2.2.2.2.1.2.2 0 hp0).2.2.2 j).2 b y ⟨hy, Or.inl rfl⟩
    have h := hpre.2.1
    have h0j : (0 : g.D.P).1 j = 0 := rfl
    have heq : g.flat 0 j b (y 1, y 0) = oldPlane g j b y := by
      simp [G.flat, h0j, oldPlane]
    rw [heq] at h
    exact h
  -- the ball around the node and the length of the finite cylinder
  obtain ⟨η₀, hη₀, hηsub⟩ := Metric.isOpen_iff.1 (expDom_open hg (g.node j)) 0 (zero_dom hg _)
  let η : ℝ := η₀ / 2
  have hη : 0 < η := half_pos hη₀
  have hevT : ∀ᶠ T : ℝ in atTop, C * Real.exp (-T) < η ∧ 2 ≤ T := by
    have h : Tendsto (fun T : ℝ => C * Real.exp (-T)) atTop (𝓝 (C * 0)) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
    rw [mul_zero] at h
    exact (h.eventually (gt_mem_nhds hη)).and (eventually_ge_atTop 2)
  obtain ⟨T, hT, hT2⟩ := hevT.exists
  let emb : ℝ × ℝ → PlaneCoord := fun q => q.1 • planeDir 0 + q.2 • planeDir 1
  have hemb : ∀ y : PlaneCoord, emb (y 0, y 1) = y := fun y => by
    ext i; fin_cases i <;> simp [emb, planeDir, EuclideanSpace.single_apply]
  have hemb1 : ∀ q : ℝ × ℝ, (emb q) 1 = q.2 := fun q => by
    simp [emb, planeDir, EuclideanSpace.single_apply]
  let S : Set PlaneCoord := emb '' (Icc (0 : ℝ) 1 ×ˢ Icc 0 T)
  have hS : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).image
      ((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const))
  let X0 : Set I.V := (⋃ b : Bool, oldPlane g j b '' S) ∪ Metric.closedBall 0 η
  have hX0c : IsCompact X0 := by
    refine (isCompact_iUnion fun b => ?_).union (isCompact_closedBall _ _)
    obtain ⟨ε, hε, hsm, -⟩ := hold b
    refine hS.image_of_continuousOn (hsm.continuousOn.mono fun y hy => ?_)
    obtain ⟨q, hq, rfl⟩ := hy
    change -ε < (emb q) 1
    rw [hemb1]
    linarith [hq.2.1]
  have hX0d : X0 ⊆ expDom g (g.node j) := by
    rintro x (hx | hx)
    · obtain ⟨b, y, hy, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨q, hq, rfl⟩ := hy
      exact hold_dom b (emb q) (by rw [hemb1]; exact hq.2.1)
    · exact hηsub (Metric.closedBall_subset_ball (half_lt_self hη₀) hx)
  have hmemX : ∀ (b : Bool) (z : PlaneCoord), 0 ≤ z 1 → ∀ c ∈ Icc (0 : ℝ) 1,
      (z 1 ≤ T → c = 1) → c • oldPlane g j b z ∈ X0 := by
    intro b z hz c hc hc1
    by_cases hzT : z 1 ≤ T
    · refine Or.inl (mem_iUnion.2 ⟨b, ?_⟩)
      rw [hc1 hzT, one_smul]
      obtain ⟨ε, hε, -, hper, -⟩ := hold b
      let f : ℝ → I.V := fun t => oldPlane g j b (emb (t, z 1))
      have hP : Function.Periodic f 1 := fun t => by
        have heq : emb (t + 1, z 1) = emb (t, z 1) + planeDir 0 := by
          simp only [emb, add_smul, one_smul]; abel
        change oldPlane g j b (emb (t + 1, z 1)) = oldPlane g j b (emb (t, z 1))
        rw [heq]
        exact hper _ (by rw [hemb1]; change -ε < z 1; linarith)
      have h1 : f (Int.fract (z 0)) = f (z 0) := by
        have h := hP.sub_int_mul_eq ⌊z 0⌋ (x := z 0)
        rw [mul_one] at h
        exact h
      have h2 : f (z 0) = oldPlane g j b z := by
        change oldPlane g j b (emb (z 0, z 1)) = _
        rw [hemb]
      exact ⟨emb (Int.fract (z 0), z 1),
        ⟨_, ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hz, hzT⟩, rfl⟩, h1.trans h2⟩
    · push_neg at hzT
      refine Or.inr ?_
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.1]
      calc c * ‖oldPlane g j b z‖ ≤ ‖oldPlane g j b z‖ := mul_le_of_le_one_left (norm_nonneg _) hc.2
        _ ≤ C * Real.exp (-z 1) := (hd b z hz).1
        _ ≤ C * Real.exp (-T) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hC0
        _ ≤ η := hT.le
  -- derivative bound of the flattened maps
  obtain ⟨Mχ, hMχ0, hMχ⟩ := cutoff_deriv_bound g
  let M : ℝ := 2 * C + Mχ * C
  have hMC : 2 * C ≤ M := le_add_of_nonneg_right (mul_nonneg hMχ0 hC0)
  have hflatD : ∀ (L : ℝ) (b : Bool) (z : PlaneCoord), 0 < z 1 →
      DifferentiableAt ℝ (fun z : PlaneCoord => g.blend.χ (L - z 1) • oldPlane g j b z) z ∧
      ‖fderiv ℝ (fun z : PlaneCoord => g.blend.χ (L - z 1) • oldPlane g j b z) z‖ ≤ M := by
    intro L b z hz
    obtain ⟨ε, hε, hsm, -⟩ := hold b
    have hf : DifferentiableAt ℝ (oldPlane g j b) z :=
      (hsm.contDiffAt ((isOpen_lt continuous_const coord1_cont).mem_nhds
        (show -ε < z 1 by linarith))).differentiableAt (by simp)
    let pr : PlaneCoord →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    have hc : HasFDerivAt (fun z : PlaneCoord => g.blend.χ (L - z 1))
        ((deriv g.blend.χ (L - z 1)) • (-pr)) z := by
      have h1 : HasDerivAt g.blend.χ (deriv g.blend.χ (L - z 1)) (L - z 1) :=
        (g.blend.smooth.differentiable (by exact_mod_cast le_top)).differentiableAt.hasDerivAt
      have h2 : HasFDerivAt (fun z : PlaneCoord => L - z 1) (-pr) z := pr.hasFDerivAt.const_sub L
      exact h1.comp_hasFDerivAt z h2
    have h := hc.smul hf.hasFDerivAt
    refine ⟨h.differentiableAt, ?_⟩
    rw [h.fderiv]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (g.blend.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (g.blend.le_one _)).trans (hd b z hz.le).2
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      have hpr : ‖pr‖ ≤ 1 := by
        refine pr.opNorm_le_bound zero_le_one fun x => ?_
        rw [one_mul]
        rw [Real.norm_eq_abs]
        exact abs_apply_le_norm x 1
      have h1 : ‖(deriv g.blend.χ (L - z 1)) • (-pr)‖ ≤ Mχ := by
        refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
        rw [norm_neg]
        exact (mul_le_mul (hMχ _) hpr (norm_nonneg _) hMχ0).trans (by rw [mul_one])
      have h2 : ‖oldPlane g j b z‖ ≤ C :=
        (hd b z hz.le).1.trans (mul_le_of_le_one_right hC0 (Real.exp_le_one_iff.2 (by linarith)))
      exact mul_le_mul h1 h2 (norm_nonneg _) hMχ0
  -- the domain of the tubular exponential
  have hzero : X0 ×ˢ ({0} : Set I.R) ⊆ exp2Dom g j := by
    rintro ⟨x, u⟩ ⟨hx, hu⟩
    rw [mem_singleton_iff] at hu
    dsimp only at hu hx
    subst hu
    refine ⟨hX0d hx, ?_⟩
    simp only [map_zero]
    exact (hg.2.2.2.1.2.2.2.2.2.1 _).1
  obtain ⟨δ, hδ0, hδ⟩ :=
    (hX0c.prod isCompact_singleton).exists_thickening_subset_open (exp2Dom_open hg j) hzero
  haveI : ProperSpace (PlaneCoord →L[ℝ] I.V) := FiniteDimensional.proper_real _
  refine ⟨X0 ×ˢ Metric.closedBall (0 : PlaneCoord →L[ℝ] I.V) M, δ / 2, half_pos hδ0,
    hX0c.prod (isCompact_closedBall _ _), ?_, ?_⟩
  · rintro ⟨⟨x, P⟩, ⟨u, Q⟩⟩ hq
    have hx : x ∈ X0 := hq.1.1
    have hv : (u, Q) ∈ Metric.closedBall (0 : JetField I) (δ / 2) := hq.2
    refine hδ (Metric.mem_thickening_iff.2 ⟨(x, 0), ⟨hx, rfl⟩, ?_⟩)
    change dist (x, u) (x, (0 : I.R)) < δ
    rw [Prod.dist_eq]
    dsimp only
    rw [dist_self, dist_zero_right]
    have hu : ‖u‖ ≤ δ / 2 := (norm_fst_le (u, Q)).trans (mem_closedBall_zero_iff.1 hv)
    exact max_lt hδ0 (lt_of_le_of_lt hu (half_lt_self hδ0))
  · have hpj : Tendsto (fun p : g.D.P => ‖p.1 j‖) (𝓝 0) (𝓝 0) := by
      have h : Continuous (fun p : g.D.P => ‖p.1 j‖) :=
        ((continuous_apply j).comp continuous_fst).norm
      have h0 := h.tendsto 0
      have e : ‖(0 : g.D.P).1 j‖ = 0 := by
        have h0j : (0 : g.D.P).1 j = 0 := rfl
        rw [h0j, norm_zero]
      rwa [e] at h0
    filter_upwards [hΩ_open.mem_nhds hp0,
      hpj.eventually (gt_mem_nhds (Real.exp_pos (-6 * (T + 2))))] with p hp hsmall
    intro b y hy
    have hy0 : 0 < y 1 := hy.1
    change (flatPlane g p j b y, fderiv ℝ (flatPlane g p j b) y) ∈ _
    suffices h : flatPlane g p j b y ∈ X0 ∧ ‖fderiv ℝ (flatPlane g p j b) y‖ ≤ M by
      exact ⟨h.1, mem_closedBall_zero_iff.2 h.2⟩
    by_cases ha : p.1 j = 0
    · have heq : flatPlane g p j b = oldPlane g j b := by
        funext z; simp [flatPlane, G.flat, ha, oldPlane]
      rw [heq]
      refine ⟨?_, (hd b y hy0.le).2.trans hMC⟩
      have h := hmemX b y hy0.le 1 ⟨zero_le_one, le_rfl⟩ (fun _ => rfl)
      rwa [one_smul] at h
    · have hS4 : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
      have hL : T + 2 < length (p.1 j) := by
        have hlog : Real.log ‖p.1 j‖ < -6 * (T + 2) := by
          rw [Real.log_lt_iff_lt_exp (norm_pos_iff.2 ha)]
          exact hsmall
        unfold length
        linarith
      have htrue : ∀ z ∈ AtlasFamilyNeck.interior (p.1 j),
          flatPlane g p j true z ∈ X0 ∧ ‖fderiv ℝ (flatPlane g p j true) z‖ ≤ M := by
        intro z hz
        have hz0 : 0 < z 1 := hz.1
        have hz6 : z 1 < 6 * length (p.1 j) := hz.2.resolve_left ha
        by_cases h5 : z 1 < 5 * length (p.1 j)
        · have hev : flatPlane g p j true =ᶠ[𝓝 z]
              fun z => g.blend.χ (length (p.1 j) - z 1) • oldPlane g j true z := by
            filter_upwards [(isOpen_lt coord1_cont continuous_const).mem_nhds h5] with x hx
            exact flat_window ha true (show (x 1, x 0).1 ≤ 5 * length (p.1 j) from le_of_lt hx)
          rw [hev.eq_of_nhds, hev.fderiv_eq]
          refine ⟨hmemX true z hz0.le _ ⟨g.blend.nonneg _, g.blend.le_one _⟩ (fun h => ?_),
            (hflatD _ true z hz0).2⟩
          exact g.blend.one_of_one_le _ (by linarith)
        · push_neg at h5
          have hsz : (seam (p.1 j) z) 1 = 6 * length (p.1 j) - z 1 := seam_apply_one_pf _ _
          have hsz0 : 0 < (seam (p.1 j) z) 1 := by rw [hsz]; linarith
          have hev : flatPlane g p j true =ᶠ[𝓝 z]
              fun z => (fun x : PlaneCoord => g.blend.χ (length (p.1 j) - x 1) •
                oldPlane g j false x) (seam (p.1 j) z) := by
            have hlt : length (p.1 j) < z 1 := by linarith
            filter_upwards [(isOpen_lt continuous_const coord1_cont).mem_nhds hlt] with x hx
            have hs := flat_seam (g := g) ha hS4 true (x 1, x 0)
            have h5' : (seam (p.1 j) x) 1 ≤ 5 * length (p.1 j) := by
              rw [seam_apply_one_pf]; linarith [show length (p.1 j) < x 1 from hx]
            change g.flat p j true (x 1, x 0) = _
            rw [← hs, seamPoint_eq, flat_window ha (!true) h5']
            rfl
          have hdiff := (hflatD (length (p.1 j)) false _ hsz0).1
          rw [hev.eq_of_nhds, hev.fderiv_eq,
            fderiv_comp_seam (p.1 j) (fun x : PlaneCoord => g.blend.χ (length (p.1 j) - x 1) •
              oldPlane g j false x) hdiff, norm_neg]
          refine ⟨hmemX false _ hsz0.le _ ⟨g.blend.nonneg _, g.blend.le_one _⟩ (fun h => ?_),
            (hflatD _ false _ hsz0).2⟩
          exact g.blend.one_of_one_le _ (by linarith)
      cases b
      · have hsy := seam_mem_interior ha hy
        have hdiff : DifferentiableAt ℝ (flatPlane g p j true) (seam (p.1 j) y) := by
          obtain ⟨ε, hε0, _, hsm, _⟩ := flatPlane_smooth_and_decay hg hp j true (Or.inr rfl)
          have hU : IsOpen {y' : PlaneCoord |
              -ε < y' 1 ∧ (p.1 j = 0 ∨ y' 1 < 6 * length (p.1 j) + ε)} := by
            have : {y' : PlaneCoord | -ε < y' 1 ∧ (p.1 j = 0 ∨ y' 1 < 6 * length (p.1 j) + ε)} =
                {y' | -ε < y' 1} ∩ {y' | y' 1 < 6 * length (p.1 j) + ε} := by ext y'; simp [ha]
            rw [this]
            exact (isOpen_lt continuous_const coord1_cont).inter
              (isOpen_lt coord1_cont continuous_const)
          refine (hsm.contDiffAt (hU.mem_nhds ⟨?_, Or.inr ?_⟩)).differentiableAt (by simp)
          · linarith [hsy.1]
          · linarith [hsy.2.resolve_left ha]
        rw [flatPlane_false_eq ha hS4, fderiv_comp_seam _ _ hdiff, norm_neg]
        exact htrue _ hsy
      · exact htrue y hy

/-- The base one-jets of all necks and ends lie in compact sets which, thickened in the field
directions, stay in the domain of `psi`. -/
lemma base_jets (g : G I) (hg : g.Good) :
    ∃ (K : Fin g.D.N → Set (JetBase I)) (ρ : ℝ), 0 < ρ ∧
      (∀ j, IsCompact (K j) ∧
        Set.prod (K j) (Metric.closedBall (0 : JetField I) ρ) ⊆ psiDom g j) ∧
      ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ j b, ∀ y ∈ AtlasFamilyNeck.interior (p.1 j),
        (AtlasFamilyNeck.position g p j b y,
          fderiv ℝ (AtlasFamilyNeck.position g p j b) y) ∈ K j := by
  choose K r hr hK hsub hev using node_base g hg
  obtain ⟨ρ, hρ, hle⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ j, ρ ≤ r j := by
    rcases isEmpty_or_nonempty (Fin g.D.N) with h | h
    · exact ⟨1, one_pos, fun j => (h.false j).elim⟩
    · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
      exact ⟨r j₀, hr j₀, fun j => hj₀ j (Finset.mem_univ _)⟩
  refine ⟨K, ρ, hρ, fun j => ⟨hK j, fun q hq => hsub j ⟨hq.1, ?_⟩⟩, eventually_all.2 hev⟩
  exact Metric.closedBall_subset_closedBall (hle j) hq.2

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Formula
