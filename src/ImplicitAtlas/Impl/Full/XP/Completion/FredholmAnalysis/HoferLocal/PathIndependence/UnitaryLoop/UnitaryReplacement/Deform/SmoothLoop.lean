import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform.SmoothLoopHelpers

/-!
# Step 4: Fixed-`η` 3D mollification and linear tubular blend to a jointly smooth end-fixed loop
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform

open Set Filter Topology MeasureTheory Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open scoped Manifold ContDiff ENNReal

private theorem exists_smooth_retraction_target (T : FloerTarget) [Nonempty T.M] :
    letI := T.σ.manifold; letI := T.σ.finite
    ∃ (N : ℕ) (e : T.M → EuclideanSpace ℝ (Fin N)) (ε : ℝ) (r : EuclideanSpace ℝ (Fin N) → T.M),
      0 < ε ∧ ContMDiff T.I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e ∧ (∀ x, r (e x) = x) ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) T.I ∞ r (thickening ε (range e)) := by
  letI := T.σ.manifold; letI := T.σ.finite
  exact FloerLinearization.Index.exists_smooth_retraction_mdiff (I := T.I) (M := T.M) T.boundaryless

open scoped unitInterval

variable {T : FloerTarget}

private lemma euclid_apply_le_norm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ‖v i‖ ≤ ‖v‖ := by
  have hsq : ‖v i‖ ^ 2 ≤ ∑ j : Fin n, ‖v j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i)
  calc ‖v i‖ = √(‖v i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(∑ j : Fin n, ‖v j‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ‖v‖ := (EuclideanSpace.norm_eq v).symm

private lemma pt_eta_eq (y : PlaneCoord) : FloerEndMap.Tube.pt (y 0) (y 1) = y := by
  ext j; fin_cases j <;> simp [FloerEndMap.Tube.pt_zero, FloerEndMap.Tube.pt_one]

private lemma isCompact_closure_thickening_sl {V : Set PlaneCoord} (hVc : IsCompact (closure V))
    {δ : ℝ} (_hδ : 0 < δ) : IsCompact (closure (thickening (δ / 2) (closure V))) :=
  (hVc.cthickening (r := δ / 2)).of_isClosed_subset isClosed_closure
    (closure_thickening_subset_cthickening _ _)

private theorem contDiffOn_of_prod_model' {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {f : A × B → C} {W : Set (A × B)}
    (hf : ContMDiffOn (𝓘(ℝ, A).prod 𝓘(ℝ, B)) 𝓘(ℝ, C) ∞ f W) :
    ContDiffOn ℝ ∞ f W := by
  have hrange : range (𝓘(ℝ, A).prod 𝓘(ℝ, B)) = univ := by
    ext ⟨a, b⟩; exact ⟨fun _ => mem_univ _, fun _ => ⟨(a, b), rfl⟩⟩
  have h2 := (contMDiffOn_iff.1 hf).2 (0, 0) 0
  simpa [extChartAt_prod, extChartAt_model_space_eq_id, hrange, Function.comp_def] using h2

private theorem contMDiff_prod_of_contDiff' {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {f : A × B → C} (hf : ContDiff ℝ ∞ f) :
    ContMDiff (𝓘(ℝ, A).prod 𝓘(ℝ, B)) 𝓘(ℝ, C) ∞ f := by
  rw [contMDiff_iff]
  refine ⟨hf.continuous, fun _ _ => ?_⟩
  have hrange : range (𝓘(ℝ, A).prod 𝓘(ℝ, B)) = univ := by
    ext ⟨a, b⟩; exact ⟨fun _ => mem_univ _, fun _ => ⟨(a, b), rfl⟩⟩
  simpa [extChartAt_prod, extChartAt_model_space_eq_id, hrange, Function.comp_def] using hf.contDiffOn

private theorem smooth_map_localW {p q : FloerEnd T} {k : ℕ}
    (u : FloerCylinderMap T p q)
    (hsm : letI := T.σ.manifold; ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (u.outward true)) :
    u.localW k := by
  letI := T.σ.manifold
  letI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  intro x V hV hVc hpatch n e' j
  set O : Set PlaneCoord := u.outward true ⁻¹' (extChartAt T.I x).source
  have hO_open : IsOpen O := (isOpen_extChartAt_source x).preimage hsm.continuous
  have hcl_sub : closure V ⊆ O := hpatch
  have hcoord_sm : ContDiffOn ℝ ∞ (fun y => u.coord x e' y j) O := by
    have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, T.E) ∞
        (fun y => extChartAt T.I x (u.outward true y)) O :=
      contMDiffOn_extChartAt.comp hsm.contMDiffOn fun _ hy => by
        simpa [O, extChartAt_source] using hy
    have h2 : ContDiffOn ℝ ∞ (fun y => extChartAt T.I x (u.outward true y)) O := by
      have h := (contMDiffOn_iff.1 h1).2 0 0
      simpa [extChartAt_model_space_eq_id] using h
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
      e'.toContinuousLinearMap).contDiff.comp_contDiffOn h2
  exact Rows.Evaluations.isChartSobolev_of_smoothOn hV hO_open hVc subset_closure hcl_sub
    (fun m => hcoord_sm.of_le (by exact_mod_cast le_top)) k

private theorem end_constant_weighted {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (A : ∀ b : Bool, FloerTube (floerOrbitAt p q b))
    (u : FloerCylinderMap T p q) (hloc : u.localW k)
    (S : ℝ) (hS : 0 < S)
    (hconst : ∀ y : PlaneCoord, S ≤ |y 1| →
      u.outward true y = if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime)) :
    u.weighted k δ := by
  refine ⟨hloc, fun b => ⟨A b, S, hS.le, ?_, ?_⟩⟩
  · intro y hy
    change u.outward b y ∈ (A b).image (y 0 : FloerTime)
    have hloop : u.outward b y = (floerOrbitAt p q b).loop (y 0 : FloerTime) := by
      cases b with
      | true =>
        have hc := hconst y (by rw [abs_of_nonneg (by linarith : 0 ≤ y 1)]; exact hy)
        rwa [if_pos (by linarith)] at hc
      | false =>
        have hc := hconst (FloerEndMap.Tube.pt (y 0) (-(y 1)))
          (by simp only [FloerEndMap.Tube.pt_one, abs_neg, abs_of_nonneg (by linarith : 0 ≤ y 1)]; exact hy)
        simp only [FloerCylinderMap.outward, FloerEndMap.Tube.pt_zero, FloerEndMap.Tube.pt_one,
          ↓reduceIte, Bool.false_eq_true, if_neg (by linarith : ¬(0 ≤ -(y 1)))] at hc ⊢
        exact hc
    rw [hloop]
    simpa [(A b).center] using ((A b).log_exp (y 0 : FloerTime) 0 ((A b).zero _)).1
  · have hzero : ∀ y : PlaneCoord, S ≤ y 1 → u.logAt b (A b) y = 0 := fun y hy => by
      change (A b).log (y 0 : FloerTime) (u.outward b y) = 0
      have hloop : u.outward b y = (floerOrbitAt p q b).loop (y 0 : FloerTime) := by
        cases b with
        | true =>
          have hc := hconst y (by rw [abs_of_nonneg (by linarith : 0 ≤ y 1)]; exact hy)
          rwa [if_pos (by linarith)] at hc
        | false =>
          have hc := hconst (FloerEndMap.Tube.pt (y 0) (-(y 1)))
            (by simp only [FloerEndMap.Tube.pt_one, abs_neg, abs_of_nonneg (by linarith : 0 ≤ y 1)]; exact hy)
          simp only [FloerCylinderMap.outward, FloerEndMap.Tube.pt_zero, FloerEndMap.Tube.pt_one,
            ↓reduceIte, Bool.false_eq_true, if_neg (by linarith : ¬(0 ≤ -(y 1)))] at hc ⊢
          exact hc
      rw [hloop, (A b).log_center]
    obtain ⟨G, hG, hlt⟩ := FloerEndMap.Topo.tail_zero k δ S (A b).n ENNReal.zero_lt_top
    refine ⟨G, fun i ab hab => ⟨?_, (hG i ab hab).2.1, (hG i ab hab).2.2⟩, hlt⟩
    refine (chartWeakDerivWord_congr (endStrip S) (chartDirectionWord ab) ?_ (G i ab)).2 (hG i ab hab).1
    filter_upwards [ae_restrict_mem (isOpen_lt continuous_const
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with y hy
    exact congrFun (hzero y hy.le) i

/-! ### Modular smoothing data and helpers -/

private structure SmoothData {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ' : ℝ} {R' : ℕ}
    (γ : unitInterval → FloerStage T p q k δ' R') where
  hk4 : 4 ≤ k
  hγ : @Continuous unitInterval (FloerStage T p q k δ' R') inferInstance
    (FloerStage.standard T p q k δ' R') γ
  S₁ : ℝ
  hS₁ : 1 ≤ S₁
  hγ_const : ∀ (s : unitInterval) (y : PlaneCoord), S₁ ≤ |y 1| →
    (γ s).map.outward true y = if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime)
  A : ∀ b : Bool, FloerTube (floerOrbitAt p q b)
  N : ℕ
  e : T.M → EuclideanSpace ℝ (Fin N)
  ε_r : ℝ
  r_tub : EuclideanSpace ℝ (Fin N) → T.M
  hε_r : 0 < ε_r
  he_sm : letI := T.σ.manifold; ContMDiff T.I (𝓡 N) ∞ e
  hr_left : ∀ x : T.M, r_tub (e x) = x
  hr_sm : letI := T.σ.manifold; ContMDiffOn (𝓡 N) T.I ∞ r_tub (thickening ε_r (range e))
  η₀ : ℝ
  hη₀_pos : 0 < η₀
  convVec : ℝ × PlaneCoord → EuclideanSpace ℝ (Fin N)
  hconv_sm : ContDiff ℝ ∞ convVec
  hconv_per : ∀ s y, convVec (s, y + planeDir 0) = convVec (s, y)
  hconv_close : ∀ (s : ℝ) (y : PlaneCoord), s ∈ Icc (0 : ℝ) 1 → |y 1| ≤ S₁ + 2 →
    ‖convVec (s, y) - e ((γ (projIcc 0 1 zero_le_one s)).map.outward true y)‖ < ε_r

private def smAlpha (S₁ : ℝ) (z : ℝ × PlaneCoord) : ℝ :=
  sBump z.1 * coreBump2 S₁ (z.2 1)

private lemma smAlpha_contDiff (S₁ : ℝ) : ContDiff ℝ ∞ (smAlpha S₁) :=
  (sBump_contDiff.comp contDiff_fst).mul
    ((coreBump2_contDiff S₁).comp ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.comp contDiff_snd))

private lemma smAlpha_01 (S₁ : ℝ) (z : ℝ × PlaneCoord) : 0 ≤ smAlpha S₁ z ∧ smAlpha S₁ z ≤ 1 :=
  ⟨mul_nonneg (sBump_nonneg _) (coreBump2_nonneg _ _), by
    dsimp only [smAlpha]
    have h1 := sBump_le_one z.1; have h2 := coreBump2_le_one S₁ (z.2 1)
    nlinarith [sBump_nonneg z.1, coreBump2_nonneg S₁ (z.2 1)]⟩

private def smGammaExt {p q : FloerEnd T} {k : ℕ} {δ' : ℝ} {R' : ℕ}
    (γ : unitInterval → FloerStage T p q k δ' R') (s : ℝ) : FloerCylinderMap T p q :=
  (γ (projIcc 0 1 zero_le_one s)).map

private lemma smGammaExt_coe {p q : FloerEnd T} {k : ℕ} {δ' : ℝ} {R' : ℕ}
    (γ : unitInterval → FloerStage T p q k δ' R') (s : unitInterval) :
    smGammaExt γ s.1 = (γ s).map := by
  simp only [smGammaExt, projIcc_of_mem zero_le_one s.2]

private lemma smGammaExt_cont {p q : FloerEnd T} {k : ℕ} {δ' : ℝ} {R' : ℕ}
    {γ : unitInterval → FloerStage T p q k δ' R'} (D : SmoothData γ) :
    Continuous (fun z : ℝ × PlaneCoord => (smGammaExt γ z.1).outward true z.2) :=
  (continuous_loop_outward γ D.hγ true).comp
    (((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp continuous_fst).prod_mk continuous_snd)

private lemma smGammaExt_per {p q : FloerEnd T} {k : ℕ} {δ' : ℝ} {R' : ℕ}
    (γ : unitInterval → FloerStage T p q k δ' R') (s : ℝ) (y : PlaneCoord) :
    (smGammaExt γ s).outward true (y + planeDir 0) = (smGammaExt γ s).outward true y := by
  change (smGammaExt γ s).u (((y + planeDir 0) 0 : FloerTime), (y + planeDir 0) 1) =
    (smGammaExt γ s).u ((y 0 : FloerTime), y 1)
  have h0 : ((y + planeDir 0) 0 : FloerTime) = (y 0 : FloerTime) := by
    have hv : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
    rw [hv]; exact QuotientAddGroup.eq.2 (by simp [AddSubgroup.mem_zmultiples_iff])
  have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
  rw [h0, h1]

private def smBlend {p q : FloerEnd T} {k : ℕ} {δ' : ℝ} {R' : ℕ}
    {γ : unitInterval → FloerStage T p q k δ' R'} (D : SmoothData γ)
    (r s : ℝ) (y : PlaneCoord) : EuclideanSpace ℝ (Fin D.N) :=
  (1 - r * smAlpha D.S₁ (s, y)) • D.e ((smGammaExt γ s).outward true y) +
    (r * smAlpha D.S₁ (s, y)) • D.convVec (s, y)

private lemma smBlend_tube {p q : FloerEnd T} {k : ℕ} {δ' : ℝ} {R' : ℕ}
    {γ : unitInterval → FloerStage T p q k δ' R'} (D : SmoothData γ)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (s : ℝ) (y : PlaneCoord) :
    smBlend D r s y ∈ thickening D.ε_r (range D.e) := by
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · by_cases hy : |y 1| ≤ D.S₁ + 2
    · rw [mem_thickening_iff]
      refine ⟨D.e ((smGammaExt γ s).outward true y), ⟨_, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsub : smBlend D r s y - D.e ((smGammaExt γ s).outward true y) =
          (r * smAlpha D.S₁ (s, y)) • (D.convVec (s, y) - D.e ((smGammaExt γ s).outward true y)) := by
        dsimp only [smBlend]; module
      rw [hsub, norm_smul, Real.norm_of_nonneg (mul_nonneg hr.1 (smAlpha_01 D.S₁ _).1)]
      have hle1 : r * smAlpha D.S₁ (s, y) ≤ 1 := by
        nlinarith [hr.1, hr.2, (smAlpha_01 D.S₁ (s, y)).1, (smAlpha_01 D.S₁ (s, y)).2]
      calc r * smAlpha D.S₁ (s, y) * ‖D.convVec (s, y) - D.e ((smGammaExt γ s).outward true y)‖
          ≤ 1 * ‖D.convVec (s, y) - D.e ((smGammaExt γ s).outward true y)‖ :=
            mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
        _ < D.ε_r := by rw [one_mul]; exact D.hconv_close s y hs hy
    · have hα0 : smAlpha D.S₁ (s, y) = 0 := by simp [smAlpha, coreBump2_eq_zero (le_of_not_ge hy)]
      have hGeq : smBlend D r s y = D.e ((smGammaExt γ s).outward true y) := by simp [smBlend, hα0]
      rw [hGeq]; exact self_subset_thickening D.hε_r (range D.e) ⟨_, rfl⟩
  · have hα0 : smAlpha D.S₁ (s, y) = 0 := by
      simp only [smAlpha]
      by_cases hlt : s < 0
      · rw [sBump_eq_zero_of_le (by linarith), zero_mul]
      · have hgt : 1 < s := by by_contra hle; exact hs ⟨not_lt.1 hlt, not_lt.1 hle⟩
        rw [sBump_eq_zero_of_ge (by linarith), zero_mul]
    have hGeq : smBlend D r s y = D.e ((smGammaExt γ s).outward true y) := by simp [smBlend, hα0]
    rw [hGeq]; exact self_subset_thickening D.hε_r (range D.e) ⟨_, rfl⟩

private lemma smBlend_per {p q : FloerEnd T} {k : ℕ} {δ' : ℝ} {R' : ℕ}
    {γ : unitInterval → FloerStage T p q k δ' R'} (D : SmoothData γ) (r s : ℝ) (y : PlaneCoord) :
    smBlend D r s (y + planeDir 0) = smBlend D r s y := by
  have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
  simp only [smBlend, smAlpha, h1, smGammaExt_per γ s y, D.hconv_per s y]

private lemma smBlend_end {p q : FloerEnd T} {k : ℕ} {δ' : ℝ} {R' : ℕ}
    {γ : unitInterval → FloerStage T p q k δ' R'} (D : SmoothData γ) (r s : ℝ) (y : PlaneCoord)
    (hy : D.S₁ + 2 ≤ |y 1|) :
    smBlend D r s y = D.e ((smGammaExt γ s).outward true y) := by
  simp [smBlend, smAlpha, coreBump2_eq_zero hy]

private lemma smBlend_joint_cont {p q : FloerEnd T} {k : ℕ} {δ' : ℝ} {R' : ℕ}
    {γ : unitInterval → FloerStage T p q k δ' R'} (D : SmoothData γ) :
    Continuous (fun w : (unitInterval × ℝ) × PlaneCoord => smBlend D w.1.1.1 w.1.2 w.2) := by
  letI := T.σ.manifold
  have hr_c : Continuous (fun w : (unitInterval × ℝ) × PlaneCoord => (w.1.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hα_c : Continuous (fun w : (unitInterval × ℝ) × PlaneCoord => smAlpha D.S₁ (w.1.2, w.2)) :=
    (smAlpha_contDiff D.S₁).continuous.comp ((continuous_snd.comp continuous_fst).prod_mk continuous_snd)
  have he_c : Continuous (fun w : (unitInterval × ℝ) × PlaneCoord => D.e ((smGammaExt γ w.1.2).outward true w.2)) :=
    D.he_sm.continuous.comp ((smGammaExt_cont D).comp ((continuous_snd.comp continuous_fst).prod_mk continuous_snd))
  have hc_c : Continuous (fun w : (unitInterval × ℝ) × PlaneCoord => D.convVec (w.1.2, w.2)) :=
    D.hconv_sm.continuous.comp ((continuous_snd.comp continuous_fst).prod_mk continuous_snd)
  exact ((continuous_const.sub (hr_c.mul hα_c)).smul he_c).add ((hr_c.mul hα_c).smul hc_c)

private def smRaw {p q : FloerEnd T} {k : ℕ} {δ' : ℝ} {R' : ℕ}
    {γ : unitInterval → FloerStage T p q k δ' R'} (D : SmoothData γ)
    (r : unitInterval) (s : ℝ) (z : FloerTime × ℝ) : T.M :=
  Quotient.liftOn' z.1 (fun t => D.r_tub (smBlend D r.1 s (FloerEndMap.Tube.pt t z.2))) (fun t₁ t₂ hrel => by
    have hdiff : ∃ k : ℤ, t₂ - t₁ = k := by
      rw [QuotientAddGroup.leftRel_apply] at hrel
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 hrel
      change (k : ℤ) • (1 : ℝ) = -t₁ + t₂ at hk
      exact ⟨k, by simp only [zsmul_eq_mul, mul_one] at hk; linarith⟩
    obtain ⟨k, hk⟩ := hdiff
    have hpt : FloerEndMap.Tube.pt t₂ z.2 = FloerEndMap.Tube.pt t₁ z.2 + (k : ℝ) • planeDir 0 := by
      ext j; fin_cases j
      · simp [FloerEndMap.Tube.pt_zero, planeDir]; linarith
      · simp [FloerEndMap.Tube.pt_one, planeDir]
    have hper : Function.Periodic (fun w => smBlend D r.1 s w) (planeDir 0) := smBlend_per D r.1 s
    dsimp only
    rw [hpt, Int.cast_smul_eq_zsmul ℝ k]
    congr 1
    exact (hper.zsmul k (FloerEndMap.Tube.pt t₁ z.2)).symm)

private lemma smRaw_out {p q : FloerEnd T} {k : ℕ} {δ' : ℝ} {R' : ℕ}
    {γ : unitInterval → FloerStage T p q k δ' R'} (D : SmoothData γ)
    (r : unitInterval) (s : ℝ) (y : PlaneCoord) :
    smRaw D r s ((y 0 : FloerTime), y 1) = D.r_tub (smBlend D r.1 s y) := by
  change D.r_tub (smBlend D r.1 s (FloerEndMap.Tube.pt (y 0) (y 1))) = D.r_tub (smBlend D r.1 s y)
  rw [pt_eta_eq y]

private lemma smRaw_cont {p q : FloerEnd T} {k : ℕ} {δ' : ℝ} {R' : ℕ}
    {γ : unitInterval → FloerStage T p q k δ' R'} (D : SmoothData γ) :
    Continuous (fun w : (unitInterval × ℝ) × (FloerTime × ℝ) => smRaw D w.1.1 w.1.2 w.2) := by
  letI := T.σ.manifold
  have hrG_cont : Continuous (fun w : (unitInterval × ℝ) × PlaneCoord => D.r_tub (smBlend D w.1.1.1 w.1.2 w.2)) :=
    D.hr_sm.continuousOn.comp_continuous (smBlend_joint_cont D) fun w => smBlend_tube D w.1.1.2 w.1.2 w.2
  have h1_open : IsOpenMap (fun t : ℝ => (t : FloerTime)) := QuotientAddGroup.isOpenMap_coe
  have h1_cont : Continuous (fun t : ℝ => (t : FloerTime)) := continuous_quot_mk
  have h1_surj : Function.Surjective (fun t : ℝ => (t : FloerTime)) := QuotientAddGroup.mk_surjective
  have hq : Topology.IsQuotientMap (fun w : (unitInterval × ℝ) × (ℝ × ℝ) => (w.1, ((w.2.1 : FloerTime), w.2.2))) :=
    (IsOpenMap.id.prodMap (h1_open.prodMap IsOpenMap.id)).isQuotientMap
      (continuous_id.prodMap (h1_cont.prodMap continuous_id))
      (Function.surjective_id.prodMap (h1_surj.prodMap Function.surjective_id))
  rw [hq.continuous_iff]
  exact hrG_cont.comp (continuous_fst.prod_mk
    ((continuous_fst.comp continuous_snd).smul continuous_const |>.add
      ((continuous_snd.comp continuous_snd).smul continuous_const)))

private lemma smRaw_end {p q : FloerEnd T} {k : ℕ} {δ' : ℝ} {R' : ℕ}
    {γ : unitInterval → FloerStage T p q k δ' R'} (D : SmoothData γ)
    (r : unitInterval) (s : ℝ) (y : PlaneCoord) (hy : D.S₁ + 2 ≤ |y 1|) :
    D.r_tub (smBlend D r.1 s y) = if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime) := by
  rw [smBlend_end D r.1 s y hy, D.hr_left]
  exact D.hγ_const _ y (by linarith)

private def smMap {p q : FloerEnd T} {k : ℕ} {δ' : ℝ} {R' : ℕ}
    {γ : unitInterval → FloerStage T p q k δ' R'} (D : SmoothData γ)
    (r : unitInterval) (s : ℝ) : FloerCylinderMap T p q :=
  { u := ⟨smRaw D r s, (smRaw_cont D).comp ((continuous_const (y := (r, s))).prod_mk continuous_id)⟩
    positive := fun W _ hWdiag => by
      rw [Filter.eventually_atTop]
      refine ⟨D.S₁ + 2, fun x hx t => ?_⟩
      obtain ⟨t₀, ht₀⟩ := QuotientAddGroup.mk_surjective (unitCircleToAngle.symm t)
      have h1 := smRaw_end D r s (FloerEndMap.Tube.pt t₀ x) (by
        simp only [FloerEndMap.Tube.pt_one, abs_of_nonneg (by linarith [D.hS₁] : 0 ≤ x)]; exact hx)
      have h2 := smRaw_out D r s (FloerEndMap.Tube.pt t₀ x)
      simp only [FloerEndMap.Tube.pt_zero, FloerEndMap.Tube.pt_one, if_pos (by linarith [D.hS₁] : 0 ≤ x)] at h1 h2
      change (smRaw D r s (unitCircleToAngle.symm t, x), t) ∈ W
      rw [← ht₀, h2, h1, ht₀]
      exact hWdiag t
    negative := fun W _ hWdiag => by
      rw [Filter.eventually_atBot]
      refine ⟨-(D.S₁ + 2), fun x hx t => ?_⟩
      obtain ⟨t₀, ht₀⟩ := QuotientAddGroup.mk_surjective (unitCircleToAngle.symm t)
      have h1 := smRaw_end D r s (FloerEndMap.Tube.pt t₀ x) (by
        simp only [FloerEndMap.Tube.pt_one, abs_of_neg (by linarith [D.hS₁] : x < 0)]; linarith)
      have h2 := smRaw_out D r s (FloerEndMap.Tube.pt t₀ x)
      simp only [FloerEndMap.Tube.pt_zero, FloerEndMap.Tube.pt_one, if_neg (by linarith [D.hS₁] : ¬(0 ≤ x))] at h1 h2
      change (smRaw D r s (unitCircleToAngle.symm t, x), t) ∈ W
      rw [← ht₀, h2, h1, ht₀]
      exact hWdiag t }

private lemma smMap_out {p q : FloerEnd T} {k : ℕ} {δ' : ℝ} {R' : ℕ}
    {γ : unitInterval → FloerStage T p q k δ' R'} (D : SmoothData γ)
    (r : unitInterval) (s : ℝ) (y : PlaneCoord) :
    (smMap D r s).outward true y = D.r_tub (smBlend D r.1 s y) :=
  smRaw_out D r s y

private def smFromVec (N : ℕ) (w : Fin (N + N + 1) → ℝ) : EuclideanSpace ℝ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm (fun i =>
    (1 - w ⟨N + N, by omega⟩) * w ⟨i.1, by omega⟩ + w ⟨N + N, by omega⟩ * w ⟨N + i.1, by omega⟩)

private lemma smFromVec_contDiff (N : ℕ) : ContDiff ℝ ∞ (smFromVec N) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm.contDiff.comp (contDiff_pi.2 fun i =>
    ((contDiff_const.sub (contDiff_apply ℝ ℝ (⟨N + N, by omega⟩ : Fin (N + N + 1)))).mul
      (contDiff_apply ℝ ℝ (⟨i.1, by omega⟩ : Fin (N + N + 1)))).add
      ((contDiff_apply ℝ ℝ (⟨N + N, by omega⟩ : Fin (N + N + 1))).mul
        (contDiff_apply ℝ ℝ (⟨N + i.1, by omega⟩ : Fin (N + N + 1)))))

private def smVec {p q : FloerEnd T} {k : ℕ} {δ' : ℝ} {R' : ℕ}
    {γ : unitInterval → FloerStage T p q k δ' R'} (D : SmoothData γ)
    (rs : unitInterval × unitInterval) (y : PlaneCoord) (m : Fin (D.N + D.N + 1)) : ℝ :=
  if hm1 : m.1 < D.N then D.e ((γ rs.2).map.outward true y) ⟨m.1, hm1⟩
  else if hm2 : m.1 < D.N + D.N then D.convVec (rs.2.1, y) ⟨m.1 - D.N, by omega⟩
  else (rs.1 : ℝ) * smAlpha D.S₁ (rs.2.1, y)

private lemma smFromVec_smVec {p q : FloerEnd T} {k : ℕ} {δ' : ℝ} {R' : ℕ}
    {γ : unitInterval → FloerStage T p q k δ' R'} (D : SmoothData γ)
    (rs : unitInterval × unitInterval) (y : PlaneCoord) :
    smFromVec D.N (smVec D rs y) = smBlend D rs.1.1 rs.2.1 y := by
  ext i
  have h1 : smVec D rs y ⟨i.1, by omega⟩ = D.e ((γ rs.2).map.outward true y) i := by
    simp [smVec, i.2]
  have h2 : smVec D rs y ⟨D.N + i.1, by omega⟩ = D.convVec (rs.2.1, y) i := by
    have hlt1 : ¬(D.N + i.1 < D.N) := by omega
    have hlt2 : D.N + i.1 < D.N + D.N := by omega
    simp only [smVec, hlt1, ↓reduceDIte, hlt2]
    congr 1; exact Fin.ext (by dsimp; omega)
  have h3 : smVec D rs y ⟨D.N + D.N, by omega⟩ = (rs.1 : ℝ) * smAlpha D.S₁ (rs.2.1, y) := by
    have hlt1 : ¬(D.N + D.N < D.N) := by omega
    have hlt2 : ¬(D.N + D.N < D.N + D.N) := by omega
    simp [smVec, hlt1, hlt2]
  change (1 - smVec D rs y ⟨D.N + D.N, by omega⟩) * smVec D rs y ⟨i.1, by omega⟩ +
      smVec D rs y ⟨D.N + D.N, by omega⟩ * smVec D rs y ⟨D.N + i.1, by omega⟩ =
    (1 - (rs.1 : ℝ) * smAlpha D.S₁ (rs.2.1, y)) * D.e ((smGammaExt γ rs.2.1).outward true y) i +
      ((rs.1 : ℝ) * smAlpha D.S₁ (rs.2.1, y)) * D.convVec (rs.2.1, y) i
  rw [h1, h2, h3, smGammaExt_coe]

private lemma smVec_cont {p q : FloerEnd T} {k : ℕ} {δ' : ℝ} {R' : ℕ}
    {γ : unitInterval → FloerStage T p q k δ' R'} (D : SmoothData γ) :
    Continuous (fun p : (unitInterval × unitInterval) × PlaneCoord => smVec D p.1 p.2) := by
  letI := T.σ.manifold
  refine continuous_pi fun m => ?_
  dsimp only [smVec]
  split_ifs with hm1 hm2
  · exact (EuclideanSpace.proj ⟨m.1, hm1⟩ : EuclideanSpace ℝ (Fin D.N) →L[ℝ] ℝ).continuous.comp
      (D.he_sm.continuous.comp ((continuous_loop_outward γ D.hγ true).comp
        ((continuous_snd.comp continuous_fst).prod_mk continuous_snd)))
  · exact (EuclideanSpace.proj ⟨m.1 - D.N, by omega⟩ : EuclideanSpace ℝ (Fin D.N) →L[ℝ] ℝ).continuous.comp
      (D.hconv_sm.continuous.comp ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prod_mk continuous_snd))
  · exact (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
      ((smAlpha_contDiff D.S₁).continuous.comp ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prod_mk continuous_snd))

private lemma smVec_sob {p q : FloerEnd T} {k : ℕ} {δ' : ℝ} {R' : ℕ}
    {γ : unitInterval → FloerStage T p q k δ' R'} (D : SmoothData γ)
    (rs : unitInterval × unitInterval) (U₀ : Set PlaneCoord)
    (hU₀ : IsOpen U₀) (hU₀c : IsCompact (closure U₀)) (m : Fin (D.N + D.N + 1)) :
    IsChartSobolev U₀ k 2 (fun y => smVec D rs y m) := by
  dsimp only [smVec]
  split_ifs with hm1 hm2
  · exact (emb_loop_sob_and_tendsto γ D.hγ D.N D.e D.he_sm hU₀ hU₀c).1 rs.2 ⟨m.1, hm1⟩
  · exact Rows.Evaluations.isChartSobolev_of_smoothOn hU₀ isOpen_univ hU₀c subset_closure (subset_univ _)
      (fun _ => (((EuclideanSpace.proj ⟨m.1 - D.N, by omega⟩ : EuclideanSpace ℝ (Fin D.N) →L[ℝ] ℝ).contDiff.comp
        (D.hconv_sm.comp (contDiff_const.prod contDiff_id))).contDiffOn).of_le (by exact_mod_cast le_top)) k
  · exact Rows.Evaluations.isChartSobolev_of_smoothOn hU₀ isOpen_univ hU₀c subset_closure (subset_univ _)
      (fun _ => ((contDiff_const.mul ((smAlpha_contDiff D.S₁).comp (contDiff_const.prod contDiff_id))).contDiffOn).of_le
        (by exact_mod_cast le_top)) k

private lemma smVec_tendsto {p q : FloerEnd T} {k : ℕ} {δ' : ℝ} {R' : ℕ}
    {γ : unitInterval → FloerStage T p q k δ' R'} (D : SmoothData γ)
    (U₀ : Set PlaneCoord) (hU₀ : IsOpen U₀) (hU₀c : IsCompact (closure U₀))
    (rs₀ : unitInterval × unitInterval) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ rs : unitInterval × unitInterval in 𝓝 rs₀,
      (∑ m : Fin (D.N + D.N + 1), chartSobolevENorm U₀ k 2 (fun y => smVec D rs y m - smVec D rs₀ y m)) ≤
        ENNReal.ofReal η := by
  set ε_m : ℝ := η / ((D.N + D.N + 1 : ℝ) + 1)
  have hε_m : 0 < ε_m := by positivity
  have hcomp_m : ∀ m : Fin (D.N + D.N + 1),
      ∀ᶠ rs : unitInterval × unitInterval in 𝓝 rs₀,
        chartSobolevENorm U₀ k 2 (fun y => smVec D rs y m - smVec D rs₀ y m) < ENNReal.ofReal ε_m := by
    intro m; dsimp only [smVec]
    split_ifs with hm1 hm2
    · have h1 := (emb_loop_sob_and_tendsto γ D.hγ D.N D.e D.he_sm hU₀ hU₀c).2 rs₀.2 ε_m hε_m
      exact (continuous_snd.continuousAt.eventually h1).mono fun rs hrs => hrs ⟨m.1, hm1⟩
    · have hsm : ContDiff ℝ ∞ (fun p : ℝ × PlaneCoord => D.convVec p ⟨m.1 - D.N, by omega⟩) :=
        (EuclideanSpace.proj ⟨m.1 - D.N, by omega⟩ : EuclideanSpace ℝ (Fin D.N) →L[ℝ] ℝ).contDiff.comp D.hconv_sm
      have h1 := smooth_family_enorm_tendsto _ hsm k hU₀ hU₀c rs₀.2.1 hε_m
      exact (continuous_subtype_val.comp continuous_snd).continuousAt.eventually h1
    · have hsm : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × PlaneCoord => p.1.1 * smAlpha D.S₁ (p.1.2, p.2)) :=
        (contDiff_fst.comp contDiff_fst).mul ((smAlpha_contDiff D.S₁).comp ((contDiff_snd.comp contDiff_fst).prod contDiff_snd))
      have h1 := smooth_family_enorm_tendsto _ hsm k hU₀ hU₀c (rs₀.1.1, rs₀.2.1) hε_m
      have hmap : Continuous (fun rs : unitInterval × unitInterval => (rs.1.1, rs.2.1)) :=
        (continuous_subtype_val.comp continuous_fst).prod_mk (continuous_subtype_val.comp continuous_snd)
      exact hmap.continuousAt.eventually h1
  have hall := Filter.eventually_all.2 hcomp_m
  refine hall.mono fun rs hrs => ?_
  calc ∑ m : Fin (D.N + D.N + 1), _ ≤ ∑ _m : Fin (D.N + D.N + 1), ENNReal.ofReal ε_m := Finset.sum_le_sum fun m _ => (hrs m).le
    _ = ((D.N + D.N + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ε_m := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal (((D.N + D.N + 1 : ℝ)) * ε_m) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; push_cast; rfl
    _ ≤ ENNReal.ofReal η := by
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp [ε_m]
        have h1 : (D.N + D.N + 1 : ℝ) ≤ (D.N + D.N + 1 : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
        have : (D.N + D.N + 1 : ℝ) * (η / ((D.N + D.N + 1 : ℝ) + 1)) ≤
            ((D.N + D.N + 1 : ℝ) + 1) * (η / ((D.N + D.N + 1 : ℝ) + 1)) := by gcongr
        refine this.trans_eq ?_
        field_simp [(show (D.N + D.N + 1 : ℝ) + 1 ≠ 0 by positivity)]

private lemma smMap_localW {p q : FloerEnd T} {k : ℕ} {δ' : ℝ} {R' : ℕ}
    {γ : unitInterval → FloerStage T p q k δ' R'} (D : SmoothData γ)
    (rs : unitInterval × unitInterval) : (smMap D rs.1 rs.2.1).localW k := by
  letI := T.σ.manifold
  letI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  intro x V hV hVc hpatch n e' j
  set W_src : Set (EuclideanSpace ℝ (Fin D.N)) := thickening D.ε_r (range D.e) ∩ D.r_tub ⁻¹' (extChartAt T.I x).source
  have hW_src_open : IsOpen W_src := D.hr_sm.continuousOn.isOpen_inter_preimage isOpen_thickening (isOpen_extChartAt_source x)
  have hopen_pre : IsOpen ((fun y => smBlend D rs.1.1 rs.2.1 y) ⁻¹' W_src) :=
    hW_src_open.preimage ((smBlend_joint_cont D).comp ((continuous_const (y := (rs.1, rs.2.1))).prod_mk continuous_id))
  have hcl_sub : closure V ⊆ (fun y => smBlend D rs.1.1 rs.2.1 y) ⁻¹' W_src := fun y hy =>
    ⟨smBlend_tube D rs.1.2 rs.2.1 y, by simpa [smMap_out] using hpatch hy⟩
  obtain ⟨δ_V, hδ_V, hcthick⟩ := hVc.exists_cthickening_subset_open hopen_pre hcl_sub
  set U₀ := thickening (δ_V / 2) (closure V)
  have hU₀c : IsCompact (closure U₀) := isCompact_closure_thickening_sl hVc hδ_V
  have hVU : IsChartRelCompact V U₀ := ⟨hVc, self_subset_thickening (half_pos hδ_V) (closure V)⟩
  let W_Φ : Set (ℝ × (Fin (D.N + D.N + 1) → ℝ)) := univ ×ˢ (smFromVec D.N ⁻¹' W_src)
  have hW_Φ_open : IsOpen W_Φ := isOpen_univ.prod (hW_src_open.preimage (smFromVec_contDiff D.N).continuous)
  let Φ : ℝ × (Fin (D.N + D.N + 1) → ℝ) → Fin n → ℝ := fun p => e' (extChartAt T.I x (D.r_tub (smFromVec D.N p.2)))
  have hΦ_sm : ContDiffOn ℝ ∞ Φ W_Φ := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (D.N + D.N + 1) → ℝ)) (𝓡 D.N) ∞
        (fun p : ℝ × (Fin (D.N + D.N + 1) → ℝ) => smFromVec D.N p.2) W_Φ :=
      (contMDiff_prod_of_contDiff' ((smFromVec_contDiff D.N).comp contDiff_snd)).contMDiffOn
    have h2 := D.hr_sm.comp h1 fun _ hp => hp.2.1
    have h3 := contMDiffOn_extChartAt.comp h2 fun _ hp => by simpa [extChartAt_source] using hp.2.2
    exact e'.contDiff.comp_contDiffOn (contDiffOn_of_prod_model' h3)
  set K_Φ : Set (ℝ × (Fin (D.N + D.N + 1) → ℝ)) := (fun y : PlaneCoord => (y 0, smVec D rs y)) '' closure U₀
  have hK_Φ_comp : IsCompact K_Φ :=
    hU₀c.image ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.prod_mk
      ((smVec_cont D).comp ((continuous_const (y := rs)).prod_mk continuous_id)))
  have hK_Φ_sub : K_Φ ⊆ W_Φ := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨mem_univ _, ?_⟩
    show smFromVec D.N (smVec D rs y) ∈ W_src
    rw [smFromVec_smVec]
    exact hcthick ((closure_thickening_subset_cthickening _ _).trans (cthickening_mono (by linarith) _) hy)
  have hRne : (∑ m : Fin (D.N + D.N + 1), chartSobolevENorm U₀ k 2 (fun y => smVec D rs y m)) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun m _ =>
      FloerLinearization.Continuity.Norms.TgtPatch.enorm_ne isOpen_thickening (smVec_sob D rs U₀ isOpen_thickening hU₀c m)
  obtain ⟨_, _, hcomp⟩ := FloerEndMap.Tube.Comp.compositionGeneralBound
    (D.N + D.N + 1) n k D.hk4 U₀ V isOpen_thickening hV hVU W_Φ K_Φ hW_Φ_open hK_Φ_comp hK_Φ_sub Φ hΦ_sm _ hRne
  have hres := (hcomp (smVec D rs) ((smVec_cont D).comp ((continuous_const (y := rs)).prod_mk continuous_id)).continuousOn
    (fun y hy => ⟨y, subset_closure hy, rfl⟩) le_rfl).1 j
  have heq : (fun y => (smMap D rs.1 rs.2.1).coord x e' y j) = fun y => Φ (y 0, smVec D rs y) j := by
    ext y; simp only [FloerCylinderMap.coord, Φ, smMap_out, smFromVec_smVec]
  rwa [heq]

private lemma smMap_weighted {p q : FloerEnd T} {k : ℕ} {δ' : ℝ} {R' : ℕ}
    {γ : unitInterval → FloerStage T p q k δ' R'} (D : SmoothData γ)
    (rs : unitInterval × unitInterval) : (smMap D rs.1 rs.2.1).weighted k δ' :=
  end_constant_weighted D.A (smMap D rs.1 rs.2.1) (smMap_localW D rs) (D.S₁ + 2) (by linarith [D.hS₁])
    (fun y hy => by rw [smMap_out]; exact smRaw_end D rs.1 rs.2.1 y hy)

private lemma smMap_core_open {p q : FloerEnd T} {k : ℕ} {δ' : ℝ} {R' : ℕ}
    {γ : unitInterval → FloerStage T p q k δ' R'} (D : SmoothData γ)
    (a : FloerCylinderMap T p q) (ha : a.weighted k δ')
    (x : T.M) (V : Set PlaneCoord) (hV : IsOpen V) (hVc : IsCompact (closure V))
    (ha_patch : a.inPatch x V) (n : ℕ) (e' : T.E ≃L[ℝ] Fin n → ℝ) (ε : ℝ) (hε : 0 < ε) :
    IsOpen {rs : unitInterval × unitInterval |
      (smMap D rs.1 rs.2.1).inPatch x V ∧
        ∀ j : Fin n,
          chartSobolevENorm V k 2 (fun y => (smMap D rs.1 rs.2.1).coord x e' y j - a.coord x e' y j) <
            ENNReal.ofReal ε} := by
  letI := T.σ.manifold
  letI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  rw [isOpen_iff_mem_nhds]
  rintro rs₀ ⟨hpatch₀, hnorm₀⟩
  set W_src : Set (EuclideanSpace ℝ (Fin D.N)) := thickening D.ε_r (range D.e) ∩ D.r_tub ⁻¹' (extChartAt T.I x).source
  have hW_src_open : IsOpen W_src := D.hr_sm.continuousOn.isOpen_inter_preimage isOpen_thickening (isOpen_extChartAt_source x)
  have hpre_open : IsOpen ((fun p : (unitInterval × unitInterval) × PlaneCoord => smBlend D p.1.1.1 p.1.2.1 p.2) ⁻¹' W_src) :=
    hW_src_open.preimage ((smBlend_joint_cont D).comp (((continuous_fst.comp continuous_fst).prod_mk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prod_mk continuous_snd))
  have hslice_open : IsOpen ((fun y : PlaneCoord => smBlend D rs₀.1.1 rs₀.2.1 y) ⁻¹' W_src) :=
    hW_src_open.preimage ((smBlend_joint_cont D).comp ((continuous_const (y := (rs₀.1, rs₀.2.1))).prod_mk continuous_id))
  have hcl_sub : closure V ⊆ (fun y : PlaneCoord => smBlend D rs₀.1.1 rs₀.2.1 y) ⁻¹' W_src := fun y hy =>
    ⟨smBlend_tube D rs₀.1.2 rs₀.2.1 y, by simpa [smMap_out] using hpatch₀ hy⟩
  obtain ⟨δ_V, hδ_V, hcthick⟩ := hVc.exists_cthickening_subset_open hslice_open hcl_sub
  set U₀ := thickening (δ_V / 2) (closure V)
  have hU₀c : IsCompact (closure U₀) := isCompact_closure_thickening_sl hVc hδ_V
  have hVU : IsChartRelCompact V U₀ := ⟨hVc, self_subset_thickening (half_pos hδ_V) (closure V)⟩
  have hclU₀_sub : ∀ y ∈ closure U₀, smBlend D rs₀.1.1 rs₀.2.1 y ∈ W_src := fun y hy =>
    hcthick ((closure_thickening_subset_cthickening _ _).trans (cthickening_mono (by linarith) _) hy)
  have hev_rs : ∀ᶠ rs : unitInterval × unitInterval in 𝓝 rs₀, ∀ y ∈ closure U₀, smBlend D rs.1.1 rs.2.1 y ∈ W_src := by
    refine hU₀c.eventually_forall_of_forall_eventually fun y hy => ?_
    exact hpre_open.mem_nhds (hclU₀_sub y hy)
  obtain ⟨ρ_rs, hρ_rs, hball_rs⟩ := Metric.mem_nhds_iff.1 hev_rs
  set K_rs : Set (unitInterval × unitInterval) := closedBall rs₀ (ρ_rs / 2)
  have hK_rs_comp : IsCompact K_rs := isCompact_closedBall _ _
  have hK_prod : ∀ rs ∈ K_rs, ∀ y ∈ closure U₀, smBlend D rs.1.1 rs.2.1 y ∈ W_src := fun rs hrs y hy =>
    hball_rs (mem_ball.2 ((mem_closedBall.1 hrs).trans_lt (half_lt_self hρ_rs))) y hy
  have hmargin_ex : ∃ ε' : ℝ, 0 < ε' ∧ ∀ j : Fin n,
      chartSobolevENorm V k 2 (fun y => (smMap D rs₀.1 rs₀.2.1).coord x e' y j - a.coord x e' y j) +
        ENNReal.ofReal ε' < ENNReal.ofReal ε := by
    have hlt_real : ∀ j : Fin n,
        (chartSobolevENorm V k 2 (fun y => (smMap D rs₀.1 rs₀.2.1).coord x e' y j - a.coord x e' y j)).toReal < ε := fun j => by
      have hne : chartSobolevENorm V k 2 (fun y => (smMap D rs₀.1 rs₀.2.1).coord x e' y j - a.coord x e' y j) ≠ ⊤ :=
        ((hnorm₀ j).trans ENNReal.ofReal_lt_top).ne
      exact (ENNReal.ofReal_lt_ofReal_iff hε).1 (by rw [ENNReal.ofReal_toReal hne]; exact hnorm₀ j)
    by_cases hne : (Finset.univ : Finset (Fin n)).Nonempty
    · let gaps : Fin n → ℝ := fun j =>
        (ε - (chartSobolevENorm V k 2 (fun y => (smMap D rs₀.1 rs₀.2.1).coord x e' y j - a.coord x e' y j)).toReal) / 2
      obtain ⟨j₀, _, hmin⟩ := Finset.exists_min_image Finset.univ gaps hne
      refine ⟨gaps j₀, div_pos (sub_pos.2 (hlt_real j₀)) two_pos, fun j => ?_⟩
      have hne_j := ((hnorm₀ j).trans ENNReal.ofReal_lt_top).ne
      rw [← ENNReal.ofReal_toReal hne_j, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (div_pos (sub_pos.2 (hlt_real j₀)) two_pos).le]
      have hgj := hmin j (Finset.mem_univ j)
      dsimp only [gaps] at hgj ⊢
      exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith [hgj, hlt_real j])
    · refine ⟨ε / 2, half_pos hε, fun j => (hne ⟨j, Finset.mem_univ j⟩).elim⟩
  obtain ⟨ε', hε', hmargin_lt⟩ := hmargin_ex
  let W_Φ : Set (ℝ × (Fin (D.N + D.N + 1) → ℝ)) := univ ×ˢ (smFromVec D.N ⁻¹' W_src)
  have hW_Φ_open : IsOpen W_Φ := isOpen_univ.prod (hW_src_open.preimage (smFromVec_contDiff D.N).continuous)
  let Φ : ℝ × (Fin (D.N + D.N + 1) → ℝ) → Fin n → ℝ := fun p => e' (extChartAt T.I x (D.r_tub (smFromVec D.N p.2)))
  have hΦ_sm : ContDiffOn ℝ ∞ Φ W_Φ := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (D.N + D.N + 1) → ℝ)) (𝓡 D.N) ∞
        (fun p : ℝ × (Fin (D.N + D.N + 1) → ℝ) => smFromVec D.N p.2) W_Φ :=
      (contMDiff_prod_of_contDiff' ((smFromVec_contDiff D.N).comp contDiff_snd)).contMDiffOn
    have h2 := D.hr_sm.comp h1 fun _ hp => hp.2.1
    have h3 := contMDiffOn_extChartAt.comp h2 fun _ hp => by simpa [extChartAt_source] using hp.2.2
    exact e'.contDiff.comp_contDiffOn (contDiffOn_of_prod_model' h3)
  set K_Φ : Set (ℝ × (Fin (D.N + D.N + 1) → ℝ)) :=
    (fun p : (unitInterval × unitInterval) × PlaneCoord => (p.2 0, smVec D p.1 p.2)) '' (K_rs ×ˢ closure U₀)
  have hK_Φ_comp : IsCompact K_Φ :=
    (hK_rs_comp.prod hU₀c).image
      (((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).prod_mk (smVec_cont D))
  have hK_Φ_sub : K_Φ ⊆ W_Φ := by
    rintro _ ⟨⟨rs, y⟩, ⟨hrs, hy⟩, rfl⟩
    refine ⟨mem_univ _, ?_⟩
    show smFromVec D.N (smVec D rs y) ∈ W_src
    rw [smFromVec_smVec]
    exact hK_prod rs hrs y hy
  obtain ⟨η, hη, hcomp⟩ := comp_enorm_tendsto D.hk4 isOpen_thickening hU₀c hV hVU hW_Φ_open hK_Φ_comp hK_Φ_sub
    Φ hΦ_sm (smVec D rs₀)
    ((smVec_cont D).comp ((continuous_const (y := rs₀)).prod_mk continuous_id)).continuousOn
    (fun y hy => ⟨(rs₀, y), ⟨mem_closedBall_self (by positivity), subset_closure hy⟩, rfl⟩)
    (smVec_sob D rs₀ U₀ isOpen_thickening hU₀c) hε'
  filter_upwards [closedBall_mem_nhds rs₀ (half_pos hρ_rs), smVec_tendsto D U₀ isOpen_thickening hU₀c rs₀ η hη]
    with rs hrsK hvec_le
  have hpatch_rs : (smMap D rs.1 rs.2.1).inPatch x V := fun y hy => by
    rw [smMap_out]
    exact (hK_prod rs hrsK y (subset_closure (hVU.2 hy))).2
  refine ⟨hpatch_rs, fun j => ?_⟩
  obtain ⟨_, hcomp_lt⟩ := hcomp (smVec D rs)
    ((smVec_cont D).comp ((continuous_const (y := rs)).prod_mk continuous_id)).continuousOn
    (fun y hy => ⟨(rs, y), ⟨hrsK, subset_closure hy⟩, rfl⟩) hvec_le
  have hdiff_j : chartSobolevENorm V k 2
      (fun y => (smMap D rs.1 rs.2.1).coord x e' y j - (smMap D rs₀.1 rs₀.2.1).coord x e' y j) < ENNReal.ofReal ε' := by
    have heq_j : (fun y => (smMap D rs.1 rs.2.1).coord x e' y j - (smMap D rs₀.1 rs₀.2.1).coord x e' y j) =
        fun y => Φ (y 0, smVec D rs y) j - Φ (y 0, smVec D rs₀ y) j := by
      ext y; simp only [FloerCylinderMap.coord, Φ, smMap_out, smFromVec_smVec]
    rw [heq_j]
    exact lt_of_le_of_lt (Finset.single_le_sum
      (f := fun j' : Fin n => chartSobolevENorm V k 2 (fun y => Φ (y 0, smVec D rs y) j' - Φ (y 0, smVec D rs₀ y) j'))
      (fun _ _ => zero_le _) (Finset.mem_univ j)) hcomp_lt
  have hsob_diff1 := FloerLinearization.Continuity.Norms.TgtPatch.sob_sub hV
    ((smMap_weighted D rs).1 x V hV hVc hpatch_rs n e' j)
    ((smMap_weighted D rs₀).1 x V hV hVc hpatch₀ n e' j)
  have hsob_diff2 := FloerLinearization.Continuity.Norms.TgtPatch.sob_sub hV
    ((smMap_weighted D rs₀).1 x V hV hVc hpatch₀ n e' j)
    (ha.1 x V hV hVc ha_patch n e' j)
  have hsplit : (fun y => (smMap D rs.1 rs.2.1).coord x e' y j - a.coord x e' y j) =
      fun y => ((smMap D rs₀.1 rs₀.2.1).coord x e' y j - a.coord x e' y j) +
        ((smMap D rs.1 rs.2.1).coord x e' y j - (smMap D rs₀.1 rs₀.2.1).coord x e' y j) := by ext y; ring
  change chartSobolevENorm V k 2 (fun y => (smMap D rs.1 rs.2.1).coord x e' y j - a.coord x e' y j) < ENNReal.ofReal ε
  rw [hsplit]
  calc chartSobolevENorm V k 2 _
      ≤ chartSobolevENorm V k 2 (fun y => (smMap D rs₀.1 rs₀.2.1).coord x e' y j - a.coord x e' y j) +
          chartSobolevENorm V k 2 (fun y => (smMap D rs.1 rs.2.1).coord x e' y j - (smMap D rs₀.1 rs₀.2.1).coord x e' y j) :=
        FloerLinearization.Continuity.Norms.TgtPatch.enorm_add hV hsob_diff2 hsob_diff1
    _ ≤ chartSobolevENorm V k 2 (fun y => (smMap D rs₀.1 rs₀.2.1).coord x e' y j - a.coord x e' y j) + ENNReal.ofReal ε' :=
        add_le_add_left hdiff_j.le _
    _ < ENNReal.ofReal ε := hmargin_lt j

private lemma smMap_tail_open {p q : FloerEnd T} {k : ℕ} {δ' : ℝ} {R' : ℕ}
    {γ : unitInterval → FloerStage T p q k δ' R'} (D : SmoothData γ)
    (a : FloerCylinderMap T p q) (b : Bool) (N_t : ℝ) (hN_t : D.S₁ + 2 ≤ N_t) (ε : ℝ) :
    IsOpen {rs : unitInterval × unitInterval |
      (smMap D rs.1 rs.2.1).inTube b (D.A b) N_t ∧
        FloerTailBound k δ' N_t
          (fun y => (smMap D rs.1 rs.2.1).logAt b (D.A b) y - a.logAt b (D.A b) y)
          (ENNReal.ofReal (ε ^ 2))} := by
  have hloop_all : ∀ (rs : unitInterval × unitInterval) (y : PlaneCoord), N_t ≤ y 1 →
      (smMap D rs.1 rs.2.1).outward b y = (floerOrbitAt p q b).loop (y 0 : FloerTime) := fun rs y hy => by
    cases b with
    | true =>
      have hc := smRaw_end D rs.1 rs.2.1 y (by rw [abs_of_nonneg (by linarith [D.hS₁] : 0 ≤ y 1)]; linarith)
      rw [if_pos (by linarith [D.hS₁])] at hc
      rw [smMap_out]; exact hc
    | false =>
      have hc := smRaw_end D rs.1 rs.2.1 (FloerEndMap.Tube.pt (y 0) (-(y 1)))
        (by simp only [FloerEndMap.Tube.pt_one, abs_neg, abs_of_nonneg (by linarith [D.hS₁] : 0 ≤ y 1)]; linarith)
      have hout := smMap_out D rs.1 rs.2.1 (FloerEndMap.Tube.pt (y 0) (-(y 1)))
      simp only [FloerCylinderMap.outward, FloerEndMap.Tube.pt_zero, FloerEndMap.Tube.pt_one,
        ↓reduceIte, Bool.false_eq_true, if_neg (by linarith [D.hS₁] : ¬(0 ≤ -(y 1)))] at hc hout ⊢
      exact hout.trans hc
  have hcond_eq : ∀ rs : unitInterval × unitInterval,
      ((smMap D rs.1 rs.2.1).inTube b (D.A b) N_t ∧
        FloerTailBound k δ' N_t (fun y => (smMap D rs.1 rs.2.1).logAt b (D.A b) y - a.logAt b (D.A b) y)
          (ENNReal.ofReal (ε ^ 2))) ↔
      ((smMap D 0 0).inTube b (D.A b) N_t ∧
        FloerTailBound k δ' N_t (fun y => (smMap D 0 0).logAt b (D.A b) y - a.logAt b (D.A b) y)
          (ENNReal.ofReal (ε ^ 2))) := by
    intro rs
    have hin : ∀ rs' : unitInterval × unitInterval, (smMap D rs'.1 rs'.2.1).inTube b (D.A b) N_t := fun rs' y hy => by
      change (smMap D rs'.1 rs'.2.1).outward b y ∈ (D.A b).image (y 0 : FloerTime)
      rw [hloop_all rs' y hy]; simpa [(D.A b).center] using ((D.A b).log_exp (y 0 : FloerTime) 0 ((D.A b).zero _)).1
    have hlog_eq : ∀ y : PlaneCoord, N_t ≤ y 1 →
        (smMap D rs.1 rs.2.1).logAt b (D.A b) y = (smMap D 0 0).logAt b (D.A b) y := fun y hy => by
      change (D.A b).log (y 0 : FloerTime) ((smMap D rs.1 rs.2.1).outward b y) =
        (D.A b).log (y 0 : FloerTime) ((smMap D 0 (0 : unitInterval).1).outward b y)
      rw [hloop_all rs y hy, hloop_all (0, 0) y hy]
    refine and_congr ⟨fun _ => hin (0, 0), fun _ => hin rs⟩
      ⟨fun ⟨G', hG', hlt⟩ => ?_, fun ⟨G', hG', hlt⟩ => ?_⟩
    · refine ⟨G', fun i ab hab => ⟨?_, (hG' i ab hab).2.1, (hG' i ab hab).2.2⟩, hlt⟩
      refine (chartWeakDerivWord_congr (endStrip N_t) (chartDirectionWord ab) ?_ (G' i ab)).1 (hG' i ab hab).1
      filter_upwards [ae_restrict_mem (isOpen_lt continuous_const
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with y hy
      simp only [Pi.sub_apply, hlog_eq y hy.le]
    · refine ⟨G', fun i ab hab => ⟨?_, (hG' i ab hab).2.1, (hG' i ab hab).2.2⟩, hlt⟩
      refine (chartWeakDerivWord_congr (endStrip N_t) (chartDirectionWord ab) ?_ (G' i ab)).1 (hG' i ab hab).1
      filter_upwards [ae_restrict_mem (isOpen_lt continuous_const
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with y hy
      simp only [Pi.sub_apply, (hlog_eq y hy.le).symm]
  by_cases hcond : (smMap D 0 0).inTube b (D.A b) N_t ∧
      FloerTailBound k δ' N_t (fun y => (smMap D 0 0).logAt b (D.A b) y - a.logAt b (D.A b) y)
        (ENNReal.ofReal (ε ^ 2))
  · convert isOpen_univ; ext rs; exact iff_true_intro ((hcond_eq rs).2 hcond)
  · convert isOpen_empty; ext rs; exact iff_false_intro (fun h => hcond ((hcond_eq rs).1 h))

set_option maxHeartbeats 800000 in
/-- Step 4: Given a continuous constant-path loop `γ` (at weight `δ'`, cutoff `R'`) that equals
`m.stage.map` on `[0, 1/3] ∪ [2/3, 1]` and is uniformly end-constant outside `|y 1| ≤ S₁`,
construct a continuous 2D homotopy to a jointly smooth end-fixed loop `u` satisfying
`FloerSmoothEndFixedMapLoop m endCut u`. -/
theorem smoothLoop_homotopy {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ} {R' : ℕ}
    (m : FloerModelledDatum T p q k δ)
    (hm_sm : FloerMapSmoothEndConstant m.stage.map)
    (hδ'_pos : 0 < δ') (hδ'_le : δ' ≤ δ) (hmR : m.R ≤ R')
    (S₁ : ℝ) (hS₁ : 1 ≤ S₁)
    (γ : unitInterval → FloerStage T p q k δ' R')
    (hγ : @Continuous unitInterval (FloerStage T p q k δ' R') inferInstance
      (FloerStage.standard T p q k δ' R') γ)
    (_hγ_path : ∀ s : unitInterval, (γ s).path = m.stage.path)
    (hγ_ends_le : ∀ s : unitInterval, (s : ℝ) ≤ 1 / 3 → (γ s).map = m.stage.map)
    (hγ_ends_ge : ∀ s : unitInterval, 2 / 3 ≤ (s : ℝ) → (γ s).map = m.stage.map)
    (hγ_const : ∀ (s : unitInterval) (y : PlaneCoord), S₁ ≤ |y 1| →
      (γ s).map.outward true y = if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime)) :
    ∃ (endCut : ℝ) (u : unitInterval → FloerCylinderMap T p q)
      (Γ : unitInterval × unitInterval → FloerStage T p q k δ' R'),
      @Continuous (unitInterval × unitInterval) (FloerStage T p q k δ' R') inferInstance
        (FloerStage.standard T p q k δ' R') Γ ∧
      (∀ r s : unitInterval, (Γ (r, s)).path = m.stage.path) ∧
      (∀ s : unitInterval, (Γ (0, s)).map = (γ s).map) ∧
      (∀ s : unitInterval, (Γ (1, s)).map = u s) ∧
      (∀ r : unitInterval, (Γ (r, 0)).map = m.stage.map ∧ (Γ (r, 1)).map = m.stage.map) ∧
      FloerSmoothEndFixedMapLoop m endCut u := by
  letI := T.σ.manifold
  letI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI : Nonempty T.M := ⟨p.loop 0⟩
  have hk4 : 4 ≤ k := by have := m.stage.small.1; omega
  obtain ⟨S_m, hS_m⟩ := hm_sm.2
  choose A _ _ _ using m.stage.weighted.2
  obtain ⟨N, e, ε_r, r_tub, hε_r, he_sm, hr_left, hr_sm⟩ := exists_smooth_retraction_target T
  have he_cont : Continuous e := he_sm.continuous
  have hγExt_le : ∀ s : ℝ, s ≤ 1 / 3 → smGammaExt γ s = m.stage.map := fun s hs =>
    hγ_ends_le _ (by
      change (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) ≤ 1 / 3
      rw [coe_projIcc]
      exact max_le (by norm_num) ((min_le_right _ _).trans hs))
  have hγExt_ge : ∀ s : ℝ, 2 / 3 ≤ s → smGammaExt γ s = m.stage.map := fun s hs =>
    hγ_ends_ge _ (by
      change 2 / 3 ≤ (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)
      rw [coe_projIcc]
      exact le_max_of_le_right (le_min (by norm_num) hs))
  have hγExt_cont : Continuous (fun z : ℝ × PlaneCoord => (smGammaExt γ z.1).outward true z.2) :=
    (continuous_loop_outward γ hγ true).comp
      (((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp continuous_fst).prod_mk continuous_snd)
  let F : ℝ × PlaneCoord → Fin N → ℝ := fun z i => e ((smGammaExt γ z.1).outward true z.2) i
  have hF_cont : ∀ i : Fin N, Continuous (fun z => F z i) := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).continuous.comp (he_cont.comp hγExt_cont)
  have hF_per : ∀ (i : Fin N) (s : ℝ) (y : PlaneCoord), F (s, y + planeDir 0) i = F (s, y) i :=
    fun i s y => by simp only [F, smGammaExt_per γ s y]
  let K_pad : Set (ℝ × PlaneCoord) :=
    Icc (-1 : ℝ) 2 ×ˢ
      ((fun p : ℝ × ℝ => FloerEndMap.Tube.pt p.1 p.2) '' (Icc (-1 : ℝ) 2 ×ˢ Icc (-(S₁ + 3)) (S₁ + 3)))
  have hpt_cont : Continuous (fun p : ℝ × ℝ => FloerEndMap.Tube.pt p.1 p.2) :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have hK_pad_comp : IsCompact K_pad :=
    isCompact_Icc.prod ((isCompact_Icc.prod isCompact_Icc).image hpt_cont)
  have hUC := hK_pad_comp.uniformContinuousOn_of_continuous (he_cont.comp hγExt_cont).continuousOn
  obtain ⟨r_u, hr_u, hr_u_spec⟩ :=
    Metric.uniformContinuousOn_iff.1 hUC (ε_r / (2 * ((N : ℝ) + 1))) (by positivity)
  set η₀ : ℝ := min (1 / 2) (min (r_u / (2 * max molRadius 1)) (1 / (2 * max molRadius 1)))
  have hη₀_pos : 0 < η₀ := by
    have hmr : 0 < max molRadius 1 := lt_max_of_lt_right one_pos
    exact lt_min (by norm_num) (lt_min (div_pos hr_u (by positivity)) (div_pos one_pos (by positivity)))
  have hη₀_half_lt : η₀ / 2 < r_u := by
    have h1 : η₀ ≤ r_u / (2 * max molRadius 1) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : 1 ≤ max molRadius 1 := le_max_right _ _
    have h3 : η₀ * (2 * max molRadius 1) ≤ r_u := (le_div_iff₀ (by positivity)).1 h1
    nlinarith
  have hη₀_R_lt : η₀ * molRadius < r_u := by
    have h1 : η₀ ≤ r_u / (2 * max molRadius 1) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : molRadius ≤ max molRadius 1 := le_max_left _ _
    have h3 : η₀ * (2 * max molRadius 1) ≤ r_u := (le_div_iff₀ (by positivity)).1 h1
    nlinarith [molRadius_pos]
  have hη₀_R_le : η₀ * molRadius ≤ 1 / 2 := by
    have h1 : η₀ ≤ 1 / (2 * max molRadius 1) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : molRadius ≤ max molRadius 1 := le_max_left _ _
    have h3 : η₀ * (2 * max molRadius 1) ≤ 1 := (le_div_iff₀ (by positivity)).1 h1
    nlinarith [molRadius_pos]
  have hη₀_le_half : η₀ ≤ 1 / 2 := min_le_left _ _
  let convVec : ℝ × PlaneCoord → EuclideanSpace ℝ (Fin N) := fun z =>
    (EuclideanSpace.equiv (Fin N) ℝ).symm (fun i => conv3D η₀ (fun q => F q i) z)
  have hconv_sm : ContDiff ℝ ∞ convVec :=
    (EuclideanSpace.equiv (Fin N) ℝ).symm.contDiff.comp
      (contDiff_pi.2 fun i => conv3D_contDiff hη₀_pos (hF_cont i))
  have hconv_per : ∀ s y, convVec (s, y + planeDir 0) = convVec (s, y) := fun s y => by
    ext i; exact conv3D_periodic (hF_per i) s y
  have hconv_close : ∀ (s : ℝ) (y : PlaneCoord), s ∈ Icc (0 : ℝ) 1 → |y 1| ≤ S₁ + 2 →
      ‖convVec (s, y) - e ((smGammaExt γ s).outward true y)‖ < ε_r := by
    intro s y hs hy
    set k0 : ℤ := ⌊y 0⌋
    set y' : PlaneCoord := y + (-(k0 : ℝ)) • planeDir 0
    have hy'0 : y' 0 ∈ Icc (0 : ℝ) 1 := by
      have h1 : y' 0 = y 0 - (k0 : ℝ) := by simp [y', planeDir]; ring
      rw [h1]; exact ⟨sub_nonneg.2 (Int.floor_le _), le_of_lt (by linarith [Int.lt_floor_add_one (y 0)])⟩
    have hy'1 : y' 1 = y 1 := by simp [y', planeDir]
    have hshift_eq : convVec (s, y) - e ((smGammaExt γ s).outward true y) =
        convVec (s, y') - e ((smGammaExt γ s).outward true y') := by
      have hc : Function.Periodic (fun w => convVec (s, w)) (planeDir 0) := hconv_per s
      have he : Function.Periodic (fun w => e ((smGammaExt γ s).outward true w)) (planeDir 0) := fun w => by
        dsimp only; rw [smGammaExt_per γ s w]
      have hcast : (-(k0 : ℝ)) • planeDir 0 = (-k0) • planeDir 0 := by
        rw [← Int.cast_smul_eq_zsmul ℝ (-k0), Int.cast_neg]
      have h1 : convVec (s, y') = convVec (s, y) := by dsimp [y']; rw [hcast]; exact hc.zsmul (-k0) y
      have h2 : e ((smGammaExt γ s).outward true y') = e ((smGammaExt γ s).outward true y) := by
        dsimp [y']; rw [hcast]; exact he.zsmul (-k0) y
      rw [h1, h2]
    rw [hshift_eq]
    have hy'_pad : (s, y') ∈ K_pad :=
      ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, (y' 0, y' 1),
        ⟨⟨by linarith [hy'0.1], by linarith [hy'0.2]⟩,
         ⟨by linarith [(abs_le.1 hy).1, hy'1], by linarith [(abs_le.1 hy).2, hy'1]⟩⟩,
        pt_eta_eq y'⟩
    have hcomp_bd : ∀ i : Fin N, |conv3D η₀ (fun q => F q i) (s, y') - F (s, y') i| ≤
        ε_r / (2 * ((N : ℝ) + 1)) := fun i => by
      refine conv3D_dist_le hη₀_pos (hF_cont i) (by positivity) fun q hq1 hq2 => ?_
      have hq_pad : q ∈ K_pad := by
        have hq_s : q.1 ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [(abs_le.1 hq1).2, hs.1], by linarith [(abs_le.1 hq1).1, hs.2]⟩
        have hq_y0 : |y' 0 - q.2 0| ≤ η₀ * molRadius := by
          calc |y' 0 - q.2 0| = ‖(y' - q.2) 0‖ := by simp [Real.norm_eq_abs]
            _ ≤ ‖y' - q.2‖ := euclid_apply_le_norm (y' - q.2) 0
            _ ≤ η₀ * molRadius := hq2
        have hq_y1 : |y' 1 - q.2 1| ≤ η₀ * molRadius := by
          calc |y' 1 - q.2 1| = ‖(y' - q.2) 1‖ := by simp [Real.norm_eq_abs]
            _ ≤ ‖y' - q.2‖ := euclid_apply_le_norm (y' - q.2) 1
            _ ≤ η₀ * molRadius := hq2
        exact ⟨hq_s, (q.2 0, q.2 1),
          ⟨⟨by linarith [(abs_le.1 hq_y0).2, hy'0.1], by linarith [(abs_le.1 hq_y0).1, hy'0.2]⟩,
           ⟨by linarith [(abs_le.1 hq_y1).2, (abs_le.1 hy).1, hy'1], by linarith [(abs_le.1 hq_y1).1, (abs_le.1 hy).2, hy'1]⟩⟩,
          pt_eta_eq q.2⟩
      have hdist_q : dist q (s, y') < r_u := by
        rw [Prod.dist_eq, Real.dist_eq, abs_sub_comm, dist_eq_norm, norm_sub_rev]
        exact max_lt (hq1.trans_lt hη₀_half_lt) (hq2.trans_lt hη₀_R_lt)
      have he_dist := hr_u_spec q hq_pad (s, y') hy'_pad hdist_q
      rw [dist_eq_norm] at he_dist
      calc |F q i - F (s, y') i| = ‖(e ((smGammaExt γ q.1).outward true q.2) - e ((smGammaExt γ s).outward true y')) i‖ := by
            simp [F, Real.norm_eq_abs]
        _ ≤ ‖e ((smGammaExt γ q.1).outward true q.2) - e ((smGammaExt γ s).outward true y')‖ := euclid_apply_le_norm _ i
        _ ≤ ε_r / (2 * ((N : ℝ) + 1)) := he_dist.le
    set v : EuclideanSpace ℝ (Fin N) := convVec (s, y') - e ((smGammaExt γ s).outward true y')
    have hnorm_le : ‖v‖ ≤ ∑ i : Fin N, |v i| := by
      have hsq : ∑ i : Fin N, |v i| ^ 2 ≤ (∑ i : Fin N, |v i|) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)) (abs_nonneg (v i))
      calc ‖v‖ = √(∑ i : Fin N, ‖v i‖ ^ 2) := EuclideanSpace.norm_eq v
        _ = √(∑ i : Fin N, |v i| ^ 2) := by simp [Real.norm_eq_abs]
        _ ≤ √((∑ i : Fin N, |v i|) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ∑ i : Fin N, |v i| := Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    calc ‖v‖ ≤ ∑ i : Fin N, |conv3D η₀ (fun q => F q i) (s, y') - F (s, y') i| := hnorm_le
      _ ≤ ∑ _i : Fin N, (ε_r / (2 * ((N : ℝ) + 1))) := Finset.sum_le_sum fun i _ => hcomp_bd i
      _ = (N : ℝ) * (ε_r / (2 * ((N : ℝ) + 1))) := by simp
      _ < ε_r := by
          have hpos : (0 : ℝ) < 2 * ((N : ℝ) + 1) := by positivity
          rw [mul_div_assoc', div_lt_iff₀ hpos]
          nlinarith [hε_r, Nat.cast_nonneg (α := ℝ) N]
  let D : SmoothData γ :=
    ⟨hk4, hγ, S₁, hS₁, hγ_const, A, N, e, ε_r, r_tub, hε_r, he_sm, hr_left, hr_sm,
      η₀, hη₀_pos, convVec, hconv_sm, hconv_per, hconv_close⟩
  -- Global smoothness of `U (s, y) := r_tub (smBlend D 1 s y)` on `ℝ × PlaneCoord`:
  have hG1_sm : ContDiff ℝ ∞ (fun z : ℝ × PlaneCoord => smBlend D 1 z.1 z.2) := by
    rw [contDiff_iff_contDiffAt]
    intro z₀
    by_cases hmid : (1 / 6 < z₀.1 ∧ z₀.1 < 5 / 6) ∧ |z₀.2 1| < S₁ + 1
    · have hopen : IsOpen {z : ℝ × PlaneCoord | (1 / 6 < z.1 ∧ z.1 < 5 / 6) ∧ |z.2 1| < S₁ + 1} :=
        ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)).inter
          (isOpen_lt ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).abs continuous_const)
      have hev : (fun z : ℝ × PlaneCoord => smBlend D 1 z.1 z.2) =ᶠ[𝓝 z₀] convVec := by
        filter_upwards [hopen.mem_nhds hmid] with z hz
        have hα1 : smAlpha S₁ z = 1 := by simp [smAlpha, sBump_eq_one hz.1.1.le hz.1.2.le, coreBump2_eq_one hz.2.le]
        change (1 - 1 * smAlpha S₁ z) • e _ + (1 * smAlpha S₁ z) • convVec z = convVec z
        simp [hα1]
      exact hconv_sm.contDiffAt.congr_of_eventuallyEq hev
    · have he_at : ContDiffAt ℝ ∞ (fun z : ℝ × PlaneCoord => e ((smGammaExt γ z.1).outward true z.2)) z₀ := by
        by_cases hs1 : z₀.1 < 1 / 3
        · have hev : (fun z : ℝ × PlaneCoord => e ((smGammaExt γ z.1).outward true z.2)) =ᶠ[𝓝 z₀]
              fun z => e (m.stage.map.outward true z.2) := by
            filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hs1] with z hz
            rw [hγExt_le z.1 (le_of_lt hz)]
          refine ContDiffAt.congr_of_eventuallyEq ?_ hev
          rw [← contMDiffAt_iff_contDiffAt]
          exact (he_sm.comp (hm_sm.1.comp contDiff_snd.contMDiff)).contMDiffAt
        · by_cases hs2 : 2 / 3 < z₀.1
          · have hev : (fun z : ℝ × PlaneCoord => e ((smGammaExt γ z.1).outward true z.2)) =ᶠ[𝓝 z₀]
                fun z => e (m.stage.map.outward true z.2) := by
              filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hs2] with z hz
              rw [hγExt_ge z.1 (le_of_lt hz)]
            refine ContDiffAt.congr_of_eventuallyEq ?_ hev
            rw [← contMDiffAt_iff_contDiffAt]
            exact (he_sm.comp (hm_sm.1.comp contDiff_snd.contMDiff)).contMDiffAt
          · have hy_gt : S₁ < |z₀.2 1| := by
              have : ¬(|z₀.2 1| < S₁ + 1) := fun h => hmid ⟨⟨by linarith, by linarith⟩, h⟩
              linarith
            rcases lt_abs.1 hy_gt with hpos | hneg
            · have hev : (fun z : ℝ × PlaneCoord => e ((smGammaExt γ z.1).outward true z.2)) =ᶠ[𝓝 z₀]
                  fun z => e (p.loop (z.2 0 : FloerTime)) := by
                filter_upwards [(isOpen_lt continuous_const
                  ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd)).mem_nhds hpos] with z hz
                have hz' : S₁ < z.2 1 := hz
                dsimp only [smGammaExt]
                rw [hγ_const _ z.2 (by rw [abs_of_nonneg (by linarith : 0 ≤ z.2 1)]; exact le_of_lt hz'),
                  if_pos (by linarith)]
              refine ContDiffAt.congr_of_eventuallyEq ?_ hev
              rw [← contMDiffAt_iff_contDiffAt]
              exact (he_sm.comp (p.smooth.comp
                ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.comp contDiff_snd).contMDiff)).contMDiffAt
            · have hev : (fun z : ℝ × PlaneCoord => e ((smGammaExt γ z.1).outward true z.2)) =ᶠ[𝓝 z₀]
                  fun z => e (q.loop (z.2 0 : FloerTime)) := by
                filter_upwards [(isOpen_lt
                  ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd)
                  continuous_const).mem_nhds (by linarith : z₀.2 1 < -S₁)] with z hz
                have hz' : z.2 1 < -S₁ := hz
                dsimp only [smGammaExt]
                rw [hγ_const _ z.2 (by rw [abs_of_neg (by linarith : z.2 1 < 0)]; linarith),
                  if_neg (by linarith)]
              refine ContDiffAt.congr_of_eventuallyEq ?_ hev
              rw [← contMDiffAt_iff_contDiffAt]
              exact (he_sm.comp (q.smooth.comp
                ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.comp contDiff_snd).contMDiff)).contMDiffAt
      exact ((contDiffAt_const.sub (contDiffAt_const.mul (smAlpha_contDiff S₁).contDiffAt)).smul he_at).add
        ((contDiffAt_const.mul (smAlpha_contDiff S₁).contDiffAt).smul hconv_sm.contDiffAt)
  let U : ℝ × PlaneCoord → T.M := fun z => r_tub (smBlend D 1 z.1 z.2)
  have hU_sm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PlaneCoord)) T.I ∞ U := fun z =>
    (hr_sm.contMDiffAt (isOpen_thickening.mem_nhds (smBlend_tube D ⟨zero_le_one, le_rfl⟩ z.1 z.2))).comp
      z (contMDiff_prod_of_contDiff' hG1_sm z)
  have huHom_zero : ∀ s : unitInterval, smMap D 0 s.1 = (γ s).map := fun s => by
    cases hs : (γ s).map with | mk su sneg spos =>
    have heq : (smMap D 0 s.1).u = su := by
      ext ⟨t, x⟩
      induction t using QuotientAddGroup.induction_on with
      | H t₀ =>
        have hpt : (smMap D 0 s.1).u ((t₀ : FloerTime), x) = (smMap D 0 s.1).outward true (FloerEndMap.Tube.pt t₀ x) := by
          simp [FloerCylinderMap.outward, FloerEndMap.Tube.pt_zero, FloerEndMap.Tube.pt_one]
        rw [hpt, smMap_out]
        simp only [smBlend, Set.Icc.coe_zero, zero_mul, sub_zero, one_smul, zero_smul, add_zero, D.hr_left,
          smGammaExt_coe, FloerCylinderMap.outward, FloerEndMap.Tube.pt_zero, FloerEndMap.Tube.pt_one, ↓reduceIte, hs]
    cases hu : smMap D 0 s.1; rw [hu] at heq; simp only at heq; subst heq; rfl
  have huHom_end_s : ∀ (r : unitInterval) (s : ℝ), (s ≤ 1 / 12 ∨ 11 / 12 ≤ s) → smMap D r s = m.stage.map := by
    intro r s hs
    cases hm : m.stage.map with | mk mu mneg mpos =>
    have heq : (smMap D r s).u = mu := by
      ext ⟨t, x⟩
      induction t using QuotientAddGroup.induction_on with
      | H t₀ =>
        have hpt : (smMap D r s).u ((t₀ : FloerTime), x) = (smMap D r s).outward true (FloerEndMap.Tube.pt t₀ x) := by
          simp [FloerCylinderMap.outward, FloerEndMap.Tube.pt_zero, FloerEndMap.Tube.pt_one]
        have hα0 : smAlpha S₁ (s, FloerEndMap.Tube.pt t₀ x) = 0 := by
          rcases hs with h | h
          · simp [smAlpha, sBump_eq_zero_of_le h]
          · simp [smAlpha, sBump_eq_zero_of_ge h]
        have hγm : smGammaExt γ s = m.stage.map := by
          rcases hs with h | h
          · exact hγExt_le s (by linarith)
          · exact hγExt_ge s (by linarith)
        rw [hpt, smMap_out]
        simp only [smBlend, D, hα0, mul_zero, sub_zero, one_smul, zero_smul, add_zero, hr_left,
          hγm, FloerCylinderMap.outward, FloerEndMap.Tube.pt_zero, FloerEndMap.Tube.pt_one, ↓reduceIte, hm]
    cases hu : smMap D r s; rw [hu] at heq; simp only at heq; subst heq; rfl
  have hsmall' : m.stage.path.admissible k δ' := m.stage.path.shrink m.stage.small hδ'_pos hδ'_le
  have hleft' : ∀ s : ℝ, s ≤ -(R' : ℝ) → m.stage.path.H s = q.H ∧ m.stage.path.J s = m.stage.path.minus :=
    fun s hs => m.stage.left s (hs.trans (neg_le_neg (Nat.cast_le.mpr hmR)))
  have hright' : ∀ s : ℝ, (R' : ℝ) ≤ s → m.stage.path.H s = p.H ∧ m.stage.path.J s = m.stage.path.plus :=
    fun s hs => m.stage.right s ((Nat.cast_le.mpr hmR).trans hs)
  let Γ : unitInterval × unitInterval → FloerStage T p q k δ' R' := fun rs =>
    ⟨m.stage.path, hsmall', smMap D rs.1 rs.2.1, smMap_weighted D rs, hleft', hright'⟩
  have hΓ_cont : @Continuous (unitInterval × unitInterval) (FloerStage T p q k δ' R')
      inferInstance (FloerStage.standard T p q k δ' R') Γ := by
    rw [← FloerEndMap.Topo.stage_topology_eq A (S₁ + 2) (by linarith)]
    unfold FloerStage.topology
    rw [continuous_induced_rng, continuous_generateFrom_iff]
    rintro S hS
    cases hS with
    | h a x j K hc hv ε hε =>
      by_cases hp : ∀ y ∈ K, ‖iteratedFDeriv ℝ j (m.stage.path.hCoord x) y - iteratedFDeriv ℝ j (a.hCoord x) y‖ < ε
      · convert isOpen_univ; ext rs; exact iff_true_intro hp
      · convert isOpen_empty; ext rs; exact iff_false_intro hp
    | j a x v j K hc hv ε hε =>
      by_cases hp : ∀ y ∈ K, ‖iteratedFDeriv ℝ j (m.stage.path.jCoord x v) y - iteratedFDeriv ℝ j (a.jCoord x v) y‖ < ε
      · convert isOpen_univ; ext rs; exact iff_true_intro hp
      · convert isOpen_empty; ext rs; exact iff_false_intro hp
    | tail a ha b B hB N_t hN_t hEnd ε hε =>
      have hBeq : B = A b := Set.mem_singleton_iff.1 hB
      subst hBeq
      exact smMap_tail_open D a b N_t hN_t ε
    | core a ha x V hV hVc ha_patch n e' ε hε =>
      exact smMap_core_open D a ha x V hV hVc ha_patch n e' ε hε
  set endCut : ℝ := max (S₁ + 2) S_m
  let u : unitInterval → FloerCylinderMap T p q := fun s => smMap D 1 s.1
  have hu0 : u 0 = m.stage.map := huHom_end_s 1 0 (Or.inl (by norm_num))
  have hu1 : u 1 = m.stage.map := huHom_end_s 1 1 (Or.inr (by norm_num))
  have hW_w : ∀ τ : ℝ, (smMap D 1 τ).weighted k δ := fun τ =>
    end_constant_weighted A (smMap D 1 τ)
      (smooth_map_localW (smMap D 1 τ) (by
        have heq : (smMap D 1 τ).outward true = fun y => U (τ, y) := funext fun y => smMap_out D 1 τ y
        rw [heq]; exact hU_sm.comp (contMDiff_const.prod_mk contMDiff_id)))
      (S₁ + 2) (by linarith) (fun y hy => by rw [smMap_out]; exact smRaw_end D 1 τ y hy)
  have hcont_orig : @Continuous unitInterval (FloerStage T p q k δ m.R) inferInstance
      (FloerStage.standard T p q k δ m.R)
      (fun s => FloerStage.mk m.stage.path m.stage.small (u s) (hW_w s.1) m.stage.left m.stage.right) := by
    letI : TopologicalSpace (FloerStage T p q k δ m.R) := FloerStage.standard T p q k δ m.R
    have hR := continuous_stage_of_smooth_maps m.stage.path m.stage.small m.stage.left m.stage.right
      (fun τ => smMap D 1 τ) hW_w (S₁ + 1) (by linarith) (by
        have heq : (fun z : ℝ × PlaneCoord => (smMap D 1 z.1).outward true z.2) = U :=
          funext fun z => smMap_out D 1 z.1 z.2
        rw [heq]; exact hU_sm)
      (fun τ y hy => by rw [smMap_out]; exact smRaw_end D 1 τ y (by linarith))
    exact hR.comp continuous_subtype_val
  refine ⟨endCut, u, Γ, hΓ_cont, fun _ _ => rfl, huHom_zero, fun _ => rfl,
    fun r => ⟨huHom_end_s r 0 (Or.inl (by norm_num)), huHom_end_s r 1 (Or.inr (by norm_num))⟩,
    hu0, hu1, ⟨fun s => hW_w s.1, hcont_orig⟩, ⟨U, hU_sm, fun s y => (smMap_out D 1 s.1 y).symm⟩,
    fun s y hy => ?_⟩
  have h1 := smRaw_end D 1 s.1 y ((le_max_left _ _).trans hy)
  have h2 := hS_m y ((le_max_right _ _).trans hy)
  change (smMap D 1 s.1).outward true y = m.stage.map.outward true y
  rw [smMap_out, h1, h2]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform
