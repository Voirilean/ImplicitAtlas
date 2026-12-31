import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.HalfNeckPrep
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.WeakJetUnique

/-!
# Algebraic Bubble-Neck Identities & Periodization (`NeckIdentities`)

Provides:
1. `hasPieceNormSq_bubbleNeck_unique`: uniqueness of `HasPieceNormSq` on `bubbleNeck S`.
2. `partialWord_const_zero`: `partialWord w (fun _ => c) = 0` for `w ≠ []`.
3. `neckField_sub_left` and `neckField_sub_right`: exact non-piecewise identities for
   `f_p y - v_n` on `[0, 4*S]` and `[2*S, 6*S]`.
4. `hasCovJet_periodic_rep`: replaces a weak jet of a `1`-periodic function on `strip` by a
   pointwise `1`-periodic representative agreeing a.e.
-/

noncomputable section

open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL MeasureTheory Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small

/-- Uniqueness of `HasPieceNormSq` on `bubbleNeck S` for the same function and constant. -/
lemma hasPieceNormSq_bubbleNeck_unique {ι : Type} [Fintype ι] {S : ℝ} {k : ℕ} {δ : ℝ}
    {c : ι → ℝ} {f : PlaneCoord → ι → ℝ} {r₁ r₂ : ℝ}
    (h₁ : HasPieceNormSq (PieceKind.bubbleNeck S).region 0 k δ c f r₁)
    (h₂ : HasPieceNormSq (PieceKind.bubbleNeck S).region 0 k δ c f r₂) : r₁ = r₂ := by
  rcases h₁ with ⟨J₁, hJ₁, hw₁⟩
  rcases h₂ with ⟨J₂, hJ₂, hw₂⟩
  have hopen : IsOpen (PieceKind.bubbleNeck S).region.strip :=
    (PieceKind.bubbleNeck S).region.isOpen_strip
  have restrict_to_period : ∀ {P : PlaneCoord → Prop},
      (∀ᵐ x ∂(volume.restrict (PieceKind.bubbleNeck S).region.strip), P x) →
      (∀ᵐ x ∂(volume.restrict (PieceKind.bubbleNeck S).region.period), P x) := by
    intro P hP
    rw [ae_restrict_iff' hopen.measurableSet] at hP
    filter_upwards [bubbleNeck_period_ae_mem_strip S, ae_restrict_of_ae hP] with x hx hpx using hpx hx
  have hall : ∀ᵐ x ∂(volume.restrict (PieceKind.bubbleNeck S).region.period),
      ∀ j ∈ Finset.range k, ∀ w : Fin (j + 1) → Fin 2,
        J₁ (List.ofFn w) x = J₂ (List.ofFn w) x := by
    simp only [← Finset.mem_coe]
    rw [ae_ball_iff (Finset.countable_toSet _)]
    intro j hj
    rw [ae_all_iff]
    intro w
    have hlen : (List.ofFn w).length ≤ k := by
      rw [List.length_ofFn]; exact Finset.mem_range.mp (Finset.mem_coe.mp hj)
    exact restrict_to_period
      (chartWeakCovWord_zero_ae_unique hopen (List.ofFn w) EventuallyEq.rfl (hJ₁ _ hlen) (hJ₂ _ hlen))
  rw [hw₁.2, hw₂.2]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hall] with x hJx
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  cases j with
  | zero => rfl
  | succ m =>
    have hm : m ∈ Finset.range k := by simp only [Finset.mem_range] at hj ⊢; omega
    simp only [pieceJets, covTensorNormSq]
    congr 2; refine Finset.sum_congr rfl fun w _ => ?_; rw [hJx m hm w]

lemma partialWord_const_zero {ι : Type} [Fintype ι] (c : ι → ℝ) (w : List (Fin 2)) (hw : w ≠ [])
    (y : PlaneCoord) : partialWord w (fun _ => c) y = 0 := by
  induction w generalizing y with
  | nil => exact absurd rfl hw
  | cons d w' ih =>
    cases w' with
    | nil => simp [partialWord, fderiv_const_apply]
    | cons d' w'' =>
      have hz : partialWord (d' :: w'') (fun _ : PlaneCoord => c) = fun _ => 0 :=
        funext fun z => ih (List.cons_ne_nil _ _) z
      rw [partialWord, hz]; simp [fderiv_const_apply]

/-- Replace a `chartWeakCovWord U 0 w f g` by any a.e.-equal `f'` and `g'`. -/
lemma chartWeakCovWord_congr_ae {ι : Type} [Fintype ι] {U : Set PlaneCoord}
    (w : List (Fin 2)) {f f' g g' : PlaneCoord → ι → ℝ}
    (hf : f =ᵐ[volume.restrict U] f') (hg : g =ᵐ[volume.restrict U] g')
    (h : chartWeakCovWord U 0 w f g) : chartWeakCovWord U 0 w f' g' := by
  induction w generalizing f f' g g' with
  | nil => exact hf.symm.trans (h.trans hg)
  | cons d w ih =>
    rcases h with ⟨hprev, hcov, hd, hwd, heq⟩
    exact ⟨hprev, ih hf EventuallyEq.rfl hcov, hd, hwd, hg.symm.trans heq⟩

/-- Pull back `chartWeakDeriv` along translation `y ↦ y + c`. -/
lemma chartWeakDeriv_comp_add_right {U : Set PlaneCoord} (hU : IsOpen U) (c v : PlaneCoord)
    {f g : PlaneCoord → ℝ} (hwd : chartWeakDeriv U v f g) :
    chartWeakDeriv ((fun y => y + c) ⁻¹' U) v (fun y => f (y + c)) (fun y => g (y + c)) := by
  let V := (fun y : PlaneCoord => y + c) ⁻¹' U
  have hcont : Continuous (fun y : PlaneCoord => y + c) := continuous_id.add continuous_const
  have hV_open : IsOpen V := hU.preimage hcont
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + c) volume volume :=
    measurePreserving_add_right volume c
  have hme : MeasurableEmbedding (fun y : PlaneCoord => y + c) :=
    (MeasurableEquiv.addRight c).measurableEmbedding
  have hloc : ∀ h : PlaneCoord → ℝ, LocallyIntegrableOn h U volume →
      LocallyIntegrableOn (fun y => h (y + c)) V volume := by
    intro h hloc x hx
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hV_open x hx
    let K := Metric.closedBall x (r / 2)
    have hK_cpt : IsCompact K := isCompact_closedBall _ _
    have hKV : K ⊆ V := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hr_sub
    have hK'_sub : (fun y => y + c) '' K ⊆ U := by rintro _ ⟨y, hyK, rfl⟩; exact hKV hyK
    have hint := hloc.integrableOn_compact_subset hK'_sub (hK_cpt.image hcont)
    have hpre : (fun y => y + c) ⁻¹' ((fun y => y + c) '' K) = K :=
      Set.preimage_image_eq K (add_left_injective c)
    have hintK : IntegrableOn (fun y => h (y + c)) K volume := by
      have := hmp.integrableOn_comp_preimage hme (f := h) (s := (fun y => y + c) '' K)
      rw [hpre] at this; exact this.mpr hint
    exact ⟨K, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x (half_pos hr)), hintK⟩
  refine ⟨hloc f hwd.1, hloc g hwd.2.1, fun φ hφ => ?_⟩
  let ψ : PlaneCoord → ℝ := fun y => φ (y - c)
  have hψ_smooth : ∀ n : ℕ, ContDiff ℝ n ψ := fun n => (hφ.1 n).comp (contDiff_id.sub contDiff_const)
  have hts : tsupport ψ ⊆ (fun y => y + c) '' tsupport φ := by
    refine closure_minimal (fun y hy => ?_) (hφ.2.1.image hcont).isClosed
    exact ⟨y - c, subset_tsupport φ (by simpa [ψ] using hy), sub_add_cancel y c⟩
  have hψ_test : IsChartTestFunction U ψ :=
    ⟨hψ_smooth, HasCompactSupport.of_support_subset_isCompact (hφ.2.1.image hcont)
      ((subset_tsupport ψ).trans hts), fun y hy => by rcases hts hy with ⟨z, hz, rfl⟩; exact hφ.2.2 hz⟩
  have hfd : ∀ u : PlaneCoord, fderiv ℝ ψ u v = fderiv ℝ φ (u - c) v := fun u => by
    have h1 : HasFDerivAt (fun y : PlaneCoord => y - c) (ContinuousLinearMap.id ℝ PlaneCoord) u :=
      (hasFDerivAt_id u).sub (hasFDerivAt_const c u) |>.congr_fderiv (by ext x; simp)
    have h2 : HasFDerivAt φ (fderiv ℝ φ (u - c)) (u - c) :=
      ((hφ.1 1).differentiable (by norm_num) (u - c)).hasFDerivAt
    change fderiv ℝ (φ ∘ fun y : PlaneCoord => y - c) u v = _
    rw [(h2.comp u h1).fderiv]; simp
  have hVL : (∫ y in V, f (y + c) * fderiv ℝ φ y v) = ∫ y, f (y + c) * fderiv ℝ φ y v :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      have hzero : φ =ᶠ[nhds y] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds (fun ht => hy (hφ.2.2 ht))] with z hz
        exact image_eq_zero_of_nmem_tsupport hz
      simp [hzero.fderiv_eq]
  have hVR : (∫ y in V, g (y + c) * φ y) = ∫ y, g (y + c) * φ y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      simp [image_eq_zero_of_nmem_tsupport fun ht => hy (hφ.2.2 ht)]
  have hUL : (∫ u in U, f u * fderiv ℝ ψ u v) = ∫ u, f u * fderiv ℝ ψ u v :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
      have hzero : ψ =ᶠ[nhds u] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds (fun ht => hu (hψ_test.2.2 ht))] with z hz
        exact image_eq_zero_of_nmem_tsupport hz
      simp [hzero.fderiv_eq]
  have hUR : (∫ u in U, g u * ψ u) = ∫ u, g u * ψ u :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
      simp [image_eq_zero_of_nmem_tsupport fun ht => hu (hψ_test.2.2 ht)]
  have hchg1 : ∫ y, f (y + c) * fderiv ℝ φ y v = ∫ u, f u * fderiv ℝ ψ u v := by
    have := hmp.integral_comp hme (fun u => f u * fderiv ℝ ψ u v)
    simpa [hfd, add_sub_cancel_right] using this
  have hchg2 : ∫ y, g (y + c) * φ y = ∫ u, g u * ψ u := by
    have := hmp.integral_comp hme (fun u => g u * ψ u)
    simpa [ψ, add_sub_cancel_right] using this
  have hwd_full := hwd.2.2 ψ hψ_test
  rw [hUL, hUR] at hwd_full
  rw [hVL, hVR, hchg1, hchg2, hwd_full]

/-- Pointwise `1`-periodic representative of a weak jet on `(CylinderRegion.positive 0).strip`. -/
lemma hasCovJet_periodic_rep {ι : Type} [Fintype ι] {k : ℕ}
    {f : PlaneCoord → ι → ℝ} {G : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hper : ∀ y : PlaneCoord, 0 < y 1 → f (y + planeDir 0) = f y)
    (hG : HasCovJet (CylinderRegion.positive 0).strip 0 k f G) :
    let Gper : List (Fin 2) → PlaneCoord → ι → ℝ := fun u y => G u (plane (y 1) (Int.fract (y 0)))
    (∀ u y, Gper u (y + planeDir 0) = Gper u y) ∧
    (∀ u, u.length ≤ k → Gper u =ᵐ[volume.restrict (CylinderRegion.positive 0).strip] G u) ∧
    HasCovJet (CylinderRegion.positive 0).strip 0 k f Gper := by
  intro Gper
  let U := (CylinderRegion.positive 0).strip
  have hU : IsOpen U := (CylinderRegion.positive 0).isOpen_strip
  have hper_int : ∀ (m : ℤ) (y : PlaneCoord), 0 < y 1 → f (y + (m : ℝ) • planeDir 0) = f y := by
    intro m
    have h1 : ∀ (r : ℝ) (y : PlaneCoord), (y + r • planeDir 0) 1 = y 1 := fun r y => by
      simp [planeDir, EuclideanSpace.single_apply]
    induction m using Int.induction_on with
    | hz => intro y _; simp
    | hp n ih =>
      intro y hy
      have hstep : y + (((n : ℤ) + 1 : ℤ) : ℝ) • planeDir 0 =
          (y + ((n : ℤ) : ℝ) • planeDir 0) + planeDir 0 := by
        push_cast; rw [add_smul, one_smul, add_assoc]
      rw [hstep, hper _ (by rw [h1]; exact hy), ih y hy]
    | hn n ih =>
      intro y hy
      have hstep : y + (((-(n : ℤ) : ℤ) : ℝ) • planeDir 0) =
          (y + (((-(n : ℤ) - 1 : ℤ) : ℝ) • planeDir 0)) + planeDir 0 := by
        push_cast; rw [sub_smul, one_smul]; abel
      have hprev := hper (y + (((-(n : ℤ) - 1 : ℤ) : ℝ) • planeDir 0)) (by rw [h1]; exact hy)
      rw [← hstep, ih y hy] at hprev; exact hprev.symm
  have htrans_jet : ∀ (m : ℤ) (u : List (Fin 2)), u.length ≤ k →
      chartWeakCovWord U 0 u (fun y => f (y + (m : ℝ) • planeDir 0))
        (fun y => G u (y + (m : ℝ) • planeDir 0)) := by
    intro m
    have hpreU : (fun y : PlaneCoord => y + (m : ℝ) • planeDir 0) ⁻¹' U = U := by
      ext y; simp [U, CylinderRegion.strip, planeDir, EuclideanSpace.single_apply]
    have hmp := measurePreserving_add_right volume ((m : ℝ) • planeDir 0)
    have hstep : ∀ (u : List (Fin 2)) (f' g' : PlaneCoord → ι → ℝ),
        chartWeakCovWord U 0 u f' g' →
        chartWeakCovWord U 0 u (fun y => f' (y + (m : ℝ) • planeDir 0))
          (fun y => g' (y + (m : ℝ) • planeDir 0)) := by
      intro u; induction u with
      | nil =>
        intro f' g' h
        have hq := hmp.quasiMeasurePreserving.ae (ae_restrict_iff' hU.measurableSet |>.mp h)
        change ∀ᵐ y ∂(volume.restrict U), _
        rw [ae_restrict_iff' hU.measurableSet]
        filter_upwards [hq] with y hy hyU
        exact hy (by rwa [← hpreU] at hyU)
      | cons d u ih =>
        intro f' g' ⟨hp, hcov, hd, hwd, heq⟩
        refine ⟨fun y => hp (y + (m : ℝ) • planeDir 0), ih f' hp hcov,
          fun y => hd (y + (m : ℝ) • planeDir 0), fun i => ?_, ?_⟩
        · simpa only [hpreU] using chartWeakDeriv_comp_add_right hU ((m : ℝ) • planeDir 0) (planeDir d) (hwd i)
        · have hq := hmp.quasiMeasurePreserving.ae (ae_restrict_iff' hU.measurableSet |>.mp heq)
          change ∀ᵐ y ∂(volume.restrict U), _
          rw [ae_restrict_iff' hU.measurableSet]
          filter_upwards [hq] with y hy hyU
          exact hy (by rwa [← hpreU] at hyU)
    exact fun u hu => hstep u f (G u) (hG u hu)
  have hae_eq : ∀ u : List (Fin 2), u.length ≤ k → Gper u =ᵐ[volume.restrict U] G u := by
    intro u hu
    have hall : ∀ m : ℤ, ∀ᵐ y ∂(volume.restrict U), G u (y + (m : ℝ) • planeDir 0) = G u y := by
      intro m
      have hf_ae : (fun y => f (y + (m : ℝ) • planeDir 0)) =ᵐ[volume.restrict U] f := by
        filter_upwards [ae_restrict_mem hU.measurableSet] with y hy; exact hper_int m y hy
      exact chartWeakCovWord_zero_ae_unique hU u hf_ae (htrans_jet m u hu) (hG u hu)
    filter_upwards [ae_all_iff.mpr hall] with y hy
    have hpt : plane (y 1) (Int.fract (y 0)) = y + ((-(⌊y 0⌋ : ℤ) : ℤ) : ℝ) • planeDir 0 := by
      ext i; fin_cases i
      · simp [plane, planeDir, EuclideanSpace.single_apply, Int.fract, sub_eq_add_neg]
      · simp [plane, planeDir, EuclideanSpace.single_apply]
    dsimp only [Gper]; rw [hpt]; exact hy (-⌊y 0⌋)
  refine ⟨fun u y => ?_, hae_eq, fun u hu => chartWeakCovWord_congr_ae u EventuallyEq.rfl (hae_eq u hu).symm (hG u hu)⟩
  have h0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir, EuclideanSpace.single_apply]
  have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
  simp [Gper, h0, h1, Int.fract_add_one]

/-- Algebraic identity on `[0, 4*S]` expressing `f_p y - v_n` in terms of `matLeft` and `vecLeft`. -/
lemma neckField_sub_left {I : Context} {g : G I} (hg : g.Good) {w : W g}
    {p : g.D.P} (hp : p ∈ g.D.Ω) {κ : w.K} (hins : w.Insert p true κ.val (w.pre p κ))
    {j : Fin g.D.N} (ha : p.1 j ≠ 0) (hS4 : 4 < length (p.1 j))
    {y : PlaneCoord} (hy0 : 0 ≤ y 1) (hy4 : y 1 ≤ 4 * length (p.1 j)) :
    let S := length (p.1 j)
    let v_n := g.nodeFrame j (w.fld 0 κ.val (g.c.pair 0 j 0))
    let f₀ := g.neckField 0 (w.fld 0 κ.val) j true
    g.neckField p (w.fld p (w.pre p κ)) j true y - v_n =
      (fun i => ∑ l, matLeft g j true S y i l * (f₀ y l - v_n l)) + vecLeft g j true v_n S y := by
  intro S v_n f₀
  have htube := hg.2.2.2.1
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpre0 := hg.2.2.2.2.1.2.2 0 hp0
  have hprep := hg.2.2.2.2.1.2.2 p hp
  have hval0 : valid ((0 : g.D.P).1 j) (y 1) := by simpa [valid] using hy0
  have hvalp : valid (p.1 j) (y 1) := ⟨hy0, Or.inr (by linarith)⟩
  have hu0_eq : g.u 0 (g.c.endPt 0 j true y) = g.tube.exp (g.node j) (oldPlane g j true y) := by
    simpa [G.flat, oldPlane] using ((hpre0.2.2.2 j).2 true y hval0).1
  have hsrc0 : (⟨g.node j, oldPlane g j true y⟩ : I.TX) ∈ g.tube.source := by
    simpa [G.flat, oldPlane] using ((hpre0.2.2.2 j).2 true y hval0).2.1
  have htgt0 : (g.node j, g.tube.exp (g.node j) (oldPlane g j true y)) ∈ g.tube.target :=
    (htube.2.2.2.2.2.2.1 ⟨g.node j, oldPlane g j true y⟩ hsrc0).1
  have hpt0_inv : ∀ v : I.V,
      g.tube.pt (g.node j) (g.tube.exp (g.node j) (oldPlane g j true y))
        (g.tube.pt (g.tube.exp (g.node j) (oldPlane g j true y)) (g.node j) v) = v := fun v =>
    ((htube.2.2.2.2.2.2.2 (g.tube.exp (g.node j) (oldPlane g j true y)) (g.node j)
      (htube.2.2.2.2.2.2.2 _ _ htgt0).1).2.2.2 v).1
  have hξ_eq : w.fld 0 κ.val (g.c.endPt 0 j true y) =
      g.tube.pt (g.node j) (g.tube.exp (g.node j) (oldPlane g j true y)) ((g.nodeFrame j).symm (f₀ y)) := by
    dsimp only [f₀, G.neckField, G.anchored]
    rw [hu0_eq, LinearEquiv.symm_apply_apply, hpt0_inv]
  have hS_eq : length (p.1 j) = S := rfl
  have hfl_eq : g.flat p j true (y 1, y 0) = flatLeft g j true S y := by
    simp only [G.flat, ha, ↓reduceIte, pregluedBubbleMap, hS_eq]
    by_cases h1 : y 1 ≤ S - 1
    · have hχ1 : g.blend.χ (S - y 1) = 1 := g.blend.one_of_one_le (S - y 1) (by linarith)
      simp only [h1, ↓reduceIte, flatLeft, hχ1, one_smul, oldPlane]
    · by_cases h2 : y 1 ≤ S
      · simp only [h1, h2, ↓reduceIte, flattenEnd, flatLeft, oldPlane]
      · have h3 : y 1 ≤ 5 * S := by linarith
        have hχ0 : g.blend.χ (S - y 1) = 0 := g.blend.zero_of_nonpos (S - y 1) (by linarith)
        simp only [h1, h2, h3, ↓reduceIte, flatLeft, hχ0, zero_smul]
  have hup_eq : g.u p (g.c.endPt p j true y) = g.tube.exp (g.node j) (flatLeft g j true S y) := by
    rw [((hprep.2.2.2 j).2 true y hvalp).1, hfl_eq]
  have hfld_p := (hins.2.2 j).2 true y hvalp
  simp only [ha, ↓reduceIte] at hfld_p
  have hexp0 : g.tube.exp (g.node j) 0 = g.node j := (htube.2.2.2.2.2.1 (g.node j)).2.1
  have hpt_self : ∀ x v, g.tube.pt x x v = v := fun x v => (htube.2.2.2.2.2.1 x).2.2.2 v
  have hT_f0 : ∀ i, ∑ l, transportMat g j (oldPlane g j true y, flatLeft g j true S y) i l * f₀ y l =
      g.nodeFrame j (g.tube.pt (g.tube.exp (g.node j) (flatLeft g j true S y)) (g.node j)
        (g.tube.pt (g.tube.exp (g.node j) (oldPlane g j true y))
          (g.tube.exp (g.node j) (flatLeft g j true S y))
          (w.fld 0 κ.val (g.c.endPt 0 j true y)))) i := fun i => by
    rw [transportMat_apply_vec, ← hξ_eq]
  have hlin : ∀ i, (∑ l, matLeft g j true S y i l * (f₀ y l - v_n l)) + vecLeft g j true v_n S y i =
      (1 - g.blend.χ (y 1 - S)) *
        ((∑ l, transportMat g j (oldPlane g j true y, flatLeft g j true S y) i l * f₀ y l) - v_n i) := by
    intro i
    simp only [matLeft, vecLeft, mul_assoc, ← Finset.mul_sum]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, hlin i, hT_f0 i]
  dsimp only [G.neckField, G.anchored]
  rw [hup_eq, hfld_p]
  simp only [pregluedBubbleField, hS_eq, hfl_eq, plane_apply_coord]
  by_cases h1 : y 1 ≤ S - 1
  · have hχ1 : g.blend.χ (S - y 1) = 1 := g.blend.one_of_one_le (S - y 1) (by linarith)
    have hχ0 : g.blend.χ (y 1 - S) = 0 := g.blend.zero_of_nonpos (y 1 - S) (by linarith)
    have hfl1 : flatLeft g j true S y = oldPlane g j true y := by simp [flatLeft, hχ1]
    simp only [h1, ↓reduceIte, hfl1, hχ0, sub_zero, one_mul, hpt_self]
  · by_cases h2 : y 1 ≤ S
    · have hχ0 : g.blend.χ (y 1 - S) = 0 := g.blend.zero_of_nonpos (y 1 - S) (by linarith)
      simp only [h1, h2, ↓reduceIte, hχ0, sub_zero, one_mul, LinearMap.coe_mk, AddHom.coe_mk,
        LinearEquiv.coe_coe, oldPlane]
    · by_cases h3 : y 1 ≤ S + 1
      · have hfl0 : flatLeft g j true S y = 0 := by
          simp [flatLeft, g.blend.zero_of_nonpos (S - y 1) (by linarith)]
        simp only [h1, h2, h3, ↓reduceIte, hfl0, hexp0, hpt_self, map_add, _root_.map_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
          LinearEquiv.coe_coe, oldPlane, v_n]; ring
      · have h4 : y 1 ≤ 5 * S - 1 := by linarith
        have hfl0 : flatLeft g j true S y = 0 := by
          simp [flatLeft, g.blend.zero_of_nonpos (S - y 1) (by linarith)]
        have hχ1 : g.blend.χ (y 1 - S) = 1 := g.blend.one_of_one_le (y 1 - S) (by linarith)
        simp only [h1, h2, h3, h4, ↓reduceIte, hfl0, hexp0, hpt_self, hχ1, sub_self, zero_mul, v_n]

/-- Algebraic identity on `[2*S, 6*S]` expressing `f_p y - v_n` in terms of reflected `matLeft`/`vecLeft`. -/
lemma neckField_sub_right {I : Context} {g : G I} (hg : g.Good) {w : W g}
    {p : g.D.P} (hp : p ∈ g.D.Ω) {κ : w.K} (hins : w.Insert p true κ.val (w.pre p κ))
    {j : Fin g.D.N} (ha : p.1 j ≠ 0) (hS4 : 4 < length (p.1 j))
    {y : PlaneCoord} (hy2 : 2 * length (p.1 j) ≤ y 1) (hy6 : y 1 ≤ 6 * length (p.1 j)) :
    let S := length (p.1 j)
    let θ := twist (p.1 j)
    let y' := plane (6 * S) θ - y
    let v_n := g.nodeFrame j (w.fld 0 κ.val (g.c.pair 0 j 0))
    let f₀ := g.neckField 0 (w.fld 0 κ.val) j false
    g.neckField p (w.fld p (w.pre p κ)) j true y - v_n =
      (fun i => ∑ l, matLeft g j false S y' i l * (f₀ y' l - v_n l)) + vecLeft g j false v_n S y' := by
  intro S θ y' v_n f₀
  have hy'0 : 0 ≤ y' 1 := by simp only [y', PiLp.sub_apply, plane_apply_one]; linarith
  have hseam : bubbleSeamPoint S θ (y 1, y 0) = (y' 1, y' 0) := by
    simp [bubbleSeamPoint, bubbleSeam, y', plane]
  have htube := hg.2.2.2.1
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpre0 := hg.2.2.2.2.1.2.2 0 hp0
  have hprep := hg.2.2.2.2.1.2.2 p hp
  have hval0 : valid ((0 : g.D.P).1 j) (y' 1) := by simpa [valid] using hy'0
  have hvalp : valid (p.1 j) (y 1) := ⟨by linarith, Or.inr hy6⟩
  have hu0_eq : g.u 0 (g.c.endPt 0 j false y') = g.tube.exp (g.node j) (oldPlane g j false y') := by
    simpa [G.flat, oldPlane] using ((hpre0.2.2.2 j).2 false y' hval0).1
  have hsrc0 : (⟨g.node j, oldPlane g j false y'⟩ : I.TX) ∈ g.tube.source := by
    simpa [G.flat, oldPlane] using ((hpre0.2.2.2 j).2 false y' hval0).2.1
  have htgt0 : (g.node j, g.tube.exp (g.node j) (oldPlane g j false y')) ∈ g.tube.target :=
    (htube.2.2.2.2.2.2.1 ⟨g.node j, oldPlane g j false y'⟩ hsrc0).1
  have hpt0_inv : ∀ v : I.V,
      g.tube.pt (g.node j) (g.tube.exp (g.node j) (oldPlane g j false y'))
        (g.tube.pt (g.tube.exp (g.node j) (oldPlane g j false y')) (g.node j) v) = v := fun v =>
    ((htube.2.2.2.2.2.2.2 (g.tube.exp (g.node j) (oldPlane g j false y')) (g.node j)
      (htube.2.2.2.2.2.2.2 _ _ htgt0).1).2.2.2 v).1
  have hξ_eq : w.fld 0 κ.val (g.c.endPt 0 j false y') =
      g.tube.pt (g.node j) (g.tube.exp (g.node j) (oldPlane g j false y')) ((g.nodeFrame j).symm (f₀ y')) := by
    dsimp only [f₀, G.neckField, G.anchored]
    rw [hu0_eq, LinearEquiv.symm_apply_apply, hpt0_inv]
  have hS_eq : length (p.1 j) = S := rfl
  have hθ_eq : twist (p.1 j) = θ := rfl
  have hfl_eq : g.flat p j true (y 1, y 0) = flatLeft g j false S y' := by
    simp only [G.flat, ha, ↓reduceIte, pregluedBubbleMap, hS_eq, hθ_eq, hseam, Bool.not_true]
    have hn1 : ¬ y 1 ≤ S - 1 := by linarith
    have hn2 : ¬ y 1 ≤ S := by linarith
    simp only [hn1, hn2, ↓reduceIte]
    by_cases h3 : y 1 ≤ 5 * S
    · have hχ0 : g.blend.χ (S - y' 1) = 0 := g.blend.zero_of_nonpos (S - y' 1) (by
        simp only [y', PiLp.sub_apply, plane_apply_one]; linarith)
      simp only [h3, ↓reduceIte, flatLeft, hχ0, zero_smul]
    · by_cases h4 : y 1 ≤ 5 * S + 1
      · simp only [h3, h4, ↓reduceIte, flattenEnd, flatLeft, oldPlane]
      · have hχ1 : g.blend.χ (S - y' 1) = 1 := g.blend.one_of_one_le (S - y' 1) (by
          simp only [y', PiLp.sub_apply, plane_apply_one]; linarith)
        simp only [h3, h4, ↓reduceIte, flatLeft, hχ1, one_smul, oldPlane]
  have hup_eq : g.u p (g.c.endPt p j true y) = g.tube.exp (g.node j) (flatLeft g j false S y') := by
    rw [((hprep.2.2.2 j).2 true y hvalp).1, hfl_eq]
  have hfld_p := (hins.2.2 j).2 true y hvalp
  simp only [ha, ↓reduceIte] at hfld_p
  have hexp0 : g.tube.exp (g.node j) 0 = g.node j := (htube.2.2.2.2.2.1 (g.node j)).2.1
  have hpt_self : ∀ x v, g.tube.pt x x v = v := fun x v => (htube.2.2.2.2.2.1 x).2.2.2 v
  have hT_f0 : ∀ i, ∑ l, transportMat g j (oldPlane g j false y', flatLeft g j false S y') i l * f₀ y' l =
      g.nodeFrame j (g.tube.pt (g.tube.exp (g.node j) (flatLeft g j false S y')) (g.node j)
        (g.tube.pt (g.tube.exp (g.node j) (oldPlane g j false y'))
          (g.tube.exp (g.node j) (flatLeft g j false S y'))
          (w.fld 0 κ.val (g.c.endPt 0 j false y')))) i := fun i => by
    rw [transportMat_apply_vec, ← hξ_eq]
  have hlin : ∀ i, (∑ l, matLeft g j false S y' i l * (f₀ y' l - v_n l)) + vecLeft g j false v_n S y' i =
      (1 - g.blend.χ (y' 1 - S)) *
        ((∑ l, transportMat g j (oldPlane g j false y', flatLeft g j false S y') i l * f₀ y' l) - v_n i) := by
    intro i
    simp only [matLeft, vecLeft, mul_assoc, ← Finset.mul_sum]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, hlin i, hT_f0 i]
  dsimp only [G.neckField, G.anchored]
  rw [hup_eq, hfld_p]
  simp only [pregluedBubbleField, hS_eq, hθ_eq, hfl_eq, hseam, plane_apply_coord, Bool.not_true]
  have hn1 : ¬ y 1 ≤ S - 1 := by linarith
  have hn2 : ¬ y 1 ≤ S := by linarith
  have hn3 : ¬ y 1 ≤ S + 1 := by linarith
  simp only [hn1, hn2, hn3, ↓reduceIte]
  by_cases h4 : y 1 ≤ 5 * S - 1
  · have hfl0 : flatLeft g j false S y' = 0 := by
      simp [flatLeft, g.blend.zero_of_nonpos (S - y' 1) (by simp only [y', PiLp.sub_apply, plane_apply_one]; linarith)]
    have hχ1 : g.blend.χ (y' 1 - S) = 1 := g.blend.one_of_one_le (y' 1 - S) (by
      simp only [y', PiLp.sub_apply, plane_apply_one]; linarith)
    simp only [h4, ↓reduceIte, hfl0, hexp0, hpt_self, hχ1, sub_self, zero_mul, v_n]
  · by_cases h5 : y 1 ≤ 5 * S
    · have hfl0 : flatLeft g j false S y' = 0 := by
        simp [flatLeft, g.blend.zero_of_nonpos (S - y' 1) (by simp only [y', PiLp.sub_apply, plane_apply_one]; linarith)]
      simp only [h4, h5, ↓reduceIte, hfl0, hexp0, hpt_self, map_add, _root_.map_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
        LinearEquiv.coe_coe, oldPlane, v_n]; ring
    · by_cases h6 : y 1 ≤ 5 * S + 1
      · have hχ0 : g.blend.χ (y' 1 - S) = 0 := g.blend.zero_of_nonpos (y' 1 - S) (by
          simp only [y', PiLp.sub_apply, plane_apply_one]; linarith)
        simp only [h4, h5, h6, ↓reduceIte, hχ0, sub_zero, one_mul, LinearMap.coe_mk, AddHom.coe_mk,
          LinearEquiv.coe_coe, oldPlane]
      · have hχ1 : g.blend.χ (S - y' 1) = 1 := g.blend.one_of_one_le (S - y' 1) (by
          simp only [y', PiLp.sub_apply, plane_apply_one]; linarith)
        have hχ0 : g.blend.χ (y' 1 - S) = 0 := g.blend.zero_of_nonpos (y' 1 - S) (by
          simp only [y', PiLp.sub_apply, plane_apply_one]; linarith)
        have hfl1 : flatLeft g j false S y' = oldPlane g j false y' := by simp [flatLeft, hχ1]
        simp only [h4, h5, h6, ↓reduceIte, hfl1, hχ0, sub_zero, one_mul, hpt_self]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
