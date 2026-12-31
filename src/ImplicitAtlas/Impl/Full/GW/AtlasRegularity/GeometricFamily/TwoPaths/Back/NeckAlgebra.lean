import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Back.NeckUniform

/-! # Algebraic Neck Identities and Periodic `HasCovJet` on Bubble Necks (Pardon B.7.3) -/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open Set Topology Filter MeasureTheory AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Back

section NeckAlgebra

variable {I : Context} (g : G I)

theorem neckForm_back_eq_retained (hg : g.Good) {w : W g} {p : g.D.P} (hp : p ∈ g.D.Ω)
    {h : (w.f p).H} (hret : w.Return p h) (j : Fin g.D.N) (ha : p.1 j = 0)
    (b : Bool) {y : PlaneCoord} (hy : 0 ≤ y 1) :
    g.neckForm 0 (w.form 0 (w.back p h)) j b y = g.neckForm p (w.form p h) j b y := by
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hval : valid (p.1 j) (y 1) := ⟨hy, Or.inl ha⟩
  have hval0 : valid ((0 : g.D.P).1 j) (y 1) := ⟨hy, Or.inl rfl⟩
  have hup := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hval
  have hu0 := ((hg.2.2.2.2.1.2.2 0 hp0).2.2.2 j).2 b y hval0
  have hu_eq : g.u p (g.c.endPt p j b y) = g.u 0 (g.c.endPt 0 j b y) := by
    rw [hup.1, hu0.1]; simp [G.flat, ha]
  have hpt_self : ∀ x v, g.tube.pt x x v = v := fun x v => (hg.2.2.2.1.2.2.2.2.2.1 x).2.2.2 v
  ext l
  have hret_pt := hret.2 j b y hy (planeDir l.1)
  simp only [ha, ne_eq, not_true_eq_false, false_and, ↓reduceIte] at hret_pt
  unfold G.neckForm G.anchored
  rw [hret_pt, hu_eq, hpt_self]

theorem neckForm_back_eq_zero_of_gt {w : W g} {p : g.D.P} {h : (w.f p).H} (hret : w.Return p h)
    (j : Fin g.D.N) (ha : p.1 j ≠ 0) (b : Bool) {y : PlaneCoord}
    (hy0 : 0 ≤ y 1) (hy1 : 3 * length (p.1 j) + 1 ≤ y 1) :
    g.neckForm 0 (w.form 0 (w.back p h)) j b y = 0 := by
  ext l
  have hret_pt := hret.2 j b y hy0 (planeDir l.1)
  unfold G.neckForm G.anchored
  rw [hret_pt]
  by_cases hgt : 6 * length (p.1 j) < y 1
  · rw [if_pos ⟨ha, hgt⟩, map_zero, map_zero]; rfl
  · rw [if_neg (by tauto), if_neg ha, g.cut.right _ (by linarith), zero_smul, map_zero, map_zero]; rfl

theorem neckForm_back_eq_mul (hg : g.Good) {w : W g} {p : g.D.P} (hp : p ∈ g.D.Ω)
    {h : (w.f p).H} (hret : w.Return p h) (j : Fin g.D.N) (ha : p.1 j ≠ 0)
    (b : Bool) {y : PlaneCoord} (hy0 : 0 ≤ y 1) (hy1 : y 1 ≤ 4 * length (p.1 j))
    (r : Fin 2 × G.UnitFrame (I := I)) :
    g.neckForm 0 (w.form 0 (w.back p h)) j b y r =
      ∑ c : Fin 2 × G.UnitFrame (I := I),
        backNeckMat g p j b y r c * g.neckForm p (w.form p h) j b y c := by
  have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hval : valid (p.1 j) (y 1) := ⟨hy0, Or.inr (by linarith)⟩
  have hup := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hval
  have htgt : (g.node j, g.u p (g.c.endPt p j b y)) ∈ g.tube.target := by
    have := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, g.flat p j b (y 1, y 0)⟩ hup.2.1).1
    simpa [hup.1] using this
  have htgt_sym : (g.u p (g.c.endPt p j b y), g.node j) ∈ g.tube.target :=
    (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt).1
  have hpt_inv : ∀ v, g.tube.pt (g.node j) (g.u p (g.c.endPt p j b y))
      (g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j) v) = v :=
    fun v => ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt_sym).2.2.2 v).1
  set v : I.V := w.form p h (g.c.cyl p j b y) (g.deriv p (g.c.cyl p j b) y (planeDir r.1))
  set wv : I.R := g.anchored p j b y v
  have hv_eq : g.tube.pt (g.node j) (g.u p (g.c.endPt p j b y)) ((g.nodeFrame j).symm wv) = v := by
    simp only [wv, G.anchored, LinearEquiv.symm_apply_apply, hpt_inv]
  have hwv_decomp : wv = ∑ c₂ : G.UnitFrame (I := I), wv c₂ • (Pi.single c₂ (1 : ℝ) : I.R) := by
    ext m; simp [Finset.sum_apply, Pi.single_apply]
  have hret_pt := hret.2 j b y hy0 (planeDir r.1)
  dsimp only at hret_pt
  rw [if_neg (by intro hc; linarith [hc.2]), if_neg ha] at hret_pt
  have hsum_rhs : (∑ c : Fin 2 × G.UnitFrame (I := I),
      backNeckMat g p j b y r c * g.neckForm p (w.form p h) j b y c) =
      g.cut.b (y 1 - 3 * length (p.1 j)) *
        ∑ c₂ : G.UnitFrame (I := I),
          backHolonomy g p j b y (Pi.single c₂ 1) r.2 * wv c₂ := by
    rw [Fintype.sum_prod_type]
    have hfin : ∀ d : Fin 2, (∑ c₂ : G.UnitFrame (I := I),
        backNeckMat g p j b y r (d, c₂) * g.neckForm p (w.form p h) j b y (d, c₂)) =
        if r.1 = d then g.cut.b (y 1 - 3 * length (p.1 j)) *
          ∑ c₂ : G.UnitFrame (I := I),
            backHolonomy g p j b y (Pi.single c₂ 1) r.2 * wv c₂ else 0 := by
      intro d
      by_cases hrd : r.1 = d
      · subst hrd
        simp only [backNeckMat, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c₂ _ => ?_
        change g.cut.b (y 1 - 3 * length (p.1 j)) * backHolonomy g p j b y (Pi.single c₂ 1) r.2 * wv c₂ = _
        ring
      · simp [backNeckMat, hrd]
    simp [hfin, Finset.sum_ite_eq]
  rw [hsum_rhs]
  unfold G.neckForm G.anchored
  rw [hret_pt, _root_.map_smul, _root_.map_smul, Pi.smul_apply, smul_eq_mul]
  congr 1
  have hhol_wv : backHolonomy g p j b y wv r.2 =
      g.nodeFrame j (g.tube.pt (g.u 0 (g.c.endPt 0 j b y)) (g.node j)
        (g.tube.pt (g.u p (g.c.endPt p j b y)) (g.u 0 (g.c.endPt 0 j b y)) v)) r.2 := by
    simp only [backHolonomy, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hv_eq]
  rw [← hhol_wv]
  conv_lhs => rw [hwv_decomp]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun c₂ _ => ?_
  rw [_root_.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem neckForm_false_eq_neg_true_seam (hg : g.Good) {w : W g} {p : g.D.P} (hp : p ∈ g.D.Ω)
    {h : (w.f p).H} {r_tot : ℝ} (htgt : g.TargetSq p (w.form p h) r_tot)
    (j : Fin g.D.N) (ha : p.1 j ≠ 0) {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) :
    g.neckForm p (w.form p h) j false y =
      -(g.neckForm p (w.form p h) j true (seam (p.1 j) y)) := by
  have hnode := (hg.2.2.1.2 p hp).2.2 j
  have hwide_open : IsOpen (wide (p.1 j)) := by
    have : wide (p.1 j) = {z : PlaneCoord | -1 / 4 < z 1 ∧ z 1 < 6 * length (p.1 j) + 1 / 4} := by
      ext z; simp [wide, ha]
    rw [this]
    exact (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).inter
      (isOpen_lt (EuclideanSpace.proj 1).continuous continuous_const)
  have hseam_mem : seam (p.1 j) y ∈ wide (p.1 j) := by
    simp only [wide, ha, false_or, mem_setOf_eq, seam_apply_one] at hy ⊢
    constructor <;> linarith
  have hcyl_eq : g.c.cyl p j false y = g.c.cyl p j true (seam (p.1 j) y) :=
    ((hnode.2.2.2 false).2 y hy).2.2.2.2 ha
  have hend_eq : g.c.endPt p j false y = g.c.endPt p j true (seam (p.1 j) y) :=
    congrArg (g.D.norm p).ν hcyl_eq
  have hcyl_ev : g.c.cyl p j false =ᶠ[𝓝 y] (g.c.cyl p j true) ∘ seam (p.1 j) := by
    filter_upwards [hwide_open.mem_nhds hy] with z hz
    exact ((hnode.2.2.2 false).2 z hz).2.2.2.2 ha
  have hmd_true : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j true) (seam (p.1 j) y) :=
    ((hnode.2.2.2 true).1.contMDiffAt (hwide_open.mem_nhds hseam_mem)).mdifferentiableAt (by simp)
  have hseam_fd : HasFDerivAt (seam (p.1 j)) (-ContinuousLinearMap.id ℝ PlaneCoord) y := by
    have : seam (p.1 j) = fun z => !₂[twist (p.1 j), 6 * length (p.1 j)] - z :=
      funext (seam_eq_sub (p.1 j))
    rw [this]
    simpa [zero_sub] using (hasFDerivAt_const (c := !₂[twist (p.1 j), 6 * length (p.1 j)]) (x := y)).sub
      (hasFDerivAt_id (𝕜 := ℝ) y)
  have hmd_seam : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) (seam (p.1 j)) y :=
    hseam_fd.differentiableAt.mdifferentiableAt
  have hderiv_eq : ∀ d : Fin 2, g.deriv p (g.c.cyl p j false) y (planeDir d) =
      -(g.deriv p (g.c.cyl p j true) (seam (p.1 j) y) (planeDir d)) := fun d => by
    unfold G.deriv
    rw [hcyl_ev.mfderiv_eq, mfderiv_comp y hmd_true hmd_seam]
    change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j true) (seam (p.1 j) y)
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) (seam (p.1 j)) y (planeDir d)) = _
    rw [mfderiv_eq_fderiv, hseam_fd.fderiv]
    exact map_neg (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p j true) (seam (p.1 j) y)) (planeDir d)
  obtain ⟨⟨L, hL⟩, _, _⟩ := htgt.1 (g.c.cyl p j true (seam (p.1 j) y))
  ext l
  unfold G.neckForm G.anchored
  rw [Pi.neg_apply, hend_eq, hcyl_eq, hderiv_eq l.1, hL, map_neg, map_neg, map_neg, Pi.neg_apply]

private theorem chartWeakDeriv_shift_dir0_local {U : Set PlaneCoord} (hU : IsOpen U)
    (hpre : (fun y : PlaneCoord => y + planeDir 0) ⁻¹' U = U)
    {d : Fin 2} {u v : PlaneCoord → ℝ} (huv : chartWeakDeriv U (planeDir d) u v) :
    chartWeakDeriv U (planeDir d) (fun y => u (y + planeDir 0)) (fun y => v (y + planeDir 0)) := by
  let e : PlaneCoord ≃ᵐ PlaneCoord :=
    { toFun := fun y => y + planeDir 0, invFun := fun y => y - planeDir 0
      left_inv := fun y => add_sub_cancel_right y _, right_inv := fun y => sub_add_cancel y _
      measurable_toFun := measurable_id.add_const _, measurable_invFun := measurable_id.sub_const _ }
  have hmp : MeasurePreserving e (volume.restrict U) (volume.restrict U) := by
    have h := (measurePreserving_add_right volume (planeDir 0)).restrict_preimage hU.measurableSet
    rwa [hpre] at h
  have hloc_t : ∀ {z : PlaneCoord → ℝ}, LocallyIntegrableOn z U volume →
      LocallyIntegrableOn (fun y => z (y + planeDir 0)) U volume := by
    intro z hz x hx
    have hfx : e x ∈ U := by
      have : x ∈ (fun y : PlaneCoord => y + planeDir 0) ⁻¹' U := by rwa [hpre]
      exact this
    obtain ⟨s, hs, hint⟩ := hz (e x) hfx
    rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hfx)] at hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    have hint_cb : IntegrableOn z (Metric.closedBall (e x) (ε / 2)) volume :=
      hint.mono_set ((Metric.closedBall_subset_ball (half_lt_self hε)).trans hball)
    refine ⟨e ⁻¹' Metric.closedBall (e x) (ε / 2),
      nhdsWithin_le_nhds ((continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
        (Metric.closedBall_mem_nhds _ (half_pos hε))), ?_⟩
    exact (((measurePreserving_add_right volume (planeDir 0)).restrict_preimage
      measurableSet_closedBall).integrable_comp_emb e.measurableEmbedding).mpr hint_cb
  refine ⟨hloc_t huv.1, hloc_t huv.2.1, fun φ hφ => ?_⟩
  have hφ' : IsChartTestFunction U (fun y => φ (y - planeDir 0)) := by
    have hts : tsupport (fun y => φ (y - planeDir 0)) = (· - planeDir 0) ⁻¹' tsupport φ := by
      simpa using tsupport_comp_homeomorph φ (Homeomorph.subRight (planeDir 0))
    refine ⟨fun m => (hφ.1 m).comp (contDiff_id.sub contDiff_const), ?_, ?_⟩
    · rw [HasCompactSupport, hts]
      have : (· - planeDir 0) ⁻¹' tsupport φ = (· + planeDir 0) '' tsupport φ := by
        ext y; constructor
        · intro hy; exact ⟨y - planeDir 0, hy, sub_add_cancel y _⟩
        · rintro ⟨z, hz, rfl⟩; simpa using hz
      rw [this]; exact hφ.2.1.image (continuous_id.add continuous_const)
    · rw [hts]; intro y hy
      have hz : y - planeDir 0 ∈ U := hφ.2.2 hy
      have : y - planeDir 0 ∈ (fun z : PlaneCoord => z + planeDir 0) ⁻¹' U := by rwa [hpre]
      simpa [sub_add_cancel] using this
  have hderiv : ∀ y, fderiv ℝ (fun z => φ (z - planeDir 0)) y (planeDir d) = fderiv ℝ φ (y - planeDir 0) (planeDir d) := by
    intro y
    have h1 : HasFDerivAt (fun z : PlaneCoord => z - planeDir 0) (ContinuousLinearMap.id ℝ PlaneCoord) y :=
      (hasFDerivAt_id y).sub_const _
    have h2 : HasFDerivAt φ (fderiv ℝ φ (y - planeDir 0)) (y - planeDir 0) :=
      ((hφ.1 1).differentiable le_rfl (y - planeDir 0)).hasFDerivAt
    have hcomp : (fun z => φ (z - planeDir 0)) = φ ∘ (fun z => z - planeDir 0) := rfl
    rw [hcomp, (h2.comp y h1).fderiv]; simp
  have h1 : ∫ y in U, u (y + planeDir 0) * fderiv ℝ φ y (planeDir d) =
      ∫ y in U, u y * fderiv ℝ (fun z => φ (z - planeDir 0)) y (planeDir d) := by
    have h1a := hmp.integral_comp' (g := fun y => u y * fderiv ℝ (fun z => φ (z - planeDir 0)) y (planeDir d))
    have h1b : (fun y => u (e y) * fderiv ℝ (fun z => φ (z - planeDir 0)) (e y) (planeDir d)) =
        fun y => u (y + planeDir 0) * fderiv ℝ φ y (planeDir d) := by
      ext y; simp only [e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, hderiv, add_sub_cancel_right]
    rwa [h1b] at h1a
  have h2 : ∫ y in U, v (y + planeDir 0) * φ y = ∫ y in U, v y * φ (y - planeDir 0) := by
    have := hmp.integral_comp' (g := fun y => v y * φ (y - planeDir 0))
    simpa [e] using this
  rw [h1, h2]; exact huv.2.2 (fun z => φ (z - planeDir 0)) hφ'

private theorem hasCovJet_shift_dir0 {ι : Type*} [Fintype ι] {k : ℕ}
    {U : Set PlaneCoord} (hU : IsOpen U)
    (hpre : (fun y : PlaneCoord => y + planeDir 0) ⁻¹' U = U)
    {f : PlaneCoord → ι → ℝ} {J : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hJ : HasCovJet U 0 k f J) :
    HasCovJet U 0 k (fun y => f (y + planeDir 0)) (fun u y => J u (y + planeDir 0)) := by
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + planeDir 0)
      (volume.restrict U) (volume.restrict U) := by
    have h := (measurePreserving_add_right volume (planeDir 0)).restrict_preimage hU.measurableSet
    rwa [hpre] at h
  intro u hu
  induction u with
  | nil => exact hmp.quasiMeasurePreserving.ae_eq_comp (hJ [] hu)
  | cons d u' ih =>
    refine ⟨fun y => J u' (y + planeDir 0), ih (Nat.le_of_succ_le hu), ?_⟩
    refine (chartWeakCovDeriv_zero_iff d _ _).mpr fun i => ?_
    rcases hJ (d :: u') hu with ⟨m, hm, hd⟩
    have heq := chartWeakCovWord_zero_ae_unique hU u' EventuallyEq.rfl (hJ u' (Nat.le_of_succ_le hu)) hm
    have heqi : (fun x => J u' x i) =ᵐ[volume.restrict U] (fun x => m x i) := heq.mono fun x hx => congrFun hx i
    have h1 : chartWeakDeriv U (planeDir d) (fun x => J u' x i) (fun x => J (d :: u') x i) :=
      chartWeakDeriv_congr heqi.symm EventuallyEq.rfl ((chartWeakCovDeriv_zero_iff d m _).mp hd i)
    have h2 := chartWeakDeriv_shift_dir0_local hU hpre h1
    exact h2

theorem hasCovJet_bubbleNeck_periodic_ae {ι : Type*} [Fintype ι] {k : ℕ} {S : ℝ}
    {f : PlaneCoord → ι → ℝ} {J : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hper : IsPeriodicIn (PieceKind.bubbleNeck S).region f)
    (hJ : HasCovJet (PieceKind.bubbleNeck S).region.strip 0 k f J)
    (w : List (Fin 2)) (hw : w.length ≤ k) :
    (fun y => J w (y + planeDir 0)) =ᵐ[volume.restrict (PieceKind.bubbleNeck S).region.strip] J w := by
  have hpre : (fun y : PlaneCoord => y + planeDir 0) ⁻¹' (PieceKind.bubbleNeck S).region.strip =
      (PieceKind.bubbleNeck S).region.strip := by
    ext y
    have h1 : (y + planeDir 0) 1 = y 1 := by
      rw [PiLp.add_apply, planeDir_zero_apply]; norm_num
    change 0 < (y + planeDir 0) 1 ∧ (y + planeDir 0) 1 < 6 * S ↔ 0 < y 1 ∧ y 1 < 6 * S
    rw [h1]
  have htr := hasCovJet_shift_dir0 (PieceKind.bubbleNeck S).region.isOpen_strip hpre hJ
  exact chartWeakCovWord_zero_ae_unique (PieceKind.bubbleNeck S).region.isOpen_strip w hper (htr w hw) (hJ w hw)

theorem hasCovJet_neg_comp_seam {ι : Type*} [Fintype ι] (a : ℂ) {k : ℕ}
    {f : PlaneCoord → ι → ℝ} {J : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hJ : HasCovJet (PieceKind.bubbleNeck (length a)).region.strip 0 k f J) :
    HasCovJet (PieceKind.bubbleNeck (length a)).region.strip 0 k (fun y => -(f (seam a y)))
      (fun u y => (-1 : ℝ) ^ (u.length + 1) • J u (seam a y)) := by
  set R := (PieceKind.bubbleNeck (length a)).region
  have h1 := hasCovJet_comp_seam a hJ
  have h2 := hasCovJet_smul_smooth R.isOpen_strip (a := fun _ => (-1 : ℝ)) contDiffOn_const h1
  intro u hu
  have h3 := h2 u hu
  have heq_f : (fun y => (-1 : ℝ) • f (seam a y)) = fun y => -(f (seam a y)) := by ext y r; simp
  have heq_j : ∀ v : List (Fin 2), leibnizJet (fun _ => (-1 : ℝ))
      (fun w x => (-1 : ℝ) ^ w.length • J w (seam a x)) v =
      fun y => (-1 : ℝ) ^ (v.length + 1) • J v (seam a y) := by
    intro v; ext y r
    simp only [leibnizJet, Pi.smul_apply, smul_eq_mul]
    have hsub : ∀ (w : List (Fin 2)) (p : List (Fin 2) × List (Fin 2)),
        p ∈ wordSplits w → p.1 = [] → p.2 = w := by
      intro w; induction w with
      | nil => intro p hp _; simp [wordSplits] at hp; rw [hp]
      | cons d w ih =>
        intro p hp hp1
        simp only [wordSplits, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with ⟨q', hq', rfl | rfl⟩
        · simp at hp1
        · exact congrArg (d :: ·) (ih q' hq' hp1)
    have hterm : ∀ q ∈ wordSplits v,
        dirDerivWord q.1 (fun _ => (-1 : ℝ)) y * ((-1 : ℝ) ^ q.2.length * J q.2 (seam a y) r) =
        if q.1 = [] then (-1 : ℝ) ^ (v.length + 1) * J v (seam a y) r else 0 := by
      intro q hq; rw [dirDerivWord_const]
      split_ifs with hq1
      · rw [hsub v q hq hq1, pow_succ]; ring
      · simp
    have huniq : ∀ (w : List (Fin 2)) (C : ℝ),
        ((wordSplits w).map fun q => if q.1 = [] then C else 0).sum = C := by
      intro w C; induction w with
      | nil => simp [wordSplits]
      | cons d w ih => rw [wordSplits_cons_map_sum]; simp [ih]
    rw [List.map_congr_left hterm, huniq]
  change chartWeakCovWord R.strip 0 u (fun y => -(f (seam a y))) (fun y => (-1 : ℝ) ^ (u.length + 1) • J u (seam a y))
  rw [← heq_f, ← heq_j u]; exact h3

theorem hasPieceNormSq_bubbleEnd_eq_of_eqOn {ι : Type*} [Fintype ι] {k : ℕ} {δ : ℝ}
    {f₀ fₚ : PlaneCoord → ι → ℝ} {r₀ rₚ : ℝ}
    (heq : ∀ y : PlaneCoord, 0 ≤ y 1 → f₀ y = fₚ y)
    (h₀ : HasPieceNormSq PieceKind.bubbleEnd.region 0 k δ 0 f₀ r₀)
    (hₚ : HasPieceNormSq PieceKind.bubbleEnd.region 0 k δ 0 fₚ rₚ) :
    r₀ = rₚ := by
  rcases h₀ with ⟨J₀, hJ₀, _, hr₀⟩
  rcases hₚ with ⟨Jₚ, hJₚ, _, hrₚ⟩
  set R := PieceKind.bubbleEnd.region
  have hae_strip : f₀ =ᵐ[volume.restrict R.strip] fₚ := by
    filter_upwards [ae_restrict_mem R.isOpen_strip.measurableSet] with y hy
    exact heq y (le_of_lt hy)
  let words : Finset (List (Fin 2)) :=
    (Finset.range (k + 1)).biUnion fun l => Finset.univ.image (fun u : Fin l → Fin 2 => List.ofFn u)
  have hJ_strip : ∀ᵐ y ∂(volume.restrict R.strip), ∀ u ∈ words, J₀ u y = Jₚ u y :=
    (ae_ball_iff (Finset.countable_toSet words)).mpr fun u hu => by
      have hlen : u.length ≤ k := by
        simp only [words, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hu
        rcases hu with ⟨l, hl, _, _, rfl⟩; simp only [List.length_ofFn]; omega
      exact chartWeakCovWord_zero_ae_unique R.isOpen_strip u hae_strip (hJ₀ u hlen) (hJₚ u hlen)
  have hJ_per : ∀ᵐ y ∂(volume.restrict R.period), ∀ u ∈ words, J₀ u y = Jₚ u y :=
    ae_restrict_period_of_ae_restrict_strip hJ_strip
  have hP_meas : MeasurableSet R.period := by
    change MeasurableSet {x : PlaneCoord | 0 ≤ x 0 ∧ x 0 < 1 ∧ 0 ≤ x 1}
    exact ((isClosed_le continuous_const (EuclideanSpace.proj 0).continuous).measurableSet).inter
      (((isOpen_lt (EuclideanSpace.proj 0).continuous continuous_const).measurableSet).inter
        (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous).measurableSet)
  have hpw : ∀ᵐ y ∂(volume.restrict R.period),
      (∑ l ∈ Finset.range (k + 1), (pieceJets 0 f₀ J₀ y l) ^ 2) * Real.exp (2 * δ * R.distance y) =
      (∑ l ∈ Finset.range (k + 1), (pieceJets 0 fₚ Jₚ y l) ^ 2) * Real.exp (2 * δ * R.distance y) := by
    filter_upwards [ae_restrict_mem hP_meas, hJ_per] with y hyP hJy
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    cases l with
    | zero => rw [pieceJets_zero_sq, pieceJets_zero_sq, heq y hyP.2.2]
    | succ l' =>
      rw [pieceJets_succ_sq, pieceJets_succ_sq]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hmem : List.ofFn u ∈ words := by
        simp only [words, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨l' + 1, Finset.mem_range.mp hl, u, rfl⟩
      rw [hJy _ hmem]
  rw [hr₀, hrₚ]; congr 1; exact integral_congr_ae hpw

end NeckAlgebra

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Back
