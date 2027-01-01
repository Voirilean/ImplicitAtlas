import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Dense.Cutoff
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift.RegularLoc
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.SmoothSobolev
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models.Local

/-! The section of the bundle realized by a cut-off form, and its Sobolev regularity. -/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal Matrix
open MeasureTheory Set Metric Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts.InclusionsParts
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Dense

variable {I : Context} {g : G I} {p : g.D.P}

/-- The section of the bundle represented by a form. -/
def formSec (B : BundleData I g p) (h : g.Form p) :
    SectionFamily B.A (Fin (Module.finrank ℝ I.V)) :=
  fun a y => (B.e a ((B.bundle.S.chart a).symm y)).symm
    (h (toRiem g p ((B.bundle.S.chart a).symm y))
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ)
        (fun u => toRiem g p ((B.bundle.S.chart a).symm u)) y (planeDir 0)))

lemma plane_eq_sum (v : PlaneCoord) : v = v 0 • planeDir 0 + v 1 • planeDir 1 := by
  ext i
  fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]

set_option maxHeartbeats 2000000 in
/-- `formSec` transforms by the cocycle of the bundle. -/
lemma formSec_trans (B : BundleData I g p) {h : g.Form p} (hh : PointCond h) (a b : B.A)
    {y : PlaneCoord} (hy : y ∈ B.bundle.S.overlap a b) :
    formSec B h b (B.bundle.S.chart b ((B.bundle.S.chart a).symm y)) =
      Matrix.mulVec (B.bundle.F.trans a b ((B.bundle.S.chart a).symm y)) (formSec B h a y) := by
  letI := I.J.ac.manifold
  have hyt : y ∈ (B.bundle.S.chart a).target := hy.1
  have hzb : (B.bundle.S.chart a).symm y ∈ (B.bundle.S.chart b).source := hy.2
  set z := (B.bundle.S.chart a).symm y with hz
  have hza : z ∈ (B.bundle.S.chart a).source := (B.bundle.S.chart a).map_target hyt
  have hmem : B.bundle.S.chart b z ∈ (B.bundle.S.chart b).target :=
    (B.bundle.S.chart b).map_source hzb
  have hchange : B.bundle.S.change a b y = B.bundle.S.chart b z := rfl
  have hev : (fun u => toRiem g p ((B.bundle.S.chart a).symm u)) =ᶠ[𝓝 y]
      (fun u => toRiem g p ((B.bundle.S.chart b).symm u)) ∘ B.bundle.S.change a b := by
    filter_upwards [(B.bundle.hasOpenOverlaps a b).mem_nhds hy] with u hu
    change toRiem g p ((B.bundle.S.chart a).symm u) =
      toRiem g p ((B.bundle.S.chart b).symm
        (B.bundle.S.chart b ((B.bundle.S.chart a).symm u)))
    exact congrArg (toRiem g p) ((B.bundle.S.chart b).left_inv hu.2).symm
  have hφd : DifferentiableAt ℝ (B.bundle.S.change a b) y :=
    ((B.bundle.smoothAtlas 1 a b).contDiffAt
      ((B.bundle.hasOpenOverlaps a b).mem_nhds hy)).differentiableAt (by simp)
  have hfb : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ)
      (fun u => toRiem g p ((B.bundle.S.chart b).symm u)) (B.bundle.S.change a b y) :=
    ((toRiem_chart_symm_contMDiffOn B b).contMDiffAt
      ((B.bundle.S.isOpen_target b).mem_nhds (hchange ▸ hmem))).mdifferentiableAt (by simp)
  let D : PlaneCoord →L[ℝ] ℂ := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ)
    (fun u => toRiem g p ((B.bundle.S.chart b).symm u)) (B.bundle.S.change a b y)
  set c : PlaneCoord := fderiv ℝ (B.bundle.S.change a b) y (planeDir 0) with hc
  have hchain : (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ)
      (fun u => toRiem g p ((B.bundle.S.chart a).symm u)) y (planeDir 0) : ℂ) = D c := by
    rw [hev.mfderiv_eq, mfderiv_comp y hfb hφd.mdifferentiableAt]
    simp only [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv]
    rfl
  set w : ℂ := D (planeDir 0) with hw
  have hholo : (D (planeDir 1) : ℂ) = Complex.I * w := by
    have := toRiem_chart_symm_holo B b (y := B.bundle.S.change a b y) (hchange ▸ hmem)
    exact this
  have hDc : D c = c 0 • w + c 1 • (Complex.I * w) := by
    conv_lhs => rw [plane_eq_sum c]
    rw [map_add, _root_.map_smul, _root_.map_smul, hholo]
  set x := toRiem g p z with hx
  obtain ⟨⟨l, hl⟩, _, hanti⟩ := hh x
  set Jv : I.V := show I.V from I.J.ac.endo (g.u p ((g.D.norm p).ν x)) (h x w) with hJv
  have hDx : (h x (D c) : I.V) = c 0 • (h x w : I.V) - c 1 • Jv := by
    have hl' : h x = ⇑l := by
      have := hl
      exact this
    have hanti' : (h x (Complex.I * w) : I.V) = -Jv := hanti w
    rw [hDc]
    rw [show (h x (c 0 • w + c 1 • (Complex.I * w)) : I.V) =
        c 0 • (h x w : I.V) + c 1 • (h x (Complex.I * w) : I.V) by
      rw [hl', map_add, _root_.map_smul, _root_.map_smul]]
    rw [hanti', smul_neg, ← sub_eq_add_neg]
  set ea := B.e a z with hea
  set eb := B.e b z with heb
  have hsa : formSec B h a y = ea.symm (h x (D c)) := by
    change ea.symm (h x (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ)
      (fun u => toRiem g p ((B.bundle.S.chart a).symm u)) y (planeDir 0))) = _
    rw [hchain]
  have hsb : formSec B h b (B.bundle.S.chart b z) = eb.symm (h x w) := by
    unfold formSec
    rw [(B.bundle.S.chart b).left_inv hzb]
    try rfl
  rw [hsb, hsa]
  set sa : Fin (Module.finrank ℝ I.V) → ℝ := ea.symm (h x (D c)) with hsa'
  set sb : Fin (Module.finrank ℝ I.V) → ℝ := eb.symm (h x w) with hsb'
  have hpt : ∀ x₁ x₂ : I.X, x₁ = x₂ → ∀ u : I.V,
      (show I.V from I.J.ac.endo x₁ u) = (show I.V from I.J.ac.endo x₂ u) := by
    rintro x₁ _ rfl u
    rfl
  set J' := B.bundle.J.J b (B.bundle.S.change a b y) with hJ'
  have hebsb : eb sb = h x w := eb.apply_symm_apply _
  have hJeb : (eb (J' *ᵥ sb) : I.V) = Jv := by
    have h1 := B.e_J b z hzb sb
    have h2 : (eb (J' *ᵥ sb) : I.V) =
        (show I.V from I.J.ac.endo (fibMap g p ((fibCurve g p).ν z)) (eb sb)) := h1
    rw [h2, hebsb]
    exact hpt _ _ (fibMap_eq_u_norm_nu g p z) _
  have hTa : eb (B.bundle.T.trans a b z *ᵥ sa) = ea sa := B.e_trans a b z hza hzb sa
  set M := c 0 • (1 : Matrix (Fin (Module.finrank ℝ I.V)) (Fin (Module.finrank ℝ I.V)) ℝ) -
    c 1 • J' with hM
  have hMsb : eb (M *ᵥ sb) = ea sa := by
    have h1 : M *ᵥ sb = c 0 • sb - c 1 • (J' *ᵥ sb) := by
      rw [hM, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.smul_mulVec_assoc,
        Matrix.one_mulVec]
    have h2 : ea sa = h x (D c) := ea.apply_symm_apply _
    rw [h1, map_sub, _root_.map_smul, _root_.map_smul, hebsb, h2]
    refine Eq.trans ?_ hDx.symm
    exact congrArg (fun q : I.V => c 0 • (h x w : I.V) - c 1 • q) hJeb
  have hTM : B.bundle.T.trans a b z *ᵥ sa = M *ᵥ sb := by
    apply eb.injective
    rw [hTa, hMsb]
  have hzero : M * B.bundle.F.trans a b z = B.bundle.T.trans a b z := B.bundle.zeroOne a b y hy
  have hJ2 : J' * J' = -1 := B.bundle.J.sq b _ (hchange ▸ hmem)
  set N := c 0 • (1 : Matrix (Fin (Module.finrank ℝ I.V)) (Fin (Module.finrank ℝ I.V)) ℝ) +
    c 1 • J' with hN
  have hNM : N * M = (c 0 ^ 2 + c 1 ^ 2) • (1 : Matrix (Fin (Module.finrank ℝ I.V))
      (Fin (Module.finrank ℝ I.V)) ℝ) := by
    rw [hN, hM, add_mul, mul_sub, mul_sub]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hJ2]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      smul_eq_mul]
    ring
  have hc0 : c ≠ 0 := by
    intro h0
    have h1 : (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ)
        (fun u => toRiem g p ((B.bundle.S.chart a).symm u)) y (planeDir 0) : ℂ) = 0 := by
      rw [hchain, h0, map_zero]
    have h2 := (toRiem_chart_symm_bijective B a (y₀ := y) hyt).1
    have h3 : (planeDir 0 : PlaneCoord) = 0 := by
      apply h2
      refine Eq.trans h1 ?_
      exact (map_zero (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ)
        (fun u => toRiem g p ((B.bundle.S.chart a).symm u)) y)).symm
    have h4 := congrArg (fun v : PlaneCoord => v 0) h3
    simp [planeDir] at h4
  have hsum : c 0 ^ 2 + c 1 ^ 2 ≠ 0 := by
    intro h0
    have h0' : c 0 = 0 := by
      have : c 0 ^ 2 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    have h1' : c 1 = 0 := by
      have : c 1 ^ 2 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    apply hc0
    rw [plane_eq_sum c, h0', h1', zero_smul, zero_smul, add_zero]
  -- `M` is invertible, and `M * F = T`
  have hkey : M *ᵥ sb = M *ᵥ (B.bundle.F.trans a b z *ᵥ sa) := by
    rw [Matrix.mulVec_mulVec, hzero, hTM]
  have h2 := congrArg (N *ᵥ ·) hkey
  simp only at h2
  rw [Matrix.mulVec_mulVec sb, Matrix.mulVec_mulVec (B.bundle.F.trans a b z *ᵥ sa), hNM] at h2
  simp only [Matrix.smul_mulVec_assoc, Matrix.one_mulVec] at h2
  exact smul_right_injective (Fin (Module.finrank ℝ I.V) → ℝ) hsum h2

/-- The section of a cut-off form vanishes near every node preimage. -/
lemma formSec_cut_zero_near (hg : g.Good) (hp : p ∈ g.D.Ω) (B : BundleData I g p)
    (h : g.Form p) (R : ℝ) (a : B.A) {y₀ : PlaneCoord} (hy₀ : y₀ ∈ (B.bundle.S.chart a).target)
    (hnode : ((g.D.norm p).ν (toRiem g p ((B.bundle.S.chart a).symm y₀))).val ∉ g.D.reg) :
    ∃ V, IsOpen V ∧ y₀ ∈ V ∧
      IsChartSobolevVec V (g.D.k - 1) 2 (formSec B (mulForm (cut R) h) a) := by
  letI := I.J.ac.manifold
  obtain ⟨j, hj, hq⟩ := ((hg.2.2.1.2 p hp).1 _).mp hnode
  obtain ⟨U, hU, hmemU, hU0⟩ := cut_zero_near hg hp hj R
  set ψ : PlaneCoord → g.D.C p :=
    fun u => (g.D.norm p).ν (toRiem g p ((B.bundle.S.chart a).symm u)) with hψ
  have hψc : ContinuousOn ψ (B.bundle.S.chart a).target :=
    (g.D.norm p).continuous.comp_continuousOn (toRiem_chart_symm_contMDiffOn B a).continuousOn
  set W := (B.bundle.S.chart a).target ∩ ψ ⁻¹' U with hW
  have hWo : IsOpen W := hψc.isOpen_inter_preimage (B.bundle.S.isOpen_target a) hU
  have hy₀W : y₀ ∈ W := by
    refine ⟨hy₀, ?_⟩
    change ψ y₀ ∈ U
    have : ψ y₀ = g.c.pair p j 0 := hq
    rw [this]
    exact hmemU
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hWo y₀ hy₀W
  refine ⟨ball y₀ (r / 2), isOpen_ball, mem_ball_self (by positivity), fun i => ?_⟩
  have hzero : IsChartSobolev (ball y₀ (r / 2)) (g.D.k - 1) 2 (fun _ => (0 : ℝ)) :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.isChartSobolev_of_contDiffOn
      isOpen_ball isOpen_univ
      ((isCompact_closedBall y₀ (r / 2)).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall)
      (subset_univ _) contDiffOn_const
  refine (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.chartCalculus.1 _ isOpen_ball _ _
    isSobolevExponent_two _ _ ?_ hzero).1
  refine (ae_restrict_mem measurableSet_ball).mono fun y hy => ?_
  have hyW : y ∈ W := hball (ball_subset_ball (by linarith) hy)
  have hcut : cut R (ψ y) = 0 := hU0 _ hyW.2
  have h0 : ∀ v : ℂ, (mulForm (cut R) h (toRiem g p ((B.bundle.S.chart a).symm y)) v : I.V) = 0 := by
    intro v
    change cut R (ψ y) • (h (toRiem g p ((B.bundle.S.chart a).symm y)) v : I.V) = 0
    rw [hcut, zero_smul]
  have h1 : formSec B (mulForm (cut R) h) a y = 0 := by
    unfold formSec
    refine Eq.trans (congrArg _ (h0 _)) ?_
    exact map_zero (B.e a ((B.bundle.S.chart a).symm y)).symm
  exact (congrFun h1 i).symm

/-- The coordinates of a form on a patch or on a side of a neck. -/
def patchForm (h : g.Form p) (P : Patch g) :
    PlaneCoord → (Fin 2 × Fin (Module.finrank ℝ I.V)) → ℝ :=
  fun y l => frame g p P y (h (lift g p P y) (g.deriv p (lift g p P) y (planeDir l.1))) l.2

lemma isSobolev_empty (k : ℕ) (q : ℝ≥0∞) (f : PlaneCoord → ℝ) : IsChartSobolev ∅ k q f := by
  have hnil : ∀ (l : List PlaneCoord) (f : PlaneCoord → ℝ),
      chartWeakDerivWord ∅ l f (fun _ => 0) := by
    intro l
    induction l with
    | nil =>
      intro f
      simp [chartWeakDerivWord, Filter.EventuallyEq]
    | cons v l ih =>
      intro f
      exact ⟨fun _ => 0, ih f, ⟨by simp [LocallyIntegrableOn], by simp [LocallyIntegrableOn],
        fun _ _ => by simp⟩⟩
  exact ⟨fun _ _ => 0, fun ab _ => ⟨hnil _ _, by simp [Memℒp]⟩⟩

lemma patchForm_sobolevLoc (hg : g.Good) (hp : p ∈ g.D.Ω) {h : g.Form p} {r : ℝ}
    (hT : g.TargetSq p h r) (P : Patch g) :
    IsChartSobolevLocVec (inner g p P) (g.D.k - 1) 2 (patchForm h P) := by
  have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hδ : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  have hpieces := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Basic.proved
    (Fin 2 × Fin (Module.finrank ℝ I.V)) (g.D.k - 1) (by omega)
  obtain ⟨_, ac, bn, hcore, hneck, _⟩ := hT
  cases P with
  | inl i =>
    obtain ⟨hcont2, J, hJ2, hnorm⟩ := hcore i
    have hd12 : disk 1 ⊆ disk 2 := Metric.ball_subset_ball (by norm_num)
    have hinner : InnerSq (g.D.k - 1) (g.coreForm p h i) 0 (ac i) :=
      ⟨rfl, hcont2.mono hd12, J,
        ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.hasCovJet_mono
          hd12 Metric.isOpen_ball.measurableSet hJ2, hnorm⟩
    exact hpieces.2.2.1 _ 0 (ac i) hinner
  | inr jb =>
    obtain ⟨j, side⟩ := jb
    have hnj := hneck j
    by_cases ha : p.1 j = 0
    · simp only [CylSq, ha, ↓reduceIte] at hnj
      obtain ⟨x₁, x₂, htrue, hfalse, _⟩ := hnj
      have hinner_eq : inner g p (.inr (j, side)) = PieceKind.bubbleEnd.region.strip := by
        ext y
        simp [AtlasFamilyFibresPieces.inner, ha, PieceKind.region, CylinderRegion.strip]
      rw [hinner_eq]
      have hop : OpenPiece false (g.D.k - 1) g.D.δ .bubbleEnd (g.neckForm p h j side) 0
          (if side then x₁ else x₂) := by
        cases side
        · exact ⟨hfalse.1.mono fun y hy => ⟨le_of_lt hy, Or.inl rfl⟩, hfalse.2.1, by simp,
            hfalse.2.2.2⟩
        · exact ⟨htrue.1.mono fun y hy => ⟨le_of_lt hy, Or.inl rfl⟩, htrue.2.1, by simp,
            htrue.2.2.2⟩
      exact hpieces.2.2.2.1 false g.D.δ hδ .bubbleEnd (Or.inl rfl) _ _ _ hop
    · by_cases hside : side = true
      · subst hside
        simp only [CylSq, ha, ↓reduceIte] at hnj
        obtain ⟨c, hpc⟩ := hnj
        have hlen : 0 < length (p.1 j) := by
          have := ((hg.2.2.1.2 p hp).2.2 j).1 ha
          linarith
        have hinner_eq : inner g p (.inr (j, true)) =
            (PieceKind.bubbleNeck (length (p.1 j))).region.strip := by
          ext y
          simp [AtlasFamilyFibresPieces.inner, ha, PieceKind.region, CylinderRegion.strip]
        rw [hinner_eq]
        have hop : OpenPiece false (g.D.k - 1) g.D.δ (.bubbleNeck (length (p.1 j)))
            (g.neckForm p h j true) c (bn j) :=
          ⟨hpc.1.mono fun y hy => ⟨le_of_lt hy.1, Or.inr (le_of_lt hy.2)⟩, hpc.2.1, hpc.2.2.1,
            hpc.2.2.2⟩
        exact hpieces.2.2.2.1 false g.D.δ hδ (.bubbleNeck _) (Or.inr ⟨_, hlen, rfl⟩) _ _ _ hop
      · have hempty : inner g p (.inr (j, side)) = ∅ := by
          ext y
          simp [AtlasFamilyFibresPieces.inner, ha, hside]
        rw [hempty]
        intro i V _ hrc
        have hVempty : V = ∅ := Set.subset_empty_iff.mp (subset_closure.trans hrc.2)
        rw [hVempty]
        exact isSobolev_empty _ _ _

set_option maxHeartbeats 2000000 in
/-- Local Sobolev regularity of the section away from the node preimages. -/
lemma formSec_regular (hg : g.Good) (hp : p ∈ g.D.Ω) (B : BundleData I g p) {h : g.Form p}
    {r : ℝ} (hT : g.TargetSq p h r) (a : B.A) {y₀ : PlaneCoord}
    (hy₀ : y₀ ∈ (B.bundle.S.chart a).target)
    (hreg : ((g.D.norm p).ν (toRiem g p ((B.bundle.S.chart a).symm y₀))).val ∈ g.D.reg) :
    ∃ V, IsOpen V ∧ y₀ ∈ V ∧ IsChartSobolevVec V (g.D.k - 1) 2 (formSec B h a) := by
  letI := I.J.ac.manifold
  obtain ⟨P, w₀, hw₀_in, hlift_eq⟩ := covers hg hp _ hreg
  have hP_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (lift g p P) (inner g p P) := by
    cases P with
    | inl i =>
      exact ((hg.2.1.2 p hp).2.2.2.1 i).1.mono (Metric.ball_subset_ball (by norm_num))
    | inr jb =>
      exact (((hg.2.2.1.2 p hp).2.2 jb.1).2.2.2 jb.2).1.mono (inner_subset_wide g p jb.1 jb.2)
  have hP_bij : Function.Bijective
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (lift g p P) w₀) := by
    cases P with
    | inl i =>
      exact (((hg.2.1.2 p hp).2.2.2.1 i).2 w₀
        (Metric.ball_subset_ball (by norm_num) hw₀_in)).2
    | inr jb =>
      exact ((((hg.2.2.1.2 p hp).2.2 jb.1).2.2.2 jb.2).2 w₀
        (inner_subset_wide g p jb.1 jb.2 hw₀_in)).2.2.1
  obtain ⟨W, Vp, Φ, Ψ, hy₀W, hW_tgt, hVp_in, hΦy₀, hT', hlift, hderiv⟩ :=
    build_transition (g := g) (p := p) (B.bundle.S.isOpen_target a) hy₀
      (toRiem_chart_symm_contMDiffOn B a) (toRiem_chart_symm_bijective B a hy₀)
      (inner_isOpen g p P) hw₀_in hP_sm hP_bij hlift_eq.symm
  have hw₀_dom : InDom g p P w₀ := by
    cases P with
    | inl i => exact Metric.ball_subset_ball (by norm_num) hw₀_in
    | inr jb => exact inner_subset_valid g p jb.1 jb.2 hw₀_in
  obtain ⟨U_fr, hUfr_open, hw₀_fr, hfr_sm⟩ := patch_bundle_smooth hg hp P hw₀_dom
  set x₀ : I.X := fibMap g p ((fibCurve g p).ν ((B.bundle.S.chart a).symm y₀)) with hx₀
  have hu_cont : ContinuousOn
      (fun y => fibMap g p ((fibCurve g p).ν ((B.bundle.S.chart a).symm y)))
      (B.bundle.S.chart a).target :=
    (B.smooth_u.comp_contMDiffOn (chart_symm_contMDiffOn B a)).continuousOn
  set Ω := (W ∩ Φ ⁻¹' U_fr) ∩
    (fun y => fibMap g p ((fibCurve g p).ν ((B.bundle.S.chart a).symm y))) ⁻¹'
      (chartAt I.V x₀).source with hΩ
  have hΦcont : ContinuousOn Φ W := hT'.2.2.2.2.2.2.1.continuousOn
  have hΩ_open : IsOpen Ω := by
    have h1 : IsOpen (W ∩ Φ ⁻¹' U_fr) := hΦcont.isOpen_inter_preimage hT'.1 hUfr_open
    exact (hu_cont.mono (inter_subset_left.trans hW_tgt)).isOpen_inter_preimage h1
      (chartAt I.V x₀).open_source
  have hΩ_W : Ω ⊆ W := inter_subset_left.trans inter_subset_left
  have hy₀Ω : y₀ ∈ Ω := by
    refine ⟨⟨hy₀W, ?_⟩, ?_⟩
    · change Φ y₀ ∈ U_fr
      rw [hΦy₀]
      exact hw₀_fr
    · exact mem_chart_source I.V x₀
  set F : PlaneCoord → (Fin (Module.finrank ℝ I.V) → ℝ) → I.V :=
    fun y v => (frame g p P (Φ y)).symm v with hF
  have hF_sm : ∀ v : Fin (Module.finrank ℝ I.V) → ℝ, ContMDiffOn 𝓘(ℝ, PlaneCoord)
      𝓘(ℝ, I.V).tangent ∞ (fun y => (⟨fibMap g p ((fibCurve g p).ν
        ((B.bundle.S.chart a).symm y)), F y v⟩ : I.TX)) Ω := by
    intro v
    have hpair := ((hT'.2.2.2.2.2.2.1.mono hΩ_W).prod
      (contDiffOn_const (c := v))).contMDiffOn
    refine (hfr_sm.comp hpair fun y hy => ⟨hy.1.2, mem_univ _⟩).congr fun y hy => ?_
    change (⟨fibMap g p ((fibCurve g p).ν ((B.bundle.S.chart a).symm y)),
        (frame g p P (Φ y)).symm v⟩ : I.TX) =
      (⟨g.u p ((g.D.norm p).ν (lift g p P (Φ y))), (frame g p P (Φ y)).symm v⟩ : I.TX)
    rw [fibMap_eq_u_norm_nu, hlift y (hΩ_W hy)]
  obtain ⟨hM_cd, hM_mul⟩ := smooth_frame_transition B B.e_smooth a hΩ_open
    (hΩ_W.trans hW_tgt) x₀ (fun _ hy => hy.2) F
    (fun y _ => (frame g p P (Φ y)).symm.isLinear) hF_sm
  set M : PlaneCoord → Matrix (Fin (Module.finrank ℝ I.V)) (Fin (Module.finrank ℝ I.V)) ℝ :=
    fun y i j => (B.e a ((B.bundle.S.chart a).symm y)).symm (F y (Pi.single j 1)) i with hM
  obtain ⟨r', hr', hball⟩ := Metric.isOpen_iff.mp hΩ_open y₀ hy₀Ω
  set V := ball y₀ (r' / 2) with hV
  have hV_open : IsOpen V := isOpen_ball
  have hV_rc : IsChartRelCompact V Ω :=
    ⟨(isCompact_closedBall y₀ (r' / 2)).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans
        ((closedBall_subset_ball (by linarith)).trans hball)⟩
  have hΦ_maps : MapsTo Φ Ω (inner g p P) := fun y hy => hVp_in (hT'.2.2.1 (hΩ_W hy))
  have hΦ_img : Φ '' Ω = Vp ∩ Ψ ⁻¹' Ω := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨hT'.2.2.1 (hΩ_W hy), ?_⟩
      change Ψ (Φ y) ∈ Ω
      rw [hT'.2.2.2.2.1 (hΩ_W hy)]
      exact hy
    · rintro ⟨hz, hzΩ⟩
      exact ⟨Ψ z, hzΩ, hT'.2.2.2.2.2.1 hz⟩
  have hΨcont : ContinuousOn Ψ Vp := hT'.2.2.2.2.2.2.2.continuousOn
  have hΦ_inv : ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.HasSmoothChartInverse Ω Φ :=
    ⟨by rw [hΦ_img]; exact hΨcont.isOpen_inter_preimage hT'.2.1 hΩ_open,
     Ψ, fun n => (hT'.2.2.2.2.2.2.2.mono (by rw [hΦ_img]; exact inter_subset_left)).of_le
       (WithTop.coe_le_coe.mpr le_top),
     fun y hy => hT'.2.2.2.2.1 (hΩ_W hy)⟩
  obtain ⟨_, _, V', hV'_open, hV'_rc, _, hpull⟩ :=
    ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.chartCalculus.2.1
      (Fin 2 × Fin (Module.finrank ℝ I.V)) Ω (inner g p P) hΩ_open (inner_isOpen g p P) Φ
      (fun n => (hT'.2.2.2.2.2.2.1.mono hΩ_W).of_le (WithTop.coe_le_coe.mpr le_top))
      hΦ_maps hΦ_inv (g.D.k - 1) 2 isSobolevExponent_two V hV_open hV_rc
  have hpull_sob := (hpull (patchForm h P)
    (fun i => patchForm_sobolevLoc hg hp hT P i V' hV'_open hV'_rc)).1
  set N : PlaneCoord → Matrix (Fin 2 × Fin (Module.finrank ℝ I.V))
      (Fin 2 × Fin (Module.finrank ℝ I.V)) ℝ :=
    fun y => Matrix.of fun i j =>
      if i.1 = 0 then (fderiv ℝ Φ y (planeDir 0)) j.1 * M y i.2 j.2 else 0 with hN
  have hdΦ : ∀ n : ℕ, ContDiffOn ℝ n (fun y => fderiv ℝ Φ y (planeDir 0)) Ω := by
    intro n
    have h1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ Φ y) Ω :=
      (hT'.2.2.2.2.2.2.1.mono hΩ_W).fderiv_of_isOpen hΩ_open
        (m := ∞) (by exact_mod_cast le_rfl)
    exact (h1.clm_apply contDiffOn_const).of_le (WithTop.coe_le_coe.mpr le_top)
  have hN_sm : ∀ n : ℕ, ContDiffOn ℝ n (fun y i j => N y i j) Ω := by
    intro n
    refine contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ?_
    by_cases hi : i.1 = 0
    · have h1 : ContDiffOn ℝ n (fun y => (fderiv ℝ Φ y (planeDir 0)) j.1) Ω :=
        ((EuclideanSpace.proj (𝕜 := ℝ) j.1).contDiff.comp_contDiffOn (hdΦ n))
      have h2 : ContDiffOn ℝ n (fun y => M y i.2 j.2) Ω := by
        have h3 : ContDiffOn ℝ ∞ (fun y => M y i.2 j.2) Ω :=
          contDiffOn_pi.mp (contDiffOn_pi.mp hM_cd i.2) j.2
        exact h3.of_le (WithTop.coe_le_coe.mpr le_top)
      refine (h1.mul h2).congr fun y _ => ?_
      simp [hN, Matrix.of_apply, hi]
    · refine (contDiffOn_const (c := (0 : ℝ))).congr fun y _ => ?_
      simp [hN, Matrix.of_apply, hi]
  obtain ⟨_, _, hmul⟩ := ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.chartCalculus.2.2.1
    (Fin 2 × Fin (Module.finrank ℝ I.V)) Ω hΩ_open N hN_sm (g.D.k - 1) 2
    isSobolevExponent_two V hV_open hV_rc
  have hprod := (hmul _ hpull_sob).1
  refine ⟨V, hV_open, mem_ball_self (by positivity), fun i => ?_⟩
  refine (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.chartCalculus.1 V hV_open _ _
    isSobolevExponent_two _ _ ?_ (hprod (0, i))).1
  refine (ae_restrict_mem hV_open.measurableSet).mono fun y hy => ?_
  have hyΩ : y ∈ Ω := hball (ball_subset_ball (by linarith) hy)
  have hyW : y ∈ W := hΩ_W hyΩ
  set z := (B.bundle.S.chart a).symm y with hz
  set x := toRiem g p z with hx
  have hxl : x = lift g p P (Φ y) := hlift y hyW
  set c : PlaneCoord := fderiv ℝ Φ y (planeDir 0) with hc
  set D : PlaneCoord →L[ℝ] ℂ := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (lift g p P) (Φ y) with hD
  have hchain : (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ)
      (fun u => toRiem g p ((B.bundle.S.chart a).symm u)) y (planeDir 0) : ℂ) = D c :=
    hderiv y hyW (planeDir 0)
  obtain ⟨⟨l, hl⟩, _, _⟩ := hT.1 x
  have hl' : h x = ⇑l := hl
  have hDc : D c = c 0 • D (planeDir 0) + c 1 • D (planeDir 1) := by
    conv_lhs => rw [plane_eq_sum c]
    rw [map_add, _root_.map_smul, _root_.map_smul]
  have hDx : (h x (D c) : I.V) =
      c 0 • (h x (D (planeDir 0)) : I.V) + c 1 • (h x (D (planeDir 1)) : I.V) := by
    rw [hDc, hl', map_add, _root_.map_smul, _root_.map_smul]
  have hdl : ∀ d : Fin 2, (h x (D (planeDir d)) : I.V) =
      F y (fun k => patchForm h P (Φ y) (d, k)) := by
    intro d
    have h1 : (fun k => patchForm h P (Φ y) (d, k)) =
        frame g p P (Φ y) (h x (D (planeDir d))) := by
      rw [hxl]
      rfl
    rw [h1]
    exact ((frame g p P (Φ y)).symm_apply_apply _).symm
  have hMv : ∀ v : Fin (Module.finrank ℝ I.V) → ℝ,
      M y *ᵥ v = (B.e a z).symm (F y v) := fun v => hM_mul y hyΩ v
  have hsec : formSec B h a y =
      c 0 • (M y *ᵥ fun k => patchForm h P (Φ y) (0, k)) +
        c 1 • (M y *ᵥ fun k => patchForm h P (Φ y) (1, k)) := by
    have h1 : formSec B h a y = (B.e a z).symm (h x (D c)) := by
      unfold formSec
      dsimp only
      rw [hchain]
      try rfl
    have h2 : (B.e a z).symm (h x (D c)) =
        c 0 • (B.e a z).symm (h x (D (planeDir 0))) +
          c 1 • (B.e a z).symm (h x (D (planeDir 1))) := by
      refine Eq.trans (congrArg (fun q : I.V => (B.e a z).symm q) hDx) ?_
      exact (map_add (B.e a z).symm _ _).trans
        (congrArg₂ (· + ·) (_root_.map_smul (B.e a z).symm _ _)
          (_root_.map_smul (B.e a z).symm _ _))
    rw [h1, h2, hdl 0, hdl 1, hMv, hMv]
  have hcomp : (N y *ᵥ patchForm h P (Φ y)) (0, i) = formSec B h a y i := by
    rw [hsec]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hN,
      Matrix.of_apply, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← hc]
    congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring
  exact hcomp

/-- The section of a cut-off form is a Sobolev section of the bundle. -/
theorem formSec_mem (hg : g.Good) (hp : p ∈ g.D.Ω) (B : BundleData I g p) {h : g.Form p}
    {r : ℝ} (R : ℝ) (hT : g.TargetSq p (mulForm (cut R) h) r) :
    formSec B (mulForm (cut R) h) ∈
      sobolevSections B.bundle.S B.bundle.F (g.D.k - 1) 2 := by
  refine ⟨fun a b => ?_, fun a i => ?_⟩
  · exact (ae_restrict_mem ((B.bundle.hasOpenOverlaps a b).measurableSet)).mono fun y hy =>
      formSec_trans B hT.1 a b hy
  · refine ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models.isChartSobolev_of_compact_local
      (B.bundle.S.isOpen_core a) (B.bundle.S.relCompact_core a).1 fun y₀ hy₀ => ?_
    have hy₀t : y₀ ∈ (B.bundle.S.chart a).target := (B.bundle.S.relCompact_core a).2 hy₀
    by_cases hreg : ((g.D.norm p).ν (toRiem g p ((B.bundle.S.chart a).symm y₀))).val ∈ g.D.reg
    · obtain ⟨V, hV, hmem, hs⟩ := formSec_regular hg hp B hT a hy₀t hreg
      exact ⟨V, hV, hmem, hs i⟩
    · obtain ⟨V, hV, hmem, hs⟩ := formSec_cut_zero_near hg hp B h R a hy₀t hreg
      exact ⟨V, hV, hmem, hs i⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Dense
