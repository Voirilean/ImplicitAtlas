import ImplicitAtlas.Specs.Full.GW.AtlasFamilyTwoPaths
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.Basic

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open Set Topology Filter MeasureTheory AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Forward
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
variable {I : Context} {g : G I}

/-- The constant from embedding coincides with the prescribed node value. -/
theorem end_constant_unique {ι : Type} [Fintype ι] {f : PlaneCoord → ι → ℝ} {c c' : ι → ℝ}
    (hc : PieceKind.bubbleEnd.IsConstant f c)
    (hc' : PieceKind.bubbleEnd.IsConstant f c') : c = c' := by
  by_contra h
  have hd := dist_pos.mpr h
  obtain ⟨R, hR⟩ := hc (dist c c' / 2) (by linarith)
  obtain ⟨T, hT⟩ := hc' (dist c c' / 2) (by linarith)
  let y := plane (max 1 (max R T)) 0
  have hy : 0 < y 1 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h₁ := hR y hy ((le_max_left _ _).trans (le_max_right _ _))
  have h₂ := hT y hy ((le_max_right _ _).trans (le_max_right _ _))
  rw [← dist_eq_norm, dist_comm] at h₁
  rw [← dist_eq_norm] at h₂
  linarith [dist_triangle c (f y) c']

/-- Formula in the node frame for the whole (single) neck. -/
def MatrixFormula (g : G I) (p : g.D.P) (j : Fin g.D.N)
    (f : PlaneCoord → I.R) (u : Bool → PlaneCoord → I.R) (v : I.R) : Prop :=
  ∀ y, valid (p.1 j) (y 1) → ∀ r,
    f y r = (∑ l, coeffSide g p false j true y r l * u true y l) +
      (∑ l, coeffSide g p false j false (seam (p.1 j) y) r l *
        u false (seam (p.1 j) y) l) + nodeCutoff g false (p.1 j) (y 1) * v r

private theorem linearMap_apply_eq_sum_single {n : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (v : Fin n → ℝ) (r : Fin n) :
    L v r = ∑ col : Fin n, L (Pi.single col 1) r * v col := by
  have hv : v = ∑ col : Fin n, v col • (Pi.single col (1 : ℝ) : Fin n → ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [Finset.sum_apply, _root_.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- On the middle circle the two cutoffs are one and both transports cancel. -/
theorem middle_formula (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (j : Fin g.D.N)
    (ha : p.1 j ≠ 0) {f : PlaneCoord → I.R} {u : Bool → PlaneCoord → I.R} {v : I.R}
    (hf : MatrixFormula g p j f u v) (t : ℝ) :
    let y : PlaneCoord := !₂[t, 3 * length (p.1 j)]
    f y = u true y + u false (seam (p.1 j) y) - v := by
  set a := p.1 j
  set S' := length a
  have hS : 4 < S' := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  let y : PlaneCoord := !₂[t, 3 * S']
  have hy_val : valid a (y 1) := ⟨by simp [y]; linarith, Or.inr (by simp [y]; linarith)⟩
  let A_L := coeffSide g p false j true
  let A_R := fun z => coeffSide g p false j false (seam a z)
  let f₁ := u true
  let f₂ := u false
  have hup_node : g.u p (g.c.endPt p j true y) = g.node j := by
    have hup := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 true y hy_val
    have hflat0 : g.flat p j true (y 1, y 0) = 0 := by
      unfold G.flat; simp only [show p.1 j ≠ 0 from ha, ↓reduceIte]
      exact pregluedBubbleMap_eq_center (q := (y 1, y 0)) (by simp [y]; linarith) (by simp [y]; linarith)
    rw [hup.1, hflat0, (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).2.1]
  have htr_id : ∀ (b : Bool) (z : PlaneCoord), 0 < z 1 →
      g.u p (g.c.endPt p j b z) = g.node j →
      transportSide g p j b z = LinearMap.id := by
    intro b z hz_pos huz
    have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hu0 := ((hg.2.2.2.2.1.2.2 0 hp0).2.2.2 j).2 b z ⟨hz_pos.le, Or.inl rfl⟩
    have hflat0 : g.flat 0 j b (z 1, z 0) = g.old j b (z 1, z 0) :=
      flat_eq_old_left (p := 0) (Or.inl rfl)
    have hsrc0 : (⟨g.node j, g.old j b (z 1, z 0)⟩ : I.TX) ∈ g.tube.source := by
      simpa [hflat0] using hu0.2.1
    have htgt0 : (g.node j, g.u 0 (g.c.endPt 0 j b z)) ∈ g.tube.target := by
      have := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, g.old j b (z 1, z 0)⟩ hsrc0).1
      simpa [hu0.1, hflat0] using this
    have hpt_self : ∀ x v, g.tube.pt x x v = v := fun x v => (hg.2.2.2.1.2.2.2.2.2.1 x).2.2.2 v
    have hpt_inv : ∀ v, g.tube.pt (g.u 0 (g.c.endPt 0 j b z)) (g.node j)
        (g.tube.pt (g.node j) (g.u 0 (g.c.endPt 0 j b z)) v) = v :=
      fun v => ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt0).2.2.2 v).1
    unfold transportSide
    rw [if_neg (not_le.mpr hz_pos), huz]
    ext v r
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply,
      hpt_self, hpt_inv, LinearEquiv.apply_symm_apply]
  have hy1_eq : y 1 = 3 * S' := by simp [y]
  have hseam1_eq : seam a y 1 = 3 * S' := by simp [seam, plane, y]; ring
  have htrL : transportSide g p j true y = LinearMap.id :=
    htr_id true y (by rw [hy1_eq]; linarith) hup_node
  have htrR : transportSide g p j false (seam a y) = LinearMap.id := by
    refine htr_id false (seam a y) (by rw [hseam1_eq]; linarith) ?_
    have hseam_pt := endPt_seam hg hp j ha true (valid_mem_wide hy_val)
    simp only [Bool.not_true] at hseam_pt
    rw [← hseam_pt]
    exact hup_node
  have hsumL : ∀ r, (∑ col, A_L y r col * f₁ y col) = leftCutoff g false a (3 * S') * f₁ y r := by
    intro r
    simp only [A_L, coeffSide, hy1_eq, mul_assoc, ← Finset.mul_sum]
    rw [← linearMap_apply_eq_sum_single (transportSide g p j true y), htrL, LinearMap.id_apply]
  have hsumR : ∀ r, (∑ col, A_R y r col * f₂ (seam a y) col) =
      leftCutoff g false a (3 * S') * f₂ (seam a y) r := by
    intro r
    simp only [A_R, coeffSide, hseam1_eq, mul_assoc, ← Finset.mul_sum]
    rw [← linearMap_apply_eq_sum_single (transportSide g p j false (seam a y)), htrR, LinearMap.id_apply]
  have hφ : leftCutoff g false a (3 * S') = 1 := by
    unfold leftCutoff
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact g.blend.one_of_one_le _ (by linarith)
  have hψ : nodeCutoff g false a (3 * S') = -1 := by
    unfold nodeCutoff
    rw [show 6 * S' - 3 * S' = 3 * S' by ring, hφ]
    ring
  change f y = f₁ y + f₂ (seam a y) - v
  ext r
  rw [hf y hy_val, hsumL, hsumR, hy1_eq, hφ, hψ]
  simp only [Pi.add_apply, Pi.sub_apply, f₁, f₂]
  ring

/-- The displacement, not merely the size, of the moving average has
exactly the exponential rate needed for the zero-order weighted integral. -/
theorem mean_bound (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (j : Fin g.D.N)
    (ha : p.1 j ≠ 0) {f : PlaneCoord → I.R} {u : Bool → PlaneCoord → I.R} {v c : I.R}
    (hf : MatrixFormula g p j f u v) (hc : (PieceKind.bubbleNeck (length (p.1 j))).IsConstant f c)
    {B : ℝ} (hu : ∀ b (y : PlaneCoord), 0 ≤ y 1 →
      ‖u b y - v‖ ≤ B * Real.exp (-g.D.δ * y 1)) :
    ‖c - v‖ ≤ 2 * B * Real.exp (-g.D.δ * (3 * length (p.1 j))) := by
  set a := p.1 j
  set S := length a
  let h : ℝ → I.R := fun t => f !₂[t, 3 * S]
  have hi : IntegrableOn h (Set.Ioc 0 1) volume := hc.2.1
  have hv : IntegrableOn (fun _ : ℝ => v) (Set.Ioc 0 1) volume :=
    integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
  have heq : c - v = ∫ t in Set.Ioc (0 : ℝ) 1, (h t - v) := by
    rw [integral_sub hi hv, setIntegral_const, Real.volume_Ioc]
    norm_num
    rw [hc.2.2]
  rw [heq]
  let L := 2 * B * Real.exp (-g.D.δ * (3 * S))
  calc
    _ ≤ ∫ t in Set.Ioc (0 : ℝ) 1, ‖h t - v‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, L := by
      refine setIntegral_mono_on (hi.sub hv).norm
        (integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)) measurableSet_Ioc fun t _ => ?_
      let y : PlaneCoord := !₂[t, 3 * S]
      have hS : 4 < S := ((hg.2.2.1.2 p hp).2.2 j).1 ha
      have hy : y 1 = 3 * S := by simp [y]
      have hz : seam a y 1 = 3 * S := by rw [seam_apply_one, hy]; ring
      have hl := hu true y (by rw [hy]; linarith)
      have hr := hu false (seam a y) (by rw [hz]; linarith)
      rw [hy] at hl
      rw [hz] at hr
      have hs : h t - v = (u true y - v) + (u false (seam a y) - v) := by
        change f y - v = _
        have hm : f y = u true y + u false (seam a y) - v := middle_formula hg hp j ha hf t
        rw [hm]
        abel
      rw [hs]
      exact (norm_add_le _ _).trans ((add_le_add hl hr).trans (by unfold L; linarith))
    _ = _ := by rw [setIntegral_const, smul_eq_mul, Real.volume_Ioc]; norm_num [L]


/-- The Euclidean comparison uses only these fixed-order bounds on the
multipliers. The sum of the constant-mode matrices must approach the
identity in the node frame. -/
def CoeffControl (g : G I) (p : g.D.P) (j : Fin g.D.N) (M : ℝ) : Prop :=
  let a := p.1 j
  let C := (PieceKind.bubbleNeck (length a)).region
  ∀ r l (d : List (Fin 2)), d.length ≤ g.D.k →
    let A := fun y => coeffSide g p false j true y r l
    let B := fun y => coeffSide g p false j false (seam a y) r l
    let D := fun y => A y + B y +
      (nodeCutoff g false a (y 1) - 1) * (Pi.single l (1 : ℝ) : I.R) r
    ∀ y ∈ C.strip, 0 ≤ y 0 → y 0 < 1 →
      |dirDerivWord d A y| ≤ M ∧ |dirDerivWord d B y| ≤ M ∧
      |dirDerivWord d D y| ≤ M * Real.exp (-C.distance y)

def UniformCoefficients : Prop :=
  ∀ (I : Context) (g : G I), g.Good →
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ p in 𝓝 (0 : g.D.P),
      ∀ j, p.1 j ≠ 0 → CoeffControl g p j M

/-- Weighted two-end estimate, with the exponentially close constant
given explicitly. There is no operator or family of Sobolev spaces here. -/
def WeightedGlue : Prop :=
  ∀ (I : Context) (g : G I), g.Good → ∀ M : ℝ, 0 < M →
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ g.D.Ω, ∀ j, p.1 j ≠ 0 → CoeffControl g p j M →
      ∀ (f : PlaneCoord → I.R) (u : Bool → PlaneCoord → I.R) (v c : I.R) (s t r E : ℝ),
        MatrixFormula g p j f u v →
        IsPeriodicIn PieceKind.bubbleEnd.region (u false) →
        HasPieceNormSq PieceKind.bubbleEnd.region 0 g.D.k g.D.δ v (u true) s →
        HasPieceNormSq PieceKind.bubbleEnd.region 0 g.D.k g.D.δ v (u false) t →
        HasPieceNormSq (PieceKind.bubbleNeck (length (p.1 j))).region 0 g.D.k g.D.δ c f r →
        0 ≤ E → ‖c - v‖ ≤ E * Real.exp (-g.D.δ * (3 * length (p.1 j))) →
        r ≤ C * (s + t + E ^ 2)

variable {w : W g}

/-- Read the already chosen fibres without postulating any further geometric data. -/
def fibres (w : W g) (hw : w.Good) : FiberSpaces g where
  X p := (w.f p).X
  H p := (w.f p).H
  normX p := (w.f p).normX
  spaceX p := (w.f p).spaceX
  completeX := hw.1
  normH p := (w.f p).normH
  spaceH p := (w.f p).spaceH
  completeH p := (w.f p).completeH
  fld := w.fld
  coeff := w.coeff
  form := w.form

theorem forward_matrix (hg : g.Good) (hw : w.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {ξ : (w.f 0).X} {ζ : (w.f p).X} (h : w.Insert p false ξ ζ)
    (j : Fin g.D.N) (ha : p.1 j ≠ 0) :
    MatrixFormula g p j (g.neckField p (w.fld p ζ) j true)
      (g.neckField 0 (w.fld 0 ξ) j) (g.nodeFrame j (w.fld 0 ξ (g.c.pair 0 j 0))) := by
  intro y hy r
  have he : w.fld p ζ (g.c.endPt p j true y) =
      insertedField (fibres w hw) p false ξ (g.c.endPt p j true y) := by
    rw [insertedField_endPt hg (fibres w hw) hp false ξ j true hy]
    exact (h.2.2 j).2 true y hy
  have he' : g.neckField p (w.fld p ζ) j true y =
      g.neckField p (insertedField (fibres w hw) p false ξ) j true y := by
    unfold G.neckField
    rw [he]
  rw [he']
  exact neckField_insertedField_eq_matrix hg (fibres w hw) hp false ξ j ha hy r

theorem retained_eq (hg : g.Good) (hw : w.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {ξ : (w.f 0).X} {ζ : (w.f p).X} (h : w.Insert p false ξ ζ)
    (j : Fin g.D.N) (ha : p.1 j = 0) (b : Bool) (y : PlaneCoord) (hy : y ∈ wide 0) :
    g.neckField 0 (w.fld 0 ξ) j b y = g.neckField p (w.fld p ζ) j b y := by
  have he : insertedField (fibres w hw) p false ξ (g.c.endPt p j b y) =
      w.fld p ζ (g.c.endPt p j b y) := by
    by_cases hneg : y 1 < 0
    · obtain ⟨i, z, hz, hpt, _⟩ := endPt_mem_disks_left hg hp j b hy.1 hneg
      have hz' : z ∈ disk 2 := by simp only [disk, Metric.mem_ball] at hz ⊢; linarith
      rw [← hpt, insertedField_pos hg (fibres w hw) hp false ξ i hz']
      exact (g.frame i z).injective (h.2.1 i z hz').symm
    · have hv : valid (p.1 j) (y 1) := ⟨le_of_not_gt hneg, Or.inl ha⟩
      rw [insertedField_endPt hg (fibres w hw) hp false ξ j b hv]
      exact ((h.2.2 j).2 b y hv).symm
  have ht := neckField_eq_zero_of_param_zero hg (fibres w hw) hp false ξ j ha b
    (y := y) (by rwa [ha])
  unfold G.neckField at ht ⊢
  rw [he] at ht
  exact ht.symm

/-- Reduction of the original operator statement to two uniform estimates.
All uses of the embedding are on the central fibre. -/
theorem reduce (hgeom : UniformCoefficients) (hglue : WeightedGlue) :
    AtlasFamilyTwoPaths.ForwardBound := by
  intro I g w σ hg hw _
  obtain ⟨M,hM,hMp⟩ := hgeom I g hg
  obtain ⟨C,hC,hCp⟩ := hglue I g hg M hM
  obtain ⟨B, _,hB,_,hb⟩ := hw.2.2.2.2.1
  have hbase := hb.self_of_nhds
  have hgood := hw.2.2.2.2.2
  have h0 := hgood.self_of_nhds.1
  have hΩ : ∀ᶠ p in 𝓝 (0 : g.D.P), p ∈ g.D.Ω :=
    hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1.mem_nhds hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let K := 1 + C * (1 + (2 * B)^2)
  have hK : 0 < K := by unfold K; positivity
  let L := 1 + (Fintype.card (Fin g.D.N) : ℝ) * K
  have hL : 0 < L := by unfold L; positivity
  refine ⟨Real.sqrt L, Real.sqrt_pos.mpr hL, ?_⟩
  filter_upwards [hΩ, hgood, hMp] with p hp hgoodp hm
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro ξ
  let ζ := w.forward p ξ
  have h : w.Insert p false ξ ζ := hgoodp.2.2.2.1 ξ
  obtain ⟨_, a₀, b₀, ha₀, hb₀, hn₀⟩ := h0.2.2.1 ξ
  obtain ⟨_, a, b, ha, hb', hn⟩ := hgoodp.1.2.2.1 ζ
  have hae : a = a₀ := funext fun i =>
    compactSq_unique (compactSq_congr (h.2.1 i) (ha i)) (ha₀ i)
  have hbnn : ∀ j, 0 ≤ b₀ j := fun j => cylSq_zero_nonneg (hb₀ j)
  have hcore : ‖w.coeff 0 ξ‖ ^ 2 + ∑ i, a₀ i ≤ ‖ξ‖ ^ 2 := by
    rw [hn₀]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hbnn j)
  have hbj : ∀ j, b j ≤ K * ‖ξ‖ ^ 2 := by
    intro j
    have hbj₀ : b₀ j ≤ ‖ξ‖ ^ 2 := by
      have ha_nn : 0 ≤ ∑ i, a₀ i := Finset.sum_nonneg fun i _ => compactSq_nonneg (ha₀ i)
      have hh : b₀ j ≤ ∑ l, b₀ l :=
        Finset.single_le_sum (fun l _ => hbnn l) (Finset.mem_univ j)
      linarith [sq_nonneg ‖w.coeff 0 ξ‖]
    have hcy := hb' j
    by_cases hzero : p.1 j = 0
    · rw [hzero] at hcy
      have he : b₀ j = b j := cylSq_unique
        (cylSq_zero_congr (retained_eq hg hw hp h j hzero)
          (congrArg (g.nodeFrame j) ((h.2.2 j).1 hzero).symm) (hb₀ j)) hcy
      rw [← he]
      exact hbj₀.trans (le_mul_of_one_le_left (sq_nonneg _) (by
        unfold K; exact le_add_of_nonneg_right (by positivity)))
    have hcy₀ := hb₀ j
    have hz : (0 : g.D.P).1 j = 0 := rfl
    unfold CylSq at hcy₀ hcy
    simp only [hz, ↓reduceIte] at hcy₀
    simp only [hzero, ↓reduceIte] at hcy
    obtain ⟨s,t,hs,ht,hst⟩ := hcy₀
    obtain ⟨c,_,_,hc,hnc⟩ := hcy
    let u := g.neckField 0 (w.fld 0 ξ) j
    let v := g.nodeFrame j (w.fld 0 ξ (g.c.pair 0 j 0))
    have hf := forward_matrix hg hw hp h j hzero
    have hu : ∀ d (y : PlaneCoord), 0 ≤ y 1 →
        ‖u d y - v‖ ≤ B * ‖ξ‖ * Real.exp (-g.D.δ * y 1) := by
      intro d y hy
      obtain ⟨v',hv',_,hdec⟩ := (hbase ξ).2.2.2 j
      simp only [hz, ↓reduceIte] at hv' hdec
      have he : v' = v := end_constant_unique hv' hs.2.2.1
      have hd := hdec d y ⟨hy,Or.inl rfl⟩ 0 (by linarith [hg.1.2.2.2.2.2.2.2.2.1])
      rw [norm_iteratedFDeriv_zero, he] at hd
      simp only [PieceKind.region, CylinderRegion.distance, sub_zero] at hd
      rw [mul_right_comm]
      exact hd
    have hh := mean_bound hg hp j hzero hf hc hu
    have hest := hCp p hp j hzero (hm j hzero) _ u v c s t (b j) (2 * (B * ‖ξ‖))
      hf ht.2.1 hs.2.2.2 ht.2.2.2 hnc (by positivity) hh
    calc
      _ ≤ C * (‖ξ‖ ^ 2 + (2 * (B * ‖ξ‖)) ^ 2) :=
        hest.trans (mul_le_mul_of_nonneg_left (add_le_add_right (hst ▸ hbj₀) _) hC.le)
      _ ≤ K * ‖ξ‖ ^ 2 := by unfold K; nlinarith [sq_nonneg ‖ξ‖]
  have hsum : ∑ j, b j ≤ (Fintype.card (Fin g.D.N) : ℝ) * K * ‖ξ‖ ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin g.D.N, K * ‖ξ‖ ^ 2 := Finset.sum_le_sum fun j _ => hbj j
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  have hsq : ‖ζ‖ ^ 2 ≤ (Real.sqrt L * ‖ξ‖) ^ 2 := by
    rw [hn, h.1, hae, mul_pow, Real.sq_sqrt hL.le]
    unfold L
    rw [add_mul, one_mul]
    exact add_le_add hcore hsum
  change ‖ζ‖ ≤ Real.sqrt L * ‖ξ‖
  nlinarith [norm_nonneg ζ, mul_nonneg (Real.sqrt_nonneg L) (norm_nonneg ξ)]
section Weight
variable {ι : Type} [Fintype ι] {k : ℕ} {δ : ℝ}
    {v : ι → ℝ} {f : PlaneCoord → ι → ℝ}
    {J : List (Fin 2) → PlaneCoord → ι → ℝ} {r : ℝ}

abbrev energy (k : ℕ) (δ : ℝ) (v : ι → ℝ) (f : PlaneCoord → ι → ℝ)
    (J : List (Fin 2) → PlaneCoord → ι → ℝ) :=
  weightedIntegrand k δ PieceKind.bubbleEnd.region.distance (pieceJets v f J)

theorem energy_mono (S : ℝ)
    (hW : HasWeightedNormSq (volume.restrict PieceKind.bubbleEnd.region.period) k δ
        PieceKind.bubbleEnd.region.distance (frameNormSq v) (pieceJets v f J) r) :
    IntegrableOn (energy k δ v f J) (PieceKind.bubbleNeck S).region.period volume ∧
    (∫ y in (PieceKind.bubbleNeck S).region.period, energy k δ v f J y) ≤ r := by
  have hsub : (PieceKind.bubbleNeck S).region.period ⊆ PieceKind.bubbleEnd.region.period :=
    fun _ hy => ⟨hy.1,hy.2.1,hy.2.2.1⟩
  have hi : IntegrableOn (energy k δ v f J) PieceKind.bubbleEnd.region.period volume := hW.1
  refine ⟨hi.mono_set hsub, ?_⟩
  rw [hW.2]
  exact (setIntegral_mono_set hi (Filter.Eventually.of_forall fun y =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le)
    (Filter.Eventually.of_forall hsub)).trans (le_add_of_nonneg_left (frameNormSq_nonneg v))

theorem energy_periodic (hper : IsPeriodicIn PieceKind.bubbleEnd.region f)
    (hJ : HasCovJet PieceKind.bubbleEnd.region.strip 0 k f J) :
    ∀ᵐ y ∂(volume.restrict PieceKind.bubbleEnd.region.strip),
      energy k δ v f J (y + planeDir 0) = energy k δ v f J y := by
  have hall : ∀ᵐ y ∂(volume.restrict PieceKind.bubbleEnd.region.strip),
      ∀ w : List (Fin 2), w.length ≤ k → J w (y + planeDir 0) = J w y := by
    rw [ae_all_iff]
    intro w
    by_cases hw : w.length ≤ k
    · exact (hasCovJet_bubbleEnd_periodic_ae hper hJ w hw).mono fun _ he _ => he
    · exact Eventually.of_forall fun _ h => (hw h).elim
  filter_upwards [hall,hper] with y hy hp
  have hd : PieceKind.bubbleEnd.region.distance (y + planeDir 0) =
      PieceKind.bubbleEnd.region.distance y := by
    simp [PieceKind.region, CylinderRegion.distance, planeDir_zero_apply]
  unfold energy weightedIntegrand
  rw [hd]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  cases l with
  | zero => simp only [pieceJets,hp]
  | succ n =>
    simp only [pieceJets_succ_sq,covTensorNormSq]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hy (List.ofFn w) (by simp; have := Finset.mem_range.mp hl; omega)]

/-- No length-dependent constant is lost when the second end is measured
in the first end's coordinates, even for a nonintegral twist. -/
theorem energy_seam {a : ℂ} (hS : 0 < length a)
    (hper : IsPeriodicIn PieceKind.bubbleEnd.region f)
    (hJ : HasCovJet PieceKind.bubbleEnd.region.strip 0 k f J)
    (hW : HasWeightedNormSq (volume.restrict PieceKind.bubbleEnd.region.period) k δ
        PieceKind.bubbleEnd.region.distance (frameNormSq v) (pieceJets v f J) r) :
    IntegrableOn (fun y => energy k δ v f J (seam a y))
        (PieceKind.bubbleNeck (length a)).region.period volume ∧
    (∫ y in (PieceKind.bubbleNeck (length a)).region.period, energy k δ v f J (seam a y)) ≤ r := by
  have hsub : (PieceKind.bubbleNeck (length a)).region.strip ⊆
      PieceKind.bubbleEnd.region.strip := fun _ hy => hy.1
  obtain ⟨hi,hle⟩ := energy_mono (length a) hW
  obtain ⟨hi',he⟩ := integrableOn_comp_seam_of_periodic hS
    (ae_restrict_of_ae_restrict_of_subset hsub
      (energy_periodic (v := v) (δ := δ) hper hJ)) hi
  exact ⟨hi', he.le.trans hle⟩

/-- The neck weight is no larger than either of the actual source weights. -/
theorem neck_weight_le (a : ℂ) (y : PlaneCoord) (hδ : 0 ≤ δ) :
    let w := Real.exp (2 * δ * (PieceKind.bubbleNeck (length a)).region.distance y)
    w ≤ Real.exp (2 * δ * PieceKind.bubbleEnd.region.distance y) ∧
    w ≤ Real.exp (2 * δ * PieceKind.bubbleEnd.region.distance (seam a y)) := by
  simp only [PieceKind.region, CylinderRegion.distance, seam_apply_one, sub_zero]
  constructor
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
end Weight




/-- An affine exponential with unit peak at an endpoint costs at most
the reciprocal of its slope, independently of the interval length. -/
theorem exp_segment (a b d : ℝ) (hd : 0 < d)
    (hf : ℝ → ℝ) (hf' : (∀ x, hf x = Real.exp (d * (x - b))) ∨
      (∀ x, hf x = Real.exp (d * (a - x)))) :
    (∫ x in a..b, hf x) ≤ 1 / d := by
  rcases hf' with h | h
  · rw [show hf = _ from funext h]
    let F := fun x => Real.exp (d * (x - b)) / d
    have hd' : ∀ x, HasDerivAt F (Real.exp (d * (x - b))) x := by
      intro x
      have h₁ := ((((hasDerivAt_id' x).sub_const b).const_mul d).exp).div_const d
      convert h₁ using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => hd' x)
      (by exact (by fun_prop : Continuous (fun x : ℝ => Real.exp (d * (x - b)))).intervalIntegrable a b)]
    unfold F
    rw [sub_self, mul_zero, Real.exp_zero]
    exact sub_le_self _ (by positivity)
  · rw [show hf = _ from funext h]
    let F := fun x => Real.exp (d * (a - x)) / (-d)
    have hd' : ∀ x, HasDerivAt F (Real.exp (d * (a - x))) x := by
      intro x
      have h₁ := ((((hasDerivAt_id' x).const_sub a).const_mul d).exp).div_const (-d)
      convert h₁ using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => hd' x)
      (by exact (by fun_prop : Continuous (fun x : ℝ => Real.exp (d * (a - x)))).intervalIntegrable a b)]
    unfold F
    rw [sub_self, mul_zero, Real.exp_zero, div_neg, div_neg]
    linarith [show 0 ≤ Real.exp (d * (a - b)) / d by positivity]

/-- Fubini for a function of the longitudinal coordinate on one period. -/
theorem longitudinal (S : ℝ) (hS : 0 < S) (f : ℝ → ℝ) (hf : Continuous f) :
    let P := (PieceKind.bubbleNeck S).region.period
    IntegrableOn (fun y : PlaneCoord => f (y 1)) P volume ∧
      (∫ y in P, f (y 1)) = ∫ s in (0 : ℝ)..(6 * S), f s := by
  let P := (PieceKind.bubbleNeck S).region.period
  let e : PlaneCoord ≃ᵐ (ℝ × ℝ) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.toMeasurableEquiv.trans
      (MeasurableEquiv.finTwoArrow)
  have hemp : MeasurePreserving e volume (volume.prod volume) :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2))
  let U := Set.Ico (0 : ℝ) 1
  let V := Set.Icc (0 : ℝ) (6 * S)
  have hpre : e ⁻¹' (U ×ˢ V) = P := by
    ext y; simp [e, P, U, V, PieceKind.region, CylinderRegion.period, Set.Ico, Set.Icc]; tauto
  have hm := hemp.restrict_preimage (measurableSet_Ico.prod measurableSet_Icc :
    MeasurableSet (U ×ˢ V))
  rw [hpre, ← Measure.prod_restrict] at hm
  let g := fun x : ℝ × ℝ => f x.2
  have hi : Integrable g ((volume.restrict U).prod (volume.restrict V)) := by
    rw [Measure.prod_restrict]
    have hcomp : IsCompact (Set.Icc (0:ℝ) 1 ×ˢ V) := isCompact_Icc.prod isCompact_Icc
    have hg : Continuous g := hf.comp continuous_snd
    exact (hg.continuousOn.integrableOn_compact hcomp).mono_set
      (Set.prod_mono Set.Ico_subset_Icc_self (Set.Subset.refl _))
  refine ⟨(hm.integrable_comp_emb e.measurableEmbedding).mpr hi, ?_⟩
  change (∫ y, g (e y) ∂volume.restrict P) = _
  rw [hm.integral_comp' (g := g), integral_prod _ hi]
  simp only [g, integral_const, Measure.restrict_apply_univ, U,
    Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_smul]
  rw [intervalIntegral.integral_of_le (by positivity), ← integral_Icc_eq_integral_Ioc]

def profile (middle : Bool) (S d s : ℝ) : ℝ :=
  let z := min s (6 * S - s)
  Real.exp (d * (if middle then z - 3 * S else -z))

theorem profile_mass {S d : ℝ} (hS : 0 < S) (hd : 0 < d) (middle : Bool) :
    let P := (PieceKind.bubbleNeck S).region.period
    IntegrableOn (fun y : PlaneCoord => profile middle S d (y 1)) P volume ∧
      (∫ y in P, profile middle S d (y 1)) ≤ 2 / d := by
  let f := profile middle S d
  have hf : Continuous f := by unfold f profile; cases middle <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop
  obtain ⟨hi, he⟩ := longitudinal S hS f hf
  refine ⟨hi, he.le.trans ?_⟩
  let fL := fun s => Real.exp (d * (if middle then s - 3 * S else 0 - s))
  let fR := fun s => Real.exp (d * (if middle then 3 * S - s else s - 6 * S))
  have hL : (∫ s in (0 : ℝ)..(3 * S), f s) = ∫ s in (0 : ℝ)..(3 * S), fL s := by
    refine intervalIntegral.integral_congr ?_
    rw [Set.uIcc_of_le (by positivity)]
    intro s hs
    simp only [f, profile, fL, min_eq_left (show s ≤ 6 * S - s by linarith [hs.2]), zero_sub]
  have hR : (∫ s in (3 * S)..(6 * S), f s) = ∫ s in (3 * S)..(6 * S), fR s := by
    refine intervalIntegral.integral_congr ?_
    rw [Set.uIcc_of_le (by linarith)]
    intro s hs
    simp only [f, profile, fR, min_eq_right (show 6 * S - s ≤ s by linarith [hs.1])]
    cases middle <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> congr 2 <;> ring
  have hl := exp_segment 0 (3*S) d hd fL (by
    cases middle
    · exact Or.inr (fun _ => rfl)
    · exact Or.inl (fun _ => rfl))
  have hr := exp_segment (3*S) (6*S) d hd fR (by
    cases middle
    · exact Or.inl (fun _ => rfl)
    · exact Or.inr (fun _ => rfl))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 (3*S))
    (hf.intervalIntegrable (3*S) (6*S)), hL, hR]
  exact (add_le_add hl hr).trans (by rw [← add_div]; norm_num)




/-- Jet comparison before integration. Input and output jets are actual weak jets
and agree almost everywhere with the formula in the prescribed frames. -/
def JetBound : Prop :=
  ∀ (I : Context) (g : G I), g.Good → ∀ M : ℝ, 0 < M →
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ g.D.Ω, ∀ j, p.1 j ≠ 0 → CoeffControl g p j M →
      ∀ (f : PlaneCoord → I.R) (u : Bool → PlaneCoord → I.R) (v c : I.R) (E : ℝ)
        (J K H : List (Fin 2) → PlaneCoord → I.R),
        let a := p.1 j
        let S := length a
        let reg := (PieceKind.bubbleNeck S).region
        let δ := g.D.δ
        let k := g.D.k
        MatrixFormula g p j f u v →
        HasCovJet PieceKind.bubbleEnd.region.strip 0 k (u true) J →
        HasCovJet PieceKind.bubbleEnd.region.strip 0 k (u false) K →
        HasCovJet reg.strip 0 k f H →
        0 ≤ E → ‖c - v‖ ≤ E * Real.exp (-δ * (3 * S)) →
        ∀ᵐ y ∂(volume.restrict reg.period),
          weightedIntegrand k δ reg.distance (pieceJets c f H) y ≤
          C * (energy k δ v (u true) J y + energy k δ v (u false) K (seam a y) +
          frameNormSq v * profile false S (2 * (1-δ)) (y 1) +
          E ^ 2 * profile true S (2 * δ) (y 1))

theorem frame_add {ι : Type} [Fintype ι] {c v : ι → ℝ} {E : ℝ}
    (he : ‖c - v‖ ≤ E) :
    frameNormSq c ≤ 2 * frameNormSq v + (Fintype.card ι : ℝ) * (2 * E ^ 2) := by
  calc
    _ ≤ ∑ i, (2 * (v i) ^ 2 + 2 * E ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := (norm_le_pi_norm (c - v) i).trans he
      rw [Pi.sub_apply, Real.norm_eq_abs] at h
      have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at hs
      nlinarith [sq_nonneg (2 * v i - c i)]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]; rfl

theorem scalar_integral {μ : Measure PlaneCoord} (c : ℝ) (f : PlaneCoord → ℝ) :
    (∫ y, c * f y ∂μ) = c * ∫ y, f y ∂μ := integral_smul c f

theorem int_four {μ : Measure PlaneCoord} {f g h l : PlaneCoord → ℝ}
    (a b : ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hh : Integrable h μ) (hl : Integrable l μ) :
    (∫ y, f y + g y + a * h y + b * l y ∂μ) =
      (∫ y, f y ∂μ) + (∫ y, g y ∂μ) + a * (∫ y, h y ∂μ) + b * (∫ y, l y ∂μ) := by
  have hf₁ : Integrable (fun y => f y + g y) μ := hf.add hg
  have hf₂ : Integrable (fun y => f y + g y + a * h y) μ := hf₁.add (hh.const_mul a)
  rw [integral_add hf₂ (hl.const_mul b), integral_add hf₁ (hh.const_mul a),
    integral_add hf hg, scalar_integral, scalar_integral]

theorem weighted_of_jet (hjet : JetBound) : WeightedGlue := by
  intro I g hg M hM
  obtain ⟨C,hC,hj⟩ := hjet I g hg M hM
  let δ := g.D.δ
  have hd : 0 < δ := hg.1.2.2.2.2.2.2.2.2.2.1
  have hd' : δ < 1 := hg.1.2.2.2.2.2.2.2.2.2.2.1
  let L := 2 / (2 * (1-δ))
  let R := 2 / (2 * δ)
  have hl : 0 < L := by unfold L; exact div_pos (by norm_num) (by linarith)
  have hr : 0 < R := by unfold R; positivity
  let d := (Fintype.card (Fin (Module.finrank ℝ I.V)) : ℝ)
  have hd0 : 0 ≤ d := by unfold d; positivity
  refine ⟨2 + 2 * d + C * (1 + L + R), by positivity, ?_⟩
  intro p hp j ha hm f u v c s t r E hf hper hs ht hw hE he
  have hv := (hasPieceNormSq_const_le hs).1
  have hs0 := (hasPieceNormSq_const_le hs).2
  have ht0 := (hasPieceNormSq_const_le ht).2
  obtain ⟨J,hJ,hW⟩ := hs
  obtain ⟨K,hK,hV⟩ := ht
  obtain ⟨H,hH,hfin,hr_eq⟩ := hw
  set a := p.1 j
  set S := length a
  have hS : 0 < S := lt_trans (by norm_num : (0:ℝ) < 4) (((hg.2.2.1.2 p hp).2.2 j).1 ha)
  obtain ⟨hi₁,h₁⟩ := energy_mono S hW
  obtain ⟨hi₂,h₂⟩ := energy_seam hS hper hK hV
  obtain ⟨hi₃,h₃⟩ := profile_mass (d := 2 * (1-δ)) hS (by linarith) false
  obtain ⟨hi₄,h₄⟩ := profile_mass (d := 2 * δ) hS (by positivity) true
  have hcomp := hj p hp j ha hm f u v c E J K H hf hJ hK hH hE he
  let P := (PieceKind.bubbleNeck S).region.period
  have hin := integral_mono_ae hfin
    (((hi₁.add hi₂).add (hi₃.const_mul (frameNormSq v))).add (hi₄.const_mul (E^2)) |>.const_mul C)
    hcomp
  rw [scalar_integral] at hin
  have hin := hin.trans (mul_le_mul_of_nonneg_left
    (int_four (frameNormSq v) (E^2) hi₁ hi₂ hi₃ hi₄).le hC.le)
  have he' : ‖c - v‖ ≤ E := he.trans (mul_le_of_le_one_right hE
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le)
      (by positivity))))
  have hc := frame_add he'
  have hv0 := frameNormSq_nonneg v
  let T := s + t + E ^ 2
  have hT : s ≤ T := by unfold T; nlinarith
  have hT' : E ^ 2 ≤ T := by unfold T; linarith
  have hconst : frameNormSq c ≤ (2 + 2 * d) * T := by
    change frameNormSq c ≤ 2 * frameNormSq v + d * (2 * E ^ 2) at hc
    nlinarith [mul_le_mul_of_nonneg_left hT' hd0]
  have h₃' := (mul_le_mul_of_nonneg_left h₃ hv0).trans
    (mul_le_mul_of_nonneg_right (hv.trans hT) hl.le)
  have h₄' := (mul_le_mul_of_nonneg_left h₄ (sq_nonneg E)).trans
    (mul_le_mul_of_nonneg_right hT' hr.le)
  rw [hr_eq, add_mul]
  rw [mul_assoc C]
  refine add_le_add hconst (hin.trans (mul_le_mul_of_nonneg_left ?_ hC.le))
  change _ ≤ (1 + L + R) * T
  change _ ≤ T * L at h₃'
  change _ ≤ T * R at h₄'
  have hst : s+t ≤ T := le_add_of_nonneg_right (sq_nonneg _)
  calc
    _ ≤ s+t + T*L + T*R := add_le_add (add_le_add (add_le_add h₁ h₂) h₃') h₄'
    _ ≤ T + T*L + T*R := add_le_add (add_le_add hst le_rfl) le_rfl
    _ = _ := by ring



section Jet
variable {ι : Type} [Fintype ι]

abbrev jets (k : ℕ) (v : ι → ℝ) (f : PlaneCoord → ι → ℝ)
    (J : List (Fin 2) → PlaneCoord → ι → ℝ) (y : PlaneCoord) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), (pieceJets v f J y i) ^ 2

def shift (J : List (Fin 2) → PlaneCoord → ι → ℝ) (v : ι → ℝ)
    (w : List (Fin 2)) (x : PlaneCoord) : ι → ℝ :=
  J w x + (if w = [] then fun _ : PlaneCoord => -v else 0) x

theorem shifted_le {k : ℕ} (v : ι → ℝ) (f : PlaneCoord → ι → ℝ)
    (J : List (Fin 2) → PlaneCoord → ι → ℝ) (y : PlaneCoord) (hy : J [] y = f y)
    (w : List (Fin 2)) (hw : w.length ≤ k) (i : ι) :
    (shift J v w y i)^2 ≤ jets k v f J y := by
  have h : (shift J v w y i)^2 ≤ frameNormSq (shift J v w y) :=
    Finset.single_le_sum (fun j _ => sq_nonneg (shift J v w y j)) (Finset.mem_univ i)
  refine h.trans (le_trans (b := (pieceJets v f J y w.length)^2) ?_
    (Finset.single_le_sum (fun j _ => sq_nonneg (pieceJets v f J y j))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hw))))
  cases w with
  | nil => simp [pieceJets_zero_sq,shift,hy,sub_eq_add_neg]
  | cons d l =>
    simp only [shift, List.cons_ne_nil, ↓reduceIte, Pi.zero_apply, add_zero,
      List.length_cons, pieceJets_succ_sq, covTensorNormSq]
    let wfn : Fin (l.length + 1) → Fin 2 := fun t => (d :: l).get t
    have hfn : List.ofFn wfn = d :: l := List.ofFn_get (d :: l)
    rw [← hfn]
    exact Finset.single_le_sum (f := fun u : Fin (l.length + 1) → Fin 2 =>
      frameNormSq (J (List.ofFn u) y)) (fun u _ => frameNormSq_nonneg _) (Finset.mem_univ wfn)

theorem split_abs_bound (w : List (Fin 2)) (L : ℝ)
    (f : List (Fin 2) × List (Fin 2) → ℝ)
    (hf : ∀ p ∈ wordSplits w, |f p| ≤ L) :
    |((wordSplits w).map f).sum| ≤ 2 ^ w.length * L := by
  induction w generalizing L f with
  | nil => simpa [wordSplits] using hf ([],[]) (by simp [wordSplits])
  | cons d w ih =>
    rw [wordSplits_cons_map_sum]
    refine (ih (L+L) _ ?_).trans (by rw [List.length_cons, pow_succ]; exact le_of_eq (by ring))
    intro p hp
    apply (abs_add_le _ _).trans
    exact add_le_add (hf _ (List.mem_flatMap.mpr ⟨p, hp, by simp⟩))
      (hf _ (List.mem_flatMap.mpr ⟨p, hp, by simp⟩))

theorem matrixJet_le {k : ℕ} {A : PlaneCoord → ι → ι → ℝ}
    {J : List (Fin 2) → PlaneCoord → ι → ℝ} {y : PlaneCoord}
    {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hA : ∀ i j w, List.length w ≤ k → |dirDerivWord w (fun x => A x i j) y| ≤ M)
    (hJ : ∀ w, List.length w ≤ k → ∀ j, (J w y j)^2 ≤ R)
    (w : List (Fin 2)) (hw : w.length ≤ k) (i : ι) :
    (matrixJet A J w y i)^2 ≤ ((Fintype.card ι : ℝ) * 2 ^ k * M)^2 * R := by
  have hx : |matrixJet A J w y i| ≤ (Fintype.card ι : ℝ) * 2 ^ k * M * Real.sqrt R := by
    unfold matrixJet
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j : ι, (2:ℝ)^w.length * (M * Real.sqrt R) := by
        refine Finset.sum_le_sum fun j _ => split_abs_bound _ _ _ ?_
        intro p hp
        have he := wordSplits_length_sum w p hp
        rw [abs_mul]
        have hj := hJ p.2 (by omega) j
        exact mul_le_mul (hA i j p.1 (by omega)) (Real.le_sqrt_of_sq_le (by rwa [sq_abs]))
          (abs_nonneg _) hM
      _ = (Fintype.card ι : ℝ) * 2 ^ w.length * M * Real.sqrt R := by
        rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul]; ring
      _ ≤ _ := by gcongr; norm_num
  have hs := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt hR] at hs

end Jet

/-- Bounding all shifted derivatives bounds the jet density. -/
theorem jets_le {ι : Type} [Fintype ι] {k : ℕ} {v : ι → ℝ} {f : PlaneCoord → ι → ℝ}
    {J : List (Fin 2) → PlaneCoord → ι → ℝ} {y : PlaneCoord} (hy : J [] y = f y)
    {R : ℝ} (hR : 0 ≤ R) (h : ∀ w, List.length w ≤ k → ∀ i, (shift J v w y i)^2 ≤ R) :
    jets k v f J y ≤ ((k + 1 : ℕ) : ℝ) * ((2:ℝ)^k * ((Fintype.card ι : ℝ) * R)) := by
  have hframe : ∀ w, List.length w ≤ k →
      frameNormSq (shift J v w y) ≤ (Fintype.card ι : ℝ) * R := by
    intro w hw
    calc
      _ ≤ ∑ _ : ι, R := Finset.sum_le_sum fun i _ => h w hw i
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  calc
    _ ≤ ∑ _ ∈ Finset.range (k+1), (2:ℝ)^k * ((Fintype.card ι : ℝ) * R) := by
      refine Finset.sum_le_sum fun l hl => ?_
      have hl' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      cases l with
      | zero =>
        have ht := hframe [] (Nat.zero_le k)
        simp only [shift, ↓reduceIte,hy, ← sub_eq_add_neg] at ht
        rw [pieceJets_zero_sq]
        exact ht.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
      | succ l =>
        rw [pieceJets_succ_sq,covTensorNormSq]
        calc
          _ ≤ ∑ _ : Fin (l+1) → Fin 2, (Fintype.card ι : ℝ) * R := by
            refine Finset.sum_le_sum fun w _ => ?_
            have ht := hframe (List.ofFn w) (by simpa using hl')
            have hne : List.ofFn w ≠ [] := by simp
            simpa only [shift,hne,↓reduceIte,Pi.zero_apply,add_zero] using ht
          _ ≤ _ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            simp only [Fintype.card_fun,Fintype.card_fin]
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) hl'
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]


abbrev zeroJet {ι : Type} (v : ι → ℝ) (d : List (Fin 2)) : PlaneCoord → ι → ℝ :=
  if d = [] then fun _ => v else 0

abbrev reflJet {ι : Type} (a : ℂ) (J : List (Fin 2) → PlaneCoord → ι → ℝ)
    (d : List (Fin 2)) (y : PlaneCoord) := (-1 : ℝ)^d.length • J d (seam a y)

def defect (g : G I) (p : g.D.P) (j : Fin g.D.N) (y : PlaneCoord)
    (i l : Fin (Module.finrank ℝ I.V)) :=
  coeffSide g p false j true y i l + coeffSide g p false j false (seam (p.1 j) y) i l +
    (nodeCutoff g false (p.1 j) (y 1) - 1) * (Pi.single l (1:ℝ) : I.R) i

theorem decompose (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (ha : p.1 j ≠ 0)
    {f : PlaneCoord → I.R} {u : Bool → PlaneCoord → I.R} {v : I.R} (c : I.R)
    {J K H : List (Fin 2) → PlaneCoord → I.R}
    (hf : MatrixFormula g p j f u v)
    (hJ : HasCovJet PieceKind.bubbleEnd.region.strip 0 g.D.k (u true) J)
    (hK : HasCovJet PieceKind.bubbleEnd.region.strip 0 g.D.k (u false) K)
    (hH : HasCovJet (PieceKind.bubbleNeck (length (p.1 j))).region.strip 0 g.D.k f H) :
    let a := p.1 j
    let A := coeffSide g p false j true
    let B := fun y => coeffSide g p false j false (seam a y)
    ∀ᵐ y ∂(volume.restrict (PieceKind.bubbleNeck (length a)).region.period),
      J [] y = u true y ∧ K [] (seam a y) = u false (seam a y) ∧ H [] y = f y ∧
      ∀ d : List (Fin 2), d.length ≤ g.D.k →
        shift H c d y = matrixJet A (shift J v) d y +
          matrixJet B (reflJet a (shift K v)) d y +
          matrixJet (defect g p j) (zeroJet v) d y + zeroJet (v-c) d y := by
  set a := p.1 j
  let A := coeffSide g p false j true
  let B := fun y => coeffSide g p false j false (seam a y)
  let U := (PieceKind.bubbleNeck (length a)).region.strip
  have ho : IsOpen U := (PieceKind.bubbleNeck (length a)).region.isOpen_strip
  have hsub : U ⊆ PieceKind.bubbleEnd.region.strip := fun _ hy => hy.1
  have hu : U ⊆ wide a := fun y hy => valid_mem_wide ⟨hy.1.le, Or.inr hy.2.le⟩
  have hA : ∀ i l, ContDiffOn ℝ ∞ (fun y => A y i l) U :=
    fun i l => (contDiffOn_coeffSide hg hp false j ha true i l).mono hu
  have hB : ∀ i l, ContDiffOn ℝ ∞ (fun y => B y i l) U :=
    fun i l => (contDiffOn_coeffSide_seam hg hp false j ha false i l).mono hu
  have hψ : ContDiff ℝ ∞ (fun y : PlaneCoord => nodeCutoff g false a (y 1)) :=
    (contDiff_nodeCutoff g false a).comp
      (ContinuousLinearMap.contDiff (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))
  have hD : ∀ i l, ContDiffOn ℝ ∞ (fun y => defect g p j y i l) U :=
    fun i l => ((hA i l).add (hB i l)).add (((hψ.sub contDiff_const).mul contDiff_const).contDiffOn)
  have hJ' := hasCovJet_mono hsub ho.measurableSet hJ
  have hK' := hasCovJet_mono hsub ho.measurableSet hK
  have hu₁ := hasCovJet_matrix_smooth (M := A) ho hA
    (hasCovJet_add ho hJ' (hasCovJet_const ho (-v)))
  have hu₂ := hasCovJet_matrix_smooth (M := B) ho hB
    (hasCovJet_comp_seam a (hasCovJet_add ho hK' (hasCovJet_const ho (-v))))
  have hu₃ := hasCovJet_matrix_smooth (M := defect g p j) ho hD
    (hasCovJet_const (k := g.D.k) ho v)
  have hsum := hasCovJet_add ho (hasCovJet_add ho (hasCovJet_add ho hu₁ hu₂) hu₃)
    (hasCovJet_const ho (v-c))
  have hout := hasCovJet_add ho hH (hasCovJet_const ho (-c))
  have hall : ∀ᵐ y ∂(volume.restrict U), ∀ d : List (Fin 2), d.length ≤ g.D.k →
      shift H c d y = matrixJet A (shift J v) d y +
        matrixJet B (reflJet a (shift K v)) d y +
        matrixJet (defect g p j) (zeroJet v) d y + zeroJet (v-c) d y := by
    rw [ae_all_iff]
    intro d
    by_cases hd : d.length ≤ g.D.k
    · have hh := chartWeakCovWord_zero_ae_unique ho d (by
        filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
        ext i
        simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply]
        rw [hf y ⟨hy.1.le, Or.inr hy.2.le⟩ i]
        simp only [defect, A, B, add_mul, Finset.sum_add_distrib, mul_add, mul_neg,
          Finset.sum_neg_distrib, Pi.single_apply, ite_mul, mul_ite, zero_mul, mul_zero,
          mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring) (hout d hd) (hsum d hd)
      exact hh.mono (fun _ h _ => h)
    · exact Eventually.of_forall (fun _ h => (hd h).elim)
  have hK₀ := hasCovJet_comp_seam a hK' [] (Nat.zero_le _)
  apply ae_restrict_period_of_ae_restrict_strip
  filter_upwards [hJ' [] (Nat.zero_le _), hK₀, hH [] (Nat.zero_le _), hall] with y hj hk hh hd
  exact ⟨hj.symm, by simpa using hk.symm, hh.symm, hd⟩


theorem four_terms (x y z w X Y Z W T : ℝ) (ht : 0 ≤ T) (hXYZ : 0 ≤ X+Y+Z)
    (hx : x^2 ≤ T * X) (hy : y^2 ≤ T * Y) (hz : z^2 ≤ T * Z) (hw : w^2 ≤ W) :
    (x+y+z+w)^2 ≤ 4 * (1+T) * (X+Y+Z+W) := by
  have hW : 0 ≤ W := (sq_nonneg _).trans hw
  nlinarith [mul_nonneg ht hW, sq_nonneg (x-y), sq_nonneg (z-w), sq_nonneg (x+y-(z+w))]

theorem profile_eq (δ S : ℝ) (y : PlaneCoord) :
    let d := (PieceKind.bubbleNeck S).region.distance y
    (Real.exp (-d))^2 * Real.exp (2*δ*d) = profile false S (2*(1-δ)) (y 1) ∧
    (Real.exp (-δ*(3*S)))^2 * Real.exp (2*δ*d) = profile true S (2*δ) (y 1) := by
  simp only [PieceKind.region, CylinderRegion.distance, sub_zero, profile,
    Bool.false_eq_true, ↓reduceIte, sq, ← Real.exp_add]
  constructor <;> congr 1 <;> ring

theorem jet_bound : JetBound := by
  intro I g hg M hM
  let k := g.D.k
  let n := (Fintype.card (Fin (Module.finrank ℝ I.V)) : ℝ)
  have hn : 0 ≤ n := by unfold n; positivity
  let T := (n * 2^k * M)^2
  let C := (↑(k + 1) : ℝ) * 2^k * n * (4 * (1+T))
  have hC : 0 ≤ C := by unfold C T; positivity
  refine ⟨C + 1, by positivity, ?_⟩
  intro p hp j ha hm f u v c E J K H
  dsimp only
  intro hf hJ hK hH hE he
  set a := p.1 j
  set S := length a
  let reg := (PieceKind.bubbleNeck S).region
  let δ := g.D.δ
  have hδ : 0 ≤ δ := hg.1.2.2.2.2.2.2.2.2.2.1.le
  have hP_meas : MeasurableSet reg.period := by
    change MeasurableSet {x : PlaneCoord | 0 ≤ x 0 ∧ x 0 < 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 6 * S}
    exact ((isClosed_le continuous_const (ContinuousLinearMap.continuous (EuclideanSpace.proj 0))).measurableSet).inter
      (((isOpen_lt (ContinuousLinearMap.continuous (EuclideanSpace.proj 0)) continuous_const).measurableSet).inter
        (((isClosed_le continuous_const (ContinuousLinearMap.continuous (EuclideanSpace.proj 1))).measurableSet).inter
          (isClosed_le (ContinuousLinearMap.continuous (EuclideanSpace.proj 1)) continuous_const).measurableSet))
  have hstrip : ∀ᵐ y ∂(volume.restrict reg.period), y ∈ reg.strip :=
    ae_restrict_period_of_ae_restrict_strip (ae_restrict_mem reg.isOpen_strip.measurableSet)
  filter_upwards [decompose hg hp j ha c hf hJ hK hH, hstrip, ae_restrict_mem hP_meas]
    with y hy hyU hyP
  let d := reg.distance y
  let A := coeffSide g p false j true
  let B := fun z => coeffSide g p false j false (seam a z)
  let X := jets k v (u true) J y
  let Y := jets k v (u false) K (seam a y)
  let Z := (Real.exp (-d))^2 * frameNormSq v
  let W := (E * Real.exp (-δ * (3*S)))^2
  have hx : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hy' : 0 ≤ Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hz : 0 ≤ Z := mul_nonneg (sq_nonneg _) (frameNormSq_nonneg _)
  have hw : 0 ≤ W := sq_nonneg _
  have hh : ∀ w, List.length w ≤ k → ∀ i, (shift H c w y i)^2 ≤
      4 * (1+T) * (X + Y + Z + W) := by
    intro w hlen i
    rw [hy.2.2.2 w hlen, Pi.add_apply, Pi.add_apply, Pi.add_apply]
    apply four_terms _ _ _ _ X Y Z W T (sq_nonneg _) (by positivity)
    · exact matrixJet_le (A := A) hM.le hx
        (fun r l b hb => (hm r l b hb y hyU hyP.1 hyP.2.1).1)
        (shifted_le v (u true) J y hy.1) w hlen i
    · refine matrixJet_le (A := B) (J := reflJet a (shift K v)) hM.le hy'
        (fun r l b hb => (hm r l b hb y hyU hyP.1 hyP.2.1).2.1) ?_ w hlen i
      intro l hl i'
      simp only [reflJet, Pi.smul_apply, smul_eq_mul, mul_pow]
      rw [← pow_mul, mul_comm l.length 2, pow_mul, neg_one_sq, one_pow, one_mul]
      exact shifted_le v (u false) K (seam a y) hy.2.1 l hl i'
    · have hv : ∀ b, List.length b ≤ k → ∀ l, (zeroJet v b y l)^2 ≤ frameNormSq v := by
        intro b _ l
        cases b
        · exact Finset.single_le_sum (fun r _ => sq_nonneg (v r)) (Finset.mem_univ l)
        · simp only [zeroJet,List.cons_ne_nil,↓reduceIte,Pi.zero_apply, ne_eq,not_false_eq_true]
          simpa using frameNormSq_nonneg v
      refine (matrixJet_le (A := defect g p j) (J := zeroJet v)
        (show 0 ≤ M * Real.exp (-d) by positivity) (frameNormSq_nonneg v)
        (fun r l b hb => (hm r l b hb y hyU hyP.1 hyP.2.1).2.2) hv w hlen i).trans ?_
      exact le_of_eq (by unfold T Z n; ring)
    · cases w with
      | nil =>
        have hvc : ‖(v-c) i‖ ≤ E * Real.exp (-δ*(3*S)) := (norm_le_pi_norm (v-c) i).trans (by rw [norm_sub_rev]; exact he)
        rw [Real.norm_eq_abs] at hvc
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hvc 2
        rw [sq_abs] at hsq
        exact hsq
      | cons d w => simpa [zeroJet] using hw
  have hjet : jets k c f H y ≤ C * (X + Y + Z + W) := by
    refine (jets_le hy.2.2.1 (by unfold T; positivity) hh).trans ?_
    exact le_of_eq (by unfold C n; ring)
  let wgt := Real.exp (2 * δ * d)
  have hpw : 0 ≤ wgt := (Real.exp_pos _).le
  have hwe := neck_weight_le a y hδ
  have heq := profile_eq δ S y
  change jets k c f H y * wgt ≤ _
  calc
    _ ≤ C * (X + Y + Z + W) * wgt := mul_le_mul_of_nonneg_right hjet hpw
    _ ≤ (C+1) * ((X + Y + Z + W) * wgt) := by rw [mul_assoc]; gcongr; linarith
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [add_mul,add_mul,add_mul]
      refine add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hwe.1 hx) (mul_le_mul_of_nonneg_left hwe.2 hy')) ?_) ?_
      · rw [← heq.1]; unfold Z wgt; exact le_of_eq (by ring)
      · rw [← heq.2]; unfold W wgt; exact le_of_eq (by ring)

/-- All analytic estimates for the two ends and the finite neck, Pardon B.4 and B.7. -/
theorem weighted_glue : WeightedGlue := weighted_of_jet jet_bound

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Forward
