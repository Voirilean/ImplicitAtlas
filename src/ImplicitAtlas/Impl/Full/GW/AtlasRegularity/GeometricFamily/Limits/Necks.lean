import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits.Energy
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits.Transport

/-!
Moving the fields on one node from the gluing parameter `a` to a nearby parameter `a'`, with a
uniform bound for the weighted norm.  Three cases occur: a node which stays a node, a long neck
which degenerates to two ends, and a neck whose length changes slightly.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits

open MeasureTheory Filter Metric Set
open scoped Topology ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.GW.AtlasFamily

variable {ι : Type} [Fintype ι]

/-! ### Coordinates -/

theorem e0_apply_one (y : PlaneCoord) : (y + planeDir 0) 1 = y 1 := by simp [planeDir]

theorem abs_twist_le (a : ℂ) : -(1/2) ≤ twist a ∧ twist a ≤ 1/2 := by
  have h1 := Complex.neg_pi_lt_arg a
  have h2 := Complex.arg_le_pi a
  have hp := Real.pi_pos
  constructor
  · rw [twist, le_div_iff₀ (by positivity)]
    nlinarith
  · rw [twist, div_le_iff₀ (by positivity)]
    nlinarith

theorem seam_apply_zero' (a : ℂ) (y : PlaneCoord) : seam a y 0 = twist a - y 0 := by
  simp [seam, plane]

theorem seam_apply_one' (a : ℂ) (y : PlaneCoord) : seam a y 1 = 6 * length a - y 1 := by
  simp [seam, plane]

theorem plane_ext {y z : PlaneCoord} (h0 : y 0 = z 0) (h1 : y 1 = z 1) : y = z := by
  ext i
  fin_cases i
  exacts [h0, h1]

theorem seam_seam (a : ℂ) (y : PlaneCoord) : seam a (seam a y) = y := by
  refine plane_ext ?_ ?_
  · rw [seam_apply_zero', seam_apply_zero']; ring
  · rw [seam_apply_one', seam_apply_one']; ring

theorem frameNormSq_le_card (v : ι → ℝ) : frameNormSq v ≤ Fintype.card ι * ‖v‖ ^ 2 := by
  have h : ∀ i, (v i) ^ 2 ≤ ‖v‖ ^ 2 := fun i => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v i) 2
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem piece_nonneg {r : CylinderRegion} {k : ℕ} {δ : ℝ} {c : ι → ℝ} {f : PlaneCoord → ι → ℝ}
    {s : ℝ} (h : HasPieceNormSq r 0 k δ c f s) : 0 ≤ s := by
  obtain ⟨H, -, -, hs⟩ := piece_elim h
  rw [hs]
  exact add_nonneg (frameNormSq_nonneg' _)
    (integral_nonneg fun y => mul_nonneg (jE_nonneg _ _ _) (Real.exp_pos _).le)

theorem cylSq_nonneg {src : Bool} {k : ℕ} {δ : ℝ} {a : ℂ} {f : Bool → PlaneCoord → ι → ℝ}
    {v : ι → ℝ} {r : ℝ} (h : CylSq src k δ a f v r) : 0 ≤ r := by
  by_cases ha : a = 0
  · simp only [CylSq, if_pos ha] at h
    obtain ⟨x, y, hx, hy, e⟩ := h
    rw [e]
    exact add_nonneg (piece_nonneg hx.2.2.2) (piece_nonneg hy.2.2.2)
  · simp only [CylSq, if_neg ha] at h
    obtain ⟨c, hc⟩ := h
    exact piece_nonneg hc.2.2.2

/-! ### The box estimate for the energy of a periodic neck field -/

theorem energy_box {k : ℕ} {δ S : ℝ} {g : PlaneCoord → ι → ℝ}
    {H : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hH : HasCovJet (CylinderRegion.finite 0 S).strip 0 k g H)
    (hg : ∀ y ∈ (CylinderRegion.finite 0 S).strip, g (y + planeDir 0) = g y)
    (hint : IntegrableOn
      (fun y => jE k H y * Real.exp (2 * δ * (CylinderRegion.finite 0 S).distance y))
      (CylinderRegion.finite 0 S).period volume)
    {T : PlaneCoord → PlaneCoord} (hT : MeasurePreserving T volume volume)
    (hTe : MeasurableEmbedding T) {B : Set PlaneCoord} (hB : MeasurableSet B)
    (hsub : ∀ y ∈ B, -2 ≤ T y 0 ∧ T y 0 < 2 ∧ 0 ≤ T y 1 ∧ T y 1 ≤ S) :
    IntegrableOn (fun y => jE k H (T y) *
        Real.exp (2 * δ * (CylinderRegion.finite 0 S).distance (T y))) B volume ∧
      ∫ y in B, jE k H (T y) * Real.exp (2 * δ * (CylinderRegion.finite 0 S).distance (T y)) ≤
        4 * ∫ y in (CylinderRegion.finite 0 S).period,
          jE k H y * Real.exp (2 * δ * (CylinderRegion.finite 0 S).distance y) := by
  obtain ⟨F, hF⟩ : ∃ F : PlaneCoord → ℝ, F =
    fun y => jE k H y * Real.exp (2 * δ * (CylinderRegion.finite 0 S).distance y) := ⟨_, rfl⟩
  have hF0 : ∀ y, 0 ≤ F y := fun y => by
    rw [hF]; exact mul_nonneg (jE_nonneg _ _ _) (Real.exp_pos _).le
  have eT : ∀ y, jE k H (T y) *
      Real.exp (2 * δ * (CylinderRegion.finite 0 S).distance (T y)) = F (T y) :=
    fun y => by rw [hF]
  have hint' : IntegrableOn F (CylinderRegion.finite 0 S).period volume := by
    rw [hF]; exact hint
  simp only [eT]
  rw [show (fun y => jE k H y * Real.exp (2 * δ * (CylinderRegion.finite 0 S).distance y)) = F
    from hF.symm]
  have hper : ∀ᵐ y ∂volume.restrict (CylinderRegion.finite 0 S).strip,
      F (y + planeDir 0) = F y := by
    have hT0 : (fun y : PlaneCoord => y + planeDir 0) ⁻¹' (CylinderRegion.finite 0 S).strip =
        (CylinderRegion.finite 0 S).strip := by
      ext y
      simp only [CylinderRegion.strip, mem_preimage, mem_setOf_eq, e0_apply_one]
    filter_upwards [jE_periodic_ae (CylinderRegion.isOpen_strip _) hT0 hH hg] with y hy
    have hd : (CylinderRegion.finite 0 S).distance (y + planeDir 0) =
        (CylinderRegion.finite 0 S).distance y := by
      simp only [CylinderRegion.distance, e0_apply_one]
    simp only [hF, hy, hd]
  have hbox := box_le (S := S) (F := F) hF0 hper hint' (hTe.measurableSet_image.2 hB)
    (fun z hz => by
      obtain ⟨y, hy, e⟩ := hz
      exact e ▸ hsub y hy)
  refine ⟨(hT.integrableOn_image hTe).1 hbox.1, ?_⟩
  rw [← hT.setIntegral_image_emb hTe F B]
  exact hbox.2

theorem measurableSet_period_finite (s t : ℝ) :
    MeasurableSet (CylinderRegion.finite s t).period := by
  have h0 : Continuous fun y : PlaneCoord => y 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous fun y : PlaneCoord => y 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  show MeasurableSet {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ (s ≤ y 1 ∧ y 1 ≤ t)}
  exact ((isClosed_le continuous_const h0).measurableSet).inter
    (((isOpen_lt h0 continuous_const).measurableSet).inter
      ((isClosed_le continuous_const h1).measurableSet.inter
        (isClosed_le h1 continuous_const).measurableSet))

/-! ### A long neck degenerating to two ends -/

theorem neck_to_ends {k : ℕ} {δ M : ℝ} (hδ : 0 < δ) {a : ℂ} (ha : a ≠ 0) (hL : 4 < length a)
    (cut : SmoothCutoff) (hM : ∀ m ≤ k, ∀ x, |iteratedDeriv m cut.b x| ≤ M)
    {f : Bool → PlaneCoord → ι → ℝ}
    (hper : ∀ b, ∀ y ∈ wide a, f b (y + planeDir 0) = f b y)
    (hseam : ∀ y ∈ wide a, f false y = f true (seam a y))
    {v : ι → ℝ} {r : ℝ} (h : CylSq true k δ a f v r) :
    ∃ (g : Bool → PlaneCoord → ι → ℝ) (c : ι → ℝ) (r' : ℝ),
      (∀ b, ∀ y ∈ wide (0 : ℂ), g b (y + planeDir 0) = g b y) ∧
      (∀ b, ∀ y ∈ wide (0 : ℂ), y 1 < 1 → g b y = f b y) ∧
      (∀ b, ∀ y ∈ wide (0 : ℂ), y 1 ≤ 3 * length a - 1 → g b y = f b y) ∧
      CylSq true k δ 0 g c r' ∧ r' ≤ (2 + 5 * leibC k M * Real.exp (4 * δ)) * r := by
  set L := length a with hLdef
  simp only [CylSq, if_neg ha, ↓reduceIte] at h
  obtain ⟨c, hcont, -, hconst, hnorm⟩ := h
  have hcontb : ∀ b, ContinuousOn (f b) {y | valid a (y 1)} := by
    intro b
    cases b
    · have hmaps : MapsTo (seam a) {y | valid a (y 1)} {y | valid a (y 1)} := by
        intro y hy
        have h1 : 0 ≤ y 1 := hy.1
        have h2 : y 1 ≤ 6 * L := hy.2.resolve_left ha
        refine ⟨?_, Or.inr ?_⟩ <;> rw [seam_apply_one', ← hLdef] <;> linarith
      have hsc : Continuous (seam a) := by
        have e : seam a = fun y : PlaneCoord => !₂[twist a, 6 * L] - y := by
          funext y
          refine plane_ext ?_ ?_
          · rw [seam_apply_zero']; simp
          · rw [seam_apply_one', ← hLdef]; simp
        rw [e]
        exact continuous_const.sub continuous_id
      refine (hcont.comp hsc.continuousOn hmaps).congr fun y hy => ?_
      have h1 : 0 ≤ y 1 := hy.1
      have h2 : y 1 ≤ 6 * L := hy.2.resolve_left ha
      exact hseam y ⟨by linarith, Or.inr (by rw [← hLdef]; linarith)⟩
    · exact hcont
  have hnorm' : HasPieceNormSq (CylinderRegion.finite 0 (6 * L)) 0 k δ c (f true) r := hnorm
  obtain ⟨H, hH, hint, hr⟩ := piece_elim hnorm'
  set N := CylinderRegion.finite 0 (6 * L) with hN
  set F : PlaneCoord → ℝ := fun y => jE k H y * Real.exp (2 * δ * N.distance y) with hF
  set χ := prof cut.b (3 * L) with hχ
  have hχs : ContDiff ℝ ∞ χ := contDiff_prof cut.smooth _
  have hχ1 : ∀ y : PlaneCoord, y 1 ≤ 3 * L - 1 → χ y = 1 :=
    fun y hy => cut.left _ (by linarith)
  have hχ0 : ∀ y : PlaneCoord, 3 * L + 1 ≤ y 1 → χ y = 0 :=
    fun y hy => cut.right _ (by linarith)
  have hχper : ∀ y : PlaneCoord, χ (y + planeDir 0) = χ y := fun y => by
    simp only [hχ, prof, e0_apply_one]
  have hmem : ∀ y : PlaneCoord, -1/4 < y 1 → y 1 < 3 * L + 2 → y ∈ wide a :=
    fun y h1 h2 => ⟨h1, Or.inr (by rw [← hLdef]; linarith)⟩
  set g : Bool → PlaneCoord → ι → ℝ := fun b y => χ y • (f b y - c) + c with hg
  have hgc : ∀ b (y : PlaneCoord), 3 * L + 1 ≤ y 1 → g b y = c := fun b y hy => by
    simp only [hg, hχ0 y hy, zero_smul, zero_add]
  have hgper : ∀ b, ∀ y ∈ wide (0 : ℂ), g b (y + planeDir 0) = g b y := by
    intro b y hy
    by_cases h1 : 3 * L + 1 ≤ y 1
    · rw [hgc b y h1, hgc b _ (by rw [e0_apply_one]; exact h1)]
    · have hym := hmem y hy.1 (by linarith [not_le.1 h1])
      simp only [hg, hχper, hper b y hym]
  have hgnear : ∀ b, ∀ y ∈ wide (0 : ℂ), y 1 < 1 → g b y = f b y := by
    intro b y _ h1
    simp only [hg, hχ1 y (by linarith), one_smul, sub_add_cancel]
  have h1c : Continuous fun z : PlaneCoord => z 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hgcont : ∀ b, ContinuousOn (g b) {y | valid (0 : ℂ) (y 1)} := by
    intro b y hy
    have hy0 : 0 ≤ y 1 := hy.1
    by_cases h1 : y 1 < 3 * L + 2
    · have hf : ContinuousWithinAt (f b) {y | valid (0 : ℂ) (y 1)} y := by
        refine (hcontb b y ⟨hy0, Or.inr (by rw [← hLdef]; linarith)⟩).mono_of_mem_nhdsWithin ?_
        have : {z : PlaneCoord | z 1 < 3 * L + 2} ∈ 𝓝 y :=
          (isOpen_lt h1c continuous_const).mem_nhds h1
        filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with z hz hz'
        have hz1 : z 1 < 3 * L + 2 := hz
        exact ⟨hz'.1, Or.inr (by rw [← hLdef]; linarith)⟩
      exact (hχs.continuous.continuousWithinAt.smul
        (hf.sub continuousWithinAt_const)).add continuousWithinAt_const
    · refine ContinuousAt.continuousWithinAt ?_
      have hev : g b =ᶠ[𝓝 y] fun _ => c := by
        have : {z : PlaneCoord | 3 * L + 1 < z 1} ∈ 𝓝 y :=
          (isOpen_lt continuous_const h1c).mem_nhds
            (show 3 * L + 1 < y 1 by linarith [not_lt.1 h1])
        filter_upwards [this] with z hz using hgc b z (le_of_lt hz)
      exact continuousAt_const.congr hev.symm
  -- the jets on the two ends
  have hUo : IsOpen N.strip := N.isOpen_strip
  set E := CylinderRegion.positive 0 with hE
  have hVo : IsOpen E.strip := E.isOpen_strip
  have hsupp : tsupport χ ∩ E.strip ⊆ N.strip := by
    intro y hy
    have h1 : y 1 ≤ 3 * L + 1 := tsupport_prof_le cut.right hy.1
    have h2 : (0 : ℝ) < y 1 := hy.2
    exact ⟨h2, by linarith⟩
  set c0 : PlaneCoord := !₂[twist a, 6 * L] with hc0
  have hc0s : ∀ y, c0 - y = seam a y := fun y => by
    refine plane_ext ?_ ?_
    · rw [seam_apply_zero']; simp [hc0]
    · rw [seam_apply_one', ← hLdef]; simp [hc0]
  have hstripwide : N.strip ⊆ wide a := fun y hy => by
    have h1 : (0 : ℝ) < y 1 := hy.1
    have h2 : y 1 < 6 * L := hy.2
    exact ⟨by linarith, Or.inr (by rw [← hLdef]; linarith)⟩
  have hrefl : HasCovJet N.strip 0 k (fun y => f false y - c) (reflJ c0 H) := by
    intro w hw
    have h1 := hasCovJet_refl hUo c0 hH w hw
    have hpre : (fun y => c0 - y) ⁻¹' N.strip = N.strip := by
      ext y
      have e : (c0 - y) 1 = 6 * L - y 1 := by rw [hc0s, seam_apply_one', ← hLdef]
      show (0 < (c0 - y) 1 ∧ (c0 - y) 1 < 6 * L) ↔ (0 < y 1 ∧ y 1 < 6 * L)
      rw [e]
      constructor <;> rintro ⟨p, q⟩ <;> constructor <;> linarith
    rw [hpre] at h1
    refine word_congr w h1 ?_ EventuallyEq.rfl
    filter_upwards [ae_restrict_mem hUo.measurableSet] with y hy
    rw [hc0s, hseam y (hstripwide hy)]
  let Hb : Bool → List (Fin 2) → PlaneCoord → ι → ℝ := fun b => bif b then H else reflJ c0 H
  have hHb : ∀ b, HasCovJet N.strip 0 k (fun y => f b y - c) (Hb b) := by
    intro b
    cases b
    exacts [hrefl, hH]
  have hjet : ∀ b, HasCovJet E.strip 0 k (fun y => g b y - c) (leibJ χ (Hb b)) := by
    intro b
    have h1 := hasCovJet_leibJ hUo hVo hχs hsupp (hHb b)
    have e : (fun (y : PlaneCoord) (i : ι) => χ y * (f b y - c) i) = fun y => g b y - c := by
      funext y i
      simp [hg]
    rwa [e] at h1
  -- integrals over the neck period
  have hF0 : ∀ y, 0 ≤ F y := fun y => mul_nonneg (jE_nonneg _ _ _) (Real.exp_pos _).le
  have hNP : MeasurableSet N.period := by
    have h0 : Continuous fun y : PlaneCoord => y 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have h1 : Continuous fun y : PlaneCoord => y 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    show MeasurableSet {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ (0 ≤ y 1 ∧ y 1 ≤ 6 * L)}
    exact ((isClosed_le continuous_const h0).measurableSet).inter
      (((isOpen_lt h0 continuous_const).measurableSet).inter
        ((isClosed_le continuous_const h1).measurableSet.inter
          (isClosed_le h1 continuous_const).measurableSet))
  set I0 := ∫ y in N.period, F y with hI0
  have hI00 : 0 ≤ I0 := integral_nonneg hF0
  have hFb : ∀ b, IntegrableOn
      (fun y => jE k (Hb b) y * Real.exp (2 * δ * N.distance y)) N.period volume ∧
      ∫ y in N.period, jE k (Hb b) y * Real.exp (2 * δ * N.distance y) ≤
        (bif b then 1 else 4) * I0 := by
    intro b
    cases b
    · have hmp : MeasurePreserving (fun y : PlaneCoord => c0 - y) volume volume :=
        Measure.measurePreserving_sub_left volume c0
      have hemb : MeasurableEmbedding (fun y : PlaneCoord => c0 - y) :=
        (Homeomorph.subLeft c0).measurableEmbedding
      have hgper' : ∀ y ∈ N.strip, (f true (y + planeDir 0) - c) = f true y - c :=
        fun y hy => by rw [hper true y (hstripwide hy)]
      have hbox := energy_box (S := 6 * L) hH hgper' hint hmp hemb hNP (fun y hy => by
        have hy0 : 0 ≤ y 0 := hy.1
        have hy1 : y 0 < 1 := hy.2.1
        have hy2 : (0 : ℝ) ≤ y 1 := hy.2.2.1
        have hy3 : y 1 ≤ 6 * L := hy.2.2.2
        have ht := abs_twist_le a
        rw [hc0s, seam_apply_zero', seam_apply_one', ← hLdef]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
      have e : ∀ y, jE k (reflJ c0 H) y * Real.exp (2 * δ * N.distance y) =
          jE k H (c0 - y) * Real.exp (2 * δ * N.distance (c0 - y)) := fun y => by
        have hd : N.distance (c0 - y) = N.distance y := by
          have e1 : (c0 - y) 1 = 6 * L - y 1 := by rw [hc0s, seam_apply_one', ← hLdef]
          show min ((c0 - y) 1 - 0) (6 * L - (c0 - y) 1) = min (y 1 - 0) (6 * L - y 1)
          rw [e1, min_comm]
          congr 1 <;> ring
        rw [jE_reflJ, hd]
      show IntegrableOn (fun y => jE k (reflJ c0 H) y * Real.exp (2 * δ * N.distance y))
          N.period volume ∧
        ∫ y in N.period, jE k (reflJ c0 H) y * Real.exp (2 * δ * N.distance y) ≤ 4 * I0
      simp only [e]
      exact hbox
    · show IntegrableOn F N.period volume ∧ ∫ y in N.period, F y ≤ 1 * I0
      exact ⟨hint, by rw [one_mul]⟩
  -- the two end pieces
  have hEP : MeasurableSet E.period := by
    have h0 : Continuous fun y : PlaneCoord => y 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have h1 : Continuous fun y : PlaneCoord => y 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    show MeasurableSet {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ (0 : ℝ) ≤ y 1}
    exact ((isClosed_le continuous_const h0).measurableSet).inter
      (((isOpen_lt h0 continuous_const).measurableSet).inter
        (isClosed_le continuous_const h1).measurableSet)
  have hend : ∀ b, ∃ s, HasPieceNormSq E 0 k δ c (g b) s ∧
      s ≤ frameNormSq c + leibC k M * Real.exp (4 * δ) * ((bif b then 1 else 4) * I0) := by
    intro b
    set Fb : PlaneCoord → ℝ := fun y => jE k (Hb b) y * Real.exp (2 * δ * N.distance y) with hFbd
    have hFb0 : ∀ y, 0 ≤ Fb y := fun y => mul_nonneg (jE_nonneg _ _ _) (Real.exp_pos _).le
    set D : PlaneCoord → ℝ := fun y => leibC k M * Real.exp (4 * δ) * N.period.indicator Fb y
      with hD
    have hDint : Integrable D volume := ((hFb b).1.integrable_indicator hNP).const_mul _
    have hC0 : 0 ≤ leibC k M * Real.exp (4 * δ) :=
      mul_nonneg (leibC_nonneg _ _) (Real.exp_pos _).le
    have hD0 : ∀ y, 0 ≤ D y := fun y =>
      mul_nonneg hC0 (indicator_nonneg (fun z _ => hFb0 z) y)
    have hle : ∀ y ∈ E.period,
        jE k (leibJ χ (Hb b)) y * Real.exp (2 * δ * E.distance y) ≤ D y := by
      intro y hy
      by_cases hs : y ∈ tsupport χ
      · have h1 : y 1 ≤ 3 * L + 1 := tsupport_prof_le cut.right hs
        have h2 : (0 : ℝ) ≤ y 1 := hy.2.2
        have hyN : y ∈ N.period := ⟨hy.1, hy.2.1, h2, by linarith⟩
        have hd : E.distance y ≤ N.distance y + 2 := by
          show y 1 - 0 ≤ min (y 1 - 0) (6 * L - y 1) + 2
          rw [sub_zero, ← min_add_add_right]
          exact le_min (by linarith) (by linarith)
        have he : Real.exp (2 * δ * E.distance y) ≤
            Real.exp (4 * δ) * Real.exp (2 * δ * N.distance y) := by
          rw [← Real.exp_add, Real.exp_le_exp]
          nlinarith [mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ 2 * δ)]
        have hj := jE_leibJ_le (DB_prof cut.smooth hM (3 * L)) (Hb b) y
        refine (mul_le_mul hj he (Real.exp_pos _).le
          (mul_nonneg (leibC_nonneg _ _) (jE_nonneg _ _ _))).trans (le_of_eq ?_)
        simp only [hD, indicator_of_mem hyN, hFbd]
        ring
      · rw [jE_leibJ_zero _ hs, zero_mul]
        exact hD0 y
    have hmeas : AEStronglyMeasurable
        (fun y => jE k (leibJ χ (Hb b)) y * Real.exp (2 * δ * E.distance y))
        (volume.restrict E.period) := by
      have h1 : AEStronglyMeasurable (jE k (leibJ χ (Hb b))) (volume.restrict E.strip) := by
        refine jE_aesm (fun i => ?_) (hjet b)
        have hsub : E.strip ⊆ {y | valid (0 : ℂ) (y 1)} := fun y hy =>
          ⟨le_of_lt (show (0 : ℝ) < y 1 from hy), Or.inl rfl⟩
        exact (((continuous_apply i).comp_continuousOn
          (((hgcont b).mono hsub).sub continuousOn_const)).aestronglyMeasurable
          hVo.measurableSet)
      have h2 : AEStronglyMeasurable (jE k (leibJ χ (Hb b))) (volume.restrict E.period) := by
        rw [restrict_period_eq]
        exact h1.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
      exact h2.mul (Real.continuous_exp.comp
        (continuous_const.mul E.continuous_distance)).aestronglyMeasurable
    have hbound : ∀ᵐ y ∂volume.restrict E.period,
        ‖jE k (leibJ χ (Hb b)) y * Real.exp (2 * δ * E.distance y)‖ ≤ D y := by
      filter_upwards [ae_restrict_mem hEP] with y hy
      rw [Real.norm_of_nonneg (mul_nonneg (jE_nonneg _ _ _) (Real.exp_pos _).le)]
      exact hle y hy
    have hi : IntegrableOn
        (fun y => jE k (leibJ χ (Hb b)) y * Real.exp (2 * δ * E.distance y)) E.period volume :=
      Integrable.mono' hDint.integrableOn hmeas hbound
    refine ⟨_, piece_intro (hjet b) hi, add_le_add le_rfl ?_⟩
    calc ∫ y in E.period, jE k (leibJ χ (Hb b)) y * Real.exp (2 * δ * E.distance y)
        ≤ ∫ y in E.period, D y :=
          setIntegral_mono_on hi hDint.integrableOn hEP hle
      _ ≤ ∫ y, D y := setIntegral_le_integral hDint (Eventually.of_forall hD0)
      _ = leibC k M * Real.exp (4 * δ) * ∫ y in N.period, Fb y := by
        rw [hD, integral_mul_left, integral_indicator hNP]
      _ ≤ leibC k M * Real.exp (4 * δ) * ((bif b then 1 else 4) * I0) :=
        mul_le_mul_of_nonneg_left (hFb b).2 hC0
  obtain ⟨s1, hs1, hb1⟩ := hend true
  obtain ⟨s2, hs2, hb2⟩ := hend false
  have hpiece : ∀ b s, HasPieceNormSq E 0 k δ c (g b) s →
      ContinuousOn (g b) {y | valid (0 : ℂ) (y 1)} ∧ IsPeriodicIn E (g b) ∧
        PieceKind.IsConstant .bubbleEnd (g b) c ∧ HasPieceNormSq E 0 k δ c (g b) s := by
    intro b s hs
    refine ⟨hgcont b, ?_, ?_, hs⟩
    · show ∀ᵐ y ∂volume.restrict E.strip, g b (y + planeDir 0) = g b y
      filter_upwards [ae_restrict_mem hVo.measurableSet] with y hy
      have h1 : (0 : ℝ) < y 1 := hy
      exact hgper b y ⟨by linarith, Or.inl rfl⟩
    · intro ε hε
      refine ⟨3 * L + 1, fun y _ hy => ?_⟩
      rw [hgc b y hy, sub_self, norm_zero]
      exact hε
  refine ⟨g, c, s1 + s2, hgper, hgnear,
    fun b y _ h1 => by simp only [hg, hχ1 y h1, one_smul, sub_add_cancel], ?_, ?_⟩
  · simp only [CylSq, ↓reduceIte]
    exact ⟨s1, s2, hpiece true s1 hs1, hpiece false s2 hs2, rfl⟩
  · simp only [cond_true, cond_false, one_mul] at hb1 hb2
    have hc0' : 0 ≤ frameNormSq c := frameNormSq_nonneg' c
    have hC0 : 0 ≤ leibC k M * Real.exp (4 * δ) :=
      mul_nonneg (leibC_nonneg _ _) (Real.exp_pos _).le
    have hr' : r = frameNormSq c + I0 := hr
    rw [hr']
    nlinarith [mul_nonneg hC0 hc0']

/-! ### A neck whose length changes slightly -/

set_option maxHeartbeats 1000000 in
theorem neck_to_neck {k : ℕ} {δ M A : ℝ} (hδ : 0 < δ) {a a' : ℂ} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (hL : 4 < length a) (hL' : 4 < length a') (hLL : |length a - length a'| ≤ 1/3)
    (cut : SmoothCutoff) (hM : ∀ m ≤ k, ∀ x, |iteratedDeriv m cut.b x| ≤ M)
    (hM' : ∀ m ≤ k, ∀ x, |iteratedDeriv m (fun t => 1 - cut.b t) x| ≤ M)
    {f : Bool → PlaneCoord → ι → ℝ}
    (hper : ∀ b, ∀ y ∈ wide a, f b (y + planeDir 0) = f b y)
    (hseam : ∀ y ∈ wide a, f false y = f true (seam a y))
    {v : ι → ℝ} {r : ℝ} (h : CylSq true k δ a f v r)
    (hA : ∀ c, PieceKind.IsConstant (.bubbleNeck (length a)) (f true) c →
      ∀ y : PlaneCoord, valid a (y 1) →
        ‖f true y - c‖ ≤ A * Real.exp (-δ * min (y 1) (6 * length a - y 1))) :
    ∃ (g : Bool → PlaneCoord → ι → ℝ) (c' : ι → ℝ) (r' : ℝ),
      (∀ b, ∀ y ∈ wide a', g b (y + planeDir 0) = g b y) ∧
      (∀ b, ∀ y ∈ wide a', g b y = g (!b) (seam a' y)) ∧
      (∀ b, ∀ y ∈ wide a', y 1 < 1 → g b y = f b y) ∧
      (∀ y ∈ wide a', g true y = prof cut.b (3 * length a' + 2) y • f true y +
        (1 - prof cut.b (3 * length a' + 2) y) •
          f true (y + !₂[twist a - twist a', 6 * (length a - length a')])) ∧
      CylSq true k δ a' g c' r' ∧
      r' ≤ (2 + 20 * leibC k M * Real.exp (4 * δ)) * r +
        2 * Fintype.card ι * (1 + Real.exp (4 * δ) / δ) * A ^ 2 := by
  set L := length a with hLdef
  set L' := length a' with hL'def
  have hLL1 : L - L' ≤ 1/3 := (le_abs_self _).trans hLL
  have hLL2 : -(1/3) ≤ L - L' := by have := neg_abs_le (L - L'); linarith
  simp only [CylSq, if_neg ha, ↓reduceIte] at h
  obtain ⟨c, hcont, -, hconst, hnorm⟩ := h
  have hnorm' : HasPieceNormSq (CylinderRegion.finite 0 (6 * L)) 0 k δ c (f true) r := hnorm
  obtain ⟨H, hH, hint, hr⟩ := piece_elim hnorm'
  set N := CylinderRegion.finite 0 (6 * L) with hN
  set N' := CylinderRegion.finite 0 (6 * L') with hN'
  set F : PlaneCoord → ℝ := fun y => jE k H y * Real.exp (2 * δ * N.distance y) with hF
  have hF0 : ∀ y, 0 ≤ F y := fun y => mul_nonneg (jE_nonneg _ _ _) (Real.exp_pos _).le
  set χ := prof cut.b (3 * L' + 2) with hχ
  set ψ := prof (fun t => 1 - cut.b t) (3 * L' + 2) with hψ
  have hψχ : ∀ y, ψ y = 1 - χ y := fun y => rfl
  have hχs : ContDiff ℝ ∞ χ := contDiff_prof cut.smooth _
  have hψs : ContDiff ℝ ∞ ψ := contDiff_prof (contDiff_const.sub cut.smooth) _
  have hχ1 : ∀ y : PlaneCoord, y 1 ≤ 3 * L' + 1 → χ y = 1 :=
    fun y hy => cut.left _ (by linarith)
  have hχ0 : ∀ y : PlaneCoord, 3 * L' + 3 ≤ y 1 → χ y = 0 :=
    fun y hy => cut.right _ (by linarith)
  have hχper : ∀ y : PlaneCoord, χ (y + planeDir 0) = χ y := fun y => by
    simp only [hχ, prof, e0_apply_one]
  set τ : PlaneCoord := !₂[twist a - twist a', 6 * (L - L')] with hτ
  have hτ0 : ∀ y : PlaneCoord, (y + τ) 0 = y 0 + (twist a - twist a') := fun y => by simp [hτ]
  have hτ1 : ∀ y : PlaneCoord, (y + τ) 1 = y 1 + 6 * (L - L') := fun y => by simp [hτ]
  have hmem : ∀ y : PlaneCoord, -1/4 < y 1 → y 1 < 3 * L' + 4 → y ∈ wide a :=
    fun y h1 h2 => ⟨h1, Or.inr (by rw [← hLdef]; linarith)⟩
  have hmemT : ∀ y ∈ wide a', 3 * L' + 1/2 < y 1 → y + τ ∈ wide a := by
    intro y hy h1
    have h2 : y 1 < 6 * L' + 1/4 := by
      rcases hy.2 with h | h
      · exact absurd h ha'
      · rwa [← hL'def] at h
    refine ⟨?_, Or.inr ?_⟩
    · rw [hτ1]; linarith
    · rw [hτ1, ← hLdef]; linarith
  set gT : PlaneCoord → ι → ℝ := fun y => χ y • f true y + (1 - χ y) • f true (y + τ) with hgt
  have hgt1 : ∀ y : PlaneCoord, y 1 ≤ 3 * L' + 1 → gT y = f true y := fun y hy => by
    simp only [hgt, hχ1 y hy, one_smul, sub_self, zero_smul, add_zero]
  have hgt0 : ∀ y : PlaneCoord, 3 * L' + 3 ≤ y 1 → gT y = f true (y + τ) := fun y hy => by
    simp only [hgt, hχ0 y hy, zero_smul, zero_add, sub_zero, one_smul]
  have hgtper : ∀ y ∈ wide a', gT (y + planeDir 0) = gT y := by
    intro y hy
    have h1 : χ y • f true (y + planeDir 0) = χ y • f true y := by
      by_cases hc : 3 * L' + 3 ≤ y 1
      · rw [hχ0 y hc, zero_smul, zero_smul]
      · rw [hper true y (hmem y hy.1 (by linarith [not_le.1 hc]))]
    have h2 : (1 - χ y) • f true (y + planeDir 0 + τ) = (1 - χ y) • f true (y + τ) := by
      by_cases hc : y 1 ≤ 3 * L' + 1
      · rw [hχ1 y hc, sub_self, zero_smul, zero_smul]
      · rw [add_right_comm, hper true (y + τ) (hmemT y hy (by linarith [not_le.1 hc]))]
    simp only [hgt, hχper, h1, h2]
  have h1c : Continuous fun z : PlaneCoord => z 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hgtcont : ContinuousOn gT {y | valid a' (y 1)} := by
    intro y hy
    have hy0 : 0 ≤ y 1 := hy.1
    have hy6 : y 1 ≤ 6 * L' := hy.2.resolve_left ha'
    have c1 : ContinuousWithinAt (fun z => χ z • f true z) {y | valid a' (y 1)} y := by
      by_cases h1 : y 1 < 3 * L' + 4
      · have hf : ContinuousWithinAt (f true) {y | valid a' (y 1)} y := by
          refine (hcont y ⟨hy0, Or.inr (by rw [← hLdef]; linarith)⟩).mono_of_mem_nhdsWithin ?_
          have : {z : PlaneCoord | z 1 < 3 * L' + 4} ∈ 𝓝 y :=
            (isOpen_lt h1c continuous_const).mem_nhds h1
          filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with z hz hz'
          have hz1 : z 1 < 3 * L' + 4 := hz
          exact ⟨hz'.1, Or.inr (by rw [← hLdef]; linarith)⟩
        exact hχs.continuous.continuousWithinAt.smul hf
      · refine ContinuousAt.continuousWithinAt ?_
        have hev : (fun z => χ z • f true z) =ᶠ[𝓝 y] fun _ => 0 := by
          have : {z : PlaneCoord | 3 * L' + 3 < z 1} ∈ 𝓝 y :=
            (isOpen_lt continuous_const h1c).mem_nhds
              (show 3 * L' + 3 < y 1 by linarith [not_lt.1 h1])
          filter_upwards [this] with z hz
          rw [hχ0 z (le_of_lt hz), zero_smul]
        exact continuousAt_const.congr hev.symm
    have c2 : ContinuousWithinAt (fun z => (1 - χ z) • f true (z + τ))
        {y | valid a' (y 1)} y := by
      by_cases h1 : 3 * L' + 1/2 < y 1
      · have hmaps : ∀ z : PlaneCoord, valid a' (z 1) → 3 * L' + 1/2 < z 1 →
            valid a ((z + τ) 1) := by
          intro z hz hz1
          have hz6 : z 1 ≤ 6 * L' := hz.2.resolve_left ha'
          refine ⟨?_, Or.inr ?_⟩ <;> rw [hτ1]
          · linarith
          · rw [← hLdef]; linarith
        have hf : ContinuousWithinAt (fun z => f true (z + τ)) {y | valid a' (y 1)} y := by
          have hU : {z : PlaneCoord | 3 * L' + 1/2 < z 1} ∈ 𝓝 y :=
            (isOpen_lt continuous_const h1c).mem_nhds h1
          refine (continuousWithinAt_inter hU).1 ?_
          exact (hcont (y + τ) (hmaps y hy h1)).comp
            (f := fun z : PlaneCoord => z + τ)
            (continuous_id.add continuous_const).continuousWithinAt
            (fun z hz => hmaps z hz.1 hz.2)
        exact (continuousWithinAt_const.sub hχs.continuous.continuousWithinAt).smul hf
      · refine ContinuousAt.continuousWithinAt ?_
        have hev : (fun z => (1 - χ z) • f true (z + τ)) =ᶠ[𝓝 y] fun _ => 0 := by
          have : {z : PlaneCoord | z 1 < 3 * L' + 1} ∈ 𝓝 y :=
            (isOpen_lt h1c continuous_const).mem_nhds
              (show y 1 < 3 * L' + 1 by linarith [not_lt.1 h1])
          filter_upwards [this] with z hz
          rw [hχ1 z (le_of_lt hz), sub_self, zero_smul]
        exact continuousAt_const.congr hev.symm
    exact c1.add c2
  set g : Bool → PlaneCoord → ι → ℝ := fun b y => bif b then gT y else gT (seam a' y) with hg
  have hgper : ∀ b, ∀ y ∈ wide a', g b (y + planeDir 0) = g b y := by
    intro b y hy
    cases b
    · show gT (seam a' (y + planeDir 0)) = gT (seam a' y)
      have hz : seam a' (y + planeDir 0) + planeDir 0 = seam a' y := by
        refine plane_ext ?_ ?_
        · have e : ∀ z : PlaneCoord, (z + planeDir 0) 0 = z 0 + 1 := fun z => by
            simp [planeDir]
          rw [e, seam_apply_zero', seam_apply_zero', e]
          ring
        · rw [e0_apply_one, seam_apply_one', seam_apply_one', e0_apply_one]
      have hzm : seam a' (y + planeDir 0) ∈ wide a' := by
        have hy' : y + planeDir 0 ∈ wide a' := by
          simpa only [wide, mem_setOf_eq, e0_apply_one] using hy
        exact seam_mem_wide ha' hy'
      rw [← hz, hgtper _ hzm]
    · exact hgtper y hy
  have hgseam : ∀ b, ∀ y ∈ wide a', g b y = g (!b) (seam a' y) := by
    intro b y _
    cases b
    · rfl
    · show gT y = gT (seam a' (seam a' y))
      rw [seam_seam]
  have hgnear : ∀ b, ∀ y ∈ wide a', y 1 < 1 → g b y = f b y := by
    intro b y hy h1
    cases b
    · show gT (seam a' y) = f false y
      have hs1 : seam a' y 1 = 6 * L' - y 1 := by rw [seam_apply_one', ← hL'def]
      rw [hgt0 _ (by rw [hs1]; linarith)]
      have hsT : seam a' y + τ = seam a y := by
        refine plane_ext ?_ ?_
        · rw [hτ0, seam_apply_zero', seam_apply_zero']; ring
        · rw [hτ1, hs1, seam_apply_one', ← hLdef]; ring
      have hya : y ∈ wide a := hmem y hy.1 (by linarith)
      rw [hsT, hseam y hya]
    · exact hgt1 y (by linarith)
  -- the circle averages
  have hline : ∀ s : ℝ, ∀ t : ℝ, (!₂[t, s] : PlaneCoord) 1 = s := fun s t => by simp
  have hcirc : ∀ s : ℝ, 0 ≤ s → s ≤ 6 * L →
      IntegrableOn (fun t : ℝ => f true !₂[t, s]) (Ioc 0 1) volume := by
    intro s h1 h2
    have hc : Continuous fun t : ℝ => (!₂[t, s] : PlaneCoord) := by
      have e : (fun t : ℝ => (!₂[t, s] : PlaneCoord)) =
          fun t => !₂[0, s] + t • planeDir 0 := by
        funext t
        refine plane_ext ?_ ?_ <;> simp [planeDir]
      rw [e]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hcf : Continuous fun t : ℝ => f true !₂[t, s] :=
      hcont.comp_continuous hc fun t =>
        ⟨by rw [hline]; exact h1, Or.inr (by rw [hline, ← hLdef]; exact h2)⟩
    exact (hcf.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  set c' : ι → ℝ := ∫ t in Ioc (0 : ℝ) 1, f true !₂[t, 3 * L'] with hc'
  have hgline : ∀ t : ℝ, gT !₂[t, 3 * L'] = f true !₂[t, 3 * L'] :=
    fun t => hgt1 _ (by rw [hline]; linarith)
  obtain ⟨hcpos, hci, hceq⟩ := hconst
  have hA0 : 0 ≤ A := by
    have h1 := hA c ⟨hcpos, hci, hceq⟩ !₂[0, 0] (by
      refine ⟨?_, Or.inr ?_⟩ <;> rw [hline] <;> linarith)
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) (Real.exp_pos _)
  have hdiff : ‖c' - c‖ ≤ A * Real.exp (-δ * (3 * L - 1)) := by
    have hi := hcirc (3 * L') (by linarith) (by linarith)
    have e : c' - c = ∫ t in Ioc (0 : ℝ) 1, (f true !₂[t, 3 * L'] - c) := by
      rw [integral_sub hi (integrable_const c)]
      simp [hc']
    have hb : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
        ‖f true !₂[t, 3 * L'] - c‖ ≤ A * Real.exp (-δ * (3 * L - 1)) := by
      refine Eventually.of_forall fun t => ?_
      have h1 := hA c ⟨hcpos, hci, hceq⟩ !₂[t, 3 * L'] (by
        refine ⟨?_, Or.inr ?_⟩ <;> rw [hline] <;> linarith)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hA0)
      rw [Real.exp_le_exp, hline]
      have h2 : 3 * L - 1 ≤ min (3 * L') (6 * L - 3 * L') :=
        le_min (by linarith) (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left h2 hδ.le]
    rw [e]
    refine (norm_integral_le_of_norm_le_const hb).trans (le_of_eq ?_)
    simp [Measure.restrict_apply_univ, Real.volume_Ioc]
  -- the jets of the glued field on the new neck
  have hUo : IsOpen N.strip := N.isOpen_strip
  have hVo : IsOpen N'.strip := N'.isOpen_strip
  have hU'o : IsOpen ((fun y : PlaneCoord => y + τ) ⁻¹' N.strip) :=
    hUo.preimage (continuous_id.add continuous_const)
  have hstripwide : N.strip ⊆ wide a := fun y hy => by
    have h1 : (0 : ℝ) < y 1 := hy.1
    have h2 : y 1 < 6 * L := hy.2
    exact ⟨by linarith, Or.inr (by rw [← hLdef]; linarith)⟩
  have hstrip' : N'.strip ⊆ wide a' := fun y hy => by
    have h1 : (0 : ℝ) < y 1 := hy.1
    have h2 : y 1 < 6 * L' := hy.2
    exact ⟨by linarith, Or.inr (by rw [← hL'def]; linarith)⟩
  have hstripv : N'.strip ⊆ {y | valid a' (y 1)} := fun y hy => by
    have h1 : (0 : ℝ) < y 1 := hy.1
    have h2 : y 1 < 6 * L' := hy.2
    exact ⟨h1.le, Or.inr (by rw [← hL'def]; exact h2.le)⟩
  have hsupp1 : tsupport χ ∩ N'.strip ⊆ N.strip := by
    intro y hy
    have h1 : y 1 ≤ 3 * L' + 2 + 1 := tsupport_prof_le cut.right hy.1
    have h2 : (0 : ℝ) < y 1 := hy.2.1
    exact ⟨h2, show y 1 < 6 * L by linarith⟩
  have hψleft : ∀ x : ℝ, x ≤ -1 → 1 - cut.b x = 0 := fun x hx => by
    rw [cut.left x hx, sub_self]
  have hsupp2 : tsupport ψ ∩ N'.strip ⊆ (fun y : PlaneCoord => y + τ) ⁻¹' N.strip := by
    intro y hy
    have h1 : 3 * L' + 2 - 1 ≤ y 1 := tsupport_prof_ge hψleft hy.1
    have h3 : y 1 < 6 * L' := hy.2.2
    show 0 < (y + τ) 1 ∧ (y + τ) 1 < 6 * L
    rw [hτ1]
    exact ⟨by linarith, by linarith⟩
  have hK1 := hasCovJet_leibJ hUo hVo hχs hsupp1 hH
  have hK2 := hasCovJet_leibJ hU'o hVo hψs hsupp2 (hasCovJet_shift hUo τ hH)
  have hK3 := hasCovJet_const hVo (c - c') k
  have hsum := hasCovJet_add hVo (hasCovJet_add hVo hK1 hK2) hK3
  set K : List (Fin 2) → PlaneCoord → ι → ℝ := fun w y i =>
    leibJ χ H w y i + leibJ ψ (shiftJ τ H) w y i + constJ (c - c') w y i with hK
  have hjet : HasCovJet N'.strip 0 k (fun y => gT y - c') K := by
    have e : (fun (y : PlaneCoord) (i : ι) => χ y * (f true y - c) i +
        ψ y * (f true (y + τ) - c) i + (c - c') i) = fun y => gT y - c' := by
      funext y i
      simp only [hgt, hψχ, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [← e]
    exact hsum
  -- the energy estimate
  set M1 := leibC k M with hM1
  have hM10 : 0 ≤ M1 := leibC_nonneg _ _
  have hDB1 : DB k χ M := DB_prof cut.smooth hM _
  have hDB2 : DB k ψ M := DB_prof (contDiff_const.sub cut.smooth) hM' _
  set e4 := Real.exp (4 * δ) with he4
  have he40 : 0 < e4 := Real.exp_pos _
  set w' : PlaneCoord → ℝ := fun y => Real.exp (2 * δ * N'.distance y) with hw'
  have hNP : MeasurableSet N.period := measurableSet_period_finite _ _
  have hNP' : MeasurableSet N'.period := measurableSet_period_finite _ _
  set B : Set PlaneCoord := N'.period ∩ {y | 3 * L' + 1 ≤ y 1} with hBd
  have hB : MeasurableSet B := hNP'.inter
    (isClosed_le continuous_const h1c).measurableSet
  set I0 := ∫ y in N.period, F y with hI0
  have hI00 : 0 ≤ I0 := integral_nonneg hF0
  have hbox := energy_box (S := 6 * L) (δ := δ) (k := k) hH
    (fun y hy => show f true (y + planeDir 0) - c = f true y - c by
      rw [hper true y (hstripwide hy)])
    hint (T := fun y => y + τ) (measurePreserving_add_right volume τ)
    (Homeomorph.addRight τ).measurableEmbedding hB (fun y hy => by
      have hy0 : 0 ≤ y 0 := hy.1.1
      have hy1 : y 0 < 1 := hy.1.2.1
      have hy3 : y 1 ≤ 6 * L' := hy.1.2.2.2
      have hy4 : 3 * L' + 1 ≤ y 1 := hy.2
      have t1 := abs_twist_le a
      have t2 := abs_twist_le a'
      show -2 ≤ (y + τ) 0 ∧ (y + τ) 0 < 2 ∧ 0 ≤ (y + τ) 1 ∧ (y + τ) 1 ≤ 6 * L
      rw [hτ0, hτ1]
      exact ⟨by linarith [t1.1, t2.2], by linarith [t1.2, t2.1], by linarith, by linarith⟩)
  obtain ⟨hwi, hwb⟩ := integral_neck_weight (δ := δ) (S := 6 * L') hδ (by linarith)
  set Q := frameNormSq (c - c') with hQ
  have hQ0 : 0 ≤ Q := frameNormSq_nonneg' _
  set D : PlaneCoord → ℝ := fun y =>
    4 * M1 * e4 * N.period.indicator F y +
      4 * M1 * e4 * B.indicator (fun z => F (z + τ)) y +
      2 * Q * N'.period.indicator w' y with hD
  have hD1 : Integrable (N.period.indicator F) volume := hint.integrable_indicator hNP
  have hD2 : Integrable (B.indicator fun z => F (z + τ)) volume := hbox.1.integrable_indicator hB
  have hD3 : Integrable (N'.period.indicator w') volume := hwi.integrable_indicator hNP'
  have hDint : Integrable D volume :=
    ((hD1.const_mul _).add (hD2.const_mul _)).add (hD3.const_mul _)
  have hF1 : ∀ y, 0 ≤ N.period.indicator F y := fun y => indicator_nonneg (fun z _ => hF0 z) y
  have hF2 : ∀ y, 0 ≤ B.indicator (fun z => F (z + τ)) y :=
    fun y => indicator_nonneg (fun z _ => hF0 _) y
  have hF3 : ∀ y, 0 ≤ N'.period.indicator w' y :=
    fun y => indicator_nonneg (fun z _ => (Real.exp_pos _).le) y
  have hD0 : ∀ y, 0 ≤ D y := fun y => by
    have p1 : (0 : ℝ) ≤ 4 * M1 * e4 := by positivity
    exact add_nonneg (add_nonneg (mul_nonneg p1 (hF1 y)) (mul_nonneg p1 (hF2 y)))
      (mul_nonneg (by positivity) (hF3 y))
  have hle : ∀ y ∈ N'.period, jE k K y * w' y ≤ D y := by
    intro y hy
    have hy0 : 0 ≤ y 0 := hy.1
    have hy1 : y 0 < 1 := hy.2.1
    have hy2 : (0 : ℝ) ≤ y 1 := hy.2.2.1
    have hy3 : y 1 ≤ 6 * L' := hy.2.2.2
    have hw0 : 0 ≤ w' y := (Real.exp_pos _).le
    have hsplit : jE k K y ≤ 4 * jE k (leibJ χ H) y + 4 * jE k (leibJ ψ (shiftJ τ H)) y +
        2 * jE k (constJ (c - c')) y := by
      have p1 : jE k K y ≤ 2 * (jE k (fun w y i =>
          leibJ χ H w y i + leibJ ψ (shiftJ τ H) w y i) y + jE k (constJ (c - c')) y) :=
        jE_add_le k (fun w y i => leibJ χ H w y i + leibJ ψ (shiftJ τ H) w y i)
          (constJ (c - c')) y
      have p2 := jE_add_le k (leibJ χ H) (leibJ ψ (shiftJ τ H)) y
      linarith
    have t1 : jE k (leibJ χ H) y * w' y ≤ M1 * e4 * N.period.indicator F y := by
      by_cases hs : y ∈ tsupport χ
      · have h1 : y 1 ≤ 3 * L' + 2 + 1 := tsupport_prof_le cut.right hs
        have hyN : y ∈ N.period := ⟨hy0, hy1, hy2, show y 1 ≤ 6 * L by linarith⟩
        have hd : N'.distance y ≤ N.distance y + 2 := by
          show min (y 1 - 0) (6 * L' - y 1) ≤ min (y 1 - 0) (6 * L - y 1) + 2
          rw [← min_add_add_right]
          exact le_min ((min_le_left _ _).trans (by linarith))
            ((min_le_right _ _).trans (by linarith))
        have he : w' y ≤ e4 * Real.exp (2 * δ * N.distance y) := by
          rw [hw', he4, ← Real.exp_add, Real.exp_le_exp]
          nlinarith [mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ 2 * δ)]
        refine (mul_le_mul (jE_leibJ_le hDB1 H y) he hw0
          (mul_nonneg hM10 (jE_nonneg _ _ _))).trans (le_of_eq ?_)
        rw [indicator_of_mem hyN]
        simp only [hF, hM1]
        ring
      · rw [jE_leibJ_zero _ hs, zero_mul]
        exact mul_nonneg (mul_nonneg hM10 he40.le) (hF1 y)
    have t2 : jE k (leibJ ψ (shiftJ τ H)) y * w' y ≤
        M1 * e4 * B.indicator (fun z => F (z + τ)) y := by
      by_cases hs : y ∈ tsupport ψ
      · have h1 : 3 * L' + 2 - 1 ≤ y 1 := tsupport_prof_ge hψleft hs
        have hyB : y ∈ B := ⟨hy, show 3 * L' + 1 ≤ y 1 by linarith⟩
        have hd : N'.distance y ≤ N.distance (y + τ) + 2 := by
          show min (y 1 - 0) (6 * L' - y 1) ≤
            min ((y + τ) 1 - 0) (6 * L - (y + τ) 1) + 2
          rw [← min_add_add_right, hτ1]
          exact le_min ((min_le_left _ _).trans (by linarith))
            ((min_le_right _ _).trans (by linarith))
        have he : w' y ≤ e4 * Real.exp (2 * δ * N.distance (y + τ)) := by
          rw [hw', he4, ← Real.exp_add, Real.exp_le_exp]
          nlinarith [mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ 2 * δ)]
        have hj := jE_leibJ_le hDB2 (shiftJ τ H) y
        rw [jE_shiftJ] at hj
        refine (mul_le_mul hj he hw0 (mul_nonneg hM10 (jE_nonneg _ _ _))).trans (le_of_eq ?_)
        rw [indicator_of_mem hyB]
        simp only [hF, hM1]
        ring
      · rw [jE_leibJ_zero _ hs, zero_mul]
        exact mul_nonneg (mul_nonneg hM10 he40.le) (hF2 y)
    have t3 : jE k (constJ (c - c')) y * w' y = Q * N'.period.indicator w' y := by
      rw [jE_constJ, indicator_of_mem hy]
    calc jE k K y * w' y
        ≤ (4 * jE k (leibJ χ H) y + 4 * jE k (leibJ ψ (shiftJ τ H)) y +
            2 * jE k (constJ (c - c')) y) * w' y := mul_le_mul_of_nonneg_right hsplit hw0
      _ = 4 * (jE k (leibJ χ H) y * w' y) + 4 * (jE k (leibJ ψ (shiftJ τ H)) y * w' y) +
            2 * (jE k (constJ (c - c')) y * w' y) := by ring
      _ ≤ 4 * (M1 * e4 * N.period.indicator F y) +
            4 * (M1 * e4 * B.indicator (fun z => F (z + τ)) y) +
            2 * (Q * N'.period.indicator w' y) := by
          rw [t3]
          exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left t1 (by norm_num))
            (mul_le_mul_of_nonneg_left t2 (by norm_num))) le_rfl
      _ = D y := by simp only [hD]; ring
  have hmeas : AEStronglyMeasurable (fun y => jE k K y * w' y) (volume.restrict N'.period) := by
    have p1 : AEStronglyMeasurable (jE k K) (volume.restrict N'.strip) := by
      refine jE_aesm (fun i => ?_) hjet
      exact (((continuous_apply i).comp_continuousOn
        ((hgtcont.mono hstripv).sub continuousOn_const)).aestronglyMeasurable
        hVo.measurableSet)
    have p2 : AEStronglyMeasurable (jE k K) (volume.restrict N'.period) := by
      rw [restrict_period_eq]
      exact p1.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
    exact p2.mul (Real.continuous_exp.comp
      (continuous_const.mul N'.continuous_distance)).aestronglyMeasurable
  have hi : IntegrableOn (fun y => jE k K y * w' y) N'.period volume := by
    refine Integrable.mono' hDint.integrableOn hmeas ?_
    filter_upwards [ae_restrict_mem hNP'] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (jE_nonneg _ _ _) (Real.exp_pos _).le)]
    exact hle y hy
  have hIb : ∫ y in N'.period, jE k K y * w' y ≤
      20 * M1 * e4 * I0 + 2 * Q * (Real.exp (δ * (6 * L')) / δ) := by
    have s1 : ∫ y, N.period.indicator F y = I0 := integral_indicator hNP
    have s2 : ∫ y, B.indicator (fun z => F (z + τ)) y ≤ 4 * I0 := by
      rw [integral_indicator hB]
      exact hbox.2
    have s3 : ∫ y, N'.period.indicator w' y ≤ Real.exp (δ * (6 * L')) / δ := by
      rw [integral_indicator hNP']
      exact hwb
    have sD : ∫ y, D y = 4 * M1 * e4 * (∫ y, N.period.indicator F y) +
        4 * M1 * e4 * (∫ y, B.indicator (fun z => F (z + τ)) y) +
        2 * Q * (∫ y, N'.period.indicator w' y) := by
      have a1 := hD1.const_mul (4 * M1 * e4)
      have a2 := hD2.const_mul (4 * M1 * e4)
      have a3 := hD3.const_mul (2 * Q)
      have a12 : Integrable (fun y => 4 * M1 * e4 * N.period.indicator F y +
          4 * M1 * e4 * B.indicator (fun z => F (z + τ)) y) volume := a1.add a2
      simp only [hD]
      rw [integral_add a12 a3, integral_add a1 a2, integral_mul_left, integral_mul_left,
        integral_mul_left]
    have p1 : (0 : ℝ) ≤ 4 * M1 * e4 := by positivity
    have p2 : (0 : ℝ) ≤ 2 * Q := by positivity
    calc ∫ y in N'.period, jE k K y * w' y
        ≤ ∫ y in N'.period, D y := setIntegral_mono_on hi hDint.integrableOn hNP' hle
      _ ≤ ∫ y, D y := setIntegral_le_integral hDint (Eventually.of_forall hD0)
      _ ≤ 4 * M1 * e4 * I0 + 4 * M1 * e4 * (4 * I0) +
            2 * Q * (Real.exp (δ * (6 * L')) / δ) := by
          rw [sD, s1]
          exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left s2 p1))
            (mul_le_mul_of_nonneg_left s3 p2)
      _ = 20 * M1 * e4 * I0 + 2 * Q * (Real.exp (δ * (6 * L')) / δ) := by ring
  -- the constant terms
  have hcard : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hQb : ∀ u : ι → ℝ, ‖u‖ ≤ A * Real.exp (-δ * (3 * L - 1)) →
      frameNormSq u ≤ Fintype.card ι * A ^ 2 * Real.exp (-δ * (3 * L - 1)) ^ 2 := by
    intro u hu
    refine (frameNormSq_le_card u).trans ?_
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) hcard
  have hQc : Q * Real.exp (δ * (6 * L')) ≤ Fintype.card ι * A ^ 2 * e4 := by
    have p1 := hQb (c - c') (by rw [norm_sub_rev]; exact hdiff)
    have p2 : Real.exp (-δ * (3 * L - 1)) ^ 2 * Real.exp (δ * (6 * L')) ≤ e4 := by
      rw [sq, he4, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left hLL2 hδ.le]
    calc Q * Real.exp (δ * (6 * L'))
        ≤ Fintype.card ι * A ^ 2 * Real.exp (-δ * (3 * L - 1)) ^ 2 *
            Real.exp (δ * (6 * L')) := mul_le_mul_of_nonneg_right p1 (Real.exp_pos _).le
      _ = Fintype.card ι * A ^ 2 * (Real.exp (-δ * (3 * L - 1)) ^ 2 *
            Real.exp (δ * (6 * L'))) := by ring
      _ ≤ Fintype.card ι * A ^ 2 * e4 := mul_le_mul_of_nonneg_left p2 (by positivity)
  have hc'b : frameNormSq c' ≤ 2 * frameNormSq c + 2 * (Fintype.card ι * A ^ 2) := by
    have p1 := frameNormSq_add_le c (c' - c)
    rw [add_sub_cancel] at p1
    have p2 := hQb (c' - c) hdiff
    have p3 : Real.exp (-δ * (3 * L - 1)) ^ 2 ≤ 1 := by
      refine pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 ?_)
      nlinarith [mul_nonneg hδ.le (show (0 : ℝ) ≤ 3 * L - 1 by linarith)]
    have p4 := mul_le_mul_of_nonneg_left p3
      (show (0 : ℝ) ≤ Fintype.card ι * A ^ 2 by positivity)
    linarith
  refine ⟨g, c', frameNormSq c' + ∫ y in N'.period, jE k K y * w' y, hgper, hgseam, hgnear,
    fun y _ => rfl,
    ?_, ?_⟩
  · simp only [CylSq, if_neg ha', ↓reduceIte]
    refine ⟨c', hgtcont, ?_, ⟨show (0 : ℝ) < L' by linarith, ?_, ?_⟩, piece_intro hjet hi⟩
    · show ∀ᵐ y ∂volume.restrict N'.strip, gT (y + planeDir 0) = gT y
      filter_upwards [ae_restrict_mem hVo.measurableSet] with y hy
      exact hgtper y (hstrip' hy)
    · exact (hcirc (3 * L') (by linarith) (by linarith)).congr
        (Eventually.of_forall fun t => (hgline t).symm)
    · exact integral_congr_ae (Eventually.of_forall fun t => (hgline t).symm)
  · have hc0 : 0 ≤ frameNormSq c := frameNormSq_nonneg' c
    have hr' : r = frameNormSq c + I0 := hr
    have q1 : 2 * Q * (Real.exp (δ * (6 * L')) / δ) ≤
        2 * (Fintype.card ι * A ^ 2) * e4 / δ := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by nlinarith [hQc]) hδ.le
    have q2 : 2 * (Fintype.card ι : ℝ) * (1 + e4 / δ) * A ^ 2 =
        2 * (Fintype.card ι * A ^ 2) + 2 * (Fintype.card ι * A ^ 2) * e4 / δ := by ring
    have q3 : (2 + 20 * M1 * e4) * r =
        2 * frameNormSq c + 2 * I0 + 20 * M1 * e4 * frameNormSq c + 20 * M1 * e4 * I0 := by
      rw [hr']; ring
    have q4 : 0 ≤ 20 * M1 * e4 * frameNormSq c := by positivity
    rw [q2, q3]
    linarith

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits
