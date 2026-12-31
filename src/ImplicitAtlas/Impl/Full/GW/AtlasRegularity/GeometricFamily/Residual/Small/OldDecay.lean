import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.DiscSmooth

/-!
# Smoothness and Exponential Decay of `g.old j b` (`OldDecay`)

Proves that `oldPlane g j b y := g.old j b (y 1, y 0)` is smooth on a strip `{y | -ε < y 1}`
(`0 < ε < 1/4`), `1`-periodic in `y 0` on that strip, and decays exponentially together with all
partial derivatives up to order `g.D.k` on `{y | 0 ≤ y 1}`.
Also provides `contDiffOn_snd_of_contMDiffOn_tangent` for extracting `ContDiffOn ℝ ∞` from a
smooth map into a fixed fibre of `TangentBundle 𝓘(ℝ, I.V) I.X`.
-/

noncomputable section

open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small

/-- Extract `ContDiffOn ℝ ∞ f U` from a smooth map `y ↦ ⟨x₀, f y⟩` into a fixed tangent fibre. -/
lemma contDiffOn_snd_of_contMDiffOn_tangent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Context} {x₀ : I.X} {f : E → I.V} {U : Set E}
    (hf : letI := I.J.ac.manifold
          ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, I.V).tangent ∞ (fun y => (⟨x₀, f y⟩ : I.TX)) U) :
    ContDiffOn ℝ ∞ f U := by
  letI := I.J.ac.manifold
  let p₀ : I.TX := ⟨x₀, 0⟩
  have hmem : ∀ y ∈ U, (⟨x₀, f y⟩ : I.TX) ∈ (chartAt (ModelProd I.V I.V) p₀).source := fun y _ => by
    simp [FiberBundle.chartedSpace_chartAt, TangentBundle.trivializationAt_source,
      mem_chart_source, p₀]
  have hcomp : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, I.V).prod 𝓘(ℝ, I.V)) ∞
      (fun y => chartAt (ModelProd I.V I.V) p₀ (⟨x₀, f y⟩ : I.TX)) U :=
    (contMDiffOn_chart (I := 𝓘(ℝ, I.V).tangent) (x := p₀)).comp hf hmem
  have hcomp_diff : ContDiffOn ℝ ∞
      (fun y : E => ((chartAt (ModelProd I.V I.V) p₀ (⟨x₀, f y⟩ : I.TX)).1,
        (chartAt (ModelProd I.V I.V) p₀ (⟨x₀, f y⟩ : I.TX)).2)) U := by
    have h2 := (contMDiffOn_iff.mp hcomp).2 (0 : E) (((0 : I.V), (0 : I.V)) : ModelProd I.V I.V)
    simpa [extChartAt, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      ModelWithCorners.prod_apply, Function.comp_def] using h2
  have hsnd : ContDiffOn ℝ ∞
      (fun y => (chartAt (ModelProd I.V I.V) p₀ (⟨x₀, f y⟩ : I.TX)).2) U :=
    hcomp_diff.snd
  have heq : ∀ y, (chartAt (ModelProd I.V I.V) p₀ (⟨x₀, f y⟩ : I.TX)).2 = f y := by
    intro y
    change (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀ ⟨x₀, f y⟩).2 = f y
    rw [TangentBundle.trivializationAt_apply]
    simp only [PartialHomeomorph.extend_coe, PartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, fderivWithin_univ,
      Function.comp_id, Function.id_comp]
    have hev : (↑(chartAt I.V x₀) ∘ ↑(chartAt I.V x₀).symm) =ᶠ[𝓝 (chartAt I.V x₀ x₀)] id := by
      filter_upwards [(chartAt I.V x₀).open_target.mem_nhds
        ((chartAt I.V x₀).map_source (mem_chart_source I.V x₀))] with z hz
      exact (chartAt I.V x₀).right_inv hz
    rw [hev.fderiv_eq, fderiv_id]; rfl
  exact hsnd.congr fun y _ => (heq y).symm

lemma partialWord_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ : PlaneCoord → E} {y : PlaneCoord} (h : f₁ =ᶠ[𝓝 y] f₂) (w : List (Fin 2)) :
    partialWord w f₁ =ᶠ[𝓝 y] partialWord w f₂ := by
  induction w with
  | nil => exact h
  | cons d w ih => exact (ih.fderiv (𝕜 := ℝ)).mono fun z hz => by simp [partialWord, hz]

/-- `g.old j b` viewed as a function of `PlaneCoord` (`y ↦ g.old j b (y 1, y 0)`). -/
def oldPlane {I : Context} (g : G I) (j : Fin g.D.N) (b : Bool) (y : PlaneCoord) : I.V :=
  g.old j b (y 1, y 0)

lemma plane_apply_coord (y : PlaneCoord) : plane (y 1) (y 0) = y := by
  ext i; fin_cases i <;> rfl

lemma disc_add_planeDir0 (y : PlaneCoord) : disc (y + planeDir 0) = disc y := by
  have hy0 : (y + planeDir 0) 0 = y 0 + 1 := by
    simp [planeDir, EuclideanSpace.single_apply]
  have hy1 : (y + planeDir 0) 1 = y 1 := by
    simp [planeDir, EuclideanSpace.single_apply]
  apply Complex.ext <;>
    simp [disc, endToDisc, hy0, hy1, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem oldPlane_smooth_and_decay {I : Context} (g : G I) (hg : g.Good)
    (j : Fin g.D.N) (b : Bool) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 4 ∧
      ContDiffOn ℝ ∞ (oldPlane g j b) {y : PlaneCoord | -ε < y 1} ∧
      (∀ y : PlaneCoord, -ε < y 1 → oldPlane g j b (y + planeDir 0) = oldPlane g j b y) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ y : PlaneCoord, 0 ≤ y 1 →
        ‖oldPlane g j b y‖ ≤ C * Real.exp (-y 1) ∧
        ∀ w : List (Fin 2), 1 ≤ w.length → w.length ≤ g.D.k →
          ‖partialWord w (oldPlane g j b) y‖ ≤ C * Real.exp (-y 1) := by
  letI := I.J.ac.manifold
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnode := hg.2.2.1.2 0 hp0
  have htube := hg.2.2.2.1
  have hpre := hg.2.2.2.2.1.2.2 0 hp0
  have hcyl_smooth := (hnode.2.2 j).2.2.2 b |>.1
  have hcyl_prop := (hnode.2.2 j).2.2.2 b |>.2
  have hu0_smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ (g.u 0 ∘ (g.D.norm 0).ν) := hpre.1
  have h0j : (0 : g.D.P).1 j = 0 := rfl
  let F_X : PlaneCoord → I.X := fun y => g.u 0 (g.c.endPt 0 j b y)
  have hFX_smooth : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞ F_X (wide (0 : ℂ)) :=
    hu0_smooth.comp_contMDiffOn hcyl_smooth
  have hFX_per : ∀ y : PlaneCoord, -1 / 4 < y 1 → F_X (y + planeDir 0) = F_X y := by
    intro y hy
    have hyw : y ∈ wide (0 : ℂ) := ⟨hy, Or.inl rfl⟩
    have hyw' : y + planeDir 0 ∈ wide (0 : ℂ) := by
      refine ⟨?_, Or.inl rfl⟩
      simpa [planeDir, EuclideanSpace.single_apply] using hy
    dsimp only [F_X]
    rw [(hcyl_prop (y + planeDir 0) hyw').1, (hcyl_prop y hyw).1]
    simp only [h0j, box, disc_add_planeDir0]
  have hFX_per_int : ∀ (m : ℤ) (y : PlaneCoord), -1 / 4 < y 1 →
      F_X (y + (m : ℝ) • planeDir 0) = F_X y := by
    intro m
    have hshift1 : ∀ (k : ℤ) (y : PlaneCoord), (y + (k : ℝ) • planeDir 0) 1 = y 1 := fun k y => by
      simp [planeDir, EuclideanSpace.single_apply]
    induction m using Int.induction_on with
    | hz => intro y _; simp
    | hp n ih =>
      intro y hy
      have h1 : y + (((n : ℤ) + 1 : ℤ) : ℝ) • planeDir 0 =
          (y + ((n : ℤ) : ℝ) • planeDir 0) + planeDir 0 := by
        push_cast; rw [add_smul, one_smul, add_assoc]
      rw [h1, hFX_per _ (by rw [hshift1]; exact hy), ih y hy]
    | hn n ih =>
      intro y hy
      have h1 : (y + ((-(n : ℤ) - 1 : ℤ) : ℝ) • planeDir 0) + planeDir 0 =
          y + ((-(n : ℤ) : ℤ) : ℝ) • planeDir 0 := by
        push_cast; rw [sub_smul, one_smul, add_assoc, sub_add_cancel]
      rw [← hFX_per _ (by rw [hshift1]; exact hy), h1, ih y hy]
  have hFX_target_nonneg : ∀ y : PlaneCoord, 0 ≤ y 1 → (g.node j, F_X y) ∈ g.tube.target := by
    intro y hy
    have hval : valid ((0 : g.D.P).1 j) (y 1) := ⟨hy, Or.inl rfl⟩
    obtain ⟨hx_eq, hsrc, _⟩ := (hpre.2.2.2 j).2 b y hval
    have hflat_eq : g.flat 0 j b (y 1, y 0) = g.old j b (y 1, y 0) := by
      simp [G.flat, h0j]
    rw [hflat_eq] at hx_eq hsrc
    have ht := (htube.2.2.2.2.2.2.1 _ hsrc).1
    dsimp only [F_X]; rwa [hx_eq]
  let S : Set PlaneCoord := {y ∈ wide (0 : ℂ) | (g.node j, F_X y) ∈ g.tube.target}
  have hwide_open : IsOpen (wide (0 : ℂ)) := by
    have : wide (0 : ℂ) = {y : PlaneCoord | -1 / 4 < y 1} := by ext y; simp [wide]
    rw [this]
    exact isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hS_open : IsOpen S :=
    (continuousOn_const.prod hFX_smooth.continuousOn).isOpen_inter_preimage hwide_open htube.2.1
  let K₀ : Set PlaneCoord := {y : PlaneCoord | y 0 ∈ Icc 0 1 ∧ y 1 = 0}
  have hK₀_cpt : IsCompact K₀ := by
    have h := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
      (f := fun t : ℝ => plane 0 t)
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i => by fin_cases i; exact continuous_id; exact continuous_const))
    convert h using 1; ext y; constructor
    · rintro ⟨h0, h1⟩; refine ⟨y 0, h0, ?_⟩; ext i; fin_cases i <;> simp [plane, h1]
    · rintro ⟨t, ht, rfl⟩; exact ⟨by simpa [plane] using ht, by simp [plane]⟩
  have hK₀_sub : K₀ ⊆ S := fun y hy => ⟨⟨by linarith [hy.2], Or.inl rfl⟩,
    hFX_target_nonneg y (by linarith [hy.2])⟩
  obtain ⟨δ₀, hδ₀_pos, hthick⟩ := hK₀_cpt.exists_thickening_subset_open hS_open hK₀_sub
  let ε : ℝ := min (δ₀ / 2) (1 / 8)
  have hε_pos : 0 < ε := lt_min (half_pos hδ₀_pos) (by norm_num)
  have hε_lt : ε < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  have hstrip_target : ∀ y : PlaneCoord, -ε < y 1 → (g.node j, F_X y) ∈ g.tube.target := by
    intro y hy
    by_cases hy0 : 0 ≤ y 1
    · exact hFX_target_nonneg y hy0
    · push_neg at hy0
      let m : ℤ := ⌊y 0⌋
      let y' : PlaneCoord := y + ((-m : ℤ) : ℝ) • planeDir 0
      have hy'0 : y' 0 ∈ Icc 0 1 := by
        have h : y' 0 = Int.fract (y 0) := by
          rw [Int.fract]; change (y + ((-m : ℤ) : ℝ) • planeDir 0) 0 = y 0 - (⌊y 0⌋ : ℝ)
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeDir,
            EuclideanSpace.single_apply, ↓reduceIte, mul_one, Int.cast_neg, m]; ring
        rw [h]; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      have hy'1 : y' 1 = y 1 := by simp [y', planeDir, EuclideanSpace.single_apply]
      have hy'_thick : y' ∈ Metric.thickening δ₀ K₀ := by
        rw [Metric.mem_thickening_iff]
        refine ⟨plane 0 (y' 0), ⟨by simpa [plane] using hy'0, by simp [plane]⟩, ?_⟩
        rw [dist_eq_norm, EuclideanSpace.norm_eq]
        have h0 : (y' - plane 0 (y' 0)) 0 = 0 := by simp [plane]
        have h1 : (y' - plane 0 (y' 0)) 1 = y 1 := by simp [plane, hy'1]
        rw [Fin.sum_univ_two, h0, h1]
        simp only [Real.norm_eq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, zero_add, sq_abs, Real.sqrt_sq_eq_abs]
        have : ε ≤ δ₀ / 2 := min_le_left _ _
        rw [abs_of_neg hy0]; linarith
      have hmemS : y' ∈ S := hthick hy'_thick
      have hFeq : F_X y' = F_X y := hFX_per_int (-m) y (by linarith)
      rw [← hFeq]; exact hmemS.2
  have hold_eq : ∀ y : PlaneCoord, oldPlane g j b y = g.tube.log (g.node j) (F_X y) := fun y => by
    simp only [oldPlane, G.old, plane_apply_coord, F_X]
  have hold_smooth : ContDiffOn ℝ ∞ (oldPlane g j b) {y : PlaneCoord | -ε < y 1} := by
    have hlog := htube.2.2.2.1
    have hpair : ContMDiffOn 𝓘(ℝ, PlaneCoord) (𝓘(ℝ, I.V).prod 𝓘(ℝ, I.V)) ∞
        (fun y => (g.node j, F_X y)) {y : PlaneCoord | -ε < y 1} :=
      contMDiffOn_const.prod_mk (hFX_smooth.mono fun y hy => by
        change -ε < y 1 at hy; exact ⟨by linarith, Or.inl rfl⟩)
    have htx : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
        (fun y => (⟨g.node j, oldPlane g j b y⟩ : I.TX)) {y : PlaneCoord | -ε < y 1} :=
      (hlog.comp hpair fun y hy => hstrip_target y hy).congr fun y _ => by
        simp only [Function.comp_apply, hold_eq]
    exact contDiffOn_snd_of_contMDiffOn_tangent htx
  have hold_per : ∀ y : PlaneCoord, -ε < y 1 → oldPlane g j b (y + planeDir 0) = oldPlane g j b y := by
    intro y hy
    rw [hold_eq, hold_eq, hFX_per y (by linarith)]
  -- Disc extension for exponential decay at large `y 1`
  obtain ⟨r₁, hr₁_pos, hr₁_lt, φ₀, hφ₀_smooth, hφ₀_zero, hcyl_eq⟩ := cyl_disc_extend hg j b
  let H_X : ℂ → I.X := fun z => g.u 0 ((g.D.norm 0).ν (φ₀ z))
  have hHX_smooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ H_X (Metric.ball (0 : ℂ) r₁) :=
    hu0_smooth.comp_contMDiffOn hφ₀_smooth
  have hHX0 : H_X 0 = g.node j := by simp only [H_X, hφ₀_zero, G.node]
  have hdiag : (g.node j, H_X 0) ∈ g.tube.target := by
    rw [hHX0]
    have h0src := (htube.2.2.2.2.2.1 (g.node j)).1
    have h0exp := (htube.2.2.2.2.2.1 (g.node j)).2.1
    have ht := (htube.2.2.2.2.2.2.1 _ h0src).1
    rwa [h0exp] at ht
  have hHX_cont0 : ContinuousAt (fun z => (g.node j, H_X z)) 0 :=
    (continuousOn_const.prod hHX_smooth.continuousOn).continuousAt
      (Metric.ball_mem_nhds (0 : ℂ) hr₁_pos)
  obtain ⟨r₂', hr₂'_pos, hr₂'_mem⟩ :=
    Metric.mem_nhds_iff.mp (hHX_cont0 (htube.2.1.mem_nhds hdiag))
  let r₂ : ℝ := min r₁ r₂'
  have hr₂_pos : 0 < r₂ := lt_min hr₁_pos hr₂'_pos
  have hr₂_lt : r₂ < 1 := (min_le_left _ _).trans_lt hr₁_lt
  let H : ℂ → I.V := fun z => g.tube.log (g.node j) (H_X z)
  have hH_smooth : ContDiffOn ℝ ∞ H (Metric.ball (0 : ℂ) r₂) := by
    have hlog := htube.2.2.2.1
    have hpair : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, I.V).prod 𝓘(ℝ, I.V)) ∞
        (fun z => (g.node j, H_X z)) (Metric.ball (0 : ℂ) r₂) :=
      contMDiffOn_const.prod_mk (hHX_smooth.mono (Metric.ball_subset_ball (min_le_left _ _)))
    have htx : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent ∞
        (fun z => (⟨g.node j, H z⟩ : I.TX)) (Metric.ball (0 : ℂ) r₂) :=
      hlog.comp hpair fun z hz => hr₂'_mem (Metric.ball_subset_ball (min_le_right _ _) hz)
    exact contDiffOn_snd_of_contMDiffOn_tangent htx
  have hH0 : H 0 = 0 := by
    dsimp only [H]; rw [hHX0]
    have h0src := (htube.2.2.2.2.2.1 (g.node j)).1
    have h0exp := (htube.2.2.2.2.2.1 (g.node j)).2.1
    have hlog0 := (htube.2.2.2.2.2.2.1 _ h0src).2
    rwa [h0exp] at hlog0
  obtain ⟨C₀, hC₀_nn, hdec⟩ := disc_decay_of_contDiffOn hr₂_pos hH_smooth g.D.k
  let R : ℝ := -Real.log (r₂ / 2)
  have hR_pos : 0 < R := by
    dsimp only [R]; linarith [Real.log_neg (half_pos hr₂_pos) (by linarith)]
  have hR_gt_r1 : -Real.log r₁ < R := by
    dsimp only [R]
    exact neg_lt_neg (Real.log_lt_log (half_pos hr₂_pos) (lt_of_lt_of_le (half_lt_self hr₂_pos) (min_le_left _ _)))
  have hdecay_old : ∀ y : PlaneCoord, R ≤ y 1 →
      ‖oldPlane g j b y - 0‖ ≤ C₀ * Real.exp (-y 1) ∧
      ∀ w : List (Fin 2), 1 ≤ w.length → w.length ≤ g.D.k →
        ‖partialWord w (oldPlane g j b) y‖ ≤ C₀ * Real.exp (-y 1) := by
    intro y hy
    have hUopen : IsOpen {z : PlaneCoord | -Real.log r₁ < z 1} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    have hev : oldPlane g j b =ᶠ[𝓝 y] (H ∘ disc) := by
      filter_upwards [hUopen.mem_nhds (lt_of_lt_of_le hR_gt_r1 hy)] with z hz
      simp only [hold_eq, F_X, Cover.endPt, hcyl_eq z hz, Function.comp_apply, H, H_X]
    obtain ⟨h0, hw⟩ := hdec y hy
    refine ⟨?_, fun w hw1 hwk => ?_⟩
    · rw [hev.eq_of_nhds, sub_zero]; simpa [Function.comp_apply, hH0] using h0
    · rw [(partialWord_eventuallyEq hev w).eq_of_nhds]; exact hw w hw1 hwk
  obtain ⟨C, hC_nn, hC_bound⟩ :=
    extend_decay_to_nonneg hε_pos hR_pos.le hC₀_nn hold_smooth hold_per hdecay_old
  exact ⟨ε, hε_pos, hε_lt, hold_smooth, hold_per, C, hC_nn, fun y hy => by
    obtain ⟨h0, hw⟩ := hC_bound y hy
    exact ⟨by simpa using h0, hw⟩⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
