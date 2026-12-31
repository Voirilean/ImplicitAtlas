import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover.Frames
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.CylInterior

/-!
# Neck Field Helpers and Cylinder Interior Bound

Basic norm/nonnegativity helpers for `CompactSq`, `HasPieceNormSq`, `CylSq`,
seam symmetry for `neckField`, and the uniform cylinder interior `C^{k-2}` bound.
-/

set_option maxHeartbeats 1200000

noncomputable section
open scoped Manifold ContDiff BigOperators
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open MeasureTheory Set Topology Filter AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev

lemma norm_disc (y : PlaneCoord) : ‖disc y‖ = Real.exp (-y 1) := by
  have hsq : ‖disc y‖ ^ 2 = (Real.exp (-y 1)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    change (Real.exp (-y 1) * Real.cos (2 * Real.pi * y 0)) *
        (Real.exp (-y 1) * Real.cos (2 * Real.pi * y 0)) +
      (-(Real.exp (-y 1) * Real.sin (2 * Real.pi * y 0))) *
        (-(Real.exp (-y 1) * Real.sin (2 * Real.pi * y 0))) = (Real.exp (-y 1)) ^ 2
    have htrig : Real.cos (2 * Real.pi * y 0) ^ 2 + Real.sin (2 * Real.pi * y 0) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    nlinarith
  nlinarith [norm_nonneg (disc y), Real.exp_pos (-y 1)]

lemma compactSq_nonneg {ι : Type} [Fintype ι] {k : ℕ} {f : PlaneCoord → ι → ℝ} {s : ℝ}
    (h : CompactSq k f s) : 0 ≤ s := by
  rcases h with ⟨_, J, _, _, hs⟩
  rw [hs]
  exact add_nonneg le_rfl
    (integral_nonneg fun _ => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Real.exp_pos _).le)

lemma hasPieceNormSq_nonneg_and_const {ι : Type} [Fintype ι] {reg : CylinderRegion}
    {k : ℕ} {δ : ℝ} {c : ι → ℝ} {f : PlaneCoord → ι → ℝ} {s : ℝ}
    (h : HasPieceNormSq reg 0 k δ c f s) : 0 ≤ s ∧ ‖c‖ ≤ Real.sqrt s := by
  rcases h with ⟨G, _, _, hs⟩
  have hint_nn : 0 ≤ ∫ y in reg.period, (∑ j ∈ Finset.range (k + 1), (pieceJets c f G y j) ^ 2) *
      Real.exp (2 * δ * reg.distance y) :=
    integral_nonneg fun _ => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Real.exp_pos _).le
  have hsum_nn : 0 ≤ ∑ m : ι, (c m) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs_nn : 0 ≤ s := by rw [hs]; exact add_nonneg hsum_nn hint_nn
  refine ⟨hs_nn, ?_⟩
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg s)]
  intro m
  have hm : (c m) ^ 2 ≤ s := by
    rw [hs]
    have h1 : (c m) ^ 2 ≤ frameNormSq c :=
      Finset.single_le_sum (f := fun m' : ι => (c m') ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ m)
    exact h1.trans (le_add_of_nonneg_right hint_nn)
  rw [Real.norm_eq_abs]
  exact (Real.sqrt_sq_eq_abs (c m)).symm.trans_le (Real.sqrt_le_sqrt hm)

lemma cylSq_nonneg {ι : Type} [Fintype ι] {k : ℕ} {δ : ℝ} {a : ℂ}
    {f : Bool → PlaneCoord → ι → ℝ} {v : ι → ℝ} {s : ℝ}
    (h : CylSq true k δ a f v s) : 0 ≤ s := by
  by_cases ha : a = 0 <;> simp only [CylSq, ha, ↓reduceIte] at h
  · rcases h with ⟨x, y, ⟨_, _, _, hx⟩, ⟨_, _, _, hy⟩, rfl⟩
    exact add_nonneg (hasPieceNormSq_nonneg_and_const hx).1 (hasPieceNormSq_nonneg_and_const hy).1
  · rcases h with ⟨c, _, _, _, hs⟩
    exact (hasPieceNormSq_nonneg_and_const hs).1

lemma neckField_seam {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (w : g.Field p) (j : Fin g.D.N) (ha : p.1 j ≠ 0) {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) :
    g.neckField p w j false y = g.neckField p w j true (seam (p.1 j) y) := by
  have hcyl : g.c.cyl p j false y = g.c.cyl p j true (seam (p.1 j) y) :=
    ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 false).2 y hy).2.2.2.2 ha
  have hend : g.c.endPt p j false y = g.c.endPt p j true (seam (p.1 j) y) :=
    congrArg (g.D.norm p).ν hcyl
  simp only [G.neckField, G.anchored, hend]

lemma cyl_interior_neck_bound {I : Context} {g : G I} (hg : g.Good) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ g.D.Ω, ∀ (w : g.Field p) (j : Fin g.D.N) (s : ℝ),
      CylSq true g.D.k g.D.δ (p.1 j) (g.neckField p w j)
        (g.nodeFrame j (w (g.c.pair p j 0))) s →
      let a := p.1 j
      let kind := if a = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length a)
      ∃ c : I.R, kind.IsConstant (g.neckField p w j true) c ∧ ‖c‖ ≤ Real.sqrt s ∧
        ∀ b (y : PlaneCoord), Metric.ball y (1 / 16 : ℝ) ⊆ kind.region.strip →
          ContDiffOn ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞)
            (fun z => g.neckField p w j b z - c) (Metric.ball y (1 / 16 : ℝ)) ∧
          ∀ l : ℕ, l + 2 ≤ g.D.k →
            ‖iteratedFDeriv ℝ l (fun z => g.neckField p w j b z - c) y‖ ≤
              C * Real.exp (-g.D.δ * kind.region.distance y) * Real.sqrt s := by
  have hk3 : 3 ≤ g.D.k := by have := hg.1.2.2.2.2.2.2.2.2.1; omega
  have hδ0 : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  obtain ⟨C, hC, hint⟩ := cyl_interior_sobolev_bound (ι := Component I) g.D.k hk3 g.D.δ hδ0
  refine ⟨C, hC, fun p hp w j s hcyl => ?_⟩
  dsimp only
  unfold CylSq at hcyl
  by_cases ha : p.1 j = 0
  · simp only [ha, ↓reduceIte] at hcyl ⊢
    rcases hcyl with ⟨x, y_s, ⟨hct, hpt, hkt, hnt⟩, ⟨hcf, hpf, _, hnf⟩, rfl⟩
    have hx_nn := (hasPieceNormSq_nonneg_and_const hnt).1
    have hy_nn := (hasPieceNormSq_nonneg_and_const hnf).1
    have hc_le : ‖g.nodeFrame j (w (g.c.pair p j 0))‖ ≤ Real.sqrt (x + y_s) :=
      (hasPieceNormSq_nonneg_and_const hnt).2.trans (Real.sqrt_le_sqrt (by linarith))
    refine ⟨g.nodeFrame j (w (g.c.pair p j 0)), by simpa using hkt, hc_le, fun b y hball => ?_⟩
    have hsub_val : PieceKind.bubbleEnd.region.strip ⊆ {z : PlaneCoord | valid (0 : ℂ) (z 1)} :=
      fun z hz => ⟨hz.le, Or.inl rfl⟩
    cases b with
    | true =>
      obtain ⟨hcd, hbd⟩ := hint _ _ _ _ (hct.mono hsub_val) hpt hnt y hball
      exact ⟨hcd, fun l hl => (hbd l hl).trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by linarith)) (by positivity))⟩
    | false =>
      obtain ⟨hcd, hbd⟩ := hint _ _ _ _ (hcf.mono hsub_val) hpf hnf y hball
      exact ⟨hcd, fun l hl => (hbd l hl).trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by linarith)) (by positivity))⟩
  · simp only [ha, ↓reduceIte] at hcyl ⊢
    rcases hcyl with ⟨c, hct, hpt, hkt, hnt⟩
    refine ⟨c, by simpa using hkt, (hasPieceNormSq_nonneg_and_const hnt).2, fun b y hball => ?_⟩
    have hsub_val : (PieceKind.bubbleNeck (length (p.1 j))).region.strip ⊆
        {z : PlaneCoord | valid (p.1 j) (z 1)} := fun z hz => ⟨hz.1.le, Or.inr hz.2.le⟩
    cases b with
    | true => exact hint _ _ _ _ (hct.mono hsub_val) hpt hnt y hball
    | false =>
      have hball_s : Metric.ball (seam (p.1 j) y) (1 / 16 : ℝ) ⊆
          (PieceKind.bubbleNeck (length (p.1 j))).region.strip := by
        intro z hz
        have hzs : seam (p.1 j) z ∈ Metric.ball y (1 / 16 : ℝ) := by
          rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
          have hdif : seam (p.1 j) z - y = -(z - seam (p.1 j) y) := by
            ext m; fin_cases m <;> simp [seam, plane] <;> ring
          rw [hdif, norm_neg]; exact hz
        have hm := hball hzs
        have h1 : (seam (p.1 j) z) 1 = 6 * length (p.1 j) - z 1 := by simp [seam, plane]
        exact ⟨by linarith [hm.2, h1], by linarith [hm.1, h1]⟩
      obtain ⟨hcd_s, hbd_s⟩ := hint _ _ _ _ (hct.mono hsub_val) hpt hnt (seam (p.1 j) y) hball_s
      have hseam_map : Set.MapsTo (seam (p.1 j)) (Metric.ball y (1 / 16 : ℝ))
          (Metric.ball (seam (p.1 j) y) (1 / 16 : ℝ)) := by
        intro z hz
        rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
        have hdif : seam (p.1 j) z - seam (p.1 j) y = -(z - y) := by
          ext m; fin_cases m <;> simp [seam, plane]
        rw [hdif, norm_neg]; exact hz
      have hseam_cd : ContDiffOn ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞) (seam (p.1 j))
          (Metric.ball y (1 / 16 : ℝ)) := by
        let s₀ : PlaneCoord := !₂[twist (p.1 j), 6 * length (p.1 j)]
        have heq : seam (p.1 j) = fun z => s₀ - z := by
          funext z; ext m; fin_cases m <;> simp [s₀, seam, plane]
        rw [heq]; exact contDiffOn_const.sub contDiffOn_id
      have hEq : Set.EqOn (fun z => g.neckField p w j false z - c)
          ((fun z => g.neckField p w j true z - c) ∘ seam (p.1 j))
          (Metric.ball y (1 / 16 : ℝ)) := fun z hz => by
        simp only [Function.comp_apply,
          neckField_seam hg hp w j ha (Cover.valid_mem_wide (hsub_val (hball hz)))]
      refine ⟨(hcd_s.comp hseam_cd hseam_map).congr hEq, fun l hl => ?_⟩
      have hev : (fun z => g.neckField p w j false z - c) =ᶠ[𝓝 y]
          fun z => g.neckField p w j true (seam (p.1 j) z) - c :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Metric.ball y (1 / 16 : ℝ), Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)), hEq⟩
      rw [(eventuallyEq_iteratedFDeriv hev l).self_of_nhds,
        norm_iteratedFDeriv_comp_seam (p.1 j) (fun z => g.neckField p w j true z - c) y l,
        ← distance_bubbleNeck_seam (p.1 j) y]
      exact hbd_s l hl

lemma chartWeakCovWord_subset {ι : Type} [Fintype ι] {U V : Set PlaneCoord}
    (hUV : U ⊆ V) (hU : MeasurableSet U) {f g : PlaneCoord → ι → ℝ} :
    ∀ {w : List (Fin 2)}, chartWeakCovWord V 0 w f g → chartWeakCovWord U 0 w f g
  | [], h => ae_restrict_of_ae_restrict_of_subset hUV h
  | _ :: _, ⟨mid, hmid, h', hh', heq⟩ =>
    ⟨mid, chartWeakCovWord_subset hUV hU hmid, h',
      fun m => chartWeakDeriv_subset hUV hU (hh' m),
      ae_restrict_of_ae_restrict_of_subset hUV heq⟩

lemma hasCovJet_mono_open {ι : Type} [Fintype ι] {k : ℕ} {U V : Set PlaneCoord}
    {f : PlaneCoord → ι → ℝ} {J : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hJ : HasCovJet V 0 k f J) (hUV : U ⊆ V) (hU : IsOpen U) : HasCovJet U 0 k f J :=
  fun w hw => chartWeakCovWord_subset hUV hU.measurableSet (hJ w hw)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
