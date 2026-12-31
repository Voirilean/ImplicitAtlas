import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.SmoothOp
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.OldDecay
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.WeightedSplit
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.CollarCover

/-!
# Background Map `flatPlane`, Field `C^{k-2}` Regularity, and Compact Image (`FlatAndField`)

For fixed `(p, ξ, j, b)` with `p ∈ g.D.Ω`, proves:
1. `flatPlane g p j b` is `C^∞` on an open neighborhood of `{y | valid (p.1 j) (y 1)}`,
   `1`-periodic, equals `g.tube.log` of `g.u p (g.c.endPt p j b y)`, and satisfies
   `‖partialWord w (flatPlane g p j b) y‖ ≤ C * exp (-g.D.δ * r.distance y)` on `r.strip`.
2. `g.neckField p w_f j b` is `ContDiffAt ℝ (g.D.k - 2)` at every `y` with `valid (p.1 j) (y 1)`
   (covering the collars via `core_sobolev_bound` and the interior via `cyl_interior_sobolev_bound`),
   and is `1`-periodic on `wide (p.1 j)`.
3. For `ξ ∈ w.dom p`, the image of `y ↦ (flatPlane g p j b y, g.neckField p (w.fld p ξ) j b y)`
   on `{y | valid (p.1 j) (y 1)}` lies in a compact subset `K ⊆ exp2Dom g j`.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW.AtlasFamilyFibres
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckGeom
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open Set MeasureTheory Filter
open scoped Topology ContDiff Classical Manifold

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist

set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {I : Context}

/-- Background tube-coordinate map `y ↦ g.flat p j b (y 1, y 0)`. -/
def flatPlane (g : G I) (p : g.D.P) (j : Fin g.D.N) (b : Bool) (y : PlaneCoord) : I.V :=
  g.flat p j b (y 1, y 0)

/-- The canonical `PieceKind` for node `j` at parameter `p`. -/
def neckKind (g : G I) (p : g.D.P) (j : Fin g.D.N) : PieceKind :=
  if p.1 j = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length (p.1 j))

lemma seam_apply_zero_pf (a : ℂ) (y : PlaneCoord) : (seam a y) 0 = twist a - y 0 := by
  simp [seam, plane]

lemma seam_apply_one_pf (a : ℂ) (y : PlaneCoord) : (seam a y) 1 = 6 * length a - y 1 := by
  simp [seam, plane]

lemma disc_add_int_pf (y : PlaneCoord) (n : ℤ) :
    disc (y + (n : ℝ) • planeDir 0) = disc y := by
  apply Complex.ext
  · change Real.exp (-(y + (n : ℝ) • planeDir 0) 1) *
        Real.cos (2 * Real.pi * (y + (n : ℝ) • planeDir 0) 0) =
      Real.exp (-y 1) * Real.cos (2 * Real.pi * y 0)
    have h0 : (y + (n : ℝ) • planeDir 0) 0 = y 0 + (n : ℝ) := by simp [planeDir]
    have h1 : (y + (n : ℝ) • planeDir 0) 1 = y 1 := by simp [planeDir]
    rw [h0, h1, mul_add, mul_comm (2 * Real.pi) (n : ℝ), Real.cos_add_int_mul_two_pi]
  · change -(Real.exp (-(y + (n : ℝ) • planeDir 0) 1) *
        Real.sin (2 * Real.pi * (y + (n : ℝ) • planeDir 0) 0)) =
      -(Real.exp (-y 1) * Real.sin (2 * Real.pi * y 0))
    have h0 : (y + (n : ℝ) • planeDir 0) 0 = y 0 + (n : ℝ) := by simp [planeDir]
    have h1 : (y + (n : ℝ) • planeDir 0) 1 = y 1 := by simp [planeDir]
    rw [h0, h1, mul_add, mul_comm (2 * Real.pi) (n : ℝ), Real.sin_add_int_mul_two_pi]

lemma neckField_add_int_wide {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (w : g.Field p) (j : Fin g.D.N) (b : Bool) {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) (n : ℤ) :
    g.neckField p w j b (y + (n : ℝ) • planeDir 0) = g.neckField p w j b y := by
  have hy' : y + (n : ℝ) • planeDir 0 ∈ wide (p.1 j) := by
    have h1 : (y + (n : ℝ) • planeDir 0) 1 = y 1 := by simp [planeDir]
    by_cases ha : p.1 j = 0 <;> simp only [wide, ha, ↓reduceIte, mem_setOf_eq, h1] at hy ⊢ <;> exact hy
  have hbox : box (p.1 j) b (y + (n : ℝ) • planeDir 0) = box (p.1 j) b y := by
    cases b <;> simp [box, disc_add_int_pf]
  have hend : g.c.endPt p j b (y + (n : ℝ) • planeDir 0) = g.c.endPt p j b y := by
    rw [((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 _ hy').1,
      ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 _ hy).1, hbox]
  simp only [G.neckField, G.anchored, hend]

lemma valid_mem_wide_pf {a : ℂ} {y : PlaneCoord} (hy : valid a (y 1)) : y ∈ wide a := by
  refine ⟨by linarith [hy.1], hy.2.imp id fun h => by linarith⟩

lemma flatPlane_add_int_valid {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (b : Bool) {y : PlaneCoord} (hy : valid (p.1 j) (y 1)) (n : ℤ) :
    flatPlane g p j b (y + (n : ℝ) • planeDir 0) = flatPlane g p j b y := by
  have hy' : valid (p.1 j) ((y + (n : ℝ) • planeDir 0) 1) := by
    simpa [planeDir, EuclideanSpace.single_apply] using hy
  have hpre1 := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hy
  have hpre2 := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b (y + (n : ℝ) • planeDir 0) hy'
  have hbox : box (p.1 j) b (y + (n : ℝ) • planeDir 0) = box (p.1 j) b y := by
    cases b <;> simp [box, disc_add_int_pf]
  have hend : g.c.endPt p j b (y + (n : ℝ) • planeDir 0) = g.c.endPt p j b y := by
    rw [((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 _ (valid_mem_wide_pf hy')).1,
      ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 _ (valid_mem_wide_pf hy)).1, hbox]
  have hexp : g.tube.exp (g.node j) (flatPlane g p j b (y + (n : ℝ) • planeDir 0)) =
      g.tube.exp (g.node j) (flatPlane g p j b y) := by
    dsimp only [flatPlane]
    rw [← hpre2.1, hend, hpre1.1]
  have h1 := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, flatPlane g p j b (y + (n : ℝ) • planeDir 0)⟩ hpre2.2.1).2
  have h2 := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, flatPlane g p j b y⟩ hpre1.2.1).2
  dsimp only at h1 h2
  rw [← h1, hexp, h2]

/-- Smoothness and exponential decay of `flatPlane g p j b` on an open neighborhood of `valid`. -/
lemma flatPlane_smooth_and_decay {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (b : Bool) (hb : p.1 j = 0 ∨ b = true) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 4 ∧
      ContDiffOn ℝ ∞ (flatPlane g p j b)
        {y : PlaneCoord | -ε < y 1 ∧ (p.1 j = 0 ∨ y 1 < 6 * length (p.1 j) + ε)} ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ (neckKind g p j).region.strip,
        ∀ w : List (Fin 2), 1 ≤ w.length → w.length ≤ g.D.k →
          ‖partialWord w (flatPlane g p j b) y‖ ≤
            C * Real.exp (-g.D.δ * (neckKind g p j).region.distance y)) := by
  have hδ0 : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  have hδ1 : g.D.δ < 1 := hg.1.2.2.2.2.2.2.2.2.2.2.1
  by_cases ha : p.1 j = 0
  · obtain ⟨ε, hε0, hε4, hsm, _, C, hC0, hdec⟩ := oldPlane_smooth_and_decay g hg j b
    have heq : flatPlane g p j b = oldPlane g j b := by
      funext y; simp [flatPlane, G.flat, ha, oldPlane]
    refine ⟨ε, hε0, hε4, ?_, C, hC0, fun y hy w hw1 hwk => ?_⟩
    · rw [heq]
      exact hsm.mono fun y hy => hy.1
    · rw [heq]
      have hy1 : 0 < y 1 := by simpa [neckKind, ha, PieceKind.region, CylinderRegion.strip] using hy
      have hd : (neckKind g p j).region.distance y = y 1 := by
        simp [neckKind, ha, PieceKind.region, CylinderRegion.distance]
      rw [hd]
      exact (hdec y hy1.le).2 w hw1 hwk |>.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC0)
  · have hbt : b = true := hb.resolve_left ha
    subst hbt
    have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
    obtain ⟨ε₁, hε₁0, hε₁4, hsm₁, _, _, _, _⟩ := oldPlane_smooth_and_decay g hg j true
    obtain ⟨ε₂, hε₂0, hε₂4, hsm₂, _, _, _, _⟩ := oldPlane_smooth_and_decay g hg j false
    let ε := min ε₁ ε₂
    have hε0 : 0 < ε := lt_min hε₁0 hε₂0
    have hε4 : ε < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) hε₁4
    let U : Set PlaneCoord := {y | -ε < y 1 ∧ (p.1 j = 0 ∨ y 1 < 6 * length (p.1 j) + ε)}
    have hsm : ContDiffOn ℝ ∞ (flatPlane g p j true) U := by
      intro y hy
      have hy_lo : -ε < y 1 := hy.1
      have hy_hi : y 1 < 6 * length (p.1 j) + ε := hy.2.resolve_left ha
      by_cases h5 : y 1 < 5 * length (p.1 j)
      · let U₁ : Set PlaneCoord := {z | -ε₁ < z 1 ∧ z 1 < 5 * length (p.1 j)}
        have hU₁ : IsOpen U₁ :=
          (isOpen_lt continuous_const coord1_cont).inter (isOpen_lt coord1_cont continuous_const)
        have hyU₁ : y ∈ U₁ := ⟨by linarith [min_le_left ε₁ ε₂], h5⟩
        have hsmL : ContDiffOn ℝ ∞ (fun z : PlaneCoord =>
            g.blend.χ (length (p.1 j) - z 1) • oldPlane g j true z) U₁ :=
          (g.blend.smooth.comp (contDiff_const.sub
            (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff)).contDiffOn.smul
            (hsm₁.mono fun z hz => hz.1)
        have hcongr : Set.EqOn (flatPlane g p j true)
            (fun z => g.blend.χ (length (p.1 j) - z 1) • oldPlane g j true z) U₁ := fun z hz => by
          exact flat_window ha true (show (z 1, z 0).1 ≤ 5 * length (p.1 j) from hz.2.le)
        exact ((hsmL.congr hcongr).contDiffAt (hU₁.mem_nhds hyU₁)).contDiffWithinAt
      · push_neg at h5
        let U₂ : Set PlaneCoord := {z | length (p.1 j) < z 1 ∧ z 1 < 6 * length (p.1 j) + ε₂}
        have hU₂ : IsOpen U₂ :=
          (isOpen_lt continuous_const coord1_cont).inter (isOpen_lt coord1_cont continuous_const)
        have hyU₂ : y ∈ U₂ := ⟨by linarith, by linarith [min_le_right ε₁ ε₂]⟩
        have hseam_sm : ContDiff ℝ ∞ (seam (p.1 j)) := by
          have : seam (p.1 j) = fun z => (!₂[twist (p.1 j), 6 * length (p.1 j)] : PlaneCoord) - z :=
            funext (Fibres.Insert.seam_eq_sub (p.1 j))
          rw [this]; exact contDiff_const.sub contDiff_id
        have hsmR : ContDiffOn ℝ ∞ (fun z : PlaneCoord =>
            g.blend.χ (length (p.1 j) - (seam (p.1 j) z) 1) • oldPlane g j false (seam (p.1 j) z)) U₂ :=
          (g.blend.smooth.comp (contDiff_const.sub
            ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.comp hseam_sm))).contDiffOn.smul
            (hsm₂.comp hseam_sm.contDiffOn fun z hz => by
              change -ε₂ < (seam (p.1 j) z) 1; rw [seam_apply_one_pf]; linarith [hz.2])
        have hcongr : Set.EqOn (flatPlane g p j true)
            (fun z => g.blend.χ (length (p.1 j) - (seam (p.1 j) z) 1) •
              oldPlane g j false (seam (p.1 j) z)) U₂ := fun z hz => by
          have hs := flat_seam (g := g) ha hS true (z 1, z 0)
          have hq : bubbleSeamPoint (length (p.1 j)) (twist (p.1 j)) (z 1, z 0) =
              ((seam (p.1 j) z) 1, (seam (p.1 j) z) 0) := by
            rw [seam_apply_one_pf, seam_apply_zero_pf]; rfl
          have h5' : (seam (p.1 j) z) 1 ≤ 5 * length (p.1 j) := by
            rw [seam_apply_one_pf]; linarith [hz.1]
          change g.flat p j true (z 1, z 0) = _
          rw [← hs, hq, flat_window ha (!true) h5']; rfl
        exact ((hsmR.congr hcongr).contDiffAt (hU₂.mem_nhds hyU₂)).contDiffWithinAt
    refine ⟨ε, hε0, hε4, hsm, ?_⟩
    have hU_open : IsOpen U := by
      have : U = {y | -ε < y 1} ∩ {y | y 1 < 6 * length (p.1 j) + ε} := by
        ext y; simp [U, ha]
      rw [this]
      exact (isOpen_lt continuous_const coord1_cont).inter (isOpen_lt coord1_cont continuous_const)
    let K : Set PlaneCoord := planeProdEquiv ⁻¹' (Icc 0 1 ×ˢ Icc 0 (6 * length (p.1 j)))
    have hK_cpt : IsCompact K := by
      have hcont : Continuous planeProdEquiv.symm :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
          (continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd)
      have h := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 6 * length (p.1 j)))).image hcont
      convert h using 1; ext y; constructor
      · intro hy; exact ⟨planeProdEquiv y, hy, planeProdEquiv.symm_apply_apply y⟩
      · rintro ⟨q, hq, rfl⟩; simp only [K, mem_preimage, planeProdEquiv.apply_symm_apply]; exact hq
    have hKU : K ⊆ U := fun y hy => by
      have hy2 : 0 ≤ y 1 ∧ y 1 ≤ 6 * length (p.1 j) := hy.2
      exact ⟨by linarith [hy2.1], Or.inr (by linarith [hy2.2])⟩
    have hpw_sm : ∀ w : List (Fin 2), ContDiffOn ℝ ∞ (partialWord w (flatPlane g p j true)) U := by
      intro w; induction w with
      | nil => exact hsm
      | cons d w ih =>
        exact (ih.fderiv_of_isOpen hU_open (by simp)).clm_apply contDiffOn_const
    have hfin_bd : ∀ l : Fin (g.D.k + 1), ∀ w : Fin l.1 → Fin 2,
        ∃ M : ℝ, ∀ y ∈ K, ‖partialWord (List.ofFn w) (flatPlane g p j true) y‖ ≤ M := fun l w =>
      hK_cpt.exists_bound_of_continuousOn
        ((hpw_sm (List.ofFn w)).continuousOn.mono hKU)
    choose Mw hMw using hfin_bd
    let M0 : ℝ := Finset.univ.sup' Finset.univ_nonempty fun l : Fin (g.D.k + 1) =>
      Finset.univ.sup' Finset.univ_nonempty fun w : Fin l.1 → Fin 2 => max (Mw l w) 0
    have hM0_nn : 0 ≤ M0 := by
      have h1 : (0 : ℝ) ≤ max (Mw ⟨0, Nat.zero_lt_succ _⟩ Fin.elim0) 0 := le_max_right _ _
      exact h1.trans ((Finset.le_sup' (f := fun w : Fin 0 → Fin 2 =>
        max (Mw ⟨0, Nat.zero_lt_succ _⟩ w) 0) (Finset.mem_univ Fin.elim0)).trans
        (Finset.le_sup' (f := fun l : Fin (g.D.k + 1) =>
          Finset.univ.sup' Finset.univ_nonempty fun w : Fin l.1 → Fin 2 => max (Mw l w) 0)
          (Finset.mem_univ ⟨0, Nat.zero_lt_succ _⟩)))
    refine ⟨M0 * Real.exp (3 * g.D.δ * length (p.1 j)), by positivity, fun y hy w _ hwk => ?_⟩
    have hy_strip : 0 < y 1 ∧ y 1 < 6 * length (p.1 j) := by
      simpa [neckKind, ha, PieceKind.region, CylinderRegion.strip] using hy
    let n : ℤ := -⌊y 0⌋
    let y' : PlaneCoord := y + (n : ℝ) • planeDir 0
    have hy'_K : y' ∈ K := by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · change 0 ≤ (y + (n : ℝ) • planeDir 0) 0
        simp only [planeDir, EuclideanSpace.single_apply, PiLp.add_apply, PiLp.smul_apply,
          ↓reduceIte, smul_eq_mul, mul_one, n, Int.cast_neg]
        linarith [Int.floor_le (y 0)]
      · change (y + (n : ℝ) • planeDir 0) 0 ≤ 1
        simp only [planeDir, EuclideanSpace.single_apply, PiLp.add_apply, PiLp.smul_apply,
          ↓reduceIte, smul_eq_mul, mul_one, n, Int.cast_neg]
        linarith [Int.lt_floor_add_one (y 0)]
      · change 0 ≤ (y + (n : ℝ) • planeDir 0) 1
        simp only [planeDir, EuclideanSpace.single_apply, PiLp.add_apply, PiLp.smul_apply]
        norm_num; linarith [hy_strip.1]
      · change (y + (n : ℝ) • planeDir 0) 1 ≤ 6 * length (p.1 j)
        simp only [planeDir, EuclideanSpace.single_apply, PiLp.add_apply, PiLp.smul_apply]
        norm_num; linarith [hy_strip.2]
    have hshift_eq : partialWord w (flatPlane g p j true) y =
        partialWord w (flatPlane g p j true) y' := by
      have hper_loc : (fun z => flatPlane g p j true (z + (n : ℝ) • planeDir 0)) =ᶠ[𝓝 y]
          flatPlane g p j true := by
        filter_upwards [(neckKind g p j).region.isOpen_strip.mem_nhds hy] with z hz
        have hz_val : valid (p.1 j) (z 1) := by
          have hz' : 0 < z 1 ∧ z 1 < 6 * length (p.1 j) := by
            simpa [neckKind, ha, PieceKind.region, CylinderRegion.strip] using hz
          exact ⟨hz'.1.le, Or.inr hz'.2.le⟩
        exact flatPlane_add_int_valid hg hp j true hz_val n
      have htr : ∀ (u : List (Fin 2)) (z : PlaneCoord),
          partialWord u (fun t => flatPlane g p j true (t + (n : ℝ) • planeDir 0)) z =
            partialWord u (flatPlane g p j true) (z + (n : ℝ) • planeDir 0) := by
        intro u; induction u with
        | nil => intro z; rfl
        | cons d u ih =>
          intro z
          have hfun : partialWord u (fun t => flatPlane g p j true (t + (n : ℝ) • planeDir 0)) =
              fun t => partialWord u (flatPlane g p j true) (t + (n : ℝ) • planeDir 0) :=
            funext ih
          simp only [partialWord, hfun]
          rw [fderiv_comp_add_right]
      rw [← htr w y]
      exact (ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.partialWord_eventuallyEq
        hper_loc w).self_of_nhds.symm
    rw [hshift_eq]
    let l : Fin (g.D.k + 1) := ⟨w.length, Nat.lt_succ_of_le hwk⟩
    let wf : Fin l.1 → Fin 2 := fun i => w.get i
    have hwf : List.ofFn wf = w := List.ofFn_get w
    have hle_M0 : ‖partialWord w (flatPlane g p j true) y'‖ ≤ M0 := by
      rw [← hwf]
      exact (hMw l wf y' hy'_K).trans ((le_max_left _ _).trans
        ((Finset.le_sup' (f := fun w' : Fin l.1 → Fin 2 => max (Mw l w') 0)
          (Finset.mem_univ wf)).trans
          (Finset.le_sup' (f := fun l' : Fin (g.D.k + 1) =>
            Finset.univ.sup' Finset.univ_nonempty fun w' : Fin l'.1 → Fin 2 => max (Mw l' w') 0)
            (Finset.mem_univ l))))
    have hdist_le : (neckKind g p j).region.distance y ≤ 3 * length (p.1 j) := by
      simp only [neckKind, ha, ↓reduceIte, PieceKind.region, CylinderRegion.distance]
      by_cases hmid : y 1 ≤ 3 * length (p.1 j)
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)
    have hexp_ge : 1 ≤ Real.exp (3 * g.D.δ * length (p.1 j)) *
        Real.exp (-g.D.δ * (neckKind g p j).region.distance y) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    calc ‖partialWord w (flatPlane g p j true) y'‖
        ≤ M0 * 1 := by rw [mul_one]; exact hle_M0
      _ ≤ M0 * (Real.exp (3 * g.D.δ * length (p.1 j)) *
            Real.exp (-g.D.δ * (neckKind g p j).region.distance y)) :=
          mul_le_mul_of_nonneg_left hexp_ge hM0_nn
      _ = M0 * Real.exp (3 * g.D.δ * length (p.1 j)) *
            Real.exp (-g.D.δ * (neckKind g p j).region.distance y) := by ring

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
