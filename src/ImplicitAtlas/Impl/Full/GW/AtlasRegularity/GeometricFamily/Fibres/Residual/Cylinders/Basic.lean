import ImplicitAtlas.Specs.Full.GW.AtlasFamilyFibresResidual
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders.Estimates

/-!
# Cylindrical Residual Calculus (`XT3_GW_REG_FAMILY_FIBRES_RESIDUAL_CYLINDERS`)

Assembles single-side estimates across all nodes `j : Fin g.D.N` (both branches for `p.1 j = 0`,
true branch for `p.1 j ≠ 0`) and lifts regular points in `(g.c.core p)ᶜ = g.c.middle p 1` to
cylinder coordinates to prove `ImplicitAtlas.Full.GW.AtlasFamilyFibresResidual.Cylinders`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.GW.AtlasFamilyFibresResidual
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders.Basic

set_option maxHeartbeats 2500000

private lemma cylSq_of_sides_zero {I : Context} {g : G I} {p : g.D.P} {j : Fin g.D.N}
    (ha : p.1 j = 0) {f : g.Form p} {s₁ s₂ : ℝ}
    (h₁ : SidePiece g p j true f s₁) (h₂ : SidePiece g p j false f s₂) :
    CylSq false (g.D.k - 1) g.D.δ (p.1 j) (g.neckForm p f j) 0 (s₁ + s₂) := by
  have hreg : sideRegion g p j = PieceKind.bubbleEnd.region := by simp [sideRegion, ha]
  simp only [CylSq, if_pos ha, Bool.false_eq_true, if_false]
  exact ⟨s₁, s₂, ⟨h₁.1, hreg ▸ h₁.2.1, trivial, hreg ▸ h₁.2.2⟩,
    ⟨h₂.1, hreg ▸ h₂.2.1, trivial, hreg ▸ h₂.2.2⟩, rfl⟩

private lemma cylSq_of_side_ne {I : Context} {g : G I} {p : g.D.P} {j : Fin g.D.N}
    (ha : p.1 j ≠ 0) {f : g.Form p} {s : ℝ}
    (h : SidePiece g p j true f s) :
    CylSq false (g.D.k - 1) g.D.δ (p.1 j) (g.neckForm p f j) 0 s := by
  have hreg : sideRegion g p j = (PieceKind.bubbleNeck (length (p.1 j))).region := by
    simp [sideRegion, ha]
  simp only [CylSq, if_neg ha, Bool.false_eq_true, if_false]
  exact ⟨0, h.1, hreg ▸ h.2.1, rfl, hreg ▸ h.2.2⟩

/-- Every regular point of `g.D.Riem p` projecting into `(g.c.core p)ᶜ = g.c.middle p 1` lies in
the image of `g.c.cyl p j b` at a valid point with `p.1 j = 0 ∨ b = true`. -/
private lemma lift_middle_one {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {z : g.D.Riem p} (hmid : (g.D.norm p).ν z ∈ g.c.middle p 1)
    (hreg : ((g.D.norm p).ν z).val ∈ g.D.reg) :
    ∃ (j : Fin g.D.N) (b : Bool) (y : PlaneCoord),
      (p.1 j = 0 ∨ b = true) ∧ valid (p.1 j) (y 1) ∧ g.c.cyl p j b y = z := by
  set q : g.D.C p := (g.D.norm p).ν z
  rcases hmid with ⟨j, w, ⟨hwmul, hw1, hw2⟩, hwq⟩
  have hne : w.1 ≠ 0 ∨ w.2 ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hw0 : w = 0 := Prod.ext hall.1 hall.2
    have ha0 : p.1 j = 0 := by rw [← hwmul, hall.1, zero_mul]
    have hnotreg : q.val ∉ g.D.reg :=
      ((hg.2.2.1.2 p hp).1 q).mpr ⟨j, ha0, by rw [← hwq, hw0]⟩
    exact hnotreg hreg
  by_cases ha : p.1 j = 0
  · rcases hne with h1 | h2
    · have hlog : Real.log ‖w.1‖ < 0 := Real.log_neg (norm_pos_iff.mpr h1) hw1
      set y : PlaneCoord := invDisc w.1 with hy_def
      have hy_val : valid (p.1 j) (y 1) := ⟨by rw [hy_def, invDisc_one]; linarith, Or.inl ha⟩
      have hbox : box (p.1 j) true y = w := by
        have hw20 : w.2 = 0 := by
          have := hwmul; rw [ha] at this; exact (mul_eq_zero.mp this).resolve_left h1
        apply Prod.ext
        · simp [box, hy_def, disc_invDisc h1]
        · simp [box, ha, hw20]
      have hend : g.c.endPt p j true y = q := by
        rw [((((hg.2.2.1.2 p hp).2.2 j).2.2.2 true).2 y (valid_mem_wide hy_val)).1, hbox, hwq]
      refine ⟨j, true, y, Or.inl ha, hy_val, ?_⟩
      exact (g.D.norm p).unique_lift _ _
        (by change (g.c.endPt p j true y).val ∈ g.D.reg; rw [hend]; exact hreg) hend
    · have hlog : Real.log ‖w.2‖ < 0 := Real.log_neg (norm_pos_iff.mpr h2) hw2
      set y : PlaneCoord := invDisc w.2 with hy_def
      have hy_val : valid (p.1 j) (y 1) := ⟨by rw [hy_def, invDisc_one]; linarith, Or.inl ha⟩
      have hbox : box (p.1 j) false y = w := by
        have hw10 : w.1 = 0 := by
          have := hwmul; rw [ha] at this; exact (mul_eq_zero.mp this).resolve_right h2
        apply Prod.ext
        · simp [box, ha, hw10]
        · simp [box, hy_def, disc_invDisc h2]
      have hend : g.c.endPt p j false y = q := by
        rw [((((hg.2.2.1.2 p hp).2.2 j).2.2.2 false).2 y (valid_mem_wide hy_val)).1, hbox, hwq]
      refine ⟨j, false, y, Or.inl ha, hy_val, ?_⟩
      exact (g.D.norm p).unique_lift _ _
        (by change (g.c.endPt p j false y).val ∈ g.D.reg; rw [hend]; exact hreg) hend
  · have h1 : w.1 ≠ 0 := fun h => ha (by rw [← hwmul, h, zero_mul])
    have h2 : w.2 ≠ 0 := fun h => ha (by rw [← hwmul, h, mul_zero])
    have hpos1 : 0 < ‖w.1‖ := norm_pos_iff.mpr h1
    have hposa : 0 < ‖p.1 j‖ := norm_pos_iff.mpr ha
    have hlog1 : Real.log ‖w.1‖ < 0 := Real.log_neg hpos1 hw1
    have ha_lt_w1 : ‖p.1 j‖ < ‖w.1‖ := by
      have hnorm : ‖p.1 j‖ = ‖w.1‖ * ‖w.2‖ := by rw [← hwmul, norm_mul]
      rw [hnorm]; nlinarith [norm_pos_iff.mpr h2]
    have hlog_a : Real.log ‖p.1 j‖ < Real.log ‖w.1‖ := Real.log_lt_log hposa ha_lt_w1
    set y : PlaneCoord := invDisc w.1 with hy_def
    have hy_val : valid (p.1 j) (y 1) := by
      refine ⟨by rw [hy_def, invDisc_one]; linarith, Or.inr ?_⟩
      rw [hy_def, invDisc_one, length]; linarith
    have hbox : box (p.1 j) true y = w := by
      have hdiv : p.1 j / w.1 = w.2 := by rw [← hwmul, mul_div_cancel_left₀ _ h1]
      apply Prod.ext
      · simp [box, hy_def, disc_invDisc h1]
      · simp [box, hy_def, disc_invDisc h1, hdiv]
    have hend : g.c.endPt p j true y = q := by
      rw [((((hg.2.2.1.2 p hp).2.2 j).2.2.2 true).2 y (valid_mem_wide hy_val)).1, hbox, hwq]
    refine ⟨j, true, y, Or.inr rfl, hy_val, ?_⟩
    exact (g.D.norm p).unique_lift _ _
      (by change (g.c.endPt p j true y).val ∈ g.D.reg; rw [hend]; exact hreg) hend

theorem proved : ImplicitAtlas.Full.GW.AtlasFamilyFibresResidual.Cylinders := by
  intro I g S hg hS
  obtain ⟨C_sob, hC_sob, hSob_ev⟩ := hS.1
  have hCov_ev := Cover.Basic.proved I g hg
  filter_upwards [hCov_ev, hS.2, hSob_ev] with p ⟨hp, _, hCh⟩ hSp hSob_p
  intro t R hR hW
  have hSob_neck : ∀ ξ : S.X p, ∀ j : Fin g.D.N,
      let a := p.1 j
      let f := g.neckField p (S.fld p ξ) j
      let kind := if a = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length a)
      ∃ c, kind.IsConstant (f true) c ∧ ‖c‖ ≤ C_sob * ‖ξ‖ ∧
        ∀ b (y : PlaneCoord), valid a (y 1) → ∀ l : ℕ, l + 2 ≤ g.D.k →
          ‖iteratedFDeriv ℝ l (fun z => f b z - c) y‖ ≤
            C_sob * Real.exp (-g.D.δ * kind.region.distance y) * ‖ξ‖ :=
    fun ξ j => (hSob_p ξ).2.2 j
  have hside := fun (j : Fin g.D.N) (b : Bool) (hb : p.1 j = 0 ∨ b = true) =>
    side_estimates hg hp hR hW hCh hSp hC_sob hSob_neck j b hb
  -- 1. Pointwise differentiability on `(g.c.core p)ᶜ = g.c.middle p 1`
  have h1 : ∀ z : g.D.Riem p, (g.D.norm p).ν z ∈ (g.c.core p)ᶜ →
      ∀ v : ℂ, DifferentiableAt ℝ (fun y => raw S p t y z v) 0 := by
    intro z hz v
    by_cases hreg : ((g.D.norm p).ν z).val ∈ g.D.reg
    · have hmid : (g.D.norm p).ν z ∈ g.c.middle p 1 := by
        simpa [AtlasFamily.Cover.core] using hz
      obtain ⟨j, b, y, hb, hy_val, hcyl⟩ := lift_middle_one hg hp hmid hreg
      rw [← hcyl]
      exact (hside j b hb).1 y hy_val v
    · have hzero : (fun y : S.X p => raw S p t y z v) = fun _ => 0 := by
        funext y; simp [raw, hreg]
      rw [hzero]
      exact differentiableAt_const 0
  -- 2. Per-node assembly of `CylSq` assertions
  have hnode : ∀ j : Fin g.D.N,
      (∀ x : S.X p, ‖x‖ < R → ∃ s, CylSq false (g.D.k - 1) g.D.δ (p.1 j)
        (g.neckForm p (raw S p t x) j) 0 s) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ x : S.X p, ∃ s, CylSq false (g.D.k - 1) g.D.δ (p.1 j)
        (g.neckForm p (variation S p t x) j) 0 s ∧ s ≤ C * ‖x‖ ^ 2) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝 (0 : S.X p), ∃ s, CylSq false (g.D.k - 1) g.D.δ (p.1 j)
        (g.neckForm p (raw S p t x - raw S p t 0 - variation S p t x) j) 0 s ∧
        s ≤ ε * ‖x‖ ^ 2) := by
    intro j
    by_cases ha : p.1 j = 0
    · obtain ⟨_, hraw1, ⟨C1, hC1, hvar1⟩, hrem1⟩ := hside j true (Or.inl ha)
      obtain ⟨_, hraw2, ⟨C2, hC2, hvar2⟩, hrem2⟩ := hside j false (Or.inl ha)
      refine ⟨fun x hx => ?_, ⟨C1 + C2, add_nonneg hC1 hC2, fun x => ?_⟩, fun ε hε => ?_⟩
      · obtain ⟨s1, hs1⟩ := hraw1 x hx
        obtain ⟨s2, hs2⟩ := hraw2 x hx
        exact ⟨s1 + s2, cylSq_of_sides_zero ha hs1 hs2⟩
      · obtain ⟨s1, hs1, hle1⟩ := hvar1 x
        obtain ⟨s2, hs2, hle2⟩ := hvar2 x
        exact ⟨s1 + s2, cylSq_of_sides_zero ha hs1 hs2, by linarith⟩
      · filter_upwards [hrem1 (ε / 2) (half_pos hε), hrem2 (ε / 2) (half_pos hε)] with x hx1 hx2
        obtain ⟨s1, hs1, hle1⟩ := hx1
        obtain ⟨s2, hs2, hle2⟩ := hx2
        exact ⟨s1 + s2, cylSq_of_sides_zero ha hs1 hs2, by linarith⟩
    · obtain ⟨_, hraw1, ⟨C1, hC1, hvar1⟩, hrem1⟩ := hside j true (Or.inr rfl)
      refine ⟨fun x hx => ?_, ⟨C1, hC1, fun x => ?_⟩, fun ε hε => ?_⟩
      · obtain ⟨s1, hs1⟩ := hraw1 x hx
        exact ⟨s1, cylSq_of_side_ne ha hs1⟩
      · obtain ⟨s1, hs1, hle1⟩ := hvar1 x
        exact ⟨s1, cylSq_of_side_ne ha hs1, hle1⟩
      · filter_upwards [hrem1 ε hε] with x hx1
        obtain ⟨s1, hs1, hle1⟩ := hx1
        exact ⟨s1, cylSq_of_side_ne ha hs1, hle1⟩
  -- 3. Finite summation across `j : Fin g.D.N`
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro x hx
    choose bj hbj using fun j => (hnode j).1 x hx
    exact ⟨∑ j, bj j, bj, hbj, rfl⟩
  · choose Cj hCj_nn hvarj using fun j => (hnode j).2.1
    refine ⟨∑ j, Cj j, Finset.sum_nonneg fun j _ => hCj_nn j, fun x => ?_⟩
    choose bj hbj hbj_le using fun j => hvarj j x
    refine ⟨∑ j, bj j, ⟨bj, hbj, rfl⟩, ?_⟩
    calc ∑ j, bj j ≤ ∑ j, Cj j * ‖x‖ ^ 2 := Finset.sum_le_sum fun j _ => hbj_le j
      _ = (∑ j, Cj j) * ‖x‖ ^ 2 := (Finset.sum_mul ..).symm
  · intro ε hε
    let N_pos : ℝ := (g.D.N : ℝ) + 1
    have hN_pos : 0 < N_pos := by positivity
    have hall : ∀ᶠ x in 𝓝 (0 : S.X p), ∀ j : Fin g.D.N,
        ∃ s, CylSq false (g.D.k - 1) g.D.δ (p.1 j)
          (g.neckForm p (raw S p t x - raw S p t 0 - variation S p t x) j) 0 s ∧
          s ≤ (ε / N_pos) * ‖x‖ ^ 2 :=
      Filter.eventually_all.mpr fun j => (hnode j).2.2 (ε / N_pos) (div_pos hε hN_pos)
    filter_upwards [hall] with x hx
    choose bj hbj hbj_le using hx
    refine ⟨∑ j, bj j, ⟨bj, hbj, rfl⟩, ?_⟩
    have hle_N : (g.D.N : ℝ) ≤ N_pos := by dsimp [N_pos]; linarith
    calc ∑ j : Fin g.D.N, bj j
        ≤ ∑ _j : Fin g.D.N, (ε / N_pos) * ‖x‖ ^ 2 := Finset.sum_le_sum fun j _ => hbj_le j
      _ = (g.D.N : ℝ) * ((ε / N_pos) * ‖x‖ ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ N_pos * ((ε / N_pos) * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hle_N (by positivity)
      _ = ε * ‖x‖ ^ 2 := by field_simp [hN_pos.ne']

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders.Basic
