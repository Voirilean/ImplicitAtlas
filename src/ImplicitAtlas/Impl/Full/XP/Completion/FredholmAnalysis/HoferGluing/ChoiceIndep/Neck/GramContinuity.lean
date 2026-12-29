import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck.MetricContinuity
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck.AuxHomotopy

/-!
# `L²` convergence of preglued sections and positivity of the kernel transition determinant

Using `MetricContinuity` (Facts A & B), this module proves:
1. `pulledInner_diff_le` & `tendsto_pulledInner_of_L2`: continuity of the pulled-back `L²` inner
   product `B_L(a L, b L)` under `L²`-convergence at `L₀`.
2. `preglue_L2_tendsto` (Fact C): `L²`-convergence of pulled-back preglued sections
   `eW(L)(preglue_L(w₁, w₂)) → eW(L₀)(preglue_{L₀}(w₁, w₂))`.
3. `det_kernelTransition_pos`: the Gram matrix identity `G(L) * C(L) = R(L)` yields
   `0 < LinearMap.det ((κ̃ L₀).symm ∘ (move L).symm ∘ κ̃ L)` for `L` sufficiently close to `L₀`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1500000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck

open MeasureTheory Set Filter Topology Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
  (correctionAnalysis)
open scoped ENNReal ContDiff Manifold

section GramContinuity

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}

/-! ### Part 1: Pulled-back `L²` inner product and bilinear continuity -/

private def metric_t2Space' (α : Type*) [MetricSpace α] : T2Space α := inferInstance

private def srcInvMap {A : FloerTube q} {Lmin Lmax : ℝ}
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1)
    (L₀ : Set.Icc Lmin Lmax) {U : Set (FloerParameterFiber T p r k δ)}
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData U)
    (hγU : ∀ L, (preglueStage d hd L).includeData ∈ U)
    (L : Set.Icc Lmin Lmax) (y : PlaneCoord) : T.E →L[ℝ] T.E :=
  (g.toTrivialization.srcTransport ⟨(preglueStage d hd L).includeData, hγU L⟩ y).symm.toContinuousLinearMap

/-- The pulled-back `L²` inner product on `g.W` at neck length `L`. -/
def pulledInner {A : FloerTube q} {Lmin Lmax : ℝ}
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1)
    (hL2 : ∀ L, (d L).L2Sub = ⊤)
    (L₀ : Set.Icc Lmin Lmax)
    {U : Set (FloerParameterFiber T p r k δ)}
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData U)
    (hγU : ∀ L : Set.Icc Lmin Lmax, (preglueStage d hd L).includeData ∈ U)
    (L : Set.Icc Lmin Lmax) (w₁ w₂ : g.W) : ℝ :=
  (d L).inner ⟨(pulledSrcEquiv d hd L₀ g hγU L).symm w₁, hL2 L ▸ Submodule.mem_top⟩
    ⟨(pulledSrcEquiv d hd L₀ g hγU L).symm w₂, hL2 L ▸ Submodule.mem_top⟩

theorem pulledInner_symm {A : FloerTube q} {Lmin Lmax : ℝ}
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1) (hL2 : ∀ L, (d L).L2Sub = ⊤)
    (L₀ : Set.Icc Lmin Lmax) {U : Set (FloerParameterFiber T p r k δ)}
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData U)
    (hγU : ∀ L, (preglueStage d hd L).includeData ∈ U) (L : Set.Icc Lmin Lmax) (w₁ w₂ : g.W) :
    pulledInner d hd hL2 L₀ g hγU L w₁ w₂ = pulledInner d hd hL2 L₀ g hγU L w₂ w₁ :=
  (d L).inner_symm _ _

theorem pulledInner_nonneg {A : FloerTube q} {Lmin Lmax : ℝ}
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1) (hL2 : ∀ L, (d L).L2Sub = ⊤)
    (L₀ : Set.Icc Lmin Lmax) {U : Set (FloerParameterFiber T p r k δ)}
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData U)
    (hγU : ∀ L, (preglueStage d hd L).includeData ∈ U) (L : Set.Icc Lmin Lmax) (w : g.W) :
    0 ≤ pulledInner d hd hL2 L₀ g hγU L w w :=
  (d L).inner_nonneg _

theorem pulledInner_add_left {A : FloerTube q} {Lmin Lmax : ℝ}
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1) (hL2 : ∀ L, (d L).L2Sub = ⊤)
    (L₀ : Set.Icc Lmin Lmax) {U : Set (FloerParameterFiber T p r k δ)}
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData U)
    (hγU : ∀ L, (preglueStage d hd L).includeData ∈ U) (L : Set.Icc Lmin Lmax) (u v w : g.W) :
    pulledInner d hd hL2 L₀ g hγU L (u + v) w =
      pulledInner d hd hL2 L₀ g hγU L u w + pulledInner d hd hL2 L₀ g hγU L v w := by
  unfold pulledInner
  have h : (⟨(pulledSrcEquiv d hd L₀ g hγU L).symm (u + v), hL2 L ▸ Submodule.mem_top⟩ : (d L).L2Sub) =
      ⟨(pulledSrcEquiv d hd L₀ g hγU L).symm u, hL2 L ▸ Submodule.mem_top⟩ +
      ⟨(pulledSrcEquiv d hd L₀ g hγU L).symm v, hL2 L ▸ Submodule.mem_top⟩ :=
    Subtype.ext (map_add _ u v)
  rw [h, map_add, LinearMap.add_apply]

theorem pulledInner_add_right {A : FloerTube q} {Lmin Lmax : ℝ}
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1) (hL2 : ∀ L, (d L).L2Sub = ⊤)
    (L₀ : Set.Icc Lmin Lmax) {U : Set (FloerParameterFiber T p r k δ)}
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData U)
    (hγU : ∀ L, (preglueStage d hd L).includeData ∈ U) (L : Set.Icc Lmin Lmax) (u v w : g.W) :
    pulledInner d hd hL2 L₀ g hγU L u (v + w) =
      pulledInner d hd hL2 L₀ g hγU L u v + pulledInner d hd hL2 L₀ g hγU L u w := by
  rw [pulledInner_symm, pulledInner_add_left, pulledInner_symm, pulledInner_symm d hd hL2 L₀ g hγU L w u]

theorem pulledInner_smul_left {A : FloerTube q} {Lmin Lmax : ℝ}
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1) (hL2 : ∀ L, (d L).L2Sub = ⊤)
    (L₀ : Set.Icc Lmin Lmax) {U : Set (FloerParameterFiber T p r k δ)}
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData U)
    (hγU : ∀ L, (preglueStage d hd L).includeData ∈ U) (L : Set.Icc Lmin Lmax) (c : ℝ) (u w : g.W) :
    pulledInner d hd hL2 L₀ g hγU L (c • u) w = c * pulledInner d hd hL2 L₀ g hγU L u w := by
  unfold pulledInner
  have h : (⟨(pulledSrcEquiv d hd L₀ g hγU L).symm (c • u), hL2 L ▸ Submodule.mem_top⟩ : (d L).L2Sub) =
      c • ⟨(pulledSrcEquiv d hd L₀ g hγU L).symm u, hL2 L ▸ Submodule.mem_top⟩ :=
    Subtype.ext (_root_.map_smul _ c u)
  rw [h, _root_.map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem pulledInner_sub_left {A : FloerTube q} {Lmin Lmax : ℝ}
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1) (hL2 : ∀ L, (d L).L2Sub = ⊤)
    (L₀ : Set.Icc Lmin Lmax) {U : Set (FloerParameterFiber T p r k δ)}
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData U)
    (hγU : ∀ L, (preglueStage d hd L).includeData ∈ U) (L : Set.Icc Lmin Lmax) (u v w : g.W) :
    pulledInner d hd hL2 L₀ g hγU L (u - v) w =
      pulledInner d hd hL2 L₀ g hγU L u w - pulledInner d hd hL2 L₀ g hγU L v w := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v, pulledInner_add_left, pulledInner_smul_left]; ring

theorem pulledInner_sub_right {A : FloerTube q} {Lmin Lmax : ℝ}
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1) (hL2 : ∀ L, (d L).L2Sub = ⊤)
    (L₀ : Set.Icc Lmin Lmax) {U : Set (FloerParameterFiber T p r k δ)}
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData U)
    (hγU : ∀ L, (preglueStage d hd L).includeData ∈ U) (L : Set.Icc Lmin Lmax) (u v w : g.W) :
    pulledInner d hd hL2 L₀ g hγU L u (v - w) =
      pulledInner d hd hL2 L₀ g hγU L u v - pulledInner d hd hL2 L₀ g hγU L u w := by
  rw [pulledInner_symm, pulledInner_sub_left, pulledInner_symm, pulledInner_symm d hd hL2 L₀ g hγU L w u]

theorem pulledInner_cauchy_schwarz {A : FloerTube q} {Lmin Lmax : ℝ}
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1) (hL2 : ∀ L, (d L).L2Sub = ⊤)
    (L₀ : Set.Icc Lmin Lmax) {U : Set (FloerParameterFiber T p r k δ)}
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData U)
    (hγU : ∀ L, (preglueStage d hd L).includeData ∈ U) (L : Set.Icc Lmin Lmax) (v w : g.W) :
    |pulledInner d hd hL2 L₀ g hγU L v w| ≤
      Real.sqrt (pulledInner d hd hL2 L₀ g hγU L v v) *
        Real.sqrt (pulledInner d hd hL2 L₀ g hγU L w w) := by
  set B := pulledInner d hd hL2 L₀ g hγU L
  have hvv : 0 ≤ B v v := pulledInner_nonneg d hd hL2 L₀ g hγU L v
  have hww : 0 ≤ B w w := pulledInner_nonneg d hd hL2 L₀ g hγU L w
  by_cases hw0 : B w w = 0
  · have hweq : w = 0 := by
      have h0 := ((d L).inner_pos _).1 hw0
      have h1 : (pulledSrcEquiv d hd L₀ g hγU L).symm w = 0 := congrArg Subtype.val h0
      exact (pulledSrcEquiv d hd L₀ g hγU L).symm.injective (h1.trans (map_zero _).symm)
    subst hweq
    have h0 : B v 0 = 0 := by
      have := pulledInner_smul_left d hd hL2 L₀ g hγU L 0 0 v
      rw [zero_smul, zero_mul, pulledInner_symm] at this
      exact this
    rw [h0, abs_zero]; positivity
  · have hww_pos : 0 < B w w := lt_of_le_of_ne hww (Ne.symm hw0)
    set t : ℝ := -(B v w) / B w w
    have hq : 0 ≤ B (v + t • w) (v + t • w) := pulledInner_nonneg d hd hL2 L₀ g hγU L _
    have hq_exp : B (v + t • w) (v + t • w) = B v v + 2 * t * B v w + t ^ 2 * B w w := by
      dsimp only [B]
      rw [pulledInner_add_left, pulledInner_add_right, pulledInner_add_right,
        pulledInner_smul_left, pulledInner_symm d hd hL2 L₀ g hγU L v (t • w),
        pulledInner_smul_left, pulledInner_symm d hd hL2 L₀ g hγU L (t • w) (t • w),
        pulledInner_smul_left, pulledInner_symm d hd hL2 L₀ g hγU L w (t • w),
        pulledInner_smul_left, pulledInner_symm d hd hL2 L₀ g hγU L w v]
      ring
    rw [hq_exp] at hq
    have hsq : (B v w) ^ 2 ≤ B v v * B w w := by
      have h1 : B v v + 2 * t * B v w + t ^ 2 * B w w = B v v - (B v w) ^ 2 / B w w := by
        dsimp [t]; field_simp [hww_pos.ne']; ring
      have h2 : (B v w) ^ 2 / B w w ≤ B v v := by linarith
      exact (div_le_iff₀ hww_pos).1 h2
    rw [← Real.sqrt_mul hvv]
    exact abs_le_of_sq_le_sq (by rw [Real.sq_sqrt (mul_nonneg hvv hww)]; exact hsq)
      (Real.sqrt_nonneg _)

theorem pulledInner_add_sq_le {A : FloerTube q} {Lmin Lmax : ℝ}
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1) (hL2 : ∀ L, (d L).L2Sub = ⊤)
    (L₀ : Set.Icc Lmin Lmax) {U : Set (FloerParameterFiber T p r k δ)}
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData U)
    (hγU : ∀ L, (preglueStage d hd L).includeData ∈ U) (L : Set.Icc Lmin Lmax) (u v : g.W) :
    pulledInner d hd hL2 L₀ g hγU L (u + v) (u + v) ≤
      2 * pulledInner d hd hL2 L₀ g hγU L u u + 2 * pulledInner d hd hL2 L₀ g hγU L v v := by
  have hdiff : 0 ≤ pulledInner d hd hL2 L₀ g hγU L (u - v) (u - v) :=
    pulledInner_nonneg d hd hL2 L₀ g hγU L _
  rw [pulledInner_sub_left, pulledInner_sub_right, pulledInner_sub_right,
    pulledInner_symm d hd hL2 L₀ g hγU L v u] at hdiff
  rw [pulledInner_add_left, pulledInner_add_right, pulledInner_add_right,
    pulledInner_symm d hd hL2 L₀ g hγU L v u]
  linarith

/-- Uniform relative comparison of `pulledInner L` against `pulledInner L₀` on `g.W`. -/
theorem pulledInner_diff_le {A : FloerTube q} {Lmin Lmax : ℝ}
    (htube : PreglueTubeCondition m₁ m₂ A Lmin)
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1) (hL2 : ∀ L, (d L).L2Sub = ⊤)
    (L₀ : Set.Icc Lmin Lmax) {U : Set (FloerParameterFiber T p r k δ)}
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData U)
    (hγU : ∀ L, (preglueStage d hd L).includeData ∈ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : Set.Icc Lmin Lmax in 𝓝 L₀, ∀ w₁ w₂ : g.W,
      |pulledInner d hd hL2 L₀ g hγU L w₁ w₂ - pulledInner d hd hL2 L₀ g hγU L₀ w₁ w₂| ≤
        ε * Real.sqrt (pulledInner d hd hL2 L₀ g hγU L₀ w₁ w₁) *
            Real.sqrt (pulledInner d hd hL2 L₀ g hγU L₀ w₂ w₂) := by
  have hev := metric_transport_unif_close htube d hd L₀ g hγU hε
  filter_upwards [hev] with L hL w₁ w₂
  obtain ⟨ξ₁, hξ₁⟩ := g.toTrivialization.srcRef.isRealization.exists_rep w₁
  obtain ⟨ξ₂, hξ₂⟩ := g.toTrivialization.srcRef.isRealization.exists_rep w₂
  have hrep1_L := pulledSrcEquiv_symm_rep d hd L₀ g hγU L w₁ ξ₁ hξ₁
  have hrep2_L := pulledSrcEquiv_symm_rep d hd L₀ g hγU L w₂ ξ₂ hξ₂
  have hrep1_0 : (d L₀).glued.src.rel ((pulledSrcEquiv d hd L₀ g hγU L₀).symm w₁) ξ₁ := by
    refine source_rel_congr_ae' (d L₀).glued.src (pulledSrcEquiv_symm_rep d hd L₀ g hγU L₀ w₁ ξ₁ hξ₁)
      (Eventually.of_forall fun y => ?_)
    rw [geom_srcTransport_ref g (hγU L₀) y]; rfl
  have hrep2_0 : (d L₀).glued.src.rel ((pulledSrcEquiv d hd L₀ g hγU L₀).symm w₂) ξ₂ := by
    refine source_rel_congr_ae' (d L₀).glued.src (pulledSrcEquiv_symm_rep d hd L₀ g hγU L₀ w₂ ξ₂ hξ₂)
      (Eventually.of_forall fun y => ?_)
    rw [geom_srcTransport_ref g (hγU L₀) y]; rfl
  obtain ⟨hint_L, hinner_L⟩ := (d L).inner_l2 _ _ _ _ (hL2 L ▸ Submodule.mem_top)
    (hL2 L ▸ Submodule.mem_top) hrep1_L hrep2_L
  obtain ⟨hint_0, hinner_0⟩ := (d L₀).inner_l2 _ _ _ _ (hL2 L₀ ▸ Submodule.mem_top)
    (hL2 L₀ ▸ Submodule.mem_top) hrep1_0 hrep2_0
  obtain ⟨hint_11, hinner_11⟩ := (d L₀).inner_l2 _ _ _ _ (hL2 L₀ ▸ Submodule.mem_top)
    (hL2 L₀ ▸ Submodule.mem_top) hrep1_0 hrep1_0
  obtain ⟨hint_22, hinner_22⟩ := (d L₀).inner_l2 _ _ _ _ (hL2 L₀ ▸ Submodule.mem_top)
    (hL2 L₀ ▸ Submodule.mem_top) hrep2_0 hrep2_0
  unfold pulledInner
  rw [hinner_L, hinner_0, hinner_11, hinner_22, ← integral_sub hint_L hint_0]
  set f₁ : PlaneCoord → ℝ := fun y =>
    (d L₀).glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint (d L₀).glued.stage.map y) (ξ₁ y) (ξ₁ y)
  set f₂ : PlaneCoord → ℝ := fun y =>
    (d L₀).glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint (d L₀).glued.stage.map y) (ξ₂ y) (ξ₂ y)
  set Δ : PlaneCoord → ℝ := fun y =>
    (d L).glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint (d L).glued.stage.map y)
      (g.toTrivialization.srcTransport ⟨(preglueStage d hd L).includeData, hγU L⟩ y (ξ₁ y))
      (g.toTrivialization.srcTransport ⟨(preglueStage d hd L).includeData, hγU L⟩ y (ξ₂ y)) -
    (d L₀).glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint (d L₀).glued.stage.map y) (ξ₁ y) (ξ₂ y)
  have hpw_le : ∀ t : ℝ, 0 < t → ∀ y : PlaneCoord,
      |Δ y| ≤ (ε / 2) * (t * f₁ y + t⁻¹ * f₂ y) := fun t ht y => by
    have h1 := hL y (ξ₁ y) (ξ₂ y)
    have hsq : 0 ≤ (Real.sqrt t * Real.sqrt (f₁ y) - Real.sqrt t⁻¹ * Real.sqrt (f₂ y)) ^ 2 := sq_nonneg _
    have hmul : Real.sqrt t * Real.sqrt t⁻¹ = 1 := by
      rw [← Real.sqrt_mul ht.le, mul_inv_cancel₀ ht.ne', Real.sqrt_one]
    have h2 : 2 * (Real.sqrt (f₁ y) * Real.sqrt (f₂ y)) ≤ t * f₁ y + t⁻¹ * f₂ y := by
      have hf1 : 0 ≤ f₁ y := floerMetric_nonneg' _ _ _ _
      have hf2 : 0 ≤ f₂ y := floerMetric_nonneg' _ _ _ _
      have hexp : (Real.sqrt t * Real.sqrt (f₁ y) - Real.sqrt t⁻¹ * Real.sqrt (f₂ y)) ^ 2 =
          t * f₁ y - 2 * (Real.sqrt (f₁ y) * Real.sqrt (f₂ y)) + t⁻¹ * f₂ y := by
        calc (Real.sqrt t * Real.sqrt (f₁ y) - Real.sqrt t⁻¹ * Real.sqrt (f₂ y)) ^ 2
            = (Real.sqrt t) ^ 2 * (Real.sqrt (f₁ y)) ^ 2 -
              2 * (Real.sqrt t * Real.sqrt t⁻¹) * (Real.sqrt (f₁ y) * Real.sqrt (f₂ y)) +
              (Real.sqrt t⁻¹) ^ 2 * (Real.sqrt (f₂ y)) ^ 2 := by ring
          _ = t * f₁ y - 2 * (Real.sqrt (f₁ y) * Real.sqrt (f₂ y)) + t⁻¹ * f₂ y := by
              rw [Real.sq_sqrt ht.le, Real.sq_sqrt hf1, Real.sq_sqrt (inv_nonneg.2 ht.le),
                Real.sq_sqrt hf2, hmul]; ring
      linarith
    calc |Δ y| ≤ ε * Real.sqrt (f₁ y) * Real.sqrt (f₂ y) := h1
      _ = (ε / 2) * (2 * (Real.sqrt (f₁ y) * Real.sqrt (f₂ y))) := by ring
      _ ≤ (ε / 2) * (t * f₁ y + t⁻¹ * f₂ y) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hint_bound : ∀ t : ℝ, 0 < t →
      |∫ y in periodStrip, Δ y| ≤ (ε / 2) * (t * (∫ y in periodStrip, f₁ y) + t⁻¹ * (∫ y in periodStrip, f₂ y)) := by
    intro t ht
    have hint_11' : IntegrableOn f₁ periodStrip volume := hint_11
    have hint_22' : IntegrableOn f₂ periodStrip volume := hint_22
    have hdom_int : IntegrableOn (fun y => (ε / 2) * (t * f₁ y + t⁻¹ * f₂ y)) periodStrip volume :=
      ((hint_11'.const_mul t).add (hint_22'.const_mul t⁻¹)).const_mul (ε / 2)
    have h1 := abs_integral_le_integral_abs (f := Δ) (μ := volume.restrict periodStrip)
    have h2 : ∫ y in periodStrip, |Δ y| ≤ ∫ y in periodStrip, (ε / 2) * (t * f₁ y + t⁻¹ * f₂ y) :=
      integral_mono (hint_L.sub hint_0).abs hdom_int (hpw_le t ht)
    rw [integral_mul_left, integral_add (hint_11'.const_mul t) (hint_22'.const_mul t⁻¹),
      integral_mul_left, integral_mul_left] at h2
    exact h1.trans h2
  set I₁ : ℝ := ∫ y in periodStrip, f₁ y
  set I₂ : ℝ := ∫ y in periodStrip, f₂ y
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun y => floerMetric_nonneg' _ _ _ _
  have hI₂ : 0 ≤ I₂ := integral_nonneg fun y => floerMetric_nonneg' _ _ _ _
  by_cases h10 : I₁ = 0
  · refine le_of_forall_pos_le_add fun η hη => ?_
    have hI₂_ge : 0 ≤ I₂ := hI₂
    set t : ℝ := max 1 (ε * (I₂ + 1) / (2 * η))
    have ht : 0 < t := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hle := hint_bound t ht
    rw [h10, mul_zero, zero_add] at hle
    have ht_ge : ε * (I₂ + 1) / (2 * η) ≤ t := le_max_right _ _
    have hinv : t⁻¹ ≤ 2 * η / (ε * (I₂ + 1)) := by
      rw [inv_le_comm₀ ht (div_pos (by positivity) (by positivity))]
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using ht_ge
    have hsmall : (ε / 2) * (t⁻¹ * I₂) ≤ η := by
      calc (ε / 2) * (t⁻¹ * I₂)
          ≤ (ε / 2) * (2 * η / (ε * (I₂ + 1)) * I₂) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv hI₂_ge) (by positivity)
        _ = η * (I₂ / (I₂ + 1)) := by field_simp [hε.ne', show I₂ + 1 ≠ 0 by linarith]; ring
        _ ≤ η * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).2 (by linarith)) hη.le
        _ = η := mul_one η
    change |∫ y in periodStrip, Δ y| ≤ ε * Real.sqrt I₁ * Real.sqrt I₂ + η
    rw [h10, Real.sqrt_zero, mul_zero, zero_mul, zero_add]
    exact hle.trans hsmall
  · by_cases h20 : I₂ = 0
    · refine le_of_forall_pos_le_add fun η hη => ?_
      set t : ℝ := min 1 (2 * η / (ε * (I₁ + 1)))
      have ht : 0 < t := lt_min one_pos (div_pos (by positivity) (by positivity))
      have hle := hint_bound t ht
      rw [h20, mul_zero, add_zero] at hle
      have ht_le : t ≤ 2 * η / (ε * (I₁ + 1)) := min_le_right _ _
      have hsmall : (ε / 2) * (t * I₁) ≤ η := by
        calc (ε / 2) * (t * I₁)
            ≤ (ε / 2) * (2 * η / (ε * (I₁ + 1)) * I₁) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht_le hI₁) (by positivity)
          _ = η * (I₁ / (I₁ + 1)) := by field_simp [hε.ne', show I₁ + 1 ≠ 0 by linarith]; ring
          _ ≤ η * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).2 (by linarith)) hη.le
          _ = η := mul_one η
      change |∫ y in periodStrip, Δ y| ≤ ε * Real.sqrt I₁ * Real.sqrt I₂ + η
      rw [h20, Real.sqrt_zero, mul_zero, zero_add]
      exact hle.trans hsmall
    · have h1p : 0 < I₁ := lt_of_le_of_ne hI₁ (Ne.symm h10)
      have h2p : 0 < I₂ := lt_of_le_of_ne hI₂ (Ne.symm h20)
      set t : ℝ := Real.sqrt (I₂ / I₁)
      have ht : 0 < t := Real.sqrt_pos.2 (div_pos h2p h1p)
      have hle := hint_bound t ht
      have heq : (ε / 2) * (t * I₁ + t⁻¹ * I₂) = ε * Real.sqrt I₁ * Real.sqrt I₂ := by
        have ht1 : t * I₁ = Real.sqrt I₁ * Real.sqrt I₂ := by
          dsimp [t]; rw [Real.sqrt_div hI₂, div_mul_eq_mul_div]
          field_simp [(Real.sqrt_pos.2 h1p).ne']
          calc Real.sqrt I₂ * I₁
              = Real.sqrt I₂ * (Real.sqrt I₁ * Real.sqrt I₁) := by rw [Real.mul_self_sqrt hI₁]
            _ = Real.sqrt I₁ * Real.sqrt I₂ * Real.sqrt I₁ := by ring
        have ht2 : t⁻¹ * I₂ = Real.sqrt I₁ * Real.sqrt I₂ := by
          dsimp [t]; rw [Real.sqrt_div hI₂, inv_div, div_mul_eq_mul_div]
          field_simp [(Real.sqrt_pos.2 h2p).ne']
          rw [mul_assoc, Real.mul_self_sqrt hI₂]
        rw [ht1, ht2]; ring
      rwa [heq] at hle

/-- Continuity of `L ↦ pulledInner L (a L) (b L)` whenever `a L → a L₀` and `b L → b L₀` in `L²₀`. -/
theorem tendsto_pulledInner_of_L2 {A : FloerTube q} {Lmin Lmax : ℝ}
    (htube : PreglueTubeCondition m₁ m₂ A Lmin)
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1) (hL2 : ∀ L, (d L).L2Sub = ⊤)
    (L₀ : Set.Icc Lmin Lmax) {U : Set (FloerParameterFiber T p r k δ)}
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData U)
    (hγU : ∀ L, (preglueStage d hd L).includeData ∈ U)
    {a b : Set.Icc Lmin Lmax → g.W}
    (ha : Tendsto (fun L => pulledInner d hd hL2 L₀ g hγU L₀ (a L - a L₀) (a L - a L₀)) (𝓝 L₀) (𝓝 0))
    (hb : Tendsto (fun L => pulledInner d hd hL2 L₀ g hγU L₀ (b L - b L₀) (b L - b L₀)) (𝓝 L₀) (𝓝 0)) :
    Tendsto (fun L => pulledInner d hd hL2 L₀ g hγU L (a L) (b L)) (𝓝 L₀)
      (𝓝 (pulledInner d hd hL2 L₀ g hγU L₀ (a L₀) (b L₀))) := by
  set B := pulledInner d hd hL2 L₀ g hγU
  have hbd_a : ∀ᶠ L in 𝓝 L₀, Real.sqrt (B L₀ (a L) (a L)) ≤ Real.sqrt (2 * B L₀ (a L₀) (a L₀) + 2) := by
    filter_upwards [ha.eventually (Iio_mem_nhds one_pos)] with L hL
    refine Real.sqrt_le_sqrt ?_
    have h1 := pulledInner_add_sq_le d hd hL2 L₀ g hγU L₀ (a L₀) (a L - a L₀)
    rw [add_sub_cancel] at h1; linarith
  have hbd_b : ∀ᶠ L in 𝓝 L₀, Real.sqrt (B L₀ (b L) (b L)) ≤ Real.sqrt (2 * B L₀ (b L₀) (b L₀) + 2) := by
    filter_upwards [hb.eventually (Iio_mem_nhds one_pos)] with L hL
    refine Real.sqrt_le_sqrt ?_
    have h1 := pulledInner_add_sq_le d hd hL2 L₀ g hγU L₀ (b L₀) (b L - b L₀)
    rw [add_sub_cancel] at h1; linarith
  set Ma : ℝ := Real.sqrt (2 * B L₀ (a L₀) (a L₀) + 2) + 1
  set Mb : ℝ := Real.sqrt (2 * B L₀ (b L₀) (b L₀) + 2) + 1
  have hMa : 0 < Ma := by dsimp [Ma]; positivity
  have hMb : 0 < Mb := by dsimp [Mb]; positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hdiff := pulledInner_diff_le htube d hd hL2 L₀ g hγU (ε := ε / (3 * Ma * Mb)) (by positivity)
  have ha_ev := ha.eventually (Iio_mem_nhds (show 0 < (ε / (3 * Mb)) ^ 2 by positivity))
  have hb_ev := hb.eventually (Iio_mem_nhds (show 0 < (ε / (3 * (Real.sqrt (B L₀ (a L₀) (a L₀)) + 1))) ^ 2 by positivity))
  filter_upwards [hdiff, hbd_a, hbd_b, ha_ev, hb_ev] with L hL hba hbb hLa hLb
  rw [Real.dist_eq]
  have hsplit : B L (a L) (b L) - B L₀ (a L₀) (b L₀) =
      (B L (a L) (b L) - B L₀ (a L) (b L)) +
      B L₀ (a L - a L₀) (b L) + B L₀ (a L₀) (b L - b L₀) := by
    dsimp only [B]; rw [pulledInner_sub_left, pulledInner_sub_right]; ring
  rw [hsplit]
  have ht1 : |B L (a L) (b L) - B L₀ (a L) (b L)| < ε / 3 := by
    have h1 := hL (a L) (b L)
    have hna : Real.sqrt (B L₀ (a L) (a L)) < Ma := by dsimp [Ma]; linarith
    have hnb : Real.sqrt (B L₀ (b L) (b L)) < Mb := by dsimp [Mb]; linarith
    calc |B L (a L) (b L) - B L₀ (a L) (b L)|
        ≤ (ε / (3 * Ma * Mb)) * Real.sqrt (B L₀ (a L) (a L)) * Real.sqrt (B L₀ (b L) (b L)) := h1
      _ ≤ (ε / (3 * Ma * Mb)) * Ma * Real.sqrt (B L₀ (b L) (b L)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hna.le (by positivity)) (Real.sqrt_nonneg _)
      _ < (ε / (3 * Ma * Mb)) * Ma * Mb :=
          mul_lt_mul_of_pos_left hnb (by positivity)
      _ = ε / 3 := by field_simp [hMa.ne', hMb.ne']; ring
  have ht2 : |B L₀ (a L - a L₀) (b L)| < ε / 3 := by
    have hcs := pulledInner_cauchy_schwarz d hd hL2 L₀ g hγU L₀ (a L - a L₀) (b L)
    have hrt : Real.sqrt (B L₀ (a L - a L₀) (a L - a L₀)) < ε / (3 * Mb) := by
      rw [Real.sqrt_lt' (by positivity)]; exact hLa
    have hnb : Real.sqrt (B L₀ (b L) (b L)) < Mb := by dsimp [Mb]; linarith
    calc |B L₀ (a L - a L₀) (b L)|
        ≤ Real.sqrt (B L₀ (a L - a L₀) (a L - a L₀)) * Real.sqrt (B L₀ (b L) (b L)) := hcs
      _ ≤ Real.sqrt (B L₀ (a L - a L₀) (a L - a L₀)) * Mb :=
          mul_le_mul_of_nonneg_left hnb.le (Real.sqrt_nonneg _)
      _ < (ε / (3 * Mb)) * Mb := mul_lt_mul_of_pos_right hrt hMb
      _ = ε / 3 := by field_simp [hMb.ne']; ring
  have ht3 : |B L₀ (a L₀) (b L - b L₀)| < ε / 3 := by
    have hcs := pulledInner_cauchy_schwarz d hd hL2 L₀ g hγU L₀ (a L₀) (b L - b L₀)
    have hrt : Real.sqrt (B L₀ (b L - b L₀) (b L - b L₀)) < ε / (3 * (Real.sqrt (B L₀ (a L₀) (a L₀)) + 1)) := by
      rw [Real.sqrt_lt' (by positivity)]; exact hLb
    have hpos : 0 < Real.sqrt (B L₀ (a L₀) (a L₀)) + 1 := by positivity
    calc |B L₀ (a L₀) (b L - b L₀)|
        ≤ Real.sqrt (B L₀ (a L₀) (a L₀)) * Real.sqrt (B L₀ (b L - b L₀) (b L - b L₀)) := hcs
      _ ≤ (Real.sqrt (B L₀ (a L₀) (a L₀)) + 1) * Real.sqrt (B L₀ (b L - b L₀) (b L - b L₀)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ < (Real.sqrt (B L₀ (a L₀) (a L₀)) + 1) * (ε / (3 * (Real.sqrt (B L₀ (a L₀) (a L₀)) + 1))) :=
          mul_lt_mul_of_pos_left hrt hpos
      _ = ε / 3 := by field_simp [hpos.ne']; ring
  calc |(B L (a L) (b L) - B L₀ (a L) (b L)) + B L₀ (a L - a L₀) (b L) + B L₀ (a L₀) (b L - b L₀)|
      ≤ |(B L (a L) (b L) - B L₀ (a L) (b L)) + B L₀ (a L - a L₀) (b L)| + |B L₀ (a L₀) (b L - b L₀)| :=
        abs_add_le _ _
    _ ≤ |B L (a L) (b L) - B L₀ (a L) (b L)| + |B L₀ (a L - a L₀) (b L)| + |B L₀ (a L₀) (b L - b L₀)| :=
        add_le_add_right (abs_add_le _ _) _
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add ht1 ht2) ht3
    _ = ε := by ring

/-! ### Part 2: `L²` convergence of pulled-back preglued sections (Fact C) -/

/-- Local `L²` convergence on a single chart ball `B = ball z₀ rad` for a shifted cutoff section
`y ↦ floerCut (sideSign * y 1) • ((σs L y)⁻¹ (ξ(y + !₂[0, shiftSign * L])) - ξ(y + !₂[0, shiftSign * L₀]))`
integrated over `B ∩ {y | 1 ≤ sideSign * y 1}`. -/
private theorem preglue_ball_L2_tendsto {A : FloerTube q} {Lmin Lmax : ℝ}
    (htube : PreglueTubeCondition m₁ m₂ A Lmin)
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1)
    (L₀ : Set.Icc Lmin Lmax) {U : Set (FloerParameterFiber T p r k δ)}
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData U)
    (hγU : ∀ L, (preglueStage d hd L).includeData ∈ U)
    {p' q' : FloerEnd T} (m_side : FloerModelledDatum T p' q' k δ)
    (shiftSign sideSign : ℝ) (w_side : m_side.W) (ξ : PlaneCoord → T.E)
    (hξ_rel : m_side.src.rel w_side ξ)
    (z₀ : PlaneCoord) (b_chart : T.M) (rad : ℝ) (hrad : 0 < rad)
    (hU3_u0 : (d L₀).glued.stage.map.inPatch b_chart (Metric.ball z₀ (3 * rad)))
    (hU3_side : m_side.stage.map.inPatch b_chart (Metric.ball (z₀ + !₂[0, shiftSign * L₀.1]) (3 * rad)))
    (hmatch : ∀ (L : Set.Icc Lmin Lmax) (y : PlaneCoord), 1 ≤ sideSign * y 1 →
      (d L).glued.stage.map.outward true y = m_side.stage.map.outward true (y + !₂[0, shiftSign * L.1])) :
    Tendsto (fun L : Set.Icc Lmin Lmax =>
      ∫⁻ y in Metric.ball z₀ rad ∩ {y : PlaneCoord | 1 ≤ sideSign * y 1},
        ENNReal.ofReal ((d L₀).glued.stage.includeData.1.raw.floerMetric (y 1)
          (floerPoint (d L₀).glued.stage.map y)
          (floerCut (sideSign * y 1) •
            (srcInvMap d hd L₀ g hγU L y (ξ (y + !₂[0, shiftSign * L.1])) -
              ξ (y + !₂[0, shiftSign * L₀.1])))
          (floerCut (sideSign * y 1) •
            (srcInvMap d hd L₀ g hγU L y (ξ (y + !₂[0, shiftSign * L.1])) -
              ξ (y + !₂[0, shiftSign * L₀.1])))))
      (𝓝 L₀) (𝓝 0) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI : FiniteDimensional ℝ T.E := T.σ.finite
  let F := (d L₀).glued.stage.includeData.1.raw
  set B := Metric.ball z₀ rad
  set U₂ := Metric.ball z₀ (2 * rad)
  set V₂ := Metric.ball (z₀ + !₂[0, shiftSign * L₀.1]) (2 * rad)
  have hB_cl : IsCompact (closure B) :=
    (isCompact_closedBall z₀ rad).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall
  -- 1. Metric upper bound on `closure B`: `F.floerMetric (y 1) (u_{L₀} y) v v ≤ C_m * ‖T.toCoords b_chart (u_{L₀} y) v‖^2`
  have hu0_cont : Continuous (floerPoint (d L₀).glued.stage.map) := Tube.outward_cont (d L₀).glued.stage.map true
  have hB_in : (d L₀).glued.stage.map.inPatch b_chart B := fun y hy =>
    hU3_u0 (closure_mono (Metric.ball_subset_ball (by linarith)) hy)
  let K_chart : Set T.E := (extChartAt T.I b_chart ∘ floerPoint (d L₀).glued.stage.map) '' closure B
  have hKchart_cpt : IsCompact K_chart :=
    hB_cl.image_of_continuousOn ((continuousOn_extChartAt b_chart).comp hu0_cont.continuousOn hB_in)
  have hKchart_sub : K_chart ⊆ (extChartAt T.I b_chart).target := by
    rintro _ ⟨y, hy, rfl⟩; exact (extChartAt T.I b_chart).map_source (hB_in hy)
  obtain ⟨_, C_m, _, hCm_pos, hmet_bd⟩ := exists_chart_metric_bounds (d L₀).glued.stage b_chart hKchart_cpt hKchart_sub
  -- 2. Coordinate vector function `g₀(y) = T.toCoords b_chart (m_side.u (y + !₂[0, shiftSign * L₀])) (ξ (y + !₂[0, shiftSign * L₀]))` is `L²(U₂)`!
  let dimE : ℕ := Module.finrank ℝ T.E
  haveI : T2Space T.E := metric_t2Space' T.E
  haveI : T2Space (Fin dimE → ℝ) := metric_t2Space' (Fin dimE → ℝ)
  let frameE : T.E ≃L[ℝ] (Fin dimE → ℝ) := (Module.finBasis ℝ T.E).equivFun.toContinuousLinearEquiv
  let P_side : FloerPatch m_side.stage.includeData.1.raw :=
    { base := b_chart
      dim := dimE
      frame := frameE
      region := V₂
      isOpen_region := isOpen_ball
      isCompact_closure := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
        Metric.closure_ball_subset_closedBall
      inPatch := fun w hw => hU3_side (closure_mono (Metric.ball_subset_ball (by linarith)) hw) }
  have hξ_memL2_V₂ : Memℒp (fun w => T.toCoords b_chart (m_side.stage.map.outward true w) (ξ w))
      2 (volume.restrict V₂) := by
    have hsob := (m_side.src.isRealization.rep_mem w_side ξ hξ_rel).2.1 P_side
    have hcomp : ∀ i : Fin dimE, Memℒp (fun w => P_side.expr ξ w i) 2 (volume.restrict V₂) := fun i => by
      obtain ⟨G, hG⟩ := hsob i
      have h00 : (0, 0) ∈ chartMultiIndices k := by simp [chartMultiIndices]
      exact (hG (0, 0) h00).2.ae_eq (hG (0, 0) h00).1.symm
    have hsum_mem : Memℒp (fun w => ∑ i : Fin dimE, (P_side.expr ξ w i) • frameE.symm (Pi.single i 1))
        2 (volume.restrict V₂) := by
      refine memℒp_finset_sum Finset.univ fun i _ => ?_
      let v₀ : T.E := frameE.symm (Pi.single i 1)
      have hasm : AEStronglyMeasurable (fun w => (P_side.expr ξ w i) • v₀) (volume.restrict V₂) :=
        ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v₀).continuous).comp_aestronglyMeasurable
          (hcomp i).aestronglyMeasurable
      refine ((hcomp i).const_mul ‖v₀‖).mono hasm (Eventually.of_forall fun w => ?_)
      rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), mul_comm]
    refine hsum_mem.ae_eq (Eventually.of_forall fun w => ?_)
    have hexp : P_side.expr ξ w = ∑ i : Fin dimE, (P_side.expr ξ w i) • (Pi.single i (1 : ℝ) : Fin dimE → ℝ) := by
      ext j; simp [Pi.single_apply]
    have hmap : frameE.symm (P_side.expr ξ w) =
        ∑ i : Fin dimE, (P_side.expr ξ w i) • frameE.symm (Pi.single i (1 : ℝ) : Fin dimE → ℝ) := by
      conv_lhs => rw [hexp]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => _root_.map_smul frameE.symm _ _
    rw [← hmap]
    exact frameE.symm_apply_apply _
  let g₀ : PlaneCoord → T.E := fun y =>
    T.toCoords b_chart (m_side.stage.map.outward true (y + !₂[0, shiftSign * L₀.1]))
      (ξ (y + !₂[0, shiftSign * L₀.1]))
  have hshift_U₂ : (· + !₂[0, shiftSign * L₀.1]) '' U₂ = V₂ := by
    ext w; constructor
    · rintro ⟨y, hy, rfl⟩; simpa [U₂, V₂, Metric.mem_ball, dist_eq_norm] using hy
    · intro hw; refine ⟨w - !₂[0, shiftSign * L₀.1], ?_, sub_add_cancel _ _⟩
      simpa [U₂, V₂, Metric.mem_ball, dist_eq_norm, sub_eq_add_neg, add_assoc] using hw
  have hg₀_memL2 : Memℒp g₀ 2 (volume.restrict U₂) := by
    have hmp : MeasurePreserving (· + !₂[0, shiftSign * L₀.1]) (volume.restrict U₂) (volume.restrict V₂) := by
      rw [← hshift_U₂]
      refine ⟨(measurableEmbedding_addRight _).measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply (measurable_add_const _) hs,
        Measure.restrict_apply (measurable_add_const _ hs),
        Measure.restrict_apply hs, ← measure_preimage_add_right volume !₂[0, shiftSign * L₀.1] (s ∩ _)]
      congr 1; ext y; simp
    exact hξ_memL2_V₂.comp_measurePreserving hmp
  -- 3. `L²(B)` shift convergence `g₀(· + !₂[0, shiftSign * (L - L₀)]) → g₀` via `tendsto_eLpNorm_restrict_translate`
  have hshift_cont : Continuous (fun L : Set.Icc Lmin Lmax => (!₂[0, shiftSign * (L.1 - L₀.1)] : PlaneCoord)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
    fin_cases j
    · exact continuous_const
    · exact continuous_const.mul (continuous_subtype_val.sub continuous_const)
  have hshift_tend : Tendsto (fun L : Set.Icc Lmin Lmax => (!₂[0, shiftSign * (L.1 - L₀.1)] : PlaneCoord))
      (𝓝 L₀) (𝓝 0) := by
    have h0 : (!₂[(0 : ℝ), shiftSign * (L₀.1 - L₀.1)] : PlaneCoord) = 0 := by ext j; fin_cases j <;> simp
    rw [← h0]; exact hshift_cont.continuousAt
  have hg₀_shift_tend : Tendsto (fun L : Set.Icc Lmin Lmax =>
      eLpNorm (fun y => g₀ (y + !₂[0, shiftSign * (L.1 - L₀.1)]) - g₀ y) 2 (volume.restrict B))
      (𝓝 L₀) (𝓝 0) :=
    (tendsto_eLpNorm_restrict_translate isOpen_ball isOpen_ball hB_cl
      (Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith)))
      hg₀_memL2).comp hshift_tend
  -- 4. Uniform `C⁰` convergence `M(L, y) → id` on `closure B` where `M(L, y) = toCoords(u_{L₀} y) ∘ (σs L y)⁻¹ ∘ fromCoords(u_L y)`
  have hM_unif : ∀ η : ℝ, 0 < η → ∀ᶠ L : Set.Icc Lmin Lmax in 𝓝 L₀, ∀ y ∈ closure B,
      (d L).glued.stage.map.outward true y ∈ (extChartAt T.I b_chart).source ∧
      ‖(T.toCoords b_chart (floerPoint (d L₀).glued.stage.map y)).comp
        ((srcInvMap d hd L₀ g hγU L y).comp
          (T.fromCoords b_chart (floerPoint (d L).glued.stage.map y))) -
        ContinuousLinearMap.id ℝ T.E‖ < η := by
    intro η hη
    have hcont_out := continuous_preglue_outward htube d hd
    refine hB_cl.eventually_forall_of_forall_eventually fun y₀ hy₀ => ?_
    have hy0_src : floerPoint (d L₀).glued.stage.map y₀ ∈ (extChartAt T.I b_chart).source := hB_in hy₀
    obtain ⟨V₁, V₂', hV₁, hV₂', hm₁, hm₂, hsmP⟩ :=
      g.transport.smooth_in_charts _ _ (g.transport.diag_mem _) b_chart b_chart hy0_src hy0_src
    let P_chart : T.E × T.E → (T.E →L[ℝ] T.E) := fun p =>
      (T.toCoords b_chart ((extChartAt T.I b_chart).symm p.2)).comp
        ((g.transport.map ((extChartAt T.I b_chart).symm p.1) ((extChartAt T.I b_chart).symm p.2)).comp
          (T.fromCoords b_chart ((extChartAt T.I b_chart).symm p.1)))
    let B_clm : Set.Icc Lmin Lmax × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
      P_chart (extChartAt T.I b_chart (floerPoint (d L₀).glued.stage.map z.2),
        extChartAt T.I b_chart (floerPoint (d z.1).glued.stage.map z.2))
    have hB_cont : ContinuousAt B_clm (L₀, y₀) := by
      have hc1 : ContinuousAt (fun z : Set.Icc Lmin Lmax × PlaneCoord =>
          extChartAt T.I b_chart (floerPoint (d L₀).glued.stage.map z.2)) (L₀, y₀) :=
        ContinuousAt.comp
          ((continuousOn_extChartAt b_chart).continuousAt ((isOpen_extChartAt_source b_chart).mem_nhds hy0_src))
          ((hu0_cont.comp continuous_snd).continuousAt (x := (L₀, y₀)))
      have hc2 : ContinuousAt (fun z : Set.Icc Lmin Lmax × PlaneCoord =>
          extChartAt T.I b_chart (floerPoint (d z.1).glued.stage.map z.2)) (L₀, y₀) :=
        ContinuousAt.comp
          ((continuousOn_extChartAt b_chart).continuousAt ((isOpen_extChartAt_source b_chart).mem_nhds hy0_src))
          (hcont_out.continuousAt (x := (L₀, y₀)))
      have hP_at : ContinuousAt P_chart
          (extChartAt T.I b_chart (floerPoint (d L₀).glued.stage.map y₀),
            extChartAt T.I b_chart (floerPoint (d L₀).glued.stage.map y₀)) :=
        hsmP.continuousOn.continuousAt ((hV₁.prod hV₂').mem_nhds ⟨hm₁, hm₂⟩)
      exact ContinuousAt.comp (g := P_chart)
        (f := fun z : Set.Icc Lmin Lmax × PlaneCoord =>
          (extChartAt T.I b_chart (floerPoint (d L₀).glued.stage.map z.2),
            extChartAt T.I b_chart (floerPoint (d z.1).glued.stage.map z.2)))
        hP_at (hc1.prod hc2)
    have hB_diag : B_clm (L₀, y₀) = ContinuousLinearMap.id ℝ T.E := by
      dsimp only [B_clm, P_chart]
      rw [(extChartAt T.I b_chart).left_inv hy0_src, g.transport.map_diag, ContinuousLinearMap.id_comp]
      exact toCoords_comp_fromCoords b_chart _ hy0_src
    have hinv_cont : ContinuousAt (fun z => Ring.inverse (B_clm z)) (L₀, y₀) := by
      have hunit : IsUnit (B_clm (L₀, y₀)) := hB_diag ▸ isUnit_one
      exact (ImplicitAtlas.Impl.Full.GW.TamePath.Chart.contDiffOn_ring_inverse contDiffOn_id
        (fun x hx => hx)).continuousOn.continuousAt (Units.isOpen.mem_nhds hunit) |>.comp hB_cont
    have hinv_diag : Ring.inverse (B_clm (L₀, y₀)) = ContinuousLinearMap.id ℝ T.E := by
      rw [hB_diag]; exact Ring.inverse_one _
    have hev_src : ∀ᶠ z : Set.Icc Lmin Lmax × PlaneCoord in 𝓝 (L₀, y₀),
        floerPoint (d L₀).glued.stage.map z.2 ∈ (extChartAt T.I b_chart).source ∧
        floerPoint (d z.1).glued.stage.map z.2 ∈ (extChartAt T.I b_chart).source :=
      Filter.Eventually.and
        (show ∀ᶠ z : Set.Icc Lmin Lmax × PlaneCoord in 𝓝 (L₀, y₀),
          floerPoint (d L₀).glued.stage.map z.2 ∈ (extChartAt T.I b_chart).source from
          ((isOpen_extChartAt_source b_chart).preimage (hu0_cont.comp continuous_snd)).mem_nhds hy0_src)
        (show ∀ᶠ z : Set.Icc Lmin Lmax × PlaneCoord in 𝓝 (L₀, y₀),
          floerPoint (d z.1).glued.stage.map z.2 ∈ (extChartAt T.I b_chart).source from
          ((isOpen_extChartAt_source b_chart).preimage hcont_out).mem_nhds hy0_src)
    have hev_norm : ∀ᶠ z : Set.Icc Lmin Lmax × PlaneCoord in 𝓝 (L₀, y₀),
        ‖Ring.inverse (B_clm z) - ContinuousLinearMap.id ℝ T.E‖ < η := by
      have h0 : ‖Ring.inverse (B_clm (L₀, y₀)) - ContinuousLinearMap.id ℝ T.E‖ < η := by
        rw [hinv_diag, sub_self, norm_zero]; exact hη
      exact ((continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.comp hinv_cont).eventually
        (Iio_mem_nhds h0)
    filter_upwards [hev_src, hev_norm] with z ⟨hsrc1, hsrc2⟩ hnorm
    refine ⟨hsrc2, ?_⟩
    let σ : T.E ≃L[ℝ] T.E := g.toTrivialization.srcTransport ⟨(preglueStage d hd z.1).includeData, hγU z.1⟩ z.2
    have hσ_eq : σ.toContinuousLinearMap =
        g.transport.map (floerPoint (d L₀).glued.stage.map z.2) (floerPoint (d z.1).glued.stage.map z.2) :=
      ContinuousLinearMap.ext fun v => g.srcTransport_eq ⟨(preglueStage d hd z.1).includeData, hγU z.1⟩ z.2 v
    have hB_val : B_clm z = (T.toCoords b_chart (floerPoint (d z.1).glued.stage.map z.2)).comp
        (σ.toContinuousLinearMap.comp (T.fromCoords b_chart (floerPoint (d L₀).glued.stage.map z.2))) := by
      dsimp only [B_clm, P_chart]
      rw [(extChartAt T.I b_chart).left_inv hsrc1, (extChartAt T.I b_chart).left_inv hsrc2, hσ_eq]
    have hinv_val : Ring.inverse (B_clm z) =
        (T.toCoords b_chart (floerPoint (d L₀).glued.stage.map z.2)).comp
          (σ.symm.toContinuousLinearMap.comp (T.fromCoords b_chart (floerPoint (d z.1).glued.stage.map z.2))) := by
      rw [hB_val]
      let u : (T.E →L[ℝ] T.E)ˣ :=
        { val := (T.toCoords b_chart (floerPoint (d z.1).glued.stage.map z.2)).comp
            (σ.toContinuousLinearMap.comp (T.fromCoords b_chart (floerPoint (d L₀).glued.stage.map z.2)))
          inv := (T.toCoords b_chart (floerPoint (d L₀).glued.stage.map z.2)).comp
            (σ.symm.toContinuousLinearMap.comp (T.fromCoords b_chart (floerPoint (d z.1).glued.stage.map z.2)))
          val_inv := by
            ext v
            simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe]
            have h1 := DFunLike.congr_fun (fromCoords_comp_toCoords b_chart _ hsrc1)
              (σ.symm (T.fromCoords b_chart (floerPoint (d z.1).glued.stage.map z.2) v))
            simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
            have h2 := DFunLike.congr_fun (toCoords_comp_fromCoords b_chart _ hsrc2) v
            simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
            rw [h1, σ.apply_symm_apply, h2]
          inv_val := by
            ext v
            simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe]
            have h1 := DFunLike.congr_fun (fromCoords_comp_toCoords b_chart _ hsrc2)
              (σ (T.fromCoords b_chart (floerPoint (d L₀).glued.stage.map z.2) v))
            simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
            have h2 := DFunLike.congr_fun (toCoords_comp_fromCoords b_chart _ hsrc1) v
            simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
            rw [h1, σ.symm_apply_apply, h2] }
      exact Ring.inverse_unit u
    rwa [hinv_val] at hnorm
  -- 5. Combine `hg₀_shift_tend` and `hM_unif` to conclude the `lintegral` tends to `0`!
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨εr, hεr_pos, hεr_le⟩ : ∃ εr : ℝ, 0 < εr ∧ ENNReal.ofReal εr ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | htop
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, by rw [ENNReal.ofReal_toReal htop]⟩
  set N0 : ℝ := (eLpNorm g₀ 2 (volume.restrict U₂)).toReal
  have hN0_ne : eLpNorm g₀ 2 (volume.restrict U₂) ≠ ⊤ := hg₀_memL2.eLpNorm_ne_top
  set η_M : ℝ := min 1 (Real.sqrt (εr / (8 * C_m * (N0 ^ 2 + 1))))
  have hηM_pos : 0 < η_M := lt_min one_pos (Real.sqrt_pos.2 (div_pos hεr_pos (by positivity)))
  set η_g : ℝ := Real.sqrt (εr / (8 * C_m * 5))
  have hηg_pos : 0 < η_g := Real.sqrt_pos.2 (div_pos hεr_pos (by positivity))
  have hev_M := hM_unif η_M hηM_pos
  have hev_g := (ENNReal.tendsto_nhds_zero.1 hg₀_shift_tend) (ENNReal.ofReal η_g) (ENNReal.ofReal_pos.2 hηg_pos)
  have hev_rad : ∀ᶠ L : Set.Icc Lmin Lmax in 𝓝 L₀, |shiftSign * (L.1 - L₀.1)| < rad := by
    have hc : Continuous (fun L : Set.Icc Lmin Lmax => |shiftSign * (L.1 - L₀.1)|) :=
      continuous_abs.comp (continuous_const.mul (continuous_subtype_val.sub continuous_const))
    have h0 : |shiftSign * (L₀.1 - L₀.1)| < rad := by simp [hrad]
    exact hc.continuousAt.eventually (Iio_mem_nhds h0)
  filter_upwards [hev_M, hev_g, hev_rad] with L hLM hLg hLrad
  -- Pointwise bound on `B ∩ {1 ≤ sideSign * y 1}`
  have hpw : ∀ y ∈ B ∩ {y : PlaneCoord | 1 ≤ sideSign * y 1},
      ENNReal.ofReal (F.floerMetric (y 1) (floerPoint (d L₀).glued.stage.map y)
        (floerCut (sideSign * y 1) •
          (srcInvMap d hd L₀ g hγU L y (ξ (y + !₂[0, shiftSign * L.1])) - (ξ (y + !₂[0, shiftSign * L₀.1]) : T.E)))
        (floerCut (sideSign * y 1) •
          (srcInvMap d hd L₀ g hγU L y (ξ (y + !₂[0, shiftSign * L.1])) - (ξ (y + !₂[0, shiftSign * L₀.1]) : T.E)))) ≤
      ENNReal.ofReal (2 * C_m * (1 + η_M) ^ 2) * ‖g₀ (y + !₂[0, shiftSign * (L.1 - L₀.1)]) - g₀ y‖ₑ ^ (2 : ℝ) +
      ENNReal.ofReal (2 * C_m * η_M ^ 2) * ‖g₀ y‖ₑ ^ (2 : ℝ) := by
    rintro y ⟨hyB, hy1⟩
    have hycl : y ∈ closure B := subset_closure hyB
    have hsrc0 : floerPoint (d L₀).glued.stage.map y ∈ (extChartAt T.I b_chart).source := hB_in hycl
    obtain ⟨hsrcL, hMn⟩ := hLM y hycl
    let w_vec : T.E := T.toCoords b_chart (floerPoint (d L₀).glued.stage.map y)
      (floerCut (sideSign * y 1) •
        (srcInvMap d hd L₀ g hγU L y (ξ (y + !₂[0, shiftSign * L.1])) - ξ (y + !₂[0, shiftSign * L₀.1])))
    have hmet := (hmet_bd (y 1) _ ⟨y, hycl, rfl⟩ w_vec).2
    rw [floerMetric_eq_gAt F (y 1) b_chart _ hsrc0]
    have hcut_le : |floerCut (sideSign * y 1)| ≤ 1 := by
      unfold floerCut
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    set M_y : T.E →L[ℝ] T.E :=
      (T.toCoords b_chart (floerPoint (d L₀).glued.stage.map y)).comp
        ((srcInvMap d hd L₀ g hγU L y).comp
          (T.fromCoords b_chart (floerPoint (d L).glued.stage.map y)))
    have hshift_sum : y + !₂[0, shiftSign * (L.1 - L₀.1)] + !₂[0, shiftSign * L₀.1] =
        y + !₂[0, shiftSign * L.1] := by ext j; fin_cases j <;> simp; ring
    have hvec_eq : T.toCoords b_chart (floerPoint (d L₀).glued.stage.map y)
        (srcInvMap d hd L₀ g hγU L y (ξ (y + !₂[0, shiftSign * L.1])) - (ξ (y + !₂[0, shiftSign * L₀.1]) : T.E)) =
        M_y (g₀ (y + !₂[0, shiftSign * (L.1 - L₀.1)]) - g₀ y) +
          (M_y - ContinuousLinearMap.id ℝ T.E) (g₀ y) := by
      have h1 : M_y (g₀ (y + !₂[0, shiftSign * (L.1 - L₀.1)])) =
          T.toCoords b_chart (floerPoint (d L₀).glued.stage.map y)
            (srcInvMap d hd L₀ g hγU L y (ξ (y + !₂[0, shiftSign * L.1]))) := by
        dsimp only [M_y, g₀]
        have hmL : floerPoint (d L).glued.stage.map y = m_side.stage.map.outward true (y + !₂[0, shiftSign * L.1]) :=
          hmatch L y hy1
        rw [hshift_sum, ← hmL]
        simp only [ContinuousLinearMap.comp_apply]
        have hft := DFunLike.congr_fun (fromCoords_comp_toCoords b_chart (floerPoint (d L).glued.stage.map y) hsrcL)
          (ξ (y + !₂[0, shiftSign * L.1]))
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hft
        rw [hft]
      have h2 : g₀ y = T.toCoords b_chart (floerPoint (d L₀).glued.stage.map y)
          (ξ (y + !₂[0, shiftSign * L₀.1])) := by
        dsimp only [g₀]
        have hm0 : floerPoint (d L₀).glued.stage.map y = m_side.stage.map.outward true (y + !₂[0, shiftSign * L₀.1]) :=
          hmatch L₀ y hy1
        rw [← hm0]
      rw [map_sub, map_sub, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
        sub_add_sub_cancel, h1, h2]
    have hMn_tot : ‖M_y‖ ≤ 1 + η_M := by
      have htri : ‖M_y‖ ≤ ‖M_y - ContinuousLinearMap.id ℝ T.E‖ + ‖ContinuousLinearMap.id ℝ T.E‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (M_y - ContinuousLinearMap.id ℝ T.E) (ContinuousLinearMap.id ℝ T.E)
      have hid_le : ‖ContinuousLinearMap.id ℝ T.E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      linarith
    have hnorm_v : ‖T.toCoords b_chart (floerPoint (d L₀).glued.stage.map y)
        (floerCut (sideSign * y 1) •
          (srcInvMap d hd L₀ g hγU L y (ξ (y + !₂[0, shiftSign * L.1])) - (ξ (y + !₂[0, shiftSign * L₀.1]) : T.E)))‖ ≤
        (1 + η_M) * ‖g₀ (y + !₂[0, shiftSign * (L.1 - L₀.1)]) - g₀ y‖ + η_M * ‖g₀ y‖ := by
      rw [_root_.map_smul, norm_smul, Real.norm_eq_abs, hvec_eq]
      calc |floerCut (sideSign * y 1)| * ‖M_y (g₀ (y + !₂[0, shiftSign * (L.1 - L₀.1)]) - g₀ y) +
            (M_y - ContinuousLinearMap.id ℝ T.E) (g₀ y)‖
          ≤ 1 * ‖M_y (g₀ (y + !₂[0, shiftSign * (L.1 - L₀.1)]) - g₀ y) +
            (M_y - ContinuousLinearMap.id ℝ T.E) (g₀ y)‖ :=
            mul_le_mul_of_nonneg_right hcut_le (norm_nonneg _)
        _ = ‖M_y (g₀ (y + !₂[0, shiftSign * (L.1 - L₀.1)]) - g₀ y) +
            (M_y - ContinuousLinearMap.id ℝ T.E) (g₀ y)‖ := one_mul _
        _ ≤ ‖M_y (g₀ (y + !₂[0, shiftSign * (L.1 - L₀.1)]) - g₀ y)‖ +
            ‖(M_y - ContinuousLinearMap.id ℝ T.E) (g₀ y)‖ := norm_add_le _ _
        _ ≤ ‖M_y‖ * ‖g₀ (y + !₂[0, shiftSign * (L.1 - L₀.1)]) - g₀ y‖ +
            ‖M_y - ContinuousLinearMap.id ℝ T.E‖ * ‖g₀ y‖ :=
            add_le_add (M_y.le_opNorm _) ((M_y - ContinuousLinearMap.id ℝ T.E).le_opNorm _)
        _ ≤ (1 + η_M) * ‖g₀ (y + !₂[0, shiftSign * (L.1 - L₀.1)]) - g₀ y‖ + η_M * ‖g₀ y‖ :=
            add_le_add (mul_le_mul_of_nonneg_right hMn_tot (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hMn.le (norm_nonneg _))
    have hsq_real : gAt F (y 1) b_chart (extChartAt T.I b_chart (floerPoint (d L₀).glued.stage.map y))
        w_vec w_vec ≤
        2 * C_m * (1 + η_M) ^ 2 * ‖g₀ (y + !₂[0, shiftSign * (L.1 - L₀.1)]) - g₀ y‖ ^ 2 +
        2 * C_m * η_M ^ 2 * ‖g₀ y‖ ^ 2 := by
      have hsq2 : ((1 + η_M) * ‖g₀ (y + !₂[0, shiftSign * (L.1 - L₀.1)]) - g₀ y‖ + η_M * ‖g₀ y‖) ^ 2 ≤
          2 * ((1 + η_M) * ‖g₀ (y + !₂[0, shiftSign * (L.1 - L₀.1)]) - g₀ y‖) ^ 2 +
          2 * (η_M * ‖g₀ y‖) ^ 2 := by
        nlinarith [sq_nonneg ((1 + η_M) * ‖g₀ (y + !₂[0, shiftSign * (L.1 - L₀.1)]) - g₀ y‖ - η_M * ‖g₀ y‖)]
      calc gAt F (y 1) b_chart _ w_vec w_vec
          ≤ C_m * ‖w_vec‖ ^ 2 := hmet
        _ ≤ C_m * ((1 + η_M) * ‖g₀ (y + !₂[0, shiftSign * (L.1 - L₀.1)]) - g₀ y‖ + η_M * ‖g₀ y‖) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_v 2) hCm_pos.le
        _ ≤ C_m * (2 * ((1 + η_M) * ‖g₀ (y + !₂[0, shiftSign * (L.1 - L₀.1)]) - g₀ y‖) ^ 2 +
            2 * (η_M * ‖g₀ y‖) ^ 2) := mul_le_mul_of_nonneg_left hsq2 hCm_pos.le
        _ = _ := by ring
    refine (ENNReal.ofReal_le_ofReal hsq_real).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (show 0 ≤ 2 * C_m * (1 + η_M) ^ 2 by positivity),
      ENNReal.ofReal_mul (show 0 ≤ 2 * C_m * η_M ^ 2 by positivity)]
    refine add_le_add (mul_le_mul_left' ?_ _) (mul_le_mul_left' ?_ _)
    · rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        Real.rpow_two]
    · rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        Real.rpow_two]
  -- Integrate `hpw` over `B ∩ {1 ≤ sideSign * y 1} ⊆ B`
  have hmeas_S : MeasurableSet (B ∩ {y : PlaneCoord | 1 ≤ sideSign * y 1}) :=
    isOpen_ball.measurableSet.inter
      (isClosed_le continuous_const (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)).measurableSet
  have hmeas_g₀ : AEMeasurable (fun y => ‖g₀ y‖ₑ ^ (2 : ℝ)) (volume.restrict B) :=
    ((hg₀_memL2.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (Metric.ball_subset_ball (by linarith)) le_rfl)).enorm.pow_const 2)
  have hmeas_diff : AEMeasurable (fun y => ‖g₀ (y + !₂[0, shiftSign * (L.1 - L₀.1)]) - g₀ y‖ₑ ^ (2 : ℝ))
      (volume.restrict B) := by
    have hsub_tr : (· + !₂[0, shiftSign * (L.1 - L₀.1)]) '' B ⊆ U₂ := by
      rintro _ ⟨y, hy, rfl⟩
      have h1 : ‖y - z₀‖ < rad := by simpa [B, Metric.mem_ball, dist_eq_norm] using hy
      have h2 : ‖(!₂[0, shiftSign * (L.1 - L₀.1)] : PlaneCoord)‖ = |shiftSign * (L.1 - L₀.1)| := by
        rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
      change dist (y + !₂[0, shiftSign * (L.1 - L₀.1)]) z₀ < 2 * rad
      rw [dist_eq_norm, show y + !₂[0, shiftSign * (L.1 - L₀.1)] - z₀ =
        (y - z₀) + !₂[0, shiftSign * (L.1 - L₀.1)] by abel]
      linarith [norm_add_le (y - z₀) !₂[0, shiftSign * (L.1 - L₀.1)]]
    have hmp : MeasurePreserving (· + !₂[0, shiftSign * (L.1 - L₀.1)])
        (volume.restrict B) (volume.restrict ((· + !₂[0, shiftSign * (L.1 - L₀.1)]) '' B)) := by
      refine ⟨(measurableEmbedding_addRight _).measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply (measurable_add_const _) hs,
        Measure.restrict_apply (measurable_add_const _ hs),
        Measure.restrict_apply hs, ← measure_preimage_add_right volume !₂[0, shiftSign * (L.1 - L₀.1)] (s ∩ _)]
      congr 1; ext y; simp
    have h1 := (hg₀_memL2.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub_tr le_rfl)).comp_measurePreserving hmp
    have h2 := hg₀_memL2.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (Metric.ball_subset_ball (show rad ≤ 2 * rad by linarith)) le_rfl)
    exact (h1.sub h2).enorm.pow_const 2
  have hlint_diff : ∫⁻ y in B, ‖g₀ (y + !₂[0, shiftSign * (L.1 - L₀.1)]) - g₀ y‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (η_g ^ 2) := by
    have h1 := ENNReal.rpow_le_rpow hLg (show (0 : ℝ) ≤ 2 by norm_num)
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) ENNReal.ofNat_ne_top] at h1
    simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
      ENNReal.rpow_one] at h1
    refine h1.trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg hηg_pos.le (by norm_num), Real.rpow_two]
  have hlint_g0 : ∫⁻ y in B, ‖g₀ y‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (N0 ^ 2) := by
    have h1 : eLpNorm g₀ 2 (volume.restrict B) ≤ eLpNorm g₀ 2 (volume.restrict U₂) :=
      eLpNorm_mono_measure g₀ (Measure.restrict_mono (Metric.ball_subset_ball (show rad ≤ 2 * rad by linarith)) le_rfl)
    have h2 := ENNReal.rpow_le_rpow h1 (show (0 : ℝ) ≤ 2 by norm_num)
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) ENNReal.ofNat_ne_top] at h2
    simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
      ENNReal.rpow_one] at h2
    refine h2.trans_eq ?_
    rw [← ENNReal.ofReal_toReal hN0_ne, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
      Real.rpow_two]
  have htot : (∫⁻ y in B ∩ {y : PlaneCoord | 1 ≤ sideSign * y 1},
      ENNReal.ofReal (F.floerMetric (y 1) (floerPoint (d L₀).glued.stage.map y)
        (floerCut (sideSign * y 1) •
          (srcInvMap d hd L₀ g hγU L y (ξ (y + !₂[0, shiftSign * L.1])) - ξ (y + !₂[0, shiftSign * L₀.1])))
        (floerCut (sideSign * y 1) •
          (srcInvMap d hd L₀ g hγU L y (ξ (y + !₂[0, shiftSign * L.1])) - ξ (y + !₂[0, shiftSign * L₀.1]))))) ≤
      ENNReal.ofReal (2 * C_m * (1 + η_M) ^ 2) * ENNReal.ofReal (η_g ^ 2) +
      ENNReal.ofReal (2 * C_m * η_M ^ 2) * ENNReal.ofReal (N0 ^ 2) := by
    refine (lintegral_mono_ae (ae_restrict_of_forall_mem hmeas_S hpw)).trans ?_
    refine (lintegral_mono_set inter_subset_left).trans ?_
    have hmeas_diff_mul : AEMeasurable
        (fun y => ENNReal.ofReal (2 * C_m * (1 + η_M) ^ 2) *
          ‖g₀ (y + !₂[0, shiftSign * (L.1 - L₀.1)]) - g₀ y‖ₑ ^ (2 : ℝ)) (volume.restrict B) :=
      (measurable_const.mul hmeas_diff.measurable_mk).aemeasurable.congr
        (hmeas_diff.ae_eq_mk.symm.mono fun y hy => congrArg (ENNReal.ofReal (2 * C_m * (1 + η_M) ^ 2) * ·) hy)
    rw [lintegral_add_left' hmeas_diff_mul,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact add_le_add (mul_le_mul_left' hlint_diff _) (mul_le_mul_left' hlint_g0 _)
  refine htot.trans (le_trans ?_ hεr_le)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hηM_le1 : η_M ≤ 1 := min_le_left _ _
  have hηM_sq : η_M ^ 2 ≤ εr / (8 * C_m * (N0 ^ 2 + 1)) := by
    have h1 : η_M ≤ Real.sqrt (εr / (8 * C_m * (N0 ^ 2 + 1))) := min_le_right _ _
    exact (pow_le_pow_left₀ hηM_pos.le h1 2).trans_eq (Real.sq_sqrt (by positivity))
  have hηg_sq : η_g ^ 2 = εr / (8 * C_m * 5) := Real.sq_sqrt (by positivity)
  have h1 : 2 * C_m * (1 + η_M) ^ 2 * η_g ^ 2 ≤ εr / 2 := by
    rw [hηg_sq]
    have h4 : (1 + η_M) ^ 2 ≤ 4 := by nlinarith
    calc 2 * C_m * (1 + η_M) ^ 2 * (εr / (8 * C_m * 5))
        ≤ 2 * C_m * 4 * (εr / (8 * C_m * 5)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by positivity)) (by positivity)
      _ = εr / 5 := by field_simp [hCm_pos.ne']; ring
      _ ≤ εr / 2 := by linarith
  have h2 : 2 * C_m * η_M ^ 2 * N0 ^ 2 ≤ εr / 2 := by
    calc 2 * C_m * η_M ^ 2 * N0 ^ 2
        ≤ 2 * C_m * (εr / (8 * C_m * (N0 ^ 2 + 1))) * N0 ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hηM_sq (show 0 ≤ 2 * C_m by positivity)) (sq_nonneg N0)
      _ ≤ 2 * C_m * (εr / (8 * C_m * (N0 ^ 2 + 1))) * (N0 ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left (show N0 ^ 2 ≤ N0 ^ 2 + 1 by linarith) (by positivity)
      _ = εr / 4 := by field_simp [hCm_pos.ne', show N0 ^ 2 + 1 ≠ 0 by positivity]; ring
      _ ≤ εr / 2 := by linarith
  linarith

/-- One-sided `L²` convergence of pulled-back preglued sections (`w₁` on `m₁` or `w₂` on `m₂`). -/
private theorem preglue_side_L2_tendsto {A : FloerTube q} {Lmin Lmax : ℝ}
    (htube : PreglueTubeCondition m₁ m₂ A Lmin)
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1) (hL2 : ∀ L, (d L).L2Sub = ⊤)
    (L₀ : Set.Icc Lmin Lmax) {U : Set (FloerParameterFiber T p r k δ)}
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData U)
    (hγU : ∀ L, (preglueStage d hd L).includeData ∈ U)
    {p' q' : FloerEnd T} (m_side : FloerModelledDatum T p' q' k δ)
    (shiftSign sideSign : ℝ) (hside_sq : sideSign * sideSign = 1)
    (hshift_eq : shiftSign = -sideSign)
    (w_side : m_side.W) (ξ : PlaneCoord → T.E) (hξ_rel : m_side.src.rel w_side ξ)
    (q_vec : Set.Icc Lmin Lmax → g.W)
    (hq_rep : ∀ L : Set.Icc Lmin Lmax,
      g.toTrivialization.srcRef.rel (q_vec L)
        (fun y => (g.toTrivialization.srcTransport ⟨(preglueStage d hd L).includeData, hγU L⟩ y).symm
          (floerCut (sideSign * y 1) • ξ (y + !₂[0, shiftSign * L.1]))))
    (hmatch : ∀ (L : Set.Icc Lmin Lmax) (y : PlaneCoord), 1 ≤ sideSign * y 1 →
      (d L).glued.stage.map.outward true y = m_side.stage.map.outward true (y + !₂[0, shiftSign * L.1]))
    (hmatchJ : ∀ (L : Set.Icc Lmin Lmax) (y : PlaneCoord), 0 ≤ sideSign * y 1 →
      (d L).glued.stage.path.J (y 1) = m_side.stage.path.J (y 1 + shiftSign * L.1)) :
    Tendsto (fun L => pulledInner d hd hL2 L₀ g hγU L₀ (q_vec L - q_vec L₀) (q_vec L - q_vec L₀))
      (𝓝 L₀) (𝓝 0) := by
  haveI := T.σ.manifold
  let F₀ := (d L₀).glued.stage.includeData.1.raw
  let F_side := m_side.stage.includeData.1.raw
  -- Representative of `q_vec L - q_vec L₀` in `(d L₀).glued.src`
  let Δ_sec : Set.Icc Lmin Lmax → PlaneCoord → T.E := fun L y =>
    floerCut (sideSign * y 1) •
      (srcInvMap d hd L₀ g hγU L y (ξ (y + !₂[0, shiftSign * L.1])) - ξ (y + !₂[0, shiftSign * L₀.1]))
  have hΔ_rel : ∀ L : Set.Icc Lmin Lmax,
      (d L₀).glued.src.rel ((pulledSrcEquiv d hd L₀ g hγU L₀).symm (q_vec L - q_vec L₀)) (Δ_sec L) := by
    intro L
    have h0 : g.toTrivialization.srcRef.rel (q_vec L₀)
        (fun y => floerCut (sideSign * y 1) • ξ (y + !₂[0, shiftSign * L₀.1])) := by
      refine source_rel_congr_ae' g.toTrivialization.srcRef (hq_rep L₀) (Eventually.of_forall fun y => ?_)
      rw [geom_srcTransport_ref g (hγU L₀) y]; rfl
    have hsub : g.toTrivialization.srcRef.rel (q_vec L - q_vec L₀) (Δ_sec L) := by
      have h1 := g.toTrivialization.srcRef.isRealization.rel_add (q_vec L) ((-1 : ℝ) • q_vec L₀) _ _
        (hq_rep L) (g.toTrivialization.srcRef.isRealization.rel_smul (-1) (q_vec L₀) _ h0)
      rw [neg_one_smul, ← sub_eq_add_neg] at h1
      refine source_rel_congr_ae' g.toTrivialization.srcRef h1 (Eventually.of_forall fun y => ?_)
      simp only [Δ_sec, srcInvMap, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, neg_one_smul,
        ← sub_eq_add_neg, _root_.map_smul, smul_sub, ContinuousLinearEquiv.coe_coe]; rfl
    refine source_rel_congr_ae' (d L₀).glued.src (pulledSrcEquiv_symm_rep d hd L₀ g hγU L₀ _ _ hsub)
      (Eventually.of_forall fun y => ?_)
    rw [geom_srcTransport_ref g (hγU L₀) y]; rfl
  -- Integrability of `f_side(z) = F_side.floerMetric (z 1) (m_side.u z) (ξ z) (ξ z)` on `{z ∈ periodStrip | 2 ≤ sideSign * (z 1 - shiftSign * L₀.1)}`
  have hq0_rel_d : (d L₀).glued.src.rel ((pulledSrcEquiv d hd L₀ g hγU L₀).symm (q_vec L₀))
      (fun y => floerCut (sideSign * y 1) • ξ (y + !₂[0, shiftSign * L₀.1])) := by
    have h0 : g.toTrivialization.srcRef.rel (q_vec L₀)
        (fun y => floerCut (sideSign * y 1) • ξ (y + !₂[0, shiftSign * L₀.1])) := by
      refine source_rel_congr_ae' g.toTrivialization.srcRef (hq_rep L₀) (Eventually.of_forall fun y => ?_)
      rw [geom_srcTransport_ref g (hγU L₀) y]; rfl
    refine source_rel_congr_ae' (d L₀).glued.src (pulledSrcEquiv_symm_rep d hd L₀ g hγU L₀ _ _ h0)
      (Eventually.of_forall fun y => ?_)
    rw [geom_srcTransport_ref g (hγU L₀) y]; rfl
  have hint_q0 := ((d L₀).inner_l2 _ _ _ _ (hL2 L₀ ▸ Submodule.mem_top) (hL2 L₀ ▸ Submodule.mem_top)
    hq0_rel_d hq0_rel_d).1
  set f0_q : PlaneCoord → ℝ := fun y =>
    F₀.floerMetric (y 1) (floerPoint (d L₀).glued.stage.map y)
      (floerCut (sideSign * y 1) • ξ (y + !₂[0, shiftSign * L₀.1]))
      (floerCut (sideSign * y 1) • ξ (y + !₂[0, shiftSign * L₀.1]))
  -- Tail cutoff by dominated convergence on `f0_q`: for any `ε > 0`, `∃ S ≥ 3`, `∫_{periodStrip ∩ {S ≤ sideSign * y 1}} f0_q < ε`!
  have htail_small : ∀ η : ℝ, 0 < η → ∃ S : ℝ, 3 ≤ S ∧
      ∫⁻ y in periodStrip ∩ {y : PlaneCoord | S ≤ sideSign * y 1},
        ENNReal.ofReal (f0_q y) < ENNReal.ofReal η := by
    intro η hη
    have htend : Tendsto (fun N : ℕ =>
        ∫ y in periodStrip, Set.indicator {y : PlaneCoord | (N : ℝ) ≤ sideSign * y 1} f0_q y)
        atTop (𝓝 0) := by
      have hdom : ∀ N : ℕ, AEStronglyMeasurable
          (Set.indicator {y : PlaneCoord | (N : ℝ) ≤ sideSign * y 1} f0_q) (volume.restrict periodStrip) := fun N =>
        hint_q0.aestronglyMeasurable.indicator
          (isClosed_le continuous_const (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)).measurableSet
      have hbound : ∀ N : ℕ, ∀ᵐ y ∂(volume.restrict periodStrip),
          ‖Set.indicator {y : PlaneCoord | (N : ℝ) ≤ sideSign * y 1} f0_q y‖ ≤ f0_q y := fun N =>
        Eventually.of_forall fun y => by
          by_cases h : (N : ℝ) ≤ sideSign * y 1
          · rw [Set.indicator_of_mem (show y ∈ {y : PlaneCoord | (N : ℝ) ≤ sideSign * y 1} from h),
              Real.norm_of_nonneg (floerMetric_nonneg' _ _ _ _)]
          · rw [Set.indicator_of_not_mem (show y ∉ {y : PlaneCoord | (N : ℝ) ≤ sideSign * y 1} from h),
              norm_zero]
            exact floerMetric_nonneg' _ _ _ _
      have hpt : ∀ᵐ y ∂(volume.restrict periodStrip),
          Tendsto (fun N : ℕ => Set.indicator {y : PlaneCoord | (N : ℝ) ≤ sideSign * y 1} f0_q y) atTop (𝓝 0) :=
        Eventually.of_forall fun y => tendsto_const_nhds.congr' (by
          filter_upwards [Filter.eventually_gt_atTop (⌈sideSign * y 1⌉₊ + 1)] with N hN
          have hnot : ¬ ((N : ℝ) ≤ sideSign * y 1) := by
            have h1 : sideSign * y 1 ≤ (⌈sideSign * y 1⌉₊ : ℝ) := Nat.le_ceil _
            have h2 : (⌈sideSign * y 1⌉₊ + 1 : ℝ) < N := by exact_mod_cast hN
            linarith
          exact (Set.indicator_of_not_mem (show y ∉ {y : PlaneCoord | (N : ℝ) ≤ sideSign * y 1} from hnot) f0_q).symm)
      simpa only [integral_zero] using
        tendsto_integral_of_dominated_convergence f0_q hdom hint_q0 hbound hpt
    obtain ⟨N, hN⟩ := (Filter.eventually_atTop.1 (htend.eventually (Iio_mem_nhds hη)))
    set N' : ℕ := max N 3
    refine ⟨(N' : ℝ), by exact_mod_cast le_max_right N 3, ?_⟩
    have hmeasN : MeasurableSet {y : PlaneCoord | (N' : ℝ) ≤ sideSign * y 1} :=
      (isClosed_le continuous_const (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)).measurableSet
    have hint_sub : IntegrableOn f0_q (periodStrip ∩ {y : PlaneCoord | (N' : ℝ) ≤ sideSign * y 1}) volume :=
      hint_q0.mono_set inter_subset_left
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sub (Eventually.of_forall fun _ => floerMetric_nonneg' _ _ _ _)]
    refine (ENNReal.ofReal_lt_ofReal_iff hη).2 ?_
    have heq_ind : ∫ y in periodStrip ∩ {y : PlaneCoord | (N' : ℝ) ≤ sideSign * y 1}, f0_q y =
        ∫ y in periodStrip, Set.indicator {y : PlaneCoord | (N' : ℝ) ≤ sideSign * y 1} f0_q y := by
      rw [← setIntegral_indicator hmeasN]
    rw [heq_ind]
    exact hN N' (le_max_left N 3)
  -- Main `ε`-proof combining tail cutoff + finite ball cover of `[0, 1] × {1 ≤ sideSign * s ≤ S}`!
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨S, hS3, hStail⟩ := htail_small (ε / 16) (by positivity)
  set S_cut : ℝ := S + 2
  -- Cover compact rectangle `K_rect = {y | 0 ≤ y 0 ≤ 1 ∧ 1 ≤ sideSign * y 1 ≤ S_cut}` by small chart balls
  let e_pl : PlaneCoord ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun y => (y 0, y 1)
      invFun := fun p => p.1 • planeDir 0 + p.2 • planeDir 1
      left_inv := fun y => by ext i; fin_cases i <;> simp [planeDir]
      right_inv := fun p => by ext <;> simp [planeDir]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      continuous_toFun := (EuclideanSpace.proj (0 : Fin 2)).continuous.prod_mk
        (EuclideanSpace.proj (1 : Fin 2)).continuous
      continuous_invFun := (continuous_fst.smul continuous_const).add
        (continuous_snd.smul continuous_const) }
  let K_rect : Set PlaneCoord := {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 1 ≤ sideSign * y 1 ∧ sideSign * y 1 ≤ S_cut}
  have hKrect_cpt : IsCompact K_rect := by
    have hss : sideSign = 1 ∨ sideSign = -1 := mul_self_eq_one_iff.1 hside_sq
    rcases hss with hss1 | hss2
    · have hKeq : K_rect = e_pl.symm '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 1 S_cut) := by
        ext y
        simp only [K_rect, hss1, one_mul, Set.mem_setOf_eq, Set.mem_image, Set.mem_prod, Set.mem_Icc]
        constructor
        · intro ⟨h1, h2, h3, h4⟩; exact ⟨(y 0, y 1), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, e_pl.symm_apply_apply y⟩
        · rintro ⟨⟨a, b⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
          have h0 : (e_pl.symm (a, b)) 0 = a := by
            change (a • planeDir 0 + b • planeDir 1) 0 = a; simp [planeDir]
          have h1' : (e_pl.symm (a, b)) 1 = b := by
            change (a • planeDir 0 + b • planeDir 1) 1 = b; simp [planeDir]
          rw [h0, h1']; exact ⟨h1, h2, h3, h4⟩
      rw [hKeq]
      exact (isCompact_Icc.prod isCompact_Icc).image e_pl.symm.continuous
    · have hKeq : K_rect = e_pl.symm '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-S_cut) (-1)) := by
        ext y
        simp only [K_rect, hss2, neg_one_mul, Set.mem_setOf_eq, Set.mem_image, Set.mem_prod, Set.mem_Icc]
        constructor
        · intro ⟨h1, h2, h3, h4⟩
          exact ⟨(y 0, y 1), ⟨⟨h1, h2⟩, ⟨by linarith, by linarith⟩⟩, e_pl.symm_apply_apply y⟩
        · rintro ⟨⟨a, b⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
          have h0 : (e_pl.symm (a, b)) 0 = a := by
            change (a • planeDir 0 + b • planeDir 1) 0 = a; simp [planeDir]
          have h1' : (e_pl.symm (a, b)) 1 = b := by
            change (a • planeDir 0 + b • planeDir 1) 1 = b; simp [planeDir]
          rw [h0, h1']; exact ⟨h1, h2, by linarith, by linarith⟩
      rw [hKeq]
      exact (isCompact_Icc.prod isCompact_Icc).image e_pl.symm.continuous
  have hball_pt : ∀ z ∈ K_rect, ∃ r_z : ℝ, 0 < r_z ∧
      (d L₀).glued.stage.map.inPatch (floerPoint (d L₀).glued.stage.map z) (Metric.ball z (3 * r_z)) ∧
      m_side.stage.map.inPatch (floerPoint (d L₀).glued.stage.map z)
        (Metric.ball (z + !₂[0, shiftSign * L₀.1]) (3 * r_z)) := by
    intro z hz
    set b_z := floerPoint (d L₀).glued.stage.map z
    have hO1 : IsOpen {y : PlaneCoord | floerPoint (d L₀).glued.stage.map y ∈ (extChartAt T.I b_z).source} :=
      (isOpen_extChartAt_source b_z).preimage (Tube.outward_cont (d L₀).glued.stage.map true)
    have hO2 : IsOpen {y : PlaneCoord | m_side.stage.map.outward true y ∈ (extChartAt T.I b_z).source} :=
      (isOpen_extChartAt_source b_z).preimage (Tube.outward_cont m_side.stage.map true)
    have hm1 : z ∈ {y | floerPoint (d L₀).glued.stage.map y ∈ (extChartAt T.I b_z).source} :=
      mem_extChartAt_source b_z
    have hm2 : z + !₂[0, shiftSign * L₀.1] ∈ {y | m_side.stage.map.outward true y ∈ (extChartAt T.I b_z).source} := by
      change m_side.stage.map.outward true (z + !₂[0, shiftSign * L₀.1]) ∈ (extChartAt T.I b_z).source
      rw [← hmatch L₀ z hz.2.2.1]; exact mem_extChartAt_source b_z
    obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.1 hO1 z hm1
    obtain ⟨r₂, hr₂, hb₂⟩ := Metric.isOpen_iff.1 hO2 _ hm2
    refine ⟨min (r₁ / 4) (r₂ / 4), lt_min (by positivity) (by positivity),
      fun y hy => hb₁ ((Metric.closure_ball_subset_closedBall.trans
        (Metric.closedBall_subset_ball (by have := min_le_left (r₁ / 4) (r₂ / 4); linarith))) hy),
      fun y hy => hb₂ ((Metric.closure_ball_subset_closedBall.trans
        (Metric.closedBall_subset_ball (by have := min_le_right (r₁ / 4) (r₂ / 4); linarith))) hy)⟩
  choose rad hrad_pos hrad_u0 hrad_side using hball_pt
  obtain ⟨s_fin, hs_fin⟩ := hKrect_cpt.elim_finite_subcover (fun z : K_rect => Metric.ball z.1 (rad z.1 z.2))
    (fun _ => isOpen_ball) (fun z hz => Set.mem_iUnion.2 ⟨⟨z, hz⟩, Metric.mem_ball_self (hrad_pos z hz)⟩)
  -- Each ball's `lintegral` tends to `0` by `preglue_ball_L2_tendsto`
  have hsum_balls_tend : Tendsto (fun L : Set.Icc Lmin Lmax =>
      ∑ j ∈ s_fin, ∫⁻ y in Metric.ball j.1 (rad j.1 j.2) ∩ {y : PlaneCoord | 1 ≤ sideSign * y 1},
        ENNReal.ofReal (F₀.floerMetric (y 1) (floerPoint (d L₀).glued.stage.map y) (Δ_sec L y) (Δ_sec L y)))
      (𝓝 L₀) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finset_sum s_fin fun j _ =>
        preglue_ball_L2_tendsto htube d hd L₀ g hγU m_side shiftSign sideSign w_side ξ hξ_rel
          j.1 _ (rad j.1 j.2) (hrad_pos j.1 j.2) (hrad_u0 j.1 j.2) (hrad_side j.1 j.2) hmatch
  have hev_balls := (ENNReal.tendsto_nhds_zero.1 hsum_balls_tend) (ENNReal.ofReal (ε / 2))
    (ENNReal.ofReal_pos.2 (by positivity))
  have hev_met := metric_transport_unif_close htube d hd L₀ g hγU (ε := 1 / 2) (by norm_num)
  have hev_L1 : ∀ᶠ L : Set.Icc Lmin Lmax in 𝓝 L₀, |L.1 - L₀.1| < 1 := by
    have hc : Continuous (fun L : Set.Icc Lmin Lmax => |L.1 - L₀.1|) :=
      continuous_abs.comp (continuous_subtype_val.sub continuous_const)
    have h0 : |L₀.1 - L₀.1| < 1 := by simp
    exact hc.continuousAt.eventually (Iio_mem_nhds h0)
  filter_upwards [hev_balls, hev_met, hev_L1] with L hLballs hLmet hLL1
  obtain ⟨hint_Δ, hinner_Δ⟩ := (d L₀).inner_l2 _ _ (Δ_sec L) (Δ_sec L)
    (hL2 L₀ ▸ Submodule.mem_top) (hL2 L₀ ▸ Submodule.mem_top) (hΔ_rel L) (hΔ_rel L)
  have hnn : 0 ≤ pulledInner d hd hL2 L₀ g hγU L₀ (q_vec L - q_vec L₀) (q_vec L - q_vec L₀) :=
    pulledInner_nonneg d hd hL2 L₀ g hγU L₀ _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hofReal_eq : ENNReal.ofReal (pulledInner d hd hL2 L₀ g hγU L₀ (q_vec L - q_vec L₀) (q_vec L - q_vec L₀)) =
      ∫⁻ y in periodStrip, ENNReal.ofReal (F₀.floerMetric (y 1) (floerPoint (d L₀).glued.stage.map y) (Δ_sec L y) (Δ_sec L y)) := by
    unfold pulledInner
    rw [hinner_Δ]
    exact ofReal_integral_eq_lintegral_ofReal hint_Δ (Eventually.of_forall fun _ => floerMetric_nonneg' _ _ _ _)
  -- Split `periodStrip` into `{sideSign * y 1 < 1}` (where `Δ_sec = 0`), `⋃ j ∈ s_fin, B_j ∩ {1 ≤ sideSign * y 1}`, and `periodStrip ∩ {S_cut ≤ sideSign * y 1}`!
  have hcov_strip : periodStrip ⊆
      {y : PlaneCoord | sideSign * y 1 < 1} ∪
      (⋃ j ∈ s_fin, Metric.ball j.1 (rad j.1 j.2) ∩ {y : PlaneCoord | 1 ≤ sideSign * y 1}) ∪
      (periodStrip ∩ {y : PlaneCoord | S_cut ≤ sideSign * y 1}) := by
    intro y hy
    by_cases hlt1 : sideSign * y 1 < 1
    · exact Or.inl (Or.inl hlt1)
    · by_cases hgeS : S_cut ≤ sideSign * y 1
      · exact Or.inr ⟨hy, hgeS⟩
      · refine Or.inl (Or.inr ?_)
        have hyK : y ∈ K_rect := ⟨hy.1, hy.2.le, not_lt.1 hlt1, le_of_not_ge hgeS⟩
        obtain ⟨j, hj, hyj⟩ := Set.mem_iUnion₂.1 (hs_fin hyK)
        exact Set.mem_iUnion₂.2 ⟨j, hj, hyj, not_lt.1 hlt1⟩
  have hzero_lt1 : ∫⁻ y in {y : PlaneCoord | sideSign * y 1 < 1},
      ENNReal.ofReal (F₀.floerMetric (y 1) (floerPoint (d L₀).glued.stage.map y) (Δ_sec L y) (Δ_sec L y)) = 0 := by
    refine le_antisymm ?_ (zero_le _)
    have hmeas_lt1 : MeasurableSet {y : PlaneCoord | sideSign * y 1 < 1} :=
      (isOpen_lt (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
        continuous_const).measurableSet
    have hle : ∀ y ∈ {y : PlaneCoord | sideSign * y 1 < 1},
        ENNReal.ofReal (F₀.floerMetric (y 1) (floerPoint (d L₀).glued.stage.map y) (Δ_sec L y) (Δ_sec L y)) ≤ 0 := by
      intro y hy
      have hc0 : floerCut (sideSign * y 1) = 0 := floerCut_eq_zero_of_le_one (le_of_lt hy)
      have hd0 : Δ_sec L y = 0 := by simp [Δ_sec, hc0]
      rw [hd0, show F₀.floerMetric (y 1) (floerPoint (d L₀).glued.stage.map y) 0 0 = 0 by
        simp [FloerCylinderInput.floerMetric], ENNReal.ofReal_zero]
    exact (lintegral_mono_ae (ae_restrict_of_forall_mem hmeas_lt1 hle)).trans_eq lintegral_zero
  have hball_union : ∫⁻ y in ⋃ j ∈ s_fin, Metric.ball j.1 (rad j.1 j.2) ∩ {y : PlaneCoord | 1 ≤ sideSign * y 1},
      ENNReal.ofReal (F₀.floerMetric (y 1) (floerPoint (d L₀).glued.stage.map y) (Δ_sec L y) (Δ_sec L y)) ≤
      ENNReal.ofReal (ε / 2) := by
    have hbi : ∀ (t : Finset K_rect),
        ∫⁻ y in ⋃ j ∈ t, Metric.ball j.1 (rad j.1 j.2) ∩ {y : PlaneCoord | 1 ≤ sideSign * y 1},
          ENNReal.ofReal (F₀.floerMetric (y 1) (floerPoint (d L₀).glued.stage.map y) (Δ_sec L y) (Δ_sec L y)) ≤
        ∑ j ∈ t, ∫⁻ y in Metric.ball j.1 (rad j.1 j.2) ∩ {y : PlaneCoord | 1 ≤ sideSign * y 1},
          ENNReal.ofReal (F₀.floerMetric (y 1) (floerPoint (d L₀).glued.stage.map y) (Δ_sec L y) (Δ_sec L y)) := by
      intro t
      induction t using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        have hunion : (⋃ j ∈ Finset.cons a s ha, Metric.ball j.1 (rad j.1 j.2) ∩ {y : PlaneCoord | 1 ≤ sideSign * y 1}) =
            (Metric.ball a.1 (rad a.1 a.2) ∩ {y : PlaneCoord | 1 ≤ sideSign * y 1}) ∪
            (⋃ j ∈ s, Metric.ball j.1 (rad j.1 j.2) ∩ {y : PlaneCoord | 1 ≤ sideSign * y 1}) := by
          ext x; simp [Finset.mem_cons]
        rw [hunion, Finset.sum_cons]
        exact (lintegral_union_le _ _ _).trans (add_le_add_left ih _)
    exact (hbi s_fin).trans hLballs
  -- Tail integral bound on `T_cut = periodStrip ∩ {S_cut ≤ sideSign * y 1}`
  have hScut_def : S_cut = S + 2 := rfl
  set T_cut : Set PlaneCoord := periodStrip ∩ {y : PlaneCoord | S_cut ≤ sideSign * y 1}
  set c_sh : PlaneCoord := !₂[0, shiftSign * (L.1 - L₀.1)]
  have hmeas_Tcut : MeasurableSet T_cut :=
    measurableSet_periodStrip.inter
      (isClosed_le continuous_const (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)).measurableSet
  have htail_pw : ∀ y ∈ T_cut,
      ENNReal.ofReal (F₀.floerMetric (y 1) (floerPoint (d L₀).glued.stage.map y) (Δ_sec L y) (Δ_sec L y)) ≤
      ENNReal.ofReal (4 * f0_q (y + c_sh)) + ENNReal.ofReal (2 * f0_q y) := by
    rintro y ⟨hy_strip, hy_Scut⟩
    have hy_Scut' : S_cut ≤ sideSign * y 1 := hy_Scut
    have hy2 : 2 ≤ sideSign * y 1 := by linarith
    have hcut_y : floerCut (sideSign * y 1) = 1 := floerCut_eq_one_of_two_le hy2
    set v₁ : T.E := srcInvMap d hd L₀ g hγU L y (ξ (y + !₂[0, shiftSign * L.1]))
    set v₂ : T.E := ξ (y + !₂[0, shiftSign * L₀.1])
    have hΔ_eq : Δ_sec L y = v₁ + (-1 : ℝ) • v₂ := by
      simp only [Δ_sec, hcut_y, one_smul, neg_one_smul, ← sub_eq_add_neg]; rfl
    have hsq := floerMetric_add_sq_le F₀ (y 1) (floerPoint (d L₀).glued.stage.map y) v₁ ((-1 : ℝ) • v₂)
    have hv2_eq : F₀.floerMetric (y 1) (floerPoint (d L₀).glued.stage.map y) v₂ v₂ = f0_q y := by
      dsimp only [f0_q, v₂]; rw [hcut_y, one_smul]
    have hv2_neg : F₀.floerMetric (y 1) (floerPoint (d L₀).glued.stage.map y) ((-1 : ℝ) • v₂) ((-1 : ℝ) • v₂) = f0_q y := by
      rw [floerMetric_smul_left', floerMetric_smul_right', hv2_eq]; ring
    rw [← hΔ_eq, hv2_neg] at hsq
    -- Bound `F₀(v₁, v₁) ≤ 2 * f0_q (y + c_sh)`
    have hmet1 := hLmet y v₁ v₁
    dsimp only at hmet1
    have hσv1 : g.toTrivialization.srcTransport ⟨(preglueStage d hd L).includeData, hγU L⟩ y v₁ =
        ξ (y + !₂[0, shiftSign * L.1]) :=
      (g.toTrivialization.srcTransport ⟨(preglueStage d hd L).includeData, hγU L⟩ y).apply_symm_apply _
    rw [hσv1, mul_assoc, Real.mul_self_sqrt (floerMetric_nonneg' _ _ _ _)] at hmet1
    have hv1_le_FL : F₀.floerMetric (y 1) (floerPoint (d L₀).glued.stage.map y) v₁ v₁ ≤
        2 * (d L).glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint (d L).glued.stage.map y)
          (ξ (y + !₂[0, shiftSign * L.1])) (ξ (y + !₂[0, shiftSign * L.1])) := by
      have h1 := (abs_le.1 hmet1).1
      linarith
    -- Match `F_L` at `y` with `f0_q` at `z = y + c_sh`
    set z : PlaneCoord := y + c_sh
    have hz1_eq : sideSign * z 1 = sideSign * y 1 - (L.1 - L₀.1) := by
      have hc1 : z 1 = y 1 + shiftSign * (L.1 - L₀.1) := by simp [z, c_sh]
      rw [hc1, mul_add, ← mul_assoc, hshift_eq, mul_neg, hside_sq]; ring
    have hz_geS : S ≤ sideSign * z 1 := by
      have hab := (abs_lt.1 hLL1).2; linarith
    have hz_ge2 : 2 ≤ sideSign * z 1 := by linarith
    have hcut_z : floerCut (sideSign * z 1) = 1 := floerCut_eq_one_of_two_le hz_ge2
    have hz_shift : z + !₂[0, shiftSign * L₀.1] = y + !₂[0, shiftSign * L.1] := by
      ext j; fin_cases j <;> simp [z, c_sh]; ring
    have hpt_eq : floerPoint (d L).glued.stage.map y = floerPoint (d L₀).glued.stage.map z := by
      change (d L).glued.stage.map.outward true y = (d L₀).glued.stage.map.outward true z
      rw [hmatch L y (by linarith), hmatch L₀ z (by linarith), hz_shift]
    have hJ_eq : (d L).glued.stage.path.J (y 1) = (d L₀).glued.stage.path.J (z 1) := by
      rw [hmatchJ L y (by linarith), hmatchJ L₀ z (by linarith)]
      have harg : y 1 + shiftSign * L.1 = z 1 + shiftSign * L₀.1 := by
        have := congrArg (fun p : PlaneCoord => p 1) hz_shift
        simpa using this.symm
      rw [harg]
    have hFL_eq : (d L).glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint (d L).glued.stage.map y)
        (ξ (y + !₂[0, shiftSign * L.1])) (ξ (y + !₂[0, shiftSign * L.1])) = f0_q z := by
      change T.σ.omega (floerPoint (d L).glued.stage.map y) (ξ (y + !₂[0, shiftSign * L.1]))
          (((d L).glued.stage.path.J (y 1)).endo (floerPoint (d L).glued.stage.map y)
            (ξ (y + !₂[0, shiftSign * L.1]))) =
        T.σ.omega (floerPoint (d L₀).glued.stage.map z) (floerCut (sideSign * z 1) • ξ (z + !₂[0, shiftSign * L₀.1]))
          (((d L₀).glued.stage.path.J (z 1)).endo (floerPoint (d L₀).glued.stage.map z)
            (floerCut (sideSign * z 1) • ξ (z + !₂[0, shiftSign * L₀.1])))
      rw [hcut_z, one_smul, hz_shift, hpt_eq, hJ_eq]
    rw [hFL_eq] at hv1_le_FL
    have htot_real : F₀.floerMetric (y 1) (floerPoint (d L₀).glued.stage.map y) (Δ_sec L y) (Δ_sec L y) ≤
        4 * f0_q z + 2 * f0_q y := by linarith
    refine (ENNReal.ofReal_le_ofReal htot_real).trans ?_
    rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (floerMetric_nonneg' _ _ _ _))
        (mul_nonneg (by norm_num) (floerMetric_nonneg' _ _ _ _))]
  have hTcut_sub_S : T_cut ⊆ periodStrip ∩ {y : PlaneCoord | S ≤ sideSign * y 1} := by
    rintro y ⟨hy1, hy2⟩
    have hy2' : S_cut ≤ sideSign * y 1 := hy2
    exact ⟨hy1, show S ≤ sideSign * y 1 by linarith⟩
  have hTcut_sub_pre : T_cut ⊆ (· + c_sh) ⁻¹' (periodStrip ∩ {y : PlaneCoord | S ≤ sideSign * y 1}) := by
    rintro y ⟨hy_strip, hy_Scut⟩
    have hy_Scut' : S_cut ≤ sideSign * y 1 := hy_Scut
    refine ⟨?_, ?_⟩
    · have h0 : (y + c_sh) 0 = y 0 := by simp [c_sh]
      exact ⟨by show 0 ≤ (y + c_sh) 0; rw [h0]; exact hy_strip.1,
        by show (y + c_sh) 0 < 1; rw [h0]; exact hy_strip.2⟩
    · have hc1 : (y + c_sh) 1 = y 1 + shiftSign * (L.1 - L₀.1) := by simp [c_sh]
      have hz1_eq : sideSign * (y + c_sh) 1 = sideSign * y 1 - (L.1 - L₀.1) := by
        rw [hc1, mul_add, ← mul_assoc, hshift_eq, mul_neg, hside_sq]; ring
      have hab := (abs_lt.1 hLL1).2
      show S ≤ sideSign * (y + c_sh) 1
      linarith
  have hlint_shift : ∫⁻ y in T_cut, ENNReal.ofReal (f0_q (y + c_sh)) ≤ ENNReal.ofReal (ε / 16) := by
    refine (lintegral_mono_set hTcut_sub_pre).trans ?_
    rw [MeasurePreserving.setLIntegral_comp_preimage_emb (measurePreserving_add_right volume c_sh)
      (measurableEmbedding_addRight c_sh) (fun z => ENNReal.ofReal (f0_q z))]
    exact hStail.le
  have hlint_self : ∫⁻ y in T_cut, ENNReal.ofReal (f0_q y) ≤ ENNReal.ofReal (ε / 16) :=
    (lintegral_mono_set hTcut_sub_S).trans hStail.le
  have hmeas_f0_T : AEMeasurable (fun y => ENNReal.ofReal (2 * f0_q y)) (volume.restrict T_cut) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((hint_q0.mono_set inter_subset_left).const_mul 2).aestronglyMeasurable.aemeasurable
  have htail_int : ∫⁻ y in T_cut,
      ENNReal.ofReal (F₀.floerMetric (y 1) (floerPoint (d L₀).glued.stage.map y) (Δ_sec L y) (Δ_sec L y)) ≤
      ENNReal.ofReal (3 * ε / 8) := by
    calc ∫⁻ y in T_cut, _
        ≤ ∫⁻ y in T_cut, (ENNReal.ofReal (4 * f0_q (y + c_sh)) + ENNReal.ofReal (2 * f0_q y)) :=
          lintegral_mono_ae (ae_restrict_of_forall_mem hmeas_Tcut htail_pw)
      _ = (∫⁻ y in T_cut, ENNReal.ofReal (4 * f0_q (y + c_sh))) +
          (∫⁻ y in T_cut, ENNReal.ofReal (2 * f0_q y)) := lintegral_add_right' _ hmeas_f0_T
      _ = ENNReal.ofReal 4 * (∫⁻ y in T_cut, ENNReal.ofReal (f0_q (y + c_sh))) +
          ENNReal.ofReal 2 * (∫⁻ y in T_cut, ENNReal.ofReal (f0_q y)) := by
          simp_rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 by norm_num),
            ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num)]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal 4 * ENNReal.ofReal (ε / 16) + ENNReal.ofReal 2 * ENNReal.ofReal (ε / 16) :=
          add_le_add (mul_le_mul_left' hlint_shift _) (mul_le_mul_left' hlint_self _)
      _ = ENNReal.ofReal (3 * ε / 8) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  -- Combine all three regions!
  have htot_enn : ENNReal.ofReal (pulledInner d hd hL2 L₀ g hγU L₀ (q_vec L - q_vec L₀) (q_vec L - q_vec L₀)) <
      ENNReal.ofReal ε := by
    rw [hofReal_eq]
    calc ∫⁻ y in periodStrip, _
        ≤ ∫⁻ y in ({y : PlaneCoord | sideSign * y 1 < 1} ∪
            (⋃ j ∈ s_fin, Metric.ball j.1 (rad j.1 j.2) ∩ {y : PlaneCoord | 1 ≤ sideSign * y 1})) ∪
            T_cut, _ := lintegral_mono_set hcov_strip
      _ ≤ (∫⁻ y in {y : PlaneCoord | sideSign * y 1 < 1}, _) +
          (∫⁻ y in ⋃ j ∈ s_fin, Metric.ball j.1 (rad j.1 j.2) ∩ {y : PlaneCoord | 1 ≤ sideSign * y 1}, _) +
          (∫⁻ y in T_cut, _) :=
          (lintegral_union_le _ _ _).trans (add_le_add_right (lintegral_union_le _ _ _) _)
      _ ≤ 0 + ENNReal.ofReal (ε / 2) + ENNReal.ofReal (3 * ε / 8) := by
          rw [hzero_lt1]
          exact add_le_add (add_le_add_left hball_union 0) htail_int
      _ = ENNReal.ofReal (7 * ε / 8) := by
          rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)
  exact (ENNReal.ofReal_lt_ofReal_iff hε).1 htot_enn

/-- Fact C: `L²` convergence of pulled-back preglued sections for any `(w₁, w₂) : m₁.W × m₂.W`. -/
theorem preglue_L2_tendsto {A : FloerTube q} {Lmin Lmax : ℝ}
    (htube : PreglueTubeCondition m₁ m₂ A Lmin)
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1) (hL2 : ∀ L, (d L).L2Sub = ⊤)
    (L₀ : Set.Icc Lmin Lmax) {U : Set (FloerParameterFiber T p r k δ)}
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData U)
    (hγU : ∀ L, (preglueStage d hd L).includeData ∈ U)
    (w₁ : m₁.W) (w₂ : m₂.W) :
    Tendsto (fun L =>
      pulledInner d hd hL2 L₀ g hγU L₀
        (pulledSrcEquiv d hd L₀ g hγU L ((d L).preglue (w₁, w₂)) -
          pulledSrcEquiv d hd L₀ g hγU L₀ ((d L₀).preglue (w₁, w₂)))
        (pulledSrcEquiv d hd L₀ g hγU L ((d L).preglue (w₁, w₂)) -
          pulledSrcEquiv d hd L₀ g hγU L₀ ((d L₀).preglue (w₁, w₂))))
      (𝓝 L₀) (𝓝 0) := by
  obtain ⟨ξ₁, hξ₁⟩ := m₁.src.isRealization.exists_rep w₁
  obtain ⟨ξ₂, hξ₂⟩ := m₂.src.isRealization.exists_rep w₂
  have hzero1 : m₁.src.rel 0 (0 : PlaneCoord → T.E) := by
    have := m₁.src.isRealization.rel_smul 0 w₁ ξ₁ hξ₁
    simpa only [zero_smul] using this
  have hzero2 : m₂.src.rel 0 (0 : PlaneCoord → T.E) := by
    have := m₂.src.isRealization.rel_smul 0 w₂ ξ₂ hξ₂
    simpa only [zero_smul] using this
  let q₁ : Set.Icc Lmin Lmax → g.W := fun L => pulledSrcEquiv d hd L₀ g hγU L ((d L).preglue (w₁, 0))
  let q₂ : Set.Icc Lmin Lmax → g.W := fun L => pulledSrcEquiv d hd L₀ g hγU L ((d L).preglue (0, w₂))
  have hq₁_tend : Tendsto (fun L => pulledInner d hd hL2 L₀ g hγU L₀ (q₁ L - q₁ L₀) (q₁ L - q₁ L₀))
      (𝓝 L₀) (𝓝 0) := by
    refine preglue_side_L2_tendsto htube d hd hL2 L₀ g hγU m₁ (-1) 1 (by norm_num) (by norm_num)
      w₁ ξ₁ hξ₁ q₁ ?_ ?_ ?_
    · intro L
      obtain ⟨ξ₃, hξ₃_rel, hξ₃_ae⟩ := (d L).preglue_rep w₁ 0 ξ₁ 0 hξ₁ hzero2
      refine source_rel_congr_ae' g.toTrivialization.srcRef
        (pulledSrcEquiv_rep d hd L₀ g hγU L _ ξ₃ hξ₃_rel) ?_
      filter_upwards [hξ₃_ae] with y hy
      change (g.toTrivialization.srcTransport ⟨(preglueStage d hd L).includeData, hγU L⟩ y).symm (ξ₃ y) = _
      rw [hy, (hd L).1]
      have hsh : !₂[(0 : ℝ), -L.1] = !₂[0, (-1) * L.1] := by ext j; fin_cases j <;> simp
      rw [hsh]; simp
    · intro L y hy
      have hy1 : 1 ≤ y 1 := by linarith
      have hu := (hd L).2.2.2.2.2.1 (QuotientAddGroup.mk (y 0)) (y 1) hy1
      change (d L).glued.stage.map.u (QuotientAddGroup.mk (y 0), y 1) =
        m₁.stage.map.u (QuotientAddGroup.mk ((y + !₂[0, (-1) * L.1]) 0), (y + !₂[0, (-1) * L.1]) 1)
      have h0 : (y + !₂[0, (-1) * L.1]) 0 = y 0 := by simp
      have h1 : (y + !₂[0, (-1) * L.1]) 1 = y 1 - L.1 := by simp; ring
      rw [h0, h1, hu]
    · intro L y hy
      have hy0 : 0 ≤ y 1 := by linarith
      have hJ := ((hd L).2.2.2.1 (y 1) hy0).2
      rw [hJ]; congr 1; ring
  have hq₂_tend : Tendsto (fun L => pulledInner d hd hL2 L₀ g hγU L₀ (q₂ L - q₂ L₀) (q₂ L - q₂ L₀))
      (𝓝 L₀) (𝓝 0) := by
    refine preglue_side_L2_tendsto htube d hd hL2 L₀ g hγU m₂ 1 (-1) (by norm_num) (by norm_num)
      w₂ ξ₂ hξ₂ q₂ ?_ ?_ ?_
    · intro L
      obtain ⟨ξ₃, hξ₃_rel, hξ₃_ae⟩ := (d L).preglue_rep 0 w₂ 0 ξ₂ hzero1 hξ₂
      refine source_rel_congr_ae' g.toTrivialization.srcRef
        (pulledSrcEquiv_rep d hd L₀ g hγU L _ ξ₃ hξ₃_rel) ?_
      filter_upwards [hξ₃_ae] with y hy
      change (g.toTrivialization.srcTransport ⟨(preglueStage d hd L).includeData, hγU L⟩ y).symm (ξ₃ y) = _
      rw [hy, (hd L).1]
      have hsh : y - !₂[(0 : ℝ), -L.1] = y + !₂[0, 1 * L.1] := by ext j; fin_cases j <;> simp
      rw [hsh]; simp
    · intro L y hy
      have hy1 : y 1 ≤ -1 := by linarith
      have hu := (hd L).2.2.2.2.2.2.1 (QuotientAddGroup.mk (y 0)) (y 1) hy1
      change (d L).glued.stage.map.u (QuotientAddGroup.mk (y 0), y 1) =
        m₂.stage.map.u (QuotientAddGroup.mk ((y + !₂[0, 1 * L.1]) 0), (y + !₂[0, 1 * L.1]) 1)
      have h0 : (y + !₂[0, 1 * L.1]) 0 = y 0 := by simp
      have h1 : (y + !₂[0, 1 * L.1]) 1 = y 1 + L.1 := by simp
      rw [h0, h1, hu]
    · intro L y hy
      have hy0 : y 1 ≤ 0 := by linarith
      have hJ := ((hd L).2.2.2.2.1 (y 1) hy0).2
      rw [hJ]; congr 1; ring
  have hsum_eq : ∀ L : Set.Icc Lmin Lmax,
      pulledSrcEquiv d hd L₀ g hγU L ((d L).preglue (w₁, w₂)) = q₁ L + q₂ L := fun L => by
    have hpair : (w₁, w₂) = (w₁, (0 : m₂.W)) + ((0 : m₁.W), w₂) := by ext <;> simp
    dsimp only [q₁, q₂]
    rw [← map_add, ← map_add, ← hpair]
  refine squeeze_zero (fun L => pulledInner_nonneg d hd hL2 L₀ g hγU L₀ _) (fun L => ?_)
    (by simpa only [mul_zero, add_zero] using (hq₁_tend.const_mul 2).add (hq₂_tend.const_mul 2))
  have hsplit : pulledSrcEquiv d hd L₀ g hγU L ((d L).preglue (w₁, w₂)) -
      pulledSrcEquiv d hd L₀ g hγU L₀ ((d L₀).preglue (w₁, w₂)) =
      (q₁ L - q₁ L₀) + (q₂ L - q₂ L₀) := by
    rw [hsum_eq L, hsum_eq L₀]; abel
  rw [hsplit]
  exact pulledInner_add_sq_le d hd hL2 L₀ g hγU L₀ _ _

/-! ### Part 3: Gram matrix continuity and positivity of kernel transition determinant -/

/-- Transitivity of `kernelChange` for three operators sharing a single approximate right inverse `Q`. -/
theorem kernelChange_trans {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A B C : W →L[ℝ] Y} {Q : Y →L[ℝ] W}
    (ha : CanCorrect A Q) (hb : CanCorrect B Q) (hc : CanCorrect C Q) :
    (kernelChange ha hb).trans (kernelChange hb hc) = kernelChange ha hc := by
  ext x
  change (project C (correct C Q) (project B (correct B Q) x.val)) = project C (correct C Q) x.val
  have hz : ∀ y, project C (correct C Q) (Q y) = 0 := fun y => by
    rw [project_apply, hc.recover, sub_self]
  rw [project_apply (A := B), map_sub]
  change project C (correct C Q) x.val - project C (correct C Q) (Q _) = project C (correct C Q) x.val
  rw [hz, sub_zero]

/-- Positivity of the determinant of the kernel transition map
`T(L) = (κ̃ L₀)⁻¹ ∘ (kernelChange h00 hL)⁻¹ ∘ (κ̃ L)` for `L` sufficiently close to `L₀`,
via the Gram matrix identity `G(L) * C(L) = R(L)`. -/
theorem det_kernelTransition_pos {A : FloerTube q} {Lmin Lmax : ℝ}
    (htube : PreglueTubeCondition m₁ m₂ A Lmin)
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1) (hL2 : ∀ L, (d L).L2Sub = ⊤)
    (L₀ : Set.Icc Lmin Lmax) {U : Set (FloerParameterFiber T p r k δ)}
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData U)
    (hγU : ∀ L, (preglueStage d hd L).includeData ∈ U)
    (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (I : AuxInnerProduct (C₁.n + C₂.n))
    (e_aux : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n))
    (P : Set.Icc Lmin Lmax → (g.W →L[ℝ] g.Y)) (hP_cont : ContinuousAt P L₀)
    (M : Set.Icc Lmin Lmax → (Aux (C₁.n + C₂.n) →L[ℝ] g.Y)) (hM_cont : ContinuousAt M L₀)
    (Q : g.Y →L[ℝ] Aux (C₁.n + C₂.n) × g.W)
    (h00 : CanCorrect (augmented (P L₀) (M L₀).toLinearMap) Q)
    (hLL : ∀ᶠ L : Set.Icc Lmin Lmax in 𝓝 L₀, CanCorrect (augmented (P L) (M L).toLinearMap) Q)
    (κ_pull : ∀ L : Set.Icc Lmin Lmax,
      (stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L) ≃ₗ[ℝ]
        stabilizedKernel (P L) (M L).toLinearMap)
    (h_ortho : ∀ (L : Set.Icc Lmin Lmax)
      (x : stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L)
      (z : stabilizedKernel (P L) (M L).toLinearMap),
      I.inner (e_aux (x.1.1.1, x.2.1.1) - (κ_pull L x).1.1) z.1.1 +
        pulledInner d hd hL2 L₀ g hγU L
          (pulledSrcEquiv d hd L₀ g hγU L ((d L).preglue (x.1.1.2, x.2.1.2)) - (κ_pull L x).1.2)
          z.1.2 = 0) :
    ∀ᶠ L : Set.Icc Lmin Lmax in 𝓝 L₀,
      ∀ (hL : CanCorrect (augmented (P L) (M L).toLinearMap) Q),
        0 < LinearMap.det
          ((((κ_pull L).trans (kernelChange h00 hL).symm).trans (κ_pull L₀).symm).toLinearMap) := by
  classical
  haveI : CompleteSpace g.W := g.completeW
  haveI : CompleteSpace g.Y := g.completeY
  haveI : FiniteDimensional ℝ (stabilizedKernel m₁.op C₁.L) := stabilized_finite m₁.op C₁.L m₁.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel m₂.op C₂.L) := stabilized_finite m₂.op C₂.L m₂.fredholm
  let K_src := stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L
  haveI : FiniteDimensional ℝ K_src := inferInstance
  haveI : Module.Free ℝ K_src := Module.Free.of_divisionRing ℝ K_src
  let dimK : ℕ := Module.finrank ℝ K_src
  let u : Basis (Fin dimK) ℝ K_src := Module.finBasis ℝ K_src
  -- Total inner product on `Aux (C₁.n + C₂.n) × g.W` at neck length `L`
  let B_tot : Set.Icc Lmin Lmax → (Aux (C₁.n + C₂.n) × g.W) → (Aux (C₁.n + C₂.n) × g.W) → ℝ :=
    fun L a b => I.inner a.1 b.1 + pulledInner d hd hL2 L₀ g hγU L a.2 b.2
  have hB_symm : ∀ L a b, B_tot L a b = B_tot L b a := fun L a b => by
    dsimp only [B_tot]; rw [I.symm, pulledInner_symm]
  have hB_add_left : ∀ L a₁ a₂ b, B_tot L (a₁ + a₂) b = B_tot L a₁ b + B_tot L a₂ b := fun L a₁ a₂ b => by
    dsimp only [B_tot]; rw [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, pulledInner_add_left]; ring
  have hB_smul_left : ∀ L (c : ℝ) a b, B_tot L (c • a) b = c * B_tot L a b := fun L c a b => by
    dsimp only [B_tot]; rw [Prod.smul_fst, Prod.smul_snd, _root_.map_smul, LinearMap.smul_apply, smul_eq_mul,
      pulledInner_smul_left]; ring
  have hB_sub_left : ∀ L a₁ a₂ b, B_tot L (a₁ - a₂) b = B_tot L a₁ b - B_tot L a₂ b := fun L a₁ a₂ b => by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ a₂, hB_add_left, hB_smul_left]; ring
  have hB_sum_left : ∀ {ι : Type} (s : Finset ι) L (f : ι → Aux (C₁.n + C₂.n) × g.W) b,
      B_tot L (∑ i ∈ s, f i) b = ∑ i ∈ s, B_tot L (f i) b := by
    intro ι s L f b
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 := hB_smul_left L 0 0 b; simpa using h0
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, hB_add_left, ih]
  have hB_sum_right : ∀ {ι : Type} (s : Finset ι) L a (f : ι → Aux (C₁.n + C₂.n) × g.W),
      B_tot L a (∑ i ∈ s, f i) = ∑ i ∈ s, B_tot L a (f i) := fun s L a f => by
    rw [hB_symm, hB_sum_left]
    exact Finset.sum_congr rfl fun i _ => hB_symm L (f i) a
  -- Basis images at `L₀` and their transported vectors `v_j L`
  let e : Fin dimK → stabilizedKernel (P L₀) (M L₀).toLinearMap := fun j => κ_pull L₀ (u j)
  let v : Fin dimK → Set.Icc Lmin Lmax → Aux (C₁.n + C₂.n) × g.W := fun j L =>
    if hL : CanCorrect (augmented (P L) (M L).toLinearMap) Q then (kernelChange h00 hL (e j)).1 else (e j).1
  let p_vec : Fin dimK → Set.Icc Lmin Lmax → Aux (C₁.n + C₂.n) × g.W := fun i L =>
    (e_aux ((u i).1.1.1, (u i).2.1.1),
      pulledSrcEquiv d hd L₀ g hγU L ((d L).preglue ((u i).1.1.2, (u i).2.1.2)))
  -- Continuity of `v j L → (e j).1` in `Aux × g.W`
  have haug_cont : ContinuousAt (fun L => augmented (P L) (M L).toLinearMap) L₀ := by
    have heq : (fun L => augmented (P L) (M L).toLinearMap) =
        fun L => (M L).comp (ContinuousLinearMap.fst ℝ (Aux (C₁.n + C₂.n)) g.W) +
          (P L).comp (ContinuousLinearMap.snd ℝ (Aux (C₁.n + C₂.n)) g.W) := by
      funext L; exact ContinuousLinearMap.ext fun z => rfl
    rw [heq]
    have h1 := ((ContinuousLinearMap.compL ℝ (Aux (C₁.n + C₂.n) × g.W) (Aux (C₁.n + C₂.n)) g.Y).flip
      (ContinuousLinearMap.fst ℝ (Aux (C₁.n + C₂.n)) g.W)).continuous.continuousAt.comp hM_cont
    have h2 := ((ContinuousLinearMap.compL ℝ (Aux (C₁.n + C₂.n) × g.W) g.W g.Y).flip
      (ContinuousLinearMap.snd ℝ (Aux (C₁.n + C₂.n)) g.W)).continuous.continuousAt.comp hP_cont
    exact h1.add h2
  obtain ⟨hcan_open, hcorr_cont, _, _⟩ := correctionAnalysis (Aux (C₁.n + C₂.n) × g.W) g.Y
  have hcorr_at : ContinuousAt (fun L => correct (augmented (P L) (M L).toLinearMap) Q) L₀ :=
    (hcorr_cont.continuousAt (hcan_open.mem_nhds h00)).comp (haug_cont.prod continuousAt_const)
  have hv_tend : ∀ j : Fin dimK, Tendsto (v j) (𝓝 L₀) (𝓝 (e j).1) := fun j => by
    have hv_aux : Tendsto (fun L => (e j).1 -
        correct (augmented (P L) (M L).toLinearMap) Q (augmented (P L) (M L).toLinearMap (e j).1))
        (𝓝 L₀) (𝓝 (e j).1) := by
      have h0 : (e j).1 - correct (augmented (P L₀) (M L₀).toLinearMap) Q
          (augmented (P L₀) (M L₀).toLinearMap (e j).1) = (e j).1 := by
        have hker : augmented (P L₀) (M L₀).toLinearMap (e j).1 = 0 := (e j).2
        rw [hker, map_zero, sub_zero]
      have haug_app : ContinuousAt (fun L => augmented (P L) (M L).toLinearMap (e j).1) L₀ :=
        (ContinuousLinearMap.apply ℝ g.Y (e j).1).continuous.continuousAt.comp haug_cont
      have heval_cont : Continuous (fun p : (g.Y →L[ℝ] Aux (C₁.n + C₂.n) × g.W) × g.Y => p.1 p.2) :=
        (ContinuousLinearMap.id ℝ (g.Y →L[ℝ] Aux (C₁.n + C₂.n) × g.W)).isBoundedBilinearMap.continuous
      have hcont_sub : ContinuousAt (fun L => (e j).1 -
          correct (augmented (P L) (M L).toLinearMap) Q (augmented (P L) (M L).toLinearMap (e j).1)) L₀ :=
        continuousAt_const.sub (heval_cont.continuousAt.comp (hcorr_at.prod haug_app))
      have htend_sub : Tendsto (fun L => (e j).1 -
          correct (augmented (P L) (M L).toLinearMap) Q (augmented (P L) (M L).toLinearMap (e j).1))
          (𝓝 L₀) (𝓝 ((e j).1 - correct (augmented (P L₀) (M L₀).toLinearMap) Q
            (augmented (P L₀) (M L₀).toLinearMap (e j).1))) := hcont_sub
      rwa [h0] at htend_sub
    refine hv_aux.congr' ?_
    filter_upwards [hLL] with L hL
    simp only [v, dif_pos hL]
    rfl
  -- Fact A: `‖w‖_{L²₀}² ≤ C_A * ‖w‖_{g.W}²`
  obtain ⟨C_A, hCA_pos, hCA_bd⟩ := inner_le_C_norm_sq d hd hL2 L₀ g hγU
  have hv_L2 : ∀ j : Fin dimK,
      Tendsto (fun L => pulledInner d hd hL2 L₀ g hγU L₀ ((v j L).2 - (v j L₀).2) ((v j L).2 - (v j L₀).2))
        (𝓝 L₀) (𝓝 0) := fun j => by
    have hv0 : v j L₀ = (e j).1 := by
      simp only [v, dif_pos h00, kernelChange_self]
    rw [hv0]
    have hnorm : Tendsto (fun L => C_A * ‖(v j L).2 - (e j).1.2‖ ^ 2) (𝓝 L₀) (𝓝 0) := by
      have hsub : Tendsto (fun L => (v j L).2 - (e j).1.2) (𝓝 L₀) (𝓝 0) := by
        simpa only [sub_self] using
          (continuous_snd.tendsto _ |>.comp (hv_tend j)).sub (tendsto_const_nhds (x := (e j).1.2))
      simpa only [norm_zero, zero_pow two_ne_zero, mul_zero] using
        ((hsub.norm.pow 2).const_mul C_A)
    refine squeeze_zero (fun L => pulledInner_nonneg d hd hL2 L₀ g hγU L₀ _) (fun L => ?_) hnorm
    exact hCA_bd ((v j L).2 - (e j).1.2)
  -- Continuity of `I.inner` on finite-dimensional `Aux (C₁.n + C₂.n)`
  have hI_cont : Continuous (fun p : Aux (C₁.n + C₂.n) × Aux (C₁.n + C₂.n) => I.inner p.1 p.2) := by
    have hsum : (fun p : Aux (C₁.n + C₂.n) × Aux (C₁.n + C₂.n) => I.inner p.1 p.2) =
        fun p => ∑ i : Fin (C₁.n + C₂.n), ∑ j : Fin (C₁.n + C₂.n),
          p.1 i * p.2 j * I.inner (Pi.single i (1 : ℝ) : Aux (C₁.n + C₂.n))
            (Pi.single j (1 : ℝ) : Aux (C₁.n + C₂.n)) := by
      funext ⟨a, b⟩
      have ha : a = ∑ i : Fin (C₁.n + C₂.n), a i • (Pi.single i (1 : ℝ) : Aux (C₁.n + C₂.n)) := by
        ext k; simp [Pi.single_apply]
      have hb : b = ∑ j : Fin (C₁.n + C₂.n), b j • (Pi.single j (1 : ℝ) : Aux (C₁.n + C₂.n)) := by
        ext k; simp [Pi.single_apply]
      dsimp only
      conv_lhs => rw [ha]
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [hb]
      rw [_root_.map_smul, LinearMap.smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [_root_.map_smul, smul_eq_mul]; ring
    rw [hsum]
    exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      (((continuous_apply i).comp continuous_fst).mul ((continuous_apply j).comp continuous_snd)).mul continuous_const
  -- Define matrices `G(L)` and `R(L)`
  let G : Set.Icc Lmin Lmax → Matrix (Fin dimK) (Fin dimK) ℝ := fun L j k => B_tot L (v j L) (v k L)
  let R : Set.Icc Lmin Lmax → Matrix (Fin dimK) (Fin dimK) ℝ := fun L j i => B_tot L (p_vec i L) (v j L)
  have hG_tend : Tendsto G (𝓝 L₀) (𝓝 (G L₀)) := by
    rw [tendsto_pi_nhds]; intro j; rw [tendsto_pi_nhds]; intro k
    have haux : Tendsto (fun L => I.inner (v j L).1 (v k L).1) (𝓝 L₀) (𝓝 (I.inner (v j L₀).1 (v k L₀).1)) := by
      have hv0j : v j L₀ = (e j).1 := by simp only [v, dif_pos h00, kernelChange_self]
      have hv0k : v k L₀ = (e k).1 := by simp only [v, dif_pos h00, kernelChange_self]
      rw [hv0j, hv0k]
      exact (hI_cont.tendsto _).comp
        ((continuous_fst.tendsto _ |>.comp (hv_tend j)).prod_mk_nhds (continuous_fst.tendsto _ |>.comp (hv_tend k)))
    exact haux.add (tendsto_pulledInner_of_L2 htube d hd hL2 L₀ g hγU (hv_L2 j) (hv_L2 k))
  have hR_tend : Tendsto R (𝓝 L₀) (𝓝 (G L₀)) := by
    rw [tendsto_pi_nhds]; intro j; rw [tendsto_pi_nhds]; intro i
    have hR0_eq : R L₀ j i = G L₀ j i := by
      have hv0j : v j L₀ = (e j).1 := by simp only [v, dif_pos h00, kernelChange_self]
      have hv0i : v i L₀ = (e i).1 := by simp only [v, dif_pos h00, kernelChange_self]
      dsimp only [R, G]
      rw [hv0j, hv0i]
      have ho := h_ortho L₀ (u i) (e j)
      have hsub : B_tot L₀ (p_vec i L₀ - (e i).1) (e j).1 = 0 := ho
      rw [hB_sub_left] at hsub
      rw [sub_eq_zero.1 hsub, hB_symm]
    rw [← hR0_eq]
    have haux : Tendsto (fun L => I.inner (p_vec i L).1 (v j L).1) (𝓝 L₀)
        (𝓝 (I.inner (p_vec i L₀).1 (v j L₀).1)) := by
      have hv0j : v j L₀ = (e j).1 := by simp only [v, dif_pos h00, kernelChange_self]
      rw [hv0j]
      exact (hI_cont.tendsto _).comp
        (tendsto_const_nhds.prod_mk_nhds (continuous_fst.tendsto _ |>.comp (hv_tend j)))
    have hp_L2 : Tendsto (fun L => pulledInner d hd hL2 L₀ g hγU L₀
        ((p_vec i L).2 - (p_vec i L₀).2) ((p_vec i L).2 - (p_vec i L₀).2)) (𝓝 L₀) (𝓝 0) :=
      preglue_L2_tendsto htube d hd hL2 L₀ g hγU (u i).1.1.2 (u i).2.1.2
    exact haux.add (tendsto_pulledInner_of_L2 htube d hd hL2 L₀ g hγU hp_L2 (hv_L2 j))
  -- `G L₀` is invertible (positive-definite Gram matrix!)
  have hG0_det_ne : (G L₀).det ≠ 0 := by
    intro hdet0
    obtain ⟨c, hc_ne, hmul0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
    have hdot0 : dotProduct c ((G L₀).mulVec c) = 0 := by rw [hmul0, dotProduct_zero]
    let w_sum : Aux (C₁.n + C₂.n) × g.W := ∑ j : Fin dimK, c j • (e j).1
    have hB_eq : B_tot L₀ w_sum w_sum = 0 := by
      rw [hB_sum_left]
      have h1 : (∑ j : Fin dimK, B_tot L₀ (c j • (e j).1) w_sum) = dotProduct c ((G L₀).mulVec c) := by
        simp only [dotProduct, Matrix.mulVec]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hB_smul_left, hB_sum_right]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hB_symm, hB_smul_left, hB_symm]
        have hv0j : v j L₀ = (e j).1 := by simp only [v, dif_pos h00, kernelChange_self]
        have hv0k : v k L₀ = (e k).1 := by simp only [v, dif_pos h00, kernelChange_self]
        dsimp only [G]; rw [hv0j, hv0k]; ring
      rw [h1, hdot0]
    have hI0 : I.inner w_sum.1 w_sum.1 = 0 := by
      have h1 := I.nonneg w_sum.1
      have h2 := pulledInner_nonneg d hd hL2 L₀ g hγU L₀ w_sum.2
      dsimp only [B_tot] at hB_eq; linarith
    have hW0 : pulledInner d hd hL2 L₀ g hγU L₀ w_sum.2 w_sum.2 = 0 := by
      have h1 := I.nonneg w_sum.1
      have h2 := pulledInner_nonneg d hd hL2 L₀ g hγU L₀ w_sum.2
      dsimp only [B_tot] at hB_eq; linarith
    have hw1 : w_sum.1 = 0 := (I.pos _).1 hI0
    have hw2 : w_sum.2 = 0 := by
      have h0 := ((d L₀).inner_pos _).1 hW0
      have h1 : (pulledSrcEquiv d hd L₀ g hγU L₀).symm w_sum.2 = 0 := congrArg Subtype.val h0
      exact (pulledSrcEquiv d hd L₀ g hγU L₀).symm.injective (h1.trans (map_zero _).symm)
    have hw0 : w_sum = 0 := Prod.ext hw1 hw2
    have hker0 : (∑ j : Fin dimK, c j • e j) = 0 := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] using hw0
    have hu0 : (∑ j : Fin dimK, c j • u j) = 0 := by
      apply (κ_pull L₀).injective
      rw [map_zero, map_sum]
      simpa only [_root_.map_smul] using hker0
    have hc0 : c = 0 := by
      funext j
      have := congrArg (fun x => u.repr x j) hu0
      simpa [map_sum, _root_.map_smul, u.repr_self, Finsupp.single_apply] using this
    exact hc_ne hc0
  -- Continuity of `R(L).det / G(L).det → 1 > 0`
  have hdetG_tend : Tendsto (fun L => (G L).det) (𝓝 L₀) (𝓝 (G L₀).det) :=
    (continuous_id.matrix_det.tendsto _).comp hG_tend
  have hdetR_tend : Tendsto (fun L => (R L).det) (𝓝 L₀) (𝓝 (G L₀).det) :=
    (continuous_id.matrix_det.tendsto _).comp hR_tend
  have hratio_tend : Tendsto (fun L => (R L).det / (G L).det) (𝓝 L₀) (𝓝 1) := by
    simpa only [div_self hG0_det_ne] using hdetR_tend.div hdetG_tend hG0_det_ne
  have hev_pos := hratio_tend.eventually (Ioi_mem_nhds zero_lt_one)
  have hev_ne := hdetG_tend.eventually (isOpen_ne.mem_nhds hG0_det_ne)
  filter_upwards [hev_pos, hev_ne] with L hpos hGne hL
  -- Matrix identity `G(L) * C(L) = R(L)`
  set T_L : K_src ≃ₗ[ℝ] K_src := ((κ_pull L).trans (kernelChange h00 hL).symm).trans (κ_pull L₀).symm
  set C_L : Matrix (Fin dimK) (Fin dimK) ℝ := LinearMap.toMatrix u u T_L.toLinearMap
  have hGC : G L * C_L = R L := by
    ext j i
    rw [Matrix.mul_apply]
    have hκ_exp : (κ_pull L (u i)).1 = ∑ k : Fin dimK, C_L k i • v k L := by
      have h1 : κ_pull L (u i) = kernelChange h00 hL (κ_pull L₀ (T_L (u i))) := by
        change κ_pull L (u i) =
          kernelChange h00 hL (κ_pull L₀ ((κ_pull L₀).symm ((kernelChange h00 hL).symm (κ_pull L (u i)))))
        rw [(κ_pull L₀).apply_symm_apply, (kernelChange h00 hL).apply_symm_apply]
      have h2 : T_L (u i) = ∑ k : Fin dimK, C_L k i • u k := by
        simpa only [C_L, LinearMap.toMatrix_apply, LinearEquiv.coe_coe] using (u.sum_repr (T_L (u i))).symm
      rw [h1, h2, map_sum, map_sum]
      simp only [Submodule.coe_sum, _root_.map_smul, Submodule.coe_smul_of_tower]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [v, dif_pos hL, e]
    have ho := h_ortho L (u i) (kernelChange h00 hL (e j))
    have hsub : B_tot L (p_vec i L - (κ_pull L (u i)).1) (v j L) = 0 := by
      simpa only [B_tot, p_vec, v, dif_pos hL] using ho
    rw [hB_sub_left] at hsub
    have hReq : R L j i = B_tot L ((κ_pull L (u i)).1) (v j L) := sub_eq_zero.1 hsub
    rw [hReq, hκ_exp, hB_sum_left]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hB_smul_left, hB_symm]
    dsimp only [G]; ring
  have hdet_mul : (G L).det * C_L.det = (R L).det := by
    rw [← Matrix.det_mul, hGC]
  have hdet_eq : LinearMap.det T_L.toLinearMap = (R L).det / (G L).det := by
    rw [← LinearMap.det_toMatrix u T_L.toLinearMap]
    exact eq_div_of_mul_eq hGne (by rw [mul_comm]; exact hdet_mul)
  rw [hdet_eq]
  exact hpos

end GramContinuity

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck

end
