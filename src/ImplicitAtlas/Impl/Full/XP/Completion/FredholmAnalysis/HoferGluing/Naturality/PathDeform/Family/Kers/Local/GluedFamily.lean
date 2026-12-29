import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local.TrivDomain
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local.MetricClose
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.Inner
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.ModelledDatum
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.AdaptedNorm
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst.Jets
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.FamilyOps

/-!
# Glued stage continuity, fixed-map `FloerTransport`, and continuous `L²` inner product

For continuous fixed-map matching curves `(γ₁, γ₂)` and a fixed neck length `L ≥ max R₁ R₂ + 2`:
1. `gluedStagePath` and `gluedStage` construct the glued `FloerStage T p r k δ R_L` with constant
   map `u_L` and shifted matching paths `(H₁(· - L), J₁(· - L))` on `s ≥ 0` and
   `(H₂(· + L), J₂(· + L))` on `s ≤ 0`.
2. `continuous_gluedStage` proves continuity of `τ ↦ gluedStage ... τ` in `FloerStage.standard`.
3. `fixedMapTransport` constructs a `FloerTransport m₀ m₁` over a single
   `FloerGeometricTrivialization` covering a continuous fixed-map `FloerStage` curve, with
   `srcTransport = id` and `tgtTransport = halfComplexDiff`.
4. `exists_continuous_l2Inner_fixedMap` constructs the operator-norm continuous family of `L²`
   bilinear forms `B : unitInterval → (W →L[ℝ] W →L[ℝ] ℝ)` along a continuous fixed-map stage curve.
-/

noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local

open MeasureTheory Set Filter Topology Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst
  (path_hCoord_smooth path_jCoord_smooth)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
  (fundStrip measurableSet_fundStrip l2InnerVal l2InnerVal_eq l2Inner_l2 exists_modelledDatum
   ae_zero_of_ae_zero_fundStrip)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
  (floerMetric_nonneg' floerMetric_add_left' floerMetric_add_right'
   floerMetric_smul_left' floerMetric_smul_right' floerMetric_cauchy_schwarz)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
  (sourceModel_rel_ae_eq sourceModel_rel_of_ae targetModel_rel_ae_eq targetModel_rel_of_ae)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
  (fromCoords_toCoords)
open scoped Manifold ContDiff Topology

private def metric_t2_gf (α : Type*) [MetricSpace α] : T2Space α := inferInstance

section GluedStageCont

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ} {R₁ R₂ : ℕ}

/-- Radius `R_L` for a glued stage at neck length `L`. -/
def gluedStageRadius (R₁ R₂ : ℕ) (L : ℝ) : ℕ :=
  Nat.ceil (max L 0) + max R₁ R₂ + 2

/-- Glued Hamiltonian path from two matching `FloerStage`s at neck length `L`. -/
def gluedStageH (s₁ : FloerStage T p q k δ R₁) (s₂ : FloerStage T q r k δ R₂) (L : ℝ) (s : ℝ) :
    T.M → FloerTime → ℝ :=
  if 0 ≤ s then s₁.path.H (s - L) else s₂.path.H (s + L)

/-- Glued compatible almost complex structure path from two matching `FloerStage`s at neck length `L`. -/
def gluedStageJ (s₁ : FloerStage T p q k δ R₁) (s₂ : FloerStage T q r k δ R₂) (L : ℝ) (s : ℝ) :
    AlmostComplexStructure T.I T.M :=
  if 0 ≤ s then s₁.path.J (s - L) else s₂.path.J (s + L)

theorem gluedStageH_eq_left {s₁ : FloerStage T p q k δ R₁} {s₂ : FloerStage T q r k δ R₂}
    {L : ℝ} (hL₁ : (R₁ : ℝ) + 1 ≤ L) (hL₂ : (R₂ : ℝ) + 1 ≤ L) {s : ℝ} (hs : -1 < s) :
    gluedStageH s₁ s₂ L s = s₁.path.H (s - L) := by
  unfold gluedStageH
  split_ifs with h0
  · rfl
  · rw [(s₁.left (s - L) (by linarith)).1, (s₂.right (s + L) (by linarith)).1]

theorem gluedStageH_eq_right {s₁ : FloerStage T p q k δ R₁} {s₂ : FloerStage T q r k δ R₂}
    {L : ℝ} (hL₁ : (R₁ : ℝ) + 1 ≤ L) (hL₂ : (R₂ : ℝ) + 1 ≤ L) {s : ℝ} (hs : s < 1) :
    gluedStageH s₁ s₂ L s = s₂.path.H (s + L) := by
  unfold gluedStageH
  split_ifs with h0
  · rw [(s₁.left (s - L) (by linarith)).1, (s₂.right (s + L) (by linarith)).1]
  · rfl

theorem gluedStageJ_eq_left {s₁ : FloerStage T p q k δ R₁} {s₂ : FloerStage T q r k δ R₂}
    (hm : s₁.path.matches s₂.path) {L : ℝ} (hL₁ : (R₁ : ℝ) + 1 ≤ L) (hL₂ : (R₂ : ℝ) + 1 ≤ L)
    {s : ℝ} (hs : -1 < s) :
    gluedStageJ s₁ s₂ L s = s₁.path.J (s - L) := by
  unfold gluedStageJ
  split_ifs with h0
  · rfl
  · rw [(s₁.left (s - L) (by linarith)).2, (s₂.right (s + L) (by linarith)).2, hm]

theorem gluedStageJ_eq_right {s₁ : FloerStage T p q k δ R₁} {s₂ : FloerStage T q r k δ R₂}
    (hm : s₁.path.matches s₂.path) {L : ℝ} (hL₁ : (R₁ : ℝ) + 1 ≤ L) (hL₂ : (R₂ : ℝ) + 1 ≤ L)
    {s : ℝ} (hs : s < 1) :
    gluedStageJ s₁ s₂ L s = s₂.path.J (s + L) := by
  unfold gluedStageJ
  split_ifs with h0
  · rw [(s₁.left (s - L) (by linarith)).2, (s₂.right (s + L) (by linarith)).2, hm]
  · rfl

/-- Glued `FloerCylinderPath` constructed directly from two matching `FloerStage`s. -/
def gluedStagePath (s₁ : FloerStage T p q k δ R₁) (s₂ : FloerStage T q r k δ R₂)
    (hm : s₁.path.matches s₂.path) (L : ℝ) (hL₁ : (R₁ : ℝ) + 1 ≤ L) (hL₂ : (R₂ : ℝ) + 1 ≤ L) :
    FloerCylinderPath T p r where
  H := gluedStageH s₁ s₂ L
  smoothH := by
    intro z
    letI := T.σ.manifold
    by_cases hz : -1 < z.1.2
    · have hshift : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod T.I)
          ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod T.I) ∞
          (fun w : (ℝ × ℝ) × T.M => ((w.1.1, w.1.2 - L), w.2)) :=
        ((contMDiff_fst.comp contMDiff_fst).prod_mk
          ((contMDiff_snd.comp contMDiff_fst).sub contMDiff_const)).prod_mk contMDiff_snd
      have h1 : ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod T.I) 𝓘(ℝ, ℝ) ∞
          (fun w : (ℝ × ℝ) × T.M => s₁.path.H (w.1.2 - L) w.2 (w.1.1 : FloerTime)) z :=
        (s₁.path.smoothH.comp hshift).contMDiffAt
      refine h1.congr_of_eventuallyEq ?_
      have ho : IsOpen {w : (ℝ × ℝ) × T.M | -1 < w.1.2} :=
        isOpen_lt continuous_const (continuous_snd.comp continuous_fst)
      filter_upwards [ho.mem_nhds hz] with w hw
      change gluedStageH s₁ s₂ L w.1.2 w.2 (w.1.1 : FloerTime) = _
      rw [gluedStageH_eq_left hL₁ hL₂ hw]
    · have hz' : z.1.2 < 1 := by linarith
      have hshift : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod T.I)
          ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod T.I) ∞
          (fun w : (ℝ × ℝ) × T.M => ((w.1.1, w.1.2 + L), w.2)) :=
        ((contMDiff_fst.comp contMDiff_fst).prod_mk
          ((contMDiff_snd.comp contMDiff_fst).add contMDiff_const)).prod_mk contMDiff_snd
      have h1 : ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod T.I) 𝓘(ℝ, ℝ) ∞
          (fun w : (ℝ × ℝ) × T.M => s₂.path.H (w.1.2 + L) w.2 (w.1.1 : FloerTime)) z :=
        (s₂.path.smoothH.comp hshift).contMDiffAt
      refine h1.congr_of_eventuallyEq ?_
      have ho : IsOpen {w : (ℝ × ℝ) × T.M | w.1.2 < 1} :=
        isOpen_lt (continuous_snd.comp continuous_fst) continuous_const
      filter_upwards [ho.mem_nhds hz'] with w hw
      change gluedStageH s₁ s₂ L w.1.2 w.2 (w.1.1 : FloerTime) = _
      rw [gluedStageH_eq_right hL₁ hL₂ hw]
  J := gluedStageJ s₁ s₂ L
  compatible := fun s => by
    unfold gluedStageJ
    split_ifs
    · exact s₁.path.compatible (s - L)
    · exact s₂.path.compatible (s + L)
  smoothJ := by
    intro z
    letI := T.σ.manifold
    by_cases hz : -1 < z.1
    · have hshift : ContMDiff (𝓘(ℝ, ℝ).prod T.I.tangent) (𝓘(ℝ, ℝ).prod T.I.tangent) ∞
          (fun w : ℝ × TangentBundle T.I T.M => (w.1 - L, w.2)) :=
        (contMDiff_fst.sub contMDiff_const).prod_mk contMDiff_snd
      have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod T.I.tangent) T.I.tangent ∞
          (fun w : ℝ × TangentBundle T.I T.M =>
            (⟨w.2.1, (s₁.path.J (w.1 - L)).endo w.2.1 w.2.2⟩ : TangentBundle T.I T.M)) z :=
        (s₁.path.smoothJ.comp hshift).contMDiffAt
      refine h1.congr_of_eventuallyEq ?_
      have ho : IsOpen {w : ℝ × TangentBundle T.I T.M | -1 < w.1} :=
        isOpen_lt continuous_const continuous_fst
      filter_upwards [ho.mem_nhds hz] with w hw
      change (⟨w.2.1, (gluedStageJ s₁ s₂ L w.1).endo w.2.1 w.2.2⟩ : TangentBundle T.I T.M) = _
      rw [gluedStageJ_eq_left hm hL₁ hL₂ hw]
    · have hz' : z.1 < 1 := by linarith
      have hshift : ContMDiff (𝓘(ℝ, ℝ).prod T.I.tangent) (𝓘(ℝ, ℝ).prod T.I.tangent) ∞
          (fun w : ℝ × TangentBundle T.I T.M => (w.1 + L, w.2)) :=
        (contMDiff_fst.add contMDiff_const).prod_mk contMDiff_snd
      have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod T.I.tangent) T.I.tangent ∞
          (fun w : ℝ × TangentBundle T.I T.M =>
            (⟨w.2.1, (s₂.path.J (w.1 + L)).endo w.2.1 w.2.2⟩ : TangentBundle T.I T.M)) z :=
        (s₂.path.smoothJ.comp hshift).contMDiffAt
      refine h1.congr_of_eventuallyEq ?_
      have ho : IsOpen {w : ℝ × TangentBundle T.I T.M | w.1 < 1} :=
        isOpen_lt continuous_fst continuous_const
      filter_upwards [ho.mem_nhds hz'] with w hw
      change (⟨w.2.1, (gluedStageJ s₁ s₂ L w.1).endo w.2.1 w.2.2⟩ : TangentBundle T.I T.M) = _
      rw [gluedStageJ_eq_right hm hL₁ hL₂ hw]
  minus := s₂.path.minus
  plus := s₁.path.plus
  atMinus := by
    refine Filter.eventually_atBot.2 ⟨-(L + (R₂ : ℝ)), fun s hs => ?_⟩
    have hs' : s < 1 := by linarith [Nat.cast_nonneg (α := ℝ) R₂]
    rw [gluedStageH_eq_right hL₁ hL₂ hs', gluedStageJ_eq_right hm hL₁ hL₂ hs']
    exact s₂.left (s + L) (by linarith)
  atPlus := by
    refine Filter.eventually_atTop.2 ⟨L + (R₁ : ℝ), fun s hs => ?_⟩
    have hs' : -1 < s := by linarith [Nat.cast_nonneg (α := ℝ) R₁]
    rw [gluedStageH_eq_left hL₁ hL₂ hs', gluedStageJ_eq_left hm hL₁ hL₂ hs']
    exact s₁.right (s - L) (by linarith)

/-- Glued `FloerStage` at neck length `L` with prescribed glued cylinder map `u_L`. -/
def gluedStage (s₁ : FloerStage T p q k δ R₁) (s₂ : FloerStage T q r k δ R₂)
    (hm : s₁.path.matches s₂.path) (L : ℝ) (hL₁ : (R₁ : ℝ) + 1 ≤ L) (hL₂ : (R₂ : ℝ) + 1 ≤ L)
    (u_L : FloerCylinderMap T p r) (hw_L : u_L.weighted k δ) :
    FloerStage T p r k δ (gluedStageRadius R₁ R₂ L) where
  path := gluedStagePath s₁ s₂ hm L hL₁ hL₂
  small := ⟨s₁.small.1, s₁.small.2.1, s₁.small.2.2.1, s₂.small.2.2.2.1, s₁.small.2.2.2.2⟩
  map := u_L
  weighted := hw_L
  left := fun s hs => by
    have hL_le : L ≤ (Nat.ceil (max L 0) : ℝ) := (le_max_left L 0).trans (Nat.le_ceil _)
    have hR₂_le : (R₂ : ℝ) ≤ max (R₁ : ℝ) (R₂ : ℝ) := le_max_right _ _
    have hrad : L + (R₂ : ℝ) + 2 ≤ (gluedStageRadius R₁ R₂ L : ℝ) := by
      unfold gluedStageRadius; push_cast; linarith
    have hs1 : s < 1 := by linarith [Nat.cast_nonneg (α := ℝ) R₂]
    change gluedStageH s₁ s₂ L s = r.H ∧ gluedStageJ s₁ s₂ L s = s₂.path.minus
    rw [gluedStageH_eq_right hL₁ hL₂ hs1, gluedStageJ_eq_right hm hL₁ hL₂ hs1]
    exact s₂.left (s + L) (by linarith)
  right := fun s hs => by
    have hL_le : L ≤ (Nat.ceil (max L 0) : ℝ) := (le_max_left L 0).trans (Nat.le_ceil _)
    have hR₁_le : (R₁ : ℝ) ≤ max (R₁ : ℝ) (R₂ : ℝ) := le_max_left _ _
    have hrad : L + (R₁ : ℝ) + 2 ≤ (gluedStageRadius R₁ R₂ L : ℝ) := by
      unfold gluedStageRadius; push_cast; linarith
    have hs1 : -1 < s := by linarith [Nat.cast_nonneg (α := ℝ) R₁]
    change gluedStageH s₁ s₂ L s = p.H ∧ gluedStageJ s₁ s₂ L s = s₁.path.plus
    rw [gluedStageH_eq_left hL₁ hL₂ hs1, gluedStageJ_eq_left hm hL₁ hL₂ hs1]
    exact s₁.right (s - L) (by linarith)

private theorem iteratedFDeriv_comp_add_right' {A B : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f : A → B) (c : A) (j : ℕ) (x : A) :
    iteratedFDeriv ℝ j (fun y => f (y + c)) x = iteratedFDeriv ℝ j f (x + c) := by
  induction j generalizing x with
  | zero => ext v; simp [iteratedFDeriv_zero_apply]
  | succ j ih =>
    have hfun : iteratedFDeriv ℝ j (fun y => f (y + c)) = fun y => iteratedFDeriv ℝ j f (y + c) :=
      funext ih
    ext m
    rw [iteratedFDeriv_succ_apply_left, hfun, fderiv_comp_add_right, iteratedFDeriv_succ_apply_left]

private theorem iteratedFDeriv_congr_nhds' {A B : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f g : A → B} {x : A} (h : f =ᶠ[𝓝 x] g) (j : ℕ) :
    iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j g x := by
  induction j generalizing x with
  | zero => ext m; simp [iteratedFDeriv_zero_apply, h.eq_of_nhds]
  | succ j ih =>
    have h' : iteratedFDeriv ℝ j f =ᶠ[𝓝 x] iteratedFDeriv ℝ j g :=
      h.eventuallyEq_nhds.mono fun y hy => ih hy
    ext m; rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left, h'.fderiv_eq]

private theorem continuousOn_iteratedFDeriv_open {A B : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F : A → B} {W : Set A} (hWo : IsOpen W) (hF : ContDiffOn ℝ ∞ F W) (j : ℕ) :
    ContinuousOn (iteratedFDeriv ℝ j F) W := fun x hx =>
  ((hF.contDiffAt (hWo.mem_nhds hx)).iteratedFDeriv_right (m := 0) (i := j)
    (by exact_mod_cast (le_top : (0 : ℕ∞) + j ≤ ⊤))).continuousAt.continuousWithinAt

/-- Continuity of `τ ↦ gluedStage (γ₁ τ) (γ₂ τ) ... u_L` in `FloerStage.standard` at fixed neck
length `L` and fixed cylinder map `u_L`. -/
theorem continuous_gluedStage
    (γ₁ : unitInterval → FloerStage T p q k δ R₁)
    (γ₂ : unitInterval → FloerStage T q r k δ R₂)
    (hγ₁ : @Continuous unitInterval (FloerStage T p q k δ R₁) inferInstance
      (FloerStage.standard T p q k δ R₁) γ₁)
    (hγ₂ : @Continuous unitInterval (FloerStage T q r k δ R₂) inferInstance
      (FloerStage.standard T q r k δ R₂) γ₂)
    (hm : ∀ τ, (γ₁ τ).path.matches (γ₂ τ).path)
    (L : ℝ) (hL₁ : (R₁ : ℝ) + 1 ≤ L) (hL₂ : (R₂ : ℝ) + 1 ≤ L)
    (u_L : FloerCylinderMap T p r) (hw_L : u_L.weighted k δ) :
    @Continuous unitInterval (FloerStage T p r k δ (gluedStageRadius R₁ R₂ L)) inferInstance
      (FloerStage.standard T p r k δ (gluedStageRadius R₁ R₂ L))
      (fun τ => gluedStage (γ₁ τ) (γ₂ τ) (hm τ) L hL₁ hL₂ u_L hw_L) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  let gStage : unitInterval → FloerStage T p r k δ (gluedStageRadius R₁ R₂ L) :=
    fun τ => gluedStage (γ₁ τ) (γ₂ τ) (hm τ) L hL₁ hL₂ u_L hw_L
  letI : TopologicalSpace (FloerPair T p r) :=
    TopologicalSpace.generateFrom {s | FloerBasic k δ (fun _ => Set.univ) 0 s}
  letI : TopologicalSpace (FloerStage T p r k δ (gluedStageRadius R₁ R₂ L)) :=
    FloerStage.standard T p r k δ (gluedStageRadius R₁ R₂ L)
  refine continuous_induced_rng.mpr (continuous_generateFrom_iff.mpr ?_)
  rintro S hS
  rcases hS with
    ⟨a, x, j, K, hKc, hKv, ε, hε⟩ |
    ⟨a, x, v, j, K, hKc, hKv, ε, hε⟩ |
    ⟨a, ha, x, V, ho, hc, h, n, e, ε, hε⟩ |
    ⟨a, ha, b, A, hA, N, hn, h, ε, hε⟩
  · -- Case `FloerBasic.h`
    rw [isOpen_iff_forall_mem_open]
    intro τ₀ hτ₀
    by_cases hKemp : K = ∅
    · refine ⟨Set.univ, fun _ _ y hy => False.elim (by simp [hKemp] at hy), isOpen_univ, mem_univ _⟩
    have hKnon : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKemp
    let W : Set ((ℝ × ℝ) × T.E) := Set.univ ×ˢ (extChartAt T.I x).target
    have hWo : IsOpen W := isOpen_univ.prod (isOpen_extChartAt_target x)
    have hKW : K ⊆ W := fun z hz => ⟨mem_univ _, hKv z hz⟩
    have hF0_cont : ContinuousOn (fun y =>
        ‖iteratedFDeriv ℝ j ((gStage τ₀).path.hCoord x) y -
          iteratedFDeriv ℝ j (a.hCoord x) y‖) K :=
      continuous_norm.comp_continuousOn
        (((continuousOn_iteratedFDeriv_open hWo (path_hCoord_smooth (gStage τ₀).path x) j).sub
          (continuousOn_iteratedFDeriv_open hWo (path_hCoord_smooth a x) j)).mono hKW)
    obtain ⟨y_max, hy_max, hmax⟩ := hKc.exists_isMaxOn hKnon hF0_cont
    let M : ℝ := ‖iteratedFDeriv ℝ j ((gStage τ₀).path.hCoord x) y_max -
        iteratedFDeriv ℝ j (a.hCoord x) y_max‖
    have hM_lt : M < ε := hτ₀ y_max hy_max
    let δ' : ℝ := (ε - M) / 2
    have hδ'_pos : 0 < δ' := by dsimp [δ']; linarith
    -- Split `K` into `s ≥ 0` and `s ≤ 0`
    let K_pos : Set ((ℝ × ℝ) × T.E) := K ∩ {y | 0 ≤ y.1.2}
    let K_neg : Set ((ℝ × ℝ) × T.E) := K ∩ {y | y.1.2 ≤ 0}
    have hKpos_c : IsCompact K_pos :=
      hKc.inter_right (isClosed_le continuous_const (continuous_snd.comp continuous_fst))
    have hKneg_c : IsCompact K_neg :=
      hKc.inter_right (isClosed_le (continuous_snd.comp continuous_fst) continuous_const)
    let cL : (ℝ × ℝ) × T.E := ((0, -L), 0)
    let cR : (ℝ × ℝ) × T.E := ((0, L), 0)
    have hKpos_sh_c : IsCompact ((fun y => y + cL) '' K_pos) :=
      hKpos_c.image (continuous_id.add continuous_const)
    have hKneg_sh_c : IsCompact ((fun y => y + cR) '' K_neg) :=
      hKneg_c.image (continuous_id.add continuous_const)
    have hKpos_sh_v : ∀ z ∈ (fun y => y + cL) '' K_pos, z.2 ∈ (extChartAt T.I x).target := by
      rintro _ ⟨y, hy, rfl⟩; simpa [cL] using hKv y hy.1
    have hKneg_sh_v : ∀ z ∈ (fun y => y + cR) '' K_neg, z.2 ∈ (extChartAt T.I x).target := by
      rintro _ ⟨y, hy, rfl⟩; simpa [cR] using hKv y hy.1
    let U₁ : Set unitInterval := {τ | ∀ z ∈ (fun y => y + cL) '' K_pos,
      ‖iteratedFDeriv ℝ j ((γ₁ τ).path.hCoord x) z -
        iteratedFDeriv ℝ j ((γ₁ τ₀).path.hCoord x) z‖ < δ'}
    let U₂ : Set unitInterval := {τ | ∀ z ∈ (fun y => y + cR) '' K_neg,
      ‖iteratedFDeriv ℝ j ((γ₂ τ).path.hCoord x) z -
        iteratedFDeriv ℝ j ((γ₂ τ₀).path.hCoord x) z‖ < δ'}
    have hU₁_open : IsOpen U₁ := by
      letI : TopologicalSpace (FloerPair T p q) :=
        TopologicalSpace.generateFrom {s | FloerBasic k δ (fun _ => Set.univ) 0 s}
      let S₁ : Set (FloerPair T p q) := {z | ∀ y ∈ (fun y => y + cL) '' K_pos,
        ‖iteratedFDeriv ℝ j (z.1.hCoord x) y - iteratedFDeriv ℝ j ((γ₁ τ₀).path.hCoord x) y‖ < δ'}
      have hbas : FloerBasic k δ (fun _ => Set.univ) 0 S₁ :=
        FloerBasic.h (T := T) (p := p) (q := q) (k := k) (δ := δ)
          (tubes := fun _ => Set.univ) (cut := 0) (γ₁ τ₀).path x j
          ((fun y => y + cL) '' K_pos) hKpos_sh_c hKpos_sh_v δ' hδ'_pos
      have hop_pair : IsOpen S₁ := TopologicalSpace.isOpen_generateFrom_of_mem hbas
      letI : TopologicalSpace (FloerStage T p q k δ R₁) := FloerStage.standard T p q k δ R₁
      have hop : IsOpen ((FloerStage.view (T := T) (p := p) (q := q) (k := k) (δ := δ) (R := R₁)) ⁻¹' S₁) := by
        change @IsOpen (FloerStage T p q k δ R₁) (FloerStage.standard T p q k δ R₁) _
        unfold FloerStage.standard; exact isOpen_induced hop_pair
      exact hop.preimage hγ₁
    have hU₂_open : IsOpen U₂ := by
      letI : TopologicalSpace (FloerPair T q r) :=
        TopologicalSpace.generateFrom {s | FloerBasic k δ (fun _ => Set.univ) 0 s}
      let S₂ : Set (FloerPair T q r) := {z | ∀ y ∈ (fun y => y + cR) '' K_neg,
        ‖iteratedFDeriv ℝ j (z.1.hCoord x) y - iteratedFDeriv ℝ j ((γ₂ τ₀).path.hCoord x) y‖ < δ'}
      have hbas : FloerBasic k δ (fun _ => Set.univ) 0 S₂ :=
        FloerBasic.h (T := T) (p := q) (q := r) (k := k) (δ := δ)
          (tubes := fun _ => Set.univ) (cut := 0) (γ₂ τ₀).path x j
          ((fun y => y + cR) '' K_neg) hKneg_sh_c hKneg_sh_v δ' hδ'_pos
      have hop_pair : IsOpen S₂ := TopologicalSpace.isOpen_generateFrom_of_mem hbas
      letI : TopologicalSpace (FloerStage T q r k δ R₂) := FloerStage.standard T q r k δ R₂
      have hop : IsOpen ((FloerStage.view (T := T) (p := q) (q := r) (k := k) (δ := δ) (R := R₂)) ⁻¹' S₂) := by
        change @IsOpen (FloerStage T q r k δ R₂) (FloerStage.standard T q r k δ R₂) _
        unfold FloerStage.standard; exact isOpen_induced hop_pair
      exact hop.preimage hγ₂
    have hτ₀U₁ : τ₀ ∈ U₁ := fun z _ => by simp [hδ'_pos]
    have hτ₀U₂ : τ₀ ∈ U₂ := fun z _ => by simp [hδ'_pos]
    refine ⟨U₁ ∩ U₂, ?_, hU₁_open.inter hU₂_open, ⟨hτ₀U₁, hτ₀U₂⟩⟩
    intro τ hτ y hyK
    change ‖iteratedFDeriv ℝ j ((gStage τ).path.hCoord x) y -
        iteratedFDeriv ℝ j (a.hCoord x) y‖ < ε
    have htri : ‖iteratedFDeriv ℝ j ((gStage τ).path.hCoord x) y -
          iteratedFDeriv ℝ j (a.hCoord x) y‖ ≤
        ‖iteratedFDeriv ℝ j ((gStage τ).path.hCoord x) y -
          iteratedFDeriv ℝ j ((gStage τ₀).path.hCoord x) y‖ +
        ‖iteratedFDeriv ℝ j ((gStage τ₀).path.hCoord x) y -
          iteratedFDeriv ℝ j (a.hCoord x) y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hM_le : ‖iteratedFDeriv ℝ j ((gStage τ₀).path.hCoord x) y -
        iteratedFDeriv ℝ j (a.hCoord x) y‖ ≤ M := hmax hyK
    have hdiff_lt : ‖iteratedFDeriv ℝ j ((gStage τ).path.hCoord x) y -
        iteratedFDeriv ℝ j ((gStage τ₀).path.hCoord x) y‖ < δ' := by
      rcases le_total 0 y.1.2 with hy_pos | hy_neg
      · have heq : ∀ u : unitInterval,
            iteratedFDeriv ℝ j ((gStage u).path.hCoord x) y =
              iteratedFDeriv ℝ j ((γ₁ u).path.hCoord x) (y + cL) := fun u => by
          have hev : (gStage u).path.hCoord x =ᶠ[𝓝 y] fun z => (γ₁ u).path.hCoord x (z + cL) := by
            have ho : IsOpen {z : (ℝ × ℝ) × T.E | -1 < z.1.2} :=
              isOpen_lt continuous_const (continuous_snd.comp continuous_fst)
            filter_upwards [ho.mem_nhds (by linarith : -1 < y.1.2)] with z hz
            simp only [FloerCylinderPath.hCoord, gStage, gluedStage, gluedStagePath, cL,
              Prod.fst_add, Prod.snd_add, add_zero]
            rw [gluedStageH_eq_left hL₁ hL₂ hz, sub_eq_add_neg]
          rw [iteratedFDeriv_congr_nhds' hev j, iteratedFDeriv_comp_add_right']
        rw [heq τ, heq τ₀]
        exact hτ.1 (y + cL) ⟨y, ⟨hyK, hy_pos⟩, rfl⟩
      · have heq : ∀ u : unitInterval,
            iteratedFDeriv ℝ j ((gStage u).path.hCoord x) y =
              iteratedFDeriv ℝ j ((γ₂ u).path.hCoord x) (y + cR) := fun u => by
          have hev : (gStage u).path.hCoord x =ᶠ[𝓝 y] fun z => (γ₂ u).path.hCoord x (z + cR) := by
            have ho : IsOpen {z : (ℝ × ℝ) × T.E | z.1.2 < 1} :=
              isOpen_lt (continuous_snd.comp continuous_fst) continuous_const
            filter_upwards [ho.mem_nhds (by linarith : y.1.2 < 1)] with z hz
            simp only [FloerCylinderPath.hCoord, gStage, gluedStage, gluedStagePath, cR,
              Prod.fst_add, Prod.snd_add, add_zero]
            rw [gluedStageH_eq_right hL₁ hL₂ hz]
          rw [iteratedFDeriv_congr_nhds' hev j, iteratedFDeriv_comp_add_right']
        rw [heq τ, heq τ₀]
        exact hτ.2 (y + cR) ⟨y, ⟨hyK, hy_neg⟩, rfl⟩
    dsimp only [δ'] at hdiff_lt
    linarith
  · -- Case `FloerBasic.j`
    rw [isOpen_iff_forall_mem_open]
    intro τ₀ hτ₀
    by_cases hKemp : K = ∅
    · refine ⟨Set.univ, fun _ _ y hy => False.elim (by simp [hKemp] at hy), isOpen_univ, mem_univ _⟩
    have hKnon : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKemp
    let W : Set (ℝ × T.E) := Set.univ ×ˢ (extChartAt T.I x).target
    have hWo : IsOpen W := isOpen_univ.prod (isOpen_extChartAt_target x)
    have hKW : K ⊆ W := fun z hz => ⟨mem_univ _, hKv z hz⟩
    have hF0_cont : ContinuousOn (fun y =>
        ‖iteratedFDeriv ℝ j ((gStage τ₀).path.jCoord x v) y -
          iteratedFDeriv ℝ j (a.jCoord x v) y‖) K :=
      continuous_norm.comp_continuousOn
        (((continuousOn_iteratedFDeriv_open hWo (path_jCoord_smooth (gStage τ₀).path x v) j).sub
          (continuousOn_iteratedFDeriv_open hWo (path_jCoord_smooth a x v) j)).mono hKW)
    obtain ⟨y_max, hy_max, hmax⟩ := hKc.exists_isMaxOn hKnon hF0_cont
    let M : ℝ := ‖iteratedFDeriv ℝ j ((gStage τ₀).path.jCoord x v) y_max -
        iteratedFDeriv ℝ j (a.jCoord x v) y_max‖
    have hM_lt : M < ε := hτ₀ y_max hy_max
    let δ' : ℝ := (ε - M) / 2
    have hδ'_pos : 0 < δ' := by dsimp [δ']; linarith
    let K_pos : Set (ℝ × T.E) := K ∩ {y | 0 ≤ y.1}
    let K_neg : Set (ℝ × T.E) := K ∩ {y | y.1 ≤ 0}
    have hKpos_c : IsCompact K_pos := hKc.inter_right (isClosed_le continuous_const continuous_fst)
    have hKneg_c : IsCompact K_neg := hKc.inter_right (isClosed_le continuous_fst continuous_const)
    let cL : ℝ × T.E := (-L, 0)
    let cR : ℝ × T.E := (L, 0)
    have hKpos_sh_c : IsCompact ((fun y => y + cL) '' K_pos) :=
      hKpos_c.image (continuous_id.add continuous_const)
    have hKneg_sh_c : IsCompact ((fun y => y + cR) '' K_neg) :=
      hKneg_c.image (continuous_id.add continuous_const)
    have hKpos_sh_v : ∀ z ∈ (fun y => y + cL) '' K_pos, z.2 ∈ (extChartAt T.I x).target := by
      rintro _ ⟨y, hy, rfl⟩; simpa [cL] using hKv y hy.1
    have hKneg_sh_v : ∀ z ∈ (fun y => y + cR) '' K_neg, z.2 ∈ (extChartAt T.I x).target := by
      rintro _ ⟨y, hy, rfl⟩; simpa [cR] using hKv y hy.1
    let U₁ : Set unitInterval := {τ | ∀ z ∈ (fun y => y + cL) '' K_pos,
      ‖iteratedFDeriv ℝ j ((γ₁ τ).path.jCoord x v) z -
        iteratedFDeriv ℝ j ((γ₁ τ₀).path.jCoord x v) z‖ < δ'}
    let U₂ : Set unitInterval := {τ | ∀ z ∈ (fun y => y + cR) '' K_neg,
      ‖iteratedFDeriv ℝ j ((γ₂ τ).path.jCoord x v) z -
        iteratedFDeriv ℝ j ((γ₂ τ₀).path.jCoord x v) z‖ < δ'}
    have hU₁_open : IsOpen U₁ := by
      letI : TopologicalSpace (FloerPair T p q) :=
        TopologicalSpace.generateFrom {s | FloerBasic k δ (fun _ => Set.univ) 0 s}
      let S₁ : Set (FloerPair T p q) := {z | ∀ y ∈ (fun y => y + cL) '' K_pos,
        ‖iteratedFDeriv ℝ j (z.1.jCoord x v) y - iteratedFDeriv ℝ j ((γ₁ τ₀).path.jCoord x v) y‖ < δ'}
      have hbas : FloerBasic k δ (fun _ => Set.univ) 0 S₁ :=
        FloerBasic.j (T := T) (p := p) (q := q) (k := k) (δ := δ)
          (tubes := fun _ => Set.univ) (cut := 0) (γ₁ τ₀).path x v j
          ((fun y => y + cL) '' K_pos) hKpos_sh_c hKpos_sh_v δ' hδ'_pos
      have hop_pair : IsOpen S₁ := TopologicalSpace.isOpen_generateFrom_of_mem hbas
      letI : TopologicalSpace (FloerStage T p q k δ R₁) := FloerStage.standard T p q k δ R₁
      have hop : IsOpen ((FloerStage.view (T := T) (p := p) (q := q) (k := k) (δ := δ) (R := R₁)) ⁻¹' S₁) := by
        change @IsOpen (FloerStage T p q k δ R₁) (FloerStage.standard T p q k δ R₁) _
        unfold FloerStage.standard; exact isOpen_induced hop_pair
      exact hop.preimage hγ₁
    have hU₂_open : IsOpen U₂ := by
      letI : TopologicalSpace (FloerPair T q r) :=
        TopologicalSpace.generateFrom {s | FloerBasic k δ (fun _ => Set.univ) 0 s}
      let S₂ : Set (FloerPair T q r) := {z | ∀ y ∈ (fun y => y + cR) '' K_neg,
        ‖iteratedFDeriv ℝ j (z.1.jCoord x v) y - iteratedFDeriv ℝ j ((γ₂ τ₀).path.jCoord x v) y‖ < δ'}
      have hbas : FloerBasic k δ (fun _ => Set.univ) 0 S₂ :=
        FloerBasic.j (T := T) (p := q) (q := r) (k := k) (δ := δ)
          (tubes := fun _ => Set.univ) (cut := 0) (γ₂ τ₀).path x v j
          ((fun y => y + cR) '' K_neg) hKneg_sh_c hKneg_sh_v δ' hδ'_pos
      have hop_pair : IsOpen S₂ := TopologicalSpace.isOpen_generateFrom_of_mem hbas
      letI : TopologicalSpace (FloerStage T q r k δ R₂) := FloerStage.standard T q r k δ R₂
      have hop : IsOpen ((FloerStage.view (T := T) (p := q) (q := r) (k := k) (δ := δ) (R := R₂)) ⁻¹' S₂) := by
        change @IsOpen (FloerStage T q r k δ R₂) (FloerStage.standard T q r k δ R₂) _
        unfold FloerStage.standard; exact isOpen_induced hop_pair
      exact hop.preimage hγ₂
    have hτ₀U₁ : τ₀ ∈ U₁ := fun z _ => by simp [hδ'_pos]
    have hτ₀U₂ : τ₀ ∈ U₂ := fun z _ => by simp [hδ'_pos]
    refine ⟨U₁ ∩ U₂, ?_, hU₁_open.inter hU₂_open, ⟨hτ₀U₁, hτ₀U₂⟩⟩
    intro τ hτ y hyK
    change ‖iteratedFDeriv ℝ j ((gStage τ).path.jCoord x v) y -
        iteratedFDeriv ℝ j (a.jCoord x v) y‖ < ε
    have htri : ‖iteratedFDeriv ℝ j ((gStage τ).path.jCoord x v) y -
          iteratedFDeriv ℝ j (a.jCoord x v) y‖ ≤
        ‖iteratedFDeriv ℝ j ((gStage τ).path.jCoord x v) y -
          iteratedFDeriv ℝ j ((gStage τ₀).path.jCoord x v) y‖ +
        ‖iteratedFDeriv ℝ j ((gStage τ₀).path.jCoord x v) y -
          iteratedFDeriv ℝ j (a.jCoord x v) y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hM_le : ‖iteratedFDeriv ℝ j ((gStage τ₀).path.jCoord x v) y -
        iteratedFDeriv ℝ j (a.jCoord x v) y‖ ≤ M := hmax hyK
    have hdiff_lt : ‖iteratedFDeriv ℝ j ((gStage τ).path.jCoord x v) y -
        iteratedFDeriv ℝ j ((gStage τ₀).path.jCoord x v) y‖ < δ' := by
      rcases le_total 0 y.1 with hy_pos | hy_neg
      · have heq : ∀ u : unitInterval,
            iteratedFDeriv ℝ j ((gStage u).path.jCoord x v) y =
              iteratedFDeriv ℝ j ((γ₁ u).path.jCoord x v) (y + cL) := fun u => by
          have hev : (gStage u).path.jCoord x v =ᶠ[𝓝 y] fun z => (γ₁ u).path.jCoord x v (z + cL) := by
            have ho : IsOpen {z : ℝ × T.E | -1 < z.1} := isOpen_lt continuous_const continuous_fst
            filter_upwards [ho.mem_nhds (by linarith : -1 < y.1)] with z hz
            have hz_eq : z + cL = (z.1 - L, z.2) :=
              Prod.ext (by change z.1 + (-L) = z.1 - L; ring) (by change z.2 + 0 = z.2; exact add_zero z.2)
            rw [hz_eq]
            simp only [FloerCylinderPath.jCoord, gStage, gluedStage, gluedStagePath]
            rw [gluedStageJ_eq_left (hm u) hL₁ hL₂ hz]
          rw [iteratedFDeriv_congr_nhds' hev j, iteratedFDeriv_comp_add_right']
        rw [heq τ, heq τ₀]
        exact hτ.1 (y + cL) ⟨y, ⟨hyK, hy_pos⟩, rfl⟩
      · have heq : ∀ u : unitInterval,
            iteratedFDeriv ℝ j ((gStage u).path.jCoord x v) y =
              iteratedFDeriv ℝ j ((γ₂ u).path.jCoord x v) (y + cR) := fun u => by
          have hev : (gStage u).path.jCoord x v =ᶠ[𝓝 y] fun z => (γ₂ u).path.jCoord x v (z + cR) := by
            have ho : IsOpen {z : ℝ × T.E | z.1 < 1} := isOpen_lt continuous_fst continuous_const
            filter_upwards [ho.mem_nhds (by linarith : y.1 < 1)] with z hz
            have hz_eq : z + cR = (z.1 + L, z.2) :=
              Prod.ext (by change z.1 + L = z.1 + L; rfl) (by change z.2 + 0 = z.2; exact add_zero z.2)
            rw [hz_eq]
            simp only [FloerCylinderPath.jCoord, gStage, gluedStage, gluedStagePath]
            rw [gluedStageJ_eq_right (hm u) hL₁ hL₂ hz]
          rw [iteratedFDeriv_congr_nhds' hev j, iteratedFDeriv_comp_add_right']
        rw [heq τ, heq τ₀]
        exact hτ.2 (y + cR) ⟨y, ⟨hyK, hy_neg⟩, rfl⟩
    dsimp only [δ'] at hdiff_lt
    linarith
  · -- Case `FloerBasic.core`: constant map `u_L`
    by_cases hcond : u_L.inPatch x V ∧
        ∀ i, chartSobolevENorm V k 2 (fun y => u_L.coord x e y i - a.coord x e y i) < ENNReal.ofReal ε
    · convert isOpen_univ; ext τ; simp [gStage, gluedStage, FloerStage.view, hcond]
    · convert isOpen_empty; ext τ; simp [gStage, gluedStage, FloerStage.view, hcond]
  · -- Case `FloerBasic.tail`: constant map `u_L`
    by_cases hcond : u_L.inTube b A N ∧
        FloerTailBound k δ N (fun y => u_L.logAt b A y - a.logAt b A y) (ENNReal.ofReal (ε ^ 2))
    · convert isOpen_univ; ext τ; simp [gStage, gluedStage, FloerStage.view, hcond]
    · convert isOpen_empty; ext τ; simp [gStage, gluedStage, FloerStage.view, hcond]

end GluedStageCont

section FixedMapTransport

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}

/-- Build a `Conjugation` structure for any linear-topological equivalence conjugation of a Fredholm
operator. -/
def mkConjugation' {W₁ Y₁ W Y : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : W₁ →L[ℝ] Y₁) (hD : fredholmCondition D) (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y) :
    Conjugation D e f :=
  let kerEquiv : operatorKernel D ≃ₗ[ℝ] operatorKernel (conjugated D e f) :=
    { toFun := fun a => ⟨e a.1, by
        have ha : D a.1 = 0 := a.2
        change f (D (e.symm (e a.1))) = 0
        rw [e.symm_apply_apply, ha, map_zero]⟩
      invFun := fun b => ⟨e.symm b.1, by
        have hb : f (D (e.symm b.1)) = 0 := b.2
        exact f.injective (hb.trans (map_zero f).symm)⟩
      left_inv := fun a => Subtype.ext (e.symm_apply_apply a.1)
      right_inv := fun b => Subtype.ext (e.apply_symm_apply b.1)
      map_add' := fun a b => Subtype.ext (map_add e a.1 b.1)
      map_smul' := fun c a => Subtype.ext (_root_.map_smul e c a.1) }
  let cokerEquiv : operatorCokernel D ≃ₗ[ℝ] operatorCokernel (conjugated D e f) :=
    Submodule.Quotient.equiv (LinearMap.range D.toLinearMap)
      (LinearMap.range (conjugated D e f).toLinearMap) f.toLinearEquiv (by
        ext y
        simp only [Submodule.mem_map, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
          ContinuousLinearEquiv.coe_toLinearEquiv]
        constructor
        · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
          refine ⟨e w, ?_⟩
          change f (D (e.symm (e w))) = f (D w)
          rw [e.symm_apply_apply]
        · rintro ⟨w, rfl⟩
          exact ⟨D (e.symm w), ⟨e.symm w, rfl⟩, rfl⟩)
  { ker := kerEquiv
    ker_apply := fun _ => rfl
    coker := cokerEquiv
    coker_apply := fun _ => rfl
    fredholm := by
      have hclosed : IsClosed (LinearMap.range (conjugated D e f).toLinearMap : Set Y) := by
        have hrange : (LinearMap.range (conjugated D e f).toLinearMap : Set Y) =
            f '' (LinearMap.range D.toLinearMap : Set Y₁) := by
          ext y
          simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe, Set.mem_image]
          constructor
          · rintro ⟨w, rfl⟩; exact ⟨D (e.symm w), ⟨e.symm w, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
            refine ⟨e w, ?_⟩
            change f (D (e.symm (e w))) = f (D w)
            rw [e.symm_apply_apply]
        rw [hrange]
        exact f.toHomeomorph.isClosed_image.mpr hD.1
      letI : FiniteDimensional ℝ (operatorKernel D) := hD.2.1
      letI : FiniteDimensional ℝ (operatorCokernel D) := hD.2.2
      exact ⟨hclosed, LinearEquiv.finiteDimensional kerEquiv, LinearEquiv.finiteDimensional cokerEquiv⟩ }

private theorem data_eq_of_stage_eq {R₁ R₂ : ℕ}
    {s₁ : FloerStage T p q k δ R₁} {s₂ : FloerStage T p q k δ R₂}
    (hp : s₁.path = s₂.path) (hm : s₁.map = s₂.map) :
    s₁.includeData.1 = s₂.includeData.1 := by
  cases s₁; cases s₂; dsimp only at hp hm; subst hp; subst hm; rfl

/-- Construct a `FloerTransport` and accompanying operator data along a continuous fixed-map
`FloerStage` curve `γ` lying inside a single `FloerGeometricTrivialization` `g` centered at `γ 0`. -/
theorem exists_fixedMapTransport
    (γ : unitInterval → FloerStage T p q k δ R)
    (hγ : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) γ)
    (hmap : ∀ τ, (γ τ).map = (γ 0).map)
    {U : Set (FloerParameterFiber T p q k δ)}
    (hUo : @IsOpen _ (FloerOperatorTopology T p q k δ) U)
    (hmem : ∀ τ, (γ τ).includeData ∈ U)
    (g : FloerGeometricTrivialization (γ 0).includeData U)
    (m₀ m₁ : FloerModelledDatum T p q k δ)
    (hp₀ : m₀.stage.path = (γ 0).path) (hm₀ : m₀.stage.map = (γ 0).map)
    (hp₁ : m₁.stage.path = (γ 1).path) (hm₁ : m₁.stage.map = (γ 1).map) :
    ∃ (t : FloerTransport m₀ m₁)
      (eW : g.W ≃L[ℝ] t.W) (eY : g.Y ≃L[ℝ] t.Y)
      (D : ∀ x : U, g.toTrivialization.Ws x →L[ℝ] g.toTrivialization.Ys x),
      (∀ x : U, IsFloerLinearizationOn
        (g.toTrivialization.srcModel x) (g.toTrivialization.tgtModel x) (D x)) ∧
      (∀ w ξ, m₀.src.rel w ξ → g.toTrivialization.srcRef.rel (eW.symm (t.entry w)) ξ) ∧
      (∀ w η, m₀.tgt.rel w η → g.toTrivialization.tgtRef.rel (eY.symm (t.exit w)) η) ∧
      (∀ w ξ, m₁.src.rel w ξ →
        (g.toTrivialization.srcModel ⟨(γ 1).includeData, hmem 1⟩).rel
          (g.toTrivialization.srcIso ⟨(γ 1).includeData, hmem 1⟩ (eW.symm (t.entry' w))) ξ) ∧
      (∀ w η, m₁.tgt.rel w η →
        (g.toTrivialization.tgtModel ⟨(γ 1).includeData, hmem 1⟩).rel
          (g.toTrivialization.tgtIso ⟨(γ 1).includeData, hmem 1⟩ (eY.symm (t.exit' w))) η) ∧
      (∀ τ : unitInterval,
        (t.path τ).1 = eY.toContinuousLinearMap.comp
          ((g.toTrivialization.pull D ⟨(γ τ).includeData, hmem τ⟩).comp
            eW.symm.toContinuousLinearMap)) := by
  letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
  letI : TopologicalSpace (FloerStage T p q k δ R) := FloerStage.standard T p q k δ R
  have hβ_cont : Continuous (fun τ : unitInterval => (⟨(γ τ).includeData, hmem τ⟩ : U)) :=
    Continuous.subtype_mk ((FloerStage.continuous_includeData (T := T) (p := p) (q := q)
      (k := k) (δ := δ) (R := R)).comp hγ) hmem
  -- Linearizations on every fiber of `g`
  have hD_ex : ∀ x : U, ∃ D : g.toTrivialization.Ws x →L[ℝ] g.toTrivialization.Ys x,
      IsFloerLinearizationOn (g.toTrivialization.srcModel x) (g.toTrivialization.tgtModel x) D ∧
      fredholmCondition D := fun x => by
    obtain ⟨_, _, D, hmod, hfred⟩ := FloerDerivative.onModels x.1.1
      (g.toTrivialization.Ws x) (g.toTrivialization.Ys x)
      (g.toTrivialization.srcModel x) (g.toTrivialization.tgtModel x)
    exact ⟨D, hmod, hfred⟩
  let D : ∀ x : U, g.toTrivialization.Ws x →L[ℝ] g.toTrivialization.Ys x :=
    fun x => Classical.choose (hD_ex x)
  have hD_mod : ∀ x : U, IsFloerLinearizationOn
      (g.toTrivialization.srcModel x) (g.toTrivialization.tgtModel x) (D x) :=
    fun x => (Classical.choose_spec (hD_ex x)).1
  have hD_fred : ∀ x : U, fredholmCondition (D x) :=
    fun x => (Classical.choose_spec (hD_ex x)).2
  have hpull_cont : Continuous (fun x : U => g.toTrivialization.pull D x) :=
    Operator.proved T p q k δ (γ 0).includeData U hUo (hmem 0) g D hD_mod
  have hpath_cont : Continuous (fun τ : unitInterval =>
      g.toTrivialization.pull D ⟨(γ τ).includeData, hmem τ⟩) := hpull_cont.comp hβ_cont
  -- Endpoint model comparisons
  have hd0 : m₀.stage.includeData.1 = (γ 0).includeData.1 := data_eq_of_stage_eq hp₀ hm₀
  have hd1 : m₁.stage.includeData.1 = (γ 1).includeData.1 := data_eq_of_stage_eq hp₁ hm₁
  let m₀_src' : FloerSourceModel (γ 0).includeData.1 m₀.W := hd0 ▸ m₀.src
  let m₀_tgt' : FloerTargetModel (γ 0).includeData.1 m₀.Y := hd0 ▸ m₀.tgt
  let m₁_src' : FloerSourceModel (γ 1).includeData.1 m₁.W := hd1 ▸ m₁.src
  let m₁_tgt' : FloerTargetModel (γ 1).includeData.1 m₁.Y := hd1 ▸ m₁.tgt
  have hm₀_mod' : IsFloerLinearizationOn m₀_src' m₀_tgt' m₀.op := by
    have hgen : ∀ (d : FloerOperatorDatum) (hd : m₀.stage.includeData.1 = d),
        IsFloerLinearizationOn (hd ▸ m₀.src) (hd ▸ m₀.tgt) m₀.op := by rintro _ rfl; exact m₀.models
    exact hgen _ hd0
  have hm₁_mod' : IsFloerLinearizationOn m₁_src' m₁_tgt' m₁.op := by
    have hgen : ∀ (d : FloerOperatorDatum) (hd : m₁.stage.includeData.1 = d),
        IsFloerLinearizationOn (hd ▸ m₁.src) (hd ▸ m₁.tgt) m₁.op := by rintro _ rfl; exact m₁.models
    exact hgen _ hd1
  let x0 : U := ⟨(γ 0).includeData, hmem 0⟩
  let x1 : U := ⟨(γ 1).includeData, hmem 1⟩
  obtain ⟨eW0, heW0, _⟩ := FloerModels.proved.2.2.1 (γ 0).includeData.1 m₀.W
    (g.toTrivialization.Ws x0) m₀_src' (g.toTrivialization.srcModel x0)
  obtain ⟨eY0, heY0, _⟩ := FloerModels.proved.2.2.2 (γ 0).includeData.1 m₀.Y
    (g.toTrivialization.Ys x0) m₀_tgt' (g.toTrivialization.tgtModel x0)
  obtain ⟨eW1, heW1, _⟩ := FloerModels.proved.2.2.1 (γ 1).includeData.1 m₁.W
    (g.toTrivialization.Ws x1) m₁_src' (g.toTrivialization.srcModel x1)
  obtain ⟨eY1, heY1, _⟩ := FloerModels.proved.2.2.2 (γ 1).includeData.1 m₁.Y
    (g.toTrivialization.Ys x1) m₁_tgt' (g.toTrivialization.tgtModel x1)
  let entry : m₀.W ≃L[ℝ] g.W := eW0.trans (g.toTrivialization.srcIso x0).symm
  let exit : m₀.Y ≃L[ℝ] g.Y := eY0.trans (g.toTrivialization.tgtIso x0).symm
  let entry' : m₁.W ≃L[ℝ] g.W := eW1.trans (g.toTrivialization.srcIso x1).symm
  let exit' : m₁.Y ≃L[ℝ] g.Y := eY1.trans (g.toTrivialization.tgtIso x1).symm
  have hcomm0 : conjugated m₀.op entry exit = g.toTrivialization.pull D x0 := by
    have hc := hm₀_mod'.commutes (hD_mod x0) heW0 heY0
    ext w
    change (g.toTrivialization.tgtIso x0).symm (eY0 (m₀.op (eW0.symm (g.toTrivialization.srcIso x0 w)))) =
      (g.toTrivialization.tgtIso x0).symm (D x0 (g.toTrivialization.srcIso x0 w))
    congr 1; rw [hc, eW0.apply_symm_apply]
  have hcomm1 : conjugated m₁.op entry' exit' = g.toTrivialization.pull D x1 := by
    have hc := hm₁_mod'.commutes (hD_mod x1) heW1 heY1
    ext w
    change (g.toTrivialization.tgtIso x1).symm (eY1 (m₁.op (eW1.symm (g.toTrivialization.srcIso x1 w)))) =
      (g.toTrivialization.tgtIso x1).symm (D x1 (g.toTrivialization.srcIso x1 w))
    congr 1; rw [hc, eW1.apply_symm_apply]
  let conj0 : Conjugation m₀.op entry exit := mkConjugation' m₀.op m₀.fredholm entry exit
  let conj1 : Conjugation m₁.op entry' exit' := mkConjugation' m₁.op m₁.fredholm entry' exit'
  have hpull_fred : ∀ τ : unitInterval,
      fredholmCondition (g.toTrivialization.pull D ⟨(γ τ).includeData, hmem τ⟩) := fun τ => by
    let xτ : U := ⟨(γ τ).includeData, hmem τ⟩
    have hc := (mkConjugation' (D xτ) (hD_fred xτ) (g.toTrivialization.srcIso xτ).symm
      (g.toTrivialization.tgtIso xτ).symm).fredholm
    have heq : conjugated (D xτ) (g.toTrivialization.srcIso xτ).symm
        (g.toTrivialization.tgtIso xτ).symm = g.toTrivialization.pull D xτ := by
      ext w; rfl
    rwa [heq] at hc
  let pathOp : Path (⟨conjugated m₀.op entry exit, conj0.fredholm⟩ : Locus g.W g.Y)
      (⟨conjugated m₁.op entry' exit', conj1.fredholm⟩ : Locus g.W g.Y) :=
    { toFun := fun τ => ⟨g.toTrivialization.pull D ⟨(γ τ).includeData, hmem τ⟩, hpull_fred τ⟩
      continuous_toFun := hpath_cont.subtype_mk hpull_fred
      source' := Subtype.ext hcomm0.symm
      target' := Subtype.ext hcomm1.symm }
  -- Fibre transports at `x0` are the identity
  have hσs0 : ∀ y, g.toTrivialization.srcTransport x0 y = ContinuousLinearEquiv.refl ℝ T.E :=
    fun y => srcTransport_eq_refl_of_same_map g (hmem 0) rfl y
  have hσt0 : ∀ y, g.toTrivialization.tgtTransport x0 y = ContinuousLinearEquiv.refl ℝ T.E := by
    intro y; ext v
    rw [tgtTransport_apply_of_same_map g (hmem 0) rfl y v]
    unfold halfComplexDiff
    let v' : T.E := v
    let J0 : T.E →L[ℝ] T.E := ((γ 0).path.J (y 1)).endo ((γ 0).map.outward true y)
    have hsq : J0 (J0 v') = -v' := ((γ 0).path.J (y 1)).sq ((γ 0).map.outward true y) v'
    change (1 / 2 : ℝ) • (v' - J0 (J0 v')) = v'
    rw [hsq, sub_neg_eq_add, smul_add, ← add_smul]
    norm_num
  -- Continuity of `srcTransport` (constant `refl`) and `tgtTransport` (`halfComplexDiff`)
  let σs : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E) :=
    fun τ y => g.toTrivialization.srcTransport ⟨(γ τ).includeData, hmem τ⟩ y
  let σt : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E) :=
    fun τ y => g.toTrivialization.tgtTransport ⟨(γ τ).includeData, hmem τ⟩ y
  have hσs_id : ∀ τ y, σs τ y = ContinuousLinearEquiv.refl ℝ T.E :=
    fun τ y => srcTransport_eq_refl_of_same_map g (hmem τ) (hmap τ) y
  have hcont_src : FloerFibreContinuous (fun τ => (γ τ).map) σs := by
    intro a₁ a₂
    haveI := T.σ.manifold; haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
    have hmap_cont : Continuous (fun z : unitInterval × PlaneCoord => floerPoint (γ 0).map z.2) :=
      ((γ 0).map.u.continuous.comp
        ((QuotientAddGroup.continuous_mk.comp (EuclideanSpace.proj (0 : Fin 2)).continuous).prod_mk
          (EuclideanSpace.proj (1 : Fin 2)).continuous)).comp continuous_snd
    -- `floerFibreCoord a₁ a₂ u₀ u₀ id` is continuous on the chart overlap
    have htr : ContinuousOn (fun z : unitInterval × PlaneCoord =>
        floerFibreCoord a₁ a₂ (floerPoint (γ 0).map z.2) (floerPoint (γ 0).map z.2)
          (ContinuousLinearMap.id ℝ T.E))
        {z | floerPoint (γ 0).map z.2 ∈ (extChartAt T.I a₁).source ∧
             floerPoint (γ 0).map z.2 ∈ (extChartAt T.I a₂).source} := by
      have hch := g.transport.smooth_in_charts
      rw [continuousOn_iff_continuous_restrict]
      refine continuous_iff_continuousAt.mpr fun ⟨⟨τ₀, y₀⟩, hy₀⟩ => ?_
      have hu0 : floerPoint (γ 0).map y₀ ∈ (extChartAt T.I a₁).source := hy₀.1
      have hu1 : floerPoint (γ 0).map y₀ ∈ (extChartAt T.I a₂).source := hy₀.2
      obtain ⟨V₁, V₂, hV₁, hV₂, h1V, h2V, hsm⟩ := hch _ _ (g.transport.diag_mem _) a₁ a₂ hu0 hu1
      have hm_at : ContinuousAt (fun z : unitInterval × PlaneCoord => floerPoint (γ 0).map z.2) (τ₀, y₀) :=
        hmap_cont.continuousAt
      have hc1 : ContinuousAt (fun z : unitInterval × PlaneCoord =>
          extChartAt T.I a₁ (floerPoint (γ 0).map z.2)) (τ₀, y₀) :=
        ContinuousAt.comp (g := extChartAt T.I a₁)
          (f := fun z : unitInterval × PlaneCoord => floerPoint (γ 0).map z.2)
          (continuousAt_extChartAt' (I := T.I) hu0) hm_at
      have hc2 : ContinuousAt (fun z : unitInterval × PlaneCoord =>
          extChartAt T.I a₂ (floerPoint (γ 0).map z.2)) (τ₀, y₀) :=
        ContinuousAt.comp (g := extChartAt T.I a₂)
          (f := fun z : unitInterval × PlaneCoord => floerPoint (γ 0).map z.2)
          (continuousAt_extChartAt' (I := T.I) hu1) hm_at
      have harg_cont : ContinuousAt (fun z : unitInterval × PlaneCoord =>
          (extChartAt T.I a₁ (floerPoint (γ 0).map z.2),
           extChartAt T.I a₂ (floerPoint (γ 0).map z.2))) (τ₀, y₀) :=
        hc1.prod hc2
      have hcomp := (hsm.continuousOn.continuousAt ((hV₁.prod hV₂).mem_nhds ⟨h1V, h2V⟩)).comp harg_cont
      refine (ContinuousAt.comp (f := Subtype.val) hcomp
        (continuous_subtype_val.continuousAt (x := ⟨(τ₀, y₀), hy₀⟩))).congr ?_
      filter_upwards with ⟨⟨τ, y⟩, hy⟩
      dsimp only [Function.comp_apply, floerFibreCoord, FloerTarget.toCoords, FloerTarget.fromCoords]
      rw [(extChartAt T.I a₁).left_inv hy.1, (extChartAt T.I a₂).left_inv hy.2, g.transport.map_diag]
      rfl
    refine (htr.mono (fun z hz => by
      simp only [Set.mem_setOf_eq, hmap z.1] at hz ⊢; exact hz)).congr (fun z _ => by
      dsimp only [floerFibreCoord]
      rw [hmap z.1, hσs_id z.1 z.2]
      rfl)
  have hcont_tgt : FloerFibreContinuous (fun τ => (γ τ).map) σt := by
    intro a₁ a₂
    haveI := T.σ.manifold; haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
    haveI : FiniteDimensional ℝ T.E := T.σ.finite
    have hmap_cont : Continuous (fun z : unitInterval × PlaneCoord => floerPoint (γ 0).map z.2) :=
      ((γ 0).map.u.continuous.comp
        ((QuotientAddGroup.continuous_mk.comp (EuclideanSpace.proj (0 : Fin 2)).continuous).prod_mk
          (EuclideanSpace.proj (1 : Fin 2)).continuous)).comp continuous_snd
    rw [continuousOn_iff_continuous_restrict]
    refine continuous_iff_continuousAt.mpr fun ⟨⟨τ₀, y₀⟩, hy₀⟩ => ?_
    have hu0 : floerPoint (γ 0).map y₀ ∈ (extChartAt T.I a₁).source := hy₀.1
    have hu1 : floerPoint (γ 0).map y₀ ∈ (extChartAt T.I a₂).source := by
      have h2 := hy₀.2; dsimp only at h2; rwa [hmap τ₀] at h2
    have hm_at : ContinuousAt (fun z : unitInterval × PlaneCoord => floerPoint (γ 0).map z.2) (τ₀, y₀) :=
      hmap_cont.continuousAt
    have hc1_at : ContinuousAt (fun z : unitInterval × PlaneCoord =>
        extChartAt T.I a₁ (floerPoint (γ 0).map z.2)) (τ₀, y₀) :=
      ContinuousAt.comp (g := extChartAt T.I a₁)
        (f := fun z : unitInterval × PlaneCoord => floerPoint (γ 0).map z.2)
        (continuousAt_extChartAt' (I := T.I) hu0) hm_at
    have hc2_at : ContinuousAt (fun z : unitInterval × PlaneCoord =>
        extChartAt T.I a₂ (floerPoint (γ 0).map z.2)) (τ₀, y₀) :=
      ContinuousAt.comp (g := extChartAt T.I a₂)
        (f := fun z : unitInterval × PlaneCoord => floerPoint (γ 0).map z.2)
        (continuousAt_extChartAt' (I := T.I) hu1) hm_at
    -- Rewrite in chart `a₂`: `floerFibreCoord = (1/2) • (T_{a₁→a₂} - J_τ^{a₂} ∘ J_0^{a₂} ∘ T_{a₁→a₂})`
    have hT_cont : ContinuousAt (fun z : unitInterval × PlaneCoord =>
        floerFibreCoord a₁ a₂ (floerPoint (γ 0).map z.2) (floerPoint (γ 0).map z.2)
          (ContinuousLinearMap.id ℝ T.E)) (τ₀, y₀) := by
      obtain ⟨V₁, V₂, hV₁, hV₂, h1V, h2V, hsm⟩ :=
        g.transport.smooth_in_charts _ _ (g.transport.diag_mem _) a₁ a₂ hu0 hu1
      have harg : ContinuousAt (fun z : unitInterval × PlaneCoord =>
          (extChartAt T.I a₁ (floerPoint (γ 0).map z.2),
           extChartAt T.I a₂ (floerPoint (γ 0).map z.2))) (τ₀, y₀) :=
        hc1_at.prod hc2_at
      have hc := (hsm.continuousOn.continuousAt ((hV₁.prod hV₂).mem_nhds ⟨h1V, h2V⟩)).comp harg
      refine hc.congr ?_
      have ho : IsOpen {z : unitInterval × PlaneCoord |
          floerPoint (γ 0).map z.2 ∈ (extChartAt T.I a₁).source ∧
          floerPoint (γ 0).map z.2 ∈ (extChartAt T.I a₂).source} :=
        ((isOpen_extChartAt_source (I := T.I) a₁).preimage hmap_cont).inter
          ((isOpen_extChartAt_source (I := T.I) a₂).preimage hmap_cont)
      filter_upwards [ho.mem_nhds ⟨hu0, hu1⟩] with z hz
      dsimp only [Function.comp_apply, floerFibreCoord, FloerTarget.toCoords, FloerTarget.fromCoords]
      rw [(extChartAt T.I a₁).left_inv hz.1, (extChartAt T.I a₂).left_inv hz.2, g.transport.map_diag]
    -- Joint continuity of `(τ, y) ↦ cJ (γ τ).path a₂ (y 1) (extChartAt a₂ (u₀ y))` at `(τ₀, y₀)`
    let J_fn : Bool → unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) := fun u_fix z =>
      (γ (if u_fix then z.1 else 0)).includeData.1.raw.complexAt (z.2 1) a₂
        (extChartAt T.I a₂ (floerPoint (γ 0).map z.2))
    have hJ_cont : ∀ (u_fix : Bool), ContinuousAt (J_fn u_fix) (τ₀, y₀) := by
      intro u_fix
      haveI : T2Space T.E := metric_t2_gf T.E
      haveI : T2Space (Fin (Module.finrank ℝ T.E) → T.E) := metric_t2_gf _
      let b : Basis (Fin (Module.finrank ℝ T.E)) ℝ T.E := Module.finBasis ℝ T.E
      -- Continuity of a linear map into `T.E →L[ℝ] T.E` reduces to each basis vector `b i`
      have hcoord_cont : ∀ i, ContinuousAt (fun z : unitInterval × PlaneCoord =>
          (γ (if u_fix then z.1 else 0)).path.jCoord a₂ (b i)
            (z.2 1, extChartAt T.I a₂ (floerPoint (γ 0).map z.2))) (τ₀, y₀) := by
        intro i
        have harg : ContinuousAt (fun z : unitInterval × PlaneCoord =>
            (z.2 1, extChartAt T.I a₂ (floerPoint (γ 0).map z.2))) (τ₀, y₀) :=
          ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_snd).continuousAt.prod hc2_at
        cases u_fix
        · -- Fixed `τ = 0`: smooth `jCoord` composed with continuous `(y 1, extChartAt a₂ (u₀ y))`
          have hs := path_jCoord_smooth (γ 0).path a₂ (b i)
          exact (hs.continuousOn.continuousAt
            ((isOpen_univ.prod (isOpen_extChartAt_target a₂)).mem_nhds
              ⟨mem_univ _, (extChartAt T.I a₂).map_source hu1⟩)).comp harg
        · -- Varying `τ`: triangle inequality via `FloerBasic.j` (`j = 0`) on a compact box
          rw [Metric.continuousAt_iff]
          intro ε hε
          have hc0 := ((path_jCoord_smooth (γ τ₀).path a₂ (b i)).continuousOn.continuousAt
            ((isOpen_univ.prod (isOpen_extChartAt_target a₂)).mem_nhds
              ⟨mem_univ _, (extChartAt T.I a₂).map_source hu1⟩)).comp harg
          obtain ⟨r_tgt, hr_tgt, hr_sub⟩ := Metric.isOpen_iff.mp
            (isOpen_extChartAt_target (I := T.I) a₂) _ ((extChartAt T.I a₂).map_source hu1)
          let K_E : Set T.E := Metric.closedBall (extChartAt T.I a₂ (floerPoint (γ 0).map y₀)) (r_tgt / 2)
          let K_sE : Set (ℝ × T.E) := Set.Icc (y₀ 1 - 1) (y₀ 1 + 1) ×ˢ K_E
          have hKsE_c : IsCompact K_sE := isCompact_Icc.prod (isCompact_closedBall _ _)
          have hKsE_v : ∀ p ∈ K_sE, p.2 ∈ (extChartAt T.I a₂).target := fun p hp =>
            hr_sub (Metric.closedBall_subset_ball (by linarith) hp.2)
          have hop_τ : IsOpen {τ : unitInterval | ∀ p ∈ K_sE,
              ‖iteratedFDeriv ℝ 0 ((γ τ).path.jCoord a₂ (b i)) p -
                iteratedFDeriv ℝ 0 ((γ τ₀).path.jCoord a₂ (b i)) p‖ < ε / 2} := by
            letI : TopologicalSpace (FloerPair T p q) :=
              TopologicalSpace.generateFrom {s | FloerBasic k δ (fun _ => Set.univ) 0 s}
            let S_j : Set (FloerPair T p q) := {z | ∀ p ∈ K_sE,
              ‖iteratedFDeriv ℝ 0 (z.1.jCoord a₂ (b i)) p -
                iteratedFDeriv ℝ 0 ((γ τ₀).path.jCoord a₂ (b i)) p‖ < ε / 2}
            have hbas : FloerBasic k δ (fun _ => Set.univ) 0 S_j :=
              FloerBasic.j (T := T) (p := p) (q := q) (k := k) (δ := δ)
                (tubes := fun _ => Set.univ) (cut := 0) (γ τ₀).path a₂ (b i) 0 K_sE hKsE_c hKsE_v
                (ε / 2) (by linarith)
            have hop_pair : IsOpen S_j := TopologicalSpace.isOpen_generateFrom_of_mem hbas
            letI : TopologicalSpace (FloerStage T p q k δ R) := FloerStage.standard T p q k δ R
            have hop : IsOpen ((FloerStage.view (T := T) (p := p) (q := q) (k := k) (δ := δ) (R := R)) ⁻¹' S_j) := by
              change @IsOpen (FloerStage T p q k δ R) (FloerStage.standard T p q k δ R) _
              unfold FloerStage.standard; exact isOpen_induced hop_pair
            exact hop.preimage hγ
          have hmem_τ : τ₀ ∈ {τ : unitInterval | ∀ p ∈ K_sE,
              ‖iteratedFDeriv ℝ 0 ((γ τ).path.jCoord a₂ (b i)) p -
                iteratedFDeriv ℝ 0 ((γ τ₀).path.jCoord a₂ (b i)) p‖ < ε / 2} :=
            fun p _ => by simp [hε]
          have hev_arg : ∀ᶠ z : unitInterval × PlaneCoord in 𝓝 (τ₀, y₀),
              (z.2 1, extChartAt T.I a₂ (floerPoint (γ 0).map z.2)) ∈ K_sE := by
            have h1 : ∀ᶠ z : unitInterval × PlaneCoord in 𝓝 (τ₀, y₀),
                z.2 1 ∈ Set.Ioo (y₀ 1 - 1) (y₀ 1 + 1) :=
              ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_snd).continuousAt.eventually
                (isOpen_Ioo.mem_nhds (show y₀ 1 - 1 < y₀ 1 ∧ y₀ 1 < y₀ 1 + 1 from ⟨by linarith, by linarith⟩))
            have h2 : ∀ᶠ z : unitInterval × PlaneCoord in 𝓝 (τ₀, y₀),
                extChartAt T.I a₂ (floerPoint (γ 0).map z.2) ∈
                  Metric.ball (extChartAt T.I a₂ (floerPoint (γ 0).map y₀)) (r_tgt / 2) :=
              hc2_at.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith)))
            filter_upwards [h1, h2] with z hz1 hz2
            exact ⟨⟨hz1.1.le, hz1.2.le⟩, Metric.ball_subset_closedBall hz2⟩
          have hev0 : ∀ᶠ z : unitInterval × PlaneCoord in 𝓝 (τ₀, y₀),
              dist ((γ τ₀).path.jCoord a₂ (b i) (z.2 1, extChartAt T.I a₂ (floerPoint (γ 0).map z.2)))
                   ((γ τ₀).path.jCoord a₂ (b i) (y₀ 1, extChartAt T.I a₂ (floerPoint (γ 0).map y₀))) < ε / 2 :=
            Metric.continuousAt_iff.mp hc0 (ε / 2) (by linarith) |>.elim fun δ₀ ⟨hδ₀, hd⟩ =>
              Filter.eventually_of_mem (Metric.ball_mem_nhds _ hδ₀) fun z hz => hd hz
          have hev_all : ∀ᶠ z : unitInterval × PlaneCoord in 𝓝 (τ₀, y₀),
              dist ((γ z.1).path.jCoord a₂ (b i) (z.2 1, extChartAt T.I a₂ (floerPoint (γ 0).map z.2)))
                   ((γ τ₀).path.jCoord a₂ (b i) (y₀ 1, extChartAt T.I a₂ (floerPoint (γ 0).map y₀))) < ε := by
            filter_upwards [continuous_fst.continuousAt.eventually (hop_τ.mem_nhds hmem_τ),
              hev_arg, hev0] with z hzτ hza hz0
            have h0 := ContinuousMultilinearMap.le_opNorm
              (iteratedFDeriv ℝ 0 ((γ z.1).path.jCoord a₂ (b i))
                  (z.2 1, extChartAt T.I a₂ (floerPoint (γ 0).map z.2)) -
                iteratedFDeriv ℝ 0 ((γ τ₀).path.jCoord a₂ (b i))
                  (z.2 1, extChartAt T.I a₂ (floerPoint (γ 0).map z.2))) Fin.elim0
            simp only [ContinuousMultilinearMap.sub_apply, iteratedFDeriv_zero_apply,
              Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h0
            have hlt1 : dist ((γ z.1).path.jCoord a₂ (b i) (z.2 1, extChartAt T.I a₂ (floerPoint (γ 0).map z.2)))
                ((γ τ₀).path.jCoord a₂ (b i) (z.2 1, extChartAt T.I a₂ (floerPoint (γ 0).map z.2))) < ε / 2 := by
              rw [dist_eq_norm]; exact h0.trans_lt (hzτ _ hza)
            exact (dist_triangle _ _ _).trans_lt (by linarith)
          obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.mp hev_all
          exact ⟨δ₀, hδ₀, fun {z} hz => hball hz⟩
      -- Reassemble operator continuity from basis coordinates
      let Φ : (Fin (Module.finrank ℝ T.E) → T.E) →L[ℝ] (T.E →L[ℝ] T.E) :=
        LinearMap.toContinuousLinearMap
          { toFun := fun f => (b.constr ℝ f).toContinuousLinearMap
            map_add' := fun f g => by
              ext v; simp only [ContinuousLinearMap.add_apply, LinearMap.coe_toContinuousLinearMap']
              rw [← b.sum_repr v, map_sum, map_sum, map_sum]
              simp only [_root_.map_smul, Basis.constr_basis, Pi.add_apply, smul_add, Finset.sum_add_distrib]
            map_smul' := fun c f => by
              ext v; simp only [ContinuousLinearMap.smul_apply, LinearMap.coe_toContinuousLinearMap',
                RingHom.id_apply]
              rw [← b.sum_repr v, map_sum, map_sum, Finset.smul_sum]
              simp only [LinearMap.smul_apply, _root_.map_smul, Basis.constr_basis, Pi.smul_apply, smul_comm c] }
      have hrec : ∀ z : unitInterval × PlaneCoord,
          J_fn u_fix z =
          Φ (fun i => (γ (if u_fix then z.1 else 0)).path.jCoord a₂ (b i)
            (z.2 1, extChartAt T.I a₂ (floerPoint (γ 0).map z.2))) := by
        intro z; ext v
        rw [← b.sum_repr v, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [_root_.map_smul, Φ, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, Basis.constr_basis]
        rfl
      have hfun_eq : J_fn u_fix = fun z =>
          Φ (fun i => (γ (if u_fix then z.1 else 0)).path.jCoord a₂ (b i)
            (z.2 1, extChartAt T.I a₂ (floerPoint (γ 0).map z.2))) := funext hrec
      rw [hfun_eq]
      exact Φ.continuous.continuousAt.comp (continuousAt_pi.mpr hcoord_cont)
    have hJJ : ContinuousAt (fun z : unitInterval × PlaneCoord => (J_fn true z).comp (J_fn false z)) (τ₀, y₀) :=
      (hJ_cont true).mul (hJ_cont false)
    have hcomb : ContinuousAt (fun z : unitInterval × PlaneCoord =>
        (1 / 2 : ℝ) •
          ((ContinuousLinearMap.id ℝ T.E - (J_fn true z).comp (J_fn false z)).comp
          (floerFibreCoord a₁ a₂ (floerPoint (γ 0).map z.2) (floerPoint (γ 0).map z.2)
            (ContinuousLinearMap.id ℝ T.E)))) (τ₀, y₀) :=
      ((continuousAt_const.sub hJJ).mul hT_cont).const_smul (1 / 2 : ℝ)
    refine (ContinuousAt.comp (f := Subtype.val) hcomb
      (continuous_subtype_val.continuousAt (x := ⟨(τ₀, y₀), hy₀⟩))).congr ?_
    filter_upwards with ⟨⟨τ, y⟩, hy⟩
    have hy1 : floerPoint (γ 0).map y ∈ (extChartAt T.I a₁).source := hy.1
    have hy2 : floerPoint (γ 0).map y ∈ (extChartAt T.I a₂).source := by
      have h2 := hy.2; dsimp only at h2; rwa [hmap τ] at h2
    ext v
    let w : T.E := (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I a₁).symm
      (extChartAt T.I a₁ (floerPoint (γ 0).map y))) v
    let to2 : T.E →L[ℝ] T.E := mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I a₂) (floerPoint (γ 0).map y)
    let from2 : T.E →L[ℝ] T.E := mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I a₂).symm
      (extChartAt T.I a₂ (floerPoint (γ 0).map y))
    let Jt : T.E →L[ℝ] T.E := ((γ τ).path.J (y 1)).endo (floerPoint (γ 0).map y)
    let J0 : T.E →L[ℝ] T.E := ((γ 0).path.J (y 1)).endo (floerPoint (γ 0).map y)
    have hleft := (extChartAt T.I a₂).left_inv hy2
    have hJt_eq : J_fn true (τ, y) = to2.comp (Jt.comp from2) := by
      change (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I a₂)
        ((extChartAt T.I a₂).symm (extChartAt T.I a₂ (floerPoint (γ 0).map y)))).comp
        ((((γ τ).path.J (y 1)).endo
          ((extChartAt T.I a₂).symm (extChartAt T.I a₂ (floerPoint (γ 0).map y)))).comp from2) = _
      rw [hleft]
    have hJ0_eq : J_fn false (τ, y) = to2.comp (J0.comp from2) := by
      change (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I a₂)
        ((extChartAt T.I a₂).symm (extChartAt T.I a₂ (floerPoint (γ 0).map y)))).comp
        ((((γ 0).path.J (y 1)).endo
          ((extChartAt T.I a₂).symm (extChartAt T.I a₂ (floerPoint (γ 0).map y)))).comp from2) = _
      rw [hleft]
    have hmem_src : floerPoint (γ 0).map y ∈ (chartAt T.B a₂).source := by
      rw [← extChartAt_source (I := T.I)]; exact hy2
    have hfc2 : ∀ u : T.E, from2 (to2 u) = u := fun u =>
      fromCoords_toCoords (γ 0).includeData.1.raw a₂ hmem_src u
    have hRHS : floerFibreCoord a₁ a₂ (floerPoint (γ 0).map y)
        (floerPoint (γ τ).map y) (σt τ y : T.E →L[ℝ] T.E) v =
        (1 / 2 : ℝ) • (to2 w - to2 (Jt (J0 w))) := by
      rw [hmap τ]
      change to2 ((g.toTrivialization.tgtTransport ⟨(γ τ).includeData, hmem τ⟩ y) w) = _
      rw [tgtTransport_apply_of_same_map g (hmem τ) (hmap τ) y w]
      unfold halfComplexDiff
      change to2 ((1 / 2 : ℝ) • (w - Jt (J0 w))) = _
      rw [_root_.map_smul, map_sub]
    change (1 / 2 : ℝ) •
      ((ContinuousLinearMap.id ℝ T.E - (J_fn true (τ, y)).comp (J_fn false (τ, y))) (to2 w)) =
      floerFibreCoord a₁ a₂ (floerPoint (γ 0).map y)
        (floerPoint (γ τ).map y) (σt τ y : T.E →L[ℝ] T.E) v
    rw [hRHS, hJt_eq, hJ0_eq]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, hfc2]
  -- Assemble `FloerDataFamily`
  let hfam : FloerDataFamily m₀ m₁ g.W g.Y entry exit entry' exit' (fun τ => (pathOp τ).1) :=
    { weight := fun _ => δ
      continuous_weight := continuous_const
      weight_zero := rfl
      weight_one := rfl
      R := R
      stage := γ
      path_zero := hp₀.symm
      map_zero := hm₀.symm
      path_one := hp₁.symm
      map_one := hm₁.symm
      minWeight := δ
      minWeight_pos := (γ 0).small.2.1
      minWeight_le := fun _ => le_rfl
      continuous_data := by
        letI : TopologicalSpace (FloerPair T p q) :=
          TopologicalSpace.generateFrom {s | FloerBasic k δ (fun _ => Set.univ) 0 s}
        letI := FloerStage.standard T p q k δ R
        exact continuous_induced_dom.comp hγ
      Ws := fun τ => g.toTrivialization.Ws ⟨(γ τ).includeData, hmem τ⟩
      normedWs := fun τ => g.toTrivialization.normedWs ⟨(γ τ).includeData, hmem τ⟩
      spaceWs := fun τ => g.toTrivialization.spaceWs ⟨(γ τ).includeData, hmem τ⟩
      Ys := fun τ => g.toTrivialization.Ys ⟨(γ τ).includeData, hmem τ⟩
      normedYs := fun τ => g.toTrivialization.normedYs ⟨(γ τ).includeData, hmem τ⟩
      spaceYs := fun τ => g.toTrivialization.spaceYs ⟨(γ τ).includeData, hmem τ⟩
      src := fun τ => g.toTrivialization.srcModel ⟨(γ τ).includeData, hmem τ⟩
      tgt := fun τ => g.toTrivialization.tgtModel ⟨(γ τ).includeData, hmem τ⟩
      op := fun τ => D ⟨(γ τ).includeData, hmem τ⟩
      models := fun τ => hD_mod ⟨(γ τ).includeData, hmem τ⟩
      Φ := fun τ => g.toTrivialization.srcIso ⟨(γ τ).includeData, hmem τ⟩
      Ψ := fun τ => g.toTrivialization.tgtIso ⟨(γ τ).includeData, hmem τ⟩
      srcTransport := σs
      tgtTransport := σt
      srcTransport_zero := hσs0
      tgtTransport_zero := hσt0
      continuous_srcTransport := hcont_src
      continuous_tgtTransport := hcont_tgt
      src_rep := fun τ w ξ hξ => by
        obtain ⟨ξ_ref, hξ_ref⟩ := g.toTrivialization.srcRef.isRealization.exists_rep w
        have h0 := g.toTrivialization.src_rep x0 w ξ_ref hξ_ref
        have hτ := g.toTrivialization.src_rep ⟨(γ τ).includeData, hmem τ⟩ w ξ_ref hξ_ref
        have h0' : (g.toTrivialization.srcModel x0).rel (g.toTrivialization.srcIso x0 w) ξ_ref := by
          have heq : floerTransportSection (g.toTrivialization.srcTransport x0) ξ_ref = ξ_ref := by
            funext y; simp only [floerTransportSection, hσs0 y]; rfl
          rwa [heq] at h0
        have hae := sourceModel_rel_ae_eq (g.toTrivialization.srcModel x0) h0' hξ
        refine sourceModel_rel_of_ae (g.toTrivialization.srcModel ⟨(γ τ).includeData, hmem τ⟩) hτ ?_
        filter_upwards [hae] with y hy
        change σs τ y (ξ_ref y) = σs τ y (ξ y)
        rw [hy]
      tgt_rep := fun τ w η hη => by
        obtain ⟨η_ref, hη_ref⟩ := g.toTrivialization.tgtRef.isRealization.exists_rep w
        have h0 := g.toTrivialization.tgt_rep x0 w η_ref hη_ref
        have hτ := g.toTrivialization.tgt_rep ⟨(γ τ).includeData, hmem τ⟩ w η_ref hη_ref
        have h0' : (g.toTrivialization.tgtModel x0).rel (g.toTrivialization.tgtIso x0 w) η_ref := by
          have heq : floerTransportForm (g.toTrivialization.tgtTransport x0) η_ref = η_ref := by
            funext y; ext v; simp only [floerTransportForm, ContinuousLinearMap.comp_apply,
              ContinuousLinearEquiv.coe_coe, hσt0 y]; rfl
          rwa [heq] at h0
        have hae := targetModel_rel_ae_eq (g.toTrivialization.tgtModel x0) h0' hη
        refine targetModel_rel_of_ae (g.toTrivialization.tgtModel ⟨(γ τ).includeData, hmem τ⟩) hτ ?_
        filter_upwards [hae] with y hy
        ext v
        change σt τ y (η_ref y v) = σt τ y (η y v)
        rw [hy]
        rfl
      entry_rep := fun w ξ hξ => by
        have hstage : ∀ (d : FloerOperatorDatum) (hd : m₀.stage.includeData.1 = d)
            (ξ' : FloerAlong d.raw), HEq ξ ξ' → (hd ▸ m₀.src : FloerSourceModel d m₀.W).rel w ξ' := by
          rintro _ rfl _ h; cases eq_of_heq h; exact hξ
        have h := heW0 w ξ (hstage (γ 0).includeData.1 hd0 ξ HEq.rfl)
        have hΦ : g.toTrivialization.srcIso x0 (entry w) = eW0 w :=
          (g.toTrivialization.srcIso x0).apply_symm_apply (eW0 w)
        rwa [hΦ]
      exit_rep := fun w η hη => by
        have hstage : ∀ (d : FloerOperatorDatum) (hd : m₀.stage.includeData.1 = d)
            (η' : FloerForms d.raw), HEq η η' → (hd ▸ m₀.tgt : FloerTargetModel d m₀.Y).rel w η' := by
          rintro _ rfl _ h; cases eq_of_heq h; exact hη
        have h := heY0 w η (hstage (γ 0).includeData.1 hd0 η HEq.rfl)
        have hΨ : g.toTrivialization.tgtIso x0 (exit w) = eY0 w :=
          (g.toTrivialization.tgtIso x0).apply_symm_apply (eY0 w)
        rwa [hΨ]
      entry_rep' := fun w ξ hξ => by
        have hstage : ∀ (d : FloerOperatorDatum) (hd : m₁.stage.includeData.1 = d)
            (ξ' : FloerAlong d.raw), HEq ξ ξ' → (hd ▸ m₁.src : FloerSourceModel d m₁.W).rel w ξ' := by
          rintro _ rfl _ h; cases eq_of_heq h; exact hξ
        have h := heW1 w ξ (hstage (γ 1).includeData.1 hd1 ξ HEq.rfl)
        have hΦ : g.toTrivialization.srcIso x1 (entry' w) = eW1 w :=
          (g.toTrivialization.srcIso x1).apply_symm_apply (eW1 w)
        rwa [hΦ]
      exit_rep' := fun w η hη => by
        have hstage : ∀ (d : FloerOperatorDatum) (hd : m₁.stage.includeData.1 = d)
            (η' : FloerForms d.raw), HEq η η' → (hd ▸ m₁.tgt : FloerTargetModel d m₁.Y).rel w η' := by
          rintro _ rfl _ h; cases eq_of_heq h; exact hη
        have h := heY1 w η (hstage (γ 1).includeData.1 hd1 η HEq.rfl)
        have hΨ : g.toTrivialization.tgtIso x1 (exit' w) = eY1 w :=
          (g.toTrivialization.tgtIso x1).apply_symm_apply (eY1 w)
        rwa [hΨ]
      path_eq := fun _ => by ext w; rfl }
  let tr : FloerTransport m₀ m₁ :=
    { W := g.W, Y := g.Y
      entry := entry, exit := exit, entry' := entry', exit' := exit'
      conj := conj0, conj' := conj1, path := pathOp, geometric := ⟨hfam⟩ }
  refine ⟨tr, ContinuousLinearEquiv.refl ℝ g.W, ContinuousLinearEquiv.refl ℝ g.Y,
    D, hD_mod, ?_, ?_, ?_, ?_, fun _ => by ext w; rfl⟩
  · intro w ξ hξ
    obtain ⟨ξ_ref, hξ_ref⟩ := g.toTrivialization.srcRef.isRealization.exists_rep (entry w)
    have h0 := g.toTrivialization.src_rep x0 (entry w) ξ_ref hξ_ref
    have h0' : (g.toTrivialization.srcModel x0).rel (g.toTrivialization.srcIso x0 (entry w)) ξ_ref := by
      have heq : floerTransportSection (g.toTrivialization.srcTransport x0) ξ_ref = ξ_ref := by
        funext y; simp only [floerTransportSection, hσs0 y]; rfl
      rwa [heq] at h0
    have h1 : (g.toTrivialization.srcModel x0).rel (g.toTrivialization.srcIso x0 (entry w)) ξ :=
      hfam.entry_rep w ξ hξ
    have hmem_ref : ξ ∈ g.toTrivialization.srcRef.choice.sourceCarrier :=
      alongSet_change (g.toTrivialization.srcModel x0).choice g.toTrivialization.srcRef.choice
        (γ 0).includeData.1.raw.k (four_le_order _) le_rfl
        ((g.toTrivialization.srcModel x0).isRealization.rep_mem _ ξ h1)
    exact g.toTrivialization.srcRef.ae_rep (entry w) ξ_ref ξ hξ_ref
      (sourceModel_rel_ae_eq (g.toTrivialization.srcModel x0) h0' h1) hmem_ref
  · intro w η hη
    obtain ⟨η_ref, hη_ref⟩ := g.toTrivialization.tgtRef.isRealization.exists_rep (exit w)
    have h0 := g.toTrivialization.tgt_rep x0 (exit w) η_ref hη_ref
    have h0' : (g.toTrivialization.tgtModel x0).rel (g.toTrivialization.tgtIso x0 (exit w)) η_ref := by
      have heq : floerTransportForm (g.toTrivialization.tgtTransport x0) η_ref = η_ref := by
        funext y; ext v; simp only [floerTransportForm, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, hσt0 y]; rfl
      rwa [heq] at h0
    have h1 : (g.toTrivialization.tgtModel x0).rel (g.toTrivialization.tgtIso x0 (exit w)) η :=
      hfam.exit_rep w η hη
    exact targetModel_rel_of_ae g.toTrivialization.tgtRef hη_ref
      (targetModel_rel_ae_eq (g.toTrivialization.tgtModel x0) h0' h1)
  · intro w ξ hξ; exact hfam.entry_rep' w ξ hξ
  · intro w η hη; exact hfam.exit_rep' w η hη

end FixedMapTransport

section ContinuousL2Inner

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}

/-- Operator-norm continuous family of `L²` inner products `B : unitInterval → (W →L[ℝ] W →L[ℝ] ℝ)`
along a continuous fixed-map `FloerStage` curve `γ` lying inside a `FloerGeometricTrivialization`
`g`, given `L²` domination at `τ = 0`. -/
theorem exists_continuous_l2Inner_fixedMap
    (γ : unitInterval → FloerStage T p q k δ R)
    (hγ : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) γ)
    (hmap : ∀ τ, (γ τ).map = (γ 0).map)
    {U : Set (FloerParameterFiber T p q k δ)}
    (hmem : ∀ τ, (γ τ).includeData ∈ U)
    (g : FloerGeometricTrivialization (γ 0).includeData U)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hdom : ∀ (w : g.W) (ξ : PlaneCoord → T.E), g.toTrivialization.srcRef.rel w ξ →
      IntegrableOn (fun y : PlaneCoord =>
        (γ 0).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ξ y))
        fundStrip volume ∧
      (∫ y in fundStrip,
        (γ 0).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ξ y)) ≤
        C₀ * ‖w‖ ^ 2) :
    ∃ B : unitInterval → (g.W →L[ℝ] g.W →L[ℝ] ℝ),
      Continuous B ∧
      (∀ τ u v, B τ u v = B τ v u) ∧
      (∀ τ u, 0 ≤ B τ u u) ∧
      (∀ τ u, B τ u u = 0 ↔ u = 0) ∧
      (∀ τ u v ξ ζ, g.toTrivialization.srcRef.rel u ξ → g.toTrivialization.srcRef.rel v ζ →
        IntegrableOn (fun y : PlaneCoord =>
          (γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ζ y))
          fundStrip volume ∧
        B τ u v = ∫ y in fundStrip,
          (γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ζ y)) := by
  let ms := g.toTrivialization.srcRef
  -- For each `τ`, find a constant `M ≥ 1` with `g_τ ≤ M * g_0` using compactness of `unitInterval`
  have hcomp_ratio : ∃ M : ℝ, 1 ≤ M ∧ ∀ (τ : unitInterval) (s : ℝ) (x : T.M) (v : T.E),
      (γ τ).includeData.1.raw.floerMetric s x v v ≤
        M * (γ 0).includeData.1.raw.floerMetric s x v v := by
    have hcov : ∀ a : unitInterval, ∃ V : Set unitInterval, IsOpen V ∧ a ∈ V ∧
        ∀ t ∈ V, ∀ s x v,
          (γ t).includeData.1.raw.floerMetric s x v v ≤
            2 * (γ a).includeData.1.raw.floerMetric s x v v ∧
          (γ a).includeData.1.raw.floerMetric s x v v ≤
            2 * (γ t).includeData.1.raw.floerMetric s x v v := by
      intro a
      obtain ⟨V, hVo, haV, hbd⟩ := floerMetric_uniform_close_of_stage_cont γ hγ a (ε := 1 / 2) (by norm_num)
      refine ⟨V, hVo, haV, fun t ht s x v => ?_⟩
      have h1 := hbd t ht s x v v
      have hnn := floerMetric_nonneg' (γ a).includeData.1.raw s x v
      rw [mul_assoc, Real.mul_self_sqrt hnn] at h1
      have habs := abs_le.mp h1
      exact ⟨by linarith, by linarith⟩
    let S : Set unitInterval := {t | ∃ c : ℝ, 0 < c ∧
      ∀ s x v, (γ t).includeData.1.raw.floerMetric s x v v ≤ c * (γ 0).includeData.1.raw.floerMetric s x v v ∧
               (γ 0).includeData.1.raw.floerMetric s x v v ≤ c * (γ t).includeData.1.raw.floerMetric s x v v}
    have h0S : (0 : unitInterval) ∈ S := ⟨1, one_pos, fun _ _ _ => by simp⟩
    have hS_open : IsOpen S := by
      rw [isOpen_iff_forall_mem_open]
      intro a ⟨c, hc, hca⟩
      obtain ⟨V, hVo, haV, hV⟩ := hcov a
      refine ⟨V, fun t ht => ⟨2 * c, by positivity, fun s x v => ?_⟩, hVo, haV⟩
      have h1 := (hV t ht s x v).1; have h2 := (hV t ht s x v).2
      have h3 := (hca s x v).1; have h4 := (hca s x v).2
      exact ⟨by nlinarith [floerMetric_nonneg' (γ 0).includeData.1.raw s x v],
             by nlinarith [floerMetric_nonneg' (γ t).includeData.1.raw s x v]⟩
    have hS_closed : IsClosed S := by
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro a ha
      obtain ⟨V, hVo, haV, hV⟩ := hcov a
      refine ⟨V, fun t ht htS => ha ?_, hVo, haV⟩
      rcases htS with ⟨c, hc, hct⟩
      refine ⟨2 * c, by positivity, fun s x v => ?_⟩
      have h1 := (hV t ht s x v).1; have h2 := (hV t ht s x v).2
      have h3 := (hct s x v).1; have h4 := (hct s x v).2
      exact ⟨by nlinarith [floerMetric_nonneg' (γ 0).includeData.1.raw s x v],
             by nlinarith [floerMetric_nonneg' (γ a).includeData.1.raw s x v]⟩
    have hS_univ : S = Set.univ := isClopen_iff.mp ⟨hS_closed, hS_open⟩ |>.resolve_left (by
      intro hemp; rw [hemp] at h0S; exact h0S)
    choose V hVo haV hV using hcov
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover V hVo (fun a _ => Set.mem_iUnion.mpr ⟨a, haV a⟩)
    have hc_ex : ∀ a : unitInterval, ∃ c : ℝ, 0 < c ∧ ∀ s x v,
        (γ a).includeData.1.raw.floerMetric s x v v ≤ c * (γ 0).includeData.1.raw.floerMetric s x v v := by
      intro a
      rcases (hS_univ.symm ▸ mem_univ a : a ∈ S) with ⟨c, hc, hca⟩
      exact ⟨c, hc, fun s x v => (hca s x v).1⟩
    choose c hc hca using hc_ex
    let M' : ℝ := 1 + 2 * ∑ a ∈ F, c a
    have hM' : 1 ≤ M' := by
      dsimp only [M']; linarith [Finset.sum_nonneg fun a (_ : a ∈ F) => (hc a).le]
    refine ⟨M', hM', fun τ s x v => ?_⟩
    obtain ⟨a, haF, hτa⟩ := Set.mem_iUnion₂.mp (hF (mem_univ τ))
    have h1 := (hV a τ hτa s x v).1
    have h2 := hca a s x v
    have h3 : c a ≤ ∑ b ∈ F, c b := Finset.single_le_sum (fun b _ => (hc b).le) haF
    have hnn0 := floerMetric_nonneg' (γ 0).includeData.1.raw s x v
    dsimp only [M']; nlinarith
  obtain ⟨M, hM1, hM⟩ := hcomp_ratio
  -- Integrability for any `(τ, u, v)` via `exists_modelledDatum (γ τ)` + `g.toTrivialization.src_rep`
  have hint_all : ∀ (τ : unitInterval) (u v : g.W) (ξ ζ : PlaneCoord → T.E),
      ms.rel u ξ → ms.rel v ζ →
      IntegrableOn (fun y : PlaneCoord =>
        (γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ζ y))
        fundStrip volume := by
    intro τ u v ξ ζ hξ hζ
    obtain ⟨mτ, hmτp, hmτm⟩ := exists_modelledDatum (γ τ)
    have hdata : mτ.stage.includeData.1 = (γ τ).includeData.1 := data_eq_of_stage_eq hmτp hmτm
    let xτ : U := ⟨(γ τ).includeData, hmem τ⟩
    obtain ⟨eW, heW, _⟩ := FloerModels.proved.2.2.1 (γ τ).includeData.1
      (g.toTrivialization.Ws xτ) mτ.W (g.toTrivialization.srcModel xτ) (hdata ▸ mτ.src)
    have hσs_id : ∀ y, g.toTrivialization.srcTransport xτ y = ContinuousLinearEquiv.refl ℝ T.E :=
      fun y => srcTransport_eq_refl_of_same_map g (hmem τ) (hmap τ) y
    have htr_id : ∀ f : PlaneCoord → T.E,
        floerTransportSection (g.toTrivialization.srcTransport xτ) f = f := fun f => by
      funext y; simp only [floerTransportSection, hσs_id y]; rfl
    have htr_rel : ∀ (d : FloerOperatorDatum) (hd : mτ.stage.includeData.1 = d)
        (w : mτ.W) (f : FloerAlong mτ.stage.includeData.1.raw) (f' : FloerAlong d.raw),
        HEq f f' → (hd ▸ mτ.src : FloerSourceModel d mτ.W).rel w f' →
        mτ.src.rel w f := by rintro _ rfl _ _ _ hf h; cases eq_of_heq hf; exact h
    have hξτ : mτ.src.rel (eW (g.toTrivialization.srcIso xτ u)) ξ := by
      have h1 := g.toTrivialization.src_rep xτ u ξ hξ
      rw [htr_id] at h1
      exact htr_rel _ hdata _ ξ ξ HEq.rfl (heW _ ξ h1)
    have hζτ : mτ.src.rel (eW (g.toTrivialization.srcIso xτ v)) ζ := by
      have h1 := g.toTrivialization.src_rep xτ v ζ hζ
      rw [htr_id] at h1
      exact htr_rel _ hdata _ ζ ζ HEq.rfl (heW _ ζ h1)
    have hint := (l2Inner_l2 mτ _ _ ξ ζ Submodule.mem_top Submodule.mem_top hξτ hζτ).1
    have hfun : (fun y : PlaneCoord =>
        mτ.stage.includeData.1.raw.floerMetric (y 1) (floerPoint mτ.stage.map y) (ξ y) (ζ y)) =
        fun y : PlaneCoord =>
          (γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ζ y) := by
      funext y
      simp only [FloerCylinderInput.floerMetric]
      have hmp : mτ.stage.map = (γ 0).map := hmτm.trans (hmap τ)
      change T.σ.omega (floerPoint mτ.stage.map y) (ξ y) ((mτ.stage.path.J (y 1)).endo _ (ζ y)) =
        T.σ.omega (floerPoint (γ 0).map y) (ξ y) (((γ τ).path.J (y 1)).endo _ (ζ y))
      rw [hmτp, hmp]
    rwa [hfun] at hint
  -- Define raw bilinear value `val τ u v`
  let val : unitInterval → g.W → g.W → ℝ := fun τ u v =>
    ∫ y in fundStrip,
      (γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y)
        (Classical.choose (ms.isRealization.exists_rep u) y)
        (Classical.choose (ms.isRealization.exists_rep v) y)
  have hval_eq : ∀ τ u v ξ ζ, ms.rel u ξ → ms.rel v ζ →
      val τ u v = ∫ y in fundStrip,
        (γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ζ y) := by
    intro τ u v ξ ζ hξ hζ
    have hae1 := sourceModel_rel_ae_eq ms (Classical.choose_spec (ms.isRealization.exists_rep u)) hξ
    have hae2 := sourceModel_rel_ae_eq ms (Classical.choose_spec (ms.isRealization.exists_rep v)) hζ
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hae1, ae_restrict_of_ae hae2] with y hy1 hy2
    rw [hy1, hy2]
  -- Bound `|val τ u v| ≤ M * C₀ * ‖u‖ * ‖v‖`
  have hval_bound : ∀ τ u v, |val τ u v| ≤ (M * C₀) * ‖u‖ * ‖v‖ := by
    intro τ u v
    obtain ⟨ξ, hξ⟩ := ms.isRealization.exists_rep u
    obtain ⟨ζ, hζ⟩ := ms.isRealization.exists_rep v
    rw [hval_eq τ u v ξ ζ hξ hζ]
    have hI0u := hdom u ξ hξ
    have hI0v := hdom v ζ hζ
    have hIτ := hint_all τ u v ξ ζ hξ hζ
    -- By Cauchy-Schwarz in `L²` (via AM-GM for `t > 0` or directly for any `α > 0`):
    have hcs : ∀ α : ℝ, 0 < α →
        |∫ y in fundStrip, (γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ζ y)| ≤
          (M / 2) * (α * (C₀ * ‖u‖ ^ 2) + α⁻¹ * (C₀ * ‖v‖ ^ 2)) := by
      intro α hα
      have hpt : ∀ y : PlaneCoord,
          |(γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ζ y)| ≤
            (M / 2) * (α * (γ 0).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ξ y) +
              α⁻¹ * (γ 0).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ζ y) (ζ y)) := by
        intro y
        have h1 := floerMetric_cauchy_schwarz (γ τ).includeData.1.raw (y 1) (floerPoint (γ 0).map y) (ξ y) (ζ y)
        have h2 := hM τ (y 1) (floerPoint (γ 0).map y) (ξ y)
        have h3 := hM τ (y 1) (floerPoint (γ 0).map y) (ζ y)
        set a := Real.sqrt ((γ 0).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ξ y))
        set b := Real.sqrt ((γ 0).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ζ y) (ζ y))
        have h2' : Real.sqrt ((γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ξ y)) ≤
            Real.sqrt M * a := by
          rw [← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt h2
        have h3' : Real.sqrt ((γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ζ y) (ζ y)) ≤
            Real.sqrt M * b := by
          rw [← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt h3
        have hprod : Real.sqrt ((γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ξ y)) *
            Real.sqrt ((γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ζ y) (ζ y)) ≤
            M * (a * b) := by
          have := mul_le_mul h2' h3' (Real.sqrt_nonneg _) (by positivity)
          calc _ ≤ (Real.sqrt M * a) * (Real.sqrt M * b) := this
            _ = (Real.sqrt M * Real.sqrt M) * (a * b) := by ring
            _ = M * (a * b) := by rw [Real.mul_self_sqrt (by linarith)]
        have hamgm : 2 * (a * b) ≤ α * a ^ 2 + α⁻¹ * b ^ 2 := by
          have hsq : 0 ≤ (Real.sqrt α * a - Real.sqrt α⁻¹ * b) ^ 2 := sq_nonneg _
          have hcross : Real.sqrt α * Real.sqrt α⁻¹ = 1 := by
            rw [← Real.sqrt_mul hα.le, mul_inv_cancel₀ hα.ne', Real.sqrt_one]
          have ha2 : (Real.sqrt α * a) ^ 2 = α * a ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hα.le]
          have hb2 : (Real.sqrt α⁻¹ * b) ^ 2 = α⁻¹ * b ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hα.le)]
          nlinarith [sq_sub_sq (Real.sqrt α * a) (Real.sqrt α⁻¹ * b)]
        have ha_sq : a ^ 2 = (γ 0).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ξ y) :=
          Real.sq_sqrt (floerMetric_nonneg' _ _ _ _)
        have hb_sq : b ^ 2 = (γ 0).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ζ y) (ζ y) :=
          Real.sq_sqrt (floerMetric_nonneg' _ _ _ _)
        rw [ha_sq, hb_sq] at hamgm
        nlinarith
      have hint_rhs : IntegrableOn (fun y : PlaneCoord =>
          (M / 2) * (α * (γ 0).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ξ y) +
            α⁻¹ * (γ 0).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ζ y) (ζ y)))
          fundStrip volume := ((hI0u.1.const_mul α).add (hI0v.1.const_mul α⁻¹)).const_mul (M / 2)
      have h1 : |∫ y in fundStrip, (γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ζ y)| ≤
          ∫ y in fundStrip, |(γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ζ y)| :=
        MeasureTheory.norm_integral_le_integral_norm
          (f := fun y : PlaneCoord => (γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ζ y))
      have h2 := MeasureTheory.integral_mono hIτ.norm hint_rhs hpt
      rw [integral_mul_left, integral_add (hI0u.1.const_mul α) (hI0v.1.const_mul α⁻¹),
        integral_mul_left, integral_mul_left] at h2
      have h3 : (M / 2) * (α * (∫ y in fundStrip, (γ 0).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ξ y)) +
          α⁻¹ * (∫ y in fundStrip, (γ 0).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ζ y) (ζ y))) ≤
          (M / 2) * (α * (C₀ * ‖u‖ ^ 2) + α⁻¹ * (C₀ * ‖v‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hI0u.2 hα.le)
          (mul_le_mul_of_nonneg_left hI0v.2 (inv_nonneg.mpr hα.le))) (by positivity)
      exact (h1.trans h2).trans h3
    by_cases hu : ‖u‖ = 0
    · have hu0 : u = 0 := norm_eq_zero.mp hu
      subst hu0
      have h0 := hval_eq τ 0 v 0 ζ (by simpa using ms.isRealization.rel_smul 0 0 ξ hξ) hζ
      rw [← hval_eq τ 0 v ξ ζ hξ hζ, h0]; simp [FloerCylinderInput.floerMetric]
    · by_cases hv : ‖v‖ = 0
      · have hv0 : v = 0 := norm_eq_zero.mp hv
        subst hv0
        have h0 := hval_eq τ u 0 ξ 0 hξ (by simpa using ms.isRealization.rel_smul 0 0 ζ hζ)
        rw [← hval_eq τ u 0 ξ ζ hξ hζ, h0]; simp [FloerCylinderInput.floerMetric]
      · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
        have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
        have h := hcs (‖v‖ / ‖u‖) (div_pos hv_pos hu_pos)
        have heq : (M / 2) * ((‖v‖ / ‖u‖) * (C₀ * ‖u‖ ^ 2) + (‖v‖ / ‖u‖)⁻¹ * (C₀ * ‖v‖ ^ 2)) =
            (M * C₀) * ‖u‖ * ‖v‖ := by
          field_simp [hu_pos.ne', hv_pos.ne']; ring
        rwa [heq] at h
  -- Package `val τ` as a continuous bilinear map `B τ : g.W →L[ℝ] g.W →L[ℝ] ℝ`
  let B : unitInterval → (g.W →L[ℝ] g.W →L[ℝ] ℝ) := fun τ =>
    LinearMap.mkContinuous₂
      (LinearMap.mk₂ ℝ (val τ)
        (fun u₁ u₂ v => by
          obtain ⟨ξ₁, hξ₁⟩ := ms.isRealization.exists_rep u₁
          obtain ⟨ξ₂, hξ₂⟩ := ms.isRealization.exists_rep u₂
          obtain ⟨ζ, hζ⟩ := ms.isRealization.exists_rep v
          rw [hval_eq τ (u₁ + u₂) v (ξ₁ + ξ₂) ζ (ms.isRealization.rel_add _ _ _ _ hξ₁ hξ₂) hζ,
            hval_eq τ u₁ v ξ₁ ζ hξ₁ hζ, hval_eq τ u₂ v ξ₂ ζ hξ₂ hζ]
          have hfn : (fun y : PlaneCoord =>
              (γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) ((ξ₁ + ξ₂) y) (ζ y)) =
              fun y => (γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ₁ y) (ζ y) +
                (γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ₂ y) (ζ y) := by
            funext y; exact floerMetric_add_left' _ _ _ _ _ _
          rw [hfn, integral_add (hint_all τ u₁ v ξ₁ ζ hξ₁ hζ) (hint_all τ u₂ v ξ₂ ζ hξ₂ hζ)])
        (fun c u v => by
          obtain ⟨ξ, hξ⟩ := ms.isRealization.exists_rep u
          obtain ⟨ζ, hζ⟩ := ms.isRealization.exists_rep v
          rw [hval_eq τ (c • u) v (c • ξ) ζ (ms.isRealization.rel_smul c _ _ hξ) hζ,
            hval_eq τ u v ξ ζ hξ hζ]
          have hfn : (fun y : PlaneCoord =>
              (γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) ((c • ξ) y) (ζ y)) =
              fun y => c * (γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ζ y) := by
            funext y; exact floerMetric_smul_left' _ _ _ _ _ _
          rw [hfn, integral_mul_left, smul_eq_mul])
        (fun u v₁ v₂ => by
          obtain ⟨ξ, hξ⟩ := ms.isRealization.exists_rep u
          obtain ⟨ζ₁, hζ₁⟩ := ms.isRealization.exists_rep v₁
          obtain ⟨ζ₂, hζ₂⟩ := ms.isRealization.exists_rep v₂
          rw [hval_eq τ u (v₁ + v₂) ξ (ζ₁ + ζ₂) hξ (ms.isRealization.rel_add _ _ _ _ hζ₁ hζ₂),
            hval_eq τ u v₁ ξ ζ₁ hξ hζ₁, hval_eq τ u v₂ ξ ζ₂ hξ hζ₂]
          have hfn : (fun y : PlaneCoord =>
              (γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) ((ζ₁ + ζ₂) y)) =
              fun y => (γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ζ₁ y) +
                (γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ζ₂ y) := by
            funext y; exact floerMetric_add_right' _ _ _ _ _ _
          rw [hfn, integral_add (hint_all τ u v₁ ξ ζ₁ hξ hζ₁) (hint_all τ u v₂ ξ ζ₂ hξ hζ₂)])
        (fun c u v => by
          obtain ⟨ξ, hξ⟩ := ms.isRealization.exists_rep u
          obtain ⟨ζ, hζ⟩ := ms.isRealization.exists_rep v
          rw [hval_eq τ u (c • v) ξ (c • ζ) hξ (ms.isRealization.rel_smul c _ _ hζ),
            hval_eq τ u v ξ ζ hξ hζ]
          have hfn : (fun y : PlaneCoord =>
              (γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) ((c • ζ) y)) =
              fun y => c * (γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ζ y) := by
            funext y; exact floerMetric_smul_right' _ _ _ _ _ _
          rw [hfn, integral_mul_left, smul_eq_mul]))
      (M * C₀)
      (fun u v => by simpa only [Real.norm_eq_abs] using hval_bound τ u v)
  -- Continuity of `B` in operator norm via `floerMetric_uniform_close_of_stage_cont`
  have hB_cont : Continuous B := by
    refine (@Metric.continuous_iff unitInterval (g.W →L[ℝ] g.W →L[ℝ] ℝ) _ _ B).mpr fun τ₀ ε hε => ?_
    let K_den : ℝ := M * C₀ + 1
    have hK_pos : 0 < K_den := by positivity
    obtain ⟨V, hVo, hτ₀V, hV⟩ := floerMetric_uniform_close_of_stage_cont γ hγ τ₀
      (ε := ε / (2 * K_den)) (by positivity)
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hVo τ₀ hτ₀V
    refine ⟨δ₀, hδ₀, fun τ hτ_ball => ?_⟩
    have hτV : τ ∈ V := hball hτ_ball
    rw [show dist (B τ) (B τ₀) = ‖B τ - B τ₀‖ from dist_eq_norm (B τ) (B τ₀)]
    have hle : ‖B τ - B τ₀‖ ≤ ε / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      change |(val τ u v - val τ₀ u v)| ≤ ε / 2 * ‖u‖ * ‖v‖
      obtain ⟨ξ, hξ⟩ := ms.isRealization.exists_rep u
      obtain ⟨ζ, hζ⟩ := ms.isRealization.exists_rep v
      rw [hval_eq τ u v ξ ζ hξ hζ, hval_eq τ₀ u v ξ ζ hξ hζ,
        ← integral_sub (hint_all τ u v ξ ζ hξ hζ) (hint_all τ₀ u v ξ ζ hξ hζ)]
      have hI0u := hdom u ξ hξ
      have hI0v := hdom v ζ hζ
      have hcs_diff : ∀ α : ℝ, 0 < α →
          |∫ y in fundStrip,
            ((γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ζ y) -
             (γ τ₀).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ζ y))| ≤
            (ε / (2 * K_den)) * (M / 2) * (α * (C₀ * ‖u‖ ^ 2) + α⁻¹ * (C₀ * ‖v‖ ^ 2)) := by
        intro α hα
        have hpt : ∀ y : PlaneCoord,
            |(γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ζ y) -
             (γ τ₀).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ζ y)| ≤
              (ε / (2 * K_den)) * (M / 2) *
                (α * (γ 0).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ξ y) +
                 α⁻¹ * (γ 0).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ζ y) (ζ y)) := by
          intro y
          have h1 := hV τ hτV (y 1) (floerPoint (γ 0).map y) (ξ y) (ζ y)
          have h2 := hM τ₀ (y 1) (floerPoint (γ 0).map y) (ξ y)
          have h3 := hM τ₀ (y 1) (floerPoint (γ 0).map y) (ζ y)
          set a := Real.sqrt ((γ 0).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ξ y))
          set b := Real.sqrt ((γ 0).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ζ y) (ζ y))
          have h2' : Real.sqrt ((γ τ₀).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ξ y)) ≤
              Real.sqrt M * a := by
            rw [← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt h2
          have h3' : Real.sqrt ((γ τ₀).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ζ y) (ζ y)) ≤
              Real.sqrt M * b := by
            rw [← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt h3
          have hprod : Real.sqrt ((γ τ₀).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ξ y)) *
              Real.sqrt ((γ τ₀).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ζ y) (ζ y)) ≤
              M * (a * b) := by
            have := mul_le_mul h2' h3' (Real.sqrt_nonneg _) (by positivity)
            calc _ ≤ (Real.sqrt M * a) * (Real.sqrt M * b) := this
              _ = (Real.sqrt M * Real.sqrt M) * (a * b) := by ring
              _ = M * (a * b) := by rw [Real.mul_self_sqrt (by linarith)]
          have hamgm : 2 * (a * b) ≤ α * a ^ 2 + α⁻¹ * b ^ 2 := by
            have hsq : 0 ≤ (Real.sqrt α * a - Real.sqrt α⁻¹ * b) ^ 2 := sq_nonneg _
            have hcross : Real.sqrt α * Real.sqrt α⁻¹ = 1 := by
              rw [← Real.sqrt_mul hα.le, mul_inv_cancel₀ hα.ne', Real.sqrt_one]
            have ha2 : (Real.sqrt α * a) ^ 2 = α * a ^ 2 := by rw [mul_pow, Real.sq_sqrt hα.le]
            have hb2 : (Real.sqrt α⁻¹ * b) ^ 2 = α⁻¹ * b ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hα.le)]
            nlinarith [sq_sub_sq (Real.sqrt α * a) (Real.sqrt α⁻¹ * b)]
          rw [Real.sq_sqrt (floerMetric_nonneg' _ _ _ _),
            Real.sq_sqrt (floerMetric_nonneg' _ _ _ _)] at hamgm
          have hε' : 0 ≤ ε / (2 * K_den) := by positivity
          calc _ ≤ (ε / (2 * K_den)) * (M * (a * b)) := by
                rw [mul_assoc] at h1; exact h1.trans (mul_le_mul_of_nonneg_left hprod hε')
            _ = (ε / (2 * K_den)) * (M / 2) * (2 * (a * b)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hamgm (by positivity)
        have hIsub : IntegrableOn (fun y : PlaneCoord =>
            (γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ζ y) -
            (γ τ₀).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ζ y))
            fundStrip volume := (hint_all τ u v ξ ζ hξ hζ).sub (hint_all τ₀ u v ξ ζ hξ hζ)
        have hIrhs : IntegrableOn (fun y : PlaneCoord =>
            (ε / (2 * K_den)) * (M / 2) *
              (α * (γ 0).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ξ y) +
               α⁻¹ * (γ 0).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ζ y) (ζ y)))
            fundStrip volume :=
          ((hI0u.1.const_mul α).add (hI0v.1.const_mul α⁻¹)).const_mul ((ε / (2 * K_den)) * (M / 2))
        have h1 : |∫ y in fundStrip,
            ((γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ζ y) -
             (γ τ₀).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ζ y))| ≤
            ∫ y in fundStrip,
              |(γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ζ y) -
               (γ τ₀).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ζ y)| :=
          MeasureTheory.norm_integral_le_integral_norm
            (f := fun y : PlaneCoord =>
              (γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ζ y) -
              (γ τ₀).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ζ y))
        have h2 := MeasureTheory.integral_mono hIsub.norm hIrhs hpt
        rw [integral_mul_left, integral_add (hI0u.1.const_mul α) (hI0v.1.const_mul α⁻¹),
          integral_mul_left, integral_mul_left] at h2
        have h3 : _ ≤ (ε / (2 * K_den)) * (M / 2) * (α * (C₀ * ‖u‖ ^ 2) + α⁻¹ * (C₀ * ‖v‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hI0u.2 hα.le)
            (mul_le_mul_of_nonneg_left hI0v.2 (inv_nonneg.mpr hα.le))) (by positivity)
        exact (h1.trans h2).trans h3
      by_cases hu : ‖u‖ = 0
      · have hu0 : u = 0 := norm_eq_zero.mp hu
        subst hu0
        have hrel0 : ms.rel 0 0 := by simpa using ms.isRealization.rel_smul 0 0 ξ hξ
        have h1 := hval_eq τ 0 v 0 ζ hrel0 hζ
        have h2 := hval_eq τ₀ 0 v 0 ζ hrel0 hζ
        rw [integral_sub (hint_all τ 0 v ξ ζ hξ hζ) (hint_all τ₀ 0 v ξ ζ hξ hζ),
          ← hval_eq τ 0 v ξ ζ hξ hζ, ← hval_eq τ₀ 0 v ξ ζ hξ hζ, h1, h2]
        simp [FloerCylinderInput.floerMetric]
      · by_cases hv : ‖v‖ = 0
        · have hv0 : v = 0 := norm_eq_zero.mp hv
          subst hv0
          have hrel0 : ms.rel 0 0 := by simpa using ms.isRealization.rel_smul 0 0 ζ hζ
          have h1 := hval_eq τ u 0 ξ 0 hξ hrel0
          have h2 := hval_eq τ₀ u 0 ξ 0 hξ hrel0
          rw [integral_sub (hint_all τ u 0 ξ ζ hξ hζ) (hint_all τ₀ u 0 ξ ζ hξ hζ),
            ← hval_eq τ u 0 ξ ζ hξ hζ, ← hval_eq τ₀ u 0 ξ ζ hξ hζ, h1, h2]
          simp [FloerCylinderInput.floerMetric]
        · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
          have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
          have h := hcs_diff (‖v‖ / ‖u‖) (div_pos hv_pos hu_pos)
          have heq : (ε / (2 * K_den)) * (M / 2) *
              ((‖v‖ / ‖u‖) * (C₀ * ‖u‖ ^ 2) + (‖v‖ / ‖u‖)⁻¹ * (C₀ * ‖v‖ ^ 2)) =
              (ε / 2) * ((M * C₀) / K_den) * ‖u‖ * ‖v‖ := by
            field_simp [hu_pos.ne', hv_pos.ne', hK_pos.ne']; ring
          rw [heq] at h
          have hrat : (M * C₀) / K_den ≤ 1 := (div_le_one hK_pos).mpr (by dsimp [K_den]; linarith)
          exact h.trans (by
            have : (ε / 2) * ((M * C₀) / K_den) ≤ ε / 2 := by nlinarith
            nlinarith [mul_nonneg hu_pos.le hv_pos.le])
    linarith
  refine ⟨B, hB_cont, ?_, ?_, ?_, fun τ u v ξ ζ hξ hζ => ⟨hint_all τ u v ξ ζ hξ hζ, hval_eq τ u v ξ ζ hξ hζ⟩⟩
  · intro τ u v
    obtain ⟨ξ, hξ⟩ := ms.isRealization.exists_rep u
    obtain ⟨ζ, hζ⟩ := ms.isRealization.exists_rep v
    change val τ u v = val τ v u
    rw [hval_eq τ u v ξ ζ hξ hζ, hval_eq τ v u ζ ξ hζ hξ]
    exact setIntegral_congr_fun measurableSet_fundStrip fun y _ =>
      (γ τ).includeData.1.raw.floerMetric_symm _ _ _ _
  · intro τ u
    obtain ⟨ξ, hξ⟩ := ms.isRealization.exists_rep u
    change 0 ≤ val τ u u
    rw [hval_eq τ u u ξ ξ hξ hξ]
    exact setIntegral_nonneg measurableSet_fundStrip fun y _ => floerMetric_nonneg' _ _ _ _
  · intro τ u
    constructor
    · intro hzero
      obtain ⟨ξ, hξ⟩ := ms.isRealization.exists_rep u
      change val τ u u = 0 at hzero
      rw [hval_eq τ u u ξ ξ hξ hξ] at hzero
      have hnn : 0 ≤ᵐ[volume.restrict fundStrip] fun y : PlaneCoord =>
          (γ τ).includeData.1.raw.floerMetric (y 1) (floerPoint (γ 0).map y) (ξ y) (ξ y) :=
        Filter.Eventually.of_forall fun y => floerMetric_nonneg' _ _ _ _
      have hae_g := (integral_eq_zero_iff_of_nonneg_ae hnn (hint_all τ u u ξ ξ hξ hξ)).1 hzero
      have hae_strip : ∀ᵐ y ∂(volume.restrict fundStrip), ξ y = 0 := by
        filter_upwards [hae_g] with y hy
        by_contra hne
        exact ((γ τ).includeData.1.raw.floerMetric_pos _ _ _ hne).ne' hy
      have hper : IsPeriodicAE ξ := (ms.isRealization.rep_mem u ξ hξ).1
      have hae_all : AEEqOnPlane ξ 0 := ae_zero_of_ae_zero_fundStrip hper hae_strip
      have hrel0' : ms.rel 0 0 := by simpa using ms.isRealization.rel_smul 0 u ξ hξ
      have hrel0 : ms.rel u 0 := ms.ae_rep u ξ 0 hξ hae_all (ms.isRealization.rep_mem 0 0 hrel0')
      exact ms.rel_injective hrel0 hrel0'
    · rintro rfl; simp

end ContinuousL2Inner

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local

end

