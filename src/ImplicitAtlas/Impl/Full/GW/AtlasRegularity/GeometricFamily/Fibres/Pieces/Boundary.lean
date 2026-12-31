import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Band

noncomputable section
open scoped Manifold ContDiff ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibresSpaces ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open Set Topology Filter MeasureTheory AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 200000

variable {ι : Type} [Fintype ι] {U V : Set PlaneCoord} {k : ℕ} {f : Raw ι} {J : Jets ι}

open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
variable {r : CylinderRegion} {δ : ℝ}

lemma cylFn_add (a b : cylGraph ι k r δ) {x : PlaneCoord} (hx : x ∈ r.strip) :
    cylFn (a+b) x = cylFn a x + cylFn b x := by
  obtain ⟨ha,pa,ra⟩ := cylSpec a
  obtain ⟨hb,pb,rb⟩ := cylSpec b
  obtain ⟨hc,pc,rc⟩ := cylSpec (a+b)
  exact Rep.agreeStrip r hc (ha.add hb) pc (by
    filter_upwards [pa,pb] with y hy hz using congrArg₂ (· + ·) hy hz) rc
    (ra.add r.isOpen_strip rb) hx

lemma cylFn_smul (t : ℝ) (a : cylGraph ι k r δ) {x : PlaneCoord} (hx : x ∈ r.strip) :
    cylFn (t • a) x = t • cylFn a x := by
  obtain ⟨ha,pa,ra⟩ := cylSpec a
  obtain ⟨hc,pc,rc⟩ := cylSpec (t • a)
  exact Rep.agreeStrip r hc (ha.const_smul t) pc (by
    filter_upwards [pa] with y hy using congrArg (t • ·) hy) rc (ra.smul t) hx

def cylEv (r : CylinderRegion) (hk : 2 ≤ k) (hδ : 0 < δ) (x : PlaneCoord) :
    cylGraph ι k r δ →L[ℝ] (ι → ℝ) := by
  classical
  by_cases hx : x ∈ r.strip
  · have h := cylEvalBound (ι := ι) r hk hδ hx
    exact LinearMap.mkContinuous
      { toFun := fun v => cylFn v x
        map_add' := fun v w => cylFn_add v w hx
        map_smul' := fun t v => cylFn_smul t v hx }
      h.choose h.choose_spec
  · exact 0

lemma cylEv_apply (hk : 2 ≤ k) (hδ : 0 < δ)
    (v : cylGraph ι k r δ) {x : PlaneCoord} (hx : x ∈ r.strip) :
    cylEv r hk hδ x v = cylFn v x := by
  unfold cylEv
  split
  · rfl
  · contradiction

abbrev EndH (ι : Type) [Fintype ι] (k : ℕ) (δ : ℝ) :=
  ↥(cylGraph ι k PieceKind.bubbleEnd.region δ)

def decay (ι : Type) [Fintype ι] (k : ℕ) (δ : ℝ) :
    Submodule ℝ (EndH ι k δ) where
  carrier := {v | ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : PlaneCoord, 0 < y 1 →
    R ≤ y 1 → ‖cylFn v y‖ < ε}
  zero_mem' := by
    intro ε hε
    refine ⟨0,fun y hy _ => ?_⟩
    have h := cylFn_smul (0 : ℝ) (0 : EndH ι k δ) (x := y) hy
    simp only [zero_smul] at h
    rwa [h,norm_zero]
  add_mem' := by
    intro a b ha hb ε hε
    obtain ⟨R,hR⟩ := ha (ε/2) (half_pos hε)
    obtain ⟨S,hS⟩ := hb (ε/2) (half_pos hε)
    refine ⟨max R S,fun y hy h => ?_⟩
    rw [cylFn_add a b (x := y) hy]
    exact (norm_add_le _ _).trans_lt (by
      linarith [hR y hy (max_le_iff.mp h).1,hS y hy (max_le_iff.mp h).2])
  smul_mem' := by
    intro t a ha ε hε
    obtain ⟨R,hR⟩ := ha (ε/(‖t‖+1)) (by positivity)
    refine ⟨R,fun y hy h => ?_⟩
    rw [cylFn_smul t a (x := y) hy,norm_smul]
    have he := (lt_div_iff₀ (by positivity : 0 < ‖t‖+1)).mp (hR y hy h)
    nlinarith [norm_nonneg (cylFn a y)]

lemma decayClosed (hk : 2 ≤ k) (hδ : 0 < δ) :
    IsClosed (decay ι k δ : Set (EndH ι k δ)) := by
  obtain ⟨C,hC,hb⟩ := bandBound (ι := ι) PieceKind.bubbleEnd.region hk hδ zero_lt_one
  apply isClosed_of_closure_subset
  intro v hv ε hε
  obtain ⟨u,hu,hd⟩ := Metric.mem_closure_iff.mp hv (ε/2 / (C+1)) (by positivity)
  obtain ⟨R,hR⟩ := hu (ε/2) (half_pos hε)
  refine ⟨max 1 R,fun y hy h => ?_⟩
  have h0 : |redPeriod y 0| ≤ 1 := by
    rw [redPeriod_zero, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  have hs : Metric.ball (redPeriod y) 1 ⊆ PieceKind.bubbleEnd.region.strip := by
    intro z hz
    have h1 := (coordDist z (redPeriod y) 1).trans_lt (Metric.mem_ball.mp hz)
    rw [redPeriod_one] at h1
    change 0 < z 1
    linarith [(abs_lt.mp h1).1,(max_le_iff.mp h).1]
  have he := hb _ h0 hs (v-u)
  rw [cylPeriodic (v-u) (x := y) hy,← cylEv_apply hk hδ (v-u) (x := y) hy,
    map_sub,cylEv_apply hk hδ v (x := y) hy,cylEv_apply hk hδ u (x := y) hy] at he
  rw [dist_eq_norm] at hd
  have he' := (lt_div_iff₀ (by positivity : 0 < C+1)).mp hd
  have h₁ := hR y hy (max_le_iff.mp h).2
  have h₂ := norm_sub_norm_le (cylFn v y) (cylFn u y)
  nlinarith [norm_nonneg (v-u)]
end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
