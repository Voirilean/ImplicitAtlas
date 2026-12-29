import ImplicitAtlas.Specs.Full.EL.FloerGluingPathDeformSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Geom.WeightLift
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy.DyadicConcat
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy.LocalTransport
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index.InterpHJ
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform.PathInterp2
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Basic

/-!
# Synchronized `(H, J)`-path deformation geometry for Floer–Hofer gluing

Proves `XT3_FA2_HOFER_GLUE_NAT_PATH_GEOM` (`FloerPathDeformGeomStep`):
given matching pairs `(m₁, m₂)` and `(m₁', m₂')` with fixed maps `m₁.stage.map = m₁'.stage.map`
and `m₂.stage.map = m₂'.stage.map`, constructs a tube `A : FloerTube q`, synchronized
`FloerTransport`/`FloerDataFamily` pairs `(t₁, F₁)` and `(t₂, F₂)`, a threshold `L_geom`, and
for every `L ≥ L_geom` pregluing diagrams `d₀, d₁` with synchronized glued transport `(t₃, F₃)`
sharing the exact same weight function, fixed maps, matching paths, and shifted `(H, J)` data
on `x ≥ 0` and `x ≤ 0`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Geom

open Set Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm

/-! ### 1. Exact-parameterization constant-weight realization via balanced dyadic bisection -/

private theorem modelAt_exists {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    (a : FloerStage T p q k δ R) :
    ∃ m : FloerModelledDatum T p q k δ, m.stage.path = a.path ∧ m.stage.map = a.map := by
  obtain ⟨W, Y, _, _, _, _, _, _, _, ms, mt, _⟩ :=
    FloerDerivative.existence a.includeData.1
  obtain ⟨hW, hY, D, hD, hFred⟩ := FloerDerivative.onModels a.includeData.1 W Y ms mt
  exact ⟨{
    R := R
    stage := a
    W := W
    Y := Y
    completeW := hW
    completeY := hY
    op := D
    src := ms
    tgt := mt
    models := hD
    fredholm := hFred }, rfl, rfl⟩

private def modelAt {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    (a : FloerStage T p q k δ R) :
    { m : FloerModelledDatum T p q k δ // m.stage.path = a.path ∧ m.stage.map = a.map } :=
  ⟨Classical.choose (modelAt_exists a), Classical.choose_spec (modelAt_exists a)⟩

private theorem castTransportRightRealizes {T : FloerTarget} {p q : FloerEnd T} {k : ℕ}
    {δ : ℝ} {R : ℕ} {m₀ m₁ m₁' : FloerModelledDatum T p q k δ}
    (h1 : m₁ = m₁') (t : FloerTransport m₀ m₁)
    {γ : unitInterval → FloerStage T p q k δ R}
    (hr : FloerTransportRealizesStagePath t γ) :
    ∃ t' : FloerTransport m₀ m₁', FloerTransportRealizesStagePath t' γ := by
  subst h1
  exact ⟨t, hr⟩

/-- Any continuous stage curve `γ : unitInterval → FloerStage T a b k δ' R` connecting `m₀` to
`m₁` is realized with exact parameterization `s ↦ γ s` by a constant-weight `FloerTransport`. -/
private theorem exists_realizing_transport {T : FloerTarget} {a b : FloerEnd T} {k : ℕ}
    {δ' : ℝ} {R : ℕ} (m₀ m₁ : FloerModelledDatum T a b k δ')
    (γ : unitInterval → FloerStage T a b k δ' R)
    (hγ : @Continuous unitInterval (FloerStage T a b k δ' R) inferInstance
      (FloerStage.standard T a b k δ' R) γ)
    (h0p : (γ 0).path = m₀.stage.path) (h0m : (γ 0).map = m₀.stage.map)
    (h1p : (γ 1).path = m₁.stage.path) (h1m : (γ 1).map = m₁.stage.map) :
    ∃ t : FloerTransport m₀ m₁, FloerTransportRealizesStagePath t γ := by
  letI : TopologicalSpace (FloerParameterFiber T a b k δ') := FloerOperatorTopology T a b k δ'
  have hγ_fib : Continuous (fun s : unitInterval => (γ s).includeData) := by
    letI := FloerStage.standard T a b k δ' R
    exact FloerStage.continuous_includeData.comp hγ
  have hcov : ∀ z : unitInterval × unitInterval,
      ∃ U : Set (unitInterval × unitInterval), IsOpen U ∧ z ∈ U ∧
        ∃ (a_stage : FloerStage T a b k δ' R) (V : Set (FloerParameterFiber T a b k δ')),
          IsOpen V ∧ a_stage.includeData ∈ V ∧
          Nonempty (FloerGeometricTrivialization a_stage.includeData V) ∧
          ∀ w ∈ U, (γ w.2).includeData ∈ V := by
    intro z
    obtain ⟨V, hVopen, hzV, ⟨g⟩⟩ := Trivialization.proved T a b k δ' (γ z.2).includeData
    exact ⟨(fun w : unitInterval × unitInterval => (γ w.2).includeData) ⁻¹' V,
      hVopen.preimage (hγ_fib.comp continuous_snd), hzV,
      γ z.2, V, hVopen, hzV, ⟨g⟩, fun _ hw => hw⟩
  obtain ⟨n, hgrid⟩ := grid_lebesgue_dyadic hcov
  let mv : ℕ → FloerModelledDatum T a b k δ' := fun j =>
    if j = 0 then m₀ else if j = pow2 n then m₁ else (modelAt (γ (gridPt n j))).1
  have hmv0 : mv 0 = m₀ := rfl
  have hmvN : mv (pow2 n) = m₁ := by
    have hne : pow2 n ≠ 0 := (pow2_pos n).ne'
    simp only [mv, if_neg hne, ↓reduceIte]
  have hmv : ∀ j, j ≤ pow2 n →
      (mv j).stage.path = (γ (gridPt n j)).path ∧
      (mv j).stage.map = (γ (gridPt n j)).map := by
    intro j _
    by_cases hj0 : j = 0
    · subst hj0
      rw [hmv0, gridPt_zero]
      exact ⟨h0p.symm, h0m.symm⟩
    · by_cases hjN : j = pow2 n
      · subst hjN
        rw [hmvN, gridPt_last]
        exact ⟨h1p.symm, h1m.symm⟩
      · have hmv_eq : mv j = (modelAt (γ (gridPt n j))).1 := by
          simp only [mv, if_neg hj0, if_neg hjN]
        rw [hmv_eq]
        exact (modelAt (γ (gridPt n j))).2
  have hEdgeEx : ∀ j (hj : j < pow2 n),
      ∃ t : FloerTransport (mv j) (mv (j + 1)),
        FloerTransportRealizesStagePath t
          (fun τ => γ (segPt (gridPt n j) (gridPt n (j + 1)) τ)) := by
    intro j hj
    obtain ⟨U, _, ⟨a_stage, V, hVopen, haV, ⟨g⟩, hUV⟩, hsubU⟩ := hgrid 0 j (pow2_pos n) hj
    let td := mkTrivOpData a_stage V hVopen haV g
    let η : unitInterval → FloerStage T a b k δ' R :=
      fun τ => γ (segPt (gridPt n j) (gridPt n (j + 1)) τ)
    have hηC : @Continuous unitInterval (FloerStage T a b k δ' R) inferInstance
        (FloerStage.standard T a b k δ' R) η := by
      letI := FloerStage.standard T a b k δ' R
      exact hγ.comp (continuous_segPt _ _)
    have hηV : ∀ τ : unitInterval, (η τ).includeData ∈ V := fun τ =>
      hUV (dyadicSquare n 0 j (0, τ)) (hsubU (0, τ))
    have hp0 : (η 0).path = (mv j).stage.path := by
      dsimp only [η]; rw [segPt_zero]; exact (hmv j (Nat.le_of_lt hj)).1.symm
    have hm0 : (η 0).map = (mv j).stage.map := by
      dsimp only [η]; rw [segPt_zero]; exact (hmv j (Nat.le_of_lt hj)).2.symm
    have hp1 : (η 1).path = (mv (j + 1)).stage.path := by
      dsimp only [η]; rw [segPt_one]; exact (hmv (j + 1) hj).1.symm
    have hm1 : (η 1).map = (mv (j + 1)).stage.map := by
      dsimp only [η]; rw [segPt_one]; exact (hmv (j + 1) hj).2.symm
    have h0V : (mv j).stage.includeData ∈ V := by
      rw [← includeData_eq_of_path_map (η 0) (mv j).stage hp0 hm0]; exact hηV 0
    have h1V : (mv (j + 1)).stage.includeData ∈ V := by
      rw [← includeData_eq_of_path_map (η 1) (mv (j + 1)).stage hp1 hm1]; exact hηV 1
    let v₀ := mkVertexInTriv td (mv j) h0V
    let v₁ := mkVertexInTriv td (mv (j + 1)) h1V
    exact ⟨localEdgeTransport td v₀ v₁ η hηC hηV hp0 hm0 hp1 hm1,
      localEdgeTransport_realizes td v₀ v₁ η hηC hηV hp0 hm0 hp1 hm1⟩
  choose edge hedge using hEdgeEx
  obtain ⟨_, _, _, h₀, _, _⟩ := DeterminantFamily.determinantFamilyAnalysis
  obtain ⟨t', ht'_real, _⟩ := dyadicConcat h₀ n γ mv edge hedge
  exact castTransportRightRealizes hmvN t' ht'_real

/-! ### 2. Lifting `interpPath` from `(m₀, m₁)` to `(t, F)` with exact stage/weight formulas -/

private theorem lift_interpPath {T : FloerTarget} {a b : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    (hδ' : 0 < δ') (hlt : δ' < δ)
    (m₀ m₁ : FloerModelledDatum T a b k δ)
    (hmap : m₀.stage.map = m₁.stage.map)
    (hadm : ∀ t ∈ Icc (0 : ℝ) 1, (interpPath m₀.stage.path m₁.stage.path t).admissible k δ') :
    Nonempty (Σ' (t : FloerTransport m₀ m₁)
        (F : FloerDataFamily m₀ m₁ t.W t.Y t.entry t.exit t.entry' t.exit'
          (fun s => (t.path s).1)),
      (∀ u : unitInterval, F.weight u =
        if (u : ℝ) ≤ 1 / 3 then δ' + (seg1 u : ℝ) * (δ - δ')
        else if (u : ℝ) ≤ 2 / 3 then δ'
        else δ' + (seg3 u : ℝ) * (δ - δ')) ∧
      (∀ u : unitInterval, (F.stage u).path =
        if (u : ℝ) ≤ 1 / 3 then m₀.stage.path
        else if (u : ℝ) ≤ 2 / 3 then interpPath m₀.stage.path m₁.stage.path (seg2 u : ℝ)
        else m₁.stage.path) ∧
      (∀ u : unitInterval, (F.stage u).map = m₀.stage.map)) := by
  let R : ℕ := max m₀.R m₁.R
  have hleft₀ : ∀ s : ℝ, s ≤ -(R : ℝ) →
      m₀.stage.path.H s = b.H ∧ m₀.stage.path.J s = m₀.stage.path.minus := fun s hs =>
    m₀.stage.left s (le_trans hs (neg_le_neg (Nat.cast_le.mpr (le_max_left m₀.R m₁.R))))
  have hright₀ : ∀ s : ℝ, (R : ℝ) ≤ s →
      m₀.stage.path.H s = a.H ∧ m₀.stage.path.J s = m₀.stage.path.plus := fun s hs =>
    m₀.stage.right s (le_trans (Nat.cast_le.mpr (le_max_left m₀.R m₁.R)) hs)
  have hleft₁ : ∀ s : ℝ, s ≤ -(R : ℝ) →
      m₁.stage.path.H s = b.H ∧ m₁.stage.path.J s = m₁.stage.path.minus := fun s hs =>
    m₁.stage.left s (le_trans hs (neg_le_neg (Nat.cast_le.mpr (le_max_right m₀.R m₁.R))))
  have hright₁ : ∀ s : ℝ, (R : ℝ) ≤ s →
      m₁.stage.path.H s = a.H ∧ m₁.stage.path.J s = m₁.stage.path.plus := fun s hs =>
    m₁.stage.right s (le_trans (Nat.cast_le.mpr (le_max_right m₀.R m₁.R)) hs)
  have hUw : m₀.stage.map.weighted k δ' := weighted_shrink m₀.stage.weighted hlt.le
  let γ : unitInterval → FloerStage T a b k δ' R := fun t =>
    FloerStage.mk (interpPath m₀.stage.path m₁.stage.path t.1) (hadm t.1 t.2) m₀.stage.map hUw
      (interpPath_left m₀.stage.path m₁.stage.path hleft₀ hleft₁ t.1)
      (interpPath_right m₀.stage.path m₁.stage.path hright₀ hright₁ t.1)
  have hγ : @Continuous unitInterval (FloerStage T a b k δ' R) inferInstance
      (FloerStage.standard T a b k δ' R) γ :=
    continuous_stage_of_interpPath m₀.stage.path m₁.stage.path
      hleft₀ hright₀ hleft₁ hright₁ hadm m₀.stage.map hUw
  have hγ0p : (γ 0).path = m₀.stage.path := interpPath_zero m₀.stage.path m₁.stage.path
  have hγ1p : (γ 1).path = m₁.stage.path := interpPath_one m₀.stage.path m₁.stage.path
  let m₀_lo := (modelAt (γ 0)).1
  let m₁_lo := (modelAt (γ 1)).1
  have hm₀p : m₀_lo.stage.path = m₀.stage.path := (modelAt (γ 0)).2.1.trans hγ0p
  have hm₀m : m₀_lo.stage.map = m₀.stage.map := (modelAt (γ 0)).2.2
  have hm₁p : m₁_lo.stage.path = m₁.stage.path := (modelAt (γ 1)).2.1.trans hγ1p
  have hm₁m : m₁_lo.stage.map = m₁.stage.map := (modelAt (γ 1)).2.2.trans hmap
  obtain ⟨t_lo, F_lo, hw_lo, hs_lo⟩ := exists_realizing_transport m₀_lo m₁_lo γ hγ
    (modelAt (γ 0)).2.1.symm (modelAt (γ 0)).2.2.symm
    (modelAt (γ 1)).2.1.symm (modelAt (γ 1)).2.2.symm
  obtain ⟨⟨t_hi, F_hi, hw_hi, hp_hi, hm_hi⟩⟩ :=
    liftWeightFamily hδ' hlt m₀ m₁ m₀_lo m₁_lo hm₀p hm₀m hm₁p hm₁m t_lo F_lo
  refine ⟨⟨t_hi, F_hi, ?_, ?_, ?_⟩⟩
  · intro u
    rw [hw_hi u]
    split_ifs
    · rfl
    · exact hw_lo (seg2 u)
    · rfl
  · intro u
    rw [hp_hi u]
    split_ifs
    · rfl
    · exact (hs_lo (seg2 u)).1
    · rfl
  · intro u
    rw [hm_hi u]
    split_ifs
    · rfl
    · exact (hs_lo (seg2 u)).2
    · exact hmap.symm

/-! ### 3. Pregluing compatibility lemmas for `interpPath` -/

private theorem interpPath_matches {T : FloerTarget} {p q r : FloerEnd T}
    (P₁₀ P₁₁ : FloerCylinderPath T p q) (P₂₀ P₂₁ : FloerCylinderPath T q r)
    (h₀ : P₁₀.matches P₂₀) (h₁ : P₁₁.matches P₂₁) (t : ℝ) :
    (interpPath P₁₀ P₁₁ t).matches (interpPath P₂₀ P₂₁ t) := by
  unfold FloerCylinderPath.matches at h₀ h₁ ⊢
  apply almostComplexStructure_ext'
  change interpJEndo t P₁₀.minus P₁₁.minus = interpJEndo t P₂₀.plus P₂₁.plus
  rw [h₀, h₁]

private theorem glued_ends_eq_of_isPregluing {T : FloerTarget} {p q r : FloerEnd T}
    {k : ℕ} {δ : ℝ} {A : FloerTube q} {L : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {d : FloerGluingDiagram m₁ m₂} (hd : d.IsPregluing A L) :
    d.glued.stage.path.plus = m₁.stage.path.plus ∧
    d.glued.stage.path.minus = m₂.stage.path.minus := by
  have hL_le : L ≤ (Nat.ceil (max L 0) : ℝ) :=
    (le_max_left L 0).trans (Nat.le_ceil _)
  constructor
  · let R : ℕ := max d.glued.R (m₁.R + Nat.ceil (max L 0))
    have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
    have hRd : (d.glued.R : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
    have hRm₁ : (m₁.R : ℝ) ≤ (R : ℝ) - L := by
      have h1 : (m₁.R : ℝ) + (Nat.ceil (max L 0) : ℝ) ≤ (R : ℝ) := by
        exact_mod_cast le_max_right d.glued.R (m₁.R + Nat.ceil (max L 0))
      linarith
    have h1 : d.glued.stage.path.J (R : ℝ) = d.glued.stage.path.plus :=
      (d.glued.stage.right (R : ℝ) hRd).2
    have h2 : d.glued.stage.path.J (R : ℝ) = m₁.stage.path.J ((R : ℝ) - L) :=
      (hd.2.2.2.1 (R : ℝ) hR0).2
    have h3 : m₁.stage.path.J ((R : ℝ) - L) = m₁.stage.path.plus :=
      (m₁.stage.right ((R : ℝ) - L) hRm₁).2
    rw [← h1, h2, h3]
  · let R : ℕ := max d.glued.R (m₂.R + Nat.ceil (max L 0))
    have hR0 : -(R : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg R)
    have hRd : -(R : ℝ) ≤ -(d.glued.R : ℝ) := neg_le_neg (Nat.cast_le.mpr (le_max_left _ _))
    have hRm₂ : -(R : ℝ) + L ≤ -(m₂.R : ℝ) := by
      have h1 : (m₂.R : ℝ) + (Nat.ceil (max L 0) : ℝ) ≤ (R : ℝ) := by
        exact_mod_cast le_max_right d.glued.R (m₂.R + Nat.ceil (max L 0))
      linarith
    have h1 : d.glued.stage.path.J (-(R : ℝ)) = d.glued.stage.path.minus :=
      (d.glued.stage.left (-(R : ℝ)) hRd).2
    have h2 : d.glued.stage.path.J (-(R : ℝ)) = m₂.stage.path.J (-(R : ℝ) + L) :=
      (hd.2.2.2.2.1 (-(R : ℝ)) hR0).2
    have h3 : m₂.stage.path.J (-(R : ℝ) + L) = m₂.stage.path.minus :=
      (m₂.stage.left (-(R : ℝ) + L) hRm₂).2
    rw [← h1, h2, h3]

private theorem stage_map_eq_of_isPregluing {T : FloerTarget} {p q r : FloerEnd T}
    {k : ℕ} {δ : ℝ} {A : FloerTube q} {L : ℝ}
    {m₁ m₁' : FloerModelledDatum T p q k δ}
    {m₂ m₂' : FloerModelledDatum T q r k δ}
    (hm₁ : m₁.stage.map = m₁'.stage.map)
    (hm₂ : m₂.stage.map = m₂'.stage.map)
    {d₀ : FloerGluingDiagram m₁ m₂} {d₁ : FloerGluingDiagram m₁' m₂'}
    (hd₀ : d₀.IsPregluing A L) (hd₁ : d₁.IsPregluing A L) :
    d₀.glued.stage.map = d₁.glued.stage.map := by
  have hu : d₀.glued.stage.map.u = d₁.glued.stage.map.u := by
    refine ContinuousMap.ext fun z => ?_
    rcases z with ⟨t, s⟩
    by_cases h1 : 1 ≤ s
    · rw [hd₀.2.2.2.2.2.1 t s h1, hd₁.2.2.2.2.2.1 t s h1, hm₁]
    · by_cases h2 : s ≤ -1
      · rw [hd₀.2.2.2.2.2.2.1 t s h2, hd₁.2.2.2.2.2.2.1 t s h2, hm₂]
      · have habs : |s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [(hd₀.2.2.2.2.2.2.2 t s habs).2.2, (hd₁.2.2.2.2.2.2.2 t s habs).2.2, hm₁, hm₂]
  cases h0 : d₀.glued.stage.map
  cases h1 : d₁.glued.stage.map
  simp only [h0, h1] at hu
  subst hu
  rfl

private theorem interpPath_glued_nonneg {T : FloerTarget} {p q r : FloerEnd T}
    {k : ℕ} {δ : ℝ} {A : FloerTube q} {L : ℝ}
    {m₁ m₁' : FloerModelledDatum T p q k δ}
    {m₂ m₂' : FloerModelledDatum T q r k δ}
    {d₀ : FloerGluingDiagram m₁ m₂} {d₁ : FloerGluingDiagram m₁' m₂'}
    (hd₀ : d₀.IsPregluing A L) (hd₁ : d₁.IsPregluing A L)
    (t x : ℝ) (hx : 0 ≤ x) :
    (interpPath d₀.glued.stage.path d₁.glued.stage.path t).H x =
      (interpPath m₁.stage.path m₁'.stage.path t).H (x - L) ∧
    (interpPath d₀.glued.stage.path d₁.glued.stage.path t).J x =
      (interpPath m₁.stage.path m₁'.stage.path t).J (x - L) := by
  have h0 := hd₀.2.2.2.1 x hx
  have h1 := hd₁.2.2.2.1 x hx
  constructor
  · funext θ y
    change (1 - Real.smoothTransition t) * d₀.glued.stage.path.H x θ y +
        Real.smoothTransition t * d₁.glued.stage.path.H x θ y =
      (1 - Real.smoothTransition t) * m₁.stage.path.H (x - L) θ y +
        Real.smoothTransition t * m₁'.stage.path.H (x - L) θ y
    rw [h0.1, h1.1]
  · apply almostComplexStructure_ext'
    change interpJEndo t (d₀.glued.stage.path.J x) (d₁.glued.stage.path.J x) =
      interpJEndo t (m₁.stage.path.J (x - L)) (m₁'.stage.path.J (x - L))
    rw [h0.2, h1.2]

private theorem interpPath_glued_nonpos {T : FloerTarget} {p q r : FloerEnd T}
    {k : ℕ} {δ : ℝ} {A : FloerTube q} {L : ℝ}
    {m₁ m₁' : FloerModelledDatum T p q k δ}
    {m₂ m₂' : FloerModelledDatum T q r k δ}
    {d₀ : FloerGluingDiagram m₁ m₂} {d₁ : FloerGluingDiagram m₁' m₂'}
    (hd₀ : d₀.IsPregluing A L) (hd₁ : d₁.IsPregluing A L)
    (t x : ℝ) (hx : x ≤ 0) :
    (interpPath d₀.glued.stage.path d₁.glued.stage.path t).H x =
      (interpPath m₂.stage.path m₂'.stage.path t).H (x + L) ∧
    (interpPath d₀.glued.stage.path d₁.glued.stage.path t).J x =
      (interpPath m₂.stage.path m₂'.stage.path t).J (x + L) := by
  have h0 := hd₀.2.2.2.2.1 x hx
  have h1 := hd₁.2.2.2.2.1 x hx
  constructor
  · funext θ y
    change (1 - Real.smoothTransition t) * d₀.glued.stage.path.H x θ y +
        Real.smoothTransition t * d₁.glued.stage.path.H x θ y =
      (1 - Real.smoothTransition t) * m₂.stage.path.H (x + L) θ y +
        Real.smoothTransition t * m₂'.stage.path.H (x + L) θ y
    rw [h0.1, h1.1]
  · apply almostComplexStructure_ext'
    change interpJEndo t (d₀.glued.stage.path.J x) (d₁.glued.stage.path.J x) =
      interpJEndo t (m₂.stage.path.J (x + L)) (m₂'.stage.path.J (x + L))
    rw [h0.2, h1.2]

/-! ### 4. Main target theorem -/

theorem proved : FloerPathDeformGeomStep := by
  intro hPreglue T p q r k δ m₁ m₁' m₂ m₂' hm hm' hmap₁ hmap₂ _ _ _ _
  obtain ⟨A⟩ := FloerEndMap.floerTubeAnalysis.1 T q
  obtain ⟨δ₁', hδ₁'_pos, _, hδ₁'_adm⟩ :=
    exists_uniform_admissible_weight m₁.stage.path m₁'.stage.path m₁.stage.small
  obtain ⟨δ₂', hδ₂'_pos, _, hδ₂'_adm⟩ :=
    exists_uniform_admissible_weight m₂.stage.path m₂'.stage.path m₂.stage.small
  have hδ_pos : 0 < δ := m₁.stage.small.2.1
  let δ' : ℝ := min (δ / 2) (min δ₁' δ₂')
  have hδ'_pos : 0 < δ' :=
    lt_min (half_pos hδ_pos) (lt_min hδ₁'_pos hδ₂'_pos)
  have hδ'_lt : δ' < δ :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hδ'_le₁ : δ' ≤ δ₁' := (min_le_right _ _).trans (min_le_left _ _)
  have hδ'_le₂ : δ' ≤ δ₂' := (min_le_right _ _).trans (min_le_right _ _)
  have hadm₁ : ∀ t ∈ Icc (0 : ℝ) 1,
      (interpPath m₁.stage.path m₁'.stage.path t).admissible k δ' := fun t ht =>
    (interpPath m₁.stage.path m₁'.stage.path t).shrink
      (hδ₁'_adm t ht) hδ'_pos hδ'_le₁
  have hadm₂ : ∀ t ∈ Icc (0 : ℝ) 1,
      (interpPath m₂.stage.path m₂'.stage.path t).admissible k δ' := fun t ht =>
    (interpPath m₂.stage.path m₂'.stage.path t).shrink
      (hδ₂'_adm t ht) hδ'_pos hδ'_le₂
  obtain ⟨⟨t₁, F₁, hw₁, hp₁, hfm₁⟩⟩ :=
    lift_interpPath hδ'_pos hδ'_lt m₁ m₁' hmap₁ hadm₁
  obtain ⟨⟨t₂, F₂, hw₂, hp₂, hfm₂⟩⟩ :=
    lift_interpPath hδ'_pos hδ'_lt m₂ m₂' hmap₂ hadm₂
  obtain ⟨L₀, hL₀⟩ := hPreglue.1 m₁ m₂ hm A
  obtain ⟨L₁, hL₁⟩ := hPreglue.1 m₁' m₂' hm' A
  refine ⟨{
    A := A
    t₁ := t₁
    t₂ := t₂
    F₁ := F₁
    F₂ := F₂
    weight_eq := fun s => (hw₁ s).trans (hw₂ s).symm
    path_matches := fun s => by
      rw [hp₁ s, hp₂ s]
      split_ifs
      · exact hm
      · exact interpPath_matches m₁.stage.path m₁'.stage.path m₂.stage.path m₂'.stage.path
          hm hm' (seg2 s : ℝ)
      · exact hm'
    map₁_const := hfm₁
    map₂_const := hfm₂
    L_geom := max L₀ L₁
    gluedData := fun L hL => by
      have hEx : Nonempty (Σ' (d₀ : FloerGluingDiagram m₁ m₂)
          (d₁ : FloerGluingDiagram m₁' m₂')
          (t₃ : FloerTransport d₀.glued d₁.glued)
          (F₃ : FloerDataFamily d₀.glued d₁.glued t₃.W t₃.Y
            t₃.entry t₃.exit t₃.entry' t₃.exit' (fun s => (t₃.path s).1)),
        d₀.IsPregluing A L ∧ d₀.L2Sub = ⊤ ∧
        d₁.IsPregluing A L ∧ d₁.L2Sub = ⊤ ∧
        (∀ s : unitInterval, F₃.weight s = F₁.weight s) ∧
        (∀ s : unitInterval, (F₃.stage s).map = d₀.glued.stage.map) ∧
        (∀ (s : unitInterval) (x : ℝ), 0 ≤ x →
          (F₃.stage s).path.H x = (F₁.stage s).path.H (x - L) ∧
          (F₃.stage s).path.J x = (F₁.stage s).path.J (x - L)) ∧
        (∀ (s : unitInterval) (x : ℝ), x ≤ 0 →
          (F₃.stage s).path.H x = (F₂.stage s).path.H (x + L) ∧
          (F₃.stage s).path.J x = (F₂.stage s).path.J (x + L))) := by
        obtain ⟨d₀, hd₀, hd₀_top⟩ := hL₀ L (le_trans (le_max_left L₀ L₁) hL)
        obtain ⟨d₁, hd₁, hd₁_top⟩ := hL₁ L (le_trans (le_max_right L₀ L₁) hL)
        have hmap₃ : d₀.glued.stage.map = d₁.glued.stage.map :=
          stage_map_eq_of_isPregluing hmap₁ hmap₂ hd₀ hd₁
        have hends₀ := glued_ends_eq_of_isPregluing hd₀
        have hends₁ := glued_ends_eq_of_isPregluing hd₁
        have hadm₃ : ∀ t ∈ Icc (0 : ℝ) 1,
            (interpPath d₀.glued.stage.path d₁.glued.stage.path t).admissible k δ' := by
          intro t ht
          have hplus : (interpPath d₀.glued.stage.path d₁.glued.stage.path t).plus =
              (interpPath m₁.stage.path m₁'.stage.path t).plus := by
            apply almostComplexStructure_ext'
            change interpJEndo t d₀.glued.stage.path.plus d₁.glued.stage.path.plus =
              interpJEndo t m₁.stage.path.plus m₁'.stage.path.plus
            rw [hends₀.1, hends₁.1]
          have hminus : (interpPath d₀.glued.stage.path d₁.glued.stage.path t).minus =
              (interpPath m₂.stage.path m₂'.stage.path t).minus := by
            apply almostComplexStructure_ext'
            change interpJEndo t d₀.glued.stage.path.minus d₁.glued.stage.path.minus =
              interpJEndo t m₂.stage.path.minus m₂'.stage.path.minus
            rw [hends₀.2, hends₁.2]
          exact ⟨(hadm₁ t ht).1, (hadm₁ t ht).2.1, (hadm₁ t ht).2.2.1,
            by rw [hminus]; exact (hadm₂ t ht).2.2.2.1,
            by rw [hplus]; exact (hadm₁ t ht).2.2.2.2⟩
        obtain ⟨⟨t₃, F₃, hw₃, hp₃, hfm₃⟩⟩ :=
          lift_interpPath hδ'_pos hδ'_lt d₀.glued d₁.glued hmap₃ hadm₃
        refine ⟨⟨d₀, d₁, t₃, F₃, hd₀, hd₀_top, hd₁, hd₁_top, ?_, hfm₃, ?_, ?_⟩⟩
        · intro s
          exact (hw₃ s).trans (hw₁ s).symm
        · intro s x hx
          rw [hp₃ s, hp₁ s]
          split_ifs
          · exact hd₀.2.2.2.1 x hx
          · exact interpPath_glued_nonneg hd₀ hd₁ (seg2 s : ℝ) x hx
          · exact hd₁.2.2.2.1 x hx
        · intro s x hx
          rw [hp₃ s, hp₂ s]
          split_ifs
          · exact hd₀.2.2.2.2.1 x hx
          · exact interpPath_glued_nonpos hd₀ hd₁ (seg2 s : ℝ) x hx
          · exact hd₁.2.2.2.2.1 x hx
      exact Classical.choice hEx }⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Geom
end
