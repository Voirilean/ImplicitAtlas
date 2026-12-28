import ImplicitAtlas.Specs.Full.XP.HoferLocalUnitaryReplacement
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy.DyadicConcat
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy.LocalTransport

/-!
# Two-parameter homotopy invariance of constant-weight Floer stage loops

Proves `XT3_FA2_HOFER_LOCAL_FH93_LOOP_UNITARY_HOMOTOPY` ([FH93, Theorem 2] /
Pardon arXiv:1309.2370v6 §C.13.2, split sub-card 3):
given `FloerSameStageTransportEq` and a continuous two-parameter homotopy
`Γ : unitInterval × unitInterval → FloerStage T p q k δ R` fixing both endpoints at `m.stage`,
there exist constant-weight transports `t₀, t₁ : FloerTransport m m` realizing `Γ(0, ·)` and
`Γ(1, ·)` with `t₀.orientation h = t₁.orientation h`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity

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

/-- Two constant-weight realizations of the same stage path have equal orientations under
`FloerSameStageTransportEq`. -/
private theorem orientation_eq_of_realizes {h : PathLifting}
    (hSame : FloerSameStageTransportEq h)
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    {m₁ m₂ : FloerModelledDatum T p q k δ}
    {t₁ t₂ : FloerTransport m₁ m₂}
    {γ : unitInterval → FloerStage T p q k δ R}
    (h₁ : FloerTransportRealizesStagePath t₁ γ)
    (h₂ : FloerTransportRealizesStagePath t₂ γ) :
    t₁.orientation h = t₂.orientation h := by
  obtain ⟨F₁, hw₁, hs₁⟩ := h₁
  obtain ⟨F₂, hw₂, hs₂⟩ := h₂
  exact hSame T p q k δ m₁ m₂ t₁ t₂ F₁ F₂ hw₁ hw₂
    (fun s => ⟨(hs₁ s).1.trans (hs₂ s).1.symm, (hs₁ s).2.trans (hs₂ s).2.symm⟩)

/-- Local data attached to a single dyadic subsquare `(i, j)`. -/
private structure SquareData {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    (Γ : unitInterval × unitInterval → FloerStage T p q k δ R)
    (n i j : ℕ) (mv : ℕ → ℕ → FloerModelledDatum T p q k δ) : Type 1 where
  tBot : FloerTransport (mv i j) (mv i (j + 1))
  tTop : FloerTransport (mv (i + 1) j) (mv (i + 1) (j + 1))
  tLeft : FloerTransport (mv i j) (mv (i + 1) j)
  tRight : FloerTransport (mv i (j + 1)) (mv (i + 1) (j + 1))
  hBot : FloerTransportRealizesStagePath tBot
    (fun τ => Γ (gridPt n i, segPt (gridPt n j) (gridPt n (j + 1)) τ))
  hTop : FloerTransportRealizesStagePath tTop
    (fun τ => Γ (gridPt n (i + 1), segPt (gridPt n j) (gridPt n (j + 1)) τ))
  hLeft : FloerTransportRealizesStagePath tLeft
    (fun τ => Γ (segPt (gridPt n i) (gridPt n (i + 1)) τ, gridPt n j))
  hRight : FloerTransportRealizesStagePath tRight
    (fun τ => Γ (segPt (gridPt n i) (gridPt n (i + 1)) τ, gridPt n (j + 1)))
  hComm : ∀ h : PathLifting,
    (tBot.orientation h).trans (tRight.orientation h) =
      (tLeft.orientation h).trans (tTop.orientation h)
  hLeftConst : ∀ (h : PathLifting) (hm0 : mv i j = mv (i + 1) j),
    (∀ τ, (Γ (segPt (gridPt n i) (gridPt n (i + 1)) τ, gridPt n j)).path = (mv i j).stage.path ∧
      (Γ (segPt (gridPt n i) (gridPt n (i + 1)) τ, gridPt n j)).map = (mv i j).stage.map) →
    tLeft.orientation h = idxEquiv FloerModelledDatum.orientation hm0
  hRightConst : ∀ (h : PathLifting) (hm1 : mv i (j + 1) = mv (i + 1) (j + 1)),
    (∀ τ, (Γ (segPt (gridPt n i) (gridPt n (i + 1)) τ, gridPt n (j + 1))).path =
        (mv i (j + 1)).stage.path ∧
      (Γ (segPt (gridPt n i) (gridPt n (i + 1)) τ, gridPt n (j + 1))).map =
        (mv i (j + 1)).stage.map) →
    tRight.orientation h = idxEquiv FloerModelledDatum.orientation hm1

private def mkSquareData {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    (Γ : unitInterval × unitInterval → FloerStage T p q k δ R)
    (hΓ : @Continuous (unitInterval × unitInterval) (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) Γ)
    (n i j : ℕ) (mv : ℕ → ℕ → FloerModelledDatum T p q k δ)
    (hmv : ∀ a b, a ≤ pow2 n → b ≤ pow2 n →
      (mv a b).stage.path = (Γ (gridPt n a, gridPt n b)).path ∧
      (mv a b).stage.map = (Γ (gridPt n a, gridPt n b)).map)
    (hi : i < pow2 n) (hj : j < pow2 n)
    (a_stage : FloerStage T p q k δ R)
    (V : Set (FloerParameterFiber T p q k δ))
    (hVopen : @IsOpen (FloerParameterFiber T p q k δ) (FloerOperatorTopology T p q k δ) V)
    (haV : a_stage.includeData ∈ V)
    (g : FloerGeometricTrivialization a_stage.includeData V)
    (hSV : ∀ z : unitInterval × unitInterval, (Γ (dyadicSquare n i j z)).includeData ∈ V) :
    SquareData Γ n i j mv := by
  let td := mkTrivOpData a_stage V hVopen haV g
  let S : unitInterval × unitInterval → FloerStage T p q k δ R := fun z => Γ (dyadicSquare n i j z)
  have hS : @Continuous (unitInterval × unitInterval) (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) S := by
    letI := FloerStage.standard T p q k δ R
    exact hΓ.comp (continuous_dyadicSquare n i j)
  have hS00 : S (0, 0) = Γ (gridPt n i, gridPt n j) := by
    simp only [S, dyadicSquare, segPt_zero]
  have hS01 : S (0, 1) = Γ (gridPt n i, gridPt n (j + 1)) := by
    simp only [S, dyadicSquare, segPt_zero, segPt_one]
  have hS10 : S (1, 0) = Γ (gridPt n (i + 1), gridPt n j) := by
    simp only [S, dyadicSquare, segPt_zero, segPt_one]
  have hS11 : S (1, 1) = Γ (gridPt n (i + 1), gridPt n (j + 1)) := by
    simp only [S, dyadicSquare, segPt_one]
  have hp00 : (S (0, 0)).path = (mv i j).stage.path := by
    rw [hS00]; exact (hmv i j (Nat.le_of_lt hi) (Nat.le_of_lt hj)).1.symm
  have hm00 : (S (0, 0)).map = (mv i j).stage.map := by
    rw [hS00]; exact (hmv i j (Nat.le_of_lt hi) (Nat.le_of_lt hj)).2.symm
  have hp01 : (S (0, 1)).path = (mv i (j + 1)).stage.path := by
    rw [hS01]; exact (hmv i (j + 1) (Nat.le_of_lt hi) hj).1.symm
  have hm01 : (S (0, 1)).map = (mv i (j + 1)).stage.map := by
    rw [hS01]; exact (hmv i (j + 1) (Nat.le_of_lt hi) hj).2.symm
  have hp10 : (S (1, 0)).path = (mv (i + 1) j).stage.path := by
    rw [hS10]; exact (hmv (i + 1) j hi (Nat.le_of_lt hj)).1.symm
  have hm10 : (S (1, 0)).map = (mv (i + 1) j).stage.map := by
    rw [hS10]; exact (hmv (i + 1) j hi (Nat.le_of_lt hj)).2.symm
  have hp11 : (S (1, 1)).path = (mv (i + 1) (j + 1)).stage.path := by
    rw [hS11]; exact (hmv (i + 1) (j + 1) hi hj).1.symm
  have hm11 : (S (1, 1)).map = (mv (i + 1) (j + 1)).stage.map := by
    rw [hS11]; exact (hmv (i + 1) (j + 1) hi hj).2.symm
  have h00V : (mv i j).stage.includeData ∈ V := by
    rw [← includeData_eq_of_path_map (S (0, 0)) (mv i j).stage hp00 hm00]; exact hSV (0, 0)
  have h01V : (mv i (j + 1)).stage.includeData ∈ V := by
    rw [← includeData_eq_of_path_map (S (0, 1)) (mv i (j + 1)).stage hp01 hm01]; exact hSV (0, 1)
  have h10V : (mv (i + 1) j).stage.includeData ∈ V := by
    rw [← includeData_eq_of_path_map (S (1, 0)) (mv (i + 1) j).stage hp10 hm10]; exact hSV (1, 0)
  have h11V : (mv (i + 1) (j + 1)).stage.includeData ∈ V := by
    rw [← includeData_eq_of_path_map (S (1, 1)) (mv (i + 1) (j + 1)).stage hp11 hm11]; exact hSV (1, 1)
  let v₀₀ := mkVertexInTriv td (mv i j) h00V
  let v₀₁ := mkVertexInTriv td (mv i (j + 1)) h01V
  let v₁₀ := mkVertexInTriv td (mv (i + 1) j) h10V
  let v₁₁ := mkVertexInTriv td (mv (i + 1) (j + 1)) h11V
  have hBotC : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) (fun τ => S (0, τ)) := by
    letI := FloerStage.standard T p q k δ R
    exact hS.comp (continuous_const.prod_mk continuous_id)
  have hTopC : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) (fun τ => S (1, τ)) := by
    letI := FloerStage.standard T p q k δ R
    exact hS.comp (continuous_const.prod_mk continuous_id)
  have hLeftC : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) (fun τ => S (τ, 0)) := by
    letI := FloerStage.standard T p q k δ R
    exact hS.comp (continuous_id.prod_mk continuous_const)
  have hRightC : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) (fun τ => S (τ, 1)) := by
    letI := FloerStage.standard T p q k δ R
    exact hS.comp (continuous_id.prod_mk continuous_const)
  have hBot_eq : (fun τ => S (0, τ)) =
      (fun τ => Γ (gridPt n i, segPt (gridPt n j) (gridPt n (j + 1)) τ)) := by
    funext τ; simp only [S, dyadicSquare, segPt_zero]
  have hTop_eq : (fun τ => S (1, τ)) =
      (fun τ => Γ (gridPt n (i + 1), segPt (gridPt n j) (gridPt n (j + 1)) τ)) := by
    funext τ; simp only [S, dyadicSquare, segPt_one]
  have hLeft_eq : (fun τ => S (τ, 0)) =
      (fun τ => Γ (segPt (gridPt n i) (gridPt n (i + 1)) τ, gridPt n j)) := by
    funext τ; simp only [S, dyadicSquare, segPt_zero]
  have hRight_eq : (fun τ => S (τ, 1)) =
      (fun τ => Γ (segPt (gridPt n i) (gridPt n (i + 1)) τ, gridPt n (j + 1))) := by
    funext τ; simp only [S, dyadicSquare, segPt_one]
  exact
    { tBot := localEdgeTransport td v₀₀ v₀₁ (fun τ => S (0, τ)) hBotC (fun τ => hSV (0, τ))
        hp00 hm00 hp01 hm01
      tTop := localEdgeTransport td v₁₀ v₁₁ (fun τ => S (1, τ)) hTopC (fun τ => hSV (1, τ))
        hp10 hm10 hp11 hm11
      tLeft := localEdgeTransport td v₀₀ v₁₀ (fun τ => S (τ, 0)) hLeftC (fun τ => hSV (τ, 0))
        hp00 hm00 hp10 hm10
      tRight := localEdgeTransport td v₀₁ v₁₁ (fun τ => S (τ, 1)) hRightC (fun τ => hSV (τ, 1))
        hp01 hm01 hp11 hm11
      hBot := by
        rw [← hBot_eq]
        exact localEdgeTransport_realizes td v₀₀ v₀₁ (fun τ => S (0, τ)) hBotC (fun τ => hSV (0, τ))
          hp00 hm00 hp01 hm01
      hTop := by
        rw [← hTop_eq]
        exact localEdgeTransport_realizes td v₁₀ v₁₁ (fun τ => S (1, τ)) hTopC (fun τ => hSV (1, τ))
          hp10 hm10 hp11 hm11
      hLeft := by
        rw [← hLeft_eq]
        exact localEdgeTransport_realizes td v₀₀ v₁₀ (fun τ => S (τ, 0)) hLeftC (fun τ => hSV (τ, 0))
          hp00 hm00 hp10 hm10
      hRight := by
        rw [← hRight_eq]
        exact localEdgeTransport_realizes td v₀₁ v₁₁ (fun τ => S (τ, 1)) hRightC (fun τ => hSV (τ, 1))
          hp01 hm01 hp11 hm11
      hComm := fun h =>
        localSquare_comm h td S hS hSV v₀₀ v₀₁ v₁₀ v₁₁ hp00 hm00 hp01 hm01 hp10 hm10 hp11 hm11
      hLeftConst := fun h hm0 hconst => by
        have hconst' : ∀ τ, (S (τ, 0)).path = (mv i j).stage.path ∧
            (S (τ, 0)).map = (mv i j).stage.map := by
          intro τ; rw [congrFun hLeft_eq τ]; exact hconst τ
        generalize hmv1 : mv (i + 1) j = m' at hm0 h10V hp10 hm10 v₁₀ ⊢
        subst hm0
        have hv : v₁₀ = v₀₀ := rfl
        rw [hv]
        exact localConstEdge_orientation h td v₀₀ (fun τ => S (τ, 0)) hLeftC
          (fun τ => hSV (τ, 0)) hconst'
      hRightConst := fun h hm1 hconst => by
        have hconst' : ∀ τ, (S (τ, 1)).path = (mv i (j + 1)).stage.path ∧
            (S (τ, 1)).map = (mv i (j + 1)).stage.map := by
          intro τ; rw [congrFun hRight_eq τ]; exact hconst τ
        generalize hmv1 : mv (i + 1) (j + 1) = m' at hm1 h11V hp11 hm11 v₁₁ ⊢
        subst hm1
        have hv : v₁₁ = v₀₁ := rfl
        rw [hv]
        exact localConstEdge_orientation h td v₀₁ (fun τ => S (τ, 1)) hRightC
          (fun τ => hSV (τ, 1)) hconst' }

private def castTransportEnds {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    (h : PathLifting) {a b m : FloerModelledDatum T p q k δ}
    (ha : a = m) (hb : b = m) (t : FloerTransport a b) :
    { t' : FloerTransport m m //
      (∀ γ : unitInterval → FloerStage T p q k δ R,
        FloerTransportRealizesStagePath t γ → FloerTransportRealizesStagePath t' γ) ∧
      t'.orientation h =
        (idxEquiv FloerModelledDatum.orientation ha.symm).trans
          ((t.orientation h).trans (idxEquiv FloerModelledDatum.orientation hb)) } := by
  subst ha; subst hb
  exact ⟨t, fun _ hr => hr, LinearEquiv.ext fun _ => rfl⟩

/-- Target theorem for `XT3_FA2_HOFER_LOCAL_FH93_LOOP_UNITARY_HOMOTOPY`. -/
theorem proved :
    (∀ h : FamilyDet.PathLifting, FloerSameStageTransportEq h) →
    ∀ h : FamilyDet.PathLifting, FloerStageLoopHomotopyInvariance h := by
  intro hSameAll h T p q k δ R m Γ hΓ hΓ0 hΓ1
  have hSame : FloerSameStageTransportEq h := hSameAll h
  letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
  have hΓ_fib : Continuous (fun z : unitInterval × unitInterval => (Γ z).includeData) := by
    letI := FloerStage.standard T p q k δ R
    exact FloerStage.continuous_includeData.comp hΓ
  -- Step 1: Cover `[0, 1]²` by pullbacks of geometric trivialization domains.
  have hcov : ∀ z : unitInterval × unitInterval,
      ∃ U : Set (unitInterval × unitInterval), IsOpen U ∧ z ∈ U ∧
        ∃ (a_stage : FloerStage T p q k δ R) (V : Set (FloerParameterFiber T p q k δ)),
          IsOpen V ∧ a_stage.includeData ∈ V ∧
          Nonempty (FloerGeometricTrivialization a_stage.includeData V) ∧
          ∀ w ∈ U, (Γ w).includeData ∈ V := by
    intro z
    obtain ⟨V, hVopen, hzV, ⟨g⟩⟩ := Trivialization.proved T p q k δ (Γ z).includeData
    exact ⟨(fun w => (Γ w).includeData) ⁻¹' V, hVopen.preimage hΓ_fib, hzV,
      Γ z, V, hVopen, hzV, ⟨g⟩, fun _ hw => hw⟩
  obtain ⟨n, hgrid⟩ := grid_lebesgue_dyadic hcov
  -- Step 2: Fix a modelled datum `mv i j` at each grid vertex, equal to `m` on `j = 0` and `j = pow2 n`.
  let mv : ℕ → ℕ → FloerModelledDatum T p q k δ := fun i j =>
    if j = 0 ∨ j = pow2 n then m else (modelAt (Γ (gridPt n i, gridPt n j))).1
  have hmv0 : ∀ i, mv i 0 = m := fun i => by simp only [mv, true_or, ↓reduceIte]
  have hmvN : ∀ i, mv i (pow2 n) = m := fun i => by simp only [mv, or_true, ↓reduceIte]
  have hmv : ∀ i j, i ≤ pow2 n → j ≤ pow2 n →
      (mv i j).stage.path = (Γ (gridPt n i, gridPt n j)).path ∧
      (mv i j).stage.map = (Γ (gridPt n i, gridPt n j)).map := by
    intro i j _ _
    by_cases hj : j = 0 ∨ j = pow2 n
    · have hmv_eq : mv i j = m := if_pos hj
      rw [hmv_eq]
      rcases hj with rfl | rfl
      · rw [gridPt_zero]; exact ⟨(hΓ0 _).1.symm, (hΓ0 _).2.symm⟩
      · rw [gridPt_last]; exact ⟨(hΓ1 _).1.symm, (hΓ1 _).2.symm⟩
    · have hmv_eq : mv i j = (modelAt (Γ (gridPt n i, gridPt n j))).1 := if_neg hj
      rw [hmv_eq]
      exact (modelAt (Γ (gridPt n i, gridPt n j))).2
  -- Step 3: Build local square data for every dyadic square `(i, j)` with `i, j < pow2 n`.
  have hSqEx : ∀ i j, i < pow2 n → j < pow2 n → Nonempty (SquareData Γ n i j mv) := by
    intro i j hi hj
    obtain ⟨U, _, ⟨a_stage, V, hVopen, haV, ⟨g⟩, hUV⟩, hsubU⟩ := hgrid i j hi hj
    exact ⟨mkSquareData Γ hΓ n i j mv hmv hi hj a_stage V hVopen haV g (fun z => hUV _ (hsubU z))⟩
  let sq : ∀ i j, i < pow2 n → j < pow2 n → SquareData Γ n i j mv :=
    fun i j hi hj => Classical.choice (hSqEx i j hi hj)
  -- Step 4: Assemble global horizontal and vertical orientations on the `(pow2 n) × (pow2 n)` grid.
  let Ori : FloerModelledDatum T p q k δ → Type := FloerModelledDatum.orientation
  have hpos : 0 < pow2 n := pow2_pos n
  have hpred : pow2 n - 1 + 1 = pow2 n := Nat.sub_add_cancel hpos
  let H : ∀ i, i ≤ pow2 n → ∀ j, j < pow2 n → Ori (mv i j) ≃ₗ[ℤ] Ori (mv i (j + 1)) :=
    fun i hi j hj =>
      if hlt : i < pow2 n then
        (sq i j hlt hj).tBot.orientation h
      else
        have hi_eq : i = pow2 n := by omega
        have h1 : mv (pow2 n - 1 + 1) j = mv i j := by rw [hpred, hi_eq]
        have h2 : mv (pow2 n - 1 + 1) (j + 1) = mv i (j + 1) := by rw [hpred, hi_eq]
        (idxEquiv Ori h1.symm).trans
          (((sq (pow2 n - 1) j (by omega) hj).tTop.orientation h).trans
            (idxEquiv Ori h2))
  let V : ∀ i, i < pow2 n → ∀ j, j ≤ pow2 n → Ori (mv i j) ≃ₗ[ℤ] Ori (mv (i + 1) j) :=
    fun i hi j hj =>
      if hlt : j < pow2 n then
        (sq i j hi hlt).tLeft.orientation h
      else
        have hj_eq : j = pow2 n := by omega
        have h1 : mv i (pow2 n - 1 + 1) = mv i j := by rw [hpred, hj_eq]
        have h2 : mv (i + 1) (pow2 n - 1 + 1) = mv (i + 1) j := by rw [hpred, hj_eq]
        (idxEquiv Ori h1.symm).trans
          (((sq i (pow2 n - 1) hi (by omega)).tRight.orientation h).trans
            (idxEquiv Ori h2))
  -- Verify square commutation for every `(i, j)` using `localSquare_comm` and `FloerSameStageTransportEq`.
  have hsq_comm : ∀ i (hi : i < pow2 n) j (hj : j < pow2 n),
      (H i (Nat.le_of_lt hi) j hj).trans (V i hi (j + 1) hj) =
        (V i hi j (Nat.le_of_lt hj)).trans (H (i + 1) hi j hj) := by
    intro i hi j hj
    have hHi : H i (Nat.le_of_lt hi) j hj = (sq i j hi hj).tBot.orientation h := by
      dsimp only [H]; simp only [hi, ↓reduceDIte]
    have hVj : V i hi j (Nat.le_of_lt hj) = (sq i j hi hj).tLeft.orientation h := by
      dsimp only [V]; simp only [hj, ↓reduceDIte]
    have hVjs : V i hi (j + 1) hj = (sq i j hi hj).tRight.orientation h := by
      dsimp only [V]
      split_ifs with hlt
      · exact orientation_eq_of_realizes hSame (sq i (j + 1) hi hlt).hLeft (sq i j hi hj).hRight
      · have hj1 : j = pow2 n - 1 := by omega
        subst hj1
        ext x; rfl
    have hHis : H (i + 1) hi j hj = (sq i j hi hj).tTop.orientation h := by
      dsimp only [H]
      split_ifs with hlt
      · exact orientation_eq_of_realizes hSame (sq (i + 1) j hlt hj).hBot (sq i j hi hj).hTop
      · have hi1 : i = pow2 n - 1 := by omega
        subst hi1
        ext x; rfl
    rw [hHi, hVj, hVjs, hHis]
    exact (sq i j hi hj).hComm h
  -- Left and right boundary columns are the identity (via `localConstEdge_orientation`).
  have hV0 : ∀ i (hi : i < pow2 n),
      V i hi 0 (Nat.zero_le (pow2 n)) =
        idxEquiv Ori ((hmv0 i).trans (hmv0 (i + 1)).symm) := by
    intro i hi
    have hV_eq : V i hi 0 (Nat.zero_le (pow2 n)) = (sq i 0 hi hpos).tLeft.orientation h := by
      dsimp only [V]; simp only [hpos, ↓reduceDIte]
    rw [hV_eq]
    have hm0 : mv i 0 = mv (i + 1) 0 := (hmv0 i).trans (hmv0 (i + 1)).symm
    have hconst : ∀ τ,
        (Γ (segPt (gridPt n i) (gridPt n (i + 1)) τ, gridPt n 0)).path = (mv i 0).stage.path ∧
        (Γ (segPt (gridPt n i) (gridPt n (i + 1)) τ, gridPt n 0)).map = (mv i 0).stage.map := by
      intro τ
      rw [gridPt_zero, hmv0 i]
      exact hΓ0 _
    exact (sq i 0 hi hpos).hLeftConst h hm0 hconst
  have hVN : ∀ i (hi : i < pow2 n),
      V i hi (pow2 n) le_rfl =
        idxEquiv Ori ((hmvN i).trans (hmvN (i + 1)).symm) := by
    intro i hi
    have hlt_n : ¬ pow2 n < pow2 n := Nat.lt_irrefl _
    dsimp only [V]
    simp only [hlt_n, ↓reduceDIte]
    have hm1 : mv i (pow2 n - 1 + 1) = mv (i + 1) (pow2 n - 1 + 1) := by
      rw [hpred]; exact (hmvN i).trans (hmvN (i + 1)).symm
    have hconst : ∀ τ,
        (Γ (segPt (gridPt n i) (gridPt n (i + 1)) τ, gridPt n (pow2 n - 1 + 1))).path =
          (mv i (pow2 n - 1 + 1)).stage.path ∧
        (Γ (segPt (gridPt n i) (gridPt n (i + 1)) τ, gridPt n (pow2 n - 1 + 1))).map =
          (mv i (pow2 n - 1 + 1)).stage.map := by
      intro τ
      rw [hpred, gridPt_last, hmvN i]
      exact hΓ1 _
    rw [(sq i (pow2 n - 1) hi (by omega)).hRightConst h hm1 hconst]
    rw [idxEquiv_trans, idxEquiv_trans]
  -- Step 5: Transfer orientation from bottom row `i = 0` to top row `i = pow2 n`.
  have hstrip := grid_strip_invariance Ori (pow2 n) (pow2 n) m mv
    (fun i _ => hmv0 i) (fun i _ => hmvN i) H V hsq_comm hV0 hVN
  -- Step 6: Concatenate bottom row `r = 0` and top row `r = 1` via balanced dyadic trees.
  obtain ⟨t₀', ht₀'_real, ht₀'_ori⟩ := dyadicConcat h n (fun s => Γ (0, s)) (mv 0)
    (fun j hj => (sq 0 j hpos hj).tBot)
    (fun j hj => by
      have := (sq 0 j hpos hj).hBot
      rwa [gridPt_zero] at this)
  obtain ⟨t₁', ht₁'_real, ht₁'_ori⟩ := dyadicConcat h n (fun s => Γ (1, s)) (mv (pow2 n - 1 + 1))
    (fun j hj => (sq (pow2 n - 1) j (by omega) hj).tTop)
    (fun j hj => by
      have hpt : gridPt n (pow2 n - 1 + 1) = 1 := by rw [hpred, gridPt_last]
      simpa only [hpt] using (sq (pow2 n - 1) j (by omega) hj).hTop)
  obtain ⟨t₀, ht₀_r, ht₀_o⟩ := castTransportEnds (R := R) h (hmv0 0) (hmvN 0) t₀'
  obtain ⟨t₁, ht₁_r, ht₁_o⟩ :=
    castTransportEnds (R := R) h (hmv0 (pow2 n - 1 + 1)) (hmvN (pow2 n - 1 + 1)) t₁'
  refine ⟨t₀, t₁, ht₀_r _ ht₀'_real, ht₁_r _ ht₁'_real, ?_⟩
  rw [ht₀_o, ht₁_o, ht₀'_ori, ht₁'_ori]
  -- Match the bottom row `H 0` with `t₀'` and the top row `H (pow2 n)` with `t₁'`.
  have hbot_eq : seqOrient0 (fun j => Ori (mv 0 j)) (pow2 n) (H 0 (Nat.zero_le (pow2 n))) =
      seqOrient0 (fun j => Ori (mv 0 j)) (pow2 n) (fun j hlt => (sq 0 j hpos hlt).tBot.orientation h) := by
    refine seqOrient0_congr _ (pow2 n) _ _ fun j hlt => ?_
    dsimp only [H]; simp only [hpos, ↓reduceDIte]
  have htop_eq :
      (idxEquiv Ori (hmv0 (pow2 n)).symm).trans
        ((seqOrient0 (fun j => Ori (mv (pow2 n) j)) (pow2 n) (H (pow2 n) le_rfl)).trans
          (idxEquiv Ori (hmvN (pow2 n)))) =
      (idxEquiv Ori (hmv0 (pow2 n - 1 + 1)).symm).trans
        ((seqOrient0 (fun j => Ori (mv (pow2 n - 1 + 1) j)) (pow2 n)
            (fun j hlt => (sq (pow2 n - 1) j (by omega) hlt).tTop.orientation h)).trans
          (idxEquiv Ori (hmvN (pow2 n - 1 + 1)))) := by
    have hH_top : ∀ j (hj : j < pow2 n),
        H (pow2 n) le_rfl j hj =
          (idxEquiv Ori (congrArg (fun r => mv r j) hpred.symm)).trans
            (((sq (pow2 n - 1) j (by omega) hj).tTop.orientation h).trans
              (idxEquiv Ori (congrArg (fun r => mv r (j + 1)) hpred))) := by
      intro j hj
      have hlt_n : ¬ pow2 n < pow2 n := Nat.lt_irrefl _
      dsimp only [H]
      simp only [hlt_n, ↓reduceDIte]
    have hrow : ∀ d (hd : d ≤ pow2 n),
        seqOrient0 (fun j => Ori (mv (pow2 n) j)) d
          (fun j hlt => H (pow2 n) le_rfl j (lt_of_lt_of_le hlt hd)) =
        (idxEquiv Ori (congrArg (fun r => mv r 0) hpred.symm)).trans
          ((seqOrient0 (fun j => Ori (mv (pow2 n - 1 + 1) j)) d
              (fun j hlt => (sq (pow2 n - 1) j (by omega) (lt_of_lt_of_le hlt hd)).tTop.orientation h)).trans
            (idxEquiv Ori (congrArg (fun r => mv r d) hpred))) := by
      intro d
      induction d with
      | zero =>
        intro _
        dsimp only [seqOrient0]
        have h1 : (idxEquiv Ori (congrArg (fun r => mv r 0) hpred.symm)).trans
            (idxEquiv Ori (congrArg (fun r => mv r 0) hpred)) = LinearEquiv.refl ℤ _ := by
          rw [idxEquiv_trans]; rfl
        rw [← h1]
        ext x; rfl
      | succ d ih =>
        intro hd
        dsimp only [seqOrient0]
        rw [ih (Nat.le_of_succ_le hd), hH_top d hd]
        let s := seqOrient0 (fun j => Ori (mv (pow2 n - 1 + 1) j)) d
          (fun j hlt => (sq (pow2 n - 1) j (by omega) (lt_of_lt_of_le hlt (Nat.le_of_succ_le hd))).tTop.orientation h)
        let e0 := idxEquiv Ori (congrArg (fun r => mv r 0) hpred.symm)
        let ed := idxEquiv Ori (congrArg (fun r => mv r d) hpred)
        let ed' := idxEquiv Ori (congrArg (fun r => mv r d) hpred.symm)
        let ed1 := idxEquiv Ori (congrArg (fun r => mv r (d + 1)) hpred)
        let f := (sq (pow2 n - 1) d (by omega) hd).tTop.orientation h
        change (e0.trans (s.trans ed)).trans (ed'.trans (f.trans ed1)) =
          e0.trans ((s.trans f).trans ed1)
        have hcan : ed.trans ed' = LinearEquiv.refl ℤ _ := by
          dsimp only [ed, ed']; rw [idxEquiv_trans]; rfl
        calc
          (e0.trans (s.trans ed)).trans (ed'.trans (f.trans ed1))
              = e0.trans ((s.trans (ed.trans ed')).trans (f.trans ed1)) := by ext x; rfl
          _ = e0.trans ((s.trans (LinearEquiv.refl ℤ _)).trans (f.trans ed1)) := by rw [hcan]
          _ = e0.trans ((s.trans f).trans ed1) := by ext x; rfl
    rw [hrow (pow2 n) le_rfl]
    let s := seqOrient0 (fun j => Ori (mv (pow2 n - 1 + 1) j)) (pow2 n)
      (fun j hlt => (sq (pow2 n - 1) j (by omega) hlt).tTop.orientation h)
    calc
      (idxEquiv Ori (hmv0 (pow2 n)).symm).trans
          (((idxEquiv Ori (congrArg (fun r => mv r 0) hpred.symm)).trans
              (s.trans (idxEquiv Ori (congrArg (fun r => mv r (pow2 n)) hpred)))).trans
            (idxEquiv Ori (hmvN (pow2 n))))
          = ((idxEquiv Ori (hmv0 (pow2 n)).symm).trans
              (idxEquiv Ori (congrArg (fun r => mv r 0) hpred.symm))).trans
            (s.trans ((idxEquiv Ori (congrArg (fun r => mv r (pow2 n)) hpred)).trans
              (idxEquiv Ori (hmvN (pow2 n))))) := by ext x; rfl
      _ = (idxEquiv Ori (hmv0 (pow2 n - 1 + 1)).symm).trans
            (s.trans (idxEquiv Ori (hmvN (pow2 n - 1 + 1)))) := by
          rw [idxEquiv_trans, idxEquiv_trans]
  rw [← hbot_eq, ← htop_eq]
  exact hstrip

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy
end
