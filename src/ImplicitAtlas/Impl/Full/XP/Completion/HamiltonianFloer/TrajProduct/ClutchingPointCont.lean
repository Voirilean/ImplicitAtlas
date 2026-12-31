import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingPointAux

set_option synthInstance.maxHeartbeats 200000

/-!
# Continuity of `clutchLeft` and `clutchRight` (`ClutchingPointCont`)

Proves `continuous_clutchRight` and `continuous_clutchLeft` for any `Genus0DMData C A` and
`1 ≤ r_a`, `1 ≤ r_b`, by conjugating `continuous_clutchClass` (with `hData.reorder` on the left)
by the universal-curve homeomorphisms from `hData.lastSection`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.HF.TrajectoriesSplit
open ImplicitAtlas.Impl.Full.GW.GromovSeparated
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutching
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutchingMap
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingClassCont
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingLiftRight
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingLiftLeft

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingPointCont

/-- Continuity of `clutchRight : StableClasses 0 (2 + r_a) × PointedClasses 0 (2 + r_b) →
PointedClasses 0 (2 + (r_a + r_b))` for `1 ≤ r_a`, `1 ≤ r_b`. -/
theorem continuous_clutchRight (C : DM.CurveMetrics) (A : DM.CurveCharts) (hData : Genus0DMData C A)
    {r_a r_b : ℕ} (hr_a : 1 ≤ r_a) (hr_b : 1 ≤ r_b) :
    letI := C.curves 0 (2 + r_a)
    letI := C.points 0 (2 + r_b)
    letI := C.points 0 (2 + (r_a + r_b))
    Continuous (clutchRight (r_a := r_a) (r_b := r_b)) := by
  letI := C.curves 0 (2 + r_a); letI := C.points 0 (2 + r_b); letI := C.points 0 (2 + (r_a + r_b))
  letI := C.curves 0 (2 + r_b + 1); letI := C.curves 0 (2 + (r_b + 1))
  letI := C.curves 0 (2 + (r_a + (r_b + 1))); letI := C.curves 0 (2 + (r_a + r_b) + 1)
  obtain ⟨e_b, he_b⟩ := hData.lastSection r_b (by unfold stableRange; omega)
  obtain ⟨e_ab, he_ab⟩ := hData.lastSection (r_a + r_b) (by unfold stableRange; omega)
  have hEq_b : 2 + r_b + 1 = 2 + (r_b + 1) := by omega
  have hEq_ab : 2 + (r_a + (r_b + 1)) = 2 + (r_a + r_b) + 1 := by omega
  let cB := castStableClasses C hEq_b; let cAB := castStableClasses C hEq_ab
  let φ : StableClasses 0 (2 + r_a) × PointedClasses 0 (2 + r_b) →
      PointedClasses 0 (2 + (r_a + r_b)) :=
    fun p => e_ab (cAB (clutchClass (r_a := r_a) (r_b := r_b + 1) (p.1, cB (e_b.symm p.2))))
  have hφ_cont : Continuous φ := by
    have hcl := continuous_clutchClass C A hData hr_a (show 1 ≤ r_b + 1 by omega)
    have h1 : Continuous (fun p : StableClasses 0 (2 + r_a) × PointedClasses 0 (2 + r_b) =>
        (p.1, cB (e_b.symm p.2))) :=
      continuous_fst.prod_mk (cB.continuous_toFun.comp (e_b.continuous_invFun.comp continuous_snd))
    exact e_ab.continuous_toFun.comp (cAB.continuous_toFun.comp (hcl.comp h1))
  have hl : ∀ k, stableRange 0 k → lastSectionComparison C 0 k := fun k hk => by
    rcases Nat.exists_eq_add_of_le (show 2 ≤ k by unfold stableRange at hk; omega) with ⟨r, rfl⟩
    exact hData.lastSection r hk
  have hφ_eq : φ = clutchRight (r_a := r_a) (r_b := r_b) := by
    funext ⟨x, w⟩
    obtain ⟨X, rfl⟩ := Quotient.exists_rep x
    obtain ⟨b, rfl⟩ := e_b.surjective w; obtain ⟨B, rfl⟩ := Quotient.exists_rep b
    obtain ⟨s⟩ := stabilize hl (show stableRange 0 (2 + r_b) by unfold stableRange; omega) 1 B
    have hw : e_b (DMcoarsePoint _ B) = Quotient.mk _ (lastImage B s) := (he_b B s).1
    have hB' : φ (DMcoarsePoint _ X, e_b (DMcoarsePoint _ B)) =
        e_ab (DMcoarsePoint _ (castStableMarked hEq_ab (clutchStable X (castStableMarked hEq_b B)))) := by
      dsimp only [φ, cB, cAB]; rw [e_b.symm_apply_apply, castStableClasses_mk]
      change e_ab (castStableClasses C hEq_ab (DMcoarsePoint _ (clutchStable X (castStableMarked hEq_b B)))) = _
      rw [castStableClasses_mk]
    change φ (DMcoarsePoint _ X, e_b (DMcoarsePoint _ B)) =
      clutchRight (DMcoarsePoint _ X, e_b (DMcoarsePoint _ B))
    rw [hB', hw]
    let W := castStableMarked hEq_ab (clutchStable X (castStableMarked hEq_b B))
    let B₁ : MarkedCurve 0 (2 + (r_b + 1)) := castMarked hEq_b B.val
    let B₂ : MarkedCurve 0 (2 + r_b) := dropAux (n := 2 + r_b) (r := 1) B.val
    have hB₁ : (castStableMarked hEq_b B).val = B₁ := castStableMarked_val hEq_b B
    let W₁ : MarkedCurve 0 (2 + (r_a + r_b) + 1) := castMarked hEq_ab (clutchCurve X.val B₁)
    have hW₁ : W.val = W₁ := by
      rw [castStableMarked_val]; change castMarked hEq_ab (clutchCurve X.val _) = W₁; rw [hB₁]
    have hB_c : B₁.curve = B₂.curve := rfl
    have hB_m0 : HEq (B₁.mark ⟨0, by omega⟩) (B₂.mark ⟨0, by omega⟩) :=
      heq_of_eq (congrArg B.val.mark (Fin.ext rfl))
    have hB_mk : ∀ {i j : Fin (2 + r_b + 1)}, i.val = j.val → HEq (B.val.mark i) (B.val.mark j) :=
      fun h => heq_of_eq (congrArg B.val.mark (Fin.ext h))
    have hW_drop : dropAux (n := 2 + (r_a + r_b)) (r := 1) W.val = clutchCurve X.val B₂ := by
      rw [hW₁]
      refine markedCurve_ext (clutchNodalCurve_eq_right X.val hB_c hB_m0) ?_
      intro i; dsimp only [dropAux, W₁, castMarked, clutchCurve, Function.comp_apply, clutchMark]
      have hi := i.isLt
      by_cases h0 : i.val = 0
      · simp only [Fin.coe_cast, Fin.coe_castAdd, h0, ↓reduceDIte]
        exact clutchInl_heq_right X.val hB_c hB_m0 _
      · by_cases h1' : i.val = 1
        · simp only [Fin.coe_cast, Fin.coe_castAdd, h0, h1', ↓reduceDIte]
          exact clutchInr_heq_right X.val hB_c hB_m0 (hB_mk rfl)
        · by_cases ha : i.val < 2 + r_a
          · simp only [Fin.coe_cast, Fin.coe_castAdd, h0, h1', ha, ↓reduceDIte]
            exact clutchInl_heq_right X.val hB_c hB_m0 _
          · simp only [Fin.coe_cast, Fin.coe_castAdd, h0, h1', ha, ↓reduceDIte]
            exact clutchInr_heq_right X.val hB_c hB_m0 (hB_mk rfl)
    have hW_last : cast (congrArg (fun M : MarkedCurve 0 (2 + (r_a + r_b)) => M.curve.C) hW_drop)
        (W.val.mark (Fin.last (2 + (r_a + r_b)))) =
        clutchInr X.val B₂ (B.val.mark (Fin.last (2 + r_b))) := by
      rw [mark_of_eq hW₁ (Fin.last (2 + (r_a + r_b))), cast_cast]
      apply eq_of_heq; refine (cast_heq _ _).trans ?_
      dsimp only [W₁, castMarked, clutchCurve, clutchMark]
      rw [dif_neg (by dsimp; omega), dif_neg (by dsimp; omega), dif_neg (by dsimp; omega)]
      exact clutchInr_heq_right X.val hB_c hB_m0 (hB_mk (by dsimp; omega))
    let s' : Stabilization (n := 2 + (r_a + r_b)) (r := 1) W.val :=
      { range_ok := by unfold stableRange; omega
        target := clutchStable X s.target
        contract := fun q => clutchMapRight X.val s.contract (s.contracts.marks ⟨0, by omega⟩)
          (cast (congrArg (fun M : MarkedCurve 0 (2 + (r_a + r_b)) => M.curve.C) hW_drop) q)
        contracts := by exact contraction_of_eq hW_drop (contraction_clutchRight X.val s.contracts) }
    rw [(he_ab W s').1]
    change Quotient.mk (UniversalCurve.setoid (markedRelation 0 (2 + (r_a + r_b))))
        ⟨clutchStable X s.target, _⟩ =
      Quotient.mk (UniversalCurve.setoid (markedRelation 0 (2 + (r_a + r_b))))
        ⟨clutchStable X s.target, clutchInr X.val s.target.val (s.contract (B.val.mark (Fin.last (2 + r_b))))⟩
    exact congrArg (fun pt => Quotient.mk (UniversalCurve.setoid (markedRelation 0 (2 + (r_a + r_b))))
      ⟨clutchStable X s.target, pt⟩) (by dsimp only [s']; rw [hW_last, clutchMapRight_inr])
  exact hφ_eq ▸ hφ_cont

/-- Continuity of `clutchLeft : PointedClasses 0 (2 + r_a) × StableClasses 0 (2 + r_b) →
PointedClasses 0 (2 + (r_a + r_b))` for `1 ≤ r_a`, `1 ≤ r_b`. -/
theorem continuous_clutchLeft (C : DM.CurveMetrics) (A : DM.CurveCharts) (hData : Genus0DMData C A)
    {r_a r_b : ℕ} (hr_a : 1 ≤ r_a) (hr_b : 1 ≤ r_b) :
    letI := C.points 0 (2 + r_a)
    letI := C.curves 0 (2 + r_b)
    letI := C.points 0 (2 + (r_a + r_b))
    Continuous (clutchLeft (r_a := r_a) (r_b := r_b)) := by
  letI := C.points 0 (2 + r_a); letI := C.curves 0 (2 + r_b); letI := C.points 0 (2 + (r_a + r_b))
  letI := C.curves 0 (2 + r_a + 1); letI := C.curves 0 (2 + (r_a + 1))
  letI := C.curves 0 (2 + ((r_a + 1) + r_b)); letI := C.curves 0 (2 + (r_a + r_b) + 1)
  obtain ⟨e_a, he_a⟩ := hData.lastSection r_a (by unfold stableRange; omega)
  obtain ⟨e_ab, he_ab⟩ := hData.lastSection (r_a + r_b) (by unfold stableRange; omega)
  have hEq_a : 2 + r_a + 1 = 2 + (r_a + 1) := by omega
  have hEq_ab : 2 + ((r_a + 1) + r_b) = 2 + (r_a + r_b) + 1 := by omega
  let cA := castStableClasses C hEq_a; let cAB := castStableClasses C hEq_ab
  let σ := moveToEndPerm r_a r_b
  let φ : PointedClasses 0 (2 + r_a) × StableClasses 0 (2 + r_b) →
      PointedClasses 0 (2 + (r_a + r_b)) :=
    fun p => e_ab (cAB (reorderClass (g := 0) (n := 2) σ
      (clutchClass (r_a := r_a + 1) (r_b := r_b) (cA (e_a.symm p.1), p.2))))
  have hφ_cont : Continuous φ := by
    have hcl := continuous_clutchClass C A hData (show 1 ≤ r_a + 1 by omega) hr_b
    have hreord := hData.reorder 0 ((r_a + 1) + r_b) σ (by unfold stableRange; omega)
    have h1 : Continuous (fun p : PointedClasses 0 (2 + r_a) × StableClasses 0 (2 + r_b) =>
        (cA (e_a.symm p.1), p.2)) :=
      (cA.continuous_toFun.comp (e_a.continuous_invFun.comp continuous_fst)).prod_mk continuous_snd
    exact e_ab.continuous_toFun.comp (cAB.continuous_toFun.comp (hreord.comp (hcl.comp h1)))
  have hl : ∀ k, stableRange 0 k → lastSectionComparison C 0 k := fun k hk => by
    rcases Nat.exists_eq_add_of_le (show 2 ≤ k by unfold stableRange at hk; omega) with ⟨r, rfl⟩
    exact hData.lastSection r hk
  have hφ_eq : φ = clutchLeft (r_a := r_a) (r_b := r_b) := by
    funext ⟨z, y⟩
    obtain ⟨a, rfl⟩ := e_a.surjective z; obtain ⟨A₀, rfl⟩ := Quotient.exists_rep a
    obtain ⟨Y, rfl⟩ := Quotient.exists_rep y
    obtain ⟨s⟩ := stabilize hl (show stableRange 0 (2 + r_a) by unfold stableRange; omega) 1 A₀
    have hz : e_a (DMcoarsePoint _ A₀) = Quotient.mk _ (lastImage A₀ s) := (he_a A₀ s).1
    have hA' : φ (e_a (DMcoarsePoint _ A₀), DMcoarsePoint _ Y) =
        e_ab (DMcoarsePoint _ (castStableMarked hEq_ab
          (reindexStable (clutchStable (castStableMarked hEq_a A₀) Y) σ))) := by
      dsimp only [φ, cA, cAB]; rw [e_a.symm_apply_apply, castStableClasses_mk]
      change e_ab (castStableClasses C hEq_ab
        (DMcoarsePoint _ (reindexStable (clutchStable (castStableMarked hEq_a A₀) Y) σ))) = _
      rw [castStableClasses_mk]
    change φ (e_a (DMcoarsePoint _ A₀), DMcoarsePoint _ Y) =
      clutchLeft (e_a (DMcoarsePoint _ A₀), DMcoarsePoint _ Y)
    rw [hA', hz]
    let W := castStableMarked hEq_ab (reindexStable (clutchStable (castStableMarked hEq_a A₀) Y) σ)
    let A₁ : MarkedCurve 0 (2 + (r_a + 1)) := castMarked hEq_a A₀.val
    let A₂ : MarkedCurve 0 (2 + r_a) := dropAux (n := 2 + r_a) (r := 1) A₀.val
    have hA₁ : (castStableMarked hEq_a A₀).val = A₁ := castStableMarked_val hEq_a A₀
    let W₁ : MarkedCurve 0 (2 + (r_a + r_b) + 1) :=
      castMarked hEq_ab (reindex (n := 2) (clutchCurve A₁ Y.val) σ)
    have hW₁ : W.val = W₁ := by
      rw [castStableMarked_val]; change castMarked hEq_ab (reindex (n := 2) (clutchCurve _ Y.val) σ) = W₁
      rw [hA₁]
    have hA_c : A₁.curve = A₂.curve := rfl
    have hA_m1 : HEq (A₁.mark ⟨1, by omega⟩) (A₂.mark ⟨1, by omega⟩) :=
      heq_of_eq (congrArg A₀.val.mark (Fin.ext rfl))
    have hA_mk : ∀ {i j : Fin (2 + r_a + 1)}, i.val = j.val → HEq (A₀.val.mark i) (A₀.val.mark j) :=
      fun h => heq_of_eq (congrArg A₀.val.mark (Fin.ext h))
    have hσ_lt : ∀ k : Fin (r_a + r_b),
        (σ.symm ⟨k.val, by omega⟩).val = if k.val < r_a then k.val else k.val + 1 := fun k => by
      change (if hk : k.val < r_a then (⟨k.val, by omega⟩ : Fin ((r_a + 1) + r_b))
        else if hk2 : k.val < r_a + r_b then ⟨k.val + 1, by omega⟩ else ⟨r_a, by omega⟩).val = _
      by_cases hk : k.val < r_a
      · simp [hk]
      · simp [hk, k.isLt]
    have hσ_last : (σ.symm ⟨r_a + r_b, by omega⟩).val = r_a := by
      change (if hk : r_a + r_b < r_a then (⟨r_a + r_b, by omega⟩ : Fin ((r_a + 1) + r_b))
        else if hk2 : r_a + r_b < r_a + r_b then ⟨r_a + r_b + 1, by omega⟩ else ⟨r_a, by omega⟩).val = r_a
      rw [dif_neg (by omega), dif_neg (by omega)]
    have hW_drop : dropAux (n := 2 + (r_a + r_b)) (r := 1) W.val = clutchCurve A₂ Y.val := by
      rw [hW₁]
      refine markedCurve_ext (clutchNodalCurve_eq_left Y.val hA_c hA_m1) ?_
      intro i; dsimp only [dropAux, W₁, castMarked, reindex, clutchCurve, Function.comp_apply, clutchMark]
      have hi := i.isLt
      by_cases h0 : i.val = 0
      · have hi0 : (auxIndex 2 σ (Fin.cast hEq_ab.symm (Fin.castAdd 1 i))).val = 0 := by
          have : Fin.cast hEq_ab.symm (Fin.castAdd 1 i) = finSumFinEquiv (Sum.inl ⟨0, by omega⟩) :=
            Fin.ext (by simp [h0])
          rw [this, auxIndex_apply]; rfl
        simp only [h0, hi0, ↓reduceDIte]
        exact clutchInl_heq_left Y.val hA_c hA_m1 (hA_mk rfl)
      · by_cases h1' : i.val = 1
        · have hi1 : (auxIndex 2 σ (Fin.cast hEq_ab.symm (Fin.castAdd 1 i))).val = 1 := by
            have : Fin.cast hEq_ab.symm (Fin.castAdd 1 i) = finSumFinEquiv (Sum.inl ⟨1, by omega⟩) :=
              Fin.ext (by simp [h1'])
            rw [this, auxIndex_apply]; rfl
          simp only [h0, h1', hi1, show (1 : ℕ) ≠ 0 by omega, ↓reduceDIte]
          exact clutchInr_heq_left Y.val hA_c hA_m1 _
        · let k : Fin (r_a + r_b) := ⟨i.val - 2, by omega⟩
          have hk_eq : Fin.cast hEq_ab.symm (Fin.castAdd 1 i) =
              finSumFinEquiv (Sum.inr ⟨k.val, by omega⟩) :=
            Fin.ext (by simp [finSumFinEquiv, k]; omega)
          have hval : (auxIndex 2 σ (Fin.cast hEq_ab.symm (Fin.castAdd 1 i))).val =
              2 + if k.val < r_a then k.val else k.val + 1 := by
            rw [hk_eq, auxIndex_apply]; simp [finSumFinEquiv, hσ_lt k]
          by_cases ha : i.val < 2 + r_a
          · have hka : k.val < r_a := by dsimp [k]; omega
            rw [if_pos hka] at hval
            simp only [h0, h1', ha, hval, show 2 + k.val ≠ 0 by omega, show 2 + k.val ≠ 1 by omega,
              show 2 + k.val < 2 + (r_a + 1) by omega, ↓reduceDIte]
            exact clutchInl_heq_left Y.val hA_c hA_m1 (hA_mk (by dsimp [k]; omega))
          · have hka : ¬ k.val < r_a := by dsimp [k]; omega
            rw [if_neg hka] at hval
            simp only [h0, h1', ha, hval, show 2 + (k.val + 1) ≠ 0 by omega,
              show 2 + (k.val + 1) ≠ 1 by omega, show ¬ 2 + (k.val + 1) < 2 + (r_a + 1) by omega, ↓reduceDIte]
            have hidx : (⟨2 + (k.val + 1) - (r_a + 1), by omega⟩ : Fin (2 + r_b)) = ⟨i.val - r_a, by omega⟩ :=
              Fin.ext (by dsimp [k]; omega)
            rw [hidx]
            exact clutchInr_heq_left Y.val hA_c hA_m1 _
    have hW_last : cast (congrArg (fun M : MarkedCurve 0 (2 + (r_a + r_b)) => M.curve.C) hW_drop)
        (W.val.mark (Fin.last (2 + (r_a + r_b)))) =
        clutchInl A₂ Y.val (A₀.val.mark (Fin.last (2 + r_a))) := by
      rw [mark_of_eq hW₁ (Fin.last (2 + (r_a + r_b))), cast_cast]
      apply eq_of_heq; refine (cast_heq _ _).trans ?_
      dsimp only [W₁, castMarked, reindex, clutchCurve, Function.comp_apply, clutchMark]
      have hlast : Fin.cast hEq_ab.symm (Fin.last (2 + (r_a + r_b))) =
          finSumFinEquiv (Sum.inr ⟨r_a + r_b, by omega⟩) :=
        Fin.ext (by simp [finSumFinEquiv])
      have hval : (auxIndex 2 σ (Fin.cast hEq_ab.symm (Fin.last (2 + (r_a + r_b))))).val = 2 + r_a := by
        rw [hlast, auxIndex_apply]; simp [finSumFinEquiv, hσ_last]
      simp only [hval, show 2 + r_a ≠ 0 by omega, show 2 + r_a ≠ 1 by omega,
        show 2 + r_a < 2 + (r_a + 1) by omega, ↓reduceDIte]
      exact clutchInl_heq_left Y.val hA_c hA_m1 (hA_mk rfl)
    let s' : Stabilization (n := 2 + (r_a + r_b)) (r := 1) W.val :=
      { range_ok := by unfold stableRange; omega
        target := clutchStable s.target Y
        contract := fun q => clutchMapLeft Y.val s.contract (s.contracts.marks ⟨1, by omega⟩)
          (cast (congrArg (fun M : MarkedCurve 0 (2 + (r_a + r_b)) => M.curve.C) hW_drop) q)
        contracts := by exact contraction_of_eq hW_drop (contraction_clutchLeft Y.val s.contracts) }
    rw [(he_ab W s').1]
    change Quotient.mk (UniversalCurve.setoid (markedRelation 0 (2 + (r_a + r_b))))
        ⟨clutchStable s.target Y, _⟩ =
      Quotient.mk (UniversalCurve.setoid (markedRelation 0 (2 + (r_a + r_b))))
        ⟨clutchStable s.target Y, clutchInl s.target.val Y.val (s.contract (A₀.val.mark (Fin.last (2 + r_a))))⟩
    exact congrArg (fun pt => Quotient.mk (UniversalCurve.setoid (markedRelation 0 (2 + (r_a + r_b))))
      ⟨clutchStable s.target Y, pt⟩) (by dsimp only [s']; rw [hW_last, clutchMapLeft_inl])
  exact hφ_eq ▸ hφ_cont

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingPointCont
end
