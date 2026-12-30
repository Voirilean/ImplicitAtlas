import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.NeckBoxHelpers
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.ConstOrbitStage

noncomputable section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
  (measurableSet_endPeriod')
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth
  (enorm_le_sum_cover comp_enorm_tendsto)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models
  (isChartSobolev_of_compact_local)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
  (compositionGeneralBound)
open scoped Manifold ContDiff ENNReal


/-! ### 2. General neck-supported stage `mkNeckStage` and uniform neighborhood criterion -/

section MkNeckStage

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- A periodic `A₁`-logarithm vector supported in `|y 1| ≤ 2` with `W^{k,2}` regularity on `neckBox`. -/
structure NeckLogVec (A₁ : FloerTube q) (k : ℕ) (ρ : ℝ) where
  val : PlaneCoord → Fin A₁.n → ℝ
  cont : Continuous val
  periodic : ∀ y : PlaneCoord, val (y + planeDir 0) = val y
  supp : ∀ y : PlaneCoord, 2 ≤ |y 1| → val y = 0
  norm_le : ∀ y : PlaneCoord, ‖val y‖ ≤ ρ / 2
  sobolev : ∀ j : Fin A₁.n, IsChartSobolev neckBox k 2 (fun y => val y j)

theorem NeckLogVec.periodic_int {A₁ : FloerTube q} {ρ : ℝ} (v : NeckLogVec A₁ k ρ)
    (m : ℤ) (y : PlaneCoord) : v.val (y + (m : ℝ) • planeDir 0) = v.val y := by
  have hnat : ∀ (r : ℕ) (z : PlaneCoord), v.val (z + (r : ℝ) • planeDir 0) = v.val z := fun r => by
    induction r with
    | zero => intro z; simp
    | succ r ih =>
      intro z
      have heq : z + ((r + 1 : ℕ) : ℝ) • planeDir 0 = (z + (r : ℝ) • planeDir 0) + planeDir 0 := by
        push_cast; rw [add_smul, one_smul, add_assoc]
      rw [heq, v.periodic, ih]
  rcases m with r | r
  · exact hnat r y
  · have h1 := hnat (r + 1) (y + ((Int.negSucc r : ℤ) : ℝ) • planeDir 0)
    have heq : y + ((Int.negSucc r : ℤ) : ℝ) • planeDir 0 + ((r + 1 : ℕ) : ℝ) • planeDir 0 = y := by
      have hzero : ((Int.negSucc r : ℤ) : ℝ) + ((r + 1 : ℕ) : ℝ) = 0 := by
        rw [Int.cast_negSucc]; push_cast; ring
      rw [add_assoc, ← add_smul, hzero, zero_smul, add_zero]
    rw [heq] at h1
    exact h1.symm

/-- Descend `v.val` from `PlaneCoord` to `FloerTime × ℝ`. -/
def NeckLogVec.atCyl {A₁ : FloerTube q} {ρ : ℝ} (v : NeckLogVec A₁ k ρ) :
    FloerTime × ℝ → Fin A₁.n → ℝ :=
  fun z => Quotient.liftOn z.1 (fun t => v.val !₂[t, z.2]) (by
    intro a b hab
    obtain ⟨m, hm⟩ := QuotientAddGroup.leftRel_apply.1 hab
    dsimp only at hm ⊢
    rw [zsmul_eq_mul, mul_one] at hm
    have hb : !₂[b, z.2] = !₂[a, z.2] + (m : ℝ) • planeDir 0 := by
      ext i; fin_cases i <;> simp [planeDir]; linarith
    rw [hb, v.periodic_int])

theorem NeckLogVec.atCyl_mk {A₁ : FloerTube q} {ρ : ℝ} (v : NeckLogVec A₁ k ρ)
    (t s : ℝ) : v.atCyl ((t : FloerTime), s) = v.val !₂[t, s] := rfl

theorem NeckLogVec.continuous_atCyl {A₁ : FloerTube q} {ρ : ℝ} (v : NeckLogVec A₁ k ρ) :
    Continuous v.atCyl := by
  have hid_oq : IsOpenQuotientMap (id : ℝ → ℝ) := ⟨Function.surjective_id, continuous_id, IsOpenMap.id⟩
  have hqm : Topology.IsQuotientMap (fun p : ℝ × ℝ => ((p.1 : FloerTime), p.2)) :=
    (QuotientAddGroup.isOpenQuotientMap_mk.prodMap hid_oq).isQuotientMap
  rw [hqm.continuous_iff]
  have hcont_plane : Continuous (fun p : ℝ × ℝ => (!₂[p.1, p.2] : PlaneCoord)) := by
    rw [continuous_iff_continuousAt]
    intro p
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.continuousAt.comp
      (continuousAt_pi.2 fun i => by fin_cases i; exact continuous_fst.continuousAt; exact continuous_snd.continuousAt)
  exact v.cont.comp hcont_plane

/-- `IsChartSobolev` and `chartSobolevENorm` bound on ANY bounded open set `U` in terms of `neckBox`. -/
theorem NeckLogVec.sobolev_and_enorm_le {A₁ : FloerTube q} {ρ : ℝ}
    {U : Set PlaneCoord} (hU : IsOpen U) (hUc : IsCompact (closure U)) :
    ∃ C : ℕ, 0 < C ∧ ∀ (v : NeckLogVec A₁ k ρ) (j : Fin A₁.n),
      IsChartSobolev U k 2 (fun y => v.val y j) ∧
      chartSobolevENorm U k 2 (fun y => v.val y j) ≤
        ((chartMultiIndices k).card * C : ℝ≥0∞) *
          chartSobolevENorm neckBox k 2 (fun y => v.val y j) := by
  obtain ⟨R, hR⟩ := hUc.exists_bound_of_continuousOn
    (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn
  let M : ℕ := Nat.ceil (max R 0) + 1
  let I : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  let W_top : Set PlaneCoord := {y : PlaneCoord | 2 < y 1}
  let W_bot : Set PlaneCoord := {y : PlaneCoord | y 1 < -2}
  let W_m (r : ℤ) : Set PlaneCoord := (fun y => y + (-(r : ℝ)) • planeDir 0) ⁻¹' neckBox
  let ι := Option (Option I)
  let cov : ι → Set PlaneCoord
    | none => W_top
    | some none => W_bot
    | some (some r) => W_m r.1
  have hcov_open : ∀ a : ι, IsOpen (cov a) := fun a => by
    rcases a with _ | (_ | r)
    · exact isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    · exact isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const
    · exact isOpen_neckBox.preimage (continuous_id.add continuous_const)
  have hcov_sub : closure U ⊆ ⋃ a : ι, cov a := by
    intro y hy
    by_cases hgt : 2 < y 1
    · exact Set.mem_iUnion.2 ⟨none, hgt⟩
    · by_cases hlt : y 1 < -2
      · exact Set.mem_iUnion.2 ⟨some none, hlt⟩
      · have habs : |y 1| < 3 := by rw [abs_lt]; constructor <;> linarith
        let r : ℤ := ⌊y 0⌋
        have hy0 : |y 0| ≤ R := by simpa only [Real.norm_eq_abs] using hR y hy
        have hM_ge : R + 1 ≤ M := by
          have h1 : max R 0 ≤ (Nat.ceil (max R 0) : ℝ) := Nat.le_ceil _
          have h2 : R ≤ max R 0 := le_max_left _ _
          dsimp [M]; push_cast; linarith
        have hrI : r ∈ I := by
          rw [Finset.mem_Icc]
          have hle1 : -(M : ℝ) ≤ (r : ℝ) := by
            have : (-(M : ℝ)) ≤ y 0 - 1 := by linarith [(abs_le.1 hy0).1, hM_ge]
            linarith [Int.lt_floor_add_one (y 0)]
          have hle2 : (r : ℝ) ≤ (M : ℝ) := by
            linarith [Int.floor_le (y 0), (abs_le.1 hy0).2, hM_ge]
          exact ⟨by exact_mod_cast hle1, by exact_mod_cast hle2⟩
        refine Set.mem_iUnion.2 ⟨some (some ⟨r, hrI⟩), ?_⟩
        change -1 < (y + (-(r : ℝ)) • planeDir 0) 0 ∧ (y + (-(r : ℝ)) • planeDir 0) 0 < 2 ∧
          |(y + (-(r : ℝ)) • planeDir 0) 1| < 3
        have hc0 : (y + (-(r : ℝ)) • planeDir 0) 0 = y 0 - (r : ℝ) := by simp [planeDir, sub_eq_add_neg]
        have hc1 : (y + (-(r : ℝ)) • planeDir 0) 1 = y 1 := by simp [planeDir]
        rw [hc0, hc1]
        exact ⟨by linarith [Int.floor_le (y 0)], by linarith [Int.lt_floor_add_one (y 0)], habs⟩
  refine ⟨I.card + 1, Nat.succ_pos _, fun v j => ?_⟩
  have hcov_sob : ∀ a : ι, IsChartSobolev (cov a) k 2 (fun y => v.val y j) := fun a => by
    rcases a with _ | (_ | r)
    · refine ⟨fun _ _ => 0, fun ab _ => ⟨?_, Memℒp.zero⟩⟩
      have h0 : (fun y => v.val y j) =ᵐ[volume.restrict W_top] (fun _ => (0 : ℝ)) := by
        filter_upwards [ae_restrict_mem (hcov_open none).measurableSet] with y hy
        have hy2 : 2 < y 1 := hy
        rw [v.supp y (by rw [abs_of_pos (by linarith)]; linarith)]; rfl
      refine (chartWeakDerivWord_congr _ _ h0 _).2 ?_
      change chartWeakDerivWord _ (chartDirectionWord ab) (fun _ => 0) (fun _ => 0)
      induction (chartDirectionWord ab) with
      | nil => exact EventuallyEq.rfl
      | cons _ _ ih =>
        exact ⟨fun _ => 0, ih,
          fun _ _ => ⟨_, self_mem_nhdsWithin, integrableOn_zero⟩,
          fun _ _ => ⟨_, self_mem_nhdsWithin, integrableOn_zero⟩,
          fun _ _ => by simp⟩
    · refine ⟨fun _ _ => 0, fun ab _ => ⟨?_, Memℒp.zero⟩⟩
      have h0 : (fun y => v.val y j) =ᵐ[volume.restrict W_bot] (fun _ => (0 : ℝ)) := by
        filter_upwards [ae_restrict_mem (hcov_open (some none)).measurableSet] with y hy
        have hy2 : y 1 < -2 := hy
        rw [v.supp y (by rw [abs_of_neg (by linarith)]; linarith)]; rfl
      refine (chartWeakDerivWord_congr _ _ h0 _).2 ?_
      change chartWeakDerivWord _ (chartDirectionWord ab) (fun _ => 0) (fun _ => 0)
      induction (chartDirectionWord ab) with
      | nil => exact EventuallyEq.rfl
      | cons _ _ ih =>
        exact ⟨fun _ => 0, ih,
          fun _ _ => ⟨_, self_mem_nhdsWithin, integrableOn_zero⟩,
          fun _ _ => ⟨_, self_mem_nhdsWithin, integrableOn_zero⟩,
          fun _ _ => by simp⟩
    · have htr := (chartSobolev_translate isOpen_neckBox ((-(r.1 : ℝ)) • planeDir 0) (v.sobolev j)).1
      have heq : (fun y => v.val (y + (-(r.1 : ℝ)) • planeDir 0) j) = fun y => v.val y j := by
        ext y; have := v.periodic_int (-r.1) y; simpa only [Int.cast_neg] using congrFun this j
      rwa [heq] at htr
  have hU_sob : IsChartSobolev U k 2 (fun y => v.val y j) := by
    refine isChartSobolev_of_compact_local hU hUc fun y hy => ?_
    obtain ⟨a, ha⟩ := Set.mem_iUnion.1 (hcov_sub hy)
    exact ⟨cov a, hcov_open a, ha, hcov_sob a⟩
  refine ⟨hU_sob, ?_⟩
  have hle := enorm_le_sum_cover hU hcov_open (subset_closure.trans hcov_sub) hU_sob
  have hen0 : ∀ (V : Set PlaneCoord) (hV : IsOpen V) (h0 : ∀ y ∈ V, v.val y j = 0),
      chartSobolevENorm V k 2 (fun y => v.val y j) ≤ 0 := fun V hV h0 => by
    have hjw : HasChartWeakJet V k 2 (fun y => v.val y j) (fun _ _ => 0) := fun ab _ => ⟨by
      have hae : (fun y => v.val y j) =ᵐ[volume.restrict V] (fun _ => (0 : ℝ)) := by
        filter_upwards [ae_restrict_mem hV.measurableSet] with y hy; exact h0 y hy
      refine (chartWeakDerivWord_congr _ _ hae _).2 ?_
      change chartWeakDerivWord _ (chartDirectionWord ab) (fun _ => 0) (fun _ => 0)
      induction (chartDirectionWord ab) with
      | nil => exact EventuallyEq.rfl
      | cons _ _ ih =>
        exact ⟨fun _ => 0, ih,
          fun _ _ => ⟨_, self_mem_nhdsWithin, integrableOn_zero⟩,
          fun _ _ => ⟨_, self_mem_nhdsWithin, integrableOn_zero⟩,
          fun _ _ => by simp⟩, Memℒp.zero⟩
    refine (Tube.enorm_le_jet hjw).trans_eq ?_
    rw [Tube.jetPow_eq]
    simp only [zero_pow (by norm_num : 2 ≠ 0), ENNReal.ofReal_zero, lintegral_zero,
      Finset.sum_const_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have heach : ∀ a : ι, chartSobolevENorm (cov a) k 2 (fun y => v.val y j) ≤
      match a with
      | none => 0
      | some none => 0
      | some (some _) => chartSobolevENorm neckBox k 2 (fun y => v.val y j) := fun a => by
    rcases a with _ | (_ | r)
    · exact hen0 W_top (hcov_open none) fun y hy => by
        have hy2 : 2 < y 1 := hy
        rw [v.supp y (by rw [abs_of_pos (by linarith)]; linarith)]; rfl
    · exact hen0 W_bot (hcov_open (some none)) fun y hy => by
        have hy2 : y 1 < -2 := hy
        rw [v.supp y (by rw [abs_of_neg (by linarith)]; linarith)]; rfl
    · have htr := (chartSobolev_translate isOpen_neckBox ((-(r.1 : ℝ)) • planeDir 0) (v.sobolev j)).2
      have heq : (fun y => v.val (y + (-(r.1 : ℝ)) • planeDir 0) j) = fun y => v.val y j := by
        ext y; have := v.periodic_int (-r.1) y; simpa only [Int.cast_neg] using congrFun this j
      rwa [heq] at htr
  have hsum : (∑ a : ι, chartSobolevENorm (cov a) k 2 (fun y => v.val y j)) ≤
      (I.card : ℝ≥0∞) * chartSobolevENorm neckBox k 2 (fun y => v.val y j) := by
    calc (∑ a : ι, chartSobolevENorm (cov a) k 2 (fun y => v.val y j))
        ≤ ∑ a : ι, (match a with
            | none => 0
            | some none => 0
            | some (some _) => chartSobolevENorm neckBox k 2 (fun y => v.val y j)) :=
          Finset.sum_le_sum fun a _ => heach a
      _ = ∑ _r : I, chartSobolevENorm neckBox k 2 (fun y => v.val y j) := by
          change (∑ a : Option (Option I), match a with
            | none => (0 : ℝ≥0∞)
            | some none => 0
            | some (some _) => chartSobolevENorm neckBox k 2 (fun y => v.val y j)) = _
          rw [Fintype.sum_option, Fintype.sum_option, zero_add, zero_add]
      _ = (I.card : ℝ≥0∞) * chartSobolevENorm neckBox k 2 (fun y => v.val y j) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  calc chartSobolevENorm U k 2 (fun y => v.val y j)
      ≤ ((chartMultiIndices k).card : ℝ≥0∞) * ∑ a : ι, chartSobolevENorm (cov a) k 2 (fun y => v.val y j) := hle
    _ ≤ ((chartMultiIndices k).card : ℝ≥0∞) * ((I.card : ℝ≥0∞) * chartSobolevENorm neckBox k 2 (fun y => v.val y j)) :=
        mul_le_mul_left' hsum _
    _ ≤ ((chartMultiIndices k).card * ((I.card + 1 : ℕ) : ℝ≥0∞)) * chartSobolevENorm neckBox k 2 (fun y => v.val y j) := by
        rw [← mul_assoc]
        refine mul_le_mul_right' ?_ _
        exact mul_le_mul_left' (by exact_mod_cast Nat.le_succ I.card) _

/-- Cylinder map built from `v : NeckLogVec A₁ k ρ` by `A₁.exp`. Equals `q.loop` for `|s| ≥ 2`. -/
def mkNeckMap (A₁ : FloerTube q) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ_dom : ∀ (t : FloerTime) (u : Fin A₁.n → ℝ), ‖u‖ ≤ ρ → u ∈ A₁.dom t)
    (v : NeckLogVec A₁ k ρ) : FloerCylinderMap T q q where
  u := ⟨fun z => A₁.exp z.1 (v.atCyl z), by
    have hid_oq : IsOpenQuotientMap (id : ℝ → ℝ) := ⟨Function.surjective_id, continuous_id, IsOpenMap.id⟩
    have hqm : Topology.IsQuotientMap (fun p : ℝ × ℝ => ((p.1 : FloerTime), p.2)) :=
      (QuotientAddGroup.isOpenQuotientMap_mk.prodMap hid_oq).isQuotientMap
    rw [hqm.continuous_iff]
    have hcont_v : Continuous (fun p : ℝ × ℝ => v.atCyl ((p.1 : FloerTime), p.2)) :=
      v.continuous_atCyl.comp ((QuotientAddGroup.continuous_mk.comp continuous_fst).prod_mk continuous_snd)
    have hdom : ∀ p : ℝ × ℝ, v.atCyl ((p.1 : FloerTime), p.2) ∈ A₁.dom (p.1 : FloerTime) := fun p =>
      hρ_dom _ _ ((v.norm_le !₂[p.1, p.2]).trans (by linarith))
    exact A₁.smoothExp.continuousOn.comp_continuous (continuous_fst.prod_mk hcont_v) hdom⟩
  negative := fun W _ hW => Filter.eventually_atBot.2 ⟨-2, fun s hs t => by
    have hloop : A₁.exp (unitCircleToAngle.symm t) (v.atCyl (unitCircleToAngle.symm t, s)) =
        q.loop (unitCircleToAngle.symm t) := by
      obtain ⟨r, hr⟩ := Quotient.exists_rep (unitCircleToAngle.symm t)
      rw [← hr]
      change A₁.exp (r : FloerTime) (v.val !₂[r, s]) = q.loop (r : FloerTime)
      rw [v.supp !₂[r, s] (by change 2 ≤ |s|; rw [abs_of_nonpos (by linarith)]; linarith), A₁.center]
    simpa only [ContinuousMap.coe_mk, hloop] using hW t⟩
  positive := fun W _ hW => Filter.eventually_atTop.2 ⟨2, fun s hs t => by
    have hloop : A₁.exp (unitCircleToAngle.symm t) (v.atCyl (unitCircleToAngle.symm t, s)) =
        q.loop (unitCircleToAngle.symm t) := by
      obtain ⟨r, hr⟩ := Quotient.exists_rep (unitCircleToAngle.symm t)
      rw [← hr]
      change A₁.exp (r : FloerTime) (v.val !₂[r, s]) = q.loop (r : FloerTime)
      rw [v.supp !₂[r, s] (by change 2 ≤ |s|; rw [abs_of_nonneg (by linarith)]; linarith), A₁.center]
    simpa only [ContinuousMap.coe_mk, hloop] using hW t⟩

theorem mkNeckMap_outward_true (A₁ : FloerTube q) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ_dom : ∀ t u, ‖u‖ ≤ ρ → u ∈ A₁.dom t) (v : NeckLogVec A₁ k ρ) (y : PlaneCoord) :
    (mkNeckMap A₁ ρ hρ hρ_dom v).outward true y = A₁.exp (y 0 : FloerTime) (v.val y) := by
  have hy : !₂[y 0, y 1] = y := by ext i; fin_cases i <;> rfl
  change A₁.exp (y 0 : FloerTime) (v.val !₂[y 0, y 1]) = _
  rw [hy]

theorem mkNeckMap_eq_loop (A₁ : FloerTube q) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ_dom : ∀ t u, ‖u‖ ≤ ρ → u ∈ A₁.dom t) (v : NeckLogVec A₁ k ρ)
    (t : FloerTime) {s : ℝ} (hs : 2 ≤ |s|) :
    (mkNeckMap A₁ ρ hρ hρ_dom v).u (t, s) = q.loop t := by
  obtain ⟨r, rfl⟩ := Quotient.exists_rep t
  change A₁.exp (r : FloerTime) (v.val !₂[r, s]) = q.loop (r : FloerTime)
  rw [v.supp !₂[r, s] (by simpa only [Matrix.cons_val_one, Matrix.head_cons] using hs), A₁.center]

theorem mkNeckMap_weighted (hk4 : 4 ≤ k) (A₁ : FloerTube q) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ_dom : ∀ t u, ‖u‖ ≤ ρ → u ∈ A₁.dom t) (v : NeckLogVec A₁ k ρ) (δ : ℝ) :
    (mkNeckMap A₁ ρ hρ hρ_dom v).weighted k δ := by
  letI := T.σ.manifold
  letI := T.σ.finite
  refine ⟨?_, ?_⟩
  · intro x V hV hVc hpatch n e i
    refine isChartSobolev_of_compact_local hV hVc fun y₀ hy₀ => ?_
    let W : Set (ℝ × (Fin A₁.n → ℝ)) :=
      {z | z.2 ∈ A₁.dom (z.1 : FloerTime) ∧ A₁.exp (z.1 : FloerTime) z.2 ∈ (extChartAt T.I x).source}
    have hW : IsOpen W :=
      A₁.smoothExp.continuousOn.isOpen_inter_preimage A₁.openDom (isOpen_extChartAt_source x)
    let Φ : ℝ × (Fin A₁.n → ℝ) → Fin n → ℝ :=
      fun z => e (extChartAt T.I x (A₁.exp (z.1 : FloerTime) z.2))
    have hΦ : ContDiffOn ℝ ∞ Φ W := by
      have h1' : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A₁.n → ℝ)) T.I ∞
          (fun z : ℝ × (Fin A₁.n → ℝ) => A₁.exp (z.1 : FloerTime) z.2) W :=
        A₁.smoothExp.mono fun _ hz => hz.1
      have h2' : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A₁.n → ℝ)) 𝓘(ℝ, T.E) ∞
          (fun z : ℝ × (Fin A₁.n → ℝ) => extChartAt T.I x (A₁.exp (z.1 : FloerTime) z.2)) W :=
        (contMDiffOn_extChartAt (I := T.I) (x := x)).comp h1'
          (fun _ hz => by simpa [extChartAt_source] using hz.2)
      exact e.contDiff.comp_contDiffOn (by
        have h3 := (contMDiffOn_iff.1 h2').2 (0, 0) 0
        simpa [extChartAt_prod, extChartAt_model_space_eq_id] using h3)
    have hF_cont : Continuous (fun y : PlaneCoord => (y 0, v.val y)) :=
      (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.prod_mk v.cont
    have hy₀W : (y₀ 0, v.val y₀) ∈ W := by
      refine ⟨hρ_dom _ _ ((v.norm_le y₀).trans (by linarith)), ?_⟩
      rw [← mkNeckMap_outward_true A₁ ρ hρ hρ_dom v y₀]
      exact hpatch hy₀
    obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.1 (hW.preimage hF_cont) y₀ hy₀W
    let U₀ : Set PlaneCoord := ball y₀ (r₁ / 2)
    let B₀ : Set PlaneCoord := ball y₀ (r₁ / 4)
    have hclU₀ : closure U₀ ⊆ (fun y : PlaneCoord => (y 0, v.val y)) ⁻¹' W := fun y hy => by
      rw [closure_ball y₀ (by positivity)] at hy
      exact hball (mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith)))
    have hU₀c : IsCompact (closure U₀) := by rw [closure_ball y₀ (by positivity)]; exact isCompact_closedBall _ _
    have hBU : IsChartRelCompact B₀ U₀ :=
      ⟨by rw [closure_ball y₀ (by positivity)]; exact isCompact_closedBall _ _, fun y hy => by
        rw [closure_ball y₀ (by positivity)] at hy
        exact mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith))⟩
    obtain ⟨_, _, hsob_U₀⟩ := NeckLogVec.sobolev_and_enorm_le (A₁ := A₁) (k := k) (ρ := ρ) isOpen_ball hU₀c
    have hK_comp : IsCompact ((fun y : PlaneCoord => (y 0, v.val y)) '' closure U₀) :=
      hU₀c.image hF_cont
    have hKW : (fun y : PlaneCoord => (y 0, v.val y)) '' closure U₀ ⊆ W := by
      rintro _ ⟨y, hy, rfl⟩; exact hclU₀ hy
    have hRne : (∑ j, chartSobolevENorm U₀ k 2 (fun y => v.val y j)) ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun j _ =>
        FloerLinearization.Continuity.Norms.TgtPatch.enorm_ne isOpen_ball (hsob_U₀ v j).1
    obtain ⟨_, _, hcomp⟩ := compositionGeneralBound
      A₁.n n k hk4 U₀ B₀ isOpen_ball isOpen_ball hBU W _ hW hK_comp hKW Φ hΦ _ hRne
    have hres := (hcomp v.val v.cont.continuousOn
      (fun y hy => Set.mem_image_of_mem _ (subset_closure hy)) le_rfl).1
    refine ⟨B₀, isOpen_ball, mem_ball_self (by positivity), ?_⟩
    obtain ⟨G, hG⟩ := hres i
    refine ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩⟩
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y _
    show (mkNeckMap A₁ ρ hρ hρ_dom v).coord x e y i = Φ (y 0, v.val y) i
    simp only [FloerCylinderMap.coord, Φ, mkNeckMap_outward_true]
  · intro b
    cases b <;> refine ⟨A₁, 2, by norm_num, fun y hy => ?_, ?_⟩
    · have hloop : (mkNeckMap A₁ ρ hρ hρ_dom v).outward false y = q.loop (y 0 : FloerTime) :=
        mkNeckMap_eq_loop A₁ ρ hρ hρ_dom v (y 0 : FloerTime) (by simp [abs_of_nonneg (by linarith : (0 : ℝ) ≤ y 1), hy])
      change (mkNeckMap A₁ ρ hρ hρ_dom v).outward false y ∈ A₁.image (y 0 : FloerTime)
      rw [hloop]; simpa only [A₁.center] using (A₁.log_exp (y 0 : FloerTime) 0 (A₁.zero _)).1
    · refine ⟨fun _ _ _ => 0, fun i ab _ => ⟨?_, fun _ => rfl, aestronglyMeasurable_const⟩, ?_⟩
      · have h0 : (fun y => (mkNeckMap A₁ ρ hρ hρ_dom v).logAt false A₁ y i) =ᵐ[volume.restrict (endStrip 2)]
            fun _ => (0 : ℝ) := by
          filter_upwards [ae_restrict_mem (isOpen_endStrip' 2).measurableSet] with y hy
          have hy2 : 2 ≤ y 1 := (show 2 < y 1 from hy).le
          have hloop : (mkNeckMap A₁ ρ hρ hρ_dom v).outward false y = q.loop (y 0 : FloerTime) :=
            mkNeckMap_eq_loop A₁ ρ hρ hρ_dom v (y 0 : FloerTime) (by simp [abs_of_nonneg (by linarith : (0 : ℝ) ≤ y 1), hy2])
          change A₁.log (y 0 : FloerTime) ((mkNeckMap A₁ ρ hρ hρ_dom v).outward false y) i = 0
          rw [hloop, A₁.log_center]; rfl
        refine (chartWeakDerivWord_congr _ _ h0 _).2 ?_
        change chartWeakDerivWord _ (chartDirectionWord ab) (fun _ => 0) (fun _ => 0)
        induction (chartDirectionWord ab) with
        | nil => exact EventuallyEq.rfl
        | cons _ _ ih =>
          exact ⟨fun _ => 0, ih,
            fun _ _ => ⟨_, self_mem_nhdsWithin, integrableOn_zero⟩,
            fun _ _ => ⟨_, self_mem_nhdsWithin, integrableOn_zero⟩,
            fun _ _ => by simp⟩
      · simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, ENNReal.ofReal_zero,
          lintegral_zero, Finset.sum_const_zero, ENNReal.zero_lt_top]
    · have hloop : (mkNeckMap A₁ ρ hρ hρ_dom v).outward true y = q.loop (y 0 : FloerTime) :=
        mkNeckMap_eq_loop A₁ ρ hρ hρ_dom v (y 0 : FloerTime) (by simp [abs_of_nonneg (by linarith : (0 : ℝ) ≤ y 1), hy])
      change (mkNeckMap A₁ ρ hρ hρ_dom v).outward true y ∈ A₁.image (y 0 : FloerTime)
      rw [hloop]; simpa only [A₁.center] using (A₁.log_exp (y 0 : FloerTime) 0 (A₁.zero _)).1
    · refine ⟨fun _ _ _ => 0, fun i ab _ => ⟨?_, fun _ => rfl, aestronglyMeasurable_const⟩, ?_⟩
      · have h0 : (fun y => (mkNeckMap A₁ ρ hρ hρ_dom v).logAt true A₁ y i) =ᵐ[volume.restrict (endStrip 2)]
            fun _ => (0 : ℝ) := by
          filter_upwards [ae_restrict_mem (isOpen_endStrip' 2).measurableSet] with y hy
          have hy2 : 2 ≤ y 1 := (show 2 < y 1 from hy).le
          have hloop : (mkNeckMap A₁ ρ hρ hρ_dom v).outward true y = q.loop (y 0 : FloerTime) :=
            mkNeckMap_eq_loop A₁ ρ hρ hρ_dom v (y 0 : FloerTime) (by simp [abs_of_nonneg (by linarith : (0 : ℝ) ≤ y 1), hy2])
          change A₁.log (y 0 : FloerTime) ((mkNeckMap A₁ ρ hρ hρ_dom v).outward true y) i = 0
          rw [hloop, A₁.log_center]; rfl
        refine (chartWeakDerivWord_congr _ _ h0 _).2 ?_
        change chartWeakDerivWord _ (chartDirectionWord ab) (fun _ => 0) (fun _ => 0)
        induction (chartDirectionWord ab) with
        | nil => exact EventuallyEq.rfl
        | cons _ _ ih =>
          exact ⟨fun _ => 0, ih,
            fun _ _ => ⟨_, self_mem_nhdsWithin, integrableOn_zero⟩,
            fun _ _ => ⟨_, self_mem_nhdsWithin, integrableOn_zero⟩,
            fun _ _ => by simp⟩
      · simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, ENNReal.ofReal_zero,
          lintegral_zero, Finset.sum_const_zero, ENNReal.zero_lt_top]

/-- Package `mkNeckMap` as a `FloerStage T q q k δ 0` with the same path as `constOrbitStage`. -/
def mkNeckStage (m₁ : FloerModelledDatum T p q k δ) (A₁ : FloerTube q)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ_dom : ∀ t u, ‖u‖ ≤ ρ → u ∈ A₁.dom t)
    (v : NeckLogVec A₁ k ρ) : FloerStage T q q k δ 0 where
  path := (constOrbitStage m₁ A₁).path
  small := (constOrbitStage m₁ A₁).small
  map := mkNeckMap A₁ ρ hρ hρ_dom v
  weighted := mkNeckMap_weighted (le_trans (by norm_num) m₁.stage.small.1) A₁ ρ hρ hρ_dom v δ
  left := fun _ _ => ⟨rfl, rfl⟩
  right := fun _ _ => ⟨rfl, rfl⟩

theorem isChartSobolev_sub_neck {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f g : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) (hg : IsChartSobolev U k 2 g) :
    IsChartSobolev U k 2 (fun z => f z - g z) := by
  obtain ⟨Gf, hGf⟩ := hf
  obtain ⟨Gg, hGg⟩ := hg
  exact ⟨fun ab z => Gf ab z - Gg ab z, fun ab hab =>
    ⟨Topo.word_sub hU _ _ _ _ _ (hGf ab hab).1 (hGg ab hab).1, (hGf ab hab).2.sub (hGg ab hab).2⟩⟩

theorem isChartSobolev_add_neck {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f g : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) (hg : IsChartSobolev U k 2 g) :
    IsChartSobolev U k 2 (fun z => f z + g z) := by
  obtain ⟨Gf, hGf⟩ := hf
  obtain ⟨Gg, hGg⟩ := hg
  exact ⟨fun ab z => Gf ab z + Gg ab z, fun ab hab =>
    ⟨Topo.word_add hU _ _ _ _ _ (hGf ab hab).1 (hGg ab hab).1, (hGf ab hab).2.add (hGg ab hab).2⟩⟩

theorem enorm_add_le_neck {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f g : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) (hg : IsChartSobolev U k 2 g) :
    chartSobolevENorm U k 2 (fun z => f z + g z) ≤
      chartSobolevENorm U k 2 f + chartSobolevENorm U k 2 g := by
  have hf_ne : chartSobolevENorm U k 2 f ≠ ⊤ :=
    FloerLinearization.Continuity.Norms.TgtPatch.enorm_ne hU hf
  have hg_ne : chartSobolevENorm U k 2 g ≠ ⊤ :=
    FloerLinearization.Continuity.Norms.TgtPatch.enorm_ne hU hg
  have hle_eps : ∀ ε : ℝ, 0 < ε →
      chartSobolevENorm U k 2 (fun z => f z + g z) ≤
        chartSobolevENorm U k 2 f + chartSobolevENorm U k 2 g + ENNReal.ofReal (2 * ε) := by
    intro ε hε
    set a : ℝ := (chartSobolevENorm U k 2 f).toReal + ε
    set b : ℝ := (chartSobolevENorm U k 2 g).toReal + ε
    have ha : 0 < a := by dsimp [a]; linarith [ENNReal.toReal_nonneg (a := chartSobolevENorm U k 2 f)]
    have hb : 0 < b := by dsimp [b]; linarith [ENNReal.toReal_nonneg (a := chartSobolevENorm U k 2 g)]
    have hpow_f_lt : chartSobolevNormPow U k 2 f < ENNReal.ofReal (a ^ 2) := by
      have h1 : chartSobolevENorm U k 2 f < ENNReal.ofReal a := by
        rw [← ENNReal.ofReal_toReal hf_ne]
        exact (ENNReal.ofReal_lt_ofReal_iff ha).2 (by dsimp [a]; linarith)
      have h2 := ENNReal.rpow_lt_rpow h1 (show (0 : ℝ) < 2 by norm_num)
      have h3 : (chartSobolevENorm U k 2 f) ^ (2 : ℝ) = chartSobolevNormPow U k 2 f := by
        unfold chartSobolevENorm; rw [← ENNReal.rpow_mul]; norm_num
      rw [h3, ENNReal.ofReal_rpow_of_pos ha] at h2
      simpa only [Real.rpow_two] using h2
    have hpow_g_lt : chartSobolevNormPow U k 2 g < ENNReal.ofReal (b ^ 2) := by
      have h1 : chartSobolevENorm U k 2 g < ENNReal.ofReal b := by
        rw [← ENNReal.ofReal_toReal hg_ne]
        exact (ENNReal.ofReal_lt_ofReal_iff hb).2 (by dsimp [b]; linarith)
      have h2 := ENNReal.rpow_lt_rpow h1 (show (0 : ℝ) < 2 by norm_num)
      have h3 : (chartSobolevENorm U k 2 g) ^ (2 : ℝ) = chartSobolevNormPow U k 2 g := by
        unfold chartSobolevENorm; rw [← ENNReal.rpow_mul]; norm_num
      rw [h3, ENNReal.ofReal_rpow_of_pos hb] at h2
      simpa only [Real.rpow_two] using h2
    obtain ⟨Gf, hGf, hJf⟩ : ∃ Gf, ∃ _ : HasChartWeakJet U k 2 f Gf, chartJetNormPow U k 2 Gf < ENNReal.ofReal (a ^ 2) := by
      simpa only [chartSobolevNormPow, iInf_lt_iff] using hpow_f_lt
    obtain ⟨Gg, hGg, hJg⟩ : ∃ Gg, ∃ _ : HasChartWeakJet U k 2 g Gg, chartJetNormPow U k 2 Gg < ENNReal.ofReal (b ^ 2) := by
      simpa only [chartSobolevNormPow, iInf_lt_iff] using hpow_g_lt
    have hjet : HasChartWeakJet U k 2 (fun z => f z + g z) (fun ab z => Gf ab z + Gg ab z) :=
      fun ab hab => ⟨Topo.word_add hU _ _ _ _ _ (hGf ab hab).1 (hGg ab hab).1,
        (hGf ab hab).2.add (hGg ab hab).2⟩
    set c₁ : ℝ := 1 + b / a
    set c₂ : ℝ := 1 + a / b
    have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
    have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
    have hpw : ∀ ab y, ENNReal.ofReal ((Gf ab y + Gg ab y) ^ 2) ≤
        ENNReal.ofReal c₁ * ENNReal.ofReal ((Gf ab y) ^ 2) +
        ENNReal.ofReal c₂ * ENNReal.ofReal ((Gg ab y) ^ 2) := fun ab y => by
      rw [← ENNReal.ofReal_mul hc₁.le, ← ENNReal.ofReal_mul hc₂.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : 0 ≤ (b * Gf ab y - a * Gg ab y) ^ 2 := sq_nonneg _
      have halg : a * b * (c₁ * (Gf ab y) ^ 2 + c₂ * (Gg ab y) ^ 2 - (Gf ab y + Gg ab y) ^ 2) =
          (b * Gf ab y - a * Gg ab y) ^ 2 := by
        dsimp only [c₁, c₂]; field_simp [ha.ne', hb.ne']; ring
      have habp : 0 < a * b := mul_pos ha hb
      nlinarith
    have hpow_le : chartJetNormPow U k 2 (fun ab z => Gf ab z + Gg ab z) ≤ ENNReal.ofReal ((a + b) ^ 2) := by
      rw [Tube.jetPow_eq]
      have hsum : (∑ ab ∈ chartMultiIndices k, ∫⁻ y in U, ENNReal.ofReal ((Gf ab y + Gg ab y) ^ 2)) ≤
          ENNReal.ofReal c₁ * chartJetNormPow U k 2 Gf + ENNReal.ofReal c₂ * chartJetNormPow U k 2 Gg := by
        rw [Tube.jetPow_eq, Tube.jetPow_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ab hab => ?_
        have hmf : AEMeasurable (fun y => ENNReal.ofReal c₁ * ENNReal.ofReal ((Gf ab y) ^ 2))
            (volume.restrict U) := by
          have heq : (fun y => ENNReal.ofReal c₁ * ENNReal.ofReal ((Gf ab y) ^ 2)) =
              fun y => ENNReal.ofReal (c₁ * (Gf ab y) ^ 2) := by
            funext y; exact (ENNReal.ofReal_mul hc₁.le).symm
          rw [heq]
          exact (((hGf ab hab).2.aestronglyMeasurable.pow 2).const_mul c₁).aemeasurable.ennreal_ofReal
        refine (lintegral_mono (hpw ab)).trans ?_
        rw [lintegral_add_left' hmf,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine hsum.trans ((add_le_add (mul_le_mul_left' hJf.le _) (mul_le_mul_left' hJg.le _)).trans_eq ?_)
      rw [← ENNReal.ofReal_mul hc₁.le, ← ENNReal.ofReal_mul hc₂.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; dsimp [c₁, c₂]; field_simp [ha.ne', hb.ne']; ring
    have hnn : 0 ≤ a + b := by positivity
    refine (Tube.enorm_le_jet hjet).trans ((ENNReal.rpow_le_rpow hpow_le (by norm_num)).trans_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.rpow_two, ← Real.rpow_mul hnn]
    norm_num
    have hab_eq : a + b = (chartSobolevENorm U k 2 f).toReal + (chartSobolevENorm U k 2 g).toReal + 2 * ε := by
      dsimp [a, b]; ring
    rw [hab_eq, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hf_ne, ENNReal.ofReal_toReal hg_ne]
  have hfg_ne : chartSobolevENorm U k 2 (fun z => f z + g z) ≠ ⊤ :=
    FloerLinearization.Continuity.Norms.TgtPatch.enorm_ne hU (isChartSobolev_add_neck hU hf hg)
  rw [← ENNReal.ofReal_toReal hfg_ne, ← ENNReal.ofReal_toReal hf_ne, ← ENNReal.ofReal_toReal hg_ne,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε => ?_)
  have h1 := hle_eps (ε / 2) (half_pos hε)
  rw [← ENNReal.ofReal_toReal hfg_ne, ← ENNReal.ofReal_toReal hf_ne, ← ENNReal.ofReal_toReal hg_ne,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  linarith

theorem enorm_smul_le_neck {U : Set PlaneCoord} {k : ℕ} (c : ℝ)
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) :
    chartSobolevENorm U k 2 (fun z => c * f z) ≤ ENNReal.ofReal |c| * chartSobolevENorm U k 2 f := by
  have hword : ∀ (w : List PlaneCoord) (f₀ g₀ : PlaneCoord → ℝ),
      chartWeakDerivWord U w f₀ g₀ →
      chartWeakDerivWord U w (fun z => c * f₀ z) (fun z => c * g₀ z) := by
    intro w
    induction w with
    | nil =>
      intro f₀ g₀ h
      filter_upwards [h] with y hy; exact congrArg (c * ·) hy
    | cons d w ih =>
      intro f₀ g₀ ⟨m, hw, hd⟩
      exact ⟨fun y => c * m y, ih f₀ m hw, chartWeakDeriv_const_mul_left c hd⟩
  have hjet_c : ∀ {G : ℕ × ℕ → PlaneCoord → ℝ}, HasChartWeakJet U k 2 f G →
      HasChartWeakJet U k 2 (fun z => c * f z) (fun ab z => c * G ab z) ∧
      chartJetNormPow U k 2 (fun ab z => c * G ab z) =
        ENNReal.ofReal (c ^ 2) * chartJetNormPow U k 2 G := by
    intro G hG
    refine ⟨fun ab hab => ⟨hword _ _ _ (hG ab hab).1, (hG ab hab).2.const_mul c⟩, ?_⟩
    rw [Tube.jetPow_eq, Tube.jetPow_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg c), mul_pow]
  have hpow : chartSobolevNormPow U k 2 (fun z => c * f z) ≤
      ENNReal.ofReal (c ^ 2) * chartSobolevNormPow U k 2 f := by
    by_cases hc : c = 0
    · subst hc
      obtain ⟨G₀, hG₀⟩ := hf
      have h0 := hjet_c hG₀
      refine (iInf₂_le (fun ab z => (0 : ℝ) * G₀ ab z) h0.1).trans ?_
      rw [h0.2]; simp
    · have hne : ENNReal.ofReal (c ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (sq_pos_of_ne_zero hc)).ne'
      unfold chartSobolevNormPow
      rw [ENNReal.mul_iInf_of_ne hne ENNReal.ofReal_ne_top]
      refine le_iInf fun G => ?_
      rw [ENNReal.mul_iInf_of_ne hne ENNReal.ofReal_ne_top]
      refine le_iInf fun hG => ?_
      obtain ⟨hGc, heq⟩ := hjet_c hG
      rw [← heq]
      exact iInf₂_le (fun ab z => c * G ab z) hGc
  unfold chartSobolevENorm
  calc (chartSobolevNormPow U k 2 (fun z => c * f z)) ^ (1 / (2 : ℝ))
      ≤ (ENNReal.ofReal (c ^ 2) * chartSobolevNormPow U k 2 f) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow hpow (by norm_num)
    _ = (ENNReal.ofReal (c ^ 2)) ^ (1 / (2 : ℝ)) * (chartSobolevNormPow U k 2 f) ^ (1 / (2 : ℝ)) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    _ = ENNReal.ofReal |c| * (chartSobolevNormPow U k 2 f) ^ (1 / (2 : ℝ)) := by
        congr 1
        rw [← sq_abs c, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
          ← Real.rpow_two |c|, ← Real.rpow_mul (abs_nonneg c)]
        norm_num

/-- Uniform neighborhood criterion in `(FloerStage T q q k δ 0, FloerStage.standard T q q k δ 0)`:
any neighborhood `V` of `constOrbitStage m₁ A₁` contains `mkNeckStage ... v` whenever
`‖v.val y‖ ≤ η` everywhere and `chartSobolevENorm neckBox k 2 (v.val · j) ≤ ENNReal.ofReal η`. -/
theorem mkNeckStage_mem_nhds
    (m₁ : FloerModelledDatum T p q k δ) (A₁ : FloerTube q)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ_dom : ∀ t u, ‖u‖ ≤ ρ → u ∈ A₁.dom t)
    {V : Set (FloerStage T q q k δ 0)}
    (hV : V ∈ @nhds _ (FloerStage.standard T q q k δ 0) (constOrbitStage m₁ A₁)) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ρ / 2 ∧
      ∀ (v : NeckLogVec A₁ k ρ),
        (∀ y, ‖v.val y‖ ≤ η) →
        (∀ j, chartSobolevENorm neckBox k 2 (fun y => v.val y j) ≤ ENNReal.ofReal η) →
        mkNeckStage m₁ A₁ ρ hρ hρ_dom v ∈ V := by
  letI := T.σ.manifold
  letI := T.σ.finite
  let sq := constOrbitStage m₁ A₁
  have hk4 : 4 ≤ k := le_trans (by norm_num) m₁.stage.small.1
  let Bset (η : ℝ) : Set (NeckLogVec A₁ k ρ) :=
    {v | (∀ y, ‖v.val y‖ ≤ η) ∧
      (∀ j, chartSobolevENorm neckBox k 2 (fun y => v.val y j) ≤ ENNReal.ofReal η)}
  let F0 : Filter (NeckLogVec A₁ k ρ) := ⨅ (η : ℝ) (_ : 0 < η), Filter.principal (Bset η)
  have hbasis : F0.HasBasis (fun η : ℝ => 0 < η) Bset := by
    refine Filter.hasBasis_biInf_principal ?_ (Set.nonempty_Ioi)
    intro η₁ hη₁ η₂ hη₂
    refine ⟨min η₁ η₂, show (0 : ℝ) < min η₁ η₂ from lt_min hη₁ hη₂, fun v hv => ⟨fun y => (hv.1 y).trans (min_le_left _ _),
      fun j => (hv.2 j).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩,
      fun v hv => ⟨fun y => (hv.1 y).trans (min_le_right _ _),
      fun j => (hv.2 j).trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))⟩⟩
  have htend : @Tendsto (NeckLogVec A₁ k ρ) (FloerStage T q q k δ 0)
      (mkNeckStage m₁ A₁ ρ hρ hρ_dom) F0 (@nhds _ (FloerStage.standard T q q k δ 0) sq) := by
    have htop_eq := (floerTopologyAnalysis T q q k δ).2 0 (fun b => match b with | true => A₁ | false => A₁) 2 (by norm_num)
    rw [← htop_eq]
    letI : TopologicalSpace (FloerPair T q q) := TopologicalSpace.generateFrom
      {s | FloerBasic k δ (fun b => {match b with | true => A₁ | false => A₁}) 2 s}
    change @Tendsto (NeckLogVec A₁ k ρ) (FloerStage T q q k δ 0) (mkNeckStage m₁ A₁ ρ hρ hρ_dom) F0
      (@nhds _ (TopologicalSpace.induced FloerStage.view inferInstance) sq)
    rw [nhds_induced, Filter.tendsto_comap_iff, TopologicalSpace.nhds_generateFrom, tendsto_iInf]
    rintro s
    rw [tendsto_iInf]
    rintro ⟨hs_mem, hs_basic⟩
    rw [tendsto_principal]
    cases hs_basic with
    | h a x j K _ _ ε _ =>
      exact Filter.Eventually.of_forall fun _ => hs_mem
    | j a x u j K _ _ ε _ =>
      exact Filter.Eventually.of_forall fun _ => hs_mem
    | tail a _ b B hB N hN _ ε _ =>
      cases b with
      | true =>
        have hBA : B = A₁ := Set.mem_singleton_iff.1 hB
        subst B
        refine Filter.Eventually.of_forall fun v => ?_
        have heq_out : ∀ y : PlaneCoord, N ≤ y 1 →
            (mkNeckStage m₁ A₁ ρ hρ hρ_dom v).map.outward true y = sq.map.outward true y := fun y hy => by
          have h2 : 2 ≤ y 1 := hN.trans hy
          exact mkNeckMap_eq_loop A₁ ρ hρ hρ_dom v (y 0 : FloerTime)
            (by simp only [↓reduceIte, abs_of_nonneg (by linarith : (0 : ℝ) ≤ y 1)]; exact h2)
        refine ⟨fun y hy => by
          change (mkNeckStage m₁ A₁ ρ hρ hρ_dom v).map.outward true y ∈ A₁.image (y 0 : FloerTime)
          rw [heq_out y hy]; exact hs_mem.1 y hy, ?_⟩
        obtain ⟨G, hG, hlt⟩ := hs_mem.2
        refine ⟨G, fun i ab hab => ?_, hlt⟩
        have hae : (fun y => ((mkNeckStage m₁ A₁ ρ hρ hρ_dom v).map.logAt true A₁ y - a.logAt true A₁ y) i) =ᵐ[volume.restrict (endStrip N)]
            (fun y => (sq.map.logAt true A₁ y - a.logAt true A₁ y) i) := by
          filter_upwards [ae_restrict_mem (isOpen_endStrip' N).measurableSet] with y hy
          simp only [Pi.sub_apply, FloerCylinderMap.logAt, heq_out y (show N < y 1 from hy).le]
        exact ⟨(chartWeakDerivWord_congr _ _ hae _).2 (hG i ab hab).1, (hG i ab hab).2⟩
      | false =>
        have hBA : B = A₁ := Set.mem_singleton_iff.1 hB
        subst B
        refine Filter.Eventually.of_forall fun v => ?_
        have heq_out : ∀ y : PlaneCoord, N ≤ y 1 →
            (mkNeckStage m₁ A₁ ρ hρ hρ_dom v).map.outward false y = sq.map.outward false y := fun y hy => by
          have h2 : 2 ≤ y 1 := hN.trans hy
          exact mkNeckMap_eq_loop A₁ ρ hρ hρ_dom v (y 0 : FloerTime)
            (by simp only [Bool.false_eq_true, ↓reduceIte, abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ y 1)]; exact h2)
        refine ⟨fun y hy => by
          change (mkNeckStage m₁ A₁ ρ hρ hρ_dom v).map.outward false y ∈ A₁.image (y 0 : FloerTime)
          rw [heq_out y hy]; exact hs_mem.1 y hy, ?_⟩
        obtain ⟨G, hG, hlt⟩ := hs_mem.2
        refine ⟨G, fun i ab hab => ?_, hlt⟩
        have hae : (fun y => ((mkNeckStage m₁ A₁ ρ hρ hρ_dom v).map.logAt false A₁ y - a.logAt false A₁ y) i) =ᵐ[volume.restrict (endStrip N)]
            (fun y => (sq.map.logAt false A₁ y - a.logAt false A₁ y) i) := by
          filter_upwards [ae_restrict_mem (isOpen_endStrip' N).measurableSet] with y hy
          simp only [Pi.sub_apply, FloerCylinderMap.logAt, heq_out y (show N < y 1 from hy).le]
        exact ⟨(chartWeakDerivWord_congr _ _ hae _).2 (hG i ab hab).1, (hG i ab hab).2⟩
    | core a ha x U hU hUc haU n e ε hε =>
      -- Every `y₀ ∈ closure U` has a ball `B₀(y₀)` where `‖coord(v) - coord(0)‖_{W^{k,2}(B₀)}` is controlled
      have hball_ex : ∀ y₀ ∈ closure U, ∃ rad : ℝ, 0 < rad ∧
          ∀ εb : ℝ, 0 < εb → ∃ ηb : ℝ, 0 < ηb ∧ ∀ v ∈ Bset ηb,
            (∀ y ∈ closure (ball y₀ rad), (mkNeckMap A₁ ρ hρ hρ_dom v).outward true y ∈ (extChartAt T.I x).source) ∧
            ∀ i : Fin n, chartSobolevENorm (ball y₀ rad) k 2
              (fun y => (mkNeckMap A₁ ρ hρ hρ_dom v).coord x e y i - sq.map.coord x e y i) < ENNReal.ofReal εb := by
        intro y₀ hy₀
        let W : Set (ℝ × (Fin A₁.n → ℝ)) :=
          {z | z.2 ∈ A₁.dom (z.1 : FloerTime) ∧ A₁.exp (z.1 : FloerTime) z.2 ∈ (extChartAt T.I x).source}
        have hW : IsOpen W :=
          A₁.smoothExp.continuousOn.isOpen_inter_preimage A₁.openDom (isOpen_extChartAt_source x)
        let Φ : ℝ × (Fin A₁.n → ℝ) → Fin n → ℝ :=
          fun z => e (extChartAt T.I x (A₁.exp (z.1 : FloerTime) z.2))
        have hΦ : ContDiffOn ℝ ∞ Φ W := by
          have h1' : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A₁.n → ℝ)) T.I ∞
              (fun z : ℝ × (Fin A₁.n → ℝ) => A₁.exp (z.1 : FloerTime) z.2) W :=
            A₁.smoothExp.mono fun _ hz => hz.1
          have h2' : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A₁.n → ℝ)) 𝓘(ℝ, T.E) ∞
              (fun z : ℝ × (Fin A₁.n → ℝ) => extChartAt T.I x (A₁.exp (z.1 : FloerTime) z.2)) W :=
            (contMDiffOn_extChartAt (I := T.I) (x := x)).comp h1'
              (fun _ hz => by simpa [extChartAt_source] using hz.2)
          exact e.contDiff.comp_contDiffOn (by
            have h3 := (contMDiffOn_iff.1 h2').2 (0, 0) 0
            simpa [extChartAt_prod, extChartAt_model_space_eq_id] using h3)
        have hy₀W : (y₀ 0, (0 : Fin A₁.n → ℝ)) ∈ W := by
          refine ⟨A₁.zero _, ?_⟩
          rw [A₁.center]; exact hs_mem.1 hy₀
        obtain ⟨r₁, hr₁, hballW⟩ := Metric.isOpen_iff.1 hW (y₀ 0, (0 : Fin A₁.n → ℝ)) hy₀W
        let U₀ : Set PlaneCoord := ball y₀ (r₁ / 2)
        let B₀ : Set PlaneCoord := ball y₀ (r₁ / 4)
        have hU₀c : IsCompact (closure U₀) := by rw [closure_ball y₀ (by positivity)]; exact isCompact_closedBall _ _
        have hBU : IsChartRelCompact B₀ U₀ :=
          ⟨by rw [closure_ball y₀ (by positivity)]; exact isCompact_closedBall _ _, fun y hy => by
            rw [closure_ball y₀ (by positivity)] at hy
            exact mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith))⟩
        let K : Set (ℝ × (Fin A₁.n → ℝ)) := closedBall (y₀ 0) (r₁ / 2) ×ˢ closedBall (0 : Fin A₁.n → ℝ) (r₁ / 2)
        have hK_comp : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
        have hKW : K ⊆ W := fun z ⟨hz1, hz2⟩ => by
          refine hballW (Metric.mem_ball.2 ?_)
          rw [Prod.dist_eq]
          exact max_lt ((mem_closedBall.1 hz1).trans_lt (by linarith))
            ((mem_closedBall.1 hz2).trans_lt (by linarith))
        have hv₀_sob : ∀ j : Fin A₁.n, IsChartSobolev U₀ k 2 (fun _ => (0 : ℝ)) := fun _ =>
          ⟨fun _ _ => 0, fun ab _ => ⟨by
            change chartWeakDerivWord U₀ (chartDirectionWord ab) (fun _ => 0) (fun _ => 0)
            induction (chartDirectionWord ab) with
            | nil => exact EventuallyEq.rfl
            | cons _ _ ih =>
              exact ⟨fun _ => 0, ih,
                fun _ _ => ⟨U₀, self_mem_nhdsWithin, integrableOn_zero⟩,
                fun _ _ => ⟨U₀, self_mem_nhdsWithin, integrableOn_zero⟩,
                fun _ _ => by simp⟩,
            Memℒp.zero⟩⟩
        obtain ⟨C_box, hC_box, hsob_U₀⟩ := NeckLogVec.sobolev_and_enorm_le (A₁ := A₁) (k := k) (ρ := ρ) isOpen_ball hU₀c
        refine ⟨r₁ / 4, by positivity, fun εb hεb => ?_⟩
        have hcoord0_le : ∀ y : PlaneCoord, |y 0 - y₀ 0| ≤ ‖y - y₀‖ := fun y => by
          rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
          refine Real.sqrt_le_sqrt ?_
          have h1 := Finset.single_le_sum (f := fun i : Fin 2 => ‖(y - y₀) i‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 2))
          simpa only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using h1
        obtain ⟨ηc, hηc, hcomp⟩ := comp_enorm_tendsto hk4 isOpen_ball hU₀c isOpen_ball hBU
          hW hK_comp hKW Φ hΦ (fun _ => (0 : Fin A₁.n → ℝ)) continuousOn_const
          (fun y hy => ⟨mem_closedBall.2 (by
            rw [Real.dist_eq]
            exact (hcoord0_le y).trans (by rw [← dist_eq_norm]; exact (mem_ball.1 hy).le)),
            mem_closedBall_self (by positivity)⟩)
          hv₀_sob hεb
        let denom : ℝ := ((A₁.n : ℝ) + 1) * (((chartMultiIndices k).card * C_box : ℕ) : ℝ) + 1
        have hdenom : 0 < denom := by dsimp [denom]; positivity
        let ηb : ℝ := min (r₁ / 2) (ηc / denom)
        have hηb : 0 < ηb := lt_min (by positivity) (div_pos hηc hdenom)
        refine ⟨ηb, hηb, fun v hv => ?_⟩
        have hK_mem : ∀ y ∈ closure U₀, (y 0, v.val y) ∈ K := fun y hy => by
          rw [closure_ball y₀ (by positivity), mem_closedBall] at hy
          refine ⟨mem_closedBall.2 ?_, mem_closedBall.2 ?_⟩
          · rw [Real.dist_eq]
            exact (hcoord0_le y).trans (by rwa [← dist_eq_norm])
          · rw [dist_zero_right]
            exact (hv.1 y).trans (min_le_left _ _)
        refine ⟨fun y hy => ?_, fun i => ?_⟩
        · rw [mkNeckMap_outward_true]
          exact (hKW (hK_mem y (subset_closure (hBU.2 hy)))).2
        · have hsum_le : (∑ j : Fin A₁.n, chartSobolevENorm U₀ k 2 (fun y => v.val y j - 0)) ≤ ENNReal.ofReal ηc := by
            simp only [sub_zero]
            calc (∑ j : Fin A₁.n, chartSobolevENorm U₀ k 2 (fun y => v.val y j))
                ≤ ∑ _j : Fin A₁.n, ((chartMultiIndices k).card * C_box : ℝ≥0∞) * ENNReal.ofReal ηb :=
                  Finset.sum_le_sum fun j _ => (hsob_U₀ v j).2.trans (mul_le_mul_left' (hv.2 j) _)
              _ = (A₁.n : ℝ≥0∞) * (((chartMultiIndices k).card * C_box : ℕ) : ℝ≥0∞) * ENNReal.ofReal ηb := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]; push_cast; rfl
              _ ≤ ENNReal.ofReal denom * ENNReal.ofReal (ηc / denom) := by
                  refine mul_le_mul' ?_ (ENNReal.ofReal_le_ofReal (min_le_right _ _))
                  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
                  refine ENNReal.ofReal_le_ofReal ?_
                  dsimp [denom]; nlinarith [Nat.cast_nonneg (α := ℝ) A₁.n, Nat.cast_nonneg (α := ℝ) ((chartMultiIndices k).card * C_box)]
              _ = ENNReal.ofReal ηc := by
                  rw [← ENNReal.ofReal_mul hdenom.le, mul_div_cancel₀ _ hdenom.ne']
          have hbd := (hcomp v.val v.cont.continuousOn (fun y hy => hK_mem y (subset_closure hy)) hsum_le).2
          have hcongr : chartSobolevENorm B₀ k 2
              (fun y => (mkNeckMap A₁ ρ hρ hρ_dom v).coord x e y i - sq.map.coord x e y i) =
              chartSobolevENorm B₀ k 2 (fun y => Φ (y 0, v.val y) i - Φ (y 0, 0) i) := by
            have hae : (fun y => (mkNeckMap A₁ ρ hρ hρ_dom v).coord x e y i - sq.map.coord x e y i) =ᵐ[volume.restrict B₀]
                (fun y => Φ (y 0, v.val y) i - Φ (y 0, 0) i) :=
              Filter.Eventually.of_forall fun y => by
                simp only [FloerCylinderMap.coord, Φ, mkNeckMap_outward_true]
                change e (extChartAt T.I x (A₁.exp (y 0 : FloerTime) (v.val y))) i -
                    e (extChartAt T.I x (q.loop (y 0 : FloerTime))) i =
                  e (extChartAt T.I x (A₁.exp (y 0 : FloerTime) (v.val y))) i -
                    e (extChartAt T.I x (A₁.exp (y 0 : FloerTime) 0)) i
                rw [A₁.center]
            unfold chartSobolevENorm chartSobolevNormPow
            congr 1
            exact le_antisymm
              (le_iInf₂ fun G hG => iInf₂_le G fun ab hab =>
                ⟨(chartWeakDerivWord_congr _ _ hae _).2 (hG ab hab).1, (hG ab hab).2⟩)
              (le_iInf₂ fun G hG => iInf₂_le G fun ab hab =>
                ⟨(chartWeakDerivWord_congr _ _ hae _).1 (hG ab hab).1, (hG ab hab).2⟩)
          rw [hcongr]
          exact (Finset.single_le_sum (f := fun j : Fin n => chartSobolevENorm B₀ k 2
            (fun y => Φ (y 0, v.val y) j - Φ (y 0, 0) j)) (fun _ _ => zero_le _) (Finset.mem_univ i)).trans_lt hbd
      choose rad hrad hrad_bd using hball_ex
      have hcov : closure U ⊆ ⋃ y : closure U, ball y.1 (rad y.1 y.2) := fun y hy =>
        Set.mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hrad y hy)⟩
      obtain ⟨s, hs⟩ := hUc.elim_finite_subcover (fun y : closure U => ball y.1 (rad y.1 y.2))
        (fun _ => isOpen_ball) hcov
      letI : Fintype s := Finset.fintypeCoeSort s
      have hU_cov : U ⊆ ⋃ j : s, ball j.1.1 (rad j.1.1 j.1.2) := fun y hy => by
        obtain ⟨j, hj, hmem⟩ := Set.mem_iUnion₂.1 (hs (subset_closure hy))
        exact Set.mem_iUnion.2 ⟨⟨j, hj⟩, hmem⟩
      -- Choose uniform positive gap across all `i : Fin n`
      have hgap_ex : ∃ δg : ℝ, 0 < δg ∧ ∀ i : Fin n,
          chartSobolevENorm U k 2 (fun z => sq.map.coord x e z i - a.coord x e z i) + ENNReal.ofReal δg <
            ENNReal.ofReal ε := by
        have hgap_i : ∀ i : Fin n, ∃ δi : ℝ, 0 < δi ∧
            chartSobolevENorm U k 2 (fun z => sq.map.coord x e z i - a.coord x e z i) + ENNReal.ofReal δi <
              ENNReal.ofReal ε := fun i => by
          have hlt := hs_mem.2 i
          set v_en : ℝ≥0∞ := chartSobolevENorm U k 2 (fun z => sq.map.coord x e z i - a.coord x e z i)
          have hne : v_en ≠ ⊤ := (lt_trans hlt ENNReal.ofReal_lt_top).ne
          set r_en : ℝ := v_en.toReal
          have hlt_r : r_en < ε := by
            have := (ENNReal.toReal_lt_toReal hne ENNReal.ofReal_ne_top).2 hlt
            rwa [ENNReal.toReal_ofReal hε.le] at this
          have hnn_tr : 0 ≤ r_en := ENNReal.toReal_nonneg
          refine ⟨(ε - r_en) / 2, half_pos (sub_pos.2 hlt_r), ?_⟩
          change v_en + ENNReal.ofReal ((ε - r_en) / 2) < ENNReal.ofReal ε
          rw [← ENNReal.ofReal_toReal hne]
          change ENNReal.ofReal r_en + ENNReal.ofReal ((ε - r_en) / 2) < ENNReal.ofReal ε
          rw [← ENNReal.ofReal_add hnn_tr (half_pos (sub_pos.2 hlt_r)).le]
          exact (ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith)
        choose δi hδi_pos hδi using hgap_i
        by_cases hn : n = 0
        · exact ⟨1, zero_lt_one, fun i => (hn ▸ i).elim0⟩
        · haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
          obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ δi Finset.univ_nonempty
          refine ⟨δi i₀, hδi_pos i₀, fun i => lt_of_le_of_lt
            (add_le_add_left (ENNReal.ofReal_le_ofReal (hi₀ i (Finset.mem_univ i))) _) (hδi i)⟩
      obtain ⟨δg, hδg_pos, hδg⟩ := hgap_ex
      let εb : ℝ := δg / ((((chartMultiIndices k).card : ℝ) * (s.card : ℝ)) + 1)
      have hεb : 0 < εb := div_pos hδg_pos (by positivity)
      choose ηb hηb_pos hηb using fun j : s => hrad_bd j.1.1 j.1.2 εb hεb
      -- Take min over `j : s`
      have hη_ex : ∃ η : ℝ, 0 < η ∧ ∀ j : s, η ≤ ηb j := by
        by_cases hse : s.Nonempty
        · haveI : Nonempty s := ⟨⟨hse.choose, hse.choose_spec⟩⟩
          obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ ηb Finset.univ_nonempty
          exact ⟨ηb j₀, hηb_pos j₀, fun j => hj₀ j (Finset.mem_univ j)⟩
        · exact ⟨1, zero_lt_one, fun j => (hse ⟨j.1, j.2⟩).elim⟩
      obtain ⟨η, hη_pos, hη_le⟩ := hη_ex
      refine hbasis.mem_iff.2 ⟨η, hη_pos, fun v hv => ?_⟩
      have hvj : ∀ j : s, v ∈ Bset (ηb j) := fun j =>
        ⟨fun y => (hv.1 y).trans (hη_le j), fun i => (hv.2 i).trans (ENNReal.ofReal_le_ofReal (hη_le j))⟩
      have hpatch_v : (mkNeckStage m₁ A₁ ρ hρ hρ_dom v).map.inPatch x U := fun y hy => by
        obtain ⟨j, hj, hmem⟩ := Set.mem_iUnion₂.1 (hs hy)
        exact (hηb ⟨j, hj⟩ v (hvj ⟨j, hj⟩)).1 y (subset_closure hmem)
      refine ⟨hpatch_v, fun i => ?_⟩
      have hsob_v := (mkNeckStage m₁ A₁ ρ hρ hρ_dom v).weighted.1 x U hU hUc hpatch_v n e i
      have hsob_sq := sq.weighted.1 x U hU hUc hs_mem.1 n e i
      have hsob_a := ha.1 x U hU hUc haU n e i
      have hdiff_le : chartSobolevENorm U k 2
          (fun z => (mkNeckMap A₁ ρ hρ hρ_dom v).coord x e z i - sq.map.coord x e z i) ≤ ENNReal.ofReal δg := by
        have hcov_le := enorm_le_sum_cover hU (fun _ : s => isOpen_ball) hU_cov
          (isChartSobolev_sub_neck hU hsob_v hsob_sq)
        calc chartSobolevENorm U k 2
              (fun z => (mkNeckMap A₁ ρ hρ hρ_dom v).coord x e z i - sq.map.coord x e z i)
            ≤ ((chartMultiIndices k).card : ℝ≥0∞) * ∑ j : s,
                chartSobolevENorm (ball j.1.1 (rad j.1.1 j.1.2)) k 2
                  (fun z => (mkNeckMap A₁ ρ hρ hρ_dom v).coord x e z i - sq.map.coord x e z i) := hcov_le
          _ ≤ ((chartMultiIndices k).card : ℝ≥0∞) * ∑ _j : s, ENNReal.ofReal εb :=
              mul_le_mul_left' (Finset.sum_le_sum fun j _ => ((hηb j v (hvj j)).2 i).le) _
          _ = ((chartMultiIndices k).card : ℝ≥0∞) * ((s.card : ℝ≥0∞) * ENNReal.ofReal εb) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          _ ≤ ENNReal.ofReal ((((chartMultiIndices k).card : ℝ) * (s.card : ℝ)) + 1) * ENNReal.ofReal εb := by
              rw [← mul_assoc]
              refine mul_le_mul_right' ?_ _
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
              exact ENNReal.ofReal_le_ofReal (by linarith)
          _ = ENNReal.ofReal δg := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1; dsimp [εb]; field_simp [show (((chartMultiIndices k).card : ℝ) * (s.card : ℝ)) + 1 ≠ 0 by positivity]
      have htri := enorm_add_le_neck hU (isChartSobolev_sub_neck hU hsob_v hsob_sq)
        (isChartSobolev_sub_neck hU hsob_sq hsob_a)
      have heq_f : (fun z => ((mkNeckStage m₁ A₁ ρ hρ hρ_dom v).map.coord x e z i - sq.map.coord x e z i) +
          (sq.map.coord x e z i - a.coord x e z i)) =
          fun z => (mkNeckStage m₁ A₁ ρ hρ hρ_dom v).map.coord x e z i - a.coord x e z i := by
        ext z; ring
      rw [heq_f] at htri
      calc chartSobolevENorm U k 2 (fun z => (mkNeckStage m₁ A₁ ρ hρ hρ_dom v).map.coord x e z i - a.coord x e z i)
          ≤ chartSobolevENorm U k 2 (fun z => (mkNeckStage m₁ A₁ ρ hρ hρ_dom v).map.coord x e z i - sq.map.coord x e z i) +
            chartSobolevENorm U k 2 (fun z => sq.map.coord x e z i - a.coord x e z i) := htri
        _ ≤ ENNReal.ofReal δg + chartSobolevENorm U k 2 (fun z => sq.map.coord x e z i - a.coord x e z i) :=
            add_le_add_right hdiff_le _
        _ = chartSobolevENorm U k 2 (fun z => sq.map.coord x e z i - a.coord x e z i) + ENNReal.ofReal δg :=
            add_comm _ _
        _ < ENNReal.ofReal ε := hδg i
  obtain ⟨η, hη_pos, hη⟩ := hbasis.mem_iff.1 (htend.eventually hV)
  refine ⟨min η (ρ / 2), lt_min hη_pos (half_pos hρ), min_le_right _ _, fun v h1 h2 => ?_⟩
  exact hη ⟨fun y => (h1 y).trans (min_le_left _ _),
    fun j => (h2 j).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩

end MkNeckStage

/-! ### 3. Concrete neck stages `neckShift1Stage`, `neckShift2Stage`, `neckDeformStage` -/

section ConcreteNeckStages

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Smooth 1D axis multiplication bound on a bounded open set `U`:
for `ψ : ℝ → ℝ` smooth (`ContDiff ℝ ∞ ψ`), there is `C ≥ 0` depending only on `U, k, ψ`
such that `‖(y ↦ ψ (y 1) * f y)‖_{W^{k,2}(U)} ≤ C * ‖f‖_{W^{k,2}(U)}`. -/
theorem chartSobolev_smul_axis_bound {U : Set PlaneCoord} (hU : IsOpen U)
    (hUc : IsCompact (closure U)) {k : ℕ} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : PlaneCoord → ℝ}, IsChartSobolev U k 2 f →
      IsChartSobolev U k 2 (fun y => ψ (y 1) * f y) ∧
      chartSobolevENorm U k 2 (fun y => ψ (y 1) * f y) ≤ ENNReal.ofReal C * chartSobolevENorm U k 2 f := by
  have hbd_each : ∀ j : ℕ, ∃ Mj : ℝ, 0 ≤ Mj ∧ ∀ y ∈ closure U, |iteratedDeriv j ψ (y 1)| ≤ Mj := fun j => by
    have hc : Continuous (fun y : PlaneCoord => iteratedDeriv j ψ (y 1)) :=
      (contDiff_iteratedDeriv_axis hψ j).continuous.comp
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    obtain ⟨M, hM⟩ := hUc.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨max M 0, le_max_right M 0, fun y hy =>
      (show |iteratedDeriv j ψ (y 1)| ≤ M from by simpa only [Real.norm_eq_abs] using hM y hy).trans
        (le_max_left M 0)⟩
  choose Mj hMj0 hMj using hbd_each
  let M : ℝ := ∑ j ∈ Finset.range (k + 1), Mj j
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => hMj0 j
  have hM_le : ∀ j ≤ k, ∀ y ∈ U, |iteratedDeriv j ψ (y 1)| ≤ M := fun j hj y hy =>
    (hMj j y (subset_closure hy)).trans
      (Finset.single_le_sum (fun i _ => hMj0 i) (Finset.mem_range.2 (by omega)))
  let C : ℝ := ((k + 1 : ℕ) : ℝ) * (2 ^ k : ℝ) * M
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC0, fun {f} hf => ?_⟩
  have hjet_mul : ∀ {G : ℕ × ℕ → PlaneCoord → ℝ}, HasChartWeakJet U k 2 f G →
      let G' : ℕ × ℕ → PlaneCoord → ℝ := fun ab y =>
        ∑ j ∈ Finset.range (ab.2 + 1),
          (Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1) * G (ab.1, ab.2 - j) y
      HasChartWeakJet U k 2 (fun y => ψ (y 1) * f y) G' ∧
      chartJetNormPow U k 2 G' ≤ ENNReal.ofReal (C ^ 2) * chartJetNormPow U k 2 G := by
    intro G hG
    dsimp only
    let G' : ℕ × ℕ → PlaneCoord → ℝ := fun ab y =>
      ∑ j ∈ Finset.range (ab.2 + 1),
        (Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1) * G (ab.1, ab.2 - j) y
    have hcoeff_bd : ∀ (q j : ℕ), q ≤ k → j ≤ q → ∀ y ∈ U,
        |(Nat.choose q j : ℝ) * iteratedDeriv j ψ (y 1)| ≤ (2 ^ k : ℝ) * M := fun q j hq hj y hy => by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hch : (Nat.choose q j : ℝ) ≤ (2 ^ k : ℝ) := by
        have h1 : Nat.choose q j ≤ 2 ^ q := by
          have hsum := Nat.sum_range_choose q
          exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))).trans hsum.le
        have h2 : 2 ^ q ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hq
        exact_mod_cast h1.trans h2
      exact mul_le_mul hch (hM_le j (hj.trans hq) y hy) (abs_nonneg _) (by positivity)
    have hsq_pw : ∀ ab ∈ chartMultiIndices k, ∀ y ∈ U,
        (G' ab y) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * ((2 ^ k : ℝ) * M) ^ 2 *
          ∑ j ∈ Finset.range (ab.2 + 1), (G (ab.1, ab.2 - j) y) ^ 2 := by
      intro ab hab y hy
      have hab_le : ab.1 + ab.2 ≤ k := by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
        exact hab.2
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (ab.2 + 1))
        (f := fun j => (Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1) * G (ab.1, ab.2 - j) y)
      rw [Finset.card_range] at hcs
      have hcard : ((ab.2 + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show ab.2 + 1 ≤ k + 1 by omega)
      have hsum_le : (∑ j ∈ Finset.range (ab.2 + 1),
            ((Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1) * G (ab.1, ab.2 - j) y) ^ 2) ≤
          ((2 ^ k : ℝ) * M) ^ 2 * ∑ j ∈ Finset.range (ab.2 + 1), (G (ab.1, ab.2 - j) y) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        have hjle : j ≤ ab.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoeff_bd ab.2 j (by omega) hjle y hy) 2
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (ab.2 + 1),
          ((Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1) * G (ab.1, ab.2 - j) y) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc (G' ab y) ^ 2
          ≤ ((ab.2 + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (ab.2 + 1),
              ((Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1) * G (ab.1, ab.2 - j) y) ^ 2 := hcs
        _ ≤ ((k + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (ab.2 + 1),
              ((Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1) * G (ab.1, ab.2 - j) y) ^ 2 :=
            mul_le_mul_of_nonneg_right hcard hsum_nn
        _ ≤ ((k + 1 : ℕ) : ℝ) * (((2 ^ k : ℝ) * M) ^ 2 *
              ∑ j ∈ Finset.range (ab.2 + 1), (G (ab.1, ab.2 - j) y) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = ((k + 1 : ℕ) : ℝ) * ((2 ^ k : ℝ) * M) ^ 2 *
              ∑ j ∈ Finset.range (ab.2 + 1), (G (ab.1, ab.2 - j) y) ^ 2 := by ring
    have hpow_le : chartJetNormPow U k 2 G' ≤ ENNReal.ofReal (C ^ 2) * chartJetNormPow U k 2 G := by
      rw [Tube.jetPow_eq, Tube.jetPow_eq]
      let B : ℝ := ((k + 1 : ℕ) : ℝ) * ((2 ^ k : ℝ) * M) ^ 2
      have hB0 : 0 ≤ B := by dsimp [B]; positivity
      have heach : ∀ ab ∈ chartMultiIndices k,
          (∫⁻ y in U, ENNReal.ofReal ((G' ab y) ^ 2)) ≤
          ENNReal.ofReal B * ∑ j ∈ Finset.range (ab.2 + 1),
            ∫⁻ y in U, ENNReal.ofReal ((G (ab.1, ab.2 - j) y) ^ 2) := fun ab hab => by
        have hab_le : ab.1 + ab.2 ≤ k := by
          simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
          exact hab.2
        calc (∫⁻ y in U, ENNReal.ofReal ((G' ab y) ^ 2))
            ≤ ∫⁻ y in U, ENNReal.ofReal (B * ∑ j ∈ Finset.range (ab.2 + 1), (G (ab.1, ab.2 - j) y) ^ 2) :=
              lintegral_mono_ae (ae_restrict_of_forall_mem hU.measurableSet fun y hy =>
                ENNReal.ofReal_le_ofReal (hsq_pw ab hab y hy))
          _ = ENNReal.ofReal B * ∫⁻ y in U, ∑ j ∈ Finset.range (ab.2 + 1), ENNReal.ofReal ((G (ab.1, ab.2 - j) y) ^ 2) := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine lintegral_congr fun y => ?_
              rw [ENNReal.ofReal_mul hB0, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
          _ = ENNReal.ofReal B * ∑ j ∈ Finset.range (ab.2 + 1),
                ∫⁻ y in U, ENNReal.ofReal ((G (ab.1, ab.2 - j) y) ^ 2) := by
              congr 1
              exact lintegral_finset_sum' _ fun j hj => by
                have hjle : j ≤ ab.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
                have hmem : (ab.1, ab.2 - j) ∈ chartMultiIndices k := by
                  simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
                exact ((hG _ hmem).2.1.aemeasurable.pow_const 2).ennreal_ofReal
      have hterm_le : ∀ ab ∈ chartMultiIndices k,
          (∑ j ∈ Finset.range (ab.2 + 1), ∫⁻ y in U, ENNReal.ofReal ((G (ab.1, ab.2 - j) y) ^ 2)) ≤
          ∑ cd ∈ chartMultiIndices k, ∫⁻ y in U, ENNReal.ofReal ((G cd y) ^ 2) := fun ab hab => by
        have hab_le : ab.1 + ab.2 ≤ k := by
          simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
          exact hab.2
        have hmap : (∑ j ∈ Finset.range (ab.2 + 1), ∫⁻ y in U, ENNReal.ofReal ((G (ab.1, ab.2 - j) y) ^ 2)) =
            ∑ cd ∈ (Finset.range (ab.2 + 1)).image (fun j => (ab.1, ab.2 - j)),
              ∫⁻ y in U, ENNReal.ofReal ((G cd y) ^ 2) := by
          symm
          refine Finset.sum_image fun j₁ hj₁ j₂ hj₂ heq => ?_
          have h1 : j₁ ≤ ab.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj₁)
          have h2 : j₂ ≤ ab.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj₂)
          have hsub : ab.2 - j₁ = ab.2 - j₂ := congrArg Prod.snd heq
          omega
        rw [hmap]
        refine Finset.sum_le_sum_of_subset fun cd hcd => ?_
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hcd
        have hjle : j ≤ ab.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
      -- Actually `(chartMultiIndices k).card ≤ (k + 1)^2` would give extra factor `(k+1)^2`;
      -- let's count cleanly by `p` (each `(p, r)` appears only for `(p, q)` with `r ≤ q ≤ k`, at most `k + 1` times!):
      have hreidx : (∑ ab ∈ chartMultiIndices k,
            ∑ j ∈ Finset.range (ab.2 + 1), ∫⁻ y in U, ENNReal.ofReal ((G (ab.1, ab.2 - j) y) ^ 2)) ≤
          ((k + 1 : ℕ) : ℝ≥0∞) * ∑ cd ∈ chartMultiIndices k, ∫⁻ y in U, ENNReal.ofReal ((G cd y) ^ 2) := by
        let g : ℕ × ℕ → ℝ≥0∞ := fun cd => ∫⁻ y in U, ENNReal.ofReal ((G cd y) ^ 2)
        have h1 : ∀ ab ∈ chartMultiIndices k,
            (∑ j ∈ Finset.range (ab.2 + 1), g (ab.1, ab.2 - j)) =
            ∑ cd ∈ chartMultiIndices k, if cd.1 = ab.1 ∧ cd.2 ≤ ab.2 then g cd else 0 := fun ab hab => by
          have hab_le : ab.1 + ab.2 ≤ k := by
            simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
            exact hab.2
          rw [← Finset.sum_filter]
          have hsub : (Finset.range (ab.2 + 1)).image (fun j => (ab.1, ab.2 - j)) =
              (chartMultiIndices k).filter (fun cd => cd.1 = ab.1 ∧ cd.2 ≤ ab.2) := by
            ext ⟨c, d⟩
            simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, chartMultiIndices,
              Finset.mem_product, Prod.mk.injEq]
            constructor
            · rintro ⟨j, hj, rfl, rfl⟩; exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, rfl, Nat.sub_le _ _⟩
            · rintro ⟨⟨⟨_, _⟩, _⟩, rfl, hd⟩; exact ⟨ab.2 - d, by omega, rfl, Nat.sub_sub_self hd⟩
          rw [← hsub, Finset.sum_image]
          intro j₁ hj₁ j₂ hj₂ heq
          have h1 : j₁ ≤ ab.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj₁)
          have h2 : j₂ ≤ ab.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj₂)
          have hsub' : ab.2 - j₁ = ab.2 - j₂ := congrArg Prod.snd heq
          omega
        calc (∑ ab ∈ chartMultiIndices k, ∑ j ∈ Finset.range (ab.2 + 1), g (ab.1, ab.2 - j))
            = ∑ ab ∈ chartMultiIndices k, ∑ cd ∈ chartMultiIndices k,
                if cd.1 = ab.1 ∧ cd.2 ≤ ab.2 then g cd else 0 :=
              Finset.sum_congr rfl fun ab hab => h1 ab hab
          _ = ∑ cd ∈ chartMultiIndices k, ∑ ab ∈ chartMultiIndices k,
                if cd.1 = ab.1 ∧ cd.2 ≤ ab.2 then g cd else 0 := Finset.sum_comm
          _ ≤ ∑ cd ∈ chartMultiIndices k, ((k + 1 : ℕ) : ℝ≥0∞) * g cd := by
              refine Finset.sum_le_sum fun cd _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul_right' ?_ _
              have hcard_le : ((chartMultiIndices k).filter (fun ab => cd.1 = ab.1 ∧ cd.2 ≤ ab.2)).card ≤ k + 1 := by
                have hsub : (chartMultiIndices k).filter (fun ab => cd.1 = ab.1 ∧ cd.2 ≤ ab.2) ⊆
                    (Finset.range (k + 1)).image (fun q => (cd.1, q)) := fun ab hab => by
                  simp only [Finset.mem_filter, chartMultiIndices, Finset.mem_product, Finset.mem_range] at hab
                  exact Finset.mem_image.2 ⟨ab.2, Finset.mem_range.2 (by omega), Prod.ext hab.2.1 rfl⟩
                exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
              exact_mod_cast hcard_le
          _ = ((k + 1 : ℕ) : ℝ≥0∞) * ∑ cd ∈ chartMultiIndices k, g cd := (Finset.mul_sum _ _ _).symm
      calc (∑ ab ∈ chartMultiIndices k, ∫⁻ y in U, ENNReal.ofReal ((G' ab y) ^ 2))
          ≤ ∑ ab ∈ chartMultiIndices k, ENNReal.ofReal B *
              ∑ j ∈ Finset.range (ab.2 + 1), ∫⁻ y in U, ENNReal.ofReal ((G (ab.1, ab.2 - j) y) ^ 2) :=
            Finset.sum_le_sum fun ab hab => heach ab hab
        _ = ENNReal.ofReal B * ∑ ab ∈ chartMultiIndices k,
              ∑ j ∈ Finset.range (ab.2 + 1), ∫⁻ y in U, ENNReal.ofReal ((G (ab.1, ab.2 - j) y) ^ 2) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ENNReal.ofReal B * (((k + 1 : ℕ) : ℝ≥0∞) *
              ∑ cd ∈ chartMultiIndices k, ∫⁻ y in U, ENNReal.ofReal ((G cd y) ^ 2)) :=
            mul_le_mul_left' hreidx _
        _ = ENNReal.ofReal (C ^ 2) * ∑ cd ∈ chartMultiIndices k, ∫⁻ y in U, ENNReal.ofReal ((G cd y) ^ 2) := by
            rw [← mul_assoc]
            congr 1
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hB0]
            congr 1; dsimp [B, C]; ring
    refine ⟨fun ab hab => ⟨?_, ?_⟩, hpow_le⟩
    · have hab_le : ab.1 + ab.2 ≤ k := by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
        exact hab.2
      exact chartWeakDerivMulti_mul_axis hU hψ (fun cd hcd => (hG cd hcd).1) ab.1 ab.2 hab_le
    · have hab_le : ab.1 + ab.2 ≤ k := by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
        exact hab.2
      have hsum_lp : ∀ s : Finset ℕ, (∀ j ∈ s, j ≤ ab.2) →
          Memℒp (fun y => ∑ j ∈ s, (Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1) * G (ab.1, ab.2 - j) y)
            2 (volume.restrict U) := fun s => by
        classical
        induction s using Finset.induction_on with
        | empty => intro _; simpa only [Finset.sum_empty] using (Memℒp.zero : Memℒp (0 : PlaneCoord → ℝ) 2 (volume.restrict U))
        | @insert j s hj ih =>
          intro hjs
          have hjle : j ≤ ab.2 := hjs j (Finset.mem_insert_self j s)
          have hmem : (ab.1, ab.2 - j) ∈ chartMultiIndices k := by
            simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
          have hc : Continuous (fun y : PlaneCoord => (Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1)) :=
            continuous_const.mul ((contDiff_iteratedDeriv_axis hψ j).continuous.comp
              (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
          have hterm : Memℒp (fun y => (Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1) * G (ab.1, ab.2 - j) y)
              2 (volume.restrict U) := by
            refine ⟨hc.aestronglyMeasurable.mul (hG _ hmem).2.1, ?_⟩
            have hmono : eLpNorm (fun y => (Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1) * G (ab.1, ab.2 - j) y)
                2 (volume.restrict U) ≤
                eLpNorm (fun y => ((2 ^ k : ℝ) * M) • G (ab.1, ab.2 - j) y) 2 (volume.restrict U) := by
              refine eLpNorm_mono_ae (ae_restrict_of_forall_mem hU.measurableSet fun y hy => ?_)
              rw [norm_mul, norm_smul, Real.norm_of_nonneg (mul_nonneg (by positivity) hM0), Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right (hcoeff_bd ab.2 j (by omega) hjle y hy) (norm_nonneg _)
            refine lt_of_le_of_lt hmono ?_
            change eLpNorm (((2 ^ k : ℝ) * M) • G (ab.1, ab.2 - j)) 2 (volume.restrict U) < ⊤
            rw [eLpNorm_const_smul]
            exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hG _ hmem).2.2
          have hfun : (fun y => ∑ i ∈ insert j s, (Nat.choose ab.2 i : ℝ) * iteratedDeriv i ψ (y 1) * G (ab.1, ab.2 - i) y) =
              fun y => (Nat.choose ab.2 j : ℝ) * iteratedDeriv j ψ (y 1) * G (ab.1, ab.2 - j) y +
                ∑ i ∈ s, (Nat.choose ab.2 i : ℝ) * iteratedDeriv i ψ (y 1) * G (ab.1, ab.2 - i) y := by
            ext y; exact Finset.sum_insert hj
          change Memℒp (fun y => ∑ i ∈ insert j s, (Nat.choose ab.2 i : ℝ) * iteratedDeriv i ψ (y 1) * G (ab.1, ab.2 - i) y)
            2 (volume.restrict U)
          rw [hfun]
          exact hterm.add (ih fun i hi => hjs i (Finset.mem_insert_of_mem hi))
      exact hsum_lp (Finset.range (ab.2 + 1)) fun j hj => Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  refine ⟨?_, ?_⟩
  · obtain ⟨G, hG⟩ := hf; exact ⟨_, (hjet_mul hG).1⟩
  · have hpow : chartSobolevNormPow U k 2 (fun y => ψ (y 1) * f y) ≤
        ENNReal.ofReal (C ^ 2) * chartSobolevNormPow U k 2 f := by
      by_cases hCzero : C = 0
      · obtain ⟨G₀, hG₀⟩ := hf
        have h0 := hjet_mul hG₀
        refine (iInf₂_le _ h0.1).trans ?_
        have : C ^ 2 = 0 := by rw [hCzero]; ring
        rw [this] at h0; simpa [this] using h0.2
      · have hne : ENNReal.ofReal (C ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (sq_pos_of_ne_zero hCzero)).ne'
        unfold chartSobolevNormPow
        rw [ENNReal.mul_iInf_of_ne hne ENNReal.ofReal_ne_top]
        refine le_iInf fun G => ?_
        rw [ENNReal.mul_iInf_of_ne hne ENNReal.ofReal_ne_top]
        refine le_iInf fun hG => ?_
        exact (iInf₂_le _ (hjet_mul hG).1).trans (hjet_mul hG).2
    unfold chartSobolevENorm
    calc (chartSobolevNormPow U k 2 (fun y => ψ (y 1) * f y)) ^ (1 / (2 : ℝ))
        ≤ (ENNReal.ofReal (C ^ 2) * chartSobolevNormPow U k 2 f) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow hpow (by norm_num)
      _ = (ENNReal.ofReal (C ^ 2)) ^ (1 / (2 : ℝ)) * (chartSobolevNormPow U k 2 f) ^ (1 / (2 : ℝ)) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = ENNReal.ofReal C * (chartSobolevNormPow U k 2 f) ^ (1 / (2 : ℝ)) := by
          congr 1
          rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg C) (by norm_num),
            ← Real.rpow_two C, ← Real.rpow_mul hC0]
          norm_num


end ConcreteNeckStages

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

end
