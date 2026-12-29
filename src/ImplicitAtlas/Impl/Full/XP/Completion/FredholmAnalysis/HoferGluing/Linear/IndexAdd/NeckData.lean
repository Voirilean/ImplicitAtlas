import ImplicitAtlas.Specs.Full.EL.FloerGluingLinearSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Evaluations.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Basic

/-!
# Neck-constant smooth cylinders for linear excision ([FH93, Prop. 9])

Given a matching pair `(m₁, m₂)` of modelled Floer data and `m₃` in the composite relative
homotopy class `composeFloerClass (floerRelativeClass m₁.stage.map) (floerRelativeClass m₂.stage.map)`,
constructs smooth, end-constant Floer stages `(s₁, s₂, s₃, sq)` with the same relative classes
such that:
- `sq` is the constant cylinder at `(q.loop, q.H, Jq)` everywhere;
- `s₁` agrees with `sq` on `s ≤ 2`, and `s₂` agrees with `sq` on `s ≥ -2`;
- `s₃` agrees with `s₁` on `s ≥ -2` and with `s₂` on `s ≤ 2`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open scoped Manifold ContDiff ENNReal

/-! ### 1. Smoothness and weighted membership for end-constant maps -/

theorem smooth_map_localW {T : FloerTarget} {p q : FloerEnd T} {k : ℕ}
    (u : FloerCylinderMap T p q)
    (hsm : letI := T.σ.manifold; ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (u.outward true)) :
    u.localW k := by
  letI := T.σ.manifold
  letI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  intro x V hV hVc hpatch n e' j
  set O : Set PlaneCoord := u.outward true ⁻¹' (extChartAt T.I x).source
  have hO_open : IsOpen O := (isOpen_extChartAt_source x).preimage hsm.continuous
  have hcl_sub : closure V ⊆ O := hpatch
  have hcoord_sm : ContDiffOn ℝ ∞ (fun y => u.coord x e' y j) O := by
    have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, T.E) ∞
        (fun y => extChartAt T.I x (u.outward true y)) O :=
      contMDiffOn_extChartAt.comp hsm.contMDiffOn fun _ hy => by
        simpa [O, extChartAt_source] using hy
    have h2 : ContDiffOn ℝ ∞ (fun y => extChartAt T.I x (u.outward true y)) O := by
      have h := (contMDiffOn_iff.1 h1).2 0 0
      simpa [extChartAt_model_space_eq_id] using h
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
      e'.toContinuousLinearMap).contDiff.comp_contDiffOn h2
  exact Rows.Evaluations.isChartSobolev_of_smoothOn hV hO_open hVc subset_closure hcl_sub
    (fun m => hcoord_sm.of_le (by exact_mod_cast le_top)) k

theorem end_constant_weighted {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (u : FloerCylinderMap T p q)
    (hsm : letI := T.σ.manifold; ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (u.outward true))
    (S : ℝ) (hS : 0 < S)
    (hconst : ∀ y : PlaneCoord, S ≤ |y 1| →
      u.outward true y = if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime)) :
    u.weighted k δ := by
  have hloc : u.localW k := smooth_map_localW u hsm
  have hTubes : ∀ b : Bool, Nonempty (FloerTube (floerOrbitAt p q b)) :=
    fun b => FloerEndMap.floerMapAnalysis.1.1 T (floerOrbitAt p q b)
  let A : ∀ b : Bool, FloerTube (floerOrbitAt p q b) := fun b => Classical.choice (hTubes b)
  refine ⟨hloc, fun b => ⟨A b, S, hS.le, ⟨?_, ?_⟩⟩⟩
  · intro y hy
    change u.outward b y ∈ (A b).image (y 0 : FloerTime)
    have hloop : u.outward b y = (floerOrbitAt p q b).loop (y 0 : FloerTime) := by
      cases b with
      | true =>
        have hc := hconst y (by rw [abs_of_nonneg (by linarith : 0 ≤ y 1)]; exact hy)
        rwa [if_pos (by linarith)] at hc
      | false =>
        have hc := hconst (FloerEndMap.Tube.pt (y 0) (-(y 1)))
          (by simp only [FloerEndMap.Tube.pt_one, abs_neg, abs_of_nonneg (by linarith : 0 ≤ y 1)]; exact hy)
        simp only [FloerCylinderMap.outward, FloerEndMap.Tube.pt_zero, FloerEndMap.Tube.pt_one,
          ↓reduceIte, Bool.false_eq_true, if_neg (by linarith : ¬(0 ≤ -(y 1)))] at hc ⊢
        exact hc
    rw [hloop]
    simpa [(A b).center] using ((A b).log_exp (y 0 : FloerTime) 0 ((A b).zero _)).1
  · have hzero : ∀ y : PlaneCoord, S ≤ y 1 → u.logAt b (A b) y = 0 := fun y hy => by
      change (A b).log (y 0 : FloerTime) (u.outward b y) = 0
      have hloop : u.outward b y = (floerOrbitAt p q b).loop (y 0 : FloerTime) := by
        cases b with
        | true =>
          have hc := hconst y (by rw [abs_of_nonneg (by linarith : 0 ≤ y 1)]; exact hy)
          rwa [if_pos (by linarith)] at hc
        | false =>
          have hc := hconst (FloerEndMap.Tube.pt (y 0) (-(y 1)))
            (by simp only [FloerEndMap.Tube.pt_one, abs_neg, abs_of_nonneg (by linarith : 0 ≤ y 1)]; exact hy)
          simp only [FloerCylinderMap.outward, FloerEndMap.Tube.pt_zero, FloerEndMap.Tube.pt_one,
            ↓reduceIte, Bool.false_eq_true, if_neg (by linarith : ¬(0 ≤ -(y 1)))] at hc ⊢
          exact hc
      rw [hloop, (A b).log_center]
    obtain ⟨G, hG, hlt⟩ := FloerEndMap.Topo.tail_zero k δ S (A b).n ENNReal.zero_lt_top
    refine ⟨G, fun i ab hab => ⟨?_, (hG i ab hab).2.1, (hG i ab hab).2.2⟩, hlt⟩
    refine (chartWeakDerivWord_congr (endStrip S) (chartDirectionWord ab) ?_ (G i ab)).2 (hG i ab hab).1
    filter_upwards [ae_restrict_mem (isOpen_lt continuous_const
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with y hy
    exact congrFun (hzero y hy.le) i

/-! ### 2. Shifting and piecewise gluing of paths and maps -/

/-- Constant-in-`s` path at `(q, P.minus)` derived from an existing path `P` with negative end `q`. -/
def constOrbitPathOf {T : FloerTarget} {p q : FloerEnd T} (P : FloerCylinderPath T p q) :
    FloerCylinderPath T q q where
  H _ := q.H
  smoothH := by
    letI := T.σ.manifold
    have hproj : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod T.I) (𝓘(ℝ, ℝ).prod T.I) ∞
        (fun z : (ℝ × ℝ) × T.M => (z.1.1, z.2)) :=
      (contMDiff_fst.comp contMDiff_fst).prod_mk contMDiff_snd
    exact q.smoothH.comp hproj
  J _ := P.minus
  smoothJ := by
    letI := T.σ.manifold
    obtain ⟨s₀, hs₀⟩ := (eventually_atBot.mp P.atMinus)
    have hJeq : P.J s₀ = P.minus := (hs₀ s₀ le_rfl).2
    have hcomp : ContMDiff (𝓘(ℝ, ℝ).prod T.I.tangent) T.I.tangent ∞
        (fun z : ℝ × TangentBundle T.I T.M =>
          (⟨z.2.1, (P.J s₀).endo z.2.1 z.2.2⟩ : TangentBundle T.I T.M)) :=
      P.smoothJ.comp (contMDiff_const.prod_mk contMDiff_snd)
    simpa only [hJeq] using hcomp
  compatible _ := by
    obtain ⟨s₀, hs₀⟩ := (eventually_atBot.mp P.atMinus)
    rw [← (hs₀ s₀ le_rfl).2]
    exact P.compatible s₀
  minus := P.minus
  plus := P.minus
  atMinus := Eventually.of_forall fun _ => ⟨rfl, rfl⟩
  atPlus := Eventually.of_forall fun _ => ⟨rfl, rfl⟩

/-- Constant-in-`s` cylinder map `u(t, s) = q.loop t`. -/
def constOrbitMap {T : FloerTarget} (q : FloerEnd T) : FloerCylinderMap T q q where
  u := ⟨fun z => q.loop z.1, by
    letI := T.σ.manifold
    have hloop : Continuous q.loop := by
      have hquot : Continuous (fun t : ℝ => q.loop (t : FloerTime)) := q.smooth.continuous
      exact isQuotientMap_quotient_mk'.continuous_iff.2 hquot
    exact hloop.comp continuous_fst⟩
  negative := by
    intro W _ hW
    exact Filter.eventually_atBot.2 ⟨0, fun _ _ t => hW t⟩
  positive := by
    intro W _ hW
    exact Filter.eventually_atTop.2 ⟨0, fun _ _ t => hW t⟩

theorem constOrbitMap_smooth {T : FloerTarget} (q : FloerEnd T) :
    letI := T.σ.manifold
    ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ ((constOrbitMap q).outward true) := by
  letI := T.σ.manifold
  have hproj : ContMDiff 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℝ) ∞ (fun y : PlaneCoord => y 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.contMDiff
  exact q.smooth.comp hproj

/-- Shift a `FloerCylinderPath` by `a` in the `s`-direction: `s ↦ (H(s - a), J(s - a))`. -/
def shiftPath {T : FloerTarget} {p q : FloerEnd T} (P : FloerCylinderPath T p q) (a : ℝ) :
    FloerCylinderPath T p q where
  H s := P.H (s - a)
  smoothH := by
    letI := T.σ.manifold
    have hshift : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod T.I)
        ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod T.I) ∞
        (fun z : (ℝ × ℝ) × T.M => ((z.1.1, z.1.2 - a), z.2)) :=
      ((contMDiff_fst.comp contMDiff_fst).prod_mk
        ((contMDiff_snd.comp contMDiff_fst).sub contMDiff_const)).prod_mk contMDiff_snd
    exact P.smoothH.comp hshift
  J s := P.J (s - a)
  smoothJ := by
    letI := T.σ.manifold
    have hshift : ContMDiff (𝓘(ℝ, ℝ).prod T.I.tangent) (𝓘(ℝ, ℝ).prod T.I.tangent) ∞
        (fun z : ℝ × TangentBundle T.I T.M => (z.1 - a, z.2)) :=
      (contMDiff_fst.sub contMDiff_const).prod_mk contMDiff_snd
    exact P.smoothJ.comp hshift
  compatible s := P.compatible (s - a)
  minus := P.minus
  plus := P.plus
  atMinus := by
    obtain ⟨M, hM⟩ := eventually_atBot.1 P.atMinus
    exact eventually_atBot.2 ⟨M + a, fun s hs => hM (s - a) (by linarith)⟩
  atPlus := by
    obtain ⟨M, hM⟩ := eventually_atTop.1 P.atPlus
    exact eventually_atTop.2 ⟨M + a, fun s hs => hM (s - a) (by linarith)⟩

/-- Shift a `FloerCylinderMap` by `a` in the `s`-direction: `(t, s) ↦ u(t, s - a)`. -/
def shiftMap {T : FloerTarget} {p q : FloerEnd T} (U : FloerCylinderMap T p q) (a : ℝ) :
    FloerCylinderMap T p q where
  u := ⟨fun z => U.u (z.1, z.2 - a),
    U.u.continuous.comp (continuous_fst.prod_mk (continuous_snd.sub continuous_const))⟩
  negative := by
    intro W hW hγ
    obtain ⟨M, hM⟩ := eventually_atBot.1 (U.negative W hW hγ)
    exact eventually_atBot.2 ⟨M + a, fun s hs t => hM (s - a) (by linarith) t⟩
  positive := by
    intro W hW hγ
    obtain ⟨M, hM⟩ := eventually_atTop.1 (U.positive W hW hγ)
    exact eventually_atTop.2 ⟨M + a, fun s hs t => hM (s - a) (by linarith) t⟩

theorem shiftMap_smooth {T : FloerTarget} {p q : FloerEnd T}
    (U : FloerCylinderMap T p q) (a : ℝ)
    (hsm : letI := T.σ.manifold; ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (U.outward true)) :
    letI := T.σ.manifold
    ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ ((shiftMap U a).outward true) := by
  letI := T.σ.manifold
  have hshift : ContMDiff 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) ∞
      (fun y : PlaneCoord => y - a • planeDir 1) :=
    contMDiff_id.sub contMDiff_const
  have heq : (shiftMap U a).outward true = fun y => U.outward true (y - a • planeDir 1) := by
    funext y
    simp only [shiftMap, FloerCylinderMap.outward, ContinuousMap.coe_mk, ↓reduceIte]
    have h0 : (y - a • planeDir 1 : PlaneCoord) 0 = y 0 := by
      simp [planeDir, EuclideanSpace.single_apply]
    have h1 : (y - a • planeDir 1 : PlaneCoord) 1 = y 1 - a := by
      simp [planeDir, EuclideanSpace.single_apply]
    rw [h0, h1]
  rw [heq]
  exact hsm.comp hshift

/-- Shifting a cylinder map that is constant outside a compact interval preserves its
`floerRelativeClass`. -/
theorem floerRelativeClass_shiftMap {T : FloerTarget} {p q : FloerEnd T}
    (U : FloerCylinderMap T p q) (a : ℝ)
    (R : ℝ) (hR : 0 ≤ R)
    (hconst : ∀ y : PlaneCoord, R ≤ |y 1| →
      U.outward true y = if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime)) :
    floerRelativeClass (shiftMap U a) = floerRelativeClass U := by
  rw [floerRelativeClass_eq_iff]
  have hconst_u : ∀ (t : FloerTime) (s : ℝ), R ≤ |s| →
      U.u (t, s) = if 0 ≤ s then p.loop t else q.loop t := by
    intro t s hs
    obtain ⟨t₀, rfl⟩ := Quotient.exists_rep t
    have h := hconst (FloerEndMap.Tube.pt t₀ s) (by simpa [FloerEndMap.Tube.pt_one] using hs)
    simpa [FloerCylinderMap.outward, FloerEndMap.Tube.pt_zero, FloerEndMap.Tube.pt_one] using h
  -- Compactified homotopy `H(τ, s)(t) = (shiftMap U ((1 - τ) * a)).compactify (t, 2*s - 1)`.
  let M : ℝ := R + |a| + 1
  have hM : 0 < M := by positivity
  let ρM : ℝ := floerCylSection M
  have hρM_pos : 0 < ρM := by
    unfold ρM floerCylSection
    positivity
  have hρM_lt : ρM < 1 := (floerCylSection_mem M).2
  let F : (unitInterval × unitInterval) × FloerTime → T.M := fun z =>
    let τ : ℝ := z.1.1
    let ρ : ℝ := 2 * (z.1.2 : ℝ) - 1
    if ρ ≤ -1 then q.loop z.2
    else if 1 ≤ ρ then p.loop z.2
    else U.u (z.2, ρ / (1 - ρ ^ 2) - (1 - τ) * a)
  have hloop_cont : Continuous q.loop ∧ Continuous p.loop := by
    letI := T.σ.manifold
    exact ⟨isQuotientMap_quotient_mk'.continuous_iff.2 q.smooth.continuous,
      isQuotientMap_quotient_mk'.continuous_iff.2 p.smooth.continuous⟩
  have hF_neg : ∀ z : (unitInterval × unitInterval) × FloerTime,
      2 * (z.1.2 : ℝ) - 1 ≤ -ρM → F z = q.loop z.2 := by
    intro z hz
    dsimp only [F]
    split_ifs with h1 h2
    · rfl
    · linarith
    · set ρ : ℝ := 2 * (z.1.2 : ℝ) - 1
      have hρ1 : -1 < ρ := not_le.mp h1
      have hρ_neg : ρ < 0 := by linarith
      have hden : 0 < 1 - ρ ^ 2 := by nlinarith
      have hdenM : 0 < 1 - ρM ^ 2 := by nlinarith
      have hle_M : ρ / (1 - ρ ^ 2) ≤ -M := by
        have hM_eq : (-ρM) / (1 - (-ρM) ^ 2) = -M := by
          rw [neg_sq, neg_div]
          have := floerCylSection_cyl M
          simpa [ρM] using congrArg Neg.neg this
        rw [← hM_eq, div_le_div_iff₀ hden (by simpa [neg_sq] using hdenM)]
        have hprod : 1 + ρ * (-ρM) > 0 := by nlinarith
        nlinarith
      have hsub : ρ / (1 - ρ ^ 2) - (1 - (z.1.1 : ℝ)) * a ≤ -(R + 1) := by
        have ha_le : |(1 - (z.1.1 : ℝ)) * a| ≤ |a| := by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr z.1.1.2.2)]
          exact mul_le_of_le_one_left (abs_nonneg a) (by linarith [z.1.1.2.1])
        have h1' : -|a| ≤ (1 - (z.1.1 : ℝ)) * a := neg_abs_le _ |> le_trans (neg_le_neg ha_le)
        linarith
      have hnot0 : ¬(0 ≤ ρ / (1 - ρ ^ 2) - (1 - (z.1.1 : ℝ)) * a) := by linarith
      have habs : R ≤ |ρ / (1 - ρ ^ 2) - (1 - (z.1.1 : ℝ)) * a| := by
        rw [abs_of_neg (by linarith)]; linarith
      rw [hconst_u z.2 _ habs, if_neg hnot0]
  have hF_pos : ∀ z : (unitInterval × unitInterval) × FloerTime,
      ρM ≤ 2 * (z.1.2 : ℝ) - 1 → F z = p.loop z.2 := by
    intro z hz
    dsimp only [F]
    split_ifs with h1 h2
    · linarith
    · rfl
    · set ρ : ℝ := 2 * (z.1.2 : ℝ) - 1
      have hρ2 : ρ < 1 := not_le.mp h2
      have hden : 0 < 1 - ρ ^ 2 := by nlinarith
      have hdenM : 0 < 1 - ρM ^ 2 := by nlinarith
      have hge_M : M ≤ ρ / (1 - ρ ^ 2) := by
        have hM_eq : ρM / (1 - ρM ^ 2) = M := floerCylSection_cyl M
        rw [← hM_eq, div_le_div_iff₀ hdenM hden]
        have hprod : 0 ≤ (ρ - ρM) * (1 + ρ * ρM) := mul_nonneg (sub_nonneg.mpr hz) (by nlinarith)
        linarith
      have hsub : R ≤ ρ / (1 - ρ ^ 2) - (1 - (z.1.1 : ℝ)) * a := by
        have ha_le : (1 - (z.1.1 : ℝ)) * a ≤ |a| := by
          calc (1 - (z.1.1 : ℝ)) * a ≤ |(1 - (z.1.1 : ℝ)) * a| := le_abs_self _
            _ = (1 - (z.1.1 : ℝ)) * |a| := by rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr z.1.1.2.2)]
            _ ≤ 1 * |a| := mul_le_mul_of_nonneg_right (by linarith [z.1.1.2.1]) (abs_nonneg _)
            _ = |a| := one_mul _
        linarith
      have h0 : 0 ≤ ρ / (1 - ρ ^ 2) - (1 - (z.1.1 : ℝ)) * a := by linarith
      have habs : R ≤ |ρ / (1 - ρ ^ 2) - (1 - (z.1.1 : ℝ)) * a| := by
        rw [abs_of_nonneg h0]; exact hsub
      rw [hconst_u z.2 _ habs, if_pos h0]
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro z
    set ρ : ℝ := 2 * (z.1.2 : ℝ) - 1
    have hρ_cont : Continuous (fun w : (unitInterval × unitInterval) × FloerTime =>
        2 * (w.1.2 : ℝ) - 1) :=
      (continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).sub
        continuous_const
    by_cases hneg : ρ < -ρM
    · have hopen : IsOpen {w : (unitInterval × unitInterval) × FloerTime |
          2 * (w.1.2 : ℝ) - 1 < -ρM} := isOpen_lt hρ_cont continuous_const
      refine (hloop_cont.1.comp continuous_snd).continuousAt.congr ?_
      filter_upwards [hopen.mem_nhds hneg] with w hw
      exact (hF_neg w (le_of_lt hw)).symm
    · by_cases hpos : ρM < ρ
      · have hopen : IsOpen {w : (unitInterval × unitInterval) × FloerTime |
            ρM < 2 * (w.1.2 : ℝ) - 1} := isOpen_lt continuous_const hρ_cont
        refine (hloop_cont.2.comp continuous_snd).continuousAt.congr ?_
        filter_upwards [hopen.mem_nhds hpos] with w hw
        exact (hF_pos w (le_of_lt hw)).symm
      · have hρ_gt : -1 < ρ := by linarith
        have hρ_lt : ρ < 1 := by linarith
        have hopen : IsOpen {w : (unitInterval × unitInterval) × FloerTime |
            -1 < 2 * (w.1.2 : ℝ) - 1 ∧ 2 * (w.1.2 : ℝ) - 1 < 1} :=
          (isOpen_lt continuous_const hρ_cont).inter (isOpen_lt hρ_cont continuous_const)
        have hτ_cont : Continuous (fun w : (unitInterval × unitInterval) × FloerTime =>
            (1 - (w.1.1 : ℝ)) * a) :=
          (continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).mul
            continuous_const
        have hden_ne : 1 - (2 * (z.1.2 : ℝ) - 1) ^ 2 ≠ 0 := by
          have : 0 < 1 - ρ ^ 2 := by nlinarith
          exact this.ne'
        have hinner : ContinuousAt (fun w : (unitInterval × unitInterval) × FloerTime =>
            U.u (w.2, (2 * (w.1.2 : ℝ) - 1) / (1 - (2 * (w.1.2 : ℝ) - 1) ^ 2) -
              (1 - (w.1.1 : ℝ)) * a)) z := by
          refine U.u.continuous.continuousAt.comp ?_
          exact continuous_snd.continuousAt.prod_mk_nhds
            ((hρ_cont.continuousAt.div
              (continuous_const.sub (hρ_cont.pow 2)).continuousAt hden_ne).sub hτ_cont.continuousAt)
        refine hinner.congr ?_
        filter_upwards [hopen.mem_nhds ⟨hρ_gt, hρ_lt⟩] with w hw
        dsimp only [F]
        rw [if_neg (not_le.mpr hw.1), if_neg (not_le.mpr hw.2)]
  let H_map : C((unitInterval × unitInterval) × FloerTime, T.M) := ⟨F, hF_cont⟩
  refine ⟨{
    toContinuousMap := ContinuousMap.curry H_map
    map_zero_left := fun s => ContinuousMap.ext fun t => by
      change F ((0, s), t) = (shiftMap U a).toLoopSpacePath s t
      rw [FloerCylinderMap.toLoopSpacePath_apply]
      dsimp only [F, FloerCylinderMap.compactify, shiftMap, ContinuousMap.coe_mk]
      simp only [Set.Icc.coe_zero, sub_zero, one_mul]
    map_one_left := fun s => ContinuousMap.ext fun t => by
      change F ((1, s), t) = U.toLoopSpacePath s t
      rw [FloerCylinderMap.toLoopSpacePath_apply]
      dsimp only [F, FloerCylinderMap.compactify]
      simp only [Set.Icc.coe_one, sub_self, zero_mul, sub_zero]
    prop' := fun τ s hs => by
      rcases hs with rfl | rfl
      · refine ContinuousMap.ext fun t => ?_
        change F ((τ, 0), t) = (shiftMap U a).toLoopSpacePath 0 t
        rw [(shiftMap U a).toLoopSpacePath.source]
        dsimp only [F]
        norm_num
        rfl
      · refine ContinuousMap.ext fun t => ?_
        change F ((τ, 1), t) = (shiftMap U a).toLoopSpacePath 1 t
        rw [(shiftMap U a).toLoopSpacePath.target]
        dsimp only [F]
        norm_num
        rfl
  }⟩

/-- Piecewise gluing of two `FloerCylinderPath`s that both equal `(q.H, Jq)` on `[-2, 2]`. -/
def gluePath {T : FloerTarget} {p q r : FloerEnd T}
    (P₁ : FloerCylinderPath T p q) (P₂ : FloerCylinderPath T q r)
    (Jq : AlmostComplexStructure T.I T.M)
    (hP₁ : ∀ s : ℝ, s ≤ 2 → P₁.H s = q.H ∧ P₁.J s = Jq)
    (hP₂ : ∀ s : ℝ, -2 ≤ s → P₂.H s = q.H ∧ P₂.J s = Jq) :
    FloerCylinderPath T p r where
  H s := if 0 ≤ s then P₁.H s else P₂.H s
  smoothH := by
    letI := T.σ.manifold
    intro z
    by_cases hs : -2 < z.1.2
    · have hopen : IsOpen {w : (ℝ × ℝ) × T.M | -2 < w.1.2} :=
        isOpen_lt continuous_const (continuous_snd.comp continuous_fst)
      refine (P₁.smoothH z).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hs] with w hw
      by_cases hw0 : 0 ≤ w.1.2
      · simp only [if_pos hw0]
      · simp only [if_neg hw0]
        rw [(hP₁ w.1.2 (by linarith)).1, (hP₂ w.1.2 (le_of_lt hw)).1]
    · have hs2 : z.1.2 < 2 := by linarith
      have hopen : IsOpen {w : (ℝ × ℝ) × T.M | w.1.2 < 2} :=
        isOpen_lt (continuous_snd.comp continuous_fst) continuous_const
      refine (P₂.smoothH z).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hs2] with w hw
      by_cases hw0 : 0 ≤ w.1.2
      · simp only [if_pos hw0]
        rw [(hP₁ w.1.2 (le_of_lt hw)).1, (hP₂ w.1.2 (by linarith)).1]
      · simp only [if_neg hw0]
  J s := if 0 ≤ s then P₁.J s else P₂.J s
  smoothJ := by
    letI := T.σ.manifold
    intro z
    by_cases hs : -2 < z.1
    · have hopen : IsOpen {w : ℝ × TangentBundle T.I T.M | -2 < w.1} :=
        isOpen_lt continuous_const continuous_fst
      refine (P₁.smoothJ z).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hs] with w hw
      by_cases hw0 : 0 ≤ w.1
      · simp only [if_pos hw0]
      · simp only [if_neg hw0]
        rw [(hP₁ w.1 (by linarith)).2, (hP₂ w.1 (le_of_lt hw)).2]
    · have hs2 : z.1 < 2 := by linarith
      have hopen : IsOpen {w : ℝ × TangentBundle T.I T.M | w.1 < 2} :=
        isOpen_lt continuous_fst continuous_const
      refine (P₂.smoothJ z).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hs2] with w hw
      by_cases hw0 : 0 ≤ w.1
      · simp only [if_pos hw0]
        rw [(hP₁ w.1 (le_of_lt hw)).2, (hP₂ w.1 (by linarith)).2]
      · simp only [if_neg hw0]
  compatible s := by
    dsimp only
    split_ifs
    · exact P₁.compatible s
    · exact P₂.compatible s
  minus := P₂.minus
  plus := P₁.plus
  atMinus := by
    obtain ⟨M, hM⟩ := eventually_atBot.1 P₂.atMinus
    exact eventually_atBot.2 ⟨min M (-1), fun s hs => by
      have hnot : ¬(0 ≤ s) := by linarith [min_le_right M (-1)]
      simp only [if_neg hnot]
      exact hM s (hs.trans (min_le_left M (-1)))⟩
  atPlus := by
    obtain ⟨M, hM⟩ := eventually_atTop.1 P₁.atPlus
    exact eventually_atTop.2 ⟨max M 1, fun s hs => by
      have h0 : 0 ≤ s := by linarith [le_max_right M 1]
      simp only [if_pos h0]
      exact hM s ((le_max_left M 1).trans hs)⟩

/-- Piecewise gluing of two `FloerCylinderMap`s that both equal `q.loop` on `[-2, 2]`. -/
def glueMap {T : FloerTarget} {p q r : FloerEnd T}
    (U₁ : FloerCylinderMap T p q) (U₂ : FloerCylinderMap T q r)
    (hU₁ : ∀ t : FloerTime, ∀ s : ℝ, s ≤ 2 → U₁.u (t, s) = q.loop t)
    (hU₂ : ∀ t : FloerTime, ∀ s : ℝ, -2 ≤ s → U₂.u (t, s) = q.loop t) :
    FloerCylinderMap T p r where
  u := ⟨fun z => if 0 ≤ z.2 then U₁.u z else U₂.u z, by
    refine Continuous.if_le U₁.u.continuous U₂.u.continuous continuous_const continuous_snd ?_
    intro z hz
    rw [hU₁ z.1 z.2 (by linarith), hU₂ z.1 z.2 (by linarith)]⟩
  negative := by
    intro W hW hγ
    obtain ⟨M, hM⟩ := eventually_atBot.1 (U₂.negative W hW hγ)
    exact eventually_atBot.2 ⟨min M (-1), fun s hs t => by
      have hnot : ¬(0 ≤ s) := by linarith [min_le_right M (-1)]
      simpa only [ContinuousMap.coe_mk, if_neg hnot] using hM s (hs.trans (min_le_left M (-1))) t⟩
  positive := by
    intro W hW hγ
    obtain ⟨M, hM⟩ := eventually_atTop.1 (U₁.positive W hW hγ)
    exact eventually_atTop.2 ⟨max M 1, fun s hs t => by
      have h0 : 0 ≤ s := by linarith [le_max_right M 1]
      simpa only [ContinuousMap.coe_mk, if_pos h0] using hM s ((le_max_left M 1).trans hs) t⟩

theorem glueMap_smooth {T : FloerTarget} {p q r : FloerEnd T}
    (U₁ : FloerCylinderMap T p q) (U₂ : FloerCylinderMap T q r)
    (hU₁ : ∀ t : FloerTime, ∀ s : ℝ, s ≤ 2 → U₁.u (t, s) = q.loop t)
    (hU₂ : ∀ t : FloerTime, ∀ s : ℝ, -2 ≤ s → U₂.u (t, s) = q.loop t)
    (hsm₁ : letI := T.σ.manifold; ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (U₁.outward true))
    (hsm₂ : letI := T.σ.manifold; ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (U₂.outward true)) :
    letI := T.σ.manifold
    ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ ((glueMap U₁ U₂ hU₁ hU₂).outward true) := by
  letI := T.σ.manifold
  intro y
  have h1c : Continuous (fun w : PlaneCoord => w 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  by_cases hy : -2 < y 1
  · have hopen : IsOpen {w : PlaneCoord | -2 < w 1} := isOpen_lt continuous_const h1c
    refine (hsm₁ y).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hy] with w hw
    simp only [glueMap, FloerCylinderMap.outward, ContinuousMap.coe_mk, ↓reduceIte]
    by_cases hw0 : 0 ≤ w 1
    · rw [if_pos hw0]
    · rw [if_neg hw0, hU₁ _ _ (by linarith), hU₂ _ _ (le_of_lt hw)]
  · have hy2 : y 1 < 2 := by linarith
    have hopen : IsOpen {w : PlaneCoord | w 1 < 2} := isOpen_lt h1c continuous_const
    refine (hsm₂ y).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hy2] with w hw
    simp only [glueMap, FloerCylinderMap.outward, ContinuousMap.coe_mk, ↓reduceIte]
    by_cases hw0 : 0 ≤ w 1
    · rw [if_pos hw0, hU₁ _ _ (le_of_lt hw), hU₂ _ _ (by linarith)]
    · rw [if_neg hw0]

/-- The piecewise glued cylinder `glueMap U₁ U₂` represents `composeFloerClass`. -/
theorem floerRelativeClass_glueMap {T : FloerTarget} {p q r : FloerEnd T}
    (U₁ : FloerCylinderMap T p q) (U₂ : FloerCylinderMap T q r)
    (hU₁ : ∀ t : FloerTime, ∀ s : ℝ, s ≤ 2 → U₁.u (t, s) = q.loop t)
    (hU₂ : ∀ t : FloerTime, ∀ s : ℝ, -2 ≤ s → U₂.u (t, s) = q.loop t) :
    floerRelativeClass (glueMap U₁ U₂ hU₁ hU₂) =
      composeFloerClass (floerRelativeClass U₁) (floerRelativeClass U₂) := by
  rw [← floerRelativeClass_glue U₁ U₂, floerRelativeClass_eq_iff]
  let U₃ := glueMap U₁ U₂ hU₁ hU₂
  let γ₁ := U₁.toLoopSpacePath
  let γ₂ := U₂.toLoopSpacePath
  have hγ₁_half : ∀ s : unitInterval, (s : ℝ) ≤ 1 / 2 → γ₁ s = q.toLoopSpacePoint := by
    intro s hs
    refine ContinuousMap.ext fun t => ?_
    rw [FloerCylinderMap.toLoopSpacePath_apply]
    dsimp only [FloerCylinderMap.compactify]
    split_ifs with h1 h2
    · rfl
    · linarith
    · have hden : 0 < 1 - (2 * (s : ℝ) - 1) ^ 2 := by nlinarith
      have hle : (2 * (s : ℝ) - 1) / (1 - (2 * (s : ℝ) - 1) ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
      exact hU₁ t _ (by linarith)
  have hγ₂_half : ∀ s : unitInterval, (1 / 2 : ℝ) ≤ (s : ℝ) → γ₂ s = q.toLoopSpacePoint := by
    intro s hs
    refine ContinuousMap.ext fun t => ?_
    rw [FloerCylinderMap.toLoopSpacePath_apply]
    dsimp only [FloerCylinderMap.compactify]
    split_ifs with h1 h2
    · linarith
    · rfl
    · have hden : 0 < 1 - (2 * (s : ℝ) - 1) ^ 2 := by nlinarith
      have hge : 0 ≤ (2 * (s : ℝ) - 1) / (1 - (2 * (s : ℝ) - 1) ^ 2) :=
        div_nonneg (by linarith) hden.le
      exact hU₂ t _ (by linarith)
  have hγ₃_eq : ∀ s : unitInterval, U₃.toLoopSpacePath s =
      if (s : ℝ) ≤ 1 / 2 then γ₂ s else γ₁ s := by
    intro s
    refine ContinuousMap.ext fun t => ?_
    by_cases hs : (s : ℝ) ≤ 1 / 2
    · rw [if_pos hs, FloerCylinderMap.toLoopSpacePath_apply, FloerCylinderMap.toLoopSpacePath_apply]
      dsimp only [FloerCylinderMap.compactify, U₃, glueMap, ContinuousMap.coe_mk]
      split_ifs with h1 h2 h3
      · rfl
      · linarith
      · have hden : 0 < 1 - (2 * (s : ℝ) - 1) ^ 2 := by nlinarith
        have hle : (2 * (s : ℝ) - 1) / (1 - (2 * (s : ℝ) - 1) ^ 2) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
        have hzero : (2 * (s : ℝ) - 1) / (1 - (2 * (s : ℝ) - 1) ^ 2) = 0 := le_antisymm hle h3
        rw [hzero, hU₁ t 0 (by norm_num), hU₂ t 0 (by norm_num)]
      · rfl
    · rw [if_neg hs, FloerCylinderMap.toLoopSpacePath_apply, FloerCylinderMap.toLoopSpacePath_apply]
      dsimp only [FloerCylinderMap.compactify, U₃, glueMap, ContinuousMap.coe_mk]
      split_ifs with h1 h2 h3
      · linarith
      · rfl
      · rfl
      · have hden : 0 < 1 - (2 * (s : ℝ) - 1) ^ 2 := by nlinarith
        have hge : 0 ≤ (2 * (s : ℝ) - 1) / (1 - (2 * (s : ℝ) - 1) ^ 2) :=
          div_nonneg (by linarith) hden.le
        exact absurd hge h3
  -- Linear reparametrization homotopy from `U₃.toLoopSpacePath` to `γ₂.trans γ₁`
  let Hfun : unitInterval × unitInterval → C(FloerTime, T.M) := fun z =>
    if (z.2 : ℝ) ≤ 1 / 2 then
      γ₂.extend ((1 + (z.1 : ℝ)) * (z.2 : ℝ))
    else
      γ₁.extend ((1 + (z.1 : ℝ)) * (z.2 : ℝ) - (z.1 : ℝ))
  have hH_cont : Continuous Hfun := by
    refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd) continuous_const ?_
    · exact γ₂.continuous_extend.comp
        ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_subtype_val.comp continuous_snd))
    · exact γ₁.continuous_extend.comp
        (((continuous_const.add (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_subtype_val.comp continuous_snd)).sub
          (continuous_subtype_val.comp continuous_fst))
    · intro z hz
      have hL : (1 + (z.1 : ℝ)) * (z.2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
        rw [hz]; constructor <;> linarith [z.1.2.1, z.1.2.2]
      have hR : (1 + (z.1 : ℝ)) * (z.2 : ℝ) - (z.1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
        rw [hz]; constructor <;> linarith [z.1.2.1, z.1.2.2]
      have hLge : (1 / 2 : ℝ) ≤ (1 + (z.1 : ℝ)) * (z.2 : ℝ) := by
        rw [hz]; linarith [z.1.2.1]
      have hRle : (1 + (z.1 : ℝ)) * (z.2 : ℝ) - (z.1 : ℝ) ≤ 1 / 2 := by
        rw [hz]; linarith [z.1.2.1]
      rw [γ₂.extend_extends hL, γ₁.extend_extends hR, hγ₂_half ⟨_, hL⟩ hLge, hγ₁_half ⟨_, hR⟩ hRle]
  refine ⟨{
    toContinuousMap := ⟨Hfun, hH_cont⟩
    map_zero_left := fun s => by
      change Hfun (0, s) = U₃.toLoopSpacePath s
      rw [hγ₃_eq s]
      dsimp only [Hfun]
      simp only [Set.Icc.coe_zero, add_zero, one_mul, sub_zero]
      split_ifs
      · exact γ₂.extend_extends s.2
      · exact γ₁.extend_extends s.2
    map_one_left := fun s => by
      change Hfun (1, s) = (U₁.glue U₂).toLoopSpacePath s
      rw [U₁.glue_toLoopSpacePath U₂]
      change Hfun (1, s) = (γ₂.trans γ₁) s
      dsimp only [Hfun]
      rw [Path.trans_apply]
      simp only [Set.Icc.coe_one]
      split_ifs with hs
      · have h2s : (1 + (1 : ℝ)) * (s : ℝ) = 2 * (s : ℝ) := by ring
        rw [h2s]
        exact γ₂.extend_extends ⟨by linarith [s.2.1], by linarith⟩
      · have h2s : (1 + (1 : ℝ)) * (s : ℝ) - 1 = 2 * (s : ℝ) - 1 := by ring
        rw [h2s]
        exact γ₁.extend_extends ⟨by linarith, by linarith [s.2.2]⟩
    prop' := fun τ s hs => by
      rcases hs with rfl | rfl
      · change Hfun (τ, 0) = U₃.toLoopSpacePath 0
        rw [U₃.toLoopSpacePath.source]
        dsimp only [Hfun]
        simp only [Set.Icc.coe_zero, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte, mul_zero,
          Path.extend_zero]
      · change Hfun (τ, 1) = U₃.toLoopSpacePath 1
        rw [U₃.toLoopSpacePath.target]
        dsimp only [Hfun]
        simp only [Set.Icc.coe_one, show ¬((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte, mul_one,
          add_sub_cancel_right, Path.extend_one]
  }⟩

/-! ### 3. Packaged neck-constant gluing data -/

/-- Four smooth, end-constant Floer stages `(s₁, s₂, s₃, sq)` agreeing with the constant
orbit cylinder `sq` on the neck `[-2, 2]` and matching piecewise outside it. -/
structure NeckGluingData (T : FloerTarget) (p q r : FloerEnd T) (k : ℕ) (δ : ℝ) : Type 1 where
  R : ℕ
  hR : 4 ≤ R
  Jq : AlmostComplexStructure T.I T.M
  s₁ : FloerStage T p q k δ R
  s₂ : FloerStage T q r k δ R
  s₃ : FloerStage T p r k δ R
  sq : FloerStage T q q k δ R
  smooth₁ : letI := T.σ.manifold; ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (s₁.map.outward true)
  smooth₂ : letI := T.σ.manifold; ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (s₂.map.outward true)
  smooth₃ : letI := T.σ.manifold; ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (s₃.map.outward true)
  smoothq : letI := T.σ.manifold; ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (sq.map.outward true)
  -- `sq` is constant everywhere
  sq_H : ∀ s : ℝ, sq.path.H s = q.H
  sq_J : ∀ s : ℝ, sq.path.J s = Jq
  sq_map : ∀ y : PlaneCoord, sq.map.outward true y = q.loop (y 0 : FloerTime)
  -- Neck constancy on `[-2, 2]` (in fact half-lines for `s₁` and `s₂`)
  s₁_neck_H : ∀ s : ℝ, s ≤ 2 → s₁.path.H s = q.H
  s₁_neck_J : ∀ s : ℝ, s ≤ 2 → s₁.path.J s = Jq
  s₁_neck_map : ∀ y : PlaneCoord, y 1 ≤ 2 → s₁.map.outward true y = q.loop (y 0 : FloerTime)
  s₂_neck_H : ∀ s : ℝ, -2 ≤ s → s₂.path.H s = q.H
  s₂_neck_J : ∀ s : ℝ, -2 ≤ s → s₂.path.J s = Jq
  s₂_neck_map : ∀ y : PlaneCoord, -2 ≤ y 1 → s₂.map.outward true y = q.loop (y 0 : FloerTime)
  -- Agreement of `s₃` with `s₁` on `s ≥ -2` and `s₂` on `s ≤ 2`
  s₃_pos_H : ∀ s : ℝ, -2 ≤ s → s₃.path.H s = s₁.path.H s
  s₃_pos_J : ∀ s : ℝ, -2 ≤ s → s₃.path.J s = s₁.path.J s
  s₃_pos_map : ∀ y : PlaneCoord, -2 ≤ y 1 → s₃.map.outward true y = s₁.map.outward true y
  s₃_neg_H : ∀ s : ℝ, s ≤ 2 → s₃.path.H s = s₂.path.H s
  s₃_neg_J : ∀ s : ℝ, s ≤ 2 → s₃.path.J s = s₂.path.J s
  s₃_neg_map : ∀ y : PlaneCoord, y 1 ≤ 2 → s₃.map.outward true y = s₂.map.outward true y
  -- End constancy outside `[-R, R]`
  s₁_ends : ∀ y : PlaneCoord, (R : ℝ) ≤ |y 1| →
    s₁.map.outward true y = if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime)
  s₂_ends : ∀ y : PlaneCoord, (R : ℝ) ≤ |y 1| →
    s₂.map.outward true y = if 0 ≤ y 1 then q.loop (y 0 : FloerTime) else r.loop (y 0 : FloerTime)
  s₃_ends : ∀ y : PlaneCoord, (R : ℝ) ≤ |y 1| →
    s₃.map.outward true y = if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else r.loop (y 0 : FloerTime)

private theorem floerRelativeClass_eq_of_retraction_aux
    {T : FloerTarget} {p q : FloerEnd T}
    {N : ℕ} {e : T.M → EuclideanSpace ℝ (Fin N)} {ε : ℝ} {r : EuclideanSpace ℝ (Fin N) → T.M}
    (hε : 0 < ε) (he : Continuous e) (hr : ∀ x, r (e x) = x)
    (hr_cont : ContinuousOn r (Metric.thickening ε (Set.range e)))
    {u U : FloerCylinderMap T p q}
    (hclose : ∀ y : PlaneCoord, dist (e (u.outward true y)) (e (U.outward true y)) < ε) :
    floerRelativeClass u = floerRelativeClass U := by
  rw [floerRelativeClass_eq_iff]
  have hdist_path : ∀ (s : unitInterval) (θ : FloerTime),
      dist (e (u.toLoopSpacePath s θ)) (e (U.toLoopSpacePath s θ)) < ε := by
    intro s θ
    rcases eq_or_lt_of_le s.2.1 with hs0 | hs0
    · have hs : s = 0 := Subtype.ext hs0.symm
      rw [hs, u.toLoopSpacePath.source, U.toLoopSpacePath.source, dist_self]; exact hε
    · rcases eq_or_lt_of_le s.2.2 with hs1 | hs1
      · have hs : s = 1 := Subtype.ext hs1
        rw [hs, u.toLoopSpacePath.target, U.toLoopSpacePath.target, dist_self]; exact hε
      · rw [FloerCylinderMap.toLoopSpacePath_apply, FloerCylinderMap.toLoopSpacePath_apply]
        set ρ : ℝ := 2 * (s : ℝ) - 1
        have hρ1 : -1 < ρ := by dsimp [ρ]; linarith
        have hρ2 : ρ < 1 := by dsimp [ρ]; linarith
        simp only [FloerCylinderMap.compactify, not_le.mpr hρ1, not_le.mpr hρ2, if_false]
        obtain ⟨θ₀, rfl⟩ := Quotient.exists_rep θ
        let y : PlaneCoord := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![θ₀, ρ / (1 - ρ ^ 2)]
        exact hclose y
  let H_eucl : (unitInterval × unitInterval) × FloerTime → EuclideanSpace ℝ (Fin N) := fun z =>
    (1 - (z.1.1 : ℝ)) • e (u.toLoopSpacePath z.1.2 z.2) +
      (z.1.1 : ℝ) • e (U.toLoopSpacePath z.1.2 z.2)
  have hH_mem : ∀ z, H_eucl z ∈ Metric.thickening ε (Set.range e) := by
    intro z
    rw [Metric.mem_thickening_iff]
    refine ⟨e (u.toLoopSpacePath z.1.2 z.2), ⟨_, rfl⟩, ?_⟩
    have hsub : H_eucl z - e (u.toLoopSpacePath z.1.2 z.2) =
        (z.1.1 : ℝ) • (e (U.toLoopSpacePath z.1.2 z.2) - e (u.toLoopSpacePath z.1.2 z.2)) := by
      dsimp only [H_eucl]; module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg z.1.1.2.1, ← dist_eq_norm, dist_comm]
    calc (z.1.1 : ℝ) * dist (e (u.toLoopSpacePath z.1.2 z.2)) (e (U.toLoopSpacePath z.1.2 z.2))
        ≤ 1 * dist (e (u.toLoopSpacePath z.1.2 z.2)) (e (U.toLoopSpacePath z.1.2 z.2)) :=
          mul_le_mul_of_nonneg_right z.1.1.2.2 dist_nonneg
      _ = dist (e (u.toLoopSpacePath z.1.2 z.2)) (e (U.toLoopSpacePath z.1.2 z.2)) := one_mul _
      _ < ε := hdist_path z.1.2 z.2
  have hpath_cont : ∀ v : FloerCylinderMap T p q,
      Continuous (fun z : (unitInterval × unitInterval) × FloerTime => v.toLoopSpacePath z.1.2 z.2) := by
    intro v
    have heq : (fun z : (unitInterval × unitInterval) × FloerTime => v.toLoopSpacePath z.1.2 z.2) =
        fun z => FloerCylinderMap.pathCylinder v.toLoopSpacePath (z.2, 2 * (z.1.2 : ℝ) - 1) := by
      funext z
      simp only [FloerCylinderMap.pathCylinder]
      rw [show (2 * (z.1.2 : ℝ) - 1 + 1) / 2 = (z.1.2 : ℝ) by ring, v.toLoopSpacePath.extend_extends' z.1.2]
    rw [heq]
    exact (FloerCylinderMap.pathCylinder_continuous v.toLoopSpacePath).comp
      (continuous_snd.prod_mk ((continuous_const.mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).sub continuous_const))
  have hH_eucl_cont : Continuous H_eucl := by
    have ht : Continuous (fun z : (unitInterval × unitInterval) × FloerTime => (z.1.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    exact ((continuous_const.sub ht).smul (he.comp (hpath_cont u))).add
      (ht.smul (he.comp (hpath_cont U)))
  let H_map : C((unitInterval × unitInterval) × FloerTime, T.M) :=
    ⟨fun z => r (H_eucl z), hr_cont.comp_continuous hH_eucl_cont hH_mem⟩
  refine ⟨{
    toContinuousMap := ContinuousMap.curry H_map
    map_zero_left := fun s => ContinuousMap.ext fun θ => by
      change r ((1 - (0 : ℝ)) • e (u.toLoopSpacePath s θ) + (0 : ℝ) • e (U.toLoopSpacePath s θ)) = _
      simp [hr]
    map_one_left := fun s => ContinuousMap.ext fun θ => by
      change r ((1 - (1 : ℝ)) • e (u.toLoopSpacePath s θ) + (1 : ℝ) • e (U.toLoopSpacePath s θ)) = _
      simp [hr]
    prop' := fun t s hs => by
      rcases hs with rfl | rfl
      · refine ContinuousMap.ext fun θ => ?_
        change r ((1 - (t : ℝ)) • e (u.toLoopSpacePath 0 θ) + (t : ℝ) • e (U.toLoopSpacePath 0 θ)) =
          u.toLoopSpacePath 0 θ
        rw [u.toLoopSpacePath.source, U.toLoopSpacePath.source, ← add_smul, sub_add_cancel, one_smul, hr]
      · refine ContinuousMap.ext fun θ => ?_
        change r ((1 - (t : ℝ)) • e (u.toLoopSpacePath 1 θ) + (t : ℝ) • e (U.toLoopSpacePath 1 θ)) =
          u.toLoopSpacePath 1 θ
        rw [u.toLoopSpacePath.target, U.toLoopSpacePath.target, ← add_smul, sub_add_cancel, one_smul, hr]
  }⟩

/-- Existence of `NeckGluingData` matching the relative classes of `(m₁, m₂, m₃)`. -/
theorem NeckGluingData.exists {T : FloerTarget} (hnt : Nontrivial T.E)
    {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (m₃ : FloerModelledDatum T p r k δ)
    (hmatch : m₁.stage.path.matches m₂.stage.path)
    (hclass : floerRelativeClass m₃.stage.map =
      composeFloerClass (floerRelativeClass m₁.stage.map) (floerRelativeClass m₂.stage.map)) :
    ∃ nd : NeckGluingData T p q r k δ,
      floerRelativeClass nd.s₁.map = floerRelativeClass m₁.stage.map ∧
      floerRelativeClass nd.s₂.map = floerRelativeClass m₂.stage.map ∧
      floerRelativeClass nd.s₃.map = floerRelativeClass m₃.stage.map := by
  letI := T.σ.manifold
  letI := T.σ.finite
  haveI : Nonempty T.M := ⟨m₁.stage.map.u (0, 0)⟩
  obtain ⟨N, e, ε, ret, hε, he, hret, hret_sm⟩ :=
    FloerLinearization.Index.exists_smooth_retraction_mdiff (M := T.M) T.I T.boundaryless
  let O : Set (T.M × T.M) := {z | dist (e z.1) (e z.2) < ε}
  have hOopen : IsOpen O :=
    isOpen_lt (continuous_dist.comp
      ((he.continuous.comp continuous_fst).prod_mk (he.continuous.comp continuous_snd)))
      continuous_const
  have hOdiag : ∀ x : T.M, (x, x) ∈ O := fun x => by simp [O, hε]
  obtain ⟨(U₁₀ : FloerCylinderMap T p q), _, hU₁₀_sm, ⟨R₁₀, hU₁₀_const⟩, hU₁₀_O, -⟩ :=
    FloerLinearization.Index.exists_smooth_same_index m₁.stage.includeData.1 hnt O hOopen hOdiag
  obtain ⟨(U₂₀ : FloerCylinderMap T q r), _, hU₂₀_sm, ⟨R₂₀, hU₂₀_const⟩, hU₂₀_O, -⟩ :=
    FloerLinearization.Index.exists_smooth_same_index m₂.stage.includeData.1 hnt O hOopen hOdiag
  have hcl₁₀ : floerRelativeClass U₁₀ = floerRelativeClass m₁.stage.map :=
    (floerRelativeClass_eq_of_retraction_aux hε he.continuous hret hret_sm.continuousOn hU₁₀_O).symm
  have hcl₂₀ : floerRelativeClass U₂₀ = floerRelativeClass m₂.stage.map :=
    (floerRelativeClass_eq_of_retraction_aux hε he.continuous hret hret_sm.continuousOn hU₂₀_O).symm
  -- Choose shift amounts large enough so both paths and maps are constant on the neck `[-2, 2]`
  set R₁ : ℝ := max (max R₁₀ (m₁.R : ℝ)) 1 with hR₁_def
  set R₂ : ℝ := max (max R₂₀ (m₂.R : ℝ)) 1 with hR₂_def
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR₂_pos : 0 < R₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hU₁₀_R₁ : ∀ y : PlaneCoord, R₁ ≤ |y 1| →
      U₁₀.outward true y = if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime) :=
    fun y hy => hU₁₀_const y ((le_max_left R₁₀ _).trans ((le_max_left _ 1).trans hy))
  have hU₂₀_R₂ : ∀ y : PlaneCoord, R₂ ≤ |y 1| →
      U₂₀.outward true y = if 0 ≤ y 1 then q.loop (y 0 : FloerTime) else r.loop (y 0 : FloerTime) :=
    fun y hy => hU₂₀_const y ((le_max_left R₂₀ _).trans ((le_max_left _ 1).trans hy))
  set a₁ : ℝ := R₁ + 2 with ha₁_def
  set a₂ : ℝ := -(R₂ + 2) with ha₂_def
  let P₁ := shiftPath m₁.stage.path a₁
  let P₂ := shiftPath m₂.stage.path a₂
  let U₁ := shiftMap U₁₀ a₁
  let U₂ := shiftMap U₂₀ a₂
  let Jq := m₁.stage.path.minus
  have hJq_eq : m₂.stage.path.plus = Jq := hmatch.symm
  have hP₁_neck : ∀ s : ℝ, s ≤ 2 → P₁.H s = q.H ∧ P₁.J s = Jq := fun s hs => by
    refine m₁.stage.left (s - a₁) ?_
    have : (m₁.R : ℝ) ≤ R₁ := (le_max_right R₁₀ _).trans (le_max_left _ 1)
    linarith
  have hP₂_neck : ∀ s : ℝ, -2 ≤ s → P₂.H s = q.H ∧ P₂.J s = Jq := fun s hs => by
    rw [← hJq_eq]
    refine m₂.stage.right (s - a₂) ?_
    have : (m₂.R : ℝ) ≤ R₂ := (le_max_right R₂₀ _).trans (le_max_left _ 1)
    linarith
  have hU₁_neck : ∀ y : PlaneCoord, y 1 ≤ 2 → U₁.outward true y = q.loop (y 0 : FloerTime) := by
    intro y hy
    have hs : y 1 - a₁ ≤ -R₁ := by linarith
    have habs : R₁ ≤ |(y - a₁ • planeDir 1 : PlaneCoord) 1| := by
      have h1 : (y - a₁ • planeDir 1 : PlaneCoord) 1 = y 1 - a₁ := by
        simp [planeDir, EuclideanSpace.single_apply]
      rw [h1, abs_of_neg (by linarith)]; linarith
    have hc := hU₁₀_R₁ (y - a₁ • planeDir 1) habs
    have h0 : (y - a₁ • planeDir 1 : PlaneCoord) 0 = y 0 := by
      simp [planeDir, EuclideanSpace.single_apply]
    have h1 : (y - a₁ • planeDir 1 : PlaneCoord) 1 = y 1 - a₁ := by
      simp [planeDir, EuclideanSpace.single_apply]
    rw [h0, h1, if_neg (by linarith : ¬(0 ≤ y 1 - a₁))] at hc
    simpa [U₁, shiftMap, FloerCylinderMap.outward, h0, h1] using hc
  have hU₂_neck : ∀ y : PlaneCoord, -2 ≤ y 1 → U₂.outward true y = q.loop (y 0 : FloerTime) := by
    intro y hy
    have hs : R₂ ≤ y 1 - a₂ := by linarith
    have habs : R₂ ≤ |(y - a₂ • planeDir 1 : PlaneCoord) 1| := by
      have h1 : (y - a₂ • planeDir 1 : PlaneCoord) 1 = y 1 - a₂ := by
        simp [planeDir, EuclideanSpace.single_apply]
      rw [h1, abs_of_nonneg (by linarith)]; linarith
    have hc := hU₂₀_R₂ (y - a₂ • planeDir 1) habs
    have h0 : (y - a₂ • planeDir 1 : PlaneCoord) 0 = y 0 := by
      simp [planeDir, EuclideanSpace.single_apply]
    have h1 : (y - a₂ • planeDir 1 : PlaneCoord) 1 = y 1 - a₂ := by
      simp [planeDir, EuclideanSpace.single_apply]
    rw [h0, h1, if_pos (by linarith : 0 ≤ y 1 - a₂)] at hc
    simpa [U₂, shiftMap, FloerCylinderMap.outward, h0, h1] using hc
  have hU₁_neck_u : ∀ t : FloerTime, ∀ s : ℝ, s ≤ 2 → U₁.u (t, s) = q.loop t := by
    intro t s hs
    obtain ⟨t₀, rfl⟩ := Quotient.exists_rep t
    have h := hU₁_neck (FloerEndMap.Tube.pt t₀ s) (by simpa [FloerEndMap.Tube.pt_one] using hs)
    simpa [FloerCylinderMap.outward, FloerEndMap.Tube.pt_zero, FloerEndMap.Tube.pt_one] using h
  have hU₂_neck_u : ∀ t : FloerTime, ∀ s : ℝ, -2 ≤ s → U₂.u (t, s) = q.loop t := by
    intro t s hs
    obtain ⟨t₀, rfl⟩ := Quotient.exists_rep t
    have h := hU₂_neck (FloerEndMap.Tube.pt t₀ s) (by simpa [FloerEndMap.Tube.pt_one] using hs)
    simpa [FloerCylinderMap.outward, FloerEndMap.Tube.pt_zero, FloerEndMap.Tube.pt_one] using h
  let P₃ := gluePath P₁ P₂ Jq hP₁_neck hP₂_neck
  let U₃ := glueMap U₁ U₂ hU₁_neck_u hU₂_neck_u
  let Pq := constOrbitPathOf m₁.stage.path
  let Uq := constOrbitMap q
  -- Common cutoff `R : ℕ`
  obtain ⟨R, hR_ge⟩ := exists_nat_ge (max (max (2 * R₁ + 4) (2 * R₂ + 4)) 4)
  have hR4 : 4 ≤ R := by
    have : (4 : ℝ) ≤ (R : ℝ) := (le_max_right _ _).trans hR_ge
    exact_mod_cast this
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 4) hR4)
  have hR_1 : 2 * R₁ + 4 ≤ (R : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hR_ge)
  have hR_2 : 2 * R₂ + 4 ≤ (R : ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans hR_ge)
  have hU₁_sm : ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (U₁.outward true) := shiftMap_smooth U₁₀ a₁ hU₁₀_sm
  have hU₂_sm : ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (U₂.outward true) := shiftMap_smooth U₂₀ a₂ hU₂₀_sm
  have hU₃_sm : ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (U₃.outward true) :=
    glueMap_smooth U₁ U₂ hU₁_neck_u hU₂_neck_u hU₁_sm hU₂_sm
  have hUq_sm : ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (Uq.outward true) := constOrbitMap_smooth q
  have hU₁_ends : ∀ y : PlaneCoord, (R : ℝ) ≤ |y 1| →
      U₁.outward true y = if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime) := by
    intro y hy
    by_cases h0 : 0 ≤ y 1
    · rw [if_pos h0]
      have hy1 : (R : ℝ) ≤ y 1 := by rwa [abs_of_nonneg h0] at hy
      have h1 : (y - a₁ • planeDir 1 : PlaneCoord) 1 = y 1 - a₁ := by
        simp [planeDir, EuclideanSpace.single_apply]
      have h0' : (y - a₁ • planeDir 1 : PlaneCoord) 0 = y 0 := by
        simp [planeDir, EuclideanSpace.single_apply]
      have habs : R₁ ≤ |(y - a₁ • planeDir 1 : PlaneCoord) 1| := by
        rw [h1, abs_of_nonneg (by linarith)]; linarith
      have hc := hU₁₀_R₁ (y - a₁ • planeDir 1) habs
      rw [h0', h1, if_pos (by linarith : 0 ≤ y 1 - a₁)] at hc
      simpa [U₁, shiftMap, FloerCylinderMap.outward, h0', h1] using hc
    · rw [if_neg h0]
      exact hU₁_neck y (by linarith)
  have hU₂_ends : ∀ y : PlaneCoord, (R : ℝ) ≤ |y 1| →
      U₂.outward true y = if 0 ≤ y 1 then q.loop (y 0 : FloerTime) else r.loop (y 0 : FloerTime) := by
    intro y hy
    by_cases h0 : 0 ≤ y 1
    · rw [if_pos h0]
      exact hU₂_neck y (by linarith)
    · rw [if_neg h0]
      have hy1 : y 1 ≤ -(R : ℝ) := by
        have := abs_of_neg (not_le.mp h0); linarith
      have h1 : (y - a₂ • planeDir 1 : PlaneCoord) 1 = y 1 - a₂ := by
        simp [planeDir, EuclideanSpace.single_apply]
      have h0' : (y - a₂ • planeDir 1 : PlaneCoord) 0 = y 0 := by
        simp [planeDir, EuclideanSpace.single_apply]
      have habs : R₂ ≤ |(y - a₂ • planeDir 1 : PlaneCoord) 1| := by
        rw [h1, abs_of_neg (by linarith)]; linarith
      have hc := hU₂₀_R₂ (y - a₂ • planeDir 1) habs
      rw [h0', h1, if_neg (by linarith : ¬(0 ≤ y 1 - a₂))] at hc
      simpa [U₂, shiftMap, FloerCylinderMap.outward, h0', h1] using hc
  have hU₃_ends : ∀ y : PlaneCoord, (R : ℝ) ≤ |y 1| →
      U₃.outward true y = if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else r.loop (y 0 : FloerTime) := by
    intro y hy
    simp only [U₃, glueMap, FloerCylinderMap.outward, ContinuousMap.coe_mk, ↓reduceIte]
    by_cases h0 : 0 ≤ y 1
    · rw [if_pos h0, if_pos h0]
      simpa [FloerCylinderMap.outward, if_pos h0] using hU₁_ends y hy
    · rw [if_neg h0, if_neg h0]
      simpa [FloerCylinderMap.outward, if_neg h0] using hU₂_ends y hy
  have hUq_ends : ∀ y : PlaneCoord, (R : ℝ) ≤ |y 1| →
      Uq.outward true y = if 0 ≤ y 1 then q.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime) := by
    intro y _; simp [Uq, constOrbitMap, FloerCylinderMap.outward]
  have hU₁_w : U₁.weighted k δ := end_constant_weighted U₁ hU₁_sm R hR_pos hU₁_ends
  have hU₂_w : U₂.weighted k δ := end_constant_weighted U₂ hU₂_sm R hR_pos hU₂_ends
  have hU₃_w : U₃.weighted k δ := end_constant_weighted U₃ hU₃_sm R hR_pos hU₃_ends
  have hUq_w : Uq.weighted k δ := end_constant_weighted Uq hUq_sm R hR_pos hUq_ends
  have hP₁_small : P₁.admissible k δ := m₁.stage.small
  have hP₂_small : P₂.admissible k δ := m₂.stage.small
  have hP₃_small : P₃.admissible k δ :=
    ⟨m₁.stage.small.1, m₁.stage.small.2.1, m₁.stage.small.2.2.1,
      m₂.stage.small.2.2.2.1, m₁.stage.small.2.2.2.2⟩
  have hPq_small : Pq.admissible k δ :=
    ⟨m₁.stage.small.1, m₁.stage.small.2.1, m₁.stage.small.2.2.1,
      m₁.stage.small.2.2.2.1, m₁.stage.small.2.2.2.1⟩
  let s₁ : FloerStage T p q k δ R :=
    ⟨P₁, hP₁_small, U₁, hU₁_w,
      fun s hs => hP₁_neck s (by linarith),
      fun s hs => m₁.stage.right (s - a₁) (by
        have : (m₁.R : ℝ) ≤ R₁ := (le_max_right R₁₀ _).trans (le_max_left _ 1)
        linarith)⟩
  let s₂ : FloerStage T q r k δ R :=
    ⟨P₂, hP₂_small, U₂, hU₂_w,
      fun s hs => m₂.stage.left (s - a₂) (by
        have : (m₂.R : ℝ) ≤ R₂ := (le_max_right R₂₀ _).trans (le_max_left _ 1)
        linarith),
      fun s hs => by
        dsimp only [P₂, shiftPath]
        rw [hJq_eq]
        exact hP₂_neck s (by linarith)⟩
  let s₃ : FloerStage T p r k δ R :=
    ⟨P₃, hP₃_small, U₃, hU₃_w,
      fun s hs => by
        have hnot : ¬(0 ≤ s) := by linarith
        simpa only [P₃, gluePath, if_neg hnot] using s₂.left s hs,
      fun s hs => by
        have h0 : 0 ≤ s := by linarith
        simpa only [P₃, gluePath, if_pos h0] using s₁.right s hs⟩
  let sq : FloerStage T q q k δ R :=
    ⟨Pq, hPq_small, Uq, hUq_w, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
  refine ⟨{
    R := R
    hR := hR4
    Jq := Jq
    s₁ := s₁
    s₂ := s₂
    s₃ := s₃
    sq := sq
    smooth₁ := hU₁_sm
    smooth₂ := hU₂_sm
    smooth₃ := hU₃_sm
    smoothq := hUq_sm
    sq_H := fun _ => rfl
    sq_J := fun _ => rfl
    sq_map := fun _ => rfl
    s₁_neck_H := fun s hs => (hP₁_neck s hs).1
    s₁_neck_J := fun s hs => (hP₁_neck s hs).2
    s₁_neck_map := hU₁_neck
    s₂_neck_H := fun s hs => (hP₂_neck s hs).1
    s₂_neck_J := fun s hs => (hP₂_neck s hs).2
    s₂_neck_map := hU₂_neck
    s₃_pos_H := fun s hs => by
      dsimp only [s₃, s₁, P₃, gluePath]
      split_ifs with h0
      · rfl
      · rw [(hP₁_neck s (by linarith)).1, (hP₂_neck s hs).1]
    s₃_pos_J := fun s hs => by
      dsimp only [s₃, s₁, P₃, gluePath]
      split_ifs with h0
      · rfl
      · rw [(hP₁_neck s (by linarith)).2, (hP₂_neck s hs).2]
    s₃_pos_map := fun y hy => by
      change (if 0 ≤ y 1 then U₁.u ((y 0 : FloerTime), y 1) else U₂.u ((y 0 : FloerTime), y 1)) =
        U₁.u ((y 0 : FloerTime), y 1)
      split_ifs with h0
      · rfl
      · rw [hU₁_neck_u _ _ (by linarith), hU₂_neck_u _ _ hy]
    s₃_neg_H := fun s hs => by
      dsimp only [s₃, s₂, P₃, gluePath]
      split_ifs with h0
      · rw [(hP₁_neck s hs).1, (hP₂_neck s (by linarith)).1]
      · rfl
    s₃_neg_J := fun s hs => by
      dsimp only [s₃, s₂, P₃, gluePath]
      split_ifs with h0
      · rw [(hP₁_neck s hs).2, (hP₂_neck s (by linarith)).2]
      · rfl
    s₃_neg_map := fun y hy => by
      change (if 0 ≤ y 1 then U₁.u ((y 0 : FloerTime), y 1) else U₂.u ((y 0 : FloerTime), y 1)) =
        U₂.u ((y 0 : FloerTime), y 1)
      split_ifs with h0
      · rw [hU₁_neck_u _ _ hy, hU₂_neck_u _ _ (by linarith)]
      · rfl
    s₁_ends := hU₁_ends
    s₂_ends := hU₂_ends
    s₃_ends := hU₃_ends
  }, ?_, ?_, ?_⟩
  · exact (floerRelativeClass_shiftMap U₁₀ a₁ R₁ hR₁_pos.le hU₁₀_R₁).trans hcl₁₀
  · exact (floerRelativeClass_shiftMap U₂₀ a₂ R₂ hR₂_pos.le hU₂₀_R₂).trans hcl₂₀
  · rw [floerRelativeClass_glueMap U₁ U₂ hU₁_neck_u hU₂_neck_u,
      (floerRelativeClass_shiftMap U₁₀ a₁ R₁ hR₁_pos.le hU₁₀_R₁).trans hcl₁₀,
      (floerRelativeClass_shiftMap U₂₀ a₂ R₂ hR₂_pos.le hU₂₀_R₂).trans hcl₂₀, ← hclass]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd
end
