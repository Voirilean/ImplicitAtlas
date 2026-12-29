import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.Weight
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.Collar
import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy.LocalTransport

/-! # Solving the perturbed two-piece system on a common neighborhood -/

/-! The two-piece Neumann equation on the whole product of broken targets.
The iteration follows TripleGluingAnalytic with identity projection. -/
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
open Filter Topology

private theorem neumann {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] (EZ : Z →L[ℝ] Z) (hEZ : ‖EZ‖ ≤ 1 / 2)
    (v₀ : Z) : ∃ u : Z, u + EZ u = v₀ := by
  let iterEZ : ℕ → (Z →L[ℝ] Z) := Nat.rec (ContinuousLinearMap.id ℝ Z)
    (fun _ prev => (-EZ).comp prev)
  have hiter_norm : ∀ n : ℕ, ‖iterEZ n‖ ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      simp only [iterEZ, pow_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ n ih =>
      calc ‖iterEZ (n + 1)‖ = ‖(-EZ).comp (iterEZ n)‖ := rfl
        _ ≤ ‖-EZ‖ * ‖iterEZ n‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖EZ‖ * ‖iterEZ n‖ := by rw [norm_neg]
        _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n :=
            mul_le_mul hEZ ih (ContinuousLinearMap.opNorm_nonneg _) (by norm_num)
        _ = (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ']
  have hterm_le : ∀ n : ℕ, ‖iterEZ n v₀‖ ≤ (1 / 2 : ℝ) ^ n * ‖v₀‖ := fun n =>
    (iterEZ n).le_opNorm v₀ |>.trans (mul_le_mul_of_nonneg_right (hiter_norm n) (norm_nonneg v₀))
  have hsum_geom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n * ‖v₀‖) :=
    (summable_geometric_two).mul_right ‖v₀‖
  have hsum_v : Summable (fun n : ℕ => iterEZ n v₀) :=
    Summable.of_norm_bounded (fun n => (1 / 2 : ℝ) ^ n * ‖v₀‖) hsum_geom hterm_le
  let u : Z := ∑' n : ℕ, iterEZ n v₀
  have hs_tendsto : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, iterEZ i v₀) atTop (𝓝 u) :=
    hsum_v.hasSum.tendsto_sum_nat
  have htel : ∀ N : ℕ, (∑ i ∈ Finset.range N, iterEZ i v₀) +
      EZ (∑ i ∈ Finset.range N, iterEZ i v₀) = v₀ - iterEZ N v₀ := by
    intro N
    induction N with
    | zero =>
      change (0 : Z) + EZ 0 = v₀ - ContinuousLinearMap.id ℝ Z v₀
      simp only [map_zero, add_zero, ContinuousLinearMap.id_apply, sub_self]
    | succ N ih =>
      rw [Finset.sum_range_succ, map_add]
      have hstep : EZ (iterEZ N v₀) = -(iterEZ (N + 1) v₀) := by
        change EZ (iterEZ N v₀) = -((-EZ) (iterEZ N v₀))
        simp only [ContinuousLinearMap.neg_apply, neg_neg]
      calc (∑ i ∈ Finset.range N, iterEZ i v₀) + iterEZ N v₀ +
            (EZ (∑ i ∈ Finset.range N, iterEZ i v₀) + EZ (iterEZ N v₀))
          = ((∑ i ∈ Finset.range N, iterEZ i v₀) +
              EZ (∑ i ∈ Finset.range N, iterEZ i v₀)) +
            iterEZ N v₀ + -(iterEZ (N + 1) v₀) := by rw [hstep]; abel
        _ = (v₀ - iterEZ N v₀) + iterEZ N v₀ + -(iterEZ (N + 1) v₀) := by rw [ih]
        _ = v₀ - iterEZ (N + 1) v₀ := by abel
  have hterm_zero : Tendsto (fun N : ℕ => iterEZ N v₀) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hterm_le
      (by simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ‖v₀‖))
  have hEZu : u + EZ u = v₀ :=
    tendsto_nhds_unique
      ((hs_tendsto.add ((EZ.continuous.tendsto u).comp hs_tendsto)).congr htel)
      (by simpa only [sub_zero] using tendsto_const_nhds.sub hterm_zero)
  exact ⟨u,hEZu⟩

/-- Simultaneous solve on the two pieces. A fixed right inverse for each
base operator suffices. Both the change of the diagonal operator and the
off-diagonal error may consume one quarter of its norm budget. -/
theorem solve_pair {X Y W V : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace Y] [CompleteSpace V]
    (A₀ A : X →L[ℝ] Y) (B₀ B : W →L[ℝ] V) (Q : Y →L[ℝ] X) (R : V →L[ℝ] W)
    (hq : ∀ y, A₀ (Q y) = y) (hr : ∀ v, B₀ (R v) = v)
    (E : W →L[ℝ] Y) (F : X →L[ℝ] V)
    (hA : ‖A - A₀‖ * ‖Q‖ ≤ 1/4) (hB : ‖B - B₀‖ * ‖R‖ ≤ 1/4)
    (hE : ‖E‖ * ‖R‖ ≤ 1/4) (hF : ‖F‖ * ‖Q‖ ≤ 1/4)
    (y : Y) (v : V) : ∃ x w, A x + E w = y ∧ B w + F x = v := by
  let q := Q.comp (ContinuousLinearMap.fst ℝ Y V)
  let r := R.comp (ContinuousLinearMap.snd ℝ Y V)
  let H : (Y × V) →L[ℝ] (Y × V) :=
    (((A - A₀).comp q) + E.comp r).prod (((B - B₀).comp r) + F.comp q)
  have hH : ‖H‖ ≤ 1/2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z => ?_
    have hq' : ‖q z‖ ≤ ‖Q‖ * ‖z‖ := (Q.le_opNorm z.1).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
    have hr' : ‖r z‖ ≤ ‖R‖ * ‖z‖ := (R.le_opNorm z.2).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
    have bound {D C : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
        [NormedAddCommGroup C] [NormedSpace ℝ C] (L : D →L[ℝ] C) {a : D} {M : ℝ}
        (ha : ‖a‖ ≤ M * ‖z‖) (hL : ‖L‖ * M ≤ 1/4) : ‖L a‖ ≤ (1/4 : ℝ) * ‖z‖ := by
      refine (L.le_opNorm a).trans ((mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hL (norm_nonneg z)
    change max ‖(A - A₀) (q z) + E (r z)‖ ‖(B - B₀) (r z) + F (q z)‖ ≤ _
    refine max_le ((norm_add_le _ _).trans ?_) ((norm_add_le _ _).trans ?_)
    · linarith [bound (A - A₀) hq' hA, bound E hr' hE]
    · linarith [bound (B - B₀) hr' hB, bound F hq' hF]
  obtain ⟨z,hz⟩ := neumann H hH (y,v)
  refine ⟨Q z.1,R z.2,?_,?_⟩
  · have h := congrArg Prod.fst hz
    change z.1 + (A (Q z.1) - A₀ (Q z.1) + E (R z.2)) = y at h
    rw [hq] at h
    rw [← h]; abel
  · have h := congrArg Prod.snd hz
    change z.2 + (B (R z.2) - B₀ (R z.2) + F (Q z.1)) = v at h
    rw [hr] at h
    rw [← h]; abel

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end

noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

variable {F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)}
  (U : UniformCompactStab t F) (γ : unitInterval → unitInterval) (d : ℝ)

/-- Fixed reference models for a single *broken* piece. Both its linearization and
its commutator with the axial weight are recorded in the same coordinates. -/
structure LocalFrame where
  D : FloerModelledDatum T p q k d
  R : ℕ
  X : unitInterval → FloerStage T p q k d R
  σ : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E)
  A : unitInterval → (D.W →L[ℝ] D.Y)
  K : unitInterval → (D.W →L[ℝ] D.Y)
  B : unitInterval → (Aux U.n →L[ℝ] D.Y)
  path_ref : D.stage.path = (F.stage (γ 0)).path
  map_ref : D.stage.map = (F.stage (γ 0)).map
  path : ∀ s, (X s).path = (F.stage (γ s)).path
  map : ∀ s, (X s).map = (F.stage (γ s)).map
  matrix : ∀ s y, (σ s y).toContinuousLinearMap = standardMatrix F (γ 0) (γ s) y
  carries : ∀ R η, Supported R η → (Carries F γ η ↔ FixedCarries D (pull σ η))
  cont_A : Continuous A
  cont_K : Continuous K
  cont_B : Continuous B
  op : RealizesOp D X σ A
  stab : RealizesStab F U γ D σ B
  comm : ∀ s w ξ η, D.src.rel w ξ → D.tgt.rel (K s w) η →
    AEEqOnPlane (push (σ s) η) (commForm (X s).includeData.1.raw absSmooth ξ)

theorem exists_frame (h : HasView F d γ) : Nonempty (LocalFrame U γ d) := by
  obtain ⟨d',D,σ,hd,hp,hm,hσ,⟨R,X,A,hX,hX',hA,hA'⟩,hstab⟩ := h
  subst d'
  obtain ⟨K,hK,hK'⟩ := exists_comm D X σ A hA hA'
  obtain ⟨B,hB,hB'⟩ := exists_stab F U γ D σ hstab
  exact ⟨⟨D,R,X,σ,A,K,B,hp,hm,hX,hX',hσ,hstab,hA,hK,hB,hA',hB',hK'⟩⟩

variable {U γ d} (V : LocalFrame U γ d)

def LocalFrame.diag (s : unitInterval) : Aux U.n × V.D.W →L[ℝ] V.D.Y :=
  (V.B s).comp (ContinuousLinearMap.fst ℝ _ _) + (V.A s).comp (ContinuousLinearMap.snd ℝ _ _)

def LocalFrame.off (s : unitInterval) : Aux U.n × V.D.W →L[ℝ] V.D.Y :=
  (V.K s).comp (ContinuousLinearMap.snd ℝ _ _)

theorem LocalFrame.center (s₀ : unitInterval) (hs : γ s₀ = γ 0) (hle : d ≤ F.minWeight) :
    ∃ Q, SplitBy (V.diag s₀) Q := by
  haveI := V.D.completeW
  haveI := V.D.completeY
  obtain ⟨hA,h⟩ := center_surj F U γ V.D V.σ V.X V.A V.B s₀
    (hle.trans (F.minWeight_le _)) (by rw [hs]; exact V.path_ref)
    (by rw [hs]; exact V.map_ref) (V.path s₀) (V.map s₀)
    (fun y => by rw [V.matrix,hs]) V.op V.stab
  obtain ⟨Q,hQ⟩ := exists_right_inverse V.D.op V.D.fredholm (V.B s₀).toLinearMap h
  refine ⟨Q,fun y => ?_⟩
  change V.B s₀ (Q y).1 + V.A s₀ (Q y).2 = y
  rw [hA]
  exact hQ y

private theorem cont_comp_fixed {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {A : unitInterval → (Y →L[ℝ] Z)} (hA : Continuous A) (B : X →L[ℝ] Y) :
    Continuous (fun s => (A s).comp B) := by
  have hc : Continuous (fun L : Y →L[ℝ] Z => L.comp B) := by
    refine Metric.continuous_iff.2 fun L ε hε => ?_
    have hb : 0 < ‖B‖ + 1 := by linarith [norm_nonneg B]
    refine ⟨ε / (‖B‖ + 1), div_pos hε hb, fun L' hL' => ?_⟩
    rw [dist_eq_norm, ← ContinuousLinearMap.sub_comp]
    rw [dist_eq_norm] at hL'
    calc ‖(L' - L).comp B‖
        ≤ ‖L' - L‖ * ‖B‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖L' - L‖ * (‖B‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < (ε / (‖B‖ + 1)) * (‖B‖ + 1) := mul_lt_mul_of_pos_right hL' hb
      _ = ε := div_mul_cancel₀ ε hb.ne'
  exact hc.comp hA

theorem LocalFrame.cont_diag : Continuous V.diag :=
  (cont_comp_fixed (X := Aux U.n × V.D.W) V.cont_B (ContinuousLinearMap.fst ℝ (Aux U.n) V.D.W)).add
    (cont_comp_fixed (X := Aux U.n × V.D.W) V.cont_A (ContinuousLinearMap.snd ℝ (Aux U.n) V.D.W))

theorem LocalFrame.cont_off : Continuous V.off :=
  cont_comp_fixed (X := Aux U.n × V.D.W) V.cont_K (ContinuousLinearMap.snd ℝ (Aux U.n) V.D.W)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end

noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

variable {F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)}
  (U : UniformCompactStab t F) (γ : unitInterval → unitInterval) (d : ℝ)

open ImplicitAtlas.Full.EL.FloerGluingAssoc

variable {U γ d} (V : LocalFrame U γ d)

theorem diag_estimate (s₀ : unitInterval) (Q : V.D.Y →L[ℝ] Aux U.n × V.D.W) :
    ∀ᶠ s in 𝓝 s₀, ‖V.diag s - V.diag s₀‖ * ‖Q‖ ≤ 1/4 := by
  have hc : Continuous (fun s => ‖V.diag s - V.diag s₀‖ * ‖Q‖) :=
    (V.cont_diag.sub continuous_const).norm.mul continuous_const
  exact ((hc.tendsto s₀).eventually (gt_mem_nhds (show ‖V.diag s₀ - V.diag s₀‖ * ‖Q‖ < 1/4 by
    rw [sub_self,norm_zero,zero_mul]; norm_num))).mono fun _ h => le_of_lt h

theorem off_estimate {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (M : ℝ) (Q : V.D.Y →L[ℝ] Aux U.n × V.D.W) :
    ∀ᶠ c : ℝ in atTop, ∀ (s : unitInterval) (E : V.D.Y →L[ℝ] Y),
      ‖E‖ ≤ M * Real.exp (-2*d*c) → ‖-(E.comp (V.off s))‖ * ‖Q‖ ≤ 1/4 := by
  obtain ⟨B,hB⟩ := (isCompact_range V.cont_off.norm).bddAbove
  have hd : 0 < d := V.D.stage.small.2.1
  have hlim : Tendsto (fun c : ℝ => M * Real.exp (-2*d*c) * B * ‖Q‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun c : ℝ => (-2*d)*c) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith : -2*d < 0) tendsto_id
    simpa only [mul_zero,zero_mul] using
      (((Real.tendsto_exp_atBot.comp h1).const_mul M).mul_const B).mul_const ‖Q‖
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with c hc
  intro s E hE
  rw [norm_neg]
  refine le_trans (mul_le_mul_of_nonneg_right ((E.opNorm_comp_le _).trans ?_) (norm_nonneg Q)) hc.le
  have hb : ‖V.off s‖ ≤ B := hB (mem_range_self s)
  exact mul_le_mul hE hb (norm_nonneg _) ((norm_nonneg E).trans hE)

variable {r : FloerEnd T} {m' n' : FloerModelledDatum T q r k δ}
  {t' : FloerTransport m' n'}
  {F' : FloerDataFamily m' n' t'.W t'.Y t'.entry t'.exit t'.entry' t'.exit' (fun s => (t'.path s).1)}
  {U' : UniformCompactStab t' F'} (Z : LocalFrame U' γ d)

def IsCross {p' q' : FloerEnd T}
    (D : FloerModelledDatum T p q k d) (D' : FloerModelledDatum T p' q' k d)
    (b : Bool) (c L : ℝ) (E : D.Y →L[ℝ] D'.Y) : Prop :=
  ∀ w η, D.tgt.rel w η →
    D'.tgt.rel (E w) (fun y => deriv (stepUp (L-c-1)) (orient b (y 1)) •
      η (y - !₂[0,orient b (2 * L)]))

def Coupled (c L : ℝ) (s : unitInterval) : Prop :=
  ∃ (E : V.D.Y →L[ℝ] Z.D.Y) (E' : Z.D.Y →L[ℝ] V.D.Y),
    IsCross V.D Z.D true c L E ∧ IsCross Z.D V.D false c L E' ∧
    ∀ y z, ∃ x w, V.diag s x - E' (Z.off s w) = y ∧ Z.diag s w - E (V.off s x) = z

theorem coupled_eventually (hpre : FloerGluingPreglue)
    (s₀ : unitInterval) (hs : γ s₀ = γ 0)
    (hle : d ≤ F.minWeight) (hle' : d ≤ F'.minWeight)
    (hm : V.D.stage.path.matches Z.D.stage.path)
    (R : ℕ) (hR : V.D.R ≤ R) (hR' : Z.D.R ≤ R)
    (hsm : IsSmoothEndConstantAt V.D R) (hsm' : IsSmoothEndConstantAt Z.D R)
    (A : FloerTube q) :
    ∃ c : ℝ, 2 ≤ c ∧ ∀ᶠ s in 𝓝 s₀, ∀ L : ℝ, (R:ℝ) + c + 4 ≤ L → Coupled V Z c L s := by
  obtain ⟨C⟩ := hpre.2 V.D
  obtain ⟨C'⟩ := hpre.2 Z.D
  let P := mkAdaptedPiece V.D C R hR hsm (V.D.src.choice.tube true) A
  let P' := mkAdaptedPiece Z.D C' R hR' hsm' A (Z.D.src.choice.tube false)
  have hJ (u v : ℝ) (hu : (R:ℝ) < -u) (hv : (R:ℝ) < v) :
      Z.D.stage.path.J v = V.D.stage.path.J u := by
    have h₁ : (V.D.R:ℝ) ≤ R := by exact_mod_cast hR
    have h₂ : (Z.D.R:ℝ) ≤ R := by exact_mod_cast hR'
    exact ((Z.D.stage.right v (by linarith)).2.trans
      (show Z.D.stage.path.plus = V.D.stage.path.minus from Eq.symm hm)).trans
      (V.D.stage.left u (by linarith)).2.symm
  have ht : HEq (P.c.tube false) (P'.c.tube true) :=
    HEq.trans (heq_of_eq P.tube_false) (heq_of_eq P'.tube_true.symm)
  obtain ⟨M,_,hM⟩ := crossD P P' hsm hsm' true rfl ht hJ
  obtain ⟨M',_,hM'⟩ := crossD P' P hsm' hsm false rfl ht.symm
    (fun u v hu hv => (hJ v u hv hu).symm)
  obtain ⟨Q,hQ⟩ := V.center s₀ hs hle
  obtain ⟨Q',hQ'⟩ := Z.center s₀ hs hle'
  obtain ⟨c,hc,hc₁,hc₂⟩ := ((eventually_ge_atTop (2:ℝ)).and
    ((off_estimate V (Y := Z.D.Y) M Q).and (off_estimate Z (Y := V.D.Y) M' Q'))).exists
  refine ⟨c,hc,?_⟩
  filter_upwards [diag_estimate V s₀ Q,diag_estimate Z s₀ Q'] with s hd hd'
  intro L hL
  obtain ⟨E,hE,hE'⟩ := hM c L hc hL
  obtain ⟨G,hG,hG'⟩ := hM' c L hc hL
  haveI := V.D.completeY
  haveI := Z.D.completeY
  refine ⟨E,G,hE',hG',fun y z => ?_⟩
  simpa only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, sub_eq_add_neg] using
    solve_pair (V.diag s₀) (V.diag s) (Z.diag s₀) (Z.diag s) Q Q' hQ hQ'
      (-(G.comp (Z.off s))) (-(E.comp (V.off s))) hd hd' (hc₂ s G hG) (hc₁ s E hE) y z

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end
