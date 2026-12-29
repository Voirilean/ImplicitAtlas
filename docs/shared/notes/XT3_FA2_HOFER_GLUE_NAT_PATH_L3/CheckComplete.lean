import ImplicitAtlas.Specs.Full.EL.FloerGluingPathDeformFamilySplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom.LocalStab
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.Stab.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage.EllipticBootstrap
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.ExpOp
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.WeightLower.TrigMul
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.ShiftComm
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy.LocalTransport
import ImplicitAtlas.Specs.Full.EL.FredholmLine
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.PieceOps
import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerDerivative.Basic

/-! Pardon (C.13.21). Realize the two translated compact stabilizations in the
glued target model, without imposing extra compatibility on its trivialization. -/
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3

open MeasureTheory Set Filter Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped Manifold ContDiff Topology

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m m' : FloerModelledDatum T p q k δ}
  {t : FloerTransport m m'}
  {F : FloerDataFamily m m' t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)}

def datum (t : FloerTransport m m')
    (F : FloerDataFamily m m' t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))
    (s : unitInterval) : FloerModelledDatum T p q k (F.weight s) where
  R := F.R
  stage := F.stage s
  W := F.Ws s
  Y := F.Ys s
  completeW := (UniformEquiv.mk (F.Φ s).toEquiv
    (F.Φ s).toContinuousLinearMap.uniformContinuous
    (F.Φ s).symm.toContinuousLinearMap.uniformContinuous).completeSpace_iff.mp t.completeW
  completeY := (UniformEquiv.mk (F.Ψ s).toEquiv
    (F.Ψ s).toContinuousLinearMap.uniformContinuous
    (F.Ψ s).symm.toContinuousLinearMap.uniformContinuous).completeSpace_iff.mp t.completeY
  op := F.op s
  src := F.src s
  tgt := F.tgt s
  models := F.models s
  fredholm := by
    have he : F.op s = conjugated (t.path s).val (F.Φ s) (F.Ψ s) := by
      ext w
      rw [F.path_eq s]
      simp [conjugated_apply]
    rw [he]
    exact (conjOfEquiv (t.path s).val (F.Φ s) (F.Ψ s) (t.path s).property).fredholm

theorem supported_rep (U : UniformCompactStab t F) (s : unitInterval) (a : Aux U.n) :
    ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E), (F.tgt s).rel (F.Ψ s (U.L a)) η ∧
      ∀ y : PlaneCoord, U.R_supp ≤ |y 1| → η y = 0 := by
  classical
  let M := F.tgt 0
  have hsum : ∀ I : Finset (Fin U.n),
      M.rel (∑ i ∈ I, a i • F.Ψ 0 (U.L (Pi.single i 1)))
        (∑ i ∈ I, a i • U.ηBasis i) := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      obtain ⟨η, hη⟩ := M.isRealization.exists_rep 0
      simpa using M.isRealization.rel_smul 0 0 η hη
    | @insert i I hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact M.isRealization.rel_add _ _ _ _
        (M.isRealization.rel_smul (a i) _ _ (U.hηBasis_rel i)) ih
  have ha : ∑ i : Fin U.n, a i • (Pi.single i (1 : ℝ) : Aux U.n) = a := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h := hsum Finset.univ
  simp_rw [← _root_.map_smul, ← map_sum, ha] at h
  refine ⟨_, F.tgt_rep s _ _ h, fun y hy => ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply, U.hηBasis_supp _ y hy, smul_zero,
    Finset.sum_const_zero, ContinuousLinearMap.comp_zero]

/-- A shifted compact form can be realized even if the equality of weights is
only propositional (the three families have separately indexed stages). -/
private theorem shifted {p' q' : FloerEnd T} {δ' : ℝ} {R' : ℕ}
    (m : FloerModelledDatum T p q k δ) (b : FloerStage T p' q' k δ' R')
    (c : FloerNormChoice b.includeData.1.raw) (hw : δ = δ')
    (v : PlaneCoord) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
    (hη : η ∈ m.tgt.choice.targetCarrier) (R : ℝ) (hs : ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0)
    (O : Set PlaneCoord) (ho : IsOpen O)
    (hc : ∀ y : PlaneCoord, |(y + v) 1| ≤ R → y ∈ O)
    (hj : ∀ y ∈ O, b.path.J (y 1) = m.stage.path.J (y 1 + v 1))
    (hu : ∀ y ∈ O, b.includeData.1.raw.liftMap y = m.stage.includeData.1.raw.liftMap (y + v)) :
    (fun y : PlaneCoord => η (y + v)) ∈ c.targetCarrier := by
  subst δ'
  refine Associativity.TripleGeom.shifted_mem_targetCarrier_stage m b c v η hη R hs
    O {y | R < |(y + v) 1|} ho ?_ ?_ (fun y hy => hs _ (le_of_lt hy)) hj hu
  · exact isOpen_lt continuous_const (by fun_prop)
  · intro y
    exact (lt_or_ge R |(y + v) 1|).imp id (hc y)

variable {m₁ m₁' : FloerModelledDatum T p q k δ}
  {m₂ m₂' : FloerModelledDatum T q r k δ}
  (g : FloerPathDeformGeom m₁ m₁' m₂ m₂')
  (U₁ : UniformCompactStab g.t₁ g.F₁)
  (U₂ : UniformCompactStab g.t₂ g.F₂)
  (L : ℝ) {d₀ : FloerGluingDiagram m₁ m₂} {d₁ : FloerGluingDiagram m₁' m₂'}
  {t₃ : FloerTransport d₀.glued d₁.glued}
  (F₃ : FloerDataFamily d₀.glued d₁.glued t₃.W t₃.Y t₃.entry t₃.exit t₃.entry' t₃.exit'
    (fun s => (t₃.path s).1))

def cutSum (L : ℝ) (η₁ η₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) :=
  fun y : PlaneCoord => floerCut (y 1) • η₁ (y - !₂[0, L]) +
    floerCut (-(y 1)) • η₂ (y + !₂[0, L])

def Represents (s : unitInterval) (B : Aux (U₁.n + U₂.n) →L[ℝ] t₃.Y) : Prop :=
  ∀ (a₁ : Aux U₁.n) (a₂ : Aux U₂.n)
      (η₁ η₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
    (g.F₁.tgt s).rel (g.F₁.Ψ s (U₁.L a₁)) η₁ →
    (g.F₂.tgt s).rel (g.F₂.Ψ s (U₂.L a₂)) η₂ →
    (F₃.tgt s).rel (F₃.Ψ s (B (Fin.append a₁ a₂))) (cutSum (T := T) L η₁ η₂)

private theorem cutSum_realized (s : unitInterval)
    (hL₁ : U₁.R_supp + 3 ≤ L) (hL₂ : U₂.R_supp + 3 ≤ L)
    (hp : d₀.IsPregluing g.A L) (hw : F₃.weight s = g.F₁.weight s)
    (hm : (F₃.stage s).map = d₀.glued.stage.map)
    (hj₁ : ∀ x : ℝ, 0 ≤ x → (F₃.stage s).path.J x = (g.F₁.stage s).path.J (x - L))
    (hj₂ : ∀ x : ℝ, x ≤ 0 → (F₃.stage s).path.J x = (g.F₂.stage s).path.J (x + L))
    (a₁ : Aux U₁.n) (a₂ : Aux U₂.n) :
    ∃ v : t₃.Y, ∀ (η₁ η₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
      (g.F₁.tgt s).rel (g.F₁.Ψ s (U₁.L a₁)) η₁ →
      (g.F₂.tgt s).rel (g.F₂.Ψ s (U₂.L a₂)) η₂ →
      (F₃.tgt s).rel (F₃.Ψ s v) (cutSum (T := T) L η₁ η₂) := by
  rcases hp with ⟨_, _, _, _, _, hu₁, hu₂, _⟩
  obtain ⟨η₁, h₁, hs₁⟩ := supported_rep U₁ s a₁
  obtain ⟨η₂, h₂, hs₂⟩ := supported_rep U₂ s a₂
  let v : PlaneCoord := !₂[0, L]
  have h1 : ∀ y : PlaneCoord, (y + -v) 1 = y 1 - L := by
    intro y; change y 1 + -v 1 = y 1 - L; simp [v, sub_eq_add_neg]
  have h2 : ∀ y : PlaneCoord, (y + v) 1 = y 1 + L := by
    intro y; change y 1 + v 1 = y 1 + L; simp [v]
  have hc : Continuous (fun y : PlaneCoord => y 1) := by fun_prop
  have hc₁ := shifted (datum g.t₁ g.F₁ s) (F₃.stage s) (F₃.tgt s).choice hw.symm
    (-v) η₁ ((g.F₁.tgt s).isRealization.rep_mem _ _ h₁) _ hs₁
    {y | 1 < y 1} (isOpen_lt continuous_const hc)
    (by intro y hy; rw [h1] at hy; change 1 < y 1; linarith [(abs_le.mp hy).1])
    (by
      intro y hy
      change 1 < y 1 at hy
      have hv : (-v) 1 = -L := by change -v 1 = -L; simp [v]
      rw [hv, ← sub_eq_add_neg]
      exact hj₁ (y 1) (by linarith))
    (by
      intro y hy
      change 1 < y 1 at hy
      change (F₃.stage s).map.u ((y 0 : FloerTime), y 1) =
        (g.F₁.stage s).map.u (((y + -v) 0 : FloerTime), (y + -v) 1)
      have h0 : (y + -v) 0 = y 0 := by change y 0 + -v 0 = y 0; simp [v]
      rw [hm, g.map₁_const, h0, h1]
      exact hu₁ _ _ hy.le)
  have hc₂ := shifted (datum g.t₂ g.F₂ s) (F₃.stage s) (F₃.tgt s).choice
    (hw.trans (g.weight_eq s)).symm v η₂ ((g.F₂.tgt s).isRealization.rep_mem _ _ h₂) _ hs₂
    {y | y 1 < -1} (isOpen_lt hc continuous_const)
    (by intro y hy; rw [h2] at hy; change y 1 < -1; linarith [(abs_le.mp hy).2])
    (by
      intro y hy
      change y 1 < -1 at hy
      have hv : v 1 = L := by simp [v]
      rw [hv]
      exact hj₂ (y 1) (by linarith))
    (by
      intro y hy
      change y 1 < -1 at hy
      change (F₃.stage s).map.u ((y 0 : FloerTime), y 1) =
        (g.F₂.stage s).map.u (((y + v) 0 : FloerTime), (y + v) 1)
      have h0 : (y + v) 0 = y 0 := by change y 0 + v 0 = y 0; simp [v]
      rw [hm, g.map₂_const, h0, h2]
      exact hu₂ _ _ hy.le)
  obtain ⟨x₁, hx₁⟩ := (F₃.tgt s).isRealization.surj _ hc₁
  obtain ⟨x₂, hx₂⟩ := (F₃.tgt s).isRealization.surj _ hc₂
  refine ⟨(F₃.Ψ s).symm (x₁ + x₂), fun η₁' η₂' h₁' h₂' => ?_⟩
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply targetModel_rel_of_ae _ ((F₃.tgt s).isRealization.rel_add _ _ _ _ hx₁ hx₂)
  filter_upwards [Seminorm.ae_shift (-v) (targetModel_rel_ae_eq _ h₁ h₁'),
    Seminorm.ae_shift v (targetModel_rel_ae_eq _ h₂ h₂')] with y e₁ e₂
  change (η₁ (y + -v) : PlaneCoord →L[ℝ] T.E) + (η₂ (y + v) : PlaneCoord →L[ℝ] T.E) =
    floerCut (y 1) • (η₁' (y - v) : PlaneCoord →L[ℝ] T.E) +
    floerCut (-(y 1)) • (η₂' (y + v) : PlaneCoord →L[ℝ] T.E)
  rw [sub_eq_add_neg, ← e₁, ← e₂]
  congr 1
  · rcases le_or_gt 2 (y 1) with h | h
    · rw [show floerCut (y 1) = 1 from Real.smoothTransition.one_of_one_le (by linarith), one_smul]
    · rw [hs₁ _ (by rw [h1]; linarith [neg_le_abs (y 1 - L)]), smul_zero]
  · rcases le_or_gt 2 (-(y 1)) with h | h
    · rw [show floerCut (-(y 1)) = 1 from Real.smoothTransition.one_of_one_le (by linarith), one_smul]
    · rw [hs₂ _ (by rw [h2]; linarith [le_abs_self (y 1 + L)]), smul_zero]

private theorem separated (X : Type) [NormedAddCommGroup X] : T2Space X :=
  ⟨fun x y h => by
    have hpos := dist_pos.mpr h
    refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
      Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self (half_pos hpos),
      Metric.mem_ball_self (half_pos hpos), Set.disjoint_left.mpr fun z hx hy => ?_⟩
    have := dist_triangle x z y
    rw [dist_comm x z] at this
    linarith [Metric.mem_ball.mp hx, Metric.mem_ball.mp hy]⟩

private theorem graph {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (R : X → Y → Prop) (ex : ∀ x, ∃ y, R x y) (inj : ∀ x y z, R x y → R x z → y = z)
    (add : ∀ x y z w, R x z → R y w → R (x + y) (z + w))
    (smul : ∀ c : ℝ, ∀ x y, R x y → R (c • x) (c • y)) :
    ∃! B : X →L[ℝ] Y, ∀ a, R a (B a) := by
  letI := separated X
  choose f hf using ex
  let M : X →ₗ[ℝ] Y := {
    toFun := f
    map_add' := fun x y => inj _ _ _ (hf _) (add _ _ _ _ (hf x) (hf y))
    map_smul' := fun c x => inj _ _ _ (hf _) (smul c _ _ (hf x)) }
  exact ⟨M.toContinuousLinearMap, hf, fun N hN =>
    ContinuousLinearMap.ext fun x => inj _ _ _ (hN x) (hf x)⟩

theorem exists_unique_rep (s : unitInterval)
    (hL₁ : U₁.R_supp + 3 ≤ L) (hL₂ : U₂.R_supp + 3 ≤ L)
    (hp : d₀.IsPregluing g.A L) (hw : F₃.weight s = g.F₁.weight s)
    (hm : (F₃.stage s).map = d₀.glued.stage.map)
    (hj₁ : ∀ x : ℝ, 0 ≤ x → (F₃.stage s).path.J x = (g.F₁.stage s).path.J (x - L))
    (hj₂ : ∀ x : ℝ, x ≤ 0 → (F₃.stage s).path.J x = (g.F₂.stage s).path.J (x + L)) :
    ∃! B, Represents g U₁ U₂ L F₃ s B := by
  let R := fun (a : Aux U₁.n × Aux U₂.n) (v : t₃.Y) =>
    ∀ (α β : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
      (g.F₁.tgt s).rel (g.F₁.Ψ s (U₁.L a.1)) α →
      (g.F₂.tgt s).rel (g.F₂.Ψ s (U₂.L a.2)) β →
      (F₃.tgt s).rel (F₃.Ψ s v) (cutSum (T := T) L α β)
  have hinj : ∀ a v w, R a v → R a w → v = w := by
    intro a v w hv hw'
    obtain ⟨α, ha⟩ := (g.F₁.tgt s).isRealization.exists_rep (g.F₁.Ψ s (U₁.L a.1))
    obtain ⟨β, hb⟩ := (g.F₂.tgt s).isRealization.exists_rep (g.F₂.Ψ s (U₂.L a.2))
    exact (F₃.Ψ s).injective ((F₃.tgt s).rel_injective (hv α β ha hb) (hw' α β ha hb))
  have hadd : ∀ a b v w, R a v → R b w → R (a + b) (v + w) := by
    intro a b v w hv hw' α β ha hb
    obtain ⟨γ, hc⟩ := (g.F₁.tgt s).isRealization.exists_rep (g.F₁.Ψ s (U₁.L a.1))
    obtain ⟨ζ, hd⟩ := (g.F₂.tgt s).isRealization.exists_rep (g.F₂.Ψ s (U₂.L a.2))
    obtain ⟨γ', hc'⟩ := (g.F₁.tgt s).isRealization.exists_rep (g.F₁.Ψ s (U₁.L b.1))
    obtain ⟨ζ', hd'⟩ := (g.F₂.tgt s).isRealization.exists_rep (g.F₂.Ψ s (U₂.L b.2))
    change (g.F₁.tgt s).rel (g.F₁.Ψ s (U₁.L (a.1 + b.1))) α at ha
    change (g.F₂.tgt s).rel (g.F₂.Ψ s (U₂.L (a.2 + b.2))) β at hb
    simp only [map_add] at ha hb
    rw [map_add]
    apply targetModel_rel_of_ae _ ((F₃.tgt s).isRealization.rel_add _ _ _ _ (hv _ _ hc hd) (hw' _ _ hc' hd'))
    have e := targetModel_rel_ae_eq _ ((g.F₁.tgt s).isRealization.rel_add _ _ _ _ hc hc') ha
    have f := targetModel_rel_ae_eq _ ((g.F₂.tgt s).isRealization.rel_add _ _ _ _ hd hd') hb
    filter_upwards [Seminorm.ae_shift (-(!₂[0, L] : PlaneCoord)) e,
      Seminorm.ae_shift (!₂[0, L] : PlaneCoord) f] with y ey fy
    simp only [Pi.add_apply, cutSum, sub_eq_add_neg, ← ey, ← fy, smul_add]
    abel
  have hsmul : ∀ c : ℝ, ∀ a v, R a v → R (c • a) (c • v) := by
    intro c a v hv α β ha hb
    obtain ⟨γ, hc⟩ := (g.F₁.tgt s).isRealization.exists_rep (g.F₁.Ψ s (U₁.L a.1))
    obtain ⟨ζ, hd⟩ := (g.F₂.tgt s).isRealization.exists_rep (g.F₂.Ψ s (U₂.L a.2))
    change (g.F₁.tgt s).rel (g.F₁.Ψ s (U₁.L (c • a.1))) α at ha
    change (g.F₂.tgt s).rel (g.F₂.Ψ s (U₂.L (c • a.2))) β at hb
    simp only [_root_.map_smul] at ha hb
    rw [_root_.map_smul]
    apply targetModel_rel_of_ae _ ((F₃.tgt s).isRealization.rel_smul c _ _ (hv _ _ hc hd))
    have e := targetModel_rel_ae_eq _ ((g.F₁.tgt s).isRealization.rel_smul c _ _ hc) ha
    have f := targetModel_rel_ae_eq _ ((g.F₂.tgt s).isRealization.rel_smul c _ _ hd) hb
    filter_upwards [Seminorm.ae_shift (-(!₂[0, L] : PlaneCoord)) e,
      Seminorm.ae_shift (!₂[0, L] : PlaneCoord) f] with y ey fy
    simp only [Pi.smul_apply, cutSum, sub_eq_add_neg, ← ey, ← fy, smul_add]
    exact congrArg₂ (· + ·) (smul_comm _ _ _) (smul_comm _ _ _)
  obtain ⟨B, hB, _⟩ := graph R (fun a =>
    cutSum_realized g U₁ U₂ L F₃ s hL₁ hL₂ hp hw hm hj₁ hj₂ a.1 a.2) hinj hadd hsmul
  let E := Linear.Stab.auxAddEquiv U₁.n U₂.n
  letI := separated (Aux (U₁.n + U₂.n))
  let M := (B.toLinearMap.comp E.symm.toLinearMap).toContinuousLinearMap
  have he : ∀ a b, E (a, b) = Fin.append a b := by
    intro a b
    ext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [E, Linear.Stab.auxAddEquiv]
  have hM : ∀ a b, M (Fin.append a b) = B (a, b) := by
    intro a b
    rw [← he]
    exact congrArg B (E.symm_apply_apply (a,b))
  refine ⟨M, ?_, ?_⟩
  · intro a b α β ha hb
    rw [hM]
    exact hB (a,b) α β ha hb
  · intro N hN
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨⟨a, b⟩, rfl⟩ := E.surjective z
    rw [he, hM]
    exact hinj (a,b) _ _ (hN a b) (hB (a,b))

theorem cast_append {n₁ n₂ m₁ m₂ : ℕ} (h₁ : n₁ = m₁) (h₂ : n₂ = m₂)
    (a : Aux n₁) (b : Aux n₂) :
    auxCast (congrArg₂ (· + ·) h₁ h₂) (Fin.append a b) =
      Fin.append (auxCast h₁ a) (auxCast h₂ b) := by
  subst m₁ m₂
  rfl

private theorem apply_cast {Y : Type} [AddCommGroup Y] [Module ℝ Y] {n m : ℕ}
    (h : n = m) {f : Aux n →ₗ[ℝ] Y} {f' : Aux m →ₗ[ℝ] Y}
    (hf : HEq f f') (a : Aux n) : f a = f' (auxCast h a) := by
  subst m; cases eq_of_heq hf; rfl

private theorem cast_trans {n m l : ℕ} (h : n = m) (h' : m = l) (a : Aux n) :
    auxCast h' (auxCast h a) = auxCast (h.trans h') a := by
  subst m l; rfl

theorem match_of_rep {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {d : FloerGluingDiagram m₁ m₂}
    (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    {n₁ n₂ : ℕ} (h₁ : C₁.n = n₁) (h₂ : C₂.n = n₂)
    (S : FloerStabilization d)
    (hS : S.Matches C₁ C₂ (stdAuxInnerProduct (C₁.n + C₂.n)))
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : Aux (n₁ + n₂) →L[ℝ] Y) (E : d.glued.Y ≃L[ℝ] Y)
    (hs : d.shift = !₂[0, -L])
    (h : ∀ (a : Aux C₁.n) (b : Aux C₂.n) η₁ η₂,
      m₁.tgt.rel (C₁.L a) η₁ → m₂.tgt.rel (C₂.L b) η₂ →
      ∀ z, d.glued.tgt.rel z (cutSum (T := T) L η₁ η₂) →
        B (Fin.append (auxCast h₁ a) (auxCast h₂ b)) = E z)
    (a : Aux (S.n₁ + S.n₂)) :
    B (auxCast (congrArg₂ (· + ·) (hS.1.trans h₁) (hS.2.1.trans h₂)) a) = E (S.L₃ a) := by
  obtain ⟨⟨u, v⟩, rfl⟩ := S.e.surjective a
  have he : S.e (u, v) = Fin.append u v := by
    ext i
    change S.e.toLinearMap (u, v) i = _
    rw [S.e_apply]
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  obtain ⟨η₁, hη₁⟩ := m₁.tgt.isRealization.exists_rep (S.L₁ u)
  obtain ⟨η₂, hη₂⟩ := m₂.tgt.isRealization.exists_rep (S.L₂ v)
  obtain ⟨η, hη, hae⟩ := S.Λ_glued u v η₁ η₂ hη₁ hη₂
  have heq : d.shift = -(!₂[0, L] : PlaneCoord) := by
    rw [hs]; ext i; fin_cases i <;> simp
  have hz : d.glued.tgt.rel (S.L₃ (S.e (u, v))) (cutSum (T := T) L η₁ η₂) := by
    apply targetModel_rel_of_ae _ hη
    simpa only [heq, sub_neg_eq_add, cutSum, sub_eq_add_neg, neg_neg] using hae
  rw [apply_cast hS.1 hS.2.2.1 u] at hη₁
  rw [apply_cast hS.2.1 hS.2.2.2.1 v] at hη₂
  have hh := h _ _ _ _ hη₁ hη₂ _ hz
  rw [cast_trans, cast_trans] at hh
  conv_lhs => rw [he, cast_append (hS.1.trans h₁) (hS.2.1.trans h₂)]
  exact hh

theorem assemble
    (hp₀ : d₀.IsPregluing g.A L) (hp₁ : d₁.IsPregluing g.A L)
    (B : unitInterval → (Aux (U₁.n + U₂.n) →L[ℝ] t₃.Y))
    (hB : ∀ s : unitInterval, Represents g U₁ U₂ L F₃ s (B s))
    (hc : Continuous B)
    (hs : ∀ s : unitInterval, Function.Surjective (stabilizedValue (t₃.path s).1 (B s).toLinearMap)) :
    Nonempty (FloerPathDeformL3Data g U₁ U₂ L d₀ d₁ t₃ F₃) := by
  refine ⟨⟨B, hc, hs, hB, ?_, ?_⟩⟩
  · intro S hS
    apply match_of_rep L U₁.C₀ U₂.C₀ U₁.hn₀ U₂.hn₀ S hS (B 0) t₃.exit hp₀.1
    intro a b α β ha hb z hz
    apply (F₃.Ψ 0).injective
    refine (F₃.tgt 0).rel_injective ?_ (F₃.exit_rep z _ hz)
    apply hB
    · rw [U₁.hL₀]
      exact g.F₁.exit_rep _ _ ha
    · rw [U₂.hL₀]
      exact g.F₂.exit_rep _ _ hb
  · intro S hS
    apply match_of_rep L U₁.C₁ U₂.C₁ U₁.hn₁ U₂.hn₁ S hS (B 1) t₃.exit' hp₁.1
    intro a b α β ha hb z hz
    apply (F₃.Ψ 1).injective
    refine (F₃.tgt 1).rel_injective ?_ (F₃.exit_rep' z _ hz)
    apply hB
    · rw [U₁.hL₁]
      exact g.F₁.exit_rep' _ _ ha
    · rw [U₂.hL₁]
      exact g.F₂.exit_rep' _ _ hb

/-- The geometric threshold and the two support radii suffice for the
representative condition. No operator-norm bound enters this threshold. -/
theorem realize_all (hL₁ : U₁.R_supp + 3 ≤ L) (hL₂ : U₂.R_supp + 3 ≤ L)
    (hp : d₀.IsPregluing g.A L)
    (hw : ∀ s, F₃.weight s = g.F₁.weight s)
    (hm : ∀ s, (F₃.stage s).map = d₀.glued.stage.map)
    (hj₁ : ∀ s, ∀ x : ℝ, 0 ≤ x → (F₃.stage s).path.J x = (g.F₁.stage s).path.J (x - L))
    (hj₂ : ∀ s, ∀ x : ℝ, x ≤ 0 → (F₃.stage s).path.J x = (g.F₂.stage s).path.J (x + L)) :
    ∃! B : unitInterval → (Aux (U₁.n + U₂.n) →L[ℝ] t₃.Y),
      ∀ s, Represents g U₁ U₂ L F₃ s (B s) := by
  have hx := fun s => exists_unique_rep g U₁ U₂ L F₃ s hL₁ hL₂ hp (hw s) (hm s) (hj₁ s) (hj₂ s)
  choose B hB using fun s => (hx s).exists
  exact ⟨B, hB, fun B' hB' => funext fun s => (hx s).unique (hB' s) (hB s)⟩

theorem trivial_target [Subsingleton T.E] :
    ∃ (L_stab : ℝ) (hL_stab : g.L_geom ≤ L_stab),
      ∀ (L : ℝ) (hL : L_stab ≤ L),
        match g.gluedData L (le_trans hL_stab hL) with
        | ⟨d₀, d₁, t₃, F₃, _⟩ => Nonempty (FloerPathDeformL3Data g U₁ U₂ L d₀ d₁ t₃ F₃) := by
  refine ⟨max g.L_geom (max (U₁.R_supp + 3) (U₂.R_supp + 3)), le_max_left _ _, ?_⟩
  intro L hL
  obtain ⟨hL₁, hL₂⟩ := max_le_iff.mp (max_le_iff.mp hL).2
  split
  next d₀ d₁ t₃ F₃ h _ =>
    obtain ⟨hp₀, _, hp₁, _, hw, hm, hj₁, hj₂⟩ := h
    obtain ⟨B, hB, _⟩ := realize_all g U₁ U₂ L F₃ hL₁ hL₂ hp₀ hw hm
      (fun s x hx => (hj₁ s x hx).2) (fun s x hx => (hj₂ s x hx).2)
    haveI : Subsingleton t₃.Y := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨ξ, hx⟩ := (F₃.tgt 0).isRealization.exists_rep (F₃.Ψ 0 x)
      obtain ⟨η, hy⟩ := (F₃.tgt 0).isRealization.exists_rep (F₃.Ψ 0 y)
      have eq : ξ = η := funext fun y => ContinuousLinearMap.ext fun v => Subsingleton.elim (α := T.E) _ _
      rw [← eq] at hy
      exact (F₃.Ψ 0).injective ((F₃.tgt 0).rel_injective hx hy)
    have he : B = fun _ => 0 := by
      funext s
      exact ContinuousLinearMap.ext fun a => Subsingleton.elim _ _
    exact assemble g U₁ U₂ L F₃ hp₀ hp₁ B hB (he.symm ▸ continuous_const)
      (fun _ _ => ⟨0, Subsingleton.elim _ _⟩)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end

/-! On a fixed support band the comparison maps between two trivializations
of the same geometric family act continuously, also on moving vectors. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Mult (entries)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped Manifold

section Band
variable {x : FloerOperatorDatum} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  (m : FloerTargetModel x Y)

def band (R : ℝ) : Submodule ℝ Y where
  carrier := {a | ∃ η : FloerForms x.raw, m.rel a η ∧ ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0}
  zero_mem' := by
    obtain ⟨η,hη⟩ := m.isRealization.exists_rep 0
    exact ⟨0, by simpa using m.isRealization.rel_smul 0 _ _ hη, fun _ _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨α,ha,hα⟩ ⟨β,hb,hβ⟩
    refine ⟨α + β, m.isRealization.rel_add _ _ _ _ ha hb, fun y hy => ?_⟩
    rw [Pi.add_apply, hα y hy, hβ y hy, add_zero]
  smul_mem' := by
    rintro c _ ⟨α,ha,hα⟩
    refine ⟨c • α, m.isRealization.rel_smul c _ _ ha, fun y hy => ?_⟩
    rw [Pi.smul_apply, hα y hy, smul_zero]

theorem ae_tendsto_fast {w : ℕ → Y} {a : Y} {η : ℕ → FloerForms x.raw} {α : FloerForms x.raw}
    (hw : ∀ j, m.rel (w j) (η j)) (ha : m.rel a α)
    (h : ∀ j, ‖w j - a‖ ≤ (1/2 : ℝ)^j) (d : Fin 2) :
    ∀ᵐ y : PlaneCoord, Tendsto (fun j => η j y (planeDir d)) atTop (𝓝 (α y (planeDir d))) := by
  have hsub j := FloerOperatorBound.target_sub m (hw j) ha
  have ht := (Seminorm.alongSeminorm x m.choice (x.raw.k - 1)).2.2.2
    (fun j y => (η j - α) y (planeDir d))
    (fun j => (mem_targetCarrier_iff.1 (m.isRealization.rep_mem _ _ (hsub j))).2.2 d)
    (fun j => (targetNorm_component m.choice (η j - α) d).trans
      ((m.isRealization.norm_rep _ _ (hsub j)).symm.le.trans (h j)))
  filter_upwards [ht] with y hy
  simpa only [Pi.sub_apply, ContinuousLinearMap.sub_apply, sub_add_cancel, zero_add] using
    hy.add (tendsto_const_nhds (x := α y (planeDir d)))

theorem band_closed (R : ℝ) : IsClosed (band m R : Set Y) := by
  haveI : T2Space x.raw.target.E := t2Space_of_normed
  rw [← closure_subset_iff_isClosed]
  intro a ha
  obtain ⟨α,hα⟩ := m.isRealization.exists_rep a
  choose u hu h using fun n : ℕ => Metric.mem_closure_iff.1 ha ((1/2 : ℝ)^n) (by positivity)
  choose η hη hs using fun i => (show ∃ β, m.rel (u i) β ∧
    ∀ y : PlaneCoord, R ≤ |y 1| → β y = 0 from hu i)
  have hlim := ae_tendsto_fast m hη hα (fun n => by
    rw [← dist_eq_norm, dist_comm]; exact (h n).le)
  let ζ : FloerForms x.raw := fun y => if R ≤ |y 1| then 0 else α y
  have hz : AEEqOnPlane α ζ := by
    filter_upwards [hlim 0, hlim 1] with y h0 h1
    by_cases hy : R ≤ |y 1|
    · simp only [ζ, if_pos hy]
      have he : ∀ d : Fin 2, α y (planeDir d) = 0 := by
        intro d
        have hv : Tendsto (fun j => η j y (planeDir d)) atTop (𝓝 (α y (planeDir d))) := by
          fin_cases d
          · exact h0
          · exact h1
        have hzero : ∀ j, η j y (planeDir d) = 0 := fun j => by rw [hs _ y hy]; rfl
        exact tendsto_nhds_unique hv (tendsto_const_nhds.congr (fun j => (hzero j).symm))
      apply ContinuousLinearMap.ext
      intro v
      have hv : v = v 0 • planeDir 0 + v 1 • planeDir 1 := by
        ext i; fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]
      rw [hv, map_add, _root_.map_smul, _root_.map_smul, he, he, smul_zero, smul_zero, add_zero]
      rfl
    · simp only [ζ, if_neg hy]
  exact ⟨ζ, targetModel_rel_of_ae m hα hz, fun y hy => if_pos hy⟩

end Band

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m₁ m₂ : FloerModelledDatum T p q k δ}
  {t₁ t₂ : FloerTransport m₁ m₂}
  {F₁ : FloerDataFamily m₁ m₂ t₁.W t₁.Y t₁.entry t₁.exit t₁.entry' t₁.exit'
    (fun s => (t₁.path s).1)}
  {F₂ : FloerDataFamily m₁ m₂ t₂.W t₂.Y t₂.entry t₂.exit t₂.entry' t₂.exit'
    (fun s => (t₂.path s).1)}

private lemma sameStage_b_patch_cont
    (C : SameStageComparison t₁ t₂ F₁ F₂)
    (hmap : ∀ s : unitInterval, (F₁.stage s).map = (F₂.stage s).map)
    (s₀ : Interval) (P : FloerPatch (F₁.stage s₀).includeData.1.raw) (s : Interval) :
    ContinuousOn (fun y => entries P.dim P.dim
      (patchFibreMatrix P (fun z => (C.bAt s₀ s z : T.E →L[ℝ] T.E)) y)) P.region := by
  let baseT : T.M := P.base
  have hcb := C.continuousOn_bAt hmap s₀ baseT
  have hmap_s : MapsTo (fun y : PlaneCoord => (s, y)) P.region
      {z : unitInterval × PlaneCoord |
        floerPoint (F₁.stage s₀).map z.2 ∈ (extChartAt T.I baseT).source} := fun y hy =>
    P.inPatch (subset_closure hy)
  have hcomp1 : ContinuousOn (fun y : PlaneCoord =>
      floerFibreCoord baseT baseT (floerPoint (F₁.stage s₀).map y)
        (floerPoint (F₁.stage s₀).map y) (C.bAt s₀ s y : T.E →L[ℝ] T.E)) P.region :=
    hcb.comp (continuous_const.prod_mk continuous_id).continuousOn hmap_s
  have hlin : Continuous (fun M : T.E →L[ℝ] T.E =>
      P.frame.toContinuousLinearMap.comp (M.comp P.frame.symm.toContinuousLinearMap)) :=
    (LipschitzWith.of_dist_le_mul (K := ‖P.frame.toContinuousLinearMap‖₊ * ‖P.frame.symm.toContinuousLinearMap‖₊) fun M₁ M₂ => by
      rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp,
        NNReal.coe_mul, coe_nnnorm, coe_nnnorm]
      calc ‖P.frame.toContinuousLinearMap.comp ((M₁ - M₂).comp P.frame.symm.toContinuousLinearMap)‖
          ≤ ‖P.frame.toContinuousLinearMap‖ * ‖(M₁ - M₂).comp P.frame.symm.toContinuousLinearMap‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖P.frame.toContinuousLinearMap‖ * (‖M₁ - M₂‖ * ‖P.frame.symm.toContinuousLinearMap‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ = (‖P.frame.toContinuousLinearMap‖ * ‖P.frame.symm.toContinuousLinearMap‖) * ‖M₁ - M₂‖ := by ring).continuous
  have hmat : ContinuousOn (fun y => patchFibreMatrix P (fun z => (C.bAt s₀ s z : T.E →L[ℝ] T.E)) y) P.region :=
    hlin.comp_continuousOn hcomp1
  refine continuousOn_pi.mpr fun p => ?_
  have hent : Continuous (fun M : (Fin P.dim → ℝ) →L[ℝ] (Fin P.dim → ℝ) => entries P.dim P.dim M p) := by
    have h1 : Continuous (fun M : (Fin P.dim → ℝ) →L[ℝ] (Fin P.dim → ℝ) =>
        M (Pi.single (finProdFinEquiv.symm p).1 (1 : ℝ))) :=
      (ContinuousLinearMap.apply ℝ (Fin P.dim → ℝ)
        (Pi.single (finProdFinEquiv.symm p).1 (1 : ℝ) : Fin P.dim → ℝ)).continuous
    exact (continuous_apply (finProdFinEquiv.symm p).2).comp h1
  exact hent.comp_continuousOn hmat


theorem comparison_tendsto (C : SameStageComparison t₁ t₂ F₁ F₂)
    (hmap : ∀ s : unitInterval, (F₁.stage s).map = (F₂.stage s).map)
    (a : unitInterval) (v : t₁.Y)
    (hv : F₁.Ψ a v ∈ compactSupportTarget (F₁.tgt a)) :
    Tendsto (fun s => C.B s v) (𝓝 a) (𝓝 (C.B a v)) := by
  haveI : CompleteSpace (F₁.Ys a) :=
    (UniformEquiv.mk (F₁.Ψ a).toEquiv (F₁.Ψ a).toContinuousLinearMap.uniformContinuous
      (F₁.Ψ a).symm.toContinuousLinearMap.uniformContinuous).completeSpace_iff.mp t₁.completeY
  have h := tendsto_target_of_local_matrix_tendsto (F₁.tgt a) (C.B_at a) (C.bAt a)
    (C.B_at_rep a) (sameStage_b_patch_cont C hmap a) (bAt_patch_tendsto C hmap a) hv
  have h' := ((F₂.Ψ a).symm.continuous.comp (C.f a).continuous).continuousAt.tendsto.comp h
  simpa only [Function.comp_def, SameStageComparison.B_at, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply,
    SameStageComparison.B] using h'

private theorem continuous_on_moving {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (P : unitInterval → X →L[ℝ] Y) (h : ∀ x, Continuous (fun s => P s x))
    {u : unitInterval → X} (hu : Continuous u) : Continuous fun s => P s (u s) := by
  have hbound : ∀ x, ∃ C, ∀ s, ‖P s x‖ ≤ C := by
    intro x
    obtain ⟨C,hC⟩ := (isCompact_range (h x).norm).bddAbove
    exact ⟨C, fun s => hC (Set.mem_range_self s)⟩
  obtain ⟨M,hM⟩ := banach_steinhaus hbound
  refine continuous_iff_continuousAt.mpr fun a => ?_
  have hzero : Tendsto (fun s => P s (u s - u a)) (𝓝 a) (𝓝 0) := by
    have hlim : Tendsto (fun s => M * ‖u s - u a‖) (𝓝 a) (𝓝 0) := by
      have h' : Continuous fun s => M * ‖u s - u a‖ := by fun_prop
      have hh := (h'.continuousAt (x := a)).tendsto
      simp only [sub_self, norm_zero, mul_zero] at hh
      exact hh
    refine squeeze_zero_norm' (Eventually.of_forall fun s => ?_) hlim
    exact ((P s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM s) (norm_nonneg _))
  simpa only [map_sub, sub_add_cancel, zero_add] using
    hzero.add ((h (u a)).continuousAt (x := a)).tendsto

theorem comparison_moving (C : SameStageComparison t₁ t₂ F₁ F₂)
    (hmap : ∀ s : unitInterval, (F₁.stage s).map = (F₂.stage s).map)
    (R : ℝ) {u : unitInterval → t₁.Y} (hu : Continuous u)
    (hs : ∀ s, F₁.Ψ 0 (u s) ∈ band (F₁.tgt 0) R) :
    Continuous fun s => C.B s (u s) := by
  let E := band (F₁.tgt 0) R
  haveI : CompleteSpace (F₁.Ys 0) := (datum t₁ F₁ 0).completeY
  haveI : CompleteSpace E := (band_closed (F₁.tgt 0) R).completeSpace_coe
  let Q := (F₁.Ψ 0).symm.toContinuousLinearMap.comp E.subtypeL
  let P := fun s => (C.B s).toContinuousLinearMap.comp Q
  have hP : ∀ x, Continuous (fun s => P s x) := by
    intro x
    refine continuous_iff_continuousAt.2 fun a => comparison_tendsto C hmap a (Q x) ?_
    obtain ⟨η,hη,hR⟩ := x.property
    have e : F₁.Ψ 0 (Q x) = (x : F₁.Ys 0) := (F₁.Ψ 0).apply_symm_apply _
    rw [← e] at hη
    refine ⟨_, F₁.tgt_rep a _ _ hη, R, fun y hy => ?_⟩
    rw [hR y hy, ContinuousLinearMap.comp_zero]
  let w : unitInterval → E := fun s => ⟨F₁.Ψ 0 (u s), hs s⟩
  have hw : Continuous w := ((F₁.Ψ 0).continuous.comp hu).subtype_mk _
  have he : (fun s => C.B s (u s)) = fun s => P s (w s) := by
    funext s
    change _ = C.B s ((F₁.Ψ 0).symm (F₁.Ψ 0 (u s)))
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [he]
  exact continuous_on_moving P hP hw

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end
noncomputable section
set_option maxHeartbeats 1000000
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

-- Rebase the fibre transport as in Coherence.FamilyOps.floerFibreContinuous_rev
-- with an arbitrary continuous change of parameters.
private theorem continuous_floerPoint (u : FloerCylinderMap T p q) :
    Continuous (floerPoint u) :=
  Tube.outward_cont u true

theorem fibre_reparam (γ : unitInterval → unitInterval) (hγ : Continuous γ) (u : unitInterval → FloerCylinderMap T p q)
    (σ : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E))
    (hσ : FloerFibreContinuous u σ) :
    FloerFibreContinuous (fun t => u (γ t))
      (fun t y => (σ (γ 0) y).symm.trans (σ (γ t) y)) := by
  haveI := T.σ.finite
  haveI : T2Space T.E := t2Space_of_normed
  haveI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
  intro x₁ x₂ z₀ hz₀
  let x₀ : T.M := floerPoint (u 0) z₀.2
  let U : Set (unitInterval × PlaneCoord) :=
    {z | floerPoint (u 0) z.2 ∈ (extChartAt T.I x₀).source}
  have hU_open : IsOpen U :=
    (isOpen_extChartAt_source x₀).preimage ((continuous_floerPoint (u 0)).comp continuous_snd)
  have hz₀U : z₀ ∈ U := mem_extChartAt_source x₀
  let S : Set (unitInterval × PlaneCoord) :=
    {z | floerPoint (u (γ 0)) z.2 ∈ (extChartAt T.I x₁).source ∧
      floerPoint (u (γ z.1)) z.2 ∈ (extChartAt T.I x₂).source}
  let g₁ : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) :=
    fun z => floerFibreCoord x₀ x₁ (floerPoint (u 0) z.2) (floerPoint (u (γ 0)) z.2) (σ (γ 0) z.2)
  let g₂ : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) :=
    fun z => floerFibreCoord x₀ x₂ (floerPoint (u 0) z.2)
      (floerPoint (u (γ z.1)) z.2) (σ (γ z.1) z.2)
  have hg₁ : ContinuousWithinAt g₁ S z₀ := by
    let φ : unitInterval × PlaneCoord → unitInterval × PlaneCoord := fun z => (γ 0, z.2)
    have hmap : Continuous φ := continuous_const.prod_mk continuous_snd
    have hsub : MapsTo φ (S ∩ U)
        {z | floerPoint (u 0) z.2 ∈ (extChartAt T.I x₀).source ∧
          floerPoint (u z.1) z.2 ∈ (extChartAt T.I x₁).source} := by
      rintro z ⟨hzS, hzU⟩
      exact ⟨hzU, by simpa [S] using hzS.1⟩
    have hc : ContinuousWithinAt g₁ (S ∩ U) z₀ :=
      (hσ x₀ x₁ (φ z₀) (hsub ⟨hz₀, hz₀U⟩)).comp hmap.continuousWithinAt hsub
    exact hc.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hU_open.mem_nhds hz₀U)))
  have hg₂ : ContinuousWithinAt g₂ S z₀ := by
    let φ : unitInterval × PlaneCoord → unitInterval × PlaneCoord := fun z => (γ z.1, z.2)
    have hmap : Continuous φ := (hγ.comp continuous_fst).prod_mk continuous_snd
    have hsub : MapsTo φ (S ∩ U)
        {z | floerPoint (u 0) z.2 ∈ (extChartAt T.I x₀).source ∧
          floerPoint (u z.1) z.2 ∈ (extChartAt T.I x₂).source} := by
      rintro z ⟨hzS, hzU⟩
      exact ⟨hzU, hzS.2⟩
    have hc : ContinuousWithinAt g₂ (S ∩ U) z₀ :=
      (hσ x₀ x₂ (φ z₀) (hsub ⟨hz₀, hz₀U⟩)).comp hmap.continuousWithinAt hsub
    exact hc.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hU_open.mem_nhds hz₀U)))
  have hunit : IsUnit (g₁ z₀) :=
    (floerFibreCoord_inv' x₀ x₁ (floerPoint (u 0) z₀.2) (floerPoint (u (γ 0)) z₀.2)
      hz₀U (by simpa [S] using hz₀.1) (σ (γ 0) z₀.2)).1
  have hg₁_inv : ContinuousWithinAt (fun z => Ring.inverse (g₁ z)) S z₀ := by
    rcases hunit with ⟨u₀, hu₀⟩
    have hcont : ContinuousAt Ring.inverse (g₁ z₀) :=
      hu₀ ▸ NormedRing.inverse_continuousAt u₀
    exact hcont.comp_continuousWithinAt hg₁
  have hprod : ContinuousWithinAt (fun z => (g₂ z).comp (Ring.inverse (g₁ z))) S z₀ :=
    hg₂.mul hg₁_inv
  refine hprod.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hU_open.mem_nhds hz₀U))] with z hz
    have hz1 : floerPoint (u (γ 0)) z.2 ∈ (extChartAt T.I x₁).source := by
      simpa [S] using hz.1.1
    have hinv := (floerFibreCoord_inv' x₀ x₁ (floerPoint (u 0) z.2) (floerPoint (u (γ 0)) z.2)
      hz.2 hz1 (σ (γ 0) z.2)).2
    have hcomp := floerFibreCoord_comp' x₁ x₀ x₂
      (floerPoint (u (γ 0)) z.2) (floerPoint (u 0) z.2) (floerPoint (u (γ z.1)) z.2)
      hz.2 ((σ (γ 0) z.2).symm : T.E →L[ℝ] T.E) (σ (γ z.1) z.2 : T.E →L[ℝ] T.E)
    simpa only [g₁, g₂, hinv] using hcomp
  · have hz1 : floerPoint (u (γ 0)) z₀.2 ∈ (extChartAt T.I x₁).source := by
      simpa [S] using hz₀.1
    have hinv := (floerFibreCoord_inv' x₀ x₁ (floerPoint (u 0) z₀.2) (floerPoint (u (γ 0)) z₀.2)
      hz₀U hz1 (σ (γ 0) z₀.2)).2
    have hcomp := floerFibreCoord_comp' x₁ x₀ x₂
      (floerPoint (u (γ 0)) z₀.2) (floerPoint (u 0) z₀.2) (floerPoint (u (γ z₀.1)) z₀.2)
      hz₀U ((σ (γ 0) z₀.2).symm : T.E →L[ℝ] T.E) (σ (γ z₀.1) z₀.2 : T.E →L[ℝ] T.E)
    simpa only [g₁, g₂, hinv] using hcomp

variable (F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))
  (γ : unitInterval → unitInterval)

def loopFamily (hγ : Continuous γ) (he : γ 1 = γ 0) :
    FloerDataFamily (datum t F (γ 0)) (datum t F (γ 0)) t.W t.Y
      (F.Φ (γ 0)).symm (F.Ψ (γ 0)).symm (F.Φ (γ 0)).symm (F.Ψ (γ 0)).symm
      (fun s => (t.path (γ s)).1) where
  weight s := F.weight (γ s)
  continuous_weight := F.continuous_weight.comp hγ
  weight_zero := rfl
  weight_one := congrArg _ he
  R := F.R
  stage s := F.stage (γ s)
  path_zero := rfl
  map_zero := rfl
  path_one := by dsimp only; rw [he]; rfl
  map_one := by dsimp only; rw [he]; rfl
  minWeight := F.minWeight
  minWeight_pos := F.minWeight_pos
  minWeight_le t := F.minWeight_le (γ t)
  continuous_data := by
    letI : TopologicalSpace (FloerPair T p q) :=
      TopologicalSpace.generateFrom
        {s | FloerBasic (T := T) (p := p) (q := q) k F.minWeight (fun _ => Set.univ) 0 s}
    exact F.continuous_data.comp hγ
  Ws t := F.Ws (γ t)
  normedWs t := F.normedWs (γ t)
  spaceWs t := F.spaceWs (γ t)
  Ys t := F.Ys (γ t)
  normedYs t := F.normedYs (γ t)
  spaceYs t := F.spaceYs (γ t)
  src t := F.src (γ t)
  tgt t := F.tgt (γ t)
  op t := F.op (γ t)
  models t := F.models (γ t)
  Φ t := F.Φ (γ t)
  Ψ t := F.Ψ (γ t)
  srcTransport t y := (F.srcTransport (γ 0) y).symm.trans (F.srcTransport (γ t) y)
  tgtTransport t y := (F.tgtTransport (γ 0) y).symm.trans (F.tgtTransport (γ t) y)
  srcTransport_zero y := by
    dsimp only
    ext v
    exact (F.srcTransport (γ 0) y).apply_symm_apply v
  tgtTransport_zero y := by
    dsimp only
    ext v
    exact (F.tgtTransport (γ 0) y).apply_symm_apply v
  continuous_srcTransport :=
    fibre_reparam γ hγ (fun t => (F.stage t).map) F.srcTransport F.continuous_srcTransport
  continuous_tgtTransport :=
    fibre_reparam γ hγ (fun t => (F.stage t).map) F.tgtTransport F.continuous_tgtTransport
  src_rep t w ξ hξ := by
    letI := F.normedWs
    letI := F.spaceWs
    dsimp only at hξ ⊢
    obtain ⟨ξ₀, hξ₀⟩ := (F.src 0).isRealization.exists_rep (F.Φ 0 w)
    have h1 := F.src_rep (γ 0) w ξ₀ hξ₀
    have hae := sourceModel_rel_ae_eq (F.src (γ 0)) h1 hξ
    have ht := F.src_rep (γ t) w ξ₀ hξ₀
    refine sourceModel_rel_of_ae (F.src (γ t)) ht ?_
    filter_upwards [hae] with y hy
    change F.srcTransport (γ t) y (ξ₀ y) =
      F.srcTransport (γ t) y ((F.srcTransport (γ 0) y).symm (ξ y))
    rw [← hy, (F.srcTransport (γ 0) y).symm_apply_apply]
  tgt_rep t w η hη := by
    letI := F.normedYs
    letI := F.spaceYs
    dsimp only at hη ⊢
    obtain ⟨η₀, hη₀⟩ := (F.tgt 0).isRealization.exists_rep (F.Ψ 0 w)
    have h1 := F.tgt_rep (γ 0) w η₀ hη₀
    have hae := targetModel_rel_ae_eq (F.tgt (γ 0)) h1 hη
    have ht := F.tgt_rep (γ t) w η₀ hη₀
    refine targetModel_rel_of_ae (F.tgt (γ t)) ht ?_
    filter_upwards [hae] with y hy
    ext v
    change F.tgtTransport (γ t) y (η₀ y v) =
      F.tgtTransport (γ t) y ((F.tgtTransport (γ 0) y).symm (η y v))
    have hyv : F.tgtTransport (γ 0) y (η₀ y v) = η y v := congrArg (fun L => L v) hy
    rw [← hyv, (F.tgtTransport (γ 0) y).symm_apply_apply]

  entry_rep w ξ h := by
    dsimp only
    exact Eq.mpr (congrArg (fun v : F.Ws (γ 0) => (F.src (γ 0)).rel v ξ)
      ((F.Φ (γ 0)).apply_symm_apply w)) h
  exit_rep w η h := by
    dsimp only
    exact Eq.mpr (congrArg (fun v : F.Ys (γ 0) => (F.tgt (γ 0)).rel v η)
      ((F.Ψ (γ 0)).apply_symm_apply w)) h
  entry_rep' w ξ h := by
    dsimp only
    rw [he]
    exact Eq.mpr (congrArg (fun v : F.Ws (γ 0) => (F.src (γ 0)).rel v ξ)
      ((F.Φ (γ 0)).apply_symm_apply w)) h
  exit_rep' w η h := by
    dsimp only
    rw [he]
    exact Eq.mpr (congrArg (fun v : F.Ys (γ 0) => (F.tgt (γ 0)).rel v η)
      ((F.Ψ (γ 0)).apply_symm_apply w)) h
  path_eq s := F.path_eq (γ s)

def loopTransport (hγ : Continuous γ) (he : γ 1 = γ 0) : FloerTransport (datum t F (γ 0)) (datum t F (γ 0)) where
  W := t.W
  Y := t.Y
  entry := (F.Φ (γ 0)).symm
  exit := (F.Ψ (γ 0)).symm
  entry' := (F.Φ (γ 0)).symm
  exit' := (F.Ψ (γ 0)).symm
  conj := conjOfEquiv _ _ _ (datum t F (γ 0)).fredholm
  conj' := conjOfEquiv _ _ _ (datum t F (γ 0)).fredholm
  path := { toFun := fun s => t.path (γ s)
            continuous_toFun := t.path.continuous.comp hγ
            source' := Subtype.ext (F.path_eq _)
            target' := Subtype.ext (by dsimp only; rw [he]; exact F.path_eq _) }
  geometric := ⟨loopFamily F γ hγ he⟩

/-- A small loop about any parameter exhausts a relative neighborhood and
admits a continuous local right inverse, including at the endpoints. -/
theorem localize (a : unitInterval) {V : Set unitInterval} (hV : V ∈ 𝓝 a) :
    ∃ γ : unitInterval → unitInterval, Continuous γ ∧ γ 0 = a ∧ γ 1 = γ 0 ∧
      (∀ s, γ s ∈ V) ∧ ∃ σ : unitInterval → unitInterval,
        Continuous σ ∧ (∀ᶠ s in 𝓝 a, γ (σ s) = s) := by
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hV
  let r := min (ε/2) (1/8)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr' : r ≤ 1/8 := min_le_right _ _
  have hrε : r < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  let h : unitInterval → ℝ := fun s => min (1-s.val) (max (-s.val) (s.val - 1/2))
  let d : unitInterval → ℝ := fun s => min r (max (-r) (h s))
  let clip : ℝ → unitInterval := fun x => ⟨min 1 (max 0 x),
    le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hc : Continuous clip := by unfold clip; fun_prop
  have hc' (b : unitInterval) : clip b = b := Subtype.ext
    ((congrArg (min 1) (max_eq_right b.property.1)).trans (min_eq_right b.property.2))
  let γ := fun s => clip (a.val + d s)
  let σ : unitInterval → unitInterval := fun s => clip (1/2 + s.val - a.val)
  have hzero : γ 0 = a := by
    have h0 : h 0 = 0 := by norm_num [h]
    simp only [γ,d,h0,max_eq_right (neg_nonpos.mpr hr.le),min_eq_right hr.le,add_zero,hc']
  refine ⟨γ, by unfold γ d h; fun_prop, hzero, ?_, ?_, σ, by unfold σ; fun_prop, ?_⟩
  · have h1 : h 1 = 0 := by norm_num [h]
    rw [hzero]
    simp only [γ,d,h1,max_eq_right (neg_nonpos.mpr hr.le),min_eq_right hr.le,add_zero,hc']
  · intro s
    apply hsub
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have hu : d s ≤ r := min_le_left _ _
    have hl : -r ≤ d s := le_min (by linarith) (le_max_left _ _)
    change -ε < min 1 (max 0 (a.val + d s)) - a.val ∧ min 1 (max 0 (a.val + d s)) - a.val < ε
    rcases a.property with ⟨h0,h1⟩
    constructor
    · rw [lt_sub_iff_add_lt, lt_min_iff]
      exact ⟨by linarith, lt_max_of_lt_right (by linarith)⟩
    · rw [sub_lt_iff_lt_add]
      exact lt_of_le_of_lt (min_le_right _ _) (max_lt (by linarith) (by linarith))
  · filter_upwards [Metric.ball_mem_nhds a hr] with s hs
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hs
    have hs' : (σ s).val = 1/2 + s.val - a.val := by
      change min 1 (max 0 _) = _
      rw [max_eq_right (by linarith), min_eq_right (by linarith)]
    have hd : d (σ s) = s.val - a.val := by
      have hh : h (σ s) = s.val - a.val := by
        unfold h
        rw [hs',max_eq_right (by linarith),min_eq_right (by linarith)]
        ring
      unfold d
      rw [hh, max_eq_right hs.1.le, min_eq_right hs.2.le]
    unfold γ
    rw [hd, show a.val + (s.val - a.val) = s.val by ring, hc']

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end
noncomputable section
set_option maxHeartbeats 1000000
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

variable {T : FloerTarget} {p q p' q' : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
  (m : FloerModelledDatum T p q k δ) (n : FloerModelledDatum T p' q' k δ')

/-- Closed graph argument for a weighted shift on a fixed band.
Only membership of shifted representatives has to be established geometrically. -/
theorem band_transform (R : ℝ) (v : PlaneCoord) (r : PlaneCoord → ℝ)
    (h : ∀ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E), η ∈ m.tgt.choice.targetCarrier →
      (∀ y : PlaneCoord, R ≤ |y 1| → η y = 0) →
      (fun y => r y • η (y + v)) ∈ n.tgt.choice.targetCarrier) :
    ∃ A : band m.tgt R →L[ℝ] n.Y, ∀ (x : band m.tgt R)
      (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), m.tgt.rel x η →
      n.tgt.rel (A x) (fun y => r y • η (y + v)) := by
  let E := band m.tgt R
  haveI : CompleteSpace E := (band_closed m.tgt R).completeSpace_coe
  haveI : T2Space T.E := t2Space_of_normed
  haveI : T2Space m.stage.includeData.1.raw.target.E := t2Space_of_normed
  have hx : ∀ x : E, ∃ z : n.Y, ∀ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
      m.tgt.rel x η → n.tgt.rel z (fun y => r y • η (y + v)) := by
    intro x
    obtain ⟨α,hα,hR⟩ := x.property
    obtain ⟨z,hz⟩ := n.tgt.isRealization.surj _ (h α (m.tgt.isRealization.rep_mem _ _ hα) hR)
    refine ⟨z, fun η hη => targetModel_rel_of_ae _ hz ?_⟩
    filter_upwards [Seminorm.ae_shift v (targetModel_rel_ae_eq _ hα hη)] with y hy
    rw [hy]
  choose A hA using hx
  let B : E →ₗ[ℝ] n.Y :=
    { toFun := A
      map_add' := by
        intro x y
        obtain ⟨α,hα⟩ := m.tgt.isRealization.exists_rep (x : m.Y)
        obtain ⟨β,hβ⟩ := m.tgt.isRealization.exists_rep (y : m.Y)
        refine n.tgt.rel_injective (hA (x + y) _ (m.tgt.isRealization.rel_add _ _ _ _ hα hβ)) ?_
        simpa only [Pi.add_apply, smul_add, Pi.add_def] using
          n.tgt.isRealization.rel_add _ _ _ _ (hA x α hα) (hA y β hβ)
      map_smul' := by
        intro c x
        obtain ⟨α,hα⟩ := m.tgt.isRealization.exists_rep (x : m.Y)
        refine n.tgt.rel_injective (hA (c • x) _ (m.tgt.isRealization.rel_smul c _ _ hα)) ?_
        simp only [Pi.smul_apply, smul_comm (r _) c]
        exact n.tgt.isRealization.rel_smul c _ _ (hA x α hα) }
  have hc : Continuous B := by
    refine B.continuous_of_seq_closed_graph fun u w z hu hz => ?_
    obtain ⟨α,hα⟩ := m.tgt.isRealization.exists_rep (w : m.Y)
    obtain ⟨β,hβ⟩ := n.tgt.isRealization.exists_rep z
    choose η hη using fun i => m.tgt.isRealization.exists_rep (u i : m.Y)
    have hsub := tendsto_iff_norm_sub_tendsto_zero.1 (E.subtypeL.continuous.continuousAt.tendsto.comp hu)
    have hsub' := tendsto_iff_norm_sub_tendsto_zero.1 hz
    have hev : ∀ j : ℕ, ∀ᶠ i in atTop, ‖(u i : m.Y) - w.val‖ ≤ (1/2 : ℝ)^j ∧
        ‖B (u i) - z‖ ≤ (1/2 : ℝ)^j := by
      intro j
      have hpos : (0 : ℝ) < (1/2 : ℝ)^j := by positivity
      filter_upwards [hsub.eventually (Iic_mem_nhds hpos), hsub'.eventually (Iic_mem_nhds hpos)]
        with i hi hj
      exact ⟨hi,hj⟩
    obtain ⟨φ,_,hφ⟩ := extraction_forall_of_eventually hev
    have h1 := ae_tendsto_fast m.tgt (fun j => hη (φ j)) hα (fun j => (hφ j).1)
    have h2 := ae_tendsto_fast n.tgt (fun j => hA _ _ (hη (φ j))) hβ (fun j => (hφ j).2)
    have he : ∀ d : Fin 2, ∀ᵐ y : PlaneCoord,
        (r y • α (y + v)) (planeDir d) = β y (planeDir d) := by
      intro d
      filter_upwards [Seminorm.ae_shift v (h1 d), h2 d] with y hy hy'
      exact tendsto_nhds_unique (hy.const_smul (r y)) hy'
    refine n.tgt.rel_injective hβ (targetModel_rel_of_ae n.tgt (hA w α hα) ?_)
    filter_upwards [he 0, he 1] with y h0 h1'
    refine ContinuousLinearMap.ext fun a => ?_
    have ea : a = a 0 • planeDir 0 + a 1 • planeDir 1 := by
      ext i; fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]
    rw [ea, map_add, map_add, _root_.map_smul, _root_.map_smul, _root_.map_smul,
      _root_.map_smul]
    exact congrArg₂ (· + ·) (congrArg (a 0 • ·) h0) (congrArg (a 1 • ·) h1')
  exact ⟨⟨B,hc⟩, hA⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end
noncomputable section
set_option maxHeartbeats 1000000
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

variable {T : FloerTarget} {p q p' q' : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
  (m : FloerModelledDatum T p q k δ) (n : FloerModelledDatum T p' q' k δ')

open scoped ContDiff ENNReal
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (matrixMultiplier)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube

private lemma isFloerTail_of_eq_zero_on {n m : ℕ} {δ R : ℝ} {q : PlaneCoord → Fin n → ℝ}
    (hq : ∀ y ∈ endStrip R, q y = 0) : IsFloerTail m δ R q := by
  refine ⟨fun _ _ _ => 0, fun i ab _ => ⟨?_, fun _ => rfl, aestronglyMeasurable_const⟩, ?_⟩
  · refine HoferGluing.Associativity.TripleGeom.chartWeakDerivWord_ae_zero (endStrip R) (chartDirectionWord ab) ?_
    filter_upwards [ae_restrict_mem (Seminorm.isOpen_endStrip' R).measurableSet] with y hy
    simp [hq y hy]
  · simp only [floerTailJetPow, zero_pow two_ne_zero, zero_mul, ENNReal.ofReal_zero,
      lintegral_zero, Finset.sum_const_zero, ENNReal.zero_lt_top]

theorem mul_mem {x : FloerOperatorDatum} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (M : FloerTargetModel x Y) (f : PlaneCoord → ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ y, f (y + planeDir 0) = f y)
    (η : FloerForms x.raw) (hη : η ∈ M.choice.targetCarrier)
    (R : ℝ) (hs : ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0) :
    (fun y => f y • η y) ∈ M.choice.targetCarrier := by
  obtain ⟨c,hc⟩ := exists_largeCut_choice M.choice R
  obtain ⟨Y',_,_,_,M',hM⟩ := FloerModels.proved.2.1 x c
  obtain ⟨e,he,_⟩ := FloerModels.proved.2.2.2 x Y' Y M' M
  suffices hc' : (fun y => f y • η y) ∈ c.targetCarrier by
    rw [← hM] at hc'
    obtain ⟨w,hw⟩ := M'.isRealization.surj _ hc'
    exact M.isRealization.rep_mem _ _ (he w _ hw)
  have two_exp' : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
  have hm := mem_targetCarrier_iff.mp hη
  refine mem_targetCarrier_iff.mpr ⟨?_, ?_, fun d => ⟨?_, ?_, ?_⟩⟩
  · filter_upwards [hm.1] with y hy
    simp only [hp, hy]
  · filter_upwards [hm.2.1] with y hy v
    simp only [ContinuousLinearMap.smul_apply, hy v, _root_.map_smul, smul_neg]
  · filter_upwards [hm.1] with y hy
    show (f (y + planeDir 0) • η (y + planeDir 0)) (planeDir d) = _
    rw [hp, hy]
    rfl
  · -- Local `W^{k-1,2}` on every patch `P` via `matrixMultiplier`
    intro P
    have hP := (hm.2.2 d).2.1 P
    obtain ⟨C, -, hmult⟩ := matrixMultiplier (Fin P.dim) Set.univ isOpen_univ
      (fun y => f y • (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ))
      (fun r => contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => by
        by_cases hij : i = j
        · subst hij
          simpa using ((hf).of_le (by exact_mod_cast le_top)).contDiffOn
        · simp [hij, contDiffOn_const])
      (x.raw.k - 1) 2 two_exp' P.region P.isOpen_region ⟨P.isCompact_closure, subset_univ _⟩
    have hres := (hmult (P.expr (component x d η)) hP).1
    have heq : (fun y => (f y • (1 : Matrix (Fin P.dim) (Fin P.dim) ℝ)).mulVec
        (P.expr (component x d η) y)) =
        P.expr (component x d (fun y => f y • η y)) := by
      funext y; funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      unfold FloerPatch.expr
      dsimp only [component, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [ContinuousLinearMap.smul_apply, _root_.map_smul, Pi.smul_apply, smul_eq_mul]
    rwa [heq] at hres
  · intro b
    refine isFloerTail_of_eq_zero_on fun y hy => ?_
    have h1 : R ≤ y 1 := (le_max_right _ _).trans (hc.trans (le_of_lt hy))
    have h2 : R ≤ |reflectAt b y 1| := by
      cases b with
      | true => exact h1.trans (le_abs_self _)
      | false =>
        have e1 : reflectAt false y 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
        rw [e1, abs_neg]
        exact h1.trans (le_abs_self _)
    simp only [FloerCylinderInput.tubeExpr, component, LinearMap.coe_mk, AddHom.coe_mk,
      hs _ h2, smul_zero, ContinuousLinearMap.zero_apply, map_zero]

theorem band_multiplier (R : ℝ) (f : PlaneCoord → ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ y, f (y + planeDir 0) = f y) :
    ∃ A : band m.tgt R →L[ℝ] band m.tgt R, ∀ (x : band m.tgt R)
      (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), m.tgt.rel x η →
      m.tgt.rel (A x) (fun y => f y • η y) := by
  obtain ⟨A,hA⟩ := band_transform m m R 0 f
    (fun η hη hs => by simpa only [add_zero] using mul_mem m.tgt f hf hp η hη R hs)
  have hband (w : band m.tgt R) : A w ∈ band m.tgt R := by
    obtain ⟨η,hη,hs⟩ := w.property
    refine ⟨_, hA w η hη, fun y hy => ?_⟩
    rw [add_zero, hs y hy, smul_zero]
  refine ⟨A.codRestrict _ hband, fun w η hη => ?_⟩
  simpa only [add_zero] using hA w η hη

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end
noncomputable section
set_option maxHeartbeats 1000000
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

variable {T : FloerTarget} {p q p' q' : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
  (m : FloerModelledDatum T p q k δ) (n : FloerModelledDatum T p' q' k δ')

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

theorem exp_rep (R : ℝ) (f : PlaneCoord → ℝ)
    (A : band m.tgt R →L[ℝ] band m.tgt R)
    (hA : ∀ (x : band m.tgt R) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), m.tgt.rel x η →
      m.tgt.rel (A x) (fun y => f y • η y))
    (x : band m.tgt R) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) (hη : m.tgt.rel x η) :
    m.tgt.rel ((opExp A) x) (fun y => Real.exp (f y) • η y) := by
  let E := band m.tgt R
  haveI : CompleteSpace E := (band_closed m.tgt R).completeSpace_coe
  haveI : T2Space m.stage.includeData.1.raw.target.E := t2Space_of_normed
  have hp : ∀ j : ℕ, m.tgt.rel ((A^j) x) (fun y => (f y)^j • η y) := by
    intro j
    induction j with
    | zero => simpa only [pow_zero, one_smul, ContinuousLinearMap.one_apply] using hη
    | succ j ih =>
      simp only [pow_succ', ContinuousLinearMap.mul_apply, mul_smul]
      exact hA _ _ ih
  let term : ℕ → (E →L[ℝ] E) := fun j => ((j.factorial : ℝ)⁻¹) • A ^ j
  let b : ℕ → PlaneCoord → ℝ := fun j y => ((j.factorial : ℝ)⁻¹) * f y ^ j
  have hsum : ∀ I : Finset ℕ,
      m.tgt.rel ((∑ j ∈ I, term j) x) (fun y => (∑ j ∈ I, b j y) • η y) := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      simpa using m.tgt.isRealization.rel_smul 0 _ _ hη
    | @insert j I hj ih =>
      simp only [Finset.sum_insert hj, ContinuousLinearMap.add_apply, add_smul]
      have hh := m.tgt.isRealization.rel_smul ((j.factorial : ℝ)⁻¹) _ _ (hp j)
      simpa only [b, term, Pi.add_def, mul_smul] using m.tgt.isRealization.rel_add _ _ _ _ hh ih
  let z := (opExp A) x
  obtain ⟨ζ,hζ⟩ := m.tgt.isRealization.exists_rep (z : m.Y)
  have hlim : HasSum term (opExp A) := opExp_hasSum A
  have hlim' : Tendsto (fun n : ℕ => ((∑ j ∈ Finset.range n, term j) x : m.Y)) atTop
      (𝓝 (z : m.Y)) := by
    have hcont : Continuous (fun L : E →L[ℝ] E => E.subtypeL (L x)) :=
      E.subtypeL.continuous.comp (continuous_id.clm_apply continuous_const)
    exact hcont.continuousAt.tendsto.comp hlim.tendsto_sum_nat
  obtain ⟨φ,hφ,hfast⟩ := extraction_forall_of_eventually (fun j : ℕ =>
    (tendsto_iff_norm_sub_tendsto_zero.1 hlim').eventually
      (Iic_mem_nhds (show (0 : ℝ) < (1/2 : ℝ)^j by positivity)))
  have hl := ae_tendsto_fast m.tgt (fun j => hsum (Finset.range (φ j))) hζ hfast
  have he : ∀ d : Fin 2, ∀ᵐ y : PlaneCoord,
      ζ y (planeDir d) = (Real.exp (f y) • η y) (planeDir d) := by
    intro d
    filter_upwards [hl d] with y hy
    have hb : HasSum (fun j => b j y) (Real.exp (f y)) := by
      rw [Real.exp_eq_exp_ℝ]
      simpa only [NormedSpace.expSeries_apply_eq', b, smul_eq_mul] using
        NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (f y)
    exact tendsto_nhds_unique hy ((hb.tendsto_sum_nat.comp hφ.tendsto_atTop).smul_const
      (η y (planeDir d)))
  refine targetModel_rel_of_ae m.tgt hζ ?_
  filter_upwards [he 0,he 1] with y h0 h1
  refine ContinuousLinearMap.ext fun a => ?_
  have ea : a = a 0 • planeDir 0 + a 1 • planeDir 1 := by
    ext i; fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]
  rw [ea, map_add, map_add, _root_.map_smul, _root_.map_smul, _root_.map_smul, _root_.map_smul]
  exact congrArg₂ (· + ·) (congrArg (a 0 • ·) h0) (congrArg (a 1 • ·) h1)

theorem exp_action (R : ℝ) :
    ∃ P : ℝ → (band m.tgt R →L[ℝ] band m.tgt R), Continuous P ∧ ∀ (a : ℝ) (x : band m.tgt R)
      (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), m.tgt.rel x η →
      m.tgt.rel (P a x) (fun y => expWeight a y • η y) := by
  haveI : CompleteSpace (band m.tgt R) := (band_closed m.tgt R).completeSpace_coe
  let f : PlaneCoord → ℝ := fun y => absSmooth (y 1)
  obtain ⟨A,hA⟩ := band_multiplier m R f (contDiff_absSmooth.comp
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff)
    (by intro y; simp [f, planeDir])
  refine ⟨fun a => opExp (a • A), continuous_opExp A, fun a => exp_rep m R (fun y => a * f y) (a • A) ?_⟩
  intro x η hη
  simpa only [mul_smul, Pi.smul_def] using
    m.tgt.isRealization.rel_smul a _ _ (hA x η hη)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end

/-! The weight commutator argument of UnitaryReplacement.WeightLower.Basic,
adapted to paths with distinct endpoints. No orientation transport is needed. -/
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.WeightLower
open Set Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Weight
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold ContDiff

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs

/-! ### Stage, datum, and weight utilities -/

private lemma withWeightDatum_self (x : FloerOperatorDatum) :
    withWeightDatum x x.raw.small.2.1 le_rfl = x := by
  rcases x with ⟨⟨T, p, q, k, δ, path, small, u, weighted⟩, h1, h2⟩
  rfl

private theorem withWeightDatum_eq_includeData {T : FloerTarget} {p q : FloerEnd T} {k : ℕ}
    {δ δ' : ℝ} (hδ' : 0 < δ') (hle : δ' ≤ δ)
    {R₁ R₂ : ℕ} {s₁ : FloerStage T p q k δ R₁} {s₂ : FloerStage T p q k δ' R₂}
    (hp : s₂.path = s₁.path) (hm : s₂.map = s₁.map) :
    withWeightDatum s₁.includeData.1 hδ' hle = s₂.includeData.1 := by
  cases s₁; cases s₂
  dsimp only at hp hm
  subst hp; subst hm
  rfl

private def shrinkStage {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hle : δ₀ ≤ δ) {R₀ : ℕ} (s : FloerStage T p q k δ R₀) :
    FloerStage T p q k δ₀ R₀ where
  path := s.path
  small := s.path.shrink s.small hδ₀ hle
  map := s.map
  weighted := weighted_shrink s.weighted hle
  left := s.left
  right := s.right

private lemma isFloerLinearizationOn_cast {x y : FloerOperatorDatum} (h : x = y)
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {src : FloerSourceModel x W} {tgt : FloerTargetModel x Y} {op : W →L[ℝ] Y}
    (hmod : IsFloerLinearizationOn src tgt op) :
    IsFloerLinearizationOn (h ▸ src) (h ▸ tgt) op := by
  subst h; exact hmod

private lemma src_rel_cast {x y : FloerOperatorDatum} (h : x = y)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {src : FloerSourceModel x W} {w : W} {ξ : FloerAlong y.raw} {ξ' : FloerAlong x.raw}
    (hξ : HEq ξ ξ') :
    (h ▸ src : FloerSourceModel y W).rel w ξ ↔ src.rel w ξ' := by
  subst h; cases hξ; rfl

private lemma tgt_rel_cast {x y : FloerOperatorDatum} (h : x = y)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {tgt : FloerTargetModel x Y} {w : Y} {η : FloerForms y.raw} {η' : FloerForms x.raw}
    (hη : HEq η η') :
    (h ▸ tgt : FloerTargetModel y Y).rel w η ↔ tgt.rel w η' := by
  subst h; cases hη; rfl

private lemma expWeight_add (α β : ℝ) (y : PlaneCoord) :
    expWeight (α + β) y = expWeight α y * expWeight β y := by
  unfold expWeight
  rw [add_mul, Real.exp_add]

private lemma expWeight_zero (y : PlaneCoord) : expWeight 0 y = 1 := by
  unfold expWeight; simp

private def scaleEquiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (hc : c ≠ 0) (e : E ≃L[ℝ] E) : E ≃L[ℝ] E :=
  { toLinearEquiv :=
      { toFun := fun v => c • e v
        map_add' := fun x y => by simp [map_add, smul_add]
        map_smul' := fun r x => by dsimp only; rw [map_smul, smul_comm]; rfl
        invFun := fun v => e.symm (c⁻¹ • v)
        left_inv := fun v => by simp [map_smul, smul_smul, inv_mul_cancel₀ hc]
        right_inv := fun v => by simp [smul_smul, mul_inv_cancel₀ hc] }
    continuous_toFun := continuous_const.smul e.continuous
    continuous_invFun := e.symm.continuous.comp (continuous_const.smul continuous_id) }

private lemma scaleEquiv_coe {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (hc : c ≠ 0) (e : E ≃L[ℝ] E) :
    ((scaleEquiv c hc e : E ≃L[ℝ] E) : E →L[ℝ] E) = c • (e : E →L[ℝ] E) := by
  ext v; rfl

private lemma scaleEquiv_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (hc : c ≠ 0) (e : E ≃L[ℝ] E) (v : E) :
    scaleEquiv c hc e v = c • e v := rfl

private lemma floerFibreCoord_smul {T : FloerTarget} (x₁ x₂ a b : T.M) (c : ℝ)
    (σ : T.E →L[ℝ] T.E) :
    floerFibreCoord x₁ x₂ a b (c • σ) = c • floerFibreCoord x₁ x₂ a b σ := by
  unfold floerFibreCoord
  ext v
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, map_smul]

private structure WeightSlice (x : FloerOperatorDatum) where
  W : Type
  normedW : NormedAddCommGroup W
  spaceW : NormedSpace ℝ W
  completeW : CompleteSpace W
  Y : Type
  normedY : NormedAddCommGroup Y
  spaceY : NormedSpace ℝ Y
  completeY : CompleteSpace Y
  src : letI := normedW; letI := spaceW; FloerSourceModel x W
  tgt : letI := normedY; letI := spaceY; FloerTargetModel x Y
  op : letI := normedW; letI := spaceW; letI := normedY; letI := spaceY; W →L[ℝ] Y
  models : letI := normedW; letI := spaceW; letI := normedY; letI := spaceY;
    IsFloerLinearizationOn src tgt op
  fred : letI := normedW; letI := spaceW; letI := normedY; letI := spaceY;
    fredholmCondition op

attribute [local instance] WeightSlice.normedW WeightSlice.spaceW WeightSlice.completeW
  WeightSlice.normedY WeightSlice.spaceY WeightSlice.completeY

private noncomputable def mkWeightSlice (x : FloerOperatorDatum) : WeightSlice x := by
  have h : Nonempty (WeightSlice x) := by
    obtain ⟨W, Y, instWg, instWs, instYg, instYs, op, hWc, hYc, src, tgt, hmod⟩ :=
      FloerDerivative.existence x
    letI := instWg; letI := instWs; letI := instYg; letI := instYs
    exact ⟨⟨W, instWg, instWs, hWc, Y, instYg, instYs, hYc, src, tgt, op, hmod,
      FloerOperatorFredholm.proved x W Y src tgt op hmod⟩⟩
  exact Classical.choice h

/-! ### Trigonometric commutator operator along a `FloerDataFamily` -/

private def commutatorOp {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (M0W M1W : W →L[ℝ] W) (M0Y M1Y : Y →L[ℝ] Y) (P : W →L[ℝ] Y) : W →L[ℝ] Y :=
  M1Y.comp (P.comp M0W - M0Y.comp P) - M0Y.comp (P.comp M1W - M1Y.comp P)

private theorem continuous_commutatorOp {X : Type*} {W Y : Type} [TopologicalSpace X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (M0W M1W : W →L[ℝ] W) (M0Y M1Y : Y →L[ℝ] Y) {P : X → (W →L[ℝ] Y)} (hP : Continuous P) :
    Continuous (fun x => commutatorOp M0W M1W M0Y M1Y (P x)) := by
  unfold commutatorOp
  have hL : ∀ (A : Y →L[ℝ] Y) (f : X → (W →L[ℝ] Y)), Continuous f →
      Continuous (fun x => A.comp (f x)) := by
    intro A f hf
    have hcont : Continuous (fun B : W →L[ℝ] Y => A.comp B) := by
      refine Metric.continuous_iff.2 fun B₀ ε hε => ?_
      have hA : 0 < ‖A‖ + 1 := by linarith [norm_nonneg A]
      refine ⟨ε / (‖A‖ + 1), div_pos hε hA, fun B hB => ?_⟩
      rw [dist_eq_norm, ← ContinuousLinearMap.comp_sub]
      rw [dist_eq_norm] at hB
      calc ‖A.comp (B - B₀)‖
          ≤ ‖A‖ * ‖B - B₀‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖A‖ + 1) * ‖B - B₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (‖A‖ + 1) * (ε / (‖A‖ + 1)) := mul_lt_mul_of_pos_left hB hA
        _ = ε := mul_div_cancel₀ ε hA.ne'
    exact hcont.comp hf
  have hR : ∀ (B : W →L[ℝ] W), Continuous (fun x => (P x).comp B) := by
    intro B
    have hcont : Continuous (fun A : W →L[ℝ] Y => A.comp B) := by
      refine Metric.continuous_iff.2 fun A₀ ε hε => ?_
      have hB : 0 < ‖B‖ + 1 := by linarith [norm_nonneg B]
      refine ⟨ε / (‖B‖ + 1), div_pos hε hB, fun A hA => ?_⟩
      rw [dist_eq_norm, ← ContinuousLinearMap.sub_comp]
      rw [dist_eq_norm] at hA
      calc ‖(A - A₀).comp B‖
          ≤ ‖A - A₀‖ * ‖B‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖A - A₀‖ * (‖B‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < (ε / (‖B‖ + 1)) * (‖B‖ + 1) := mul_lt_mul_of_pos_right hA hB
        _ = ε := div_mul_cancel₀ ε hB.ne'
    exact hcont.comp hP
  exact (hL M1Y _ ((hR M0W).sub (hL M0Y P hP))).sub (hL M0Y _ ((hR M1W).sub (hL M1Y P hP)))

private structure TrigMults {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}
    (F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)) where
  M0W : t.W →L[ℝ] t.W
  M1W : t.W →L[ℝ] t.W
  M0Y : t.Y →L[ℝ] t.Y
  M1Y : t.Y →L[ℝ] t.Y
  hM0W : ∀ w ξ, (F.src 0).rel (F.Φ 0 w) ξ → (F.src 0).rel (F.Φ 0 (M0W w)) (mulTrigAlong 0 ξ)
  hM1W : ∀ w ξ, (F.src 0).rel (F.Φ 0 w) ξ → (F.src 0).rel (F.Φ 0 (M1W w)) (mulTrigAlong 1 ξ)
  hM0Y : ∀ u η, (F.tgt 0).rel (F.Ψ 0 u) η → (F.tgt 0).rel (F.Ψ 0 (M0Y u)) (mulTrigForms 0 η)
  hM1Y : ∀ u η, (F.tgt 0).rel (F.Ψ 0 u) η → (F.tgt 0).rel (F.Ψ 0 (M1Y u)) (mulTrigForms 1 η)

private noncomputable def mkTrigMults {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}
    (F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)) :
    TrigMults F := by
  haveI : CompleteSpace (F.Ws 0) := (datum t F 0).completeW
  haveI : CompleteSpace (F.Ys 0) := (datum t F 0).completeY
  have h0W := source_trig_clm 0 (F.src 0)
  have h1W := source_trig_clm 1 (F.src 0)
  have h0Y := target_trig_clm 0 (F.tgt 0)
  have h1Y := target_trig_clm 1 (F.tgt 0)
  let M0W : t.W →L[ℝ] t.W := (F.Φ 0).symm.toContinuousLinearMap.comp
    (h0W.choose.comp (F.Φ 0).toContinuousLinearMap)
  let M1W : t.W →L[ℝ] t.W := (F.Φ 0).symm.toContinuousLinearMap.comp
    (h1W.choose.comp (F.Φ 0).toContinuousLinearMap)
  let M0Y : t.Y →L[ℝ] t.Y := (F.Ψ 0).symm.toContinuousLinearMap.comp
    (h0Y.choose.comp (F.Ψ 0).toContinuousLinearMap)
  let M1Y : t.Y →L[ℝ] t.Y := (F.Ψ 0).symm.toContinuousLinearMap.comp
    (h1Y.choose.comp (F.Ψ 0).toContinuousLinearMap)
  exact
    { M0W := M0W
      M1W := M1W
      M0Y := M0Y
      M1Y := M1Y
      hM0W := fun w ξ hξ => by
        have h : F.Φ 0 (M0W w) = h0W.choose (F.Φ 0 w) := (F.Φ 0).apply_symm_apply _
        rw [h]; exact h0W.choose_spec _ _ hξ
      hM1W := fun w ξ hξ => by
        have h : F.Φ 0 (M1W w) = h1W.choose (F.Φ 0 w) := (F.Φ 0).apply_symm_apply _
        rw [h]; exact h1W.choose_spec _ _ hξ
      hM0Y := fun u η hη => by
        have h : F.Ψ 0 (M0Y u) = h0Y.choose (F.Ψ 0 u) := (F.Ψ 0).apply_symm_apply _
        rw [h]; exact h0Y.choose_spec _ _ hη
      hM1Y := fun u η hη => by
        have h : F.Ψ 0 (M1Y u) = h1Y.choose (F.Ψ 0 u) := (F.Ψ 0).apply_symm_apply _
        rw [h]; exact h1Y.choose_spec _ _ hη }

set_option maxHeartbeats 600000 in
/-- At any parameter `s` and target weight `w_tgt ∈ (0, F.weight s]`, conjugating a Floer
linearization at `(F.stage s)` with weight `w_tgt` back to `(t.W, t.Y)` via `expWeight`
equals `(t.path s).val + (F.weight s - w_tgt) • commutatorOp M0W M1W M0Y M1Y (t.path s).val`. -/
private theorem weightShift_conj_eq {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}
    (F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))
    (tm : TrigMults F)
    (s : unitInterval) {w_tgt : ℝ} (hw_pos : 0 < w_tgt) (hw_le : w_tgt ≤ F.weight s)
    {W_lo Y_lo : Type} [NormedAddCommGroup W_lo] [NormedSpace ℝ W_lo]
    [NormedAddCommGroup Y_lo] [NormedSpace ℝ Y_lo]
    (src_lo : FloerSourceModel (withWeightDatum (F.stage s).includeData.1 hw_pos hw_le) W_lo)
    (tgt_lo : FloerTargetModel (withWeightDatum (F.stage s).includeData.1 hw_pos hw_le) Y_lo)
    (op_lo : W_lo →L[ℝ] Y_lo) (hmod_lo : IsFloerLinearizationOn src_lo tgt_lo op_lo)
    (Ms : F.Ws s ≃L[ℝ] W_lo)
    (hMs : ∀ v ξ, (F.src s).rel v ξ → src_lo.rel (Ms v) (mulAlong (F.weight s - w_tgt) ξ))
    (Ns : F.Ys s ≃L[ℝ] Y_lo)
    (hNs_symm : ∀ v η, tgt_lo.rel v η →
      (F.tgt s).rel (Ns.symm v) (mulForms (w_tgt - F.weight s) η)) :
    conjugated op_lo ((F.Φ s).trans Ms).symm ((F.Ψ s).trans Ns).symm =
      (t.path s).val + (F.weight s - w_tgt) •
        commutatorOp tm.M0W tm.M1W tm.M0Y tm.M1Y (t.path s).val := by
  set α : ℝ := F.weight s - w_tgt
  have hnegα : w_tgt - F.weight s = -α := by ring
  ext w
  apply (F.Ψ s).injective
  have hlhs_eq : (F.Ψ s) (conjugated op_lo ((F.Φ s).trans Ms).symm ((F.Ψ s).trans Ns).symm w) =
      Ns.symm (op_lo (Ms (F.Φ s w))) := by
    change (F.Ψ s) ((F.Ψ s).symm (Ns.symm (op_lo (Ms (F.Φ s w))))) = _
    rw [(F.Ψ s).apply_symm_apply]
  rw [hlhs_eq]
  have hop_eq : ∀ v : t.W, F.Ψ s ((t.path s).val v) = F.op s (F.Φ s v) := by
    intro v
    have hp := congrArg (fun L : t.W →L[ℝ] t.Y => L v) (F.path_eq s)
    change (t.path s).val v = (F.Ψ s).symm (F.op s (F.Φ s v)) at hp
    rw [hp, (F.Ψ s).apply_symm_apply]
  obtain ⟨ξ₀, hξ₀⟩ := (F.src 0).isRealization.exists_rep (F.Φ 0 w)
  let ζ : FloerAlong (F.stage s).includeData.1.raw := fun y => F.srcTransport s y (ξ₀ y)
  have hζ : (F.src s).rel (F.Φ s w) ζ := F.src_rep s w ξ₀ hξ₀
  have hζ0 : (F.src s).rel (F.Φ s (tm.M0W w)) (mulTrigAlong 0 ζ) := by
    have h1 := F.src_rep s (tm.M0W w) (mulTrigAlong 0 ξ₀) (tm.hM0W w ξ₀ hξ₀)
    have hfun : (fun y => F.srcTransport s y (mulTrigAlong 0 ξ₀ y)) = mulTrigAlong 0 ζ := by
      funext y; simp only [mulTrigAlong, ζ, map_smul]
    rwa [hfun] at h1
  have hζ1 : (F.src s).rel (F.Φ s (tm.M1W w)) (mulTrigAlong 1 ζ) := by
    have h1 := F.src_rep s (tm.M1W w) (mulTrigAlong 1 ξ₀) (tm.hM1W w ξ₀ hξ₀)
    have hfun : (fun y => F.srcTransport s y (mulTrigAlong 1 ξ₀ y)) = mulTrigAlong 1 ζ := by
      funext y; simp only [mulTrigAlong, ζ, map_smul]
    rwa [hfun] at h1
  have hζα : src_lo.rel (Ms (F.Φ s w)) (mulAlong α ζ) := hMs _ _ hζ
  obtain ⟨ηa, hηa⟩ := (F.tgt 0).isRealization.exists_rep (F.Ψ 0 ((t.path s).val w))
  obtain ⟨η0a, hη0a⟩ := (F.tgt 0).isRealization.exists_rep (F.Ψ 0 ((t.path s).val (tm.M0W w)))
  obtain ⟨η1a, hη1a⟩ := (F.tgt 0).isRealization.exists_rep (F.Ψ 0 ((t.path s).val (tm.M1W w)))
  let η : FloerForms (F.stage s).includeData.1.raw :=
    fun y => (F.tgtTransport s y : T.E →L[ℝ] T.E).comp (ηa y)
  let η₀ : FloerForms (F.stage s).includeData.1.raw :=
    fun y => (F.tgtTransport s y : T.E →L[ℝ] T.E).comp (η0a y)
  let η₁ : FloerForms (F.stage s).includeData.1.raw :=
    fun y => (F.tgtTransport s y : T.E →L[ℝ] T.E).comp (η1a y)
  have hη : (F.tgt s).rel (F.Ψ s ((t.path s).val w)) η := F.tgt_rep s _ ηa hηa
  have hη₀ : (F.tgt s).rel (F.Ψ s ((t.path s).val (tm.M0W w))) η₀ := F.tgt_rep s _ η0a hη0a
  have hη₁ : (F.tgt s).rel (F.Ψ s ((t.path s).val (tm.M1W w))) η₁ := F.tgt_rep s _ η1a hη1a
  have hcomm_rep : ∀ (u₁ u₂ : t.Y) (θ₁ θ₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) (n₁ n₂ : ℕ)
      (Mn₁ Mn₂ : t.Y →L[ℝ] t.Y),
      (∀ u θ, (F.tgt 0).rel (F.Ψ 0 u) θ → (F.tgt 0).rel (F.Ψ 0 (Mn₁ u)) (mulTrigForms n₁ θ)) →
      (∀ u θ, (F.tgt 0).rel (F.Ψ 0 u) θ → (F.tgt 0).rel (F.Ψ 0 (Mn₂ u)) (mulTrigForms n₂ θ)) →
      (F.tgt 0).rel (F.Ψ 0 u₁) θ₁ → (F.tgt 0).rel (F.Ψ 0 u₂) θ₂ →
      (F.tgt s).rel (F.Ψ s (Mn₁ (u₁ - Mn₂ u₂)))
        (fun y => trigWeight n₁ y •
          ((F.tgtTransport s y : T.E →L[ℝ] T.E).comp (θ₁ y) -
            trigWeight n₂ y • (F.tgtTransport s y : T.E →L[ℝ] T.E).comp (θ₂ y))) := by
    intro u₁ u₂ θ₁ θ₂ n₁ n₂ Mn₁ Mn₂ hMn₁ hMn₂ hθ₁ hθ₂
    have hs1 : (F.tgt 0).rel (F.Ψ 0 (u₁ - Mn₂ u₂)) (θ₁ - mulTrigForms n₂ θ₂) := by
      rw [map_sub]
      exact FloerOperatorBound.target_sub (F.tgt 0) hθ₁ (hMn₂ u₂ θ₂ hθ₂)
    have hs2 := hMn₁ (u₁ - Mn₂ u₂) _ hs1
    have hs3 := F.tgt_rep s (Mn₁ (u₁ - Mn₂ u₂)) _ hs2
    have hfun :
        (fun y => (F.tgtTransport s y : T.E →L[ℝ] T.E).comp
          (mulTrigForms n₁ (θ₁ - mulTrigForms n₂ θ₂) y)) =
        (fun y => trigWeight n₁ y •
          ((F.tgtTransport s y : T.E →L[ℝ] T.E).comp (θ₁ y) -
            trigWeight n₂ y • (F.tgtTransport s y : T.E →L[ℝ] T.E).comp (θ₂ y))) := by
      funext y
      ext v
      simp only [mulTrigForms, Pi.sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, map_smul, map_sub]
    rwa [hfun] at hs3
  have hterm1 := hcomm_rep ((t.path s).val (tm.M0W w)) ((t.path s).val w) η0a ηa 1 0 tm.M1Y tm.M0Y
    tm.hM1Y tm.hM0Y hη0a hηa
  have hterm2 := hcomm_rep ((t.path s).val (tm.M1W w)) ((t.path s).val w) η1a ηa 0 1 tm.M0Y tm.M1Y
    tm.hM0Y tm.hM1Y hη1a hηa
  have hK_rep : (F.tgt s).rel (F.Ψ s (commutatorOp tm.M0W tm.M1W tm.M0Y tm.M1Y (t.path s).val w))
      (fun y => trigWeight 1 y • (η₀ y - trigWeight 0 y • η y) -
        trigWeight 0 y • (η₁ y - trigWeight 1 y • η y)) := by
    have hKeq : commutatorOp tm.M0W tm.M1W tm.M0Y tm.M1Y (t.path s).val w =
        tm.M1Y ((t.path s).val (tm.M0W w) - tm.M0Y ((t.path s).val w)) -
        tm.M0Y ((t.path s).val (tm.M1W w) - tm.M1Y ((t.path s).val w)) := rfl
    rw [hKeq, map_sub]
    exact FloerOperatorBound.target_sub (F.tgt s) hterm1 hterm2
  let η_rhs : FloerForms (F.stage s).includeData.1.raw :=
    fun y => η y + α • (trigWeight 1 y • (η₀ y - trigWeight 0 y • η y) -
      trigWeight 0 y • (η₁ y - trigWeight 1 y • η y))
  have hrhs_rep : (F.tgt s).rel
      (F.Ψ s (((t.path s).val + α • commutatorOp tm.M0W tm.M1W tm.M0Y tm.M1Y (t.path s).val) w))
      η_rhs := by
    change (F.tgt s).rel
      (F.Ψ s ((t.path s).val w + α • commutatorOp tm.M0W tm.M1W tm.M0Y tm.M1Y (t.path s).val w))
      η_rhs
    rw [map_add, map_smul]
    exact (F.tgt s).isRealization.rel_add _ _ _ _ hη ((F.tgt s).isRealization.rel_smul α _ _ hK_rep)
  obtain ⟨η_lo, hη_lo⟩ := tgt_lo.isRealization.exists_rep (op_lo (Ms (F.Φ s w)))
  have hlhs_rep : (F.tgt s).rel (Ns.symm (op_lo (Ms (F.Φ s w)))) (mulForms (-α) η_lo) := by
    rw [← hnegα]
    exact hNs_symm _ _ hη_lo
  obtain ⟨C⟩ := (F.models s).1
  have heq : FloerWeakEquation C .trajectory ζ η := by
    rw [hop_eq w] at hη
    exact (F.models s).weak C hζ hη
  have heq0 : FloerWeakEquation C .trajectory (mulTrigAlong 0 ζ) η₀ := by
    rw [hop_eq (tm.M0W w)] at hη₀
    exact (F.models s).weak C hζ0 hη₀
  have heq1 : FloerWeakEquation C .trajectory (mulTrigAlong 1 ζ) η₁ := by
    rw [hop_eq (tm.M1W w)] at hη₁
    exact (F.models s).weak C hζ1 hη₁
  have heqα : FloerWeakEquation C .trajectory (mulAlong α ζ) η_lo :=
    weakEquation_of_transportConn
      (hmod_lo.weak (transportConn (F.stage s).includeData.1.raw.small.2.1 le_rfl hw_pos hw_le C)
        hζα hη_lo)
  have hae : AEEqOnPlane (mulForms (-α) η_lo) η_rhs :=
    weakEquation_trig_commutator C α heq heq0 heq1 heqα
  exact (F.tgt s).isRealization.unique _ _ _
    ((F.tgt s).ae_rep _ _ _ hlhs_rep hae ((F.tgt s).isRealization.rep_mem _ _ hrhs_rep)) hrhs_rep

/-! ### Top-edge constant-weight `FloerDataFamily` construction -/

private structure TopSlice {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}
    (F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))
    (hδ' : 0 < δ') (hw : ∀ s, δ' ≤ F.weight s) (s : unitInterval) where
  sl : WeightSlice (shrinkStage hδ' (hw s) (F.stage s)).includeData.1
  M : F.Ws s ≃L[ℝ] sl.W
  N : F.Ys s ≃L[ℝ] sl.Y
  M_fwd : ∀ v ξ, (F.src s).rel v ξ → sl.src.rel (M v) (mulAlong (F.weight s - δ') ξ)
  M_bwd : ∀ v ξ, sl.src.rel v ξ → (F.src s).rel (M.symm v) (mulAlong (δ' - F.weight s) ξ)
  N_fwd : ∀ v η, (F.tgt s).rel v η → sl.tgt.rel (N v) (mulForms (F.weight s - δ') η)
  N_bwd : ∀ v η, sl.tgt.rel v η → (F.tgt s).rel (N.symm v) (mulForms (δ' - F.weight s) η)

private noncomputable def mkTopSlice {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}
    (F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))
    (hδ' : 0 < δ') (hw : ∀ s, δ' ≤ F.weight s) (s : unitInterval) :
    TopSlice F hδ' hw s := by
  haveI : CompleteSpace (F.Ws s) := (datum t F s).completeW
  haveI : CompleteSpace (F.Ys s) := (datum t F s).completeY
  let x := (F.stage s).includeData.1
  let st := shrinkStage hδ' (hw s) (F.stage s)
  have hx_lo : withWeightDatum x hδ' (hw s) = st.includeData.1 :=
    withWeightDatum_eq_includeData hδ' (hw s) rfl rfl
  have hx_hi : withWeightDatum x x.raw.small.2.1 le_rfl = x := withWeightDatum_self x
  let sl := mkWeightSlice st.includeData.1
  let ms_lo : FloerSourceModel (withWeightDatum x hδ' (hw s)) sl.W := hx_lo.symm ▸ sl.src
  let mt_lo : FloerTargetModel (withWeightDatum x hδ' (hw s)) sl.Y := hx_lo.symm ▸ sl.tgt
  let ms_hi : FloerSourceModel (withWeightDatum x x.raw.small.2.1 le_rfl) (F.Ws s) :=
    hx_hi.symm ▸ F.src s
  let mt_hi : FloerTargetModel (withWeightDatum x x.raw.small.2.1 le_rfl) (F.Ys s) :=
    hx_hi.symm ▸ F.tgt s
  have hM := source_mul_iso_any ms_lo ms_hi
  have hN := target_mul_iso_any mt_lo mt_hi
  exact
    { sl := sl
      M := hM.choose
      N := hN.choose
      M_fwd := fun v ξ hξ => (src_rel_cast hx_lo.symm HEq.rfl).mp
        (hM.choose_spec.1 v ξ ((src_rel_cast hx_hi.symm HEq.rfl).mpr hξ))
      M_bwd := fun v ξ hξ => (src_rel_cast hx_hi.symm HEq.rfl).mp
        (hM.choose_spec.2 v ξ ((src_rel_cast hx_lo.symm HEq.rfl).mpr hξ))
      N_fwd := fun v η hη => (tgt_rel_cast hx_lo.symm HEq.rfl).mp
        (hN.choose_spec.1 v η ((tgt_rel_cast hx_hi.symm HEq.rfl).mpr hη))
      N_bwd := fun v η hη => (tgt_rel_cast hx_hi.symm HEq.rfl).mp
        (hN.choose_spec.2 v η ((tgt_rel_cast hx_lo.symm HEq.rfl).mpr hη)) }


theorem lower_transport {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}
    (F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))
    (hδ' : 0 < δ') (hmin : δ' ≤ F.minWeight) :
    ∃ (a b : FloerModelledDatum T p q k δ') (t' : FloerTransport a b)
      (G : FloerDataFamily a b t'.W t'.Y t'.entry t'.exit t'.entry' t'.exit' (fun s => (t'.path s).1))
      (e : t.Y ≃L[ℝ] t'.Y),
      (∀ s, G.weight s = δ') ∧ G.minWeight = δ' ∧
      (∀ s, (G.stage s).path = (F.stage s).path) ∧
      (∀ s, (G.stage s).map = (F.stage s).map) ∧
      (∀ s v η, (F.tgt s).rel (F.Ψ s v) η →
        (G.tgt s).rel (G.Ψ s (e v)) (mulForms (F.weight s - δ') η)) := by
  have hw : ∀ s, δ' ≤ F.weight s := fun s => hmin.trans (F.minWeight_le s)
  let tm := mkTrigMults F
  let P : unitInterval → (t.W →L[ℝ] t.Y) := fun s =>
    (t.path s).val + (F.weight s - δ') •
      commutatorOp tm.M0W tm.M1W tm.M0Y tm.M1Y (t.path s).val
  have hP : Continuous P :=
    (continuous_subtype_val.comp t.path.continuous).add
      ((F.continuous_weight.sub continuous_const).smul
        (continuous_commutatorOp tm.M0W tm.M1W tm.M0Y tm.M1Y (continuous_subtype_val.comp t.path.continuous)))
  let topSl : ∀ s : unitInterval, TopSlice F hδ' hw s := fun s => mkTopSlice F hδ' hw s
  let st_lo : unitInterval → FloerStage T p q k δ' F.R := fun s => shrinkStage hδ' (hw s) (F.stage s)
  have hcont_exp : Continuous (fun z : unitInterval × PlaneCoord => expWeight (F.weight z.1 - δ) z.2) := by
    unfold expWeight
    exact Real.continuous_exp.comp
      (((F.continuous_weight.comp continuous_fst).sub continuous_const).mul
        (contDiff_absSmooth.continuous.comp
          ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd)))

  let D : unitInterval → FloerModelledDatum T p q k δ' := fun s =>
    { R := F.R
      stage := st_lo s
      W := (topSl s).sl.W
      Y := (topSl s).sl.Y
      completeW := (topSl s).sl.completeW
      completeY := (topSl s).sl.completeY
      src := (topSl s).sl.src
      tgt := (topSl s).sl.tgt
      op := (topSl s).sl.op
      models := (topSl s).sl.models
      fredholm := (topSl s).sl.fred }
  let A : ∀ s, t.W ≃L[ℝ] (D s).W := fun s => (F.Φ s).trans (topSl s).M
  let B : ∀ s, t.Y ≃L[ℝ] (D s).Y := fun s => (F.Ψ s).trans (topSl s).N
  have hop : ∀ s, P s = conjugated (D s).op (A s).symm (B s).symm := by
    intro s
    have hx_lo : withWeightDatum (F.stage s).includeData.1 hδ' (hw s) = (st_lo s).includeData.1 :=
      withWeightDatum_eq_includeData hδ' (hw s) rfl rfl
    let src_c : FloerSourceModel (withWeightDatum (F.stage s).includeData.1 hδ' (hw s))
        (topSl s).sl.W := hx_lo.symm ▸ (topSl s).sl.src
    let tgt_c : FloerTargetModel (withWeightDatum (F.stage s).includeData.1 hδ' (hw s))
        (topSl s).sl.Y := hx_lo.symm ▸ (topSl s).sl.tgt
    have hmod_c : IsFloerLinearizationOn src_c tgt_c (topSl s).sl.op :=
      isFloerLinearizationOn_cast hx_lo.symm (topSl s).sl.models
    have hMs : ∀ v ξ, (F.src s).rel v ξ → src_c.rel ((topSl s).M v) (mulAlong (F.weight s - δ') ξ) :=
      fun v ξ hξ => (src_rel_cast hx_lo.symm HEq.rfl).mpr ((topSl s).M_fwd v ξ hξ)
    have hNs : ∀ v η, tgt_c.rel v η →
        (F.tgt s).rel ((topSl s).N.symm v) (mulForms (δ' - F.weight s) η) :=
      fun v η hη => (topSl s).N_bwd v η ((tgt_rel_cast hx_lo.symm HEq.rfl).mp hη)
    exact (weightShift_conj_eq F tm s hδ' (hw s) src_c tgt_c (topSl s).sl.op hmod_c
      (topSl s).M hMs (topSl s).N hNs).symm

  let C := fun s => conjOfEquiv (D s).op (A s).symm (B s).symm (D s).fredholm
  have hfr (s : unitInterval) : fredholmCondition (P s) := by
    rw [hop]; exact (C s).fredholm
  let path : Path (⟨_, (C 0).fredholm⟩ : Locus t.W t.Y) (⟨_, (C 1).fredholm⟩ : Locus t.W t.Y) :=
    { toFun := fun s => ⟨P s,hfr s⟩
      continuous_toFun := hP.subtype_mk _
      source' := Subtype.ext (hop 0)
      target' := Subtype.ext (hop 1) }
  let G : FloerDataFamily (D 0) (D 1) t.W t.Y (A 0).symm (B 0).symm (A 1).symm (B 1).symm P :=
    { weight := fun _ => δ'
      continuous_weight := continuous_const
      weight_zero := rfl
      weight_one := rfl
      R := F.R
      stage := st_lo
      path_zero := rfl
      map_zero := rfl
      path_one := rfl
      map_one := rfl
      minWeight := δ'
      minWeight_pos := hδ'
      minWeight_le := fun _ => le_rfl
      continuous_data := continuous_data_of_le_weight hmin _ F.continuous_data
        (fun s => (F.stage s).path.shrink (F.stage s).small F.minWeight_pos (F.minWeight_le s))
        (fun s => weighted_shrink (F.stage s).weighted (F.minWeight_le s))
      Ws := fun s => (topSl s).sl.W
      normedWs := fun s => (topSl s).sl.normedW
      spaceWs := fun s => (topSl s).sl.spaceW
      Ys := fun s => (topSl s).sl.Y
      normedYs := fun s => (topSl s).sl.normedY
      spaceYs := fun s => (topSl s).sl.spaceY
      src := fun s => (topSl s).sl.src
      tgt := fun s => (topSl s).sl.tgt
      op := fun s => (topSl s).sl.op
      models := fun s => (topSl s).sl.models
      Φ := fun s => (F.Φ s).trans (topSl s).M
      Ψ := fun s => (F.Ψ s).trans (topSl s).N
      srcTransport := fun s y =>
        scaleEquiv (expWeight (F.weight s - δ) y) (Real.exp_ne_zero _) (F.srcTransport s y)
      tgtTransport := fun s y =>
        scaleEquiv (expWeight (F.weight s - δ) y) (Real.exp_ne_zero _) (F.tgtTransport s y)
      srcTransport_zero := fun y => by
        ext v
        rw [scaleEquiv_apply, F.weight_zero, sub_self, expWeight_zero, one_smul, F.srcTransport_zero]
      tgtTransport_zero := fun y => by
        ext v
        rw [scaleEquiv_apply, F.weight_zero, sub_self, expWeight_zero, one_smul, F.tgtTransport_zero]
      continuous_srcTransport := fun x₁ x₂ => by
        have h := hcont_exp.continuousOn.smul (F.continuous_srcTransport x₁ x₂)
        refine h.congr fun z _ => ?_
        change floerFibreCoord x₁ x₂ (floerPoint (F.stage 0).map z.2)
            (floerPoint (F.stage z.1).map z.2)
            ((scaleEquiv (expWeight (F.weight z.1 - δ) z.2) (Real.exp_ne_zero _)
              (F.srcTransport z.1 z.2) : T.E ≃L[ℝ] T.E) : T.E →L[ℝ] T.E) = _
        rw [scaleEquiv_coe, floerFibreCoord_smul]
      continuous_tgtTransport := fun x₁ x₂ => by
        have h := hcont_exp.continuousOn.smul (F.continuous_tgtTransport x₁ x₂)
        refine h.congr fun z _ => ?_
        change floerFibreCoord x₁ x₂ (floerPoint (F.stage 0).map z.2)
            (floerPoint (F.stage z.1).map z.2)
            ((scaleEquiv (expWeight (F.weight z.1 - δ) z.2) (Real.exp_ne_zero _)
              (F.tgtTransport z.1 z.2) : T.E ≃L[ℝ] T.E) : T.E →L[ℝ] T.E) = _
        rw [scaleEquiv_coe, floerFibreCoord_smul]
      src_rep := fun s w ξ hξ => by
        have h1 : (F.src 0).rel (F.Φ 0 w) (mulAlong (δ' - F.weight 0) ξ) := by
          have hb := (topSl 0).M_bwd ((topSl 0).M (F.Φ 0 w)) ξ hξ
          rwa [(topSl 0).M.symm_apply_apply] at hb
        have h2 := F.src_rep s w _ h1
        have h3 := (topSl s).M_fwd (F.Φ s w) _ h2
        have hfun : mulAlong (F.weight s - δ')
            (fun y => F.srcTransport s y (mulAlong (δ' - F.weight 0) ξ y)) =
            fun y => scaleEquiv (expWeight (F.weight s - δ) y) (Real.exp_ne_zero _)
              (F.srcTransport s y) (ξ y) := by
          funext y
          rw [scaleEquiv_apply]
          simp only [mulAlong, map_smul, smul_smul, ← expWeight_add, F.weight_zero]
          have : F.weight s - δ' + (δ' - δ) = F.weight s - δ := by ring
          rw [this]
        rwa [hfun] at h3
      tgt_rep := fun s w η hη => by
        have h1 : (F.tgt 0).rel (F.Ψ 0 w) (mulForms (δ' - F.weight 0) η) := by
          have hb := (topSl 0).N_bwd ((topSl 0).N (F.Ψ 0 w)) η hη
          rwa [(topSl 0).N.symm_apply_apply] at hb
        have h2 := F.tgt_rep s w _ h1
        have h3 := (topSl s).N_fwd (F.Ψ s w) _ h2
        have hfun : mulForms (F.weight s - δ')
            (fun y => (F.tgtTransport s y : T.E →L[ℝ] T.E).comp (mulForms (δ' - F.weight 0) η y)) =
            fun y => ((scaleEquiv (expWeight (F.weight s - δ) y) (Real.exp_ne_zero _)
              (F.tgtTransport s y) : T.E ≃L[ℝ] T.E) : T.E →L[ℝ] T.E).comp (η y) := by
          funext y
          ext v
          rw [scaleEquiv_coe]
          simp only [mulForms, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
            map_smul, smul_smul, ← expWeight_add, F.weight_zero]
          have : F.weight s - δ' + (δ' - δ) = F.weight s - δ := by ring
          rw [this]
        rwa [hfun] at h3
      entry_rep := fun w ξ hξ => by change (D 0).src.rel (A 0 ((A 0).symm w)) ξ; simpa using hξ
      exit_rep := fun w η hη => by change (D 0).tgt.rel (B 0 ((B 0).symm w)) η; simpa using hη
      entry_rep' := fun w ξ hξ => by change (D 1).src.rel (A 1 ((A 1).symm w)) ξ; simpa using hξ
      exit_rep' := fun w η hη => by change (D 1).tgt.rel (B 1 ((B 1).symm w)) η; simpa using hη
      path_eq := hop }
  let t' : FloerTransport (D 0) (D 1) :=
    { W := t.W
      Y := t.Y
      entry := (A 0).symm
      exit := (B 0).symm
      entry' := (A 1).symm
      exit' := (B 1).symm
      conj := C 0
      conj' := C 1
      path := path
      geometric := ⟨G⟩ }
  exact ⟨_, _, t', G, ContinuousLinearEquiv.refl ℝ t.Y, fun _ => rfl, rfl,
    fun _ => rfl, fun _ => rfl, fun s v η h => (topSl s).N_fwd _ _ h⟩
end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end
noncomputable section
set_option maxHeartbeats 1000000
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

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

abbrev Form (T : FloerTarget) := PlaneCoord → (PlaneCoord →L[ℝ] T.E)

def Supported (R : ℝ) (η : unitInterval → Form T) : Prop :=
  ∀ s y, R ≤ |y 1| → η s y = 0

variable (F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))

def Carries (γ : unitInterval → unitInterval) (η : unitInterval → Form T) : Prop :=
  ∃ u : unitInterval → t.Y, Continuous u ∧
    ∀ s, (F.tgt (γ s)).rel (F.Ψ (γ s) (u s)) (η s)

def FixedCarries (D : FloerModelledDatum T p q k δ) (η : unitInterval → Form T) : Prop :=
  ∃ u : unitInterval → D.Y, Continuous u ∧ ∀ s, D.tgt.rel (u s) (η s)

private theorem fixed_scale (D : FloerModelledDatum T p q k δ)
    {η : unitInterval → Form T} {R : ℝ} (hs : Supported R η)
    (a : unitInterval → ℝ) (ha : Continuous a) (h : FixedCarries D η) :
    FixedCarries D (fun s y => expWeight (a s) y • η s y) := by
  obtain ⟨u,hu,hη⟩ := h
  obtain ⟨P,hP,hPr⟩ := exp_action D R
  let v : unitInterval → band D.tgt R := fun s => ⟨u s,η s,hη s,hs s⟩
  have hv : Continuous v := hu.subtype_mk _
  exact ⟨fun s => P (a s) (v s), continuous_subtype_val.comp ((hP.comp ha).clm_apply hv),
    fun s => hPr _ _ _ (hη s)⟩

theorem fixed_scale_iff (D : FloerModelledDatum T p q k δ)
    {η : unitInterval → Form T} {R : ℝ} (hs : Supported R η)
    (a : unitInterval → ℝ) (ha : Continuous a) :
    FixedCarries D (fun s y => expWeight (a s) y • η s y) ↔ FixedCarries D η := by
  refine ⟨fun h => ?_, fixed_scale D hs a ha⟩
  have hs' : Supported R (fun s y => expWeight (a s) y • η s y) :=
    fun s y hy => (congrArg (expWeight (a s) y • ·) (hs s y hy)).trans (smul_zero _)
  have hn := fixed_scale D hs' (fun s => - a s) ha.neg h
  simpa only [expWeight, smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
    one_smul] using hn

theorem lower_iff {δ' : ℝ} (hδ' : 0 < δ') (hmin : δ' ≤ F.minWeight) :
    ∃ (a b : FloerModelledDatum T p q k δ') (u : FloerTransport a b)
      (G : FloerDataFamily a b u.W u.Y u.entry u.exit u.entry' u.exit' (fun s => (u.path s).1)),
      (∀ s, G.weight s = δ') ∧ G.minWeight = δ' ∧
      (∀ s, (G.stage s).path = (F.stage s).path) ∧
      (∀ s, (G.stage s).map = (F.stage s).map) ∧
      (∀ γ η, Carries F γ η ↔ Carries G γ
        (fun s y => expWeight (F.weight (γ s) - δ') y • η s y)) := by
  obtain ⟨a,b,u,G,e,hw,hm,hp,hmap,he⟩ := lower_transport F hδ' hmin
  refine ⟨a,b,u,G,hw,hm,hp,hmap,fun γ η => ⟨?_,?_⟩⟩
  · rintro ⟨v,hv,hη⟩
    exact ⟨fun s => e (v s),e.continuous.comp hv,fun s => he _ _ _ (hη s)⟩
  · rintro ⟨v,hv,hη⟩
    refine ⟨fun s => e.symm (v s),e.symm.continuous.comp hv,fun s => ?_⟩
    obtain ⟨ζ,hζ⟩ := (F.tgt (γ s)).isRealization.exists_rep (F.Ψ (γ s) (e.symm (v s)))
    have h := he _ _ _ hζ
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    refine targetModel_rel_of_ae _ hζ ?_
    filter_upwards [targetModel_rel_ae_eq _ h (hη s)] with y hy
    exact (smul_right_injective _ (Real.exp_ne_zero _)) hy

theorem untransport (a : unitInterval) {v : t.Y} {η : Form T}
    (hη : (F.tgt a).rel (F.Ψ a v) η) :
    (F.tgt 0).rel (F.Ψ 0 v)
      (fun y => (F.tgtTransport a y).symm.toContinuousLinearMap.comp (η y)) := by
  obtain ⟨ζ,hζ⟩ := (F.tgt 0).isRealization.exists_rep (F.Ψ 0 v)
  refine targetModel_rel_of_ae _ hζ ?_
  filter_upwards [targetModel_rel_ae_eq _ (F.tgt_rep a _ _ hζ) hη] with y hy
  ext w
  rw [← hy]
  exact ((F.tgtTransport a y).symm_apply_apply (ζ y w)).symm

variable {u : FloerTransport m n}
  (G : FloerDataFamily m n u.W u.Y u.entry u.exit u.entry' u.exit' (fun s => (u.path s).1))

theorem same_carries (hw : ∀ s, F.weight s = δ) (hw' : ∀ s, G.weight s = δ)
    (hp : ∀ s, (F.stage s).path = (G.stage s).path)
    (hm : ∀ s, (F.stage s).map = (G.stage s).map)
    {R : ℝ} {η : unitInterval → Form T} (hs : Supported R η) (h : Carries F id η) :
    Carries G id η := by
  let C := buildSameStageComparison t u F G hw hw' (fun s => ⟨hp s,hm s⟩)
  obtain ⟨v,hv,hv'⟩ := h
  refine ⟨fun s => C.B s (v s),comparison_moving C hm R hv ?_, fun s => ?_⟩
  · intro s
    refine ⟨_,untransport F s (hv' s),fun y hy => ?_⟩
    rw [hs s y hy,ContinuousLinearMap.comp_zero]
  · have e : G.Ψ s (C.B s (v s)) = C.f s (F.Ψ s (v s)) := (G.Ψ s).apply_symm_apply _
    change (G.tgt s).rel (G.Ψ s (C.B s (v s))) (η s)
    rw [e]
    exact C.f_rep s _ _ (hv' s)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end

noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.WeightLower
open Set Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Weight
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold ContDiff

open MeasureTheory Filter Topology Set Metric
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
  (fromCoords_toCoords)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear

/-! Uniqueness for exactly the same input. In contrast with the more general result
in TripleGluingAnalytic, the same pair of weak jets suffices. -/
theorem floerWeakEquation_unique_ae {X : FloerCylinderInput} (C : FloerConnectionData X)
    {dimE : ℕ} (frE : X.target.E ≃L[ℝ] (Fin dimE → ℝ))
    {ξ : FloerAlong X} {η₁ η₂ : FloerForms X}
    (h1 : FloerWeakEquation C .trajectory ξ η₁)
    (h2 : FloerWeakEquation C .trajectory ξ η₂) :
    AEEqOnPlane η₁ η₂ := by
  letI := X.target.σ.manifold
  letI := X.target.σ.finite
  have hloc : ∀ y₀ : PlaneCoord, ∃ r : ℝ, 0 < r ∧
      ∀ᵐ y ∂volume.restrict (ball y₀ r), η₁ y = η₂ y := by
    intro y₀
    let base : X.target.M := X.liftMap y₀
    have hopen : IsOpen (X.liftMap ⁻¹' (extChartAt X.target.I base).source) :=
      (isOpen_extChartAt_source base).preimage (Tube.outward_cont X.map true)
    have hmem : y₀ ∈ X.liftMap ⁻¹' (extChartAt X.target.I base).source := mem_extChartAt_source base
    obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.mp hopen y₀ hmem
    let r : ℝ := r₁ / 2
    have hr : 0 < r := by positivity
    let P : FloerPatch X :=
      { base := base
        dim := dimE
        frame := frE
        region := ball y₀ r
        isOpen_region := isOpen_ball
        isCompact_closure :=
          (isCompact_closedBall y₀ r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
        inPatch := fun y hy => by
          have hcl : y ∈ closedBall y₀ r := closure_ball_subset_closedBall hy
          exact hball (mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hcl) (by dsimp only [r]; linarith))) }
    obtain ⟨⟨U₁, V₁, hjet₁⟩, hform₁⟩ := h1 P
    have hform₂ := (h2 P).2
    refine ⟨r,hr,?_⟩
    filter_upwards [hform₁ U₁ V₁ hjet₁, hform₂ U₁ V₁ hjet₁,
      ae_restrict_mem isOpen_ball.measurableSet] with y hf1 hf2 hyB
    refine ContinuousLinearMap.ext fun v => ?_
    have htc : X.toCoords P.base (X.liftMap y) (η₁ y v) =
        X.toCoords P.base (X.liftMap y) (η₂ y v) := by
      rw [hf1 v, hf2 v]
    have hsrc : X.liftMap y ∈ (chartAt X.target.B P.base).source := by
      simpa only [FloerCylinderInput.localChart, extChartAt_source] using P.inPatch (subset_closure hyB)
    calc η₁ y v
        = X.fromCoords P.base (X.localMap P.base (floerTS y))
            (X.toCoords P.base (X.liftMap y) (η₁ y v)) :=
          (fromCoords_toCoords X P.base hsrc (η₁ y v)).symm
      _ = X.fromCoords P.base (X.localMap P.base (floerTS y))
            (X.toCoords P.base (X.liftMap y) (η₂ y v)) :=
          congrArg (X.fromCoords P.base (X.localMap P.base (floerTS y))) htc
      _ = η₂ y v := fromCoords_toCoords X P.base hsrc (η₂ y v)
  choose rad hrad hball_ae using hloc
  have hcov : (Set.univ : Set PlaneCoord) ⊆ ⋃ y₀ : PlaneCoord, ball y₀ (rad y₀) := fun y _ =>
    Set.mem_iUnion.mpr ⟨y, mem_ball_self (hrad y)⟩
  haveI : SecondCountableTopology PlaneCoord :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isInducing.secondCountableTopology
  obtain ⟨s, hs_cnt, hscov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun y₀ => ball y₀ (rad y₀)) (fun _ => isOpen_ball)
  have h1 : ∀ y₀ ∈ s, ∀ᵐ y : PlaneCoord, y ∈ ball y₀ (rad y₀) → η₁ y = η₂ y :=
    fun y₀ _ => (ae_restrict_iff' isOpen_ball.measurableSet).mp (hball_ae y₀)
  filter_upwards [(ae_ball_iff hs_cnt).mpr h1] with y hy
  have hyU : y ∈ ⋃ y₀ ∈ s, ball y₀ (rad y₀) := (hcov.trans hscov.symm.subset) (Set.mem_univ y)
  obtain ⟨y₀, hy₀s, hyb⟩ := Set.mem_iUnion₂.mp hyU
  exact hy y₀ hy₀s hyb

private def collarComm {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (M0W M1W : W →L[ℝ] W) (M0Y M1Y : Y →L[ℝ] Y) (P : W →L[ℝ] Y) : W →L[ℝ] Y :=
  M1Y.comp (P.comp M0W - M0Y.comp P) - M0Y.comp (P.comp M1W - M1Y.comp P)

private theorem continuous_collarComm {X : Type*} {W Y : Type} [TopologicalSpace X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (M0W M1W : W →L[ℝ] W) (M0Y M1Y : Y →L[ℝ] Y) {P : X → (W →L[ℝ] Y)} (hP : Continuous P) :
    Continuous (fun x => collarComm M0W M1W M0Y M1Y (P x)) := by
  unfold collarComm
  have hL : ∀ (A : Y →L[ℝ] Y) (f : X → (W →L[ℝ] Y)), Continuous f →
      Continuous (fun x => A.comp (f x)) := by
    intro A f hf
    have hcont : Continuous (fun B : W →L[ℝ] Y => A.comp B) := by
      refine Metric.continuous_iff.2 fun B₀ ε hε => ?_
      have hA : 0 < ‖A‖ + 1 := by linarith [norm_nonneg A]
      refine ⟨ε / (‖A‖ + 1), div_pos hε hA, fun B hB => ?_⟩
      rw [dist_eq_norm, ← ContinuousLinearMap.comp_sub]
      rw [dist_eq_norm] at hB
      calc ‖A.comp (B - B₀)‖
          ≤ ‖A‖ * ‖B - B₀‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖A‖ + 1) * ‖B - B₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (‖A‖ + 1) * (ε / (‖A‖ + 1)) := mul_lt_mul_of_pos_left hB hA
        _ = ε := mul_div_cancel₀ ε hA.ne'
    exact hcont.comp hf
  have hR : ∀ (B : W →L[ℝ] W), Continuous (fun x => (P x).comp B) := by
    intro B
    have hcont : Continuous (fun A : W →L[ℝ] Y => A.comp B) := by
      refine Metric.continuous_iff.2 fun A₀ ε hε => ?_
      have hB : 0 < ‖B‖ + 1 := by linarith [norm_nonneg B]
      refine ⟨ε / (‖B‖ + 1), div_pos hε hB, fun A hA => ?_⟩
      rw [dist_eq_norm, ← ContinuousLinearMap.sub_comp]
      rw [dist_eq_norm] at hA
      calc ‖(A - A₀).comp B‖
          ≤ ‖A - A₀‖ * ‖B‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖A - A₀‖ * (‖B‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < (ε / (‖B‖ + 1)) * (‖B‖ + 1) := mul_lt_mul_of_pos_right hA hB
        _ = ε := div_mul_cancel₀ ε hB.ne'
    exact hcont.comp hP
  exact (hL M1Y _ ((hR M0W).sub (hL M0Y P hP))).sub (hL M0Y _ ((hR M1W).sub (hL M1Y P hP)))

private theorem comm_trig {x : FloerOperatorDatum} (C : FloerConnectionData x.raw)
    {d : ℕ} (e : x.raw.target.E ≃L[ℝ] (Fin d → ℝ))
    {ξ : FloerAlong x.raw} {η τ : FloerForms x.raw} (n : ℕ)
    (hξ : x.raw.IsLocalSobolev x.raw.k ξ) (h : FloerWeakEquation C .trajectory ξ η)
    (hτ : FloerWeakEquation C .trajectory (mulTrigAlong n ξ) τ) :
    ∀ᵐ y ∂volume, τ y - trigWeight n y • η y =
      trigWeight (n + 1) y • commForm x.raw absSmooth ξ y := by
  let ψ := trig n ∘ absSmooth
  have hw := floerWeakEquation_shiftCutoff (x_a := x) (x_b := x) rfl C C 0
    (ψ := ψ) ((contDiff_trig n).comp contDiff_absSmooth) isOpen_univ (subset_univ _)
    (fun s _ => by rw [sub_zero]; exact ⟨HEq.rfl, HEq.rfl, fun _ => HEq.rfl⟩) hξ le_rfl h
  have hz : (!₂[0, (0 : ℝ)] : PlaneCoord) = 0 := by ext i; fin_cases i <;> simp
  simp only [hz, sub_zero] at hw
  filter_upwards [floerWeakEquation_unique_ae C e hτ hw] with y hy
  have hd : deriv ψ (y 1) = trigWeight (n+1) y * deriv absSmooth (y 1) :=
    ((hasDerivAt_trig n (absSmooth (y 1))).comp (y 1)
      (contDiff_absSmooth.differentiable (by simp) (y 1)).hasDerivAt).deriv
  change τ y = trigWeight n y • η y + commForm x.raw ψ ξ y at hy
  rw [hy, add_sub_cancel_left]
  simp only [commForm, hd, smul_smul, mul_div_assoc]

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  (D : FloerModelledDatum T p q k δ)
  {R : ℕ} (X : unitInterval → FloerStage T p q k δ R)
  (σ : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E))

def push (σ : PlaneCoord → (T.E ≃L[ℝ] T.E)) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) :
    PlaneCoord → (PlaneCoord →L[ℝ] T.E) :=
  fun y => (σ y).toContinuousLinearMap.comp (η y)

/-- Realization of the physical operator family on fixed spaces. -/
def RealizesOp (A : unitInterval → (D.W →L[ℝ] D.Y)) : Prop :=
  ∀ s, ∃ C : FloerConnectionData (X s).includeData.1.raw,
    ∀ w ξ η, D.src.rel w ξ → D.tgt.rel (A s w) η →
      (X s).includeData.1.raw.IsLocalSobolev k ξ ∧
      FloerWeakEquation C .trajectory ξ (push (σ s) η)

theorem exists_comm
    (A : unitInterval → (D.W →L[ℝ] D.Y)) (hc : Continuous A) (h : RealizesOp D X σ A) :
    ∃ K : unitInterval → (D.W →L[ℝ] D.Y), Continuous K ∧
      ∀ s w ξ η, D.src.rel w ξ → D.tgt.rel (K s w) η →
        AEEqOnPlane (push (σ s) η) (commForm (X s).includeData.1.raw absSmooth ξ) := by
  haveI := D.completeW
  haveI := D.completeY
  obtain ⟨U,hU⟩ := source_trig_clm 0 D.src
  obtain ⟨V,hV⟩ := source_trig_clm 1 D.src
  obtain ⟨M,hM⟩ := target_trig_clm 0 D.tgt
  obtain ⟨N,hN⟩ := target_trig_clm 1 D.tgt
  let K s := collarComm U V M N (A s)
  refine ⟨K, continuous_collarComm U V M N hc, ?_⟩
  intro s w ξ η hξ hη
  obtain ⟨C,hC⟩ := h s
  obtain ⟨θ,hθ⟩ := D.tgt.isRealization.exists_rep (A s w)
  obtain ⟨θ₀,hθ₀⟩ := D.tgt.isRealization.exists_rep (A s (U w))
  obtain ⟨θ₁,hθ₁⟩ := D.tgt.isRealization.exists_rep (A s (V w))
  have h0 := hN _ _ (FloerOperatorBound.target_sub D.tgt hθ₀ (hM _ _ hθ))
  have h1 := hM _ _ (FloerOperatorBound.target_sub D.tgt hθ₁ (hN _ _ hθ))
  have h2 := FloerOperatorBound.target_sub D.tgt h0 h1
  obtain ⟨hmem,hw⟩ := hC w ξ θ hξ hθ
  let e := ((D.src.choice.tube true).frame (0 : FloerTime)).symm
  have he₀ := comm_trig (x := (X s).includeData.1) C e 0 hmem hw
    (hC _ _ θ₀ (hU _ _ hξ) hθ₀).2
  have he₁ := comm_trig (x := (X s).includeData.1) C e 1 hmem hw
    (hC _ _ θ₁ (hV _ _ hξ) hθ₁).2
  filter_upwards [targetModel_rel_ae_eq D.tgt hη h2, he₀, he₁] with y hy h0y h1y
  calc
    push (σ s) η y =
        trigWeight 1 y • (push (σ s) θ₀ y - trigWeight 0 y • push (σ s) θ y) -
        trigWeight 0 y • (push (σ s) θ₁ y - trigWeight 1 y • push (σ s) θ y) := by
      change η y =
        trigWeight 1 y • (θ₀ y - trigWeight 0 y • θ y) -
        trigWeight 0 y • (θ₁ y - trigWeight 1 y • θ y) at hy
      have e : ∀ (α β θ : PlaneCoord →L[ℝ] T.E) (L : T.E →L[ℝ] T.E) (a b : ℝ),
          L.comp (a • (α - b • θ) - b • (β - a • θ)) =
            a • (L.comp α - b • L.comp θ) - b • (L.comp β - a • L.comp θ) := by
        intro α β θ L a b
        ext v
        simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.smul_apply,_root_.map_sub,_root_.map_smul]
      unfold push
      rw [hy]
      exact e (θ₀ y) (θ₁ y) (θ y) (σ s y).toContinuousLinearMap (trigWeight 1 y) (trigWeight 0 y)
    _ = _ := by
      rw [h0y,h1y,show (0:ℕ)+1=1 from rfl,show (1:ℕ)+1=2 from rfl,trigWeight_two,
        smul_smul,smul_smul,← sub_smul]
      rw [show trigWeight 1 y * trigWeight 1 y - trigWeight 0 y * -trigWeight 0 y = 1 by
        nlinarith [trigWeight_sq_add y],one_smul]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end


noncomputable section
set_option maxHeartbeats 5000000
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

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy

def pull (σ : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E)) (η : unitInterval → Form T) :
    unitInterval → Form T :=
  fun s y => (σ s y).symm.toContinuousLinearMap.comp (η s y)

theorem pull_supported (σ : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E))
    {R : ℝ} {η : unitInterval → Form T} (hs : Supported R η) : Supported R (pull σ η) := by
  intro s y hy
  simp only [pull, hs s y hy, ContinuousLinearMap.comp_zero]

variable (F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))

def frameAt (T : FloerTarget) (P Q : AlmostComplexStructure T.I T.M) (x : T.M) :
    T.E →L[ℝ] T.E :=
  let J₀ : T.E →L[ℝ] T.E := P.endo x
  let J : T.E →L[ℝ] T.E := Q.endo x
  (1/2 : ℝ) • (ContinuousLinearMap.id ℝ T.E - J.comp J₀)

def standardMatrix (a s : unitInterval) (y : PlaneCoord) : T.E →L[ℝ] T.E :=
  frameAt T ((F.stage a).path.J (y 1)) ((F.stage s).path.J (y 1))
    (floerPoint (F.stage a).map y)

private theorem path_comp (s : unitInterval) (w : t.W) :
    F.Ψ s ((t.path s).val w) = F.op s (F.Φ s w) := by
  have hp := congrArg (fun L : t.W →L[ℝ] t.Y => L w) (F.path_eq s)
  change (t.path s).val w = (F.Ψ s).symm (F.op s (F.Φ s w)) at hp
  rw [hp, (F.Ψ s).apply_symm_apply]

def HasOperators (γ : unitInterval → unitInterval)
    {d : ℝ} (D : FloerModelledDatum T p q k d)
    (σ : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E)) : Prop :=
  ∃ (R : ℕ) (X : unitInterval → FloerStage T p q k d R)
    (A : unitInterval → (D.W →L[ℝ] D.Y)),
    (∀ s, (X s).path = (F.stage (γ s)).path) ∧
    (∀ s, (X s).map = (F.stage (γ s)).map) ∧
    Continuous A ∧ RealizesOp D X σ A

def HasView (δ₀ : ℝ) (γ : unitInterval → unitInterval) : Prop :=
  ∃ (d : ℝ) (D : FloerModelledDatum T p q k d)
    (σ : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E)),
    d = δ₀ ∧ D.stage.path = (F.stage (γ 0)).path ∧ D.stage.map = (F.stage (γ 0)).map ∧
    (∀ s y, (σ s y).toContinuousLinearMap = standardMatrix F (γ 0) (γ s) y) ∧
    HasOperators F γ D σ ∧
    (∀ R η, Supported R η → (Carries F γ η ↔ FixedCarries D (pull σ η)))

private def restage (a s : unitInterval) (h : F.weight s = F.weight a) :
    FloerStage T p q k (F.weight a) F.R :=
  { path := (F.stage s).path
    small := (F.stage s).path.shrink (F.stage s).small (F.stage a).small.2.1 h.ge
    map := (F.stage s).map
    weighted := weighted_shrink (F.stage s).weighted h.ge
    left := (F.stage s).left
    right := (F.stage s).right }

theorem constant_view (hw : ∀ s, F.weight s = δ) (hmin : F.minWeight = δ)
    (hc : ∀ s u, (F.stage s).map = (F.stage u).map) (a : unitInterval) :
    ∃ U ∈ 𝓝 a, ∀ γ : unitInterval → unitInterval, Continuous γ → γ 0 = a →
      γ 1 = γ 0 → (∀ s, γ s ∈ U) → HasView F δ γ := by
  let f := fun s => restage F a s ((hw s).trans (hw a).symm)
  letI : TopologicalSpace (FloerStage T p q k (F.weight a) F.R) :=
    FloerStage.standard T p q k (F.weight a) F.R
  letI : TopologicalSpace (FloerParameterFiber T p q k (F.weight a)) :=
    FloerOperatorTopology T p q k (F.weight a)
  have hf : Continuous f := by
    apply continuous_induced_rng.mpr
    have h := F.continuous_data
    rw [hmin.trans (hw a).symm] at h
    exact h
  let D₀ := datum t F a
  obtain ⟨V,hV,ha,⟨g⟩⟩ := Trivialization.proved T p q k (F.weight a) D₀.stage.includeData
  have hfa : (f a).includeData = D₀.stage.includeData :=
    includeData_eq_of_path_map _ _ rfl rfl
  have hop : IsOpen ((fun s => (f s).includeData) ⁻¹' V) :=
    hV.preimage (FloerStage.continuous_includeData.comp hf)
  refine ⟨_, hop.mem_nhds (show (f a).includeData ∈ V from hfa.symm ▸ ha), ?_⟩
  intro γ hγ h0 he hVγ
  subst a
  let td := mkTrivOpData D₀.stage V hV ha g
  let vm := mkVertexInTriv td D₀ ha
  let ψ : unitInterval → FloerStage T p q k (F.weight (γ 0)) F.R := fun s => f (γ s)
  have hψ : Continuous ψ := hf.comp hγ
  have hv : ∀ s, (ψ s).includeData ∈ V := hVγ
  have hp1 : (ψ 1).path = D₀.stage.path := by
    change (F.stage (γ 1)).path = (F.stage (γ 0)).path
    rw [he]
  have hm1 : (ψ 1).map = D₀.stage.map := hc (γ 1) (γ 0)
  let ρ := localEdgeTransport td vm vm ψ hψ hv rfl rfl hp1 hm1
  let H : FloerDataFamily D₀ D₀ ρ.W ρ.Y ρ.entry ρ.exit ρ.entry' ρ.exit' (fun s => (ρ.path s).1) :=
    localEdgeFamily td vm vm ψ hψ hv rfl rfl hp1 hm1
  let τ := loopTransport F γ hγ he
  let K : FloerDataFamily D₀ D₀ τ.W τ.Y τ.entry τ.exit τ.entry' τ.exit' (fun s => (τ.path s).1) :=
    loopFamily F γ hγ he
  have hK : ∀ s, K.weight s = F.weight (γ 0) := fun s => (hw (γ s)).trans (hw (γ 0)).symm
  have hH : ∀ s, H.weight s = F.weight (γ 0) := fun _ => rfl
  obtain ⟨_,_,A,hA,hfr⟩ := FloerDerivative.onModels D₀.stage.includeData.1 g.W g.Y
    g.toTrivialization.srcRef g.toTrivialization.tgtRef
  let D : FloerModelledDatum T p q k (F.weight (γ 0)) :=
    { R := F.R
      stage := D₀.stage
      W := g.W
      Y := g.Y
      completeW := g.completeW
      completeY := g.completeY
      src := g.toTrivialization.srcRef
      tgt := g.toTrivialization.tgtRef
      op := A
      models := hA
      fredholm := hfr }
  let β : unitInterval → V := fun s => ⟨(ψ s).includeData,hv s⟩
  let σ : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E) :=
    fun s y => g.toTrivialization.tgtTransport (β s) y
  refine ⟨_, D, σ, hw _, rfl, rfl, ?_, ?_, fun R η hs => ?_⟩
  · intro s y
    have hσ : (σ s y).toContinuousLinearMap =
        g.transport.complexMap ((F.stage (γ 0)).path.J (y 1)) ((F.stage (γ s)).path.J (y 1))
          (floerPoint (F.stage (γ 0)).map y) (floerPoint (F.stage (γ s)).map y) := by
      ext v
      exact g.tgtTransport_eq (β s) y v
    rw [hσ,hc (γ s) (γ 0)]
    simp only [FloerRealTransport.complexMap, g.transport.map_diag,
      ContinuousLinearMap.id_comp, standardMatrix, frameAt]
  · refine ⟨F.R,ψ,(fun s => (ρ.path s).1),fun _ => rfl,fun _ => rfl,
      continuous_subtype_val.comp ρ.path.continuous,?_⟩
    intro s
    obtain ⟨C⟩ := (H.models s).1
    refine ⟨C,fun w ξ η hξ hη => ?_⟩
    have hs : (H.src s).rel (H.Φ s w) ξ := by
      have eq : (fun y => g.toTrivialization.srcTransport (β s) y (ξ y)) = ξ := by
        funext y
        have hmap : g.toTrivialization.srcTransport (β s) y (ξ y) =
            g.transport.map (floerPoint (F.stage (γ 0)).map y)
              (floerPoint (F.stage (γ s)).map y) (ξ y) :=
          g.srcTransport_eq (β s) y (ξ y)
        rw [hc (γ s) (γ 0),g.transport.map_diag] at hmap
        exact hmap
      have hi := g.toTrivialization.src_rep (β s) w ξ hξ
      change (H.src s).rel (H.Φ s w)
        (fun y => g.toTrivialization.srcTransport (β s) y (ξ y)) at hi
      rw [eq] at hi
      exact hi
    have ht : (H.tgt s).rel (H.Ψ s ((ρ.path s).1 w)) (push (σ s) η) :=
      g.toTrivialization.tgt_rep (β s) _ η hη
    have ht' : (H.tgt s).rel (H.op s (H.Φ s w)) (push (σ s) η) :=
      (path_comp H s w) ▸ ht
    exact ⟨((H.src s).isRealization.rep_mem _ _ hs).2.1, (H.models s).weak C hs ht'⟩
  · have heq : Carries F γ η ↔ Carries H id η :=
      ⟨same_carries K H hK hH (fun _ => rfl) (fun _ => rfl) hs,
       same_carries H K hH hK (fun _ => rfl) (fun _ => rfl) hs⟩
    rw [heq]
    constructor
    · rintro ⟨u,hu,hη⟩
      refine ⟨u,hu,fun s => ?_⟩
      obtain ⟨ζ,hζ⟩ := D.tgt.isRealization.exists_rep (u s)
      have ht := g.toTrivialization.tgt_rep (β s) (u s) _ hζ
      refine targetModel_rel_of_ae D.tgt hζ ?_
      filter_upwards [targetModel_rel_ae_eq _ ht (hη s)] with y hy
      ext w
      change ζ y w = (σ s y).symm (η s y w)
      rw [← hy]
      exact ((σ s y).symm_apply_apply _).symm
    · rintro ⟨u,hu,hη⟩
      refine ⟨u,hu,fun s => ?_⟩
      have ht := g.toTrivialization.tgt_rep (β s) (u s) _ (hη s)
      refine targetModel_rel_of_ae _ ht ?_
      filter_upwards with y
      ext w
      exact (σ s y).apply_symm_apply _


theorem regular_view {δ₀ : ℝ} (hδ : 0 < δ₀) (hle : δ₀ ≤ F.minWeight)
    (hc : ∀ s u, (F.stage s).map = (F.stage u).map) (a : unitInterval) :
    ∃ U ∈ 𝓝 a, ∀ γ : unitInterval → unitInterval, Continuous γ → γ 0 = a →
      γ 1 = γ 0 → (∀ s, γ s ∈ U) → HasView F δ₀ γ := by
  obtain ⟨a',b',u,G,hw,hmin,hp,hm,hl⟩ := lower_iff F hδ hle
  obtain ⟨U,hU,hview⟩ := constant_view G hw hmin
    (fun s v => (hm s).trans ((hc s v).trans (hm v).symm)) a
  refine ⟨U,hU,fun γ hγ h0 he hγU => ?_⟩
  obtain ⟨d,D,σ,hd,hD,hD',hσ,hops,hiff⟩ := hview γ hγ h0 he hγU
  refine ⟨d,D,σ,hd,hD.trans (hp _),hD'.trans (hm _),?_,?_,fun R η hs => ?_⟩
  · intro s y
    rw [hσ]
    simp only [standardMatrix,hp,hm]
  · obtain ⟨R,X,A,hX,hX',hA,hops⟩ := hops
    exact ⟨R,X,A,fun s => (hX s).trans (hp _),fun s => (hX' s).trans (hm _),hA,hops⟩
  · let b := fun s => F.weight (γ s) - δ₀
    have hb : Continuous b := (F.continuous_weight.comp hγ).sub continuous_const
    let θ : unitInterval → Form T := fun s y => expWeight (b s) y • η s y
    have hθ : Supported R θ := fun s y hy => by
      simp only [θ,hs s y hy, smul_zero]
    have e : pull σ θ = fun s y => expWeight (b s) y • pull σ η s y := by
      funext s y
      ext v
      simp only [pull,θ,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,_root_.map_smul]
    exact (hl γ η).trans ((hiff R θ hθ).trans (by
      rw [e]; exact fixed_scale_iff D (pull_supported σ hs) b hb))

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
private theorem shifted_general {p' q' : FloerEnd T} {δ' : ℝ} {R' : ℕ}
    (m : FloerModelledDatum T p q k δ) (b : FloerStage T p' q' k δ' R')
    (c : FloerNormChoice b.includeData.1.raw) (hw : δ = δ')
    (v : PlaneCoord) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
    (hη : η ∈ m.tgt.choice.targetCarrier) (R : ℝ) (hs : ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0)
    (O : Set PlaneCoord) (ho : IsOpen O)
    (hc : ∀ y : PlaneCoord, |(y + v) 1| ≤ R → y ∈ O)
    (hj : ∀ y ∈ O, b.path.J (y 1) = m.stage.path.J (y 1 + v 1))
    (hu : ∀ y ∈ O, b.includeData.1.raw.liftMap y = m.stage.includeData.1.raw.liftMap (y + v)) :
    (fun y : PlaneCoord => η (y + v)) ∈ c.targetCarrier := by
  subst δ'
  refine Associativity.TripleGeom.shifted_mem_targetCarrier_stage m b c v η hη R hs
    O {y | R < |(y + v) 1|} ho ?_ ?_ (fun y hy => hs _ (le_of_lt hy)) hj hu
  · exact isOpen_lt continuous_const (by fun_prop)
  · intro y
    exact (lt_or_ge R |(y + v) 1|).imp id (hc y)

variable {p' q' : FloerEnd T}
  {m' n' : FloerModelledDatum T p' q' k δ} {t' : FloerTransport m' n'}
  (F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))
  (G : FloerDataFamily m' n' t'.W t'.Y t'.entry t'.exit t'.entry' t'.exit' (fun s => (t'.path s).1))

theorem shift_view {γ : unitInterval → unitInterval} {δ₀ : ℝ}
    (hF : HasView F δ₀ γ) (hG : HasView G δ₀ γ)
    (v : PlaneCoord) {R : ℝ} (O : Set PlaneCoord) (ho : IsOpen O)
    (hc : ∀ y : PlaneCoord, |(y + v) 1| ≤ R → y ∈ O)
    (hj : ∀ s y, y ∈ O → (G.stage s).path.J (y 1) = (F.stage s).path.J (y 1 + v 1))
    (hu : ∀ s y, y ∈ O → floerPoint (G.stage s).map y = floerPoint (F.stage s).map (y + v))
    {η : unitInterval → Form T} (hs : Supported R η) (h : Carries F γ η) :
    Carries G γ (fun s y => η s (y + v)) := by
  obtain ⟨d,D,σ,hd,hDp,hDu,hσ,_,h₁⟩ := hF
  obtain ⟨e,E,τ,he,hEp,hEu,hτ,_,h₂⟩ := hG
  have hsu : Supported (R + |v 1|) (fun s y => η s (y + v)) := by
    intro s y hy
    apply hs
    change R ≤ |y 1 + v 1|
    have ht := abs_sub (y 1 + v 1) (v 1)
    rw [add_sub_cancel_right] at ht
    linarith
  apply (h₂ _ _ hsu).mpr
  obtain ⟨u,hu',hη⟩ := (h₁ _ _ hs).mp h
  have hs' := pull_supported σ hs
  have hshift : ∀ α : Form T, α ∈ D.tgt.choice.targetCarrier →
      (∀ y : PlaneCoord, R ≤ |y 1| → α y = 0) →
      (fun y => (1 : ℝ) • α (y + v)) ∈ E.tgt.choice.targetCarrier := by
    intro α hα hR
    simp only [one_smul]
    refine shifted_general D E.stage E.tgt.choice (hd.trans he.symm) v α hα R hR O ho hc ?_ ?_
    · intro y hy
      rw [hEp,hDp]
      exact hj _ _ hy
    · intro y hy
      change floerPoint E.stage.map y = floerPoint D.stage.map (y + v)
      rw [hEu,hDu]
      exact hu _ _ hy
  obtain ⟨A,hA⟩ := band_transform D E R v (fun _ => 1) hshift
  let w : unitInterval → band D.tgt R := fun s => ⟨u s,_,hη s,hs' s⟩
  have hw : Continuous w := hu'.subtype_mk _
  refine ⟨fun s => A (w s),A.continuous.comp hw,fun s => ?_⟩
  refine targetModel_rel_of_ae _ (hA (w s) _ (hη s)) ?_
  filter_upwards with y
  by_cases hy : y ∈ O
  · have heq : τ s y = σ s (y + v) := by
      ext w
      change (τ s y).toContinuousLinearMap w = (σ s (y+v)).toContinuousLinearMap w
      rw [hτ,hσ]
      have hv : (y+v) 1 = y 1 + v 1 := rfl
      simp only [standardMatrix,hj _ y hy,hu _ y hy,hv]
    simp only [one_smul,pull,heq]
  · have hzero := hs s (y + v) ((lt_of_not_ge (mt (hc y) hy)).le)
    simp only [one_smul,pull,hzero,ContinuousLinearMap.comp_zero]

theorem moving_shift
    (hF : ∀ s u, (F.stage s).map = (F.stage u).map)
    (hG : ∀ s u, (G.stage s).map = (G.stage u).map)
    (v : PlaneCoord) {R : ℝ} (O : Set PlaneCoord) (ho : IsOpen O)
    (hc : ∀ y : PlaneCoord, |(y + v) 1| ≤ R → y ∈ O)
    (hj : ∀ s y, y ∈ O → (G.stage s).path.J (y 1) = (F.stage s).path.J (y 1 + v 1))
    (hu : ∀ s y, y ∈ O → floerPoint (G.stage s).map y = floerPoint (F.stage s).map (y + v))
    {η : unitInterval → Form T} (hs : Supported R η) (h : Carries F id η) :
    Carries G id (fun s y => η s (y + v)) := by
  let δ₀ := min F.minWeight G.minWeight
  have hδ : 0 < δ₀ := lt_min F.minWeight_pos G.minWeight_pos
  have hloc : ∀ a : unitInterval, ∃ w : unitInterval → t'.Y, Continuous w ∧
      ∀ᶠ s in 𝓝 a, (G.tgt s).rel (G.Ψ s (w s)) (fun y => η s (y + v)) := by
    intro a
    obtain ⟨U,hU,h₁⟩ := regular_view F hδ (min_le_left _ _) hF a
    obtain ⟨V,hV,h₂⟩ := regular_view G hδ (min_le_right _ _) hG a
    obtain ⟨γ,hγ,h0,he,hUV,σ,hσ,hid⟩ := localize a (inter_mem hU hV)
    obtain ⟨u,hu',hu''⟩ := h
    have h' : Carries F γ (η ∘ γ) := ⟨u ∘ γ,hu'.comp hγ,fun s => hu'' _⟩
    obtain ⟨w,hw,hw'⟩ := shift_view F G
      (h₁ γ hγ h0 he (fun s => (hUV s).1)) (h₂ γ hγ h0 he (fun s => (hUV s).2))
      v O ho hc hj hu (fun s => hs (γ s)) h'
    refine ⟨w ∘ σ,hw.comp hσ,?_⟩
    filter_upwards [hid] with s hs'
    have ht := hw' (σ s)
    have hh : (G.tgt (γ (σ s))).rel (G.Ψ (γ (σ s)) (w (σ s)))
        (fun y => η (γ (σ s)) (y + v)) := ht
    rw [hs'] at hh
    exact hh
  choose w hw hr using hloc
  let u := fun s => w s s
  have hu' (s : unitInterval) : (G.tgt s).rel (G.Ψ s (u s)) (fun y => η s (y + v)) :=
    (hr s).self_of_nhds
  refine ⟨u,continuous_iff_continuousAt.mpr fun a => ?_,hu'⟩
  have he : u =ᶠ[𝓝 a] w a := by
    filter_upwards [hr a] with s hs'
    exact (G.Ψ s).injective ((G.tgt s).rel_injective (hu' s) hs')
  exact (hw a).continuousAt.congr he.symm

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
private lemma continuous_smulRight_curve {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : Type*} [TopologicalSpace A]
    (φ : X →L[ℝ] ℝ) {f : A → Y} (hf : Continuous f) :
    Continuous (fun a : A => φ.smulRight (f a)) := by
  let L : Y →L[ℝ] (X →L[ℝ] Y) :=
    LinearMap.mkContinuous
      { toFun := fun u => φ.smulRight u
        map_add' := fun u₁ u₂ => by ext v; simp [smul_add]
        map_smul' := fun r u => by ext v; exact (smul_comm r (φ v) u).symm }
      ‖φ‖
      (fun u => by
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v => ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.smulRight_apply, norm_smul]
        calc ‖φ v‖ * ‖u‖ ≤ (‖φ‖ * ‖v‖) * ‖u‖ := mul_le_mul_of_nonneg_right (φ.le_opNorm v) (norm_nonneg u)
          _ = ‖φ‖ * ‖u‖ * ‖v‖ := by ring)
  exact L.continuous.comp hf

theorem continuous_aux {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
    (B : unitInterval → (Aux n →L[ℝ] Y))
    (h : ∀ a, Continuous (fun s => B s a)) : Continuous B := by
  let p (i : Fin n) : Aux n →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have e : B = fun s => ∑ i : Fin n, (p i).smulRight (B s (Pi.single i 1)) := by
    funext s
    apply ContinuousLinearMap.ext
    intro a
    have ha : ∑ i : Fin n, a i • (Pi.single i (1 : ℝ) : Aux n) = a := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
      p, ContinuousLinearMap.proj_apply, ← _root_.map_smul, ← map_sum, ha]
  rw [e]
  exact continuous_finset_sum _ fun i _ => continuous_smulRight_curve (p i) (h _)

variable {r : FloerEnd T}
variable {m₁ m₁' : FloerModelledDatum T p q k δ}
  {m₂ m₂' : FloerModelledDatum T q r k δ}
  (g : FloerPathDeformGeom m₁ m₁' m₂ m₂')
  (U₁ : UniformCompactStab g.t₁ g.F₁)
  (U₂ : UniformCompactStab g.t₂ g.F₂)
  (L : ℝ) {d₀ : FloerGluingDiagram m₁ m₂} {d₁ : FloerGluingDiagram m₁' m₂'}
  {t₃ : FloerTransport d₀.glued d₁.glued}
  (F₃ : FloerDataFamily d₀.glued d₁.glued t₃.W t₃.Y t₃.entry t₃.exit t₃.entry' t₃.exit'
    (fun s => (t₃.path s).1))


theorem continuous_representative
    (hL₁ : U₁.R_supp + 3 ≤ L) (hL₂ : U₂.R_supp + 3 ≤ L)
    (hp : d₀.IsPregluing g.A L)
    (hm : ∀ s, (F₃.stage s).map = d₀.glued.stage.map)
    (hj₁ : ∀ s, ∀ x : ℝ, 0 ≤ x → (F₃.stage s).path.J x = (g.F₁.stage s).path.J (x - L))
    (hj₂ : ∀ s, ∀ x : ℝ, x ≤ 0 → (F₃.stage s).path.J x = (g.F₂.stage s).path.J (x + L))
    (B : unitInterval → (Aux (U₁.n + U₂.n) →L[ℝ] t₃.Y))
    (hB : ∀ s, Represents g U₁ U₂ L F₃ s (B s)) : Continuous B := by
  rcases hp with ⟨_, _, _, _, _, hu₁, hu₂, _⟩
  let E := Linear.Stab.auxAddEquiv U₁.n U₂.n
  have he : ∀ a b, E (a, b) = Fin.append a b := by
    intro a b
    ext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [E, Linear.Stab.auxAddEquiv]
  apply continuous_aux
  intro a
  obtain ⟨⟨a₁,a₂⟩,rfl⟩ := E.surjective a
  simp only [he]
  choose η₁ h₁ hs₁ using fun s => supported_rep U₁ s a₁
  choose η₂ h₂ hs₂ using fun s => supported_rep U₂ s a₂
  let v : PlaneCoord := !₂[0, L]
  have h1 : ∀ y : PlaneCoord, (y + -v) 1 = y 1 - L := by
    intro y; change y 1 + -v 1 = y 1 - L; simp [v, sub_eq_add_neg]
  have h2 : ∀ y : PlaneCoord, (y + v) 1 = y 1 + L := by
    intro y; change y 1 + v 1 = y 1 + L; simp [v]
  have hc : Continuous (fun y : PlaneCoord => y 1) := by fun_prop
  obtain ⟨w₁,hw₁,hr₁⟩ := moving_shift g.F₁ F₃
    (fun s u => (g.map₁_const s).trans (g.map₁_const u).symm)
    (fun s u => (hm s).trans (hm u).symm) (-v) (R := U₁.R_supp)
    {y | 1 < y 1} (isOpen_lt continuous_const hc)
    (by intro y hy; rw [h1] at hy; change 1 < y 1; linarith [(abs_le.mp hy).1])
    (by
      intro s y hy
      change 1 < y 1 at hy
      have hv : (-v) 1 = -L := by change -v 1 = -L; simp [v]
      rw [hv, ← sub_eq_add_neg]
      exact hj₁ s (y 1) (by linarith))
    (by
      intro s y hy
      change 1 < y 1 at hy
      change (F₃.stage s).map.u ((y 0 : FloerTime), y 1) =
        (g.F₁.stage s).map.u (((y + -v) 0 : FloerTime), (y + -v) 1)
      have h0 : (y + -v) 0 = y 0 := by change y 0 + -v 0 = y 0; simp [v]
      rw [hm, g.map₁_const, h0, h1]
      exact hu₁ _ _ hy.le) (η := η₁) hs₁
    ⟨fun _ => U₁.L a₁,continuous_const,h₁⟩
  obtain ⟨w₂,hw₂,hr₂⟩ := moving_shift g.F₂ F₃
    (fun s u => (g.map₂_const s).trans (g.map₂_const u).symm)
    (fun s u => (hm s).trans (hm u).symm) v (R := U₂.R_supp)
    {y | y 1 < -1} (isOpen_lt hc continuous_const)
    (by intro y hy; rw [h2] at hy; change y 1 < -1; linarith [(abs_le.mp hy).2])
    (by
      intro s y hy
      change y 1 < -1 at hy
      have hv : v 1 = L := by simp [v]
      rw [hv]
      exact hj₂ s (y 1) (by linarith))
    (by
      intro s y hy
      change y 1 < -1 at hy
      change (F₃.stage s).map.u ((y 0 : FloerTime), y 1) =
        (g.F₂.stage s).map.u (((y + v) 0 : FloerTime), (y + v) 1)
      have h0 : (y + v) 0 = y 0 := by change y 0 + v 0 = y 0; simp [v]
      rw [hm, g.map₂_const, h0, h2]
      exact hu₂ _ _ hy.le) (η := η₂) hs₂
    ⟨fun _ => U₂.L a₂,continuous_const,h₂⟩

  have heq : (fun s => B s (Fin.append a₁ a₂)) = fun s => w₁ s + w₂ s := by
    funext s
    apply (F₃.Ψ s).injective
    rw [map_add]
    refine (F₃.tgt s).rel_injective (hB s a₁ a₂ _ _ (h₁ s) (h₂ s)) ?_
    refine targetModel_rel_of_ae _ ((F₃.tgt s).isRealization.rel_add _ _ _ _ (hr₁ s) (hr₂ s)) ?_
    filter_upwards with y
    change η₁ s (y + -v) + η₂ s (y + v) =
      floerCut (y 1) • η₁ s (y - v) + floerCut (-(y 1)) • η₂ s (y + v)
    rw [sub_eq_add_neg]
    congr 1
    · rcases le_or_gt 2 (y 1) with h | h
      · rw [show floerCut (y 1) = 1 from Real.smoothTransition.one_of_one_le (by linarith), one_smul]
      · rw [hs₁ s _ (by rw [h1]; linarith [neg_le_abs (y 1 - L)]), smul_zero]
    · rcases le_or_gt 2 (-(y 1)) with h | h
      · rw [show floerCut (-(y 1)) = 1 from Real.smoothTransition.one_of_one_le (by linarith), one_smul]
      · rw [hs₂ s _ (by rw [h2]; linarith [le_abs_self (y 1 + L)]), smul_zero]
  rw [heq]
  exact hw₁.add hw₂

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

private theorem compact_bound (P : unitInterval → ℝ → Prop)
    (h : ∀ a, ∃ N : ℝ, ∀ᶠ s in 𝓝 a, ∀ L, N ≤ L → P s L) :
    ∃ N : ℝ, ∀ L, N ≤ L → ∀ s, P s L := by
  classical
  choose N hN using h
  choose U hsub hop hU using fun a => mem_nhds_iff.mp (hN a)
  have hcov : (Set.univ : Set unitInterval) ⊆ ⋃ a, U a := fun a _ => Set.mem_iUnion.mpr ⟨a,hU a⟩
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U hop hcov
  obtain ⟨M,hM⟩ := (S.finite_toSet.image N).bddAbove
  refine ⟨M, fun L hL s => ?_⟩
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (hS (Set.mem_univ s))
  obtain ⟨has,hs⟩ := Set.mem_iUnion.mp ha
  exact hsub a hs L ((hM (Set.mem_image_of_mem N has)).trans hL)

variable {r : FloerEnd T}
variable {m₁ m₁' : FloerModelledDatum T p q k δ}
  {m₂ m₂' : FloerModelledDatum T q r k δ}
  (g : FloerPathDeformGeom m₁ m₁' m₂ m₂')
  (U₁ : UniformCompactStab g.t₁ g.F₁)
  (U₂ : UniformCompactStab g.t₂ g.F₂)

def SurjectiveAt (s : unitInterval) (L : ℝ) : Prop :=
      ∀ {d₀ : FloerGluingDiagram m₁ m₂} {d₁ : FloerGluingDiagram m₁' m₂'}
        {t₃ : FloerTransport d₀.glued d₁.glued}
        (F₃ : FloerDataFamily d₀.glued d₁.glued t₃.W t₃.Y t₃.entry t₃.exit t₃.entry' t₃.exit'
          (fun s => (t₃.path s).1)),
      d₀.IsPregluing g.A L → F₃.weight s = g.F₁.weight s →
      (F₃.stage s).map = d₀.glued.stage.map →
      (∀ x : ℝ, 0 ≤ x → (F₃.stage s).path.H x = (g.F₁.stage s).path.H (x - L) ∧
        (F₃.stage s).path.J x = (g.F₁.stage s).path.J (x - L)) →
      (∀ x : ℝ, x ≤ 0 → (F₃.stage s).path.H x = (g.F₂.stage s).path.H (x + L) ∧
        (F₃.stage s).path.J x = (g.F₂.stage s).path.J (x + L)) →
      ∀ B, Represents g U₁ U₂ L F₃ s B →
        Function.Surjective (stabilizedValue (t₃.path s).1 B.toLinearMap)


/-- Compactness provides a single threshold once the analytic estimate
is available throughout a neighborhood of each parameter. -/
theorem assemble_local
    (h : ∀ a, ∃ N : ℝ, ∀ᶠ s in 𝓝 a, ∀ L, N ≤ L → SurjectiveAt g U₁ U₂ s L) :
    ∃ (L_stab : ℝ) (hL_stab : g.L_geom ≤ L_stab),
      ∀ (L : ℝ) (hL : L_stab ≤ L),
        match g.gluedData L (le_trans hL_stab hL) with
        | ⟨d₀, d₁, t₃, F₃, _⟩ => Nonempty (FloerPathDeformL3Data g U₁ U₂ L d₀ d₁ t₃ F₃) := by
  obtain ⟨N,hN⟩ := compact_bound (SurjectiveAt g U₁ U₂) h
  let M := max g.L_geom (max (U₁.R_supp + 3) (U₂.R_supp + 3))
  refine ⟨max M N, (le_max_left _ _).trans (le_max_left M N), ?_⟩
  intro L hL
  obtain ⟨hM,hn⟩ := max_le_iff.mp hL
  obtain ⟨hL₁,hL₂⟩ := max_le_iff.mp (max_le_iff.mp hM).2
  split
  next d₀ d₁ t₃ F₃ h _ =>
    obtain ⟨hp₀, _, hp₁, _, hw, hm, hj₁, hj₂⟩ := h
    obtain ⟨B, hB, _⟩ := realize_all g U₁ U₂ L F₃ hL₁ hL₂ hp₀ hw hm
      (fun s x hx => (hj₁ s x hx).2) (fun s x hx => (hj₂ s x hx).2)
    refine assemble g U₁ U₂ L F₃ hp₀ hp₁ B hB ?_ ?_
    · exact continuous_representative g U₁ U₂ L F₃ hL₁ hL₂ hp₀ hm
        (fun s x hx => (hj₁ s x hx).2) (fun s x hx => (hj₂ s x hx).2) B hB
    · exact fun s => hN L hn s F₃ hp₀ (hw s) (hm s) (hj₁ s) (hj₂ s) (B s) (hB s)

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
private theorem separated_aux (X : Type) [NormedAddCommGroup X] : T2Space X :=
  ⟨fun x y h => by
    have hpos := dist_pos.mpr h
    refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
      Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self (half_pos hpos),
      Metric.mem_ball_self (half_pos hpos), Set.disjoint_left.mpr fun z hx hy => ?_⟩
    have := dist_triangle x z y
    rw [dist_comm x z] at this
    linarith [Metric.mem_ball.mp hx, Metric.mem_ball.mp hy]⟩

variable (F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))

def RealizesStab (U : UniformCompactStab t F) (γ : unitInterval → unitInterval)
    {d : ℝ} (D : FloerModelledDatum T p q k d)
    (σ : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E))
    (B : unitInterval → (Aux U.n →L[ℝ] D.Y)) : Prop :=
  ∀ s a, ∃ η, D.tgt.rel (B s a) η ∧
    (F.tgt (γ s)).rel (F.Ψ (γ s) (U.L a)) (push (σ s) η) ∧
    ∀ y : PlaneCoord, U.R_supp ≤ |y 1| → η y = 0

theorem exists_stab (U : UniformCompactStab t F) (γ : unitInterval → unitInterval)
    {d : ℝ} (D : FloerModelledDatum T p q k d)
    (σ : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E))
    (h : ∀ R η, Supported R η → (Carries F γ η ↔ FixedCarries D (pull σ η))) :
    ∃ B : unitInterval → (Aux U.n →L[ℝ] D.Y), Continuous B ∧ RealizesStab F U γ D σ B := by
  choose η hη hη' using fun a s => supported_rep U (γ s) a
  choose u hu hur using fun a => (h _ (η a) (hη' a)).mp
    (show Carries F γ (η a) from ⟨fun _ => U.L a,continuous_const,hη a⟩)
  have ha : ∀ s a b, u (a+b) s = u a s + u b s := by
    intro s a b
    have e := hη (a+b) s
    rw [map_add,map_add] at e
    have ee := targetModel_rel_ae_eq _ e
      ((F.tgt (γ s)).isRealization.rel_add _ _ _ _ (hη a s) (hη b s))
    refine D.tgt.rel_injective (targetModel_rel_of_ae _ (hur (a+b) s) ?_)
      (D.tgt.isRealization.rel_add _ _ _ _ (hur a s) (hur b s))
    filter_upwards [ee] with y hy
    ext v
    simp only [pull,hy,Pi.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,map_add]
  have hm : ∀ s (r : ℝ) a, u (r • a) s = r • u a s := by
    intro s r a
    have e := hη (r • a) s
    rw [_root_.map_smul,_root_.map_smul] at e
    have ee := targetModel_rel_ae_eq _ e
      ((F.tgt (γ s)).isRealization.rel_smul r _ _ (hη a s))
    refine D.tgt.rel_injective (targetModel_rel_of_ae _ (hur (r • a) s) ?_)
      (D.tgt.isRealization.rel_smul r _ _ (hur a s))
    filter_upwards [ee] with y hy
    ext v
    simp only [pull,hy,Pi.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
      _root_.map_smul]
  let B (s : unitInterval) : Aux U.n →ₗ[ℝ] D.Y :=
    { toFun := fun a => u a s
      map_add' := ha s
      map_smul' := hm s }
  letI := separated_aux (Aux U.n)
  refine ⟨fun s => (B s).toContinuousLinearMap,continuous_aux _ hu,?_⟩
  intro s a
  refine ⟨_,hur a s,?_,pull_supported σ (hη' a) s⟩
  refine targetModel_rel_of_ae _ (hη a s) ?_
  filter_upwards with y
  ext v
  exact ((σ s y).apply_symm_apply _).symm

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end

/-! Comparison across two admissible weights using the stabilization exact sequence. -/
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
open ImplicitAtlas.Full.EL

theorem surj_of_index_comparison {W Y U V F : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    {A : W →L[ℝ] Y} {B : U →L[ℝ] V} {L : F →ₗ[ℝ] Y} {M : F →ₗ[ℝ] V}
    (hA : fredholmCondition A) (hB : fredholmCondition B) (hi : operatorIndex A = operatorIndex B)
    (j : W →ₗ[ℝ] U) (hj : Function.Injective j)
    (hc : ∀ w a, A w = L a → B (j w) = M a)
    (hs : Function.Surjective (stabilizedValue B M)) :
    Function.Surjective (stabilizedValue A L) := by
  haveI : FiniteDimensional ℝ (operatorKernel A) := hA.2.1
  haveI : FiniteDimensional ℝ (operatorKernel B) := hB.2.1
  haveI : FiniteDimensional ℝ (operatorCokernel A) := hA.2.2
  haveI : FiniteDimensional ℝ (operatorCokernel B) := hB.2.2
  let k : operatorKernel A →ₗ[ℝ] operatorKernel B :=
    (j.comp (LinearMap.ker A.toLinearMap).subtype).codRestrict _ (by
      intro w
      change B (j w) = 0
      rw [← M.map_zero]
      have hw : A w = 0 := w.property
      exact hc _ 0 (hw.trans L.map_zero.symm))
  have hk : Function.Injective k := by
    intro x y h
    exact Subtype.ext (hj (congrArg Subtype.val h))
  have hk' := LinearMap.finrank_le_finrank_of_injective hk
  change (Module.finrank ℝ (operatorKernel A) : ℤ) - Module.finrank ℝ (operatorCokernel A) =
    (Module.finrank ℝ (operatorKernel B) : ℤ) - Module.finrank ℝ (operatorCokernel B) at hi
  have hr : Module.finrank ℝ (operatorCokernel A) ≤ Module.finrank ℝ (operatorCokernel B) := by
    omega
  let a := stabilizationBoundary A L
  let b := stabilizationBoundary B M
  have hker : LinearMap.ker a ≤ LinearMap.ker b := by
    intro x hx
    change (LinearMap.range A.toLinearMap).mkQ (L x) = 0 at hx
    obtain ⟨w,hw⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨j w,hc w x hw⟩
  have hβ : LinearMap.range b = ⊤ := LinearMap.range_eq_top.mpr
    ((stabilization_surjective_iff B M).mp hs)
  have hα := a.finrank_range_add_finrank_ker
  have hβ' := b.finrank_range_add_finrank_ker
  rw [hβ, finrank_top] at hβ'
  have hle := Submodule.finrank_mono hker
  apply (stabilization_surjective_iff A L).mpr
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  change Module.finrank ℝ (LinearMap.range a) = _
  have hu := (LinearMap.range a).finrank_le
  omega

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end

noncomputable section
set_option maxHeartbeats 1000000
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

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Weight
open scoped ENNReal
private theorem floerTailBound_mono_weight {n k : ℕ} {δ₁ δ₂ N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    {bound : ℝ≥0∞} (hδ : δ₁ ≤ δ₂) (hN : 0 ≤ N)
    (h : FloerTailBound k δ₂ N f bound) : FloerTailBound k δ₁ N f bound := by
  obtain ⟨G, hG, hlt⟩ := h
  refine ⟨G, hG, lt_of_le_of_lt ?_ hlt⟩
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ => ?_
  refine setLIntegral_mono' (by
    exact ((isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).measurableSet).inter
      ((measurableSet_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable measurable_const).inter
        (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).measurableSet))
    fun y hy => ?_
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (hN.trans hy.2.2))

variable {x : FloerOperatorDatum} {δ : ℝ} {hδ : 0 < δ} {hle : δ ≤ x.raw.δ}
  {W Y U V : Type}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem source_inclusion (s : FloerSourceModel x W)
    (s' : FloerSourceModel (withWeightDatum x hδ hle) U) :
    ∃ j : W →ₗ[ℝ] U, Function.Injective j ∧ ∀ w ξ, s.rel w ξ → s'.rel (j w) ξ := by
  let y := withWeightDatum x hδ hle
  let c := transportChoice (hδ' := hδ) (hle := hle) s.choice
  obtain ⟨Z,_,_,_,r,hr⟩ := FloerModels.proved.1 y c
  obtain ⟨e,he,_⟩ := FloerModels.proved.2.2.1 y Z U r s'
  have hex : ∀ w, ∃ u, ∀ ξ, s.rel w ξ → s'.rel u ξ := by
    intro w
    obtain ⟨ξ,hξ⟩ := s.isRealization.exists_rep w
    have h := s.isRealization.rep_mem _ _ hξ
    have h' : ξ ∈ r.choice.sourceCarrier := by
      rw [hr]
      refine ⟨h.1,fun P => h.2.1 ⟨P.base,P.dim,P.frame,P.region,P.isOpen_region,
        P.isCompact_closure,P.inPatch⟩,fun b => ?_⟩
      exact (isFloerTail_iff_bound _ _ _ _).mpr
        (floerTailBound_mono_weight hle s.choice.zero_le_cut
          ((isFloerTail_iff_bound _ _ _ _).mp (h.2.2 b)))
    obtain ⟨z,hz⟩ := r.isRealization.surj _ h'
    exact ⟨e z,fun ζ hζ => sourceModel_rel_of_ae _ (he z _ hz) (sourceModel_rel_ae_eq _ hξ hζ)⟩
  choose j hj using hex
  let J : W →ₗ[ℝ] U :=
    { toFun := j
      map_add' := by
        intro a b
        obtain ⟨α,hα⟩ := s.isRealization.exists_rep a
        obtain ⟨β,hβ⟩ := s.isRealization.exists_rep b
        exact s'.rel_injective (hj _ _ (s.isRealization.rel_add _ _ _ _ hα hβ))
          (s'.isRealization.rel_add _ _ _ _ (hj _ _ hα) (hj _ _ hβ))
      map_smul' := by
        intro a b
        obtain ⟨β,hβ⟩ := s.isRealization.exists_rep b
        exact s'.rel_injective (hj _ _ (s.isRealization.rel_smul a _ _ hβ))
          (s'.isRealization.rel_smul a _ _ (hj _ _ hβ)) }
  refine ⟨J,?_,hj⟩
  intro a b hab
  obtain ⟨α,hα⟩ := s.isRealization.exists_rep a
  obtain ⟨β,hβ⟩ := s.isRealization.exists_rep b
  have ha : s'.rel (J a) α := hj _ _ hα
  rw [hab] at ha
  exact s.rel_injective (sourceModel_rel_of_ae s hα (sourceModel_rel_ae_eq s' ha (hj _ _ hβ))) hβ

theorem target_inclusion (s : FloerTargetModel x W)
    (s' : FloerTargetModel (withWeightDatum x hδ hle) U) :
    ∃ j : W →ₗ[ℝ] U, Function.Injective j ∧ ∀ w ξ, s.rel w ξ → s'.rel (j w) ξ := by
  let y := withWeightDatum x hδ hle
  let c := transportChoice (hδ' := hδ) (hle := hle) s.choice
  obtain ⟨Z,_,_,_,r,hr⟩ := FloerModels.proved.2.1 y c
  obtain ⟨e,he,_⟩ := FloerModels.proved.2.2.2 y Z U r s'
  have hex : ∀ w, ∃ u, ∀ ξ, s.rel w ξ → s'.rel u ξ := by
    intro w
    obtain ⟨ξ,hξ⟩ := s.isRealization.exists_rep w
    have h := s.isRealization.rep_mem _ _ hξ
    have h' : ξ ∈ r.choice.targetCarrier := by
      rw [hr]
      refine ⟨h.1,h.2.1,fun i => ⟨fun P => (h.2.2 i).1 ⟨P.base,P.dim,P.frame,P.region,P.isOpen_region,
        P.isCompact_closure,P.inPatch⟩,fun b => ?_⟩⟩
      exact (isFloerTail_iff_bound _ _ _ _).mpr
        (floerTailBound_mono_weight hle s.choice.zero_le_cut
          ((isFloerTail_iff_bound _ _ _ _).mp ((h.2.2 i).2 b)))
    obtain ⟨z,hz⟩ := r.isRealization.surj _ h'
    exact ⟨e z,fun ζ hζ => targetModel_rel_of_ae _ (he z _ hz) (targetModel_rel_ae_eq _ hξ hζ)⟩
  choose j hj using hex
  let J : W →ₗ[ℝ] U :=
    { toFun := j
      map_add' := by
        intro a b
        obtain ⟨α,hα⟩ := s.isRealization.exists_rep a
        obtain ⟨β,hβ⟩ := s.isRealization.exists_rep b
        exact s'.rel_injective (hj _ _ (s.isRealization.rel_add _ _ _ _ hα hβ))
          (s'.isRealization.rel_add _ _ _ _ (hj _ _ hα) (hj _ _ hβ))
      map_smul' := by
        intro a b
        obtain ⟨β,hβ⟩ := s.isRealization.exists_rep b
        exact s'.rel_injective (hj _ _ (s.isRealization.rel_smul a _ _ hβ))
          (s'.isRealization.rel_smul a _ _ (hj _ _ hβ)) }
  refine ⟨J,?_,hj⟩
  intro a b hab
  obtain ⟨α,hα⟩ := s.isRealization.exists_rep a
  obtain ⟨β,hβ⟩ := s.isRealization.exists_rep b
  have ha : s'.rel (J a) α := hj _ _ hα
  rw [hab] at ha
  exact s.rel_injective (targetModel_rel_of_ae s hα (targetModel_rel_ae_eq s' ha (hj _ _ hβ))) hβ

theorem lift_surjectivity [CompleteSpace W] [CompleteSpace U] [CompleteSpace Y] [CompleteSpace V]
    {s : FloerSourceModel x W} {t : FloerTargetModel x Y}
    {s' : FloerSourceModel (withWeightDatum x hδ hle) U}
    {t' : FloerTargetModel (withWeightDatum x hδ hle) V}
    {A : W →L[ℝ] Y} {B : U →L[ℝ] V} {n : ℕ} {L : Aux n →ₗ[ℝ] Y} {M : Aux n →ₗ[ℝ] V}
    (hA : IsFloerLinearizationOn s t A) (hB : IsFloerLinearizationOn s' t' B)
    (hcmp : ∀ a, ∃ η, t.rel (L a) η ∧ t'.rel (M a) η)
    (hs : Function.Surjective (stabilizedValue B M)) :
    Function.Surjective (stabilizedValue A L) := by
  obtain ⟨j,hj,hrep⟩ := source_inclusion s s'
  have hi := operatorIndex_eq_of_le_weight x hδ hle hB.isFloerLinearization hA.isFloerLinearization
  refine surj_of_index_comparison (FloerOperatorFredholm.proved _ _ _ _ _ _ hA)
    (FloerOperatorFredholm.proved _ _ _ _ _ _ hB) hi.symm j hj ?_ hs
  intro w a hw
  obtain ⟨η,hη,hη'⟩ := hcmp a
  obtain ⟨ξ,hξ⟩ := s.isRealization.exists_rep w
  obtain ⟨C⟩ := hB.1
  rw [← hw] at hη
  refine t'.rel_injective ((hB.2 C _ _ (hrep _ _ hξ) η (t'.isRealization.rep_mem _ _ hη')).mpr ?_) hη'
  let C' : FloerConnectionData x.raw :=
    { lc := C.lc
      smooth := C.smooth
      changes := C.changes
      symmetric := C.symmetric
      metric := C.metric }
  exact fun P => hA.weak C' hξ hη
    ⟨P.base,P.dim,P.frame,P.region,P.isOpen_region,P.isCompact_closure,P.inPatch⟩

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
  (uniform_auxiliary)

theorem compact_suffices [CompleteSpace W] [CompleteSpace Y]
    (t : FloerTargetModel x Y) {A : W →L[ℝ] Y} {n : ℕ} (L : Aux n →ₗ[ℝ] Y)
    (hA : fredholmCondition A)
    (h : ∀ y ∈ compactSupportTarget t, ∃ w, stabilizedValue A L w = y) :
    Function.Surjective (stabilizedValue A L) := by
  obtain ⟨k,K,hK,hs⟩ := uniform_auxiliary (fun _ : Interval => A) continuous_const
    (fun _ => hA) (compactSupportTarget t) (dense_compactSupportTarget t)
  intro y
  obtain ⟨⟨a,w⟩,rfl⟩ := hs 0 y
  obtain ⟨⟨b,v⟩,hb⟩ := h (K a) (hK ⟨a,rfl⟩)
  refine ⟨(b,v+w),?_⟩
  change L b + A v = K a at hb
  change L b + A (v + w) = K a + A w
  rw [map_add,← add_assoc,hb]

private lemma target_cast_aux {x y : FloerOperatorDatum} (h : x = y)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {tgt : FloerTargetModel x Y} {w : Y} {η : FloerForms y.raw} {η' : FloerForms x.raw}
    (hη : HEq η η') :
    (h ▸ tgt : FloerTargetModel y Y).rel w η ↔ tgt.rel w η' := by
  subst h; cases hη; rfl

theorem compact_representative [CompleteSpace Y] [CompleteSpace V]
    (t : FloerTargetModel x Y) (t' : FloerTargetModel (withWeightDatum x hδ hle) V)
    (η : FloerForms x.raw) (hη : η ∈ t'.choice.targetCarrier)
    (R : ℝ) (hs : ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0) :
    ∃ y, t.rel y η := by
  have hw : withWeightDatum x x.raw.small.2.1 le_rfl = x := by
    rcases x with ⟨⟨T, p, q, k, δ, path, small, u, weighted⟩, h1, h2⟩
    rfl
  let th : FloerTargetModel (withWeightDatum x x.raw.small.2.1 le_rfl) Y := hw.symm ▸ t
  have hcast : ∀ y η, th.rel y η → t.rel y η := by
    intro v ζ hz
    exact (target_cast_aux hw.symm HEq.rfl).mp hz
  obtain ⟨e,_,he⟩ := target_mul_iso_any t' th
  let α := x.raw.δ - δ
  have hc := mul_mem t' (expWeight α) (contDiff_expWeight α) (expWeight_periodic α) η hη R hs
  obtain ⟨v,hv⟩ := t'.isRealization.surj _ hc
  have hh := he v _ hv
  refine ⟨e.symm v,hcast _ _ ?_⟩
  have heq : mulForms (δ - x.raw.δ) (fun y => expWeight α y • η y) = η := by
    funext y
    simp only [mulForms, expWeight, α, smul_smul, ← Real.exp_add,
      show ∀ r : ℝ, (δ - x.raw.δ) * r + (x.raw.δ - δ) * r = 0 by intro r; ring,
      Real.exp_zero, one_smul]
  rw [heq] at hh
  exact hh

theorem descend_surjectivity [CompleteSpace W] [CompleteSpace U] [CompleteSpace Y] [CompleteSpace V]
    {s : FloerSourceModel x W} {t : FloerTargetModel x Y}
    {s' : FloerSourceModel (withWeightDatum x hδ hle) U}
    {t' : FloerTargetModel (withWeightDatum x hδ hle) V}
    {A : W →L[ℝ] Y} {B : U →L[ℝ] V} {n : ℕ} {L : Aux n →ₗ[ℝ] Y} {M : Aux n →ₗ[ℝ] V}
    (hA : IsFloerLinearizationOn s t A) (hB : IsFloerLinearizationOn s' t' B)
    (hcmp : ∀ a, ∃ η, t.rel (L a) η ∧ t'.rel (M a) η)
    (hs : Function.Surjective (stabilizedValue A L)) :
    Function.Surjective (stabilizedValue B M) := by
  obtain ⟨j,_,hrep⟩ := source_inclusion s s'
  refine compact_suffices t' M (FloerOperatorFredholm.proved _ _ _ _ _ _ hB) ?_
  rintro z ⟨η,hη,R,hR⟩
  obtain ⟨y,hy⟩ := compact_representative t t' η (t'.isRealization.rep_mem _ _ hη) R hR
  obtain ⟨⟨a,w⟩,hw⟩ := hs y
  change L a + A w = y at hw
  obtain ⟨ζ,hζ,hζ'⟩ := hcmp a
  have hA' : t.rel (A w) (η - ζ) := by
    rw [show A w = y - L a by rw [← hw]; abel]
    exact FloerOperatorBound.target_sub t hy hζ
  have hB' := FloerOperatorBound.target_sub t' hη hζ'
  obtain ⟨ξ,hξ⟩ := s.isRealization.exists_rep w
  obtain ⟨C⟩ := hB.1
  refine ⟨(a,j w),?_⟩
  change M a + B (j w) = z
  rw [add_comm, ← eq_sub_iff_add_eq]
  refine t'.rel_injective ((hB.2 C _ _ (hrep _ _ hξ) _ (t'.isRealization.rep_mem _ _ hB')).mpr ?_) hB'
  let C' : FloerConnectionData x.raw :=
    { lc := C.lc
      smooth := C.smooth
      changes := C.changes
      symmetric := C.symmetric
      metric := C.metric }
  exact fun P => hA.weak C' hξ hA'
    ⟨P.base,P.dim,P.frame,P.region,P.isOpen_region,P.isCompact_closure,P.inPatch⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end

/-! Quantitative version of TripleLinear.crossTailShiftY. The public operator
hides its bound. We need a prescribed derivative bound independent of the neck. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Full.AN (FloerTime)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityLocal
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityTail
  (tail_congr)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped Manifold ContDiff ENNReal
variable {T : FloerTarget}
private theorem endConst_outward_eq {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ} {R₀ : ℕ}
    (hSm : IsSmoothEndConstantAt m R₀) (b : Bool) (y : PlaneCoord) (hy : (R₀ : ℝ) + 1 < y 1) :
    m.stage.includeData.1.raw.map.outward b y = (floerOrbitAt p q b).loop (y 0 : FloerTime) := by
  have hy0 : 0 ≤ y 1 := by linarith [Nat.cast_nonneg (α := ℝ) R₀]
  have h1 := hSm.2 (reflectAt b y) (by
    cases b
    · have hrc : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
      rw [hrc, abs_of_neg (by linarith)]; linarith
    · have hrc : (reflectAt true y) 1 = y 1 := rfl
      rw [hrc, abs_of_nonneg hy0]; linarith)
  cases b
  · have hneg : ¬ (0 ≤ -y 1) := by linarith
    have hrc0 : (reflectAt false y) 0 = y 0 := by simp [reflectAt, planeDir]
    have hrc1 : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
    rw [FloerCylinderMap.outward]
    simp only [Bool.false_eq_true, ↓reduceIte, floerOrbitAt]
    simpa only [FloerCylinderMap.outward, ↓reduceIte, hrc0, hrc1, hneg] using h1
  · have hrc0 : (reflectAt true y) 0 = y 0 := rfl
    have hrc1 : (reflectAt true y) 1 = y 1 := rfl
    rw [FloerCylinderMap.outward]
    simp only [↓reduceIte, floerOrbitAt]
    simpa only [FloerCylinderMap.outward, ↓reduceIte, hrc0, hrc1, hy0] using h1

private theorem tubeExpr_heq_tail_norm
    {o_src o_dst : FloerEnd T} (ho : o_src = o_dst)
    (A_src : FloerTube o_src) (A_dst : FloerTube o_dst) (hA : HEq A_src A_dst)
    {m : ℕ} {δ N : ℝ} (u : PlaneCoord → T.M) (f : PlaneCoord → T.E)
    (hf : IsFloerTail m δ N (fun y =>
      mfderiv T.I 𝓘(ℝ, Fin A_src.n → ℝ) (A_src.log (y 0 : FloerTime)) (u y) (f y))) :
    IsFloerTail m δ N (fun y =>
      mfderiv T.I 𝓘(ℝ, Fin A_dst.n → ℝ) (A_dst.log (y 0 : FloerTime)) (u y) (f y)) ∧
    floerTailNorm m δ N (fun y =>
      mfderiv T.I 𝓘(ℝ, Fin A_dst.n → ℝ) (A_dst.log (y 0 : FloerTime)) (u y) (f y)) =
    floerTailNorm m δ N (fun y =>
      mfderiv T.I 𝓘(ℝ, Fin A_src.n → ℝ) (A_src.log (y 0 : FloerTime)) (u y) (f y)) := by
  cases ho
  cases eq_of_heq hA
  exact ⟨hf, rfl⟩

theorem crossTail_bound {p₁ q₁ p₂ q₂ : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m_src : FloerModelledDatum T p₁ q₁ k δ} {C_src : FloerCompactStabilization m_src}
    {m_dst : FloerModelledDatum T p₂ q₂ k δ} {C_dst : FloerCompactStabilization m_dst}
    {R₀ : ℕ} {A_pos₁ : FloerTube p₁} {A_neg₁ : FloerTube q₁}
    {A_pos₂ : FloerTube p₂} {A_neg₂ : FloerTube q₂}
    (P_src : AdaptedPiece m_src C_src R₀ A_pos₁ A_neg₁)
    (P_dst : AdaptedPiece m_dst C_dst R₀ A_pos₂ A_neg₂)
    (hSm_src : IsSmoothEndConstantAt m_src R₀) (hSm_dst : IsSmoothEndConstantAt m_dst R₀)
    (b_dst : Bool)
    (horb : floerOrbitAt p₁ q₁ (!b_dst) = floerOrbitAt p₂ q₂ b_dst)
    (htube : HEq (P_src.c.tube (!b_dst)) (P_dst.c.tube b_dst))
    (hJ_end : ∀ s₁ s₂ : ℝ, (R₀ : ℝ) < (if !b_dst then s₁ else -s₁) →
      (R₀ : ℝ) < (if b_dst then s₂ else -s₂) →
      m_dst.stage.path.J s₂ = m_src.stage.path.J s₁)
    (g u v : ℝ) (hu : (R₀ : ℝ) + 2 ≤ u) (huv : u ≤ v) (hv : (R₀ : ℝ) + 2 ≤ 2 * g - v)
    (ψ_out : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ_out)
    (hψ_supp : ∀ s : ℝ, s < u ∨ v < s → ψ_out s = 0)
    (B : ℝ) (hB0 : 0 ≤ B) (hψB : ∀ r ≤ k - 1, ∀ s : ℝ, |iteratedDeriv r ψ_out s| ≤ B) :
    ∃ op : P_src.Y →L[ℝ] P_dst.Y,
      ‖op‖ ≤ (k : ℝ) * ((2 : ℝ) ^ (k - 1) * B) * Real.exp (2 * δ * (v - g)) ∧
      ∀ w η, P_src.mt.rel w η →
        P_dst.mt.rel (op w) (fun y =>
          ψ_out (if b_dst then y 1 else -y 1) •
            η (y - !₂[0, if b_dst then 2 * g else -(2 * g)])) := by
  obtain ⟨A,hA⟩ := crossTailShiftY P_src P_dst hSm_src hSm_dst b_dst horb htube hJ_end
    g u v hu huv hv ψ_out hψ hψ_supp
  refine ⟨A,?_,hA⟩
  let x_src := m_src.stage.includeData.1
  let x_dst := m_dst.stage.includeData.1
  let s_shift : ℝ := if b_dst then 2 * g else -(2 * g)
  let ψ_dst : ℝ → ℝ := fun s => ψ_out (if b_dst then s else -s)
  let opRep : FloerForms x_src.raw → FloerForms x_dst.raw :=
    fun η y => ψ_dst (y 1) • η (y - !₂[0, s_shift])
  let K : ℝ := (k : ℝ) * ((2 : ℝ) ^ (k - 1) * B) * Real.exp (2 * δ * (v - g))
  have hK : 0 ≤ K := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun w => ?_
  obtain ⟨η,hη'⟩ := P_src.mt.isRealization.exists_rep w
  have hη := P_src.mt.isRealization.rep_mem _ _ hη'
  have hηA : P_dst.mt.rel (A w) (opRep η) := hA _ _ hη'
  rw [P_src.mt.isRealization.norm_rep _ _ hη', P_dst.mt.isRealization.norm_rep _ _ hηA]
  have hcomp : ∀ d : Fin 2,
      P_dst.mt.choice.alongNorm (x_dst.raw.k - 1) x_dst.raw.δ (fun y => opRep η y (planeDir d)) ≤
        K * P_src.mt.choice.alongNorm (x_src.raw.k - 1) x_src.raw.δ (fun y => η y (planeDir d)) := by
    intro d
    have hcut_dst : P_dst.mt.choice.cut = (R₀ : ℝ) + 1 := by rw [P_dst.mt_choice, P_dst.cut_eq]
    have hcut_src : P_src.mt.choice.cut = (R₀ : ℝ) + 1 := by rw [P_src.mt_choice, P_src.cut_eq]
    have htail_opp :
        IsFloerTail (k - 1) δ P_dst.mt.choice.cut
          (x_dst.raw.tubeExpr (!b_dst) (P_dst.mt.choice.tube (!b_dst))
            (fun y => opRep η y (planeDir d))) ∧
        floerTailNorm (k - 1) δ P_dst.mt.choice.cut
          (x_dst.raw.tubeExpr (!b_dst) (P_dst.mt.choice.tube (!b_dst))
            (fun y => opRep η y (planeDir d))) = 0 := by
      refine floerTailNorm_zero_of_eq_zero fun y hy => ?_
      have hlt : (if b_dst then (reflectAt (!b_dst) y) 1 else -(reflectAt (!b_dst) y) 1) < u := by
        rw [reflectAt_not_coord1]
        have h1 : (R₀ : ℝ) + 1 < y 1 := by rwa [← hcut_dst]
        linarith [Nat.cast_nonneg (α := ℝ) R₀]
      have h0 : ψ_dst ((reflectAt (!b_dst) y) 1) = 0 := hψ_supp _ (Or.inl hlt)
      have hv0 : opRep η (reflectAt (!b_dst) y) (planeDir d) = 0 := by
        change ψ_dst ((reflectAt (!b_dst) y) 1) • (η (reflectAt (!b_dst) y - !₂[0, s_shift]) (planeDir d)) = 0
        rw [h0, zero_smul]
      simp only [FloerCylinderInput.tubeExpr, hv0, map_zero]
    have htail_match :
        IsFloerTail (k - 1) δ P_dst.mt.choice.cut
          (x_dst.raw.tubeExpr b_dst (P_dst.mt.choice.tube b_dst)
            (fun y => opRep η y (planeDir d))) ∧
        floerTailNorm (k - 1) δ P_dst.mt.choice.cut
          (x_dst.raw.tubeExpr b_dst (P_dst.mt.choice.tube b_dst)
            (fun y => opRep η y (planeDir d))) ≤
        K * floerTailNorm (k - 1) δ P_src.mt.choice.cut
          (x_src.raw.tubeExpr (!b_dst) (P_src.mt.choice.tube (!b_dst))
            (fun y => η y (planeDir d))) := by
      let A_dst : FloerTube (floerOrbitAt p₂ q₂ b_dst) := P_dst.mt.choice.tube b_dst
      have htube_mt : HEq (P_src.mt.choice.tube (!b_dst)) A_dst := by
        dsimp only [A_dst]; rw [P_src.mt_choice, P_dst.mt_choice]; exact htube
      rw [hcut_dst, hcut_src]
      have hte_src0 : IsFloerTail (k - 1) δ ((R₀ : ℝ) + 1)
          (x_src.raw.tubeExpr (!b_dst) (P_src.mt.choice.tube (!b_dst))
            (fun y => η y (planeDir d))) := by
        rw [← hcut_src]; exact (hη.2.2 d).2 (!b_dst)
      let f_src_t : PlaneCoord → Fin A_dst.n → ℝ := fun y =>
        mfderiv T.I 𝓘(ℝ, Fin A_dst.n → ℝ) (A_dst.log (y 0 : FloerTime))
          (m_src.stage.map.outward (!b_dst) y) (η (reflectAt (!b_dst) y) (planeDir d))
      have htr : IsFloerTail (k - 1) δ ((R₀ : ℝ) + 1) f_src_t ∧
          floerTailNorm (k - 1) δ ((R₀ : ℝ) + 1) f_src_t =
            floerTailNorm (k - 1) δ ((R₀ : ℝ) + 1)
              (x_src.raw.tubeExpr (!b_dst) (P_src.mt.choice.tube (!b_dst))
                (fun y => η y (planeDir d))) :=
        tubeExpr_heq_tail_norm horb (P_src.mt.choice.tube (!b_dst)) A_dst htube_mt
          (fun y => m_src.stage.map.outward (!b_dst) y)
          (fun y => η (reflectAt (!b_dst) y) (planeDir d)) hte_src0
      have hcongr : ∀ y ∈ endStrip ((R₀ : ℝ) + 1),
          x_dst.raw.tubeExpr b_dst A_dst (fun z => opRep η z (planeDir d)) y =
          ψ_out (y 1) • f_src_t (refShift g y) := by
        intro y hy
        by_cases huv_y : u ≤ y 1 ∧ y 1 ≤ v
        · have hy1 : (R₀ : ℝ) + 1 < y 1 := hy
          have hy2 : (R₀ : ℝ) + 1 < (refShift g y) 1 := by
            rw [refShift_one]; linarith [huv_y.2]
          rw [tubeExpr_eq_frame_symm b_dst A_dst _ y (endConst_outward_eq hSm_dst b_dst y hy1)]
          have hsrc_symm : f_src_t (refShift g y) =
              (A_dst.frame ((refShift g y) 0 : FloerTime)).symm
                (η (reflectAt (!b_dst) (refShift g y)) (planeDir d)) := by
            have hEnd_s := endConst_outward_eq hSm_src (!b_dst) (refShift g y) hy2
            rw [horb] at hEnd_s
            change mfderiv T.I 𝓘(ℝ, Fin A_dst.n → ℝ) (A_dst.log ((refShift g y) 0 : FloerTime))
              (m_src.stage.includeData.1.raw.map.outward (!b_dst) (refShift g y))
              (η (reflectAt (!b_dst) (refShift g y)) (planeDir d)) = _
            rw [hEnd_s]
            set t' : FloerTime := ((refShift g y) 0 : FloerTime)
            set w' : Fin A_dst.n → ℝ := (A_dst.frame t').symm (η (reflectAt (!b_dst) (refShift g y)) (planeDir d))
            have hfw : A_dst.frame t' w' = η (reflectAt (!b_dst) (refShift g y)) (planeDir d) :=
              (A_dst.frame t').apply_symm_apply _
            rw [← hfw]
            exact A_dst.derivative t' w'
          rw [hsrc_symm, refShift_zero]
          simp only [opRep, ψ_dst, reflectAt_same_coord1, s_shift, reflectAt_shift_eq_refShift]
          change (A_dst.frame (y 0 : FloerTime)).symm
              (ψ_out (y 1) • (η (reflectAt (!b_dst) (refShift g y)) (planeDir d))) = _
          exact _root_.map_smul _ _ _
        · have hor : y 1 < u ∨ v < y 1 := by by_contra h; push_neg at h; exact huv_y h
          have h0 : ψ_out (y 1) = 0 := hψ_supp (y 1) hor
          have hv0 : opRep η (reflectAt b_dst y) (planeDir d) = 0 := by
            change ψ_dst ((reflectAt b_dst y) 1) • (η (reflectAt b_dst y - !₂[0, s_shift]) (planeDir d)) = 0
            simp only [ψ_dst, reflectAt_same_coord1, h0, zero_smul]
          simp only [FloerCylinderInput.tubeExpr, hv0, h0, zero_smul, map_zero]
      have hres := floerTailNorm_cutoff_refShift_le (n := A_dst.n) (m := k - 1) (δ := δ)
        (N := (R₀ : ℝ) + 1) (g := g) (u := u) (v := v) (B := B)
        x_src.raw.small.2.1.le hB0 (by linarith) huv (by linarith) hψ hψ_supp hψB htr.1
      have hkpos : 1 ≤ k := le_trans (by norm_num) x_src.raw.small.1
      have hkcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
        rw [Nat.cast_sub hkpos, Nat.cast_one]; ring
      have hceq := floerTailNorm_eq_of_eq_on (m := k - 1) (δ := δ) (N := (R₀ : ℝ) + 1) hcongr
      refine ⟨hceq.1.mpr hres.1, ?_⟩
      rw [hceq.2, ← htr.2]
      simpa only [K, hkcast] using hres.2
    unfold FloerNormChoice.alongNorm
    have hp0 : (∑ j, chartSobolevNormVec (P_dst.mt.choice.patch j).region (x_dst.raw.k - 1) 2
        ((P_dst.mt.choice.patch j).expr (fun y => opRep η y (planeDir d)))) = 0 := by
      refine Finset.sum_eq_zero fun j _ =>
        chartSobolevNormVec_zero_of_eq_zero (P_dst.mt.choice.patch j).isOpen_region _ fun y hy => ?_
      have hyb : |y 1| < (R₀ : ℝ) + 2 := by
        have hpb : ∀ (c' : FloerNormChoice x_dst.raw) (_ : c' = P_dst.c) (j' : Fin c'.m) (z : PlaneCoord),
            z ∈ (c'.patch j').region → |z 1| < (R₀ : ℝ) + 2 := by
          rintro _ rfl j' z hz; exact P_dst.patch_bound j' z hz
        exact hpb P_dst.mt.choice P_dst.mt_choice j y hy
      have hlt : (if b_dst then y 1 else -y 1) < u := by
        cases b_dst
        · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [(abs_lt.mp hyb).1, hu]
        · simp only [↓reduceIte]; linarith [(abs_lt.mp hyb).2, hu]
      have hv0 : opRep η y (planeDir d) = 0 := by
        change ψ_dst (y 1) • (η (y - !₂[0, s_shift]) (planeDir d)) = 0
        simp only [ψ_dst, hψ_supp _ (Or.inl hlt), zero_smul]
      simp only [FloerPatch.expr, hv0, map_zero]
    rw [hp0, zero_add]
    have hsum_b : (∑ b : Bool, floerTailNorm (x_dst.raw.k - 1) x_dst.raw.δ P_dst.mt.choice.cut
        (x_dst.raw.tubeExpr b (P_dst.mt.choice.tube b) (fun y => opRep η y (planeDir d)))) =
      floerTailNorm (k - 1) δ P_dst.mt.choice.cut
        (x_dst.raw.tubeExpr b_dst (P_dst.mt.choice.tube b_dst)
          (fun y => opRep η y (planeDir d))) := by
      rw [Fintype.sum_bool]
      change floerTailNorm (k - 1) δ P_dst.mt.choice.cut
          (x_dst.raw.tubeExpr true (P_dst.mt.choice.tube true) (fun y => opRep η y (planeDir d))) +
        floerTailNorm (k - 1) δ P_dst.mt.choice.cut
          (x_dst.raw.tubeExpr false (P_dst.mt.choice.tube false) (fun y => opRep η y (planeDir d))) = _
      cases b_dst
      · have h0 : floerTailNorm (k - 1) δ P_dst.mt.choice.cut
            (x_dst.raw.tubeExpr true (P_dst.mt.choice.tube true)
              (fun y => opRep η y (planeDir d))) = 0 := htail_opp.2
        rw [h0, zero_add]
      · have h0 : floerTailNorm (k - 1) δ P_dst.mt.choice.cut
            (x_dst.raw.tubeExpr false (P_dst.mt.choice.tube false)
              (fun y => opRep η y (planeDir d))) = 0 := htail_opp.2
        rw [h0, add_zero]
    rw [hsum_b]
    have hsrc_le : floerTailNorm (k - 1) δ P_src.mt.choice.cut
        (x_src.raw.tubeExpr (!b_dst) (P_src.mt.choice.tube (!b_dst))
          (fun y => η y (planeDir d))) ≤
        P_src.mt.choice.alongNorm (x_src.raw.k - 1) x_src.raw.δ
          (fun y => η y (planeDir d)) := by
      unfold FloerNormChoice.alongNorm
      have hp_nn : 0 ≤ ∑ j, chartSobolevNormVec (P_src.mt.choice.patch j).region (x_src.raw.k - 1) 2
          ((P_src.mt.choice.patch j).expr (fun y => η y (planeDir d))) :=
        Finset.sum_nonneg fun _ _ => chartSobolevNormVec_nonneg' _ _ _
      have ht_le : floerTailNorm (k - 1) δ P_src.mt.choice.cut
          (x_src.raw.tubeExpr (!b_dst) (P_src.mt.choice.tube (!b_dst))
            (fun y => η y (planeDir d))) ≤
          ∑ b : Bool, floerTailNorm (x_src.raw.k - 1) x_src.raw.δ P_src.mt.choice.cut
            (x_src.raw.tubeExpr b (P_src.mt.choice.tube b) (fun y => η y (planeDir d))) :=
        Finset.single_le_sum
          (f := fun b : Bool => floerTailNorm (x_src.raw.k - 1) x_src.raw.δ P_src.mt.choice.cut
            (x_src.raw.tubeExpr b (P_src.mt.choice.tube b) (fun y => η y (planeDir d))))
          (fun _ _ => floerTailNorm_nonneg' _) (Finset.mem_univ (!b_dst))
      linarith
    exact htail_match.2.trans (mul_le_mul_of_nonneg_left hsrc_le hK)
  unfold FloerNormChoice.targetNorm
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun d _ => hcomp d

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end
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

/-! Pardon (C.13.21), pointwise Fredholm gluing.
The comparison of models uses only equality of the three geometric stages. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3

open Filter Topology Set
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

def Splice (A : FloerTube q) (L : ℝ)
    (u : FloerCylinderMap T p q) (v : FloerCylinderMap T q r) (w : FloerCylinderMap T p r) : Prop :=
  (∀ (t : FloerTime) (x : ℝ), 1 ≤ x → w.u (t,x) = u.u (t,x-L)) ∧
  (∀ (t : FloerTime) (x : ℝ), x ≤ -1 → w.u (t,x) = v.u (t,x+L)) ∧
  ∀ (t : FloerTime) (x : ℝ), |x| ≤ 1 →
    w.u (t,x) = A.exp t (floerStep x • A.log t (u.u (t,x-L)) +
        (1 - floerStep x) • A.log t (v.u (t,x+L)))

theorem splice_eq {A : FloerTube q} {L : ℝ}
    {u : FloerCylinderMap T p q} {v : FloerCylinderMap T q r} {w z : FloerCylinderMap T p r}
    (h : Splice A L u v w) (h' : Splice A L u v z) : w = z := by
  have hu : w.u = z.u := by
    ext ⟨t,x⟩
    by_cases hx : 1 ≤ x
    · exact (h.1 t x hx).trans (h'.1 t x hx).symm
    by_cases hm : x ≤ -1
    · exact (h.2.1 t x hm).trans (h'.2.1 t x hm).symm
    have he : |x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (h.2.2 t x he).trans (h'.2.2 t x he).symm
  cases w; cases z; simp only at hu; subst hu; rfl

theorem splice_pregluing {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {d : FloerGluingDiagram m₁ m₂}
    {A : FloerTube q} {L : ℝ} (hp : d.IsPregluing A L) :
    Splice A L m₁.stage.map m₂.stage.map d.glued.stage.map :=
  ⟨hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, fun t x hx => (hp.2.2.2.2.2.2.2 t x hx).2.2⟩

theorem path_eq {P Q : FloerCylinderPath T p r}
    (h : ∀ x : ℝ, P.H x = Q.H x ∧ P.J x = Q.J x) : P = Q := by
  have hH := funext fun x => (h x).1
  have hJ := funext fun x => (h x).2
  have hm : P.minus = Q.minus := by
    obtain ⟨x, h₁, h₂⟩ := (P.atMinus.and Q.atMinus).exists
    exact h₁.2.symm.trans ((h x).2.trans h₂.2)
  have hp : P.plus = Q.plus := by
    obtain ⟨x, h₁, h₂⟩ := (P.atPlus.and Q.atPlus).exists
    exact h₁.2.symm.trans ((h x).2.trans h₂.2)
  cases P; cases Q
  simp only at hH hJ hm hp
  subst hH hJ hm hp
  rfl

-- Model transport as in ChoiceIndep.Diagram, here for a single glued stage.
private theorem includeData_eq_of_stage_eq
    {R₁ R₂ : ℕ} {s₁ : FloerStage T p r k δ R₁} {s₂ : FloerStage T p r k δ R₂}
    (hpath : s₁.path = s₂.path) (hmap : s₁.map = s₂.map) :
    s₁.includeData.1 = s₂.includeData.1 := by
  cases s₁
  cases s₂
  dsimp only at hpath hmap
  subst hpath
  subst hmap
  rfl

private theorem fixed_isFloerLinearizationOn_cast {x y : FloerOperatorDatum} (h : x = y)
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {src : FloerSourceModel x W} {tgt : FloerTargetModel x Y} {op : W →L[ℝ] Y}
    (hmod : IsFloerLinearizationOn src tgt op) :
    IsFloerLinearizationOn (h ▸ src) (h ▸ tgt) op := by
  subst h
  exact hmod

private theorem fixed_src_rel_cast {x y : FloerOperatorDatum} (h : x = y)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {src : FloerSourceModel x W} {w : W} {ξ : FloerAlong y.raw} {ξ' : FloerAlong x.raw}
    (hξ : HEq ξ ξ') :
    (h ▸ src : FloerSourceModel y W).rel w ξ ↔ src.rel w ξ' := by
  subst h
  cases hξ
  rfl

private theorem fixed_tgt_rel_cast {x y : FloerOperatorDatum} (h : x = y)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {tgt : FloerTargetModel x Y} {w : Y} {η : FloerForms y.raw} {η' : FloerForms x.raw}
    (hη : HEq η η') :
    (h ▸ tgt : FloerTargetModel y Y).rel w η ↔ tgt.rel w η' := by
  subst h
  cases hη
  rfl

private theorem modelComparison_of_stage_eq
    (g₁ g₂ : FloerModelledDatum T p r k δ)
    (hpath : g₁.stage.path = g₂.stage.path) (hmap : g₁.stage.map = g₂.stage.map) :
    ∃ (eW : g₁.W ≃L[ℝ] g₂.W) (eY : g₁.Y ≃L[ℝ] g₂.Y),
      (∀ (w : g₁.W) (ξ : PlaneCoord → T.E), g₁.src.rel w ξ → g₂.src.rel (eW w) ξ) ∧
      (∀ (y : g₁.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
        g₁.tgt.rel y η → g₂.tgt.rel (eY y) η) ∧
      (∀ w : g₁.W, eY (g₁.op w) = g₂.op (eW w)) := by
  have hdata : g₁.stage.includeData.1 = g₂.stage.includeData.1 :=
    includeData_eq_of_stage_eq hpath hmap
  let ms : FloerSourceModel g₂.stage.includeData.1 g₁.W := hdata ▸ g₁.src
  let mt : FloerTargetModel g₂.stage.includeData.1 g₁.Y := hdata ▸ g₁.tgt
  have hmod : IsFloerLinearizationOn ms mt g₁.op :=
    fixed_isFloerLinearizationOn_cast hdata g₁.models
  obtain ⟨eW, eY, heW, heY, hcomm⟩ :=
    FloerDerivative.comparison g₂.stage.includeData.1 g₁.W g₁.Y g₂.W g₂.Y
      ms mt g₂.src g₂.tgt g₁.op g₂.op hmod g₂.models
  refine ⟨eW, eY, ?_, ?_, hcomm⟩
  · intro w ξ hξ
    exact heW w ξ ((fixed_src_rel_cast hdata HEq.rfl).mpr hξ)
  · intro y η hη
    exact heY y η ((fixed_tgt_rel_cast hdata HEq.rfl).mpr hη)


theorem fixed_threshold (hp : FloerGluingPreglue) (hl : FloerGluingLinear)
    {δ' : ℝ} (m₁ : FloerModelledDatum T p q k δ)
    (m₂ : FloerModelledDatum T q r k δ') (hw : δ = δ')
    (hm : m₁.stage.path.matches m₂.stage.path)
    (A : FloerTube q) (C₁ : FloerCompactStabilization m₁)
    (C₂ : FloerCompactStabilization m₂) :
    ∃ N : ℝ, ∀ L : ℝ, N ≤ L → ∀ {ε : ℝ} (m₃ : FloerModelledDatum T p r k ε), ε = δ →
      Splice A L m₁.stage.map m₂.stage.map m₃.stage.map →
      (∀ x : ℝ, 0 ≤ x → m₃.stage.path.H x = m₁.stage.path.H (x - L) ∧
        m₃.stage.path.J x = m₁.stage.path.J (x - L)) →
      (∀ x : ℝ, x ≤ 0 → m₃.stage.path.H x = m₂.stage.path.H (x + L) ∧
        m₃.stage.path.J x = m₂.stage.path.J (x + L)) →
      ∀ B : Aux (C₁.n + C₂.n) →L[ℝ] m₃.Y,
      (∀ a b α β, m₁.tgt.rel (C₁.L a) α → m₂.tgt.rel (C₂.L b) β →
        m₃.tgt.rel (B (Fin.append a b)) (cutSum (T := T) L α β)) →
      Function.Surjective (stabilizedValue m₃.op B.toLinearMap) := by
  subst δ'
  obtain ⟨N, hN⟩ := hp.1 m₁ m₂ hm A
  obtain ⟨M, hM⟩ := hl m₁ m₂ hm A C₁ C₂ (stdAuxInnerProduct _)
  refine ⟨max N M, fun L hL ε m₃ he hu h₁ h₂ B hB => ?_⟩
  subst ε
  obtain ⟨d, hpre, hfull⟩ := hN L ((max_le_iff.mp hL).1)
  obtain ⟨S, _, hS, _⟩ := hM L d hpre hfull ((max_le_iff.mp hL).2)
  have hpath : d.glued.stage.path = m₃.stage.path := by
    apply path_eq
    intro x
    rcases le_total 0 x with hx | hx
    · have h := hpre.2.2.2.1 x hx
      exact ⟨h.1.trans (h₁ x hx).1.symm, h.2.trans (h₁ x hx).2.symm⟩
    · have h := hpre.2.2.2.2.1 x hx
      exact ⟨h.1.trans (h₂ x hx).1.symm, h.2.trans (h₂ x hx).2.symm⟩
  obtain ⟨e, f, _, hf, hc⟩ :=
    modelComparison_of_stage_eq d.glued m₃ hpath (splice_eq (splice_pregluing hpre) hu)
  have hmatch := match_of_rep L C₁ C₂ rfl rfl S hS B f hpre.1 (by
    intro a b α β ha hb z hz
    exact m₃.tgt.rel_injective (hB a b α β ha hb) (hf _ _ hz))
  intro y
  obtain ⟨x, rfl⟩ := f.surjective y
  obtain ⟨⟨a,w⟩, hw⟩ := S.surj₃ x
  refine ⟨(auxCast (congrArg₂ (· + ·) hS.1 hS.2.1) a, e w), ?_⟩
  change B (auxCast (congrArg₂ (· + ·) hS.1 hS.2.1) a) + m₃.op (e w) = f x
  rw [hmatch, ← hc, ← map_add]
  exact congrArg f hw

variable {m m' : FloerModelledDatum T p q k δ}
  {t : FloerTransport m m'}
  {F : FloerDataFamily m m' t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)}

def compactAt (U : UniformCompactStab t F) (s : unitInterval) :
    FloerCompactStabilization (datum t F s) where
  n := U.n
  L := (F.Ψ s).toLinearEquiv.toLinearMap.comp U.L.toLinearMap
  surj := by
    intro y
    obtain ⟨x, rfl⟩ := (F.Ψ s).surjective y
    obtain ⟨⟨a,w⟩, h⟩ := U.surj s x
    refine ⟨(a, F.Φ s w), ?_⟩
    change U.L a + (t.path s).1 w = x at h
    change F.Ψ s (U.L a) + F.op s (F.Φ s w) = F.Ψ s x
    rw [F.path_eq s, conjugated_apply, ContinuousLinearEquiv.symm_symm] at h
    rw [← h, map_add, ContinuousLinearEquiv.apply_symm_apply]
  away := by
    intro a
    obtain ⟨η,hη,hs⟩ := supported_rep U s a
    exact ⟨η,hη,U.R_supp,hs⟩

theorem pointwise (hp : FloerGluingPreglue) (hl : FloerGluingLinear)
    {m₁ m₁' : FloerModelledDatum T p q k δ} {m₂ m₂' : FloerModelledDatum T q r k δ}
    (g : FloerPathDeformGeom m₁ m₁' m₂ m₂')
    (U₁ : UniformCompactStab g.t₁ g.F₁) (U₂ : UniformCompactStab g.t₂ g.F₂)
    (s : unitInterval) :
    ∃ N : ℝ, ∀ L : ℝ, N ≤ L →
      ∀ {d₀ : FloerGluingDiagram m₁ m₂} {d₁ : FloerGluingDiagram m₁' m₂'}
        {t₃ : FloerTransport d₀.glued d₁.glued}
        (F₃ : FloerDataFamily d₀.glued d₁.glued t₃.W t₃.Y t₃.entry t₃.exit t₃.entry' t₃.exit'
          (fun s => (t₃.path s).1)),
      d₀.IsPregluing g.A L → F₃.weight s = g.F₁.weight s →
      (F₃.stage s).map = d₀.glued.stage.map →
      (∀ x : ℝ, 0 ≤ x → (F₃.stage s).path.H x = (g.F₁.stage s).path.H (x - L) ∧
        (F₃.stage s).path.J x = (g.F₁.stage s).path.J (x - L)) →
      (∀ x : ℝ, x ≤ 0 → (F₃.stage s).path.H x = (g.F₂.stage s).path.H (x + L) ∧
        (F₃.stage s).path.J x = (g.F₂.stage s).path.J (x + L)) →
      ∀ B, Represents g U₁ U₂ L F₃ s B →
        Function.Surjective (stabilizedValue (t₃.path s).1 B.toLinearMap) := by
  obtain ⟨N, hN⟩ := fixed_threshold hp hl (datum g.t₁ g.F₁ s) (datum g.t₂ g.F₂ s)
    (g.weight_eq s) (g.path_matches s) g.A (compactAt U₁ s) (compactAt U₂ s)
  refine ⟨N, fun L hL d₀ d₁ t₃ F₃ hd hw hm h₁ h₂ B hB => ?_⟩
  have hu : Splice g.A L (g.F₁.stage s).map (g.F₂.stage s).map (F₃.stage s).map := by
    rw [g.map₁_const, g.map₂_const, hm]
    exact splice_pregluing hd
  have hs := hN L hL (datum t₃ F₃ s) hw hu h₁ h₂
    ((F₃.Ψ s).toContinuousLinearMap.comp B) hB
  intro y
  obtain ⟨⟨a,w⟩, hw'⟩ := hs (F₃.Ψ s y)
  refine ⟨(a,(F₃.Φ s).symm w), ?_⟩
  change F₃.Ψ s (B a) + F₃.op s w = F₃.Ψ s y at hw'
  change B a + (t₃.path s).1 ((F₃.Φ s).symm w) = y
  apply (F₃.Ψ s).injective
  rw [F₃.path_eq s, conjugated_apply, ContinuousLinearEquiv.symm_symm,
    ContinuousLinearEquiv.apply_symm_apply, map_add, ContinuousLinearEquiv.apply_symm_apply]
  exact hw'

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
theorem compare_weights {d : ℝ} (m : FloerModelledDatum T p q k δ)
    (D : FloerModelledDatum T p q k d) (hle : d ≤ δ)
    (hp : D.stage.path = m.stage.path) (hm : D.stage.map = m.stage.map)
    {n : ℕ} (L : Aux n →ₗ[ℝ] m.Y) (M : Aux n →ₗ[ℝ] D.Y)
    (h : ∀ a, ∃ η, m.tgt.rel (L a) η ∧ D.tgt.rel (M a) η) :
    Function.Surjective (stabilizedValue m.op L) ↔ Function.Surjective (stabilizedValue D.op M) := by
  haveI := m.completeW
  haveI := m.completeY
  haveI := D.completeW
  haveI := D.completeY
  have hd := D.stage.small.2.1
  have hA := m.models
  have hB := D.models
  cases m with | mk R S =>
    cases D with | mk R' S' =>
      cases S
      cases S'
      dsimp only at hp hm
      subst hp
      subst hm
      exact ⟨descend_surjectivity (hδ := hd) (hle := hle) hA hB h,
        lift_surjectivity (hδ := hd) (hle := hle) hA hB h⟩

private theorem weak_transfer {R R' : ℕ} (S : FloerStage T p q k δ R)
    (S' : FloerStage T p q k δ R') (hp : S.path = S'.path) (hm : S.map = S'.map)
    (C : FloerConnectionData S.includeData.1.raw) :
    ∃ C' : FloerConnectionData S'.includeData.1.raw, ∀ ξ η,
      FloerWeakEquation C .trajectory ξ η → FloerWeakEquation C' .trajectory ξ η := by
  cases S
  cases S'
  dsimp only at hp hm
  subst hp
  subst hm
  exact ⟨C,fun _ _ h => h⟩

variable (F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))

theorem matrix_diag (s : unitInterval) (y : PlaneCoord) (v : T.E) :
    standardMatrix F s s y v = v := by
  let J := (F.stage s).path.J (y 1)
  let z := floerPoint (F.stage s).map y
  let J' : T.E →L[ℝ] T.E := J.endo z
  have hJ : J' (J' v) = -v := J.sq z v
  change (1/2 : ℝ) • (v - J' (J' v)) = v
  rw [hJ]
  module

theorem center_surj (U : UniformCompactStab t F) (γ : unitInterval → unitInterval)
    {d : ℝ} (D : FloerModelledDatum T p q k d)
    (σ : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E))
    {R : ℕ} (X : unitInterval → FloerStage T p q k d R)
    (A : unitInterval → (D.W →L[ℝ] D.Y)) (B : unitInterval → (Aux U.n →L[ℝ] D.Y))
    (s₀ : unitInterval) (hle : d ≤ F.weight (γ s₀))
    (hp : D.stage.path = (F.stage (γ s₀)).path)
    (hm : D.stage.map = (F.stage (γ s₀)).map)
    (hX : (X s₀).path = (F.stage (γ s₀)).path)
    (hX' : (X s₀).map = (F.stage (γ s₀)).map)
    (hσ : ∀ y, (σ s₀ y).toContinuousLinearMap = standardMatrix F (γ s₀) (γ s₀) y)
    (hA : RealizesOp D X σ A) (hB : RealizesStab F U γ D σ B) :
    A s₀ = D.op ∧ Function.Surjective (stabilizedValue D.op (B s₀).toLinearMap) := by
  have hpush (η : Form T) : push (σ s₀) η = η := by
    funext y
    ext v
    simp only [push, hσ, ContinuousLinearMap.comp_apply, matrix_diag]
  constructor
  · ext w
    obtain ⟨ξ,hξ⟩ := D.src.isRealization.exists_rep w
    obtain ⟨η,hη⟩ := D.tgt.isRealization.exists_rep (A s₀ w)
    obtain ⟨C,hC⟩ := hA s₀
    obtain ⟨C',hC'⟩ := weak_transfer (X s₀) D.stage (hX.trans hp.symm) (hX'.trans hm.symm) C
    have hw := (hC w ξ η hξ hη).2
    rw [hpush η] at hw
    exact D.tgt.rel_injective hη ((D.models.2 C' w ξ hξ η
      (D.tgt.isRealization.rep_mem _ _ hη)).mpr (hC' ξ η hw))
  · refine (compare_weights (datum t F (γ s₀)) D hle hp hm
      (compactAt U (γ s₀)).L (B s₀).toLinearMap ?_).mp (compactAt U (γ s₀)).surj
    intro a
    obtain ⟨η,hη,hη',_⟩ := hB s₀ a
    rw [hpush η] at hη'
    exact ⟨η,hη',hη⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end

noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped Manifold ContDiff

def orient (b : Bool) (s : ℝ) : ℝ := if b then s else -s

def collar (b : Bool) (c s : ℝ) := stepUp (-c-1) (orient b s)

theorem smooth_collar (b : Bool) (c : ℝ) : ContDiff ℝ ∞ (collar b c) := by
  exact (contDiff_stepUp _).comp (show ContDiff ℝ ∞ (orient b) by
    cases b
    · exact contDiff_id.neg
    · exact contDiff_id)

theorem collar_deriv (b : Bool) (L c s : ℝ) :
    deriv (collar b c) s = orient b (deriv (stepUp (L-c-1)) (orient b s + L)) := by
  have he : collar b c = fun t => stepUp (L-c-1) (orient b t + L) := by
    funext t
    simp only [collar,stepUp,show orient b t + L - (L-c-1) = orient b t - (-c-1) by ring]
  have ho : HasDerivAt (fun t => orient b t + L) (orient b 1) s := by
    cases b
    · exact (hasDerivAt_id' s).neg.add_const L
    · exact (hasDerivAt_id' s).add_const L
  have hd := (((contDiff_stepUp (L-c-1)).differentiable (by simp)
    (orient b s + L)).hasDerivAt.comp s ho).deriv
  rw [he]
  exact hd.trans (by cases b <;> simp [orient])

variable {T : FloerTarget} {p₁ q₁ p₂ q₂ : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : FloerModelledDatum T p₁ q₁ k δ} {C : FloerCompactStabilization D}
    {D' : FloerModelledDatum T p₂ q₂ k δ} {C' : FloerCompactStabilization D'}
    {R : ℕ} {A₁ : FloerTube p₁} {B₁ : FloerTube q₁}
    {A₂ : FloerTube p₂} {B₂ : FloerTube q₂}

/-- Quantitative off-diagonal map expressed in the original reference frames.
The sign is the ratio of the derivatives of the oriented cutoff and the smoothed
absolute value near the source end. -/
theorem crossD
    (P : AdaptedPiece D C R A₁ B₁)
    (P' : AdaptedPiece D' C' R A₂ B₂)
    (hs : IsSmoothEndConstantAt D R) (hs' : IsSmoothEndConstantAt D' R)
    (b : Bool)
    (horb : floerOrbitAt p₁ q₁ (!b) = floerOrbitAt p₂ q₂ b)
    (htube : HEq (P.c.tube (!b)) (P'.c.tube b))
    (hJ : ∀ u v : ℝ, (R : ℝ) < orient (!b) u →
      (R : ℝ) < orient b v → D'.stage.path.J v = D.stage.path.J u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ c L : ℝ, 2 ≤ c → (R:ℝ) + c + 4 ≤ L →
      ∃ E : D.Y →L[ℝ] D'.Y, ‖E‖ ≤ M * Real.exp (-2*δ*c) ∧
      ∀ w η, D.tgt.rel w η →
        D'.tgt.rel (E w) (fun y =>
          deriv (stepUp (L-c-1)) (orient b (y 1)) •
            η (y - !₂[0,orient b (2 * L)])) := by
  obtain ⟨B,hB0,hB⟩ := exists_deriv_stepUp_bound (k-1)
  let K := (k : ℝ) * ((2 : ℝ) ^ (k-1) * B)
  let U := P.eY.toContinuousLinearMap
  let V := P'.eY.symm.toContinuousLinearMap
  refine ⟨‖V‖ * K * ‖U‖, by unfold K; positivity, fun c L hc hL => ?_⟩
  obtain ⟨A,hA,hrep⟩ := crossTail_bound P P' hs hs' b horb htube hJ L (L-c-1) (L-c)
    (by linarith) (by linarith) (by linarith)
    (deriv (stepUp (L-c-1))) (by
      rw [contDiff_infty]
      intro n
      have hd : ContDiff ℝ ((n : ℕ∞) + 1) (stepUp (L-c-1)) := by
        simpa only [Nat.cast_succ] using contDiff_infty.mp (contDiff_stepUp (L-c-1)) (n+1)
      exact (contDiff_succ_iff_deriv.mp hd).2.2)
    (by intro s h; exact deriv_stepUp_zero_outside (h.imp id (by intro; linarith)))
    B hB0 (hB _)
  refine ⟨V.comp (A.comp U),?_,fun w η hw => ?_⟩
  · refine (V.opNorm_comp_le _).trans ?_
    refine (mul_le_mul_of_nonneg_left ((A.opNorm_comp_le U).trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _))) (norm_nonneg _)).trans ?_
    rw [show 2 * δ * (L-c-L) = -2 * δ * c by ring]
    unfold K
    exact le_of_eq (by ring)
  · have he := hrep _ _ (P.eY_comp _ _ hw)
    obtain ⟨ζ,hζ⟩ := D'.tgt.isRealization.exists_rep (P'.eY.symm (A (P.eY w)))
    have hf := P'.eY_comp _ _ hζ
    rw [P'.eY.apply_symm_apply] at hf
    exact targetModel_rel_of_ae _ hζ (targetModel_rel_ae_eq _ hf he)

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

noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped Manifold ContDiff

def zone (b : Bool) (c : ℝ) := {s : ℝ | -c-2 < orient b s}

def axial (b : Bool) (L : ℝ) : PlaneCoord := !₂[0, orient b L]

theorem axial_zero (b : Bool) (L : ℝ) : axial b L 0 = 0 := rfl
theorem axial_one (b : Bool) (L : ℝ) : axial b L 1 = orient b L := rfl

theorem orient_cont (b : Bool) : Continuous (orient b) := by
  cases b
  · exact continuous_id.neg
  · exact continuous_id

theorem zone_open (b : Bool) (c : ℝ) : IsOpen (zone b c) :=
  isOpen_lt continuous_const (orient_cont b)

theorem collar_supp (b : Bool) (c : ℝ) : tsupport (collar b c) ⊆ zone b c := by
  have hs : Function.support (collar b c) ⊆ {s | -c-1 ≤ orient b s} := by
    intro s h
    exact le_of_not_gt fun hg => h (stepUp_zero_of_le hg.le)
  refine (closure_minimal hs (isClosed_le continuous_const (orient_cont b))).trans ?_
  intro s h
  change -c-1 ≤ orient b s at h
  change -c-2 < orient b s
  linarith

variable {T : FloerTarget} {p q p' q' : FloerEnd T} {k : ℕ} {d : ℝ}

def ShiftMap (u : FloerCylinderMap T p q) (v : FloerCylinderMap T p' q')
    (b : Bool) (c L : ℝ) : Prop :=
  ∀ s ∈ zone b c, ∀ t : FloerTime, v.u (t,s) = u.u (t,s - orient b L)

theorem source_shift
    (D : FloerModelledDatum T p q k d) (G : FloerModelledDatum T p' q' k d)
    (b : Bool) (c L : ℝ) (hc : 2 ≤ c) (hL : 0 ≤ L)
    (horb : floerOrbitAt p q b = floerOrbitAt p' q' b)
    (A : FloerNormChoice D.stage.includeData.1.raw)
    (ht : HEq (A.tube b) (G.src.choice.tube b))
    (hm : ShiftMap D.stage.map G.stage.map b c L)
    {w ξ} (hw : D.src.rel w ξ) :
    ∃ u, G.src.rel u (fun y => collar b c (y 1) • ξ (y - axial b L)) := by
  let x := D.stage.includeData.1
  let g := G.stage.includeData.1
  let f : FloerAlong g.raw := fun y => collar b c (y 1) • ξ (y - axial b L)
  have hk : 4 ≤ k := (by norm_num : 4 ≤ 6).trans D.stage.small.1
  have hξ := D.src.isRealization.rep_mem _ _ hw
  have hper : IsPeriodicAE f := by
    have hsh := (measurePreserving_add_right volume (-axial b L)).quasiMeasurePreserving.ae hξ.1
    filter_upwards [hsh] with z hz
    have h1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir]
    have he : z + planeDir 0 - axial b L = (z - axial b L) + planeDir 0 := by abel
    simp only [f, h1, he]; rw [sub_eq_add_neg,hz]
  have hloc : g.raw.IsLocalSobolev k f :=
    isLocalSobolev_shiftCutoff (X_a := x.raw) (X_b := g.raw) rfl rfl k (orient b L)
      (smooth_collar b c) (zone_open b c) (collar_supp b c) hm hξ.2.1
  refine G.src.isRealization.surj _ ⟨hper,hloc,fun a => ?_⟩
  by_cases hab : a = b
  · subst a
    have hξ' := alongSet_change D.src.choice A k hk le_rfl hξ
    have ho : (if b then orient b L else -orient b L) = L := by cases b <;> simp [orient]
    refine isFloerTail_of_shift_far (x_a := x) (x_b := g) rfl rfl rfl hk le_rfl
      b (heq_of_eq horb) A G.src.choice ht (orient b L) (ho.symm ▸ hL)
      (hξ'.2.2 b) hper hloc 0 ?_
    intro y hy
    rw [ho]
    have hzone : orient b (y 1) ∈ zone b c := by
      change -c-2 < orient b (orient b (y 1))
      cases b <;> simp only [orient, Bool.false_eq_true, ↓reduceIte,neg_neg] <;> linarith
    have hu := hm _ hzone (y 0 : FloerTime)
    have hcut : collar b c ((reflectAt b y) 1) = 1 := by
      apply stepUp_one_of_le
      rw [show orient b ((reflectAt b y) 1) = y 1 from reflectAt_same_coord1 b y]
      linarith
    refine ⟨heq_of_eq ?_,heq_of_eq ?_⟩
    · change G.stage.map.outward b y = D.stage.map.outward b (y + !₂[0,-L])
      have h0 : (y + !₂[0,-L]) 0 = y 0 := by change y 0 + 0 = y 0; ring
      have h1 : (y + !₂[0,-L]) 1 = y 1 - L := by change y 1 + -L = y 1 - L; ring
      cases b <;> simp only [FloerCylinderMap.outward,Bool.false_eq_true,↓reduceIte,h0,h1,orient] at hu ⊢
      · rw [show -(y 1 - L) = -y 1 - -L by ring]; exact hu
      · exact hu
    · have he : reflectAt b y - axial b L = reflectAt b (y + !₂[0,-L]) := by
        cases b <;> ext i <;> fin_cases i <;> simp [reflectAt,axial,orient,planeDir] <;> ring
      simp only [f,hcut,one_smul,he]
  · have hab' : a = !b := by cases a <;> cases b <;> simp_all only [not_true_eq_false, Bool.not_true, Bool.not_false]
    subst a
    refine isFloerTail_of_zero_far (x := g) hk le_rfl G.src.choice (!b) f hper hloc (c+1) ?_
    intro y hy
    have hcut : collar b c ((reflectAt (!b) y) 1) = 0 := by
      apply stepUp_zero_of_le
      rw [show orient b ((reflectAt (!b) y) 1) = -y 1 from reflectAt_not_coord1 b y]
      linarith
    simp only [f,hcut,zero_smul]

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

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
theorem lower_datum (D : FloerModelledDatum T p q k δ)
    {d : ℝ} (hd : 0 < d) (hle : d ≤ δ) :
    ∃ (G : FloerModelledDatum T p q k d) (j : D.Y →ₗ[ℝ] G.Y),
      G.stage.path = D.stage.path ∧ G.stage.map = D.stage.map ∧
      (∀ v η, D.tgt.rel v η → G.tgt.rel (j v) η) ∧
      (∀ w η R, G.tgt.rel w η → (∀ y : PlaneCoord, R ≤ |y 1| → η y = 0) →
        ∃ v, D.tgt.rel v η) := by
  let x := D.stage.includeData.1
  let x' := withWeightDatum x hd hle
  let c := transportChoice (hδ' := hd) (hle := hle) D.src.choice
  obtain ⟨W,hw,hw',hcw,S,_⟩ := FloerModels.proved.1 x' c
  obtain ⟨Y,hy,hy',hcy,M,_⟩ := FloerModels.proved.2.1 x' c
  letI := hw
  letI := hw'
  letI := hcw
  letI := hy
  letI := hy'
  letI := hcy
  haveI := D.completeY
  obtain ⟨_,_,A,hA,hfred⟩ := FloerDerivative.onModels x' W Y S M
  let G : FloerModelledDatum T p q k d :=
    { R := D.R
      stage :=
        { path := D.stage.path
          small := D.stage.path.shrink D.stage.small hd hle
          map := D.stage.map
          weighted := weighted_shrink D.stage.weighted hle
          left := D.stage.left
          right := D.stage.right }
      W := W
      Y := Y
      completeW := hcw
      completeY := hcy
      src := S
      tgt := M
      op := A
      models := hA
      fredholm := hfred }
  obtain ⟨j,_,hj⟩ := target_inclusion D.tgt M
  refine ⟨G,j,rfl,rfl,hj,fun w η R hw hs => ?_⟩
  exact compact_representative D.tgt M η (M.isRealization.rep_mem _ _ hw) R hs

/-- Solve only on compact representatives at the common weight. -/
theorem by_lowering (D : FloerModelledDatum T p q k δ) {e : ℕ}
    (L : Aux e →ₗ[ℝ] D.Y) {d : ℝ} (hd : 0 < d) (hle : d ≤ δ)
    (h : ∀ (G : FloerModelledDatum T p q k d) (j : D.Y →ₗ[ℝ] G.Y),
      G.stage.path = D.stage.path → G.stage.map = D.stage.map →
      (∀ v η, D.tgt.rel v η → G.tgt.rel (j v) η) →
      ∀ η R, (∀ y : PlaneCoord, R ≤ |y 1| → η y = 0) →
        η ∈ D.tgt.choice.targetCarrier →
        ∃ a w, G.tgt.rel (j (L a) + G.op w) η) :
    Function.Surjective (stabilizedValue D.op L) := by
  obtain ⟨G,j,hp,hm,hj,hr⟩ := lower_datum D hd hle
  haveI := G.completeW
  haveI := G.completeY
  refine (compare_weights D G hle hp hm L (j.comp L) ?_).mpr ?_
  · intro a
    obtain ⟨η,hη⟩ := D.tgt.isRealization.exists_rep (L a)
    exact ⟨η,hη,hj _ _ hη⟩
  · refine compact_suffices G.tgt _ G.fredholm ?_
    rintro y ⟨η,hη,R,hR⟩
    obtain ⟨v,hv⟩ := hr _ _ R hη hR
    obtain ⟨a,w,hw⟩ := h G j hp hm hj η R hR (D.tgt.isRealization.rep_mem v η hv)
    exact ⟨(a,w),G.tgt.rel_injective hw hη⟩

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

open scoped ContDiff

theorem pull_compact (s : unitInterval) (η : Form T)
    (hη : η ∈ (F.tgt (γ s)).choice.targetCarrier)
    (R : ℝ) (hs : ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0) :
    ∃ w, V.D.tgt.rel w (fun y => (V.σ s y).symm.toContinuousLinearMap.comp (η y)) := by
  obtain ⟨v,hv⟩ := (F.tgt (γ s)).isRealization.surj _ hη
  obtain ⟨x,rfl⟩ := (F.Ψ (γ s)).surjective v
  let ζ : Form T := fun y => (F.tgtTransport (γ s) y).symm.toContinuousLinearMap.comp (η y)
  let θ : unitInterval → Form T := fun t y =>
    (F.tgtTransport (γ t) y).toContinuousLinearMap.comp (ζ y)
  have hζ : (F.tgt 0).rel (F.Ψ 0 x) ζ := untransport F _ hv
  have he : θ s = η := by
    funext y; ext a; exact (F.tgtTransport (γ s) y).apply_symm_apply _
  have hθ : Supported R θ := by
    intro t y hy
    simp only [θ,ζ,hs _ hy,ContinuousLinearMap.comp_zero]
  obtain ⟨u,_,hu⟩ := (V.carries R θ hθ).mp ⟨fun _ => x,continuous_const,
    fun t => F.tgt_rep (γ t) _ _ hζ⟩
  refine ⟨u s,?_⟩
  rw [← he]
  exact hu s

def part (b : Bool) : ℝ → ℝ := if b then stepUp 0 else stepDown 0

theorem part_zero (b : Bool) (s : ℝ) (h : orient b s < -1) : part b s = 0 := by
  cases b
  · change -s < -1 at h
    exact stepDown_zero_of_le (by linarith)
  · change s < -1 at h
    exact stepUp_zero_of_le (by linarith)

theorem part_smooth (b : Bool) : ContDiff ℝ ∞ (part b) := by
  cases b
  · exact contDiff_stepDown _
  · exact contDiff_stepUp _

variable {p' q' : FloerEnd T} {δ' : ℝ}

private theorem shifted_cut (D : FloerModelledDatum T p' q' k δ')
    {R : ℕ} (S : FloerStage T p q k δ' R)
    (M : FloerNormChoice S.includeData.1.raw)
    (b : Bool) (c L : ℝ) (hc : 2 ≤ c)
    (hm : ShiftMap S.map D.stage.map b c L)
    (hj : ∀ t ∈ zone b c, D.stage.path.J t = S.path.J (t - orient b L))
    (η : Form T) (hη : η ∈ D.tgt.choice.targetCarrier)
    (N : ℝ) (hs : ∀ y : PlaneCoord, N ≤ |y 1| → η y = 0) :
    (fun y : PlaneCoord => part b ((y + axial b L) 1) • η (y + axial b L)) ∈
      M.targetCarrier := by
  let v := axial b L
  let f := fun y : PlaneCoord => part b (y 1)
  have hf : ContDiff ℝ ∞ f := (part_smooth b).comp
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hper : ∀ y : PlaneCoord, f (y + planeDir 0) = f y := by
    intro y; simp [f,planeDir]
  have hm' := mul_mem D.tgt f hf hper η hη N hs
  have hcont : Continuous (fun y : PlaneCoord => (y + v) 1) := by fun_prop
  refine Associativity.TripleGeom.shifted_mem_targetCarrier_stage D S M v _
    hm' N (fun y hy => by simp only [hs _ hy, smul_zero])
    {y | (y + v) 1 ∈ zone b c} {y | orient b ((y + v) 1) < -1}
    ((zone_open b c).preimage hcont) (isOpen_lt ((orient_cont b).comp hcont) continuous_const)
    ?_ ?_ ?_ ?_
  · intro y
    rcases lt_or_ge (orient b ((y + v) 1)) (-1) with hy|hy
    · exact .inl hy
    · exact .inr (show -c-2 < orient b ((y + v) 1) from by linarith)
  · intro y hy
    exact (congrArg (· • η (y+v)) (part_zero b _ hy)).trans (zero_smul _ _)
  · intro y hy
    have h := hj _ hy
    have e : (y + v) 1 - orient b L = y 1 := add_sub_cancel_right _ _
    rw [e] at h
    exact h.symm
  · intro y hy
    have h := hm _ hy (y 0 : FloerTime)
    have e : (y + v) 1 - orient b L = y 1 := add_sub_cancel_right _ _
    have h0 : (y+v) 0 = y 0 := add_zero _
    rw [e] at h
    change S.map.u ((y 0 : FloerTime),y 1) = D.stage.map.u (((y+v) 0 : FloerTime),(y+v) 1)
    rw [h0]
    exact h.symm

theorem split_rhs (s : unitInterval) (D : FloerModelledDatum T p' q' k δ')
    (hw : δ' = F.weight (γ s)) (b : Bool) (c L : ℝ) (hc : 2 ≤ c)
    (hm : ShiftMap (F.stage (γ s)).map D.stage.map b c L)
    (hj : ∀ t ∈ zone b c, D.stage.path.J t = (F.stage (γ s)).path.J (t - orient b L))
    (η : Form T) (hη : η ∈ D.tgt.choice.targetCarrier)
    (N : ℝ) (hs : ∀ y : PlaneCoord, N ≤ |y 1| → η y = 0) :
    ∃ w ζ, V.D.tgt.rel w ζ ∧
      ∀ y, push (V.σ s) ζ (y - axial b L) = part b (y 1) • η y := by
  subst δ'
  have hm' := shifted_cut D (F.stage (γ s)) (F.tgt (γ s)).choice b c L hc hm hj η hη N hs
  let v := axial b L
  obtain ⟨w,hw⟩ := pull_compact V s _ hm' (N + |v 1|) (by
    intro y hy
    have ha : N ≤ |(y + v) 1| := by
      change N ≤ |y 1 + v 1|
      have he := abs_sub (y 1 + v 1) (v 1)
      rw [add_sub_cancel_right] at he
      linarith
    rw [hs _ ha,smul_zero])
  refine ⟨w,_,hw,fun y => ?_⟩
  simp only [push, sub_add_cancel]
  ext a
  exact (V.σ s (y-axial b L)).apply_symm_apply _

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

open scoped ContDiff

variable {r : FloerEnd T} {m' n' : FloerModelledDatum T q r k δ}
  {t' : FloerTransport m' n'}
  {F' : FloerDataFamily m' n' t'.W t'.Y t'.entry t'.exit t'.entry' t'.exit' (fun s => (t'.path s).1)}
  {U' : UniformCompactStab t' F'} (Z : LocalFrame U' γ d)

theorem map_left_end {R : ℕ} {D : FloerModelledDatum T p q k d}
    (hs : IsSmoothEndConstantAt D R) (x : ℝ) (hx : x < -(R:ℝ)) (t : FloerTime) :
    D.stage.map.u (t,x) = q.loop t := by
  induction t using QuotientAddGroup.induction_on with
  | H t₀ =>
    have h0 : ¬0 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) R]
    have h := hs.2 !₂[t₀,x] (by change (R:ℝ) ≤ |x|; linarith [neg_le_abs x])
    change D.stage.map.u ((t₀ : FloerTime),x) =
      if 0 ≤ x then p.loop (t₀ : FloerTime) else q.loop (t₀ : FloerTime) at h
    rw [if_neg h0] at h
    exact h

theorem map_right_end {R : ℕ} {D : FloerModelledDatum T p q k d}
    (hs : IsSmoothEndConstantAt D R) (x : ℝ) (hx : (R:ℝ) < x) (t : FloerTime) :
    D.stage.map.u (t,x) = p.loop t := by
  induction t using QuotientAddGroup.induction_on with
  | H t₀ =>
    have h0 : 0 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) R]
    have h := hs.2 !₂[t₀,x] (by change (R:ℝ) ≤ |x|; linarith [le_abs_self x])
    change D.stage.map.u ((t₀ : FloerTime),x) =
      if 0 ≤ x then p.loop (t₀ : FloerTime) else q.loop (t₀ : FloerTime) at h
    rw [if_pos h0] at h
    exact h

theorem map_agree (A : FloerTube q) {R : ℕ} {c L : ℝ} (hc : 2 ≤ c)
    (hL : (R:ℝ) + c + 4 ≤ L) {D : FloerModelledDatum T p q k d}
    {D' : FloerModelledDatum T q r k d} {u : FloerCylinderMap T p r}
    (hs : IsSmoothEndConstantAt D R) (hs' : IsSmoothEndConstantAt D' R)
    (h : Splice A L D.stage.map D'.stage.map u) :
    ShiftMap D.stage.map u true c L ∧ ShiftMap D'.stage.map u false c L := by
  have he (x : ℝ) (hx : |x| < c+2) (t : FloerTime) :
      u.u (t,x) = q.loop t ∧ D.stage.map.u (t,x-L) = q.loop t ∧
        D'.stage.map.u (t,x+L) = q.loop t := by
    obtain ⟨hl,hr⟩ := abs_lt.mp hx
    have hu := map_left_end hs (x-L) (by linarith) t
    have hv := map_right_end hs' (x+L) (by linarith) t
    refine ⟨?_,hu,hv⟩
    by_cases h₁ : 1 ≤ x
    · exact (h.1 t x h₁).trans hu
    by_cases h₂ : x ≤ -1
    · exact (h.2.1 t x h₂).trans hv
    have hz : A.log t (q.loop t) = 0 := by
      simpa only [A.center] using (A.log_exp t 0 (A.zero t)).2
    rw [h.2.2 t x (abs_le.mpr ⟨by linarith,by linarith⟩),hu,hv,hz,smul_zero,
      smul_zero,add_zero,A.center]
  constructor
  · intro x hx t
    change -c-2 < x at hx
    by_cases h₁ : 1 ≤ x
    · exact h.1 t x h₁
    obtain ⟨hu,hv,_⟩ := he x (abs_lt.mpr ⟨by linarith,by linarith⟩) t
    exact hu.trans hv.symm
  · intro x hx t
    change -c-2 < -x at hx
    change u.u (t,x) = D'.stage.map.u (t,x - -L)
    rw [sub_neg_eq_add]
    by_cases h₂ : x ≤ -1
    · exact h.2.1 t x h₂
    obtain ⟨hu,_,hv⟩ := he x (abs_lt.mpr ⟨by linarith,by linarith⟩) t
    exact hu.trans hv.symm

def ShiftPath {p' q' : FloerEnd T} (P : FloerCylinderPath T p q)
    (Q : FloerCylinderPath T p' q') (b : Bool) (c L : ℝ) : Prop :=
  ∀ s ∈ zone b c, Q.H s = P.H (s - orient b L) ∧ Q.J s = P.J (s - orient b L)

theorem overlap_path {R : ℕ} {c L : ℝ} (hL : (R:ℝ) + c + 4 ≤ L)
    (hR : F.R ≤ R) (hR' : F'.R ≤ R) (s : unitInterval)
    (hp : (F.stage s).path.matches (F'.stage s).path)
    {x : ℝ} (hx : |x| < c+2) :
    (F.stage s).path.H (x-L) = (F'.stage s).path.H (x+L) ∧
    (F.stage s).path.J (x-L) = (F'.stage s).path.J (x+L) := by
  have h : (F.R:ℝ) ≤ R := by exact_mod_cast hR
  have h' : (F'.R:ℝ) ≤ R := by exact_mod_cast hR'
  obtain ⟨hl,hr⟩ := abs_lt.mp hx
  obtain ⟨h₁,h₂⟩ := (F.stage s).left (x-L) (by linarith)
  obtain ⟨h₃,h₄⟩ := (F'.stage s).right (x+L) (by linarith)
  exact ⟨h₁.trans h₃.symm,h₂.trans ((show _ = _ from hp).trans h₄.symm)⟩

theorem path_agree {R : ℕ} {c L : ℝ} (hc : 2 ≤ c) (hL : (R:ℝ) + c + 4 ≤ L)
    (hR : F.R ≤ R) (hR' : F'.R ≤ R) (s : unitInterval)
    (hp : (F.stage s).path.matches (F'.stage s).path)
    (Q : FloerCylinderPath T p r)
    (h₁ : ∀ x : ℝ, 0 ≤ x → Q.H x = (F.stage s).path.H (x-L) ∧
      Q.J x = (F.stage s).path.J (x-L))
    (h₂ : ∀ x : ℝ, x ≤ 0 → Q.H x = (F'.stage s).path.H (x+L) ∧
      Q.J x = (F'.stage s).path.J (x+L)) :
    ShiftPath (F.stage s).path Q true c L ∧ ShiftPath (F'.stage s).path Q false c L := by
  constructor
  · intro x hx
    change -c-2 < x at hx
    rcases le_total 0 x with h | h
    · exact h₁ x h
    have he := overlap_path hL hR hR' s hp (x := x) (abs_lt.mpr ⟨by linarith,by linarith⟩)
    exact ⟨(h₂ x h).1.trans he.1.symm,(h₂ x h).2.trans he.2.symm⟩
  · intro x hx
    change -c-2 < -x at hx
    simp only [orient,Bool.false_eq_true,↓reduceIte,sub_neg_eq_add]
    rcases le_total x 0 with h | h
    · exact h₂ x h
    have he := overlap_path hL hR hR' s hp (x := x) (abs_lt.mpr ⟨by linarith,by linarith⟩)
    exact ⟨(h₁ x h).1.trans he.1,(h₁ x h).2.trans he.2⟩

def Overlap (τ τ' : PlaneCoord → (T.E ≃L[ℝ] T.E)) (c L : ℝ) (b : Bool) : Prop :=
  ∀ y : PlaneCoord, |y 1| < c+2 → τ (y - axial b L) = τ' (y - axial (!b) L)

theorem frame_overlap {R : ℕ} {c L : ℝ} (hL : (R:ℝ) + c + 4 ≤ L)
    (hR : F.R ≤ R) (hR' : F'.R ≤ R) (s : unitInterval)
    (hp : ∀ t, (F.stage t).path.matches (F'.stage t).path)
    (hs : IsSmoothEndConstantAt V.D R) (hs' : IsSmoothEndConstantAt Z.D R) :
    Overlap (V.σ s) (Z.σ s) c L true := by
  intro y hy
  have h1 : (y-axial true L) 1 = y 1 - L := rfl
  have h2 : (y-axial false L) 1 = y 1 + L := sub_neg_eq_add _ _
  have hz (b : Bool) : (y-axial b L) 0 = y 0 := sub_zero _
  have hm : floerPoint (F.stage (γ 0)).map (y-axial true L) =
      floerPoint (F'.stage (γ 0)).map (y-axial false L) := by
    rw [← V.map_ref,← Z.map_ref]
    change V.D.stage.map.u (((y-axial true L) 0 : FloerTime),(y-axial true L) 1) =
      Z.D.stage.map.u (((y-axial false L) 0 : FloerTime),(y-axial false L) 1)
    rw [hz,hz,h1,h2]
    exact (map_left_end hs _ (by linarith [(abs_lt.mp hy).2]) _).trans
      (map_right_end hs' _ (by linarith [(abs_lt.mp hy).1]) _).symm
  have he t := (overlap_path hL hR hR' t (hp t) hy).2
  ext w
  change (V.σ s _).toContinuousLinearMap w = (Z.σ s _).toContinuousLinearMap w
  rw [V.matrix,Z.matrix]
  simp only [Bool.not_true,standardMatrix,h1,h2,he,hm]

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

open scoped ContDiff

theorem orient_not (b : Bool) (t : ℝ) : orient (!b) t = -orient b t := by
  cases b <;> simp [orient]

theorem orient_sub (b : Bool) (t L : ℝ) :
    orient b (t - orient b L) = orient b t - L := by
  cases b <;> simp [orient]
  ring

theorem orient_neck (b : Bool) (t c : ℝ)
    (ht : -c-1 ≤ orient b t ∧ orient b t ≤ -c) (hc : 2 ≤ c) : |t| < c+2 := by
  rcases ht with ⟨hl,hr⟩
  cases b <;> simp only [orient,Bool.false_eq_true,↓reduceIte] at hl hr <;>
    rw [abs_lt] <;> constructor <;> linarith

def bump (b : Bool) (L c t : ℝ) := deriv (stepUp (L-c-1)) (orient b t + L)

theorem bump_ne {b : Bool} {L c t : ℝ} (h : bump b L c t ≠ 0) :
    -c-1 ≤ orient b t ∧ orient b t ≤ -c := by
  by_contra hn
  apply h
  apply deriv_stepUp_zero_outside
  by_contra h'
  push_neg at h'
  exact hn ⟨by linarith,by linarith⟩

theorem deriv_sign (b : Bool) (L c t : ℝ) (hL : c+4 ≤ L) (hc : 2 ≤ c)
    (h : bump b L c t ≠ 0) :
    deriv (collar b c) t / 2 = -(bump b L c t * (deriv absSmooth (t - orient b L) / 2)) := by
  obtain ⟨h₁,h₂⟩ := bump_ne h
  rw [collar_deriv b L]
  change orient b (bump b L c t) / 2 = _
  cases b
  · change -t ≤ -c at h₂
    have e : absSmooth =ᶠ[𝓝 (t - -L)] id := by
      filter_upwards [isOpen_Ioi.mem_nhds (by linarith : 2 < t - -L)] with u hu
      exact absSmooth_of_two_le (le_of_lt hu)
    change -(bump false L c t) / 2 =
      -(bump false L c t * (deriv absSmooth (t - -L) / 2))
    rw [e.deriv_eq,deriv_id]; ring
  · change t ≤ -c at h₂
    have e : absSmooth =ᶠ[𝓝 (t - L)] fun u => -u := by
      filter_upwards [isOpen_Iio.mem_nhds (by linarith : t - L < -2)] with u hu
      exact absSmooth_of_le_neg_two (le_of_lt hu)
    change bump true L c t / 2 =
      -(bump true L c t * (deriv absSmooth (t - L) / 2))
    rw [e.deriv_eq,(hasDerivAt_id' (t-L)).neg.deriv]; ring

def wide (b : Bool) (L : ℝ) (σ : PlaneCoord → (T.E ≃L[ℝ] T.E)) (η : Form T) : Form T :=
  fun y => push σ η (y - axial b L)

def incoming (b : Bool) (c L : ℝ) (η : Form T) : Form T :=
  fun y => deriv (stepUp (L-c-1)) (orient (!b) (y 1)) • η (y - axial (!b) (2*L))

theorem wide_incoming (b : Bool) (c L : ℝ) (hc : 2 ≤ c)
    (σ τ : PlaneCoord → (T.E ≃L[ℝ] T.E)) (h : Overlap σ τ c L b)
    (η : Form T) (y : PlaneCoord) :
    wide (!b) L τ (incoming (!b) c L η) y =
      bump b L c (y 1) • wide b L σ η y := by
  have ho : orient b ((y - axial (!b) L) 1) = orient b (y 1) + L := by
    change orient b (y 1 - orient (!b) L) = _
    cases b <;> simp [orient]
    ring
  have hv : y - axial (!b) L - axial b (2 * L) = y - axial b L := by
    ext i; fin_cases i
    · change y 0 - 0 - 0 = y 0 - 0; ring
    · change y 1 - orient (!b) L - orient b (2*L) = y 1 - orient b L
      cases b <;> simp [orient] <;> ring
  unfold wide incoming push
  simp only [Bool.not_not, ho, hv]
  by_cases h0 : bump b L c (y 1) = 0
  · unfold bump at h0
    simp only [bump,h0,zero_smul,ContinuousLinearMap.comp_zero]
  · rw [h y (orient_neck b _ _ (bump_ne h0) hc)]
    ext w
    simp only [bump,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,_root_.map_smul]

theorem incoming_keep (b : Bool) (c L : ℝ) (hc : 2 ≤ c)
    (τ : PlaneCoord → (T.E ≃L[ℝ] T.E)) (η : Form T) (y : PlaneCoord) :
    collar b c (y 1) • wide b L τ (incoming b c L η) y = wide b L τ (incoming b c L η) y := by
  by_cases h : -c ≤ orient b (y 1)
  · rw [show collar b c (y 1) = 1 from stepUp_one_of_le (by linarith), one_smul]
  · have he : deriv (stepUp (L-c-1)) (orient (!b) ((y - axial b L) 1)) = 0 := by
      apply deriv_stepUp_zero_outside
      rw [orient_not]
      right
      change _ < -orient b (y 1 - orient b L)
      rw [orient_sub]
      linarith
    simp only [wide,push,incoming,he,zero_smul,ContinuousLinearMap.comp_zero,smul_zero]

variable {p' q' : FloerEnd T}

theorem comm_shift (s : unitInterval) (G : FloerModelledDatum T p' q' k d)
    (b : Bool) (c L : ℝ) (hc : 2 ≤ c) (hL : c+4 ≤ L)
    (hmap : ShiftMap (V.X s).map G.stage.map b c L)
    (hpath : ShiftPath (V.X s).path G.stage.path b c L)
    (ξ : PlaneCoord → T.E) (y : PlaneCoord) :
    commForm G.stage.includeData.1.raw (collar b c) (fun z => ξ (z-axial b L)) y =
      -(bump b L c (y 1) • commForm (V.X s).includeData.1.raw absSmooth ξ (y-axial b L)) := by
  by_cases h0 : bump b L c (y 1) = 0
  · have hz : deriv (collar b c) (y 1) = 0 := by
      rw [collar_deriv b L]
      change orient b (bump b L c (y 1)) = 0
      cases b <;> simp [orient,h0]
    simp only [commForm,hz,h0,zero_div,zero_smul,neg_zero]
  have hy : y 1 ∈ zone b c := by
    change -c-2 < orient b (y 1)
    linarith [(bump_ne h0).1]
  have hJ : G.stage.includeData.1.raw.path.J (y 1) =
      (V.X s).includeData.1.raw.path.J ((y - axial b L) 1) := (hpath _ hy).2
  have hu : G.stage.includeData.1.raw.liftMap y =
      (V.X s).includeData.1.raw.liftMap (y - axial b L) := by
    change G.stage.map.u ((y 0 : FloerTime),y 1) =
      (V.X s).map.u (((y-axial b L) 0 : FloerTime),(y-axial b L) 1)
    rw [show (y-axial b L) 0 = y 0 from sub_zero _]
    exact hmap _ hy _
  have he : deriv (collar b c) (y 1) / 2 =
      -(bump b L c (y 1) * (deriv absSmooth ((y - axial b L) 1) / 2)) :=
    deriv_sign b L c _ hL hc h0
  let act (J : AlmostComplexStructure T.I T.M) (z : T.M) : T.E :=
    J.endo z (ξ (y - axial b L))
  have hact :
      (G.stage.includeData.1.raw.path.J (y 1)).endo (G.stage.includeData.1.raw.liftMap y)
        (ξ (y - axial b L)) =
      ((V.X s).includeData.1.raw.path.J ((y - axial b L) 1)).endo
        ((V.X s).includeData.1.raw.liftMap (y - axial b L)) (ξ (y - axial b L)) :=
    congrArg₂ act hJ hu
  simp only [commForm,he,neg_smul,smul_smul,hact]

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

open scoped ContDiff

theorem wide_ae (b : Bool) (L : ℝ) (σ : PlaneCoord → T.E ≃L[ℝ] T.E)
    {η θ : Form T} (h : AEEqOnPlane η θ) :
    AEEqOnPlane (wide b L σ η) (wide b L σ θ) := by
  filter_upwards [Seminorm.ae_shift (-axial b L) h] with y hy
  simp only [wide,push,sub_eq_add_neg,hy]

theorem wide_sub_add (b : Bool) (L : ℝ) (σ : PlaneCoord → T.E ≃L[ℝ] T.E)
    (η θ ζ : Form T) (y : PlaneCoord) :
    wide b L σ (η + θ - ζ) y =
      wide b L σ η y + wide b L σ θ y - wide b L σ ζ y := by
  ext a
  simp only [wide,push,Pi.sub_apply,Pi.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,map_add,_root_.map_sub]

theorem wide_stab (s : unitInterval) (b : Bool) (L c : ℝ)
    (hc : 2 ≤ c) (hL : U.R_supp + 3 ≤ L) (β : Form T)
    (hβ : ∀ y : PlaneCoord, U.R_supp ≤ |y 1| → β y = 0) (y : PlaneCoord) :
    collar b c (y 1) • wide b L (V.σ s) β y =
      floerCut (orient b (y 1)) • wide b L (V.σ s) β y := by
  rcases le_or_gt 2 (orient b (y 1)) with h | h
  · rw [show collar b c (y 1) = 1 from stepUp_one_of_le (by linarith),
      show floerCut (orient b (y 1)) = 1 from Real.smoothTransition.one_of_one_le (by linarith)]
  · have hz : U.R_supp ≤ |(y - axial b L) 1| := by
      change U.R_supp ≤ |y 1 - orient b L|
      cases b
      · change -y 1 < 2 at h
        change U.R_supp ≤ |y 1 - -L|
        linarith [le_abs_self (y 1 - -L)]
      · change y 1 < 2 at h
        change U.R_supp ≤ |y 1 - L|
        linarith [neg_le_abs (y 1 - L)]
    simp only [wide,push,hβ _ hz,ContinuousLinearMap.comp_zero,smul_zero]

theorem wide_diag (s : unitInterval) (b : Bool) (c L : ℝ) (hc : 2 ≤ c)
    (hL : U.R_supp + 3 ≤ L)
    (x : Aux U.n × V.D.W) (v w : V.D.Y) (h : V.diag s x - v = w)
    (α β κ ζ η : Form T) (hα : V.D.tgt.rel (V.A s x.2) α)
    (hβ : V.D.tgt.rel (V.B s x.1) β)
    (hsβ : ∀ y : PlaneCoord, U.R_supp ≤ |y 1| → β y = 0)
    (hv : V.D.tgt.rel v (incoming b c L κ)) (hw : V.D.tgt.rel w ζ)
    (he : ∀ y, wide b L (V.σ s) ζ y = part b (y 1) • η y) :
    ∀ᵐ y ∂volume, floerCut (orient b (y 1)) • wide b L (V.σ s) β y +
        collar b c (y 1) • wide b L (V.σ s) α y -
        wide b L (V.σ s) (incoming b c L κ) y = part b (y 1) • η y := by
  have hv' : V.D.tgt.rel (V.diag s x - v) (β + α - incoming b c L κ) :=
    FloerOperatorBound.target_sub _ (V.D.tgt.isRealization.rel_add _ _ _ _ hβ hα) hv
  rw [h] at hv'
  filter_upwards [wide_ae b L (V.σ s) (targetModel_rel_ae_eq _ hv' hw)] with y hy
  have keep : collar b c (y 1) • (part b (y 1) • η y) = part b (y 1) • η y := by
    rcases le_or_gt (-1) (orient b (y 1)) with h|h
    · rw [show collar b c (y 1) = 1 from stepUp_one_of_le (by linarith),one_smul]
    · rw [part_zero b _ h,zero_smul,smul_zero]
  have hh := congrArg (collar b c (y 1) • ·) hy
  dsimp only at hh
  rw [wide_sub_add,he,keep,smul_sub,smul_add,wide_stab V s b L c hc hL β hsβ y,
    incoming_keep b c L hc] at hh
  exact hh

variable {p' q' : FloerEnd T}

theorem cut_output (s : unitInterval) (G : FloerModelledDatum T p' q' k d)
    (b : Bool) (c L : ℝ) (hc : 2 ≤ c) (hL : c+4 ≤ L)
    (hmap : ShiftMap (V.X s).map G.stage.map b c L)
    (hpath : ShiftPath (V.X s).path G.stage.path b c L)
    (τ : PlaneCoord → (T.E ≃L[ℝ] T.E)) (hov : Overlap (V.σ s) τ c L b)
    (w : V.D.W) (ξ : PlaneCoord → T.E) (hξ : V.D.src.rel w ξ)
    (α κ : Form T) (hα : V.D.tgt.rel (V.A s w) α) (hκ : V.D.tgt.rel (V.K s w) κ)
    (u : G.W) (hu : G.src.rel u (fun y => collar b c (y 1) • ξ (y - axial b L))) :
    G.tgt.rel (G.op u) (fun y =>
      collar b c (y 1) • wide b L (V.σ s) α y -
        wide (!b) L τ (incoming (!b) c L κ) y) := by
  obtain ⟨C,hC⟩ := V.op s
  obtain ⟨hmem,hw⟩ := hC _ _ _ hξ hα
  obtain ⟨C'⟩ := G.models.1
  have hcut := floerWeakEquation_shiftCutoff (x_a := (V.X s).includeData.1)
    (x_b := G.stage.includeData.1) rfl C C' (orient b L) (smooth_collar b c)
    (zone_open b c) (collar_supp b c)
    (fun t ht => ⟨heq_of_eq (hpath t ht).1, heq_of_eq (hpath t ht).2,
      fun a => heq_of_eq (hmap t ht a)⟩) hmem le_rfl hw
  obtain ⟨ζ,hζ⟩ := G.tgt.isRealization.exists_rep (G.op u)
  have he := floerWeakEquation_unique_ae C' ((G.src.choice.tube true).frame (0 : FloerTime)).symm
    (G.models.weak C' hu hζ) hcut
  have hK := V.comm s w ξ κ hξ hκ
  refine targetModel_rel_of_ae _ hζ ?_
  filter_upwards [he, Seminorm.ae_shift (-axial b L) hK] with y hy hk
  let m : Form T := commForm G.stage.includeData.1.raw (collar b c) (fun z => ξ (z-axial b L))
  let n : Form T := commForm (V.X s).includeData.1.raw absSmooth ξ
  have hm : m y = -(bump b L c (y 1) • n (y-axial b L)) :=
    comm_shift V s G b c L hc hL hmap hpath ξ y
  have hkw : wide b L (V.σ s) κ y = n (y - axial b L) := by
    unfold wide
    rw [sub_eq_add_neg]
    exact hk
  change ζ y = collar b c (y 1) • wide b L (V.σ s) α y + m y at hy
  rw [hy,hm,wide_incoming b c L hc _ _ hov,hkw]
  simp only [sub_eq_add_neg]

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

open scoped ContDiff

variable {r : FloerEnd T} {m' n' : FloerModelledDatum T q r k δ}
  {t' : FloerTransport m' n'}
  {F' : FloerDataFamily m' n' t'.W t'.Y t'.entry t'.exit t'.entry' t'.exit' (fun s => (t'.path s).1)}
  {U' : UniformCompactStab t' F'} (Z : LocalFrame U' γ d)

private theorem sum_pieces {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (a b d e f g y : E)
    (h : a + b - e = part true t • y)
    (h' : d + f - g = part false t • y) :
    (a + d) + ((b - g) + (f - e)) = y := by
  calc
    _ = (a + b - e) + (d + f - g) := by abel
    _ = y := by
      rw [h,h',← add_smul]
      have he : part true t + part false t = 1 := by
        change stepUp 0 t + (1 - stepUp 0 t) = 1; ring
      rw [he,one_smul]

theorem pair_solve (s : unitInterval)
    {δ' : ℝ} (D : FloerModelledDatum T p r k δ') (G : FloerModelledDatum T p r k d)
    (hG : G.stage.map = D.stage.map) (hG' : G.stage.path = D.stage.path)
    (h₁ : δ' = F.weight (γ s)) (h₂ : δ' = F'.weight (γ s))
    (c L : ℝ) (hc : 2 ≤ c) (hL : c+4 ≤ L)
    (hL₁ : U.R_supp + 3 ≤ L) (hL₂ : U'.R_supp + 3 ≤ L)
    (hm : ShiftMap V.D.stage.map D.stage.map true c L)
    (hm' : ShiftMap Z.D.stage.map D.stage.map false c L)
    (hm₁ : (F.stage (γ s)).map = V.D.stage.map)
    (hm₂ : (F'.stage (γ s)).map = Z.D.stage.map)
    (hp : ShiftPath (F.stage (γ s)).path D.stage.path true c L)
    (hp' : ShiftPath (F'.stage (γ s)).path D.stage.path false c L)
    (hov : Overlap (V.σ s) (Z.σ s) c L true)
    (R : ℕ) (hs : IsSmoothEndConstantAt V.D R) (hs' : IsSmoothEndConstantAt Z.D R)
    (hsolve : Coupled V Z c L s)
    (M : Aux (U.n + U'.n) →ₗ[ℝ] G.Y)
    (hM : ∀ a a' θ θ', (F.tgt (γ s)).rel (F.Ψ (γ s) (U.L a)) θ →
      (F'.tgt (γ s)).rel (F'.Ψ (γ s) (U'.L a')) θ' →
      G.tgt.rel (M (Fin.append a a')) (cutSum (T := T) L θ θ'))
    (η : Form T) (N : ℝ) (hsη : ∀ y : PlaneCoord, N ≤ |y 1| → η y = 0)
    (hη : η ∈ D.tgt.choice.targetCarrier) :
    ∃ a w, G.tgt.rel (M a + G.op w) η := by
  obtain ⟨v,ζ,hζ,hv⟩ := split_rhs V s D h₁ true c L hc
    (by rw [hm₁]; exact hm) (fun t ht => (hp _ ht).2) η hη N hsη
  obtain ⟨v',ζ',hζ',hv'⟩ := split_rhs Z s D h₂ false c L hc
    (by rw [hm₂]; exact hm') (fun t ht => (hp' _ ht).2) η hη N hsη
  obtain ⟨E,E',hE,hE',hpair⟩ := hsolve
  obtain ⟨x,x',hx,hx'⟩ := hpair v v'
  obtain ⟨ξ,hξ⟩ := V.D.src.isRealization.exists_rep x.2
  obtain ⟨ξ',hξ'⟩ := Z.D.src.isRealization.exists_rep x'.2
  obtain ⟨α,hα⟩ := V.D.tgt.isRealization.exists_rep (V.A s x.2)
  obtain ⟨α',hα'⟩ := Z.D.tgt.isRealization.exists_rep (Z.A s x'.2)
  obtain ⟨κ,hκ⟩ := V.D.tgt.isRealization.exists_rep (V.K s x.2)
  obtain ⟨κ',hκ'⟩ := Z.D.tgt.isRealization.exists_rep (Z.K s x'.2)
  obtain ⟨β,hβ,hβr,hsβ⟩ := V.stab s x.1
  obtain ⟨β',hβ',hβr',hsβ'⟩ := Z.stab s x'.1
  have hr := wide_diag V s true c L hc hL₁ x _ _ hx α β κ' ζ η hα hβ hsβ
    (hE' _ _ hκ') hζ hv
  have hr' := wide_diag Z s false c L hc hL₂ x' _ _ hx' α' β' κ ζ' η hα' hβ' hsβ'
    (hE _ _ hκ) hζ' hv'
  obtain ⟨A,_,hA,_,_⟩ := mkEndConstNormChoice V.D R hs
    (G.src.choice.tube true) (V.D.src.choice.tube false)
  obtain ⟨B,_,_,hB,_⟩ := mkEndConstNormChoice Z.D R hs'
    (Z.D.src.choice.tube true) (G.src.choice.tube false)
  obtain ⟨w,hw⟩ := source_shift V.D G true c L hc (by linarith) rfl A
    (heq_of_eq hA) (by rw [hG]; exact hm) hξ
  obtain ⟨w',hw'⟩ := source_shift Z.D G false c L hc (by linarith) rfl B
    (heq_of_eq hB) (by rw [hG]; exact hm') hξ'
  have hu := cut_output V s G true c L hc hL
    (by rw [V.map,hm₁,hG]; exact hm)
    (by rw [V.path,hG']; exact hp) (Z.σ s) hov _ ξ hξ α κ hα hκ w hw
  have hu' := cut_output Z s G false c L hc hL
    (by rw [Z.map,hm₂,hG]; exact hm')
    (by rw [Z.path,hG']; exact hp') (V.σ s) (fun y hy => (hov y hy).symm)
    _ ξ' hξ' α' κ' hα' hκ' w' hw'
  refine ⟨Fin.append x.1 x'.1,w+w',?_⟩
  rw [map_add]
  refine targetModel_rel_of_ae _ (G.tgt.isRealization.rel_add _ _ _ _
    (hM _ _ _ _ hβr hβr') (G.tgt.isRealization.rel_add _ _ _ _ hu hu')) ?_
  filter_upwards [hr,hr'] with y hy hy'
  have e : y + !₂[0,L] = y - axial false L := by
    ext i; fin_cases i <;> simp [axial,orient,sub_eq_add_neg]
  simp only [Pi.add_apply,cutSum,e]
  exact sum_pieces (y 1) _ _ _ _ _ _ (η y) hy hy'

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
open scoped Manifold ContDiff

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing

variable {r : FloerEnd T}
variable {m₁ m₁' : FloerModelledDatum T p q k δ}
  {m₂ m₂' : FloerModelledDatum T q r k δ}
  (g : FloerPathDeformGeom m₁ m₁' m₂ m₂')
  (U₁ : UniformCompactStab g.t₁ g.F₁)
  (U₂ : UniformCompactStab g.t₂ g.F₂)

open ImplicitAtlas.Full.EL.FloerGluingAssoc

theorem surj_of_coupled {d : ℝ} {γ : unitInterval → unitInterval}
    (V : LocalFrame U₁ γ d) (Z : LocalFrame U₂ γ d)
    (R : ℕ) (hR : g.F₁.R ≤ R) (hR' : g.F₂.R ≤ R)
    (hs : IsSmoothEndConstantAt V.D R) (hs' : IsSmoothEndConstantAt Z.D R)
    (hle : d ≤ g.F₁.minWeight)
    (c L : ℝ) (hc : 2 ≤ c) (hL : (R:ℝ) + c + 4 ≤ L)
    (hL₁ : U₁.R_supp + 3 ≤ L) (hL₂ : U₂.R_supp + 3 ≤ L)
    (s : unitInterval) (hsolve : Coupled V Z c L s) :
    SurjectiveAt g U₁ U₂ (γ s) L := by
  intro d₀ d₁ t₃ F₃ hd hw hm h₁ h₂ B hB
  let D := datum t₃ F₃ (γ s)
  let M := (F₃.Ψ (γ s)).toLinearEquiv.toLinearMap.comp B.toLinearMap
  have hV : V.D.stage.map = m₁.stage.map := V.map_ref.trans (g.map₁_const _)
  have hZ : Z.D.stage.map = m₂.stage.map := Z.map_ref.trans (g.map₂_const _)
  have hu : Splice g.A L V.D.stage.map Z.D.stage.map D.stage.map := by
    change Splice _ _ _ _ (F₃.stage (γ s)).map
    rw [hV,hZ,hm]
    exact splice_pregluing hd
  obtain ⟨hu₁,hu₂⟩ := map_agree g.A hc hL hs hs' hu
  obtain ⟨hp₁,hp₂⟩ := path_agree hc hL hR hR' _ (g.path_matches _) D.stage.path h₁ h₂
  have hov := frame_overlap V Z hL hR hR' s g.path_matches hs hs'
  have hsurj : Function.Surjective (stabilizedValue D.op M) := by
    have hle' : d ≤ F₃.weight (γ s) := by rw [hw]; exact hle.trans (g.F₁.minWeight_le _)
    refine by_lowering D M V.D.stage.small.2.1 hle' ?_
    intro G j hp hmap hj η N hN hη
    refine pair_solve V Z s D G hmap hp hw (hw.trans (g.weight_eq _)) c L hc
      (by linarith [Nat.cast_nonneg (α := ℝ) R]) hL₁ hL₂ hu₁ hu₂
      ((g.map₁_const _).trans hV.symm) ((g.map₂_const _).trans hZ.symm)
      hp₁ hp₂ hov R hs hs' hsolve (j.comp M) ?_ η N hN hη
    exact fun a b α β ha hb => hj _ _ (hB a b α β ha hb)
  intro y
  obtain ⟨⟨a,w⟩, hw'⟩ := hsurj (F₃.Ψ (γ s) y)
  refine ⟨(a,(F₃.Φ (γ s)).symm w), ?_⟩
  change F₃.Ψ (γ s) (B a) + F₃.op (γ s) w = F₃.Ψ (γ s) y at hw'
  change B a + (t₃.path (γ s)).1 ((F₃.Φ (γ s)).symm w) = y
  apply (F₃.Ψ (γ s)).injective
  rw [F₃.path_eq, conjugated_apply, ContinuousLinearEquiv.symm_symm,
    ContinuousLinearEquiv.apply_symm_apply, map_add, ContinuousLinearEquiv.apply_symm_apply]
  exact hw'

theorem local_neck (hpre : FloerGluingPreglue)
    (hs : letI := T.σ.manifold; ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (m₁.stage.map.outward true))
    (hs' : letI := T.σ.manifold; ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (m₂.stage.map.outward true))
    (h₁ : ∃ S : ℝ, ∀ y : PlaneCoord, S ≤ |y 1| → m₁.stage.map.outward true y =
      if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime))
    (h₂ : ∃ S : ℝ, ∀ y : PlaneCoord, S ≤ |y 1| → m₂.stage.map.outward true y =
      if 0 ≤ y 1 then q.loop (y 0 : FloerTime) else r.loop (y 0 : FloerTime))
    (a : unitInterval) :
    ∃ N : ℝ, ∀ᶠ s in 𝓝 a, ∀ L, N ≤ L → SurjectiveAt g U₁ U₂ s L := by
  let d := min g.F₁.minWeight g.F₂.minWeight
  have hd : 0 < d := lt_min g.F₁.minWeight_pos g.F₂.minWeight_pos
  obtain ⟨O,hO,hv⟩ := regular_view g.F₁ hd (min_le_left _ _)
    (fun s t => (g.map₁_const s).trans (g.map₁_const t).symm) a
  obtain ⟨O',hO',hz⟩ := regular_view g.F₂ hd (min_le_right _ _)
    (fun s t => (g.map₂_const s).trans (g.map₂_const t).symm) a
  obtain ⟨γ,hγ,h0,he,hγO,σ,hσ,hid⟩ := localize a (inter_mem hO hO')
  obtain ⟨V⟩ := exists_frame U₁ γ d (hv γ hγ h0 he (fun s => (hγO s).1))
  obtain ⟨Z⟩ := exists_frame U₂ γ d (hz γ hγ h0 he (fun s => (hγO s).2))
  obtain ⟨S,hS⟩ := h₁
  obtain ⟨S',hS'⟩ := h₂
  obtain ⟨n,hn⟩ := exists_nat_gt (max S S')
  let R := max n (max (max g.F₁.R g.F₂.R) (max V.D.R Z.D.R))
  have hR : max S S' ≤ (R:ℝ) := hn.le.trans (Nat.cast_le.mpr (le_max_left _ _))
  have hsm : IsSmoothEndConstantAt V.D R := by
    unfold IsSmoothEndConstantAt
    rw [V.map_ref,g.map₁_const]
    exact ⟨hs, fun y hy => hS _ ((le_max_left _ _).trans (hR.trans hy))⟩
  have hsm' : IsSmoothEndConstantAt Z.D R := by
    unfold IsSmoothEndConstantAt
    rw [Z.map_ref,g.map₂_const]
    exact ⟨hs', fun y hy => hS' _ ((le_max_right _ _).trans (hR.trans hy))⟩
  have hm : V.D.stage.path.matches Z.D.stage.path := by
    rw [V.path_ref,Z.path_ref]
    exact g.path_matches _
  obtain ⟨c,hc,hc'⟩ := coupled_eventually V Z hpre (σ a)
    (hid.self_of_nhds.trans h0.symm) (min_le_left _ _) (min_le_right _ _)
    hm R (by unfold R; omega) (by unfold R; omega) hsm hsm' g.A
  refine ⟨max ((R:ℝ) + c + 4) (max (U₁.R_supp + 3) (U₂.R_supp + 3)),?_⟩
  filter_upwards [hid,(hσ.tendsto a).eventually hc'] with s hsid hcs
  intro L hL
  obtain ⟨hL',hL''⟩ := max_le_iff.mp hL
  obtain ⟨hL₁,hL₂⟩ := max_le_iff.mp hL''
  rw [← hsid]
  exact surj_of_coupled g U₁ U₂ V Z R (by unfold R; omega) (by unfold R; omega)
    hsm hsm' (min_le_left _ _) c L hc hL' hL₁ hL₂ (σ s) (hcs L hL')

/-- Pardon (C.13.21), stabilization over the compact parameter interval. -/
theorem proved : FloerPathDeformL3Step := by
  intro hpre _ T p q r k δ m₁ m₁' m₂ m₂' _ _ _ _ hs hs' h₁ h₂ g U₁ U₂
  exact assemble_local g U₁ U₂ (local_neck g U₁ U₂ hpre hs hs' h₁ h₂)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end
