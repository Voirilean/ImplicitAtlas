import ImplicitAtlas.Specs.Full.EL.FloerGluingPathDeformFamilySplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom.LocalStab
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.Stab.Basic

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
