import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.View
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy.LocalTransport

/-! # Continuity of the prescribed representatives and finite subcover reduction -/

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
