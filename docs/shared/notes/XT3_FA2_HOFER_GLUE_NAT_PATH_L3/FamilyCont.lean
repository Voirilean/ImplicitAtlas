import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.Moving
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy.LocalTransport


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
