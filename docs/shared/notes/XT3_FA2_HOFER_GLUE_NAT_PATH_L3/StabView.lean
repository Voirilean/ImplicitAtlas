import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.FamilyCont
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
