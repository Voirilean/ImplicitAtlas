import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Weight.SobolevIncl
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Uniform
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers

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

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Weight
open Weight

/-- Lift a low-weight representative without changing its auxiliary coordinates
or the represented section. Only the stabilized operator at the high weight
is required to be onto. -/
theorem lift_kernel {d : ℝ} (hd : 0 < d) (hlt : d < δ)
    (D : FloerModelledDatum T p q k δ) (G : FloerModelledDatum T p q k d)
    (hp : G.stage.path = D.stage.path) (hm : G.stage.map = D.stage.map)
    {n : ℕ} (M : Aux n →ₗ[ℝ] D.Y) (hs : Function.Surjective (stabilizedValue D.op M))
    (a : Aux n) (w : G.W) (ξ : PlaneCoord → T.E)
    (he : targetIncl hd hlt.le D G hp hm (M a) + G.op w = 0)
    (hξ : G.src.rel w ξ) :
    ∃ u : D.W, M a + D.op u = 0 ∧ D.src.rel u ξ := by
  let ray := mkWeightRay hd hlt D G hp hm
  let e := ray.stabilizedKernelEquiv hp hm M hs 0
  have he' : (a,w) ∈ LinearMap.ker (stabilizedValue (ray.path 0).1
      ((ray.targetMultExp 0).toLinearMap.comp M)) := by
    change ray.targetMultExp 0 (M a) + (ray.path 0).1 w = 0
    rw [ray.targetMultExp_zero hp hm,show (ray.path 0).1 = G.op from congrArg Subtype.val ray.path.source]
    exact he
  obtain ⟨x,hx⟩ := e.surjective ⟨(a,w),he'⟩
  have hpair : (x.1.1,ray.sourceMultExp 0 x.1.2) = (a,w) := congrArg Subtype.val hx
  rw [ray.sourceMultExp_zero hp hm] at hpair
  obtain ⟨ha,hw⟩ := Prod.mk.inj hpair
  refine ⟨x.1.2, by rw [←ha]; exact x.2, ?_⟩
  obtain ⟨η,hη⟩ := D.src.isRealization.exists_rep x.1.2
  have hη' := sourceIncl_rep hd hlt.le D G hp hm _ _ hη
  rw [hw] at hη'
  exact sourceModel_rel_of_ae _ hη (sourceModel_rel_ae_eq G.src hη' hξ)

variable {r : FloerEnd T}
variable {m₁ m₁' : FloerModelledDatum T p q k δ}
  {m₂ m₂' : FloerModelledDatum T q r k δ}
  (g : FloerPathDeformGeom m₁ m₁' m₂ m₂')
  (U₁ : UniformCompactStab g.t₁ g.F₁)
  (U₂ : UniformCompactStab g.t₂ g.F₂)

open ImplicitAtlas.Full.EL.FloerGluingAssoc
/-- Gluing a coupled kernel element in the original transport, including
the prescribed glued stabilization at the actual weight. -/
theorem actual_kernel {d : ℝ} {γ : unitInterval → unitInterval}
    (V : LocalFrame U₁ γ d) (Z : LocalFrame U₂ γ d)
    (R : ℕ) (hR : g.F₁.R ≤ R) (hR' : g.F₂.R ≤ R)
    (hs : IsSmoothEndConstantAt V.D R) (hs' : IsSmoothEndConstantAt Z.D R)
    (hle : d < g.F₁.minWeight)
    (c L : ℝ) (hc : 2 ≤ c) (hL : (R:ℝ) + c + 4 ≤ L)
    (hL₁ : U₁.R_supp + 3 ≤ L) (hL₂ : U₂.R_supp + 3 ≤ L)
    (s : unitInterval)
    {E : V.D.Y →L[ℝ] Z.D.Y} {E' : Z.D.Y →L[ℝ] V.D.Y}
    (hE : IsCross V.D Z.D true c L E) (hE' : IsCross Z.D V.D false c L E')
    (x : Aux U₁.n × V.D.W) (x' : Aux U₂.n × Z.D.W)
    (hx : V.diag s x - E' (Z.off s x') = 0) (hx' : Z.diag s x' - E (V.off s x) = 0)
    (ξ ξ' : PlaneCoord → T.E) (hξ : V.D.src.rel x.2 ξ) (hξ' : Z.D.src.rel x'.2 ξ')
    {d₀ : FloerGluingDiagram m₁ m₂} {d₁ : FloerGluingDiagram m₁' m₂'}
    {t₃ : FloerTransport d₀.glued d₁.glued}
    (F₃ : FloerDataFamily d₀.glued d₁.glued t₃.W t₃.Y t₃.entry t₃.exit t₃.entry' t₃.exit'
      (fun s => (t₃.path s).1))
    (hd : d₀.IsPregluing g.A L) (hw : F₃.weight (γ s) = g.F₁.weight (γ s))
    (hm : (F₃.stage (γ s)).map = d₀.glued.stage.map)
    (h₁ : ∀ y : ℝ, 0 ≤ y →
      (F₃.stage (γ s)).path.H y = (g.F₁.stage (γ s)).path.H (y - L) ∧
      (F₃.stage (γ s)).path.J y = (g.F₁.stage (γ s)).path.J (y - L))
    (h₂ : ∀ y : ℝ, y ≤ 0 →
      (F₃.stage (γ s)).path.H y = (g.F₂.stage (γ s)).path.H (y + L) ∧
      (F₃.stage (γ s)).path.J y = (g.F₂.stage (γ s)).path.J (y + L))
    (H : FloerPathDeformL3Data g U₁ U₂ L d₀ d₁ t₃ F₃) :
    ∃ v : t₃.W, H.L₃ (γ s) (Fin.append x.1 x'.1) + (t₃.path (γ s)).1 v = 0 ∧
      (F₃.src (γ s)).rel (F₃.Φ (γ s) v) (fun y =>
        collar true c (y 1) • ξ (y - axial true L) +
        collar false c (y 1) • ξ' (y - axial false L)) := by
  let B := H.L₃ (γ s)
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
    intro y
    obtain ⟨⟨a,u⟩,hu⟩ := H.surj₃ (γ s) ((F₃.Ψ (γ s)).symm y)
    refine ⟨(a,F₃.Φ (γ s) u),?_⟩
    change B a + (t₃.path (γ s)).1 u = _ at hu
    change F₃.Ψ (γ s) (B a) + F₃.op (γ s) (F₃.Φ (γ s) u) = y
    apply_fun F₃.Ψ (γ s) at hu
    simpa only [F₃.path_eq, conjugated_apply, ContinuousLinearEquiv.symm_symm,
      map_add, ContinuousLinearEquiv.apply_symm_apply] using hu
  have hlt : d < F₃.weight (γ s) := by rw [hw]; exact hle.trans_le (g.F₁.minWeight_le _)
  have hpos := V.D.stage.small.2.1
  obtain ⟨G,_,hp,hmap,_,_⟩ := lower_datum D hpos hlt.le
  let j := targetIncl hpos hlt.le D G hp hmap
  obtain ⟨w,he,hw'⟩ := glue_coupled V Z s D G hmap hp c L hc
    (by linarith [Nat.cast_nonneg (α := ℝ) R]) hL₁ hL₂ hu₁ hu₂
    ((g.map₁_const _).trans hV.symm) ((g.map₂_const _).trans hZ.symm)
    hp₁ hp₂ hov R hs hs' hE hE' x x' hx hx' (j.toLinearMap.comp M)
    (fun a b α β ha hb => targetIncl_rep hpos hlt.le D G hp hmap _ _
      (H.glued_rel (γ s) a b α β ha hb)) ξ ξ' hξ hξ'
  obtain ⟨u,hu,hrep⟩ := lift_kernel hpos hlt D G hp hmap M hsurj _ w _ he hw'
  refine ⟨(F₃.Φ (γ s)).symm u, ?_, by rw [ContinuousLinearEquiv.apply_symm_apply]; exact hrep⟩
  apply (F₃.Ψ (γ s)).injective
  rw [F₃.path_eq, conjugated_apply, ContinuousLinearEquiv.symm_symm,
    ContinuousLinearEquiv.apply_symm_apply, map_add, ContinuousLinearEquiv.apply_symm_apply,map_zero]
  exact hu

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end
