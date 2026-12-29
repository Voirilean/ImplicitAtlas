import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.Carries
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.Comm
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

def standardMatrix (a s : unitInterval) (y : PlaneCoord) : T.E →L[ℝ] T.E :=
  let x := floerPoint (F.stage a).map y
  let J₀ : T.E →L[ℝ] T.E := ((F.stage a).path.J (y 1)).endo x
  let J : T.E →L[ℝ] T.E := ((F.stage s).path.J (y 1)).endo x
  (1/2 : ℝ) • (ContinuousLinearMap.id ℝ T.E - J.comp J₀)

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
      ContinuousLinearMap.id_comp, standardMatrix]
  · refine ⟨F.R,ψ,(fun s => (ρ.path s).1),fun _ => rfl,fun _ => rfl,
      continuous_subtype_val.comp ρ.path.continuous,?_⟩
    intro s
    obtain ⟨C⟩ := (H.models s).1
    refine ⟨C,fun w ξ η hξ hη => ?_⟩
    have hs : (H.src s).rel (H.Φ s w) ξ := by
      have eq : (fun y => g.toTrivialization.srcTransport (β s) y (ξ y)) = ξ := by
        funext y
        rw [g.srcTransport_eq]
        change g.transport.map (floerPoint (F.stage (γ 0)).map y)
          (floerPoint (F.stage (γ s)).map y) (ξ y) = ξ y
        rw [hc (γ s) (γ 0),g.transport.map_diag]
        rfl
      have hi := g.toTrivialization.src_rep (β s) w ξ hξ
      rwa [eq] at hi
    have ht : (H.tgt s).rel (H.Ψ s ((ρ.path s).1 w)) (push (σ s) η) :=
      g.toTrivialization.tgt_rep (β s) _ η hη
    have e : H.Ψ s ((ρ.path s).val w) = H.op s (H.Φ s w) := by
      have hp := congrArg (fun L : ρ.W →L[ℝ] ρ.Y => L w) (H.path_eq s)
      change (ρ.path s).val w = (H.Ψ s).symm (H.op s (H.Φ s w)) at hp
      rw [hp, (H.Ψ s).apply_symm_apply]
    rw [e] at ht
    exact ⟨((H.src s).isRealization.rep_mem _ _ hs).2.1, (H.models s).weak C hs ht⟩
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
