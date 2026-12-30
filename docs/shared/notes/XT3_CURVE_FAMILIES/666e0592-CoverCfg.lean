import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeOld

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge


open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily

/-- Fix an actual system of Schiffer discs and node coordinates also when
there are no nodes. -/
theorem choose_cfg (g n : ℕ) (h : stableRange g n) (A : StableMarked g n) :
    ∃ C : Cfg g n A, C.ρ < 1 ∧ KSInjective C.data C.b0 := by
  classical
  by_cases hn : A.val.curve.nodes.Nonempty
  · obtain ⟨C,_,hr,_,hk⟩ := choose_old g n h A _ hn.choose_spec
    exact ⟨C,hr,hk⟩
  have hempty := not_nonempty_iff_eq_empty.mp hn
  have hc : A.val.curve.numNodes = 0 := by simp [NodalCurve.numNodes,hempty]
  obtain ⟨_,p,hp,hpm,_,hind⟩ := schiffer g n h A
  choose q hq using fun i => A.val.curve.ν_surjective (A.val.mark i)
  have hav : ∀ i, p i ∉ range q := by
    rintro i ⟨j,hj⟩
    exact hpm i j (by rw [← hj,hq])
  obtain ⟨S,hSp,hSQ⟩ := exists_setup p hp _ (finite_range q) hav
  subst hSp
  haveI : Nonempty A.val.curve.N := by
    haveI := A.val.curve.connected
    obtain ⟨x⟩ := (inferInstance : Nonempty A.val.curve.C)
    obtain ⟨z,_⟩ := A.val.curve.ν_surjective x
    exact ⟨z⟩
  let br : Fin 0 × Bool → A.val.curve.N := fun k => Fin.elim0 k.1
  let ρ : ℝ := 1/2
  have hρ : 0 < ρ := by norm_num [ρ]
  have hd : Discs S br ρ :=
    ⟨hρ,fun k => Fin.elim0 k.1,fun {k} _ _ => Fin.elim0 k.1,fun k => Fin.elim0 k.1⟩
  obtain ⟨G⟩ := exists_plumb S br ρ hρ (fun k => Fin.elim0 k.1)
    (fun {k} _ _ => Fin.elim0 k.1)
  let C : Cfg g n A :=
    { m := 3*g+n-3-A.val.curve.numNodes
      δ := 0
      S := S
      br := br
      node := Fin.elim0
      ρ := ρ
      H := hd
      G := G
      q := q
      hgn := h
      dim := by simp [hc]
      ne := inferInstance
      node_inj := fun {i} _ _ => Fin.elim0 i
      br_inj := fun {k} _ _ => Fin.elim0 k.1
      br_ν := fun e => Fin.elim0 e
      branch := by
        rintro x ⟨y,hxy,he⟩
        exact False.elim (hn ⟨_,x,y,hxy,rfl,he.symm⟩)
      q_ν := hq
      q_O := fun i => hSQ ⟨i,rfl⟩
      q_disc := fun _ k => Fin.elim0 k.1 }
  refine ⟨C,show ρ < 1 by norm_num [ρ],?_⟩
  intro v ξ h₁ h₂ h₃ h₄
  obtain ⟨w,hw,η,hreg,hpr⟩ := C.extract v ξ h₁ h₂ h₃ h₄
  exact hw (hind w η hreg hpr)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge
