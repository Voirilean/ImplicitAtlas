import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.PaddedData
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid.Kill.Basic

/-! A lift on the larger family projects to zero on the old stable family. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node
variable {g n r : ℕ} (F : CurveFamilyData g n)
  (hg : stableRange g n) (U : Opens (Coord r))

def oldMark (i : Fin n) : base F hg U → total F hg U :=
  map (baseChange hg r) U (totalChange hg r) (F.F.mark i)

theorem oldMark_hol (i : Fin n) :
    ContMDiff 𝓘(ℂ,BaseModel g (n+r)) 𝓘(ℂ,TotalModel g (n+r)) ω (oldMark F hg U i) :=
  map_hol _ _ _ (F.sections i)

theorem projected (b : base F hg U) (hks : KSInjective F (oldBase F hg U b))
    (v : BaseModel g (n+r))
    (ξ : (F.geom.norm (oldBase F hg U b)).surface.carrier → TotalModel g (n+r))
    (hξ : ContMDiff 𝓘(ℂ,ℂ) (𝓘(ℂ,TotalModel g (n+r))).tangent ω
      (fun z => (⟨nu F hg U b z,ξ z⟩ :
        TangentBundle 𝓘(ℂ,TotalModel g (n+r)) (total F hg U))))
    (he : ∀ z z', nu F hg U b z = nu F hg U b z' → ξ z = ξ z')
    (hp : ∀ z, (show BaseModel g (n+r) from mfderiv 𝓘(ℂ,TotalModel g (n+r))
      𝓘(ℂ,BaseModel g (n+r)) (proj F hg U) (nu F hg U b z) (ξ z)) = v)
    (hm : ∀ i z, nu F hg U b z = oldMark F hg U i b →
      ξ z = (show TotalModel g (n+r) from mfderiv 𝓘(ℂ,BaseModel g (n+r))
        𝓘(ℂ,TotalModel g (n+r)) (oldMark F hg U i) b v)) :
    ((baseChange hg r).symm v).1 = 0 ∧
      ∀ z, ((totalChange hg r).symm (ξ z)).1 = 0 := by
  let c := oldBase F hg U b
  let η := fun z => ((totalChange hg r).symm (ξ z)).1
  let u := ((baseChange hg r).symm v).1
  have hη : ContMDiff 𝓘(ℂ,ℂ) (𝓘(ℂ,TotalModel g n)).tangent ω
      (fun z => (⟨((F.geom.norm c).ν z).val,η z⟩ :
        TangentBundle 𝓘(ℂ,TotalModel g n) F.T)) := by
    have ht := (left_hol (totalChange hg r) U (M := F.T)).contMDiff_tangentMap (m := ω) le_top
    refine cast (congrArg (ContMDiff 𝓘(ℂ,ℂ) (𝓘(ℂ,TotalModel g n)).tangent ω)
      (funext fun z => ?_)) (ht.comp hξ)
    exact congrArg (fun w : TotalModel g n => (⟨((F.geom.norm c).ν z).val,w⟩ :
      TangentBundle 𝓘(ℂ,TotalModel g n) F.T))
      (dleft (totalChange hg r) U (nu F hg U b z) (ξ z))
  have ha : ∀ z z', (F.geom.norm c).ν z = (F.geom.norm c).ν z' → η z = η z' := by
    intro z z' h
    have h' : nu F hg U b z = nu F hg U b z' :=
      congrArg (fun x => join (totalChange hg r) U x (right (baseChange hg r) U b))
        (congrArg Subtype.val h)
    exact congrArg (fun w => ((totalChange hg r).symm w).1) (he z z' h')
  have hv : ∀ z, (show BaseModel g n from mfderiv 𝓘(ℂ,TotalModel g n) 𝓘(ℂ,BaseModel g n)
      F.F.proj ((F.geom.norm c).ν z).val (η z)) = u := by
    intro z
    have h := (dmap (totalChange hg r) U (baseChange hg r) F.hol (nu F hg U b z) (ξ z)).symm.trans (hp z)
    exact congrArg Prod.fst ((baseChange hg r).injective (h.trans ((baseChange hg r).apply_symm_apply v).symm))
  have hw : ∀ i z, ((F.geom.norm c).ν z).val = F.F.mark i c →
      η z = (show TotalModel g n from mfderiv 𝓘(ℂ,BaseModel g n) 𝓘(ℂ,TotalModel g n)
        (F.F.mark i) c u) := by
    intro i z hz
    have h := (hm i z (congrArg
      (fun x => join (totalChange hg r) U x (right (baseChange hg r) U b)) hz)).trans
        (dmap (baseChange hg r) U (totalChange hg r) (F.sections i) b v)
    exact congrArg Prod.fst ((congrArg (totalChange hg r).symm h).trans
      ((totalChange hg r).symm_apply_apply _))
  have hu := hks u η hη ha hv hw
  refine ⟨hu, IsomRigid.Kill.Basic.vertical_field_zero_nodal g n hg F c η hη ha
    (fun z => (hv z).trans hu) ?_⟩
  intro i z hz
  exact (hw i z hz).trans ((congrArg (fun w : BaseModel g n =>
    (show TotalModel g n from mfderiv 𝓘(ℂ,BaseModel g n) 𝓘(ℂ,TotalModel g n)
      (F.F.mark i) c w)) hu).trans (map_zero _))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad
