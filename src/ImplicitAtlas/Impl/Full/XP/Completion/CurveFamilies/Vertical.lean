import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.PassiveNorm

/-! Vertical vectors on a padded family have zero passive coordinate. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad

variable {g n r : ℕ} (F : CurveFamilyData g n)
  (hg : stableRange g n) (U : Opens (Coord r))

theorem vertical_iff (x : total F hg U) (v : TotalModel g (n+r)) :
    (show BaseModel g (n+r) from mfderiv 𝓘(ℝ,TotalModel g (n+r))
      𝓘(ℝ,BaseModel g (n+r)) (proj F hg U) x v) = 0 ↔
    (show BaseModel g n from mfderiv 𝓘(ℝ,TotalModel g n) 𝓘(ℝ,BaseModel g n)
      F.F.proj (oldTotal F hg U x) ((totalChange hg r).symm v).1) = 0 ∧
      ((totalChange hg r).symm v).2 = 0 := by
  have h := dmapR (totalChange hg r) U (baseChange hg r) F.hol x v
  constructor
  · intro hv
    have he := (baseChange hg r).injective (h.symm.trans (hv.trans (map_zero (baseChange hg r)).symm))
    exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
  intro h'
  exact h.trans ((congrArg (baseChange hg r) (Prod.ext h'.1 h'.2)).trans (map_zero (baseChange hg r)))

theorem vertical_nu (b : base F hg U) (z : (F.geom.norm (oldBase F hg U b)).surface.carrier)
    (v : ℂ) :
    (show BaseModel g (n+r) from mfderiv 𝓘(ℝ,TotalModel g (n+r))
      𝓘(ℝ,BaseModel g (n+r)) (proj F hg U) (nu F hg U b z)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,TotalModel g (n+r)) (nu F hg U b) z v)) = 0 := by
  apply (vertical_iff F hg U _ _).mpr
  have hv := (congrArg (totalChange hg r).symm (dnu F hg U b z v)).trans
    ((totalChange hg r).symm_apply_apply _)
  rw [hv]
  exact ⟨(F.geom.norm _).vertical z v,rfl⟩

theorem immersion_nu (b : base F hg U)
    (z : (F.geom.norm (oldBase F hg U b)).surface.carrier) :
    Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,TotalModel g (n+r)) (nu F hg U b) z) := by
  intro u v h
  apply (F.geom.norm _).immersion z
  exact congrArg Prod.fst ((totalChange hg r).injective
    ((dnu F hg U b z u).symm.trans (h.trans (dnu F hg U b z v))))

theorem spans_nu (b : base F hg U) (z : (F.geom.norm (oldBase F hg U b)).surface.carrier)
    (h : Function.Surjective (mfderiv 𝓘(ℝ,TotalModel g (n+r)) 𝓘(ℝ,BaseModel g (n+r))
      (proj F hg U) (nu F hg U b z)))
    (v : TotalModel g (n+r)) (hv : (show BaseModel g (n+r) from
      mfderiv 𝓘(ℝ,TotalModel g (n+r)) 𝓘(ℝ,BaseModel g (n+r))
        (proj F hg U) (nu F hg U b z) v) = 0) :
    ∃ w : ℂ, (show TotalModel g (n+r) from
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,TotalModel g (n+r)) (nu F hg U b) z w) = v := by
  obtain ⟨hu,hs⟩ := (vertical_iff F hg U _ _).mp hv
  obtain ⟨w,hw⟩ := (F.geom.norm _).spans z ((regular F hg U _).mp h) _ hu
  refine ⟨w,(dnu F hg U b z w).trans ?_⟩
  exact (congrArg (totalChange hg r) (Prod.ext hw hs.symm)).trans ((totalChange hg r).apply_symm_apply v)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad
