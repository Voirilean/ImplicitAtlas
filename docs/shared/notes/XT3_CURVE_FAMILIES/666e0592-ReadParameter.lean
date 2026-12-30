import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.PassiveNorm

/-! A local coordinate reading one added mark recovers its parameter differential. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad

variable {g n r : ℕ} (F : CurveFamilyData g n)
  (hg : stableRange g n) (U : Opens (Coord r))

theorem read_parameter (s : base F hg U → total F hg U)
    (hs : ContMDiff 𝓘(ℂ,BaseModel g (n+r)) 𝓘(ℂ,TotalModel g (n+r)) ω s)
    (b : base F hg U) (v : BaseModel g (n+r))
    (hv : ((totalChange hg r).symm (mfderiv 𝓘(ℂ,BaseModel g (n+r))
      𝓘(ℂ,TotalModel g (n+r)) s b v)).1 = 0)
    (i : Fin r) (κ : F.T → ℂ)
    (hκ : ContMDiffAt 𝓘(ℂ,TotalModel g n) 𝓘(ℂ,ℂ) ω κ (oldTotal F hg U (s b)))
    (he : ∀ t, κ (oldTotal F hg U (s t)) = (right (baseChange hg r) U t).val i) :
    ((baseChange hg r).symm v).2 i = 0 := by
  let π : Coord r →L[ℂ] ℂ := ContinuousLinearMap.proj i
  let a := oldTotal F hg U ∘ s
  let p : base F hg U → U := right (baseChange hg r) U
  let q := fun t => (p t).val
  have hl : ContMDiff 𝓘(ℂ,TotalModel g (n+r)) 𝓘(ℂ,TotalModel g n) ω (oldTotal F hg U) :=
    left_hol (totalChange hg r) U
  have hr : ContMDiff 𝓘(ℂ,BaseModel g (n+r)) 𝓘(ℂ,Coord r) ω p :=
    right_hol (baseChange hg r) U
  have hq : ContMDiff 𝓘(ℂ,BaseModel g (n+r)) 𝓘(ℂ,Coord r) ω q :=
    contMDiff_subtype_val.comp hr
  have ha : (show TotalModel g n from mfderiv 𝓘(ℂ,BaseModel g (n+r))
      𝓘(ℂ,TotalModel g n) a b v) = 0 :=
    (DFunLike.congr_fun (mfderiv_comp b ((hl _).mdifferentiableAt le_top)
      ((hs b).mdifferentiableAt le_top)) v).trans
      ((dleft (totalChange hg r) U (s b) _).trans hv)
  have hb : (show Coord r from mfderiv 𝓘(ℂ,BaseModel g (n+r)) 𝓘(ℂ,Coord r) q b v) =
      ((baseChange hg r).symm v).2 :=
    (DFunLike.congr_fun (mfderiv_opens_cod U p b ((hr b).mdifferentiableAt le_top)) v).trans
      (dright (baseChange hg r) U b v)
  have hκa := mfderiv_comp b (hκ.mdifferentiableAt le_top)
    (((hl.comp hs) b).mdifferentiableAt le_top)
  have hπq := mfderiv_comp b (π.hasMFDerivAt (x := q b)).mdifferentiableAt
    ((hq b).mdifferentiableAt le_top)
  rw [show κ ∘ (oldTotal F hg U ∘ s) = π ∘ q from funext he,
    hπq,π.hasMFDerivAt.mfderiv] at hκa
  exact (congrArg π hb.symm).trans ((DFunLike.congr_fun hκa v).trans
    ((congrArg (fun w : TotalModel g n => (show ℂ from
      mfderiv 𝓘(ℂ,TotalModel g n) 𝓘(ℂ,ℂ) κ (a b) w)) ha).trans (map_zero _)))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad
