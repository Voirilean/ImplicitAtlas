import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.PaddedGeometry

/-! Recover the labels from disjoint analytic sections on a parameter extension. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad

variable {g n r : ℕ} (F : CurveFamilyData g n)
  (hg : stableRange g n) (U : Opens (Coord r))

variable
  (σ : Fin (n+r) → base F hg U → total F hg U)
  (hσ : ∀ i, ContMDiff 𝓘(ℂ,BaseModel g (n+r)) 𝓘(ℂ,TotalModel g (n+r)) ω (σ i))
  (hs : ∀ i b, proj F hg U (σ i b) = b)
  (hd : ∀ b, Function.Injective (fun i => σ i b))

def realise (b : base F hg U) :
    (F.obj (oldBase F hg U b)).val.curve.C ≃ₜ ↥((family F hg U σ hσ hs hd).fibre b) :=
  (F.realise _).trans (liftFibre F hg U σ hσ hs hd b)

def labels (b : base F hg U) (i : Fin (n+r)) :=
  (realise F hg U σ hσ hs hd b).symm ⟨σ i b,hs i b⟩

theorem mark (b : base F hg U) (i : Fin (n+r)) :
    (realise F hg U σ hσ hs hd b (labels F hg U σ hσ hs hd b i)).val = σ i b :=
  congrArg Subtype.val ((realise F hg U σ hσ hs hd b).apply_symm_apply ⟨σ i b,hs i b⟩)

theorem legal (b : base F hg U) :
    legalMarks (F.obj (oldBase F hg U b)).val.curve.ν (labels F hg U σ hσ hs hd b) := by
  constructor
  · intro i j h
    apply hd b
    exact (mark F hg U σ hσ hs hd b i).symm.trans
      ((congrArg (fun x => (realise F hg U σ hσ hs hd b x).val) h).trans
        (mark F hg U σ hσ hs hd b j))
  intro i
  rintro ⟨x,y,hxy,hx,hy⟩
  have he : ∀ z, (F.obj (oldBase F hg U b)).val.curve.ν z = labels F hg U σ hσ hs hd b i →
      (fnorm F hg U σ hσ hs hd b).ν (F.norm _ z) = ⟨σ i b,hs i b⟩ := by
    intro z hz
    apply Subtype.ext
    have hh := congrArg (liftFibre F hg U σ hσ hs hd b) (F.descent (oldBase F hg U b) z)
    rw [hz] at hh
    exact (congrArg Subtype.val hh.symm).trans (mark F hg U σ hσ hs hd b i)
  apply hxy
  apply (F.norm _).injective
  apply (fnorm F hg U σ hσ hs hd b).unique_lift _ _ _ ((he x hx).trans (he y hy).symm)
  rw [he x hx]
  exact (geom F hg U σ hσ hs hd).marked_smooth i b

def obj (b : base F hg U) : MarkedCurve g (n+r) :=
  ⟨(F.obj (oldBase F hg U b)).val.curve,labels F hg U σ hσ hs hd b,
    legal F hg U σ hσ hs hd b,(F.obj _).val.genus_eq⟩

def data (hst : ∀ b, IsStable (markedRelation g (n+r)) (obj F hg U σ hσ hs hd b)) :
    CurveFamilyData g (n+r) where
  B := base F hg U
  T := total F hg U
  F := family F hg U σ hσ hs hd
  geom := geom F hg U σ hσ hs hd
  hol := proj_hol F hg U
  proper := by
    haveI := F.geom.base_hausdorff
    exact map_proper (totalChange hg r) U (baseChange hg r) F.hol F.proper
  sections := hσ
  obj b := ⟨obj F hg U σ hσ hs hd b,hst b⟩
  realise := realise F hg U σ hσ hs hd
  mark := mark F hg U σ hσ hs hd
  norm b := F.norm (oldBase F hg U b)
  descent b z := congrArg (liftFibre F hg U σ hσ hs hd b) (F.descent (oldBase F hg U b) z)
  holNorm := nu_hol F hg U

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad
