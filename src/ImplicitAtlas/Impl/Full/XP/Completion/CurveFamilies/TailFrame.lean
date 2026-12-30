import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.TailWindow

/-! Complex structure on the total space of the colliding marked family. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail
open Pad Move Blowup
variable {g n : ℕ} {F : CurveFamilyData g n}
variable {a : F.B} {i : Fin n}
namespace Tube
variable (S : Tube F a i) (hg : stableRange g n)

def seed : S.U := ⟨0,S.hz⟩

theorem exists_base : Nonempty S.V := ⟨a,S.ha⟩

theorem exists_total : Nonempty (restrictTotal F S.V S.V.isOpen) :=
  ⟨F.F.mark i a,show F.F.proj (F.F.mark i a) ∈ S.V by rw [F.F.mark_section]; exact S.ha⟩

def dim_change (h : stableRange g n) : Plane (BaseModel g n) ≃L[ℂ] TotalModel g (n+1) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    unfold Plane BaseModel TotalModel
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun,
      Module.finrank_self, Module.finrank_fin_fun]
    unfold stableRange at h
    omega)

def along : PartialHomeomorph (S.Old hg) (Plane (BaseModel g n)) :=
  extra (totalChange hg 1) S.U S.seed
    (cut (restrictTotal F S.V S.V.isOpen) S.exists_total S.φ) (addPoint (BaseModel g n))

def baseChart : PartialHomeomorph (S.Base hg) (ℂ × BaseModel g n) :=
  extra (baseChange hg 1) S.U S.seed
    (cut S.V S.exists_base (chartAt (BaseModel g n) a)) (addBase (BaseModel g n))

theorem base_domain (b : S.Base hg) : b ∈ (S.baseChart hg).source := by
  have h := S.coords _ (S.base_mem hg b) 0 S.hz
  exact ⟨⟨trivial,h.1⟩,mem_chart_source (Coord 1) (Pad.right (baseChange hg 1) S.U b)⟩

theorem base_chart_hol :
    ContMDiffOn 𝓘(ℂ,BaseModel g (n+1)) 𝓘(ℂ,ℂ × BaseModel g n) ω (S.baseChart hg)
      (S.baseChart hg).source :=
  extra_hol _ _ _ _ _ (cut_hol _ _ _ (contMDiffOn_chart (I := 𝓘(ℂ,BaseModel g n)) (x := a)))

theorem base_chart_inv :
    ContMDiffOn 𝓘(ℂ,ℂ × BaseModel g n) 𝓘(ℂ,BaseModel g (n+1)) ω (S.baseChart hg).symm
      (S.baseChart hg).target :=
  extra_inv _ _ _ _ _ (cut_inv _ _ _ (contMDiffOn_chart_symm (I := 𝓘(ℂ,BaseModel g n)) (x := a)))

def frame : AnalyticFrame (S.window hg) (BaseModel g n) (TotalModel g (n+1)) where
  φ := S.along hg
  domain := fun p hx => ⟨⟨trivial,hx⟩,mem_chart_source (Coord 1) (Pad.right (totalChange hg 1) S.U p)⟩
  first _ _ := rfl
  second _ _ := rfl
  change := dim_change hg
  chart := extra_hol _ _ _ _ _ (cut_hol _ _ _ S.center.1.2.2.1)
  unchart := extra_inv _ _ _ _ _ (cut_inv _ _ _ S.center.1.2.2.2.1)

abbrev Total := (S.frame hg).Space
def down (p : S.Total hg) := (S.window hg).down p
def line (p : S.Total hg) := (S.window hg).line p
def proj (p : S.Total hg) := S.project hg (S.down hg p)

theorem down_hol : ContMDiff 𝓘(ℂ,TotalModel g (n+1)) 𝓘(ℂ,TotalModel g (n+1)) ω
    (S.down hg) := (S.frame hg).hol_down

theorem hol : ContMDiff 𝓘(ℂ,TotalModel g (n+1)) 𝓘(ℂ,BaseModel g (n+1)) ω (S.proj hg) :=
  (S.proj_hol hg).comp (S.down_hol hg)

theorem proper (K : Set (S.Base hg)) (hK : IsCompact K) : IsCompact (S.proj hg ⁻¹' K) := by
  haveI := (res F S.V).geom.base_hausdorff
  exact (S.window hg).proper _ (map_proper (totalChange hg 1) S.U (baseChange hg 1)
    (res F S.V).hol (res F S.V).proper K hK)

end Tube
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Tail
