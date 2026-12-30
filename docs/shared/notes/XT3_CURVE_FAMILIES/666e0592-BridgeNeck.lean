import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Assembly.Extract

/-! A point in the neck supplies two smoothing parameters, whose product is
the original deformation parameter. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge


open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
variable {g n : ℕ} {Γ : StableMarked g n} (C : Cfg g n Γ) (e : Fin C.δ)

def origin := C.νfib C.b0 (C.L0 (C.br (e,true)))

theorem origin_node : C.iso0.hom (origin C e) = C.node e := by
  have h := C.iso0.hom_ν (C.L0 (C.br (e,true)))
  have hv : C.lift0 (C.L0 (C.br (e,true))) = C.br (e,true) := C.lift0.toEquiv.right_inv _
  exact h.trans ((congrArg Γ.val.curve.ν hv).trans (C.br_ν e true))

def patch : Set C.T := (C.G.b e).target

theorem origin_in : (origin C e).val ∈ patch C e :=
  C.P0_mem_b (C.H.br_disc (e,true)).1

theorem origin_zero : C.Bk e (origin C e).val = 0 := by
  change C.Bk e (C.P0 (C.br (e,true))) = 0
  rw [C.Bk_P0 (C.H.br_disc (e,true)).1,(C.H.br_disc (e,true)).2,C.t_b0,C.σ_b0]
  simp [neckPt,plumbTotalFwd]
  rfl

def fst (p : C.T) := (C.Bk e p).1
def snd (p : C.T) := (C.Bk e p).2.1

theorem product {p : C.T} (hp : p ∈ patch C e) :
    C.σ (C.proj p) e = fst C e p * snd C e p := by
  let d := C.Bk e p
  have hd : d ∈ (C.G.b e).source := (C.G.b e).map_target hp
  have hx : (show C.G.T from p) = C.G.b e d := ((C.G.b e).right_inv hp).symm
  have hpr := (C.proj_eq_iff p (C.proj p)).1 rfl
  rw [hx,C.G.proj_b e _ hd,Prod.mk.injEq] at hpr
  rw [← hpr.2,C.update_norm]
  rfl

theorem nonzero (b : C.B) (h : (C.obj b).val.curve.nodes = ∅) : C.σ b e ≠ 0 := by
  intro he
  have hd := C.br_ne b he true
  have hh := (C.ν_br b he true).trans (C.ν_br b he false).symm
  have hm : (C.νfib b ((C.Q b).f (show Fib C.S (C.t b) from C.br (e,true)))) ∈
      (C.obj b).val.curve.nodes := ⟨_,_,hd,rfl,Subtype.ext hh.symm⟩
  rw [h] at hm
  exact hm

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

