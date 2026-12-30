import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeWarp

/-! Test holomorphy separately on the two surface components. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge
open Attach

variable {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
variable {m : ℕ} (S : Setup N m)

variable [T2Space N] [CompactSpace N] [IsManifold 𝓘(ℂ,ℂ) ω N]
variable (t : S.B)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]

theorem embed_transfer (g : Fib (plus S) t → Y) (x : Fib S t) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (embed S t) x ∧
    (ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (g ∘ embed S t) x →
      ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω g (embed S t x)) := by
  let k := S.idx x
  have hx := S.mem_psi_idx t x
  exact local_transfer (embed S t) (S.psi t k) ((plus S).psi t (index k))
    (fun _ h => (S.psi_contMDiffAt t k h).contMDiffWithinAt)
    (fun _ h => (S.psi_symm_contMDiffAt t k h).contMDiffWithinAt)
    (fun _ h => ((plus S).psi_contMDiffAt t (index k) h).contMDiffWithinAt)
    (fun _ h => ((plus S).psi_symm_contMDiffAt t (index k) h).contMDiffWithinAt)
    (psi_inverse S t k) x hx (psi_mem S t k hx) (psi_value S t k x) g

theorem sphere_transfer (g : Fib (plus S) t → Y) (x : RiemannSphere) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (sphere S t) x ∧
    (ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (g ∘ sphere S t) x →
      ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω g (sphere S t x)) := by
  let k : (N ⊕ RiemannSphere) ⊕ Fin m := Sum.inl (Sum.inr x)
  exact local_transfer (sphere S t) (chartAt ℂ x) ((plus S).psi t k)
    (contMDiffOn_chart (I := 𝓘(ℂ,ℂ)) (x := x))
    (contMDiffOn_chart_symm (I := 𝓘(ℂ,ℂ)) (x := x))
    (fun _ h => ((plus S).psi_contMDiffAt t k h).contMDiffWithinAt)
    (fun _ h => ((plus S).psi_symm_contMDiffAt t k h).contMDiffWithinAt)
    (fun _ => rfl) x (mem_chart_source _ _)
    ⟨mem_chart_source ℂ (Sum.inr x : N ⊕ RiemannSphere),plus_new S x⟩ (right_val _ _) g

theorem embed_hol : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (embed S t) :=
  fun x => (embed_transfer S t id x).1

theorem sphere_hol : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (sphere S t) :=
  fun x => (sphere_transfer S t id x).1

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

