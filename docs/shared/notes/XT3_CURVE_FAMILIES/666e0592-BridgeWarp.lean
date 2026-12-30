import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeChart

/-! The original warped charts embed unchanged into the extended family. -/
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


def embed : Fib S t → Fib (plus S) t := Sum.inl
def sphere : RiemannSphere → Fib (plus S) t := Sum.inr

def index : N ⊕ Fin m → (N ⊕ RiemannSphere) ⊕ Fin m := Sum.map Sum.inl id

theorem uc_equal (i : Fin m) (y : N) :
    (plus S).uc i (Sum.inl y) = S.uc i y := by
  rw [uc_apply,uc_apply]
  change chartAt ℂ (Sum.inl (S.p i) : N ⊕ RiemannSphere) (Sum.inl y) -
    chartAt ℂ (Sum.inl (S.p i) : N ⊕ RiemannSphere) (Sum.inl (S.p i)) = _
  rw [left_val,left_val]

theorem psi_value (k : N ⊕ Fin m) (x : N) :
    (plus S).psi t (index k) (Sum.inl x) = S.psi t k x := by
  cases k with
  | inl y => exact left_val y x
  | inr i =>
    change (S.Psi (t.val i) (t.property i)) ((plus S).uc i (Sum.inl x)) =
      (S.Psi (t.val i) (t.property i)) (S.uc i x)
    rw [uc_equal]

theorem psi_inverse (k : N ⊕ Fin m) (z : ℂ) :
    ((plus S).psi t (index k)).symm z = Sum.inl ((S.psi t k).symm z) := by
  cases k with
  | inl y => rfl
  | inr i =>
    change ((plus S).uc i).symm ((S.Psi (t.val i) (t.property i)).symm z) =
      Sum.inl ((S.uc i).symm ((S.Psi (t.val i) (t.property i)).symm z))
    rw [uc_symm_apply,uc_symm_apply]
    have he : chartAt ℂ ((plus S).p i) ((plus S).p i) = chartAt ℂ (S.p i) (S.p i) :=
      left_val _ _
    rw [he]
    rfl

omit [T2Space N] [CompactSpace N] [IsManifold 𝓘(ℂ,ℂ) ω N] in
theorem lift_mem (x y : N) (hy : y ∈ (chartAt ℂ x).source) :
    Sum.inl y ∈ (chartAt ℂ (Sum.inl x : N ⊕ RiemannSphere)).source := by
  have h := (chartAt ℂ (Sum.inl x : N ⊕ RiemannSphere)).map_target
    (show chartAt ℂ x y ∈ (chartAt ℂ (Sum.inl x : N ⊕ RiemannSphere)).target from
      (chartAt ℂ x).map_source hy)
  change Sum.inl ((chartAt ℂ x).symm (chartAt ℂ x y)) ∈ _ at h
  rwa [(chartAt ℂ x).left_inv hy] at h

theorem psi_mem (k : N ⊕ Fin m) {x : N} (hx : x ∈ (S.psi t k).source) :
    Sum.inl x ∈ ((plus S).psi t (index k)).source := by
  cases k with
  | inl y => exact ⟨lift_mem _ _ hx.1,(plus_old S x).mpr hx.2⟩
  | inr i =>
    refine ⟨lift_mem _ _ hx.1,?_⟩
    change ‖(plus S).uc i (Sum.inl x)‖ < S.ρ
    rw [uc_equal]
    exact hx.2

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

