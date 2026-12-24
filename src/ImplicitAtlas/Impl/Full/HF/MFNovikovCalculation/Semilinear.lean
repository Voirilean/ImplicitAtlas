import ImplicitAtlas.Specs.Full.HF.MFNovikovCalculation
import ImplicitAtlas.Impl.Full.HF.MFNovikovCalculation.Reindex

noncomputable section
open scoped Classical
namespace ImplicitAtlas.Full.HF
open FA
section
variable {R S : Type} [Ring R] [Ring S] {G : GradedRingStr R}
  (φ : R ≃+* S)
local instance : RingHomInvPair φ.toRingHom φ.symm.toRingHom := RingHomInvPair.of_ringEquiv φ
local instance : RingHomInvPair φ.symm.toRingHom φ.toRingHom := RingHomInvPair.of_ringEquiv φ.symm
variable (C : DgModule.{0,0} R G)
  {V : Type} [AddCommGroup V] [Module S V]
  (d : V →ₗ[S] V)
  (e : C.toGradedModule.carrier ≃ₛₗ[φ.toRingHom] V)
  (he : ∀ z, e (C.d.toLinearMap z) = d (e z))

abbrev hfEndBoundary := (LinearMap.range d).comap (LinearMap.ker d).subtype
abbrev hfEndHomology := (LinearMap.ker d) ⧸ hfEndBoundary d

def hfCycleForward : LinearMap.ker C.d.toLinearMap →ₛₗ[φ.toRingHom] LinearMap.ker d :=
  (e.toLinearMap.comp (LinearMap.ker C.d.toLinearMap).subtype).codRestrict _ (by
    intro x
    change d (e x.val) = 0
    rw [← he, LinearMap.mem_ker.mp x.property, map_zero])

def hfCycleBackward : LinearMap.ker d →ₛₗ[φ.symm.toRingHom] LinearMap.ker C.d.toLinearMap :=
  (e.symm.toLinearMap.comp (LinearMap.ker d).subtype).codRestrict _ (by
    intro x
    change C.d.toLinearMap (e.symm x.val) = 0
    apply e.injective
    rw [he, e.apply_symm_apply, LinearMap.mem_ker.mp x.property, map_zero])

def hfQuotForward : HF08VertexHomology C →ₛₗ[φ.toRingHom] hfEndHomology d :=
  Submodule.mapQ (hfBoundaries C) (hfEndBoundary d) (hfCycleForward φ C d e he) (by
    intro x hx
    obtain ⟨y,hy⟩ := (show x.val ∈ LinearMap.range C.d.toLinearMap from hx)
    exact ⟨e y, (he y).symm.trans (congrArg e hy)⟩)

def hfQuotBackward : hfEndHomology d →ₛₗ[φ.symm.toRingHom] HF08VertexHomology C :=
  Submodule.mapQ (hfEndBoundary d) (hfBoundaries C) (hfCycleBackward φ C d e he) (by
    intro x hx
    obtain ⟨y,hy⟩ := (show x.val ∈ LinearMap.range d from hx)
    refine ⟨e.symm y, ?_⟩
    apply e.injective
    change e (C.d.toLinearMap (e.symm y)) = e (e.symm x.val)
    rw [he, e.apply_symm_apply, e.apply_symm_apply, hy])

/-- The same semilinear coordinates on cycles and boundaries give
the induced isomorphism; no homology equivalence is assumed. -/
def hfSemilinearHomologyIso : HF08VertexHomology C ≃ₛₗ[φ.toRingHom] hfEndHomology d :=
  LinearEquiv.ofLinear (hfQuotForward φ C d e he) (hfQuotBackward φ C d e he)
    (by
      apply LinearMap.ext
      intro z
      obtain ⟨x,rfl⟩ := (hfEndBoundary d).mkQ_surjective z
      change (hfEndBoundary d).mkQ (hfCycleForward φ C d e he (hfCycleBackward φ C d e he x)) =
        (hfEndBoundary d).mkQ x
      congr 1
      apply Subtype.ext
      exact e.apply_symm_apply x.val)
    (by
      apply LinearMap.ext
      intro z
      obtain ⟨x,rfl⟩ := (hfBoundaries C).mkQ_surjective z
      change (hfBoundaries C).mkQ (hfCycleBackward φ C d e he (hfCycleForward φ C d e he x)) =
        (hfBoundaries C).mkQ x
      congr 1
      apply Subtype.ext
      exact e.symm_apply_apply x.val)

end
end ImplicitAtlas.Full.HF
end



