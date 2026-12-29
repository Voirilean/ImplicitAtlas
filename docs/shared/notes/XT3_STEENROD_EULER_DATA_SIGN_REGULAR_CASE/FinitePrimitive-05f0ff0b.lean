import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Limit.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClass
import ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Augmented.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkCore.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Local
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart.Product
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Euler.Basic
import ImplicitAtlas.Specs.Full.SA.SectionEulerSignReduction
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Cup
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedStalkVanishing.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.SheafEquivalence
import ImplicitAtlas.Impl.Full.VA.PartialOrientation.Rel.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 500000

section Absolute
open scoped Classical DirectSum
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Limit
  (relClass_eq_zero_iff)

variable {X R : Type} [TopologicalSpace X] [CommRing R]
    (F : HA.OpenModule R X) (p : ℕ)

def markNone (V : HA.OpenCechCover X) : PairCover X ⊥ :=
  ⟨V, ∅, fun _ h => h.elim, fun _ h => h.elim⟩

theorem unmarked {V : HA.OpenCechCover X} (c : HA.CechCochains F V p) :
    c ∈ relVanishing F V ∅ p := fun _ h => (h 0).elim

theorem openClass_zero {V : HA.OpenCechCover X} (c : HA.CechCochains F V p)
    (hc : c ∈ HA.cechCocycles F V p)
    (hz : HA.CompactCech.openClass F V p c hc = 0) :
    ∃ (W : PairCover X ⊥) (f : PairCoverMap (ContinuousMap.id X) (markNone V) W),
      f.pull (idCoeff F) p c ∈ relCoboundaries F W p := by
  let T : HA.CechAmbient F p →ₗ[R] RelAmbient F ⊥ p :=
    DirectSum.toModule R (HA.OpenCechCover X) _ (fun U => relIn F ⊥ p (markNone U))
  have ht (U : HA.OpenCechCover X) (a : HA.CechCochains F U p) :
      T (openCechIn F p U a) = relIn F ⊥ p (markNone U) a := DirectSum.toModule_lof (R := R) _ _
  have hb : HA.cechRel Set.univ F p ≤ (relB F ⊥ p).comap T := by
    refine sup_le (iSup_le fun U => iSup_le fun _ => ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨a, ha, rfl⟩
      change T (openCechIn F p U a) ∈ relB F ⊥ p
      rw [ht]
      refine Submodule.mem_sup_left (Submodule.mem_iSup_of_mem (markNone U) ⟨a, ?_, rfl⟩)
      cases p with
      | zero => exact ha
      | succ p =>
        obtain ⟨x, hx, rfl⟩ := ha
        exact ⟨x, ⟨hx, unmarked F p x⟩, rfl⟩
    · rintro _ ⟨U, W, _, _, f, a, ha, rfl⟩
      let g : PairCoverMap (ContinuousMap.id X) (markNone U) (markNone W) :=
        ⟨f.toFun, fun i => f.le i, fun _ h => h.elim⟩
      change T (openCechIn F p W _ - openCechIn F p U a) ∈ relB F ⊥ p
      rw [map_sub, ht, ht]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨markNone U, markNone W, g,
        a, ⟨ha, unmarked F p a⟩, rfl⟩)
  apply (relClass_eq_zero_iff (markNone V) c ⟨hc, unmarked F p c⟩).mp
  unfold relClass
  rw [Submodule.Quotient.mk_eq_zero]
  change relIn F ⊥ p (markNone V) c ∈ relB F ⊥ p
  rw [← ht]
  apply hb
  exact (Submodule.Quotient.mk_eq_zero ((HA.cechRel Set.univ F p).comap (HA.cechZ Set.univ F p).subtype)).mp hz

open ImplicitAtlas.Full.XP.CechOpenBasics
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Limit
  (comp pull_comp)

/-- A zero class on a compact space becomes a coboundary on a finite refinement. -/
theorem finite_primitive [CompactSpace X] {V : HA.OpenCechCover X}
    (c : HA.CechCochains F V p) (hc : c ∈ HA.cechCocycles F V p)
    (hz : HA.CompactCech.openClass F V p c hc = 0) :
    ∃ (W : HA.OpenCechCover X) (_ : Finite W.ι)
      (f : PairCoverMap (ContinuousMap.id X) (markNone V) (markNone W)),
      f.pull (idCoeff F) p c ∈ relCoboundaries F (markNone W) p := by
  obtain ⟨U, f, hf⟩ := openClass_zero F p c hc hz
  obtain ⟨W, ⟨k⟩, hW⟩ := exists_finite U.cover
  let g : PairCoverMap (ContinuousMap.id X) U (markNone W) :=
    ⟨k.toFun, fun i => k.le i, fun _ h => h.elim⟩
  refine ⟨W, hW, comp f g, ?_⟩
  have h := g.pull_coboundaries (idCoeff F) p _ hf
  rw [pull_comp]
  exact h

theorem alpha_inj [CompactSpace X] [T2Space X] (hF : HA.OpenSheafCondition F)
    {Φ : HA.openCechH F p →ₗ[R]
      HA.CompactCech.compactCechH (HA.CompactCech.moduleKComplex (HA.alphaToCompact F)) (p : ℤ)}
    (hΦ : HA.CompactCech.IsOpenCompactComparison F p Φ) : Function.Injective Φ := by
  obtain ⟨Ψ, ⟨hΨ, hb⟩, -⟩ := (ImplicitAtlas.Full.XP.cech_alpha_comparison R X).2 F hF p
  have e : Φ = Ψ := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨V, z, hz, rfl⟩ := Data.exists_openClass y
    obtain ⟨m, C, g, hg⟩ := ImplicitAtlas.Full.XP.CechAlpha.exists_data V
    have hc := ImplicitAtlas.Full.XP.CechAlpha.germCocycle (R := R) (X := X) F V p z hz C g hg
    rw [hΦ V z hz C g hg hc, hΨ V z hz C g hg hc]
  exact e.symm ▸ hb.1

end Absolute

section Primitive

open ImplicitAtlas.Full.XP.CechOpenBasics
variable {X Y R : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [CommRing R]
    {F : HA.OpenModule R X} {G : HA.OpenModule R Y} {p : ℕ}

theorem restriction_primitive (i : C(X, Y)) (ψ : G.Hom (HA.directOpen i F))
    (V : PairCover Y ⊥) (a : HA.CechCochains G V.cover p) (ha : a ∈ relCocycles G V p)
    (h : toOpenCechH F ⊥ p (relPull i (A := ⊥) (A' := ⊥) (fun _ h => h) ψ p
      (relClass G ⊥ p V a ha)) = 0) :
    ∃ (W : HA.OpenCechCover X) (_ : Finite W.ι) (f : PairCoverMap i V (markNone W)),
      f.pull ψ p a ∈ relCoboundaries F (markNone W) p := by
  let U := PairCover.comap i (A := ⊥) (A' := ⊥) (fun _ h => h) V
  let g : PairCoverMap i V U := PairCover.comapMap i (fun _ h => h) V
  rw [Data.relPull_relClass, Data.toOpenCechH_relClass] at h
  obtain ⟨W, hW, f, hf⟩ := finite_primitive F p (g.pull ψ p a)
    (g.pull_cocycles ψ p a ha).1 h
  let k : PairCoverMap i V (markNone W) :=
    ⟨g.toFun ∘ f.toFun, fun z _ hx => g.le _ (f.le z hx), fun _ h => h.elim⟩
  have he : f.pull (idCoeff F) p (g.pull ψ p a) = k.pull ψ p a := by
    funext t
    exact F.res_res_apply _ _ _
  exact ⟨W, hW, k, he ▸ hf⟩

end Primitive

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end

