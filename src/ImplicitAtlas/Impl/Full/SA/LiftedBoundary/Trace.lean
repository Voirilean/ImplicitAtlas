import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.Support
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.Freeness.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Scalars.Result
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.KProjective.ConeLift

/-! Extending the obstruction trace to a closed form on the full complex. -/
open CategoryTheory
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass
noncomputable section
namespace ImplicitAtlas.Full.SA.LiftedBoundary
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R]

/-- The lift of the identity through good truncation supplies the required extension.
No extension principle for linear maps into an arbitrary ring is assumed. -/
theorem trace_extension (V : DR.Cochains R) (hP : DR.isKProjective V)
    (hV : ∀ q : ℤ, 0 < q → ∀ x : V.homology q, x = 0)
    (τ : V.homology 0 →ₗ[R] R) :
    ∃ t : V.X 0 →ₗ[R] R, (∀ c : V.cycles 0, t (V.iCycles 0 c) = τ (V.homologyπ 0 c)) ∧
      ∀ z : V.X (-1), t (V.d (-1) 0 z) = 0 := by
  obtain ⟨g, s, hs⟩ := DR.KProjective.lift_chain_map hP (truncIncl V)
    (truncIncl_quasi V hV) (𝟙 V)
  have hg : (g ≫ truncIncl V).f 0 ≫ V.d 0 1 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (g.f 0 x).2.1 le_rfl
  obtain ⟨k, hk⟩ := exists_cycle_lift V V (g ≫ truncIncl V) hg
  refine ⟨τ.comp ((V.homologyπ 0).hom.comp k.hom), ?_, ?_⟩
  · intro c
    have hd : V.d 0 (0+1) (V.iCycles 0 c) = 0 :=
      congrArg (fun f => f c) (V.iCycles_d 0 (0+1))
    have h := hs 0 (V.iCycles 0 c)
    rw [hd, map_zero, add_zero] at h
    have he : V.homologyπ 0 (k (V.iCycles 0 c) - c) = 0 := by
      apply (DR.HomProduct.kernel_iff V 0 _).mpr
      refine ⟨s 0 (0-1) (V.iCycles 0 c), ?_⟩
      rw [map_sub, hk]
      exact h.symm
    rw [map_sub, sub_eq_zero] at he
    exact congrArg τ he
  · intro z
    change τ (V.homologyπ 0 (k (V.d (-1) 0 z))) = 0
    rw [class_of_boundary V V (g ≫ truncIncl V) k hk, map_zero]

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (h : GA.UnitsAt A.lab R)

include h in
theorem vector_projective : DR.isKProjective (VA.vectorMinus R A.lab Finset.univ) := by
  apply DR.Scalars.kProjective_of_free
  let V := VA.vectorMinus R A.lab Finset.univ
  refine ⟨⟨GA.dimE A.lab Finset.univ, fun i hi => ?_⟩, ?_⟩
  · have hz := VA.vectorMinus_zero R A.lab Finset.univ i (by omega)
    have he : 𝟙 (V.X i) = 0 := hz.eq_of_src _ _
    have ho : ∀ x : V.X i, x = 0 := fun x => ConcreteCategory.congr_hom he x
    exact ⟨fun x y => (ho x).trans (ho y).symm⟩
  · exact (ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.Freeness.proved A R h h).2.2.2
      Finset.univ

/-- The restriction of a closed linear form along an arbitrary lift has the same class
in the dual complex, including over coefficient rings with torsion. -/
theorem read_correction {P : DR.Cochains R}
    (τ : (VA.vectorMinus R A.lab Finset.univ).homology 0 →ₗ[R] R)
    (t : (VA.vectorMinus R A.lab Finset.univ).X 0 →ₗ[R] R)
    (ht : ∀ c, t ((VA.vectorMinus R A.lab Finset.univ).iCycles 0 c) =
      τ ((VA.vectorMinus R A.lab Finset.univ).homologyπ 0 c))
    (hz : ∀ z, t ((VA.vectorMinus R A.lab Finset.univ).d (-1) 0 z) = 0)
    (μ : P ⟶ (VA.virtualRel A R h).obj (VA.fullSupport X))
    (y : P ⟶ DR.placed (ModuleCat.of R R) d) (hy : ReadsVirtual A R h τ μ y) :
    ∃ H : P.X (d+1) →ₗ[R] R, ∀ z : P.X d, DR.readForm y z -
        t ((VA.virtualPush A R h).f 0
          ((((VA.virtualRel A R h).obj (VA.fullSupport X)).XIsoOfEq (add_zero d).symm).hom
            (μ.f d z))) = H (P.d d (d+1) z) := by
  obtain ⟨g, ⟨s, hs⟩, hr⟩ := hy
  have e : d+1 = d+(0+1) := by omega
  refine ⟨t.comp ((s (0+1) 0).comp (P.XIsoOfEq e).hom.hom), fun z => ?_⟩
  obtain ⟨c, hc, hread⟩ := hr z
  rw [hread, ← ht, hc, f_cast μ, ← map_sub]
  have h0 := hs 0 ((P.XIsoOfEq (add_zero d).symm).hom z)
  have h1 := congrArg t h0
  have h_boundary : ∀ z, t ((VA.vectorMinus R A.lab Finset.univ).d (0-1) 0 z) = 0 := hz
  rw [map_add, h_boundary, zero_add] at h1
  have hd : (VA.Offset.translate d P).d 0 (0+1) ((P.XIsoOfEq (add_zero d).symm).hom z) =
      (P.XIsoOfEq e).hom (P.d d (d+1) z) := d_cast P (add_zero d).symm e z
  rw [hd] at h1
  exact h1

end ImplicitAtlas.Full.SA.LiftedBoundary
