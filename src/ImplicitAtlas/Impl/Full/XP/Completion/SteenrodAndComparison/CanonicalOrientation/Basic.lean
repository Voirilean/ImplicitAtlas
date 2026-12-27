import Mathlib
import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Basic
import ImplicitAtlas.Impl.Full.GA.StabilizerOrientation.Free

/-!
# The canonical orientation of a section atlas

Pardon, arXiv:1309.2370v6, §5.3.1–5.3.2: the atlas of a manifold with obstruction bundle is
locally orientable and `o_X ≅ o_B ⊗ o_E^∨` with the canonical frames.

The covering groups of a section atlas are trivial.  Hence the atlas is locally orientable and
every group order is invertible; some compatible orientation data `(O, e)` exists; the chart-level
canonical frames exist at every regular point; and the gluing lemma assembles them into the fibre
comparison `θ`.
-/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-- **Pardon §5.3.1**: the canonical orientation of the section atlas. -/
theorem proved :
    ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] [T2Space B] (n r : ℕ)
      [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
      (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
      [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
      [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
      [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
      (ι : Type) [DecidableEq ι] (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]
      (A : SectionDataAtlas s ι),
      CanonicalOrientationStatement R s A := by
  intro R _ B _ _ n r _ _ E _ _ _ _ _ _ _ ι _ s _ A
  -- the covering groups are trivial
  have hΓ : ∀ I : Finset ι, Subsingleton (GA.Gamma A.toGA.lab I) := fun I =>
    (inferInstance : Subsingleton (∀ _ : ↥I, Unit))
  have hlo : GA.LocallyOrientable A.toGA :=
    GA.locallyOrientableOver_of_subsingleton A.toGA ℤ hΓ
  have hu : GA.UnitsAt A.toGA.lab R := fun a => by
    have h1 : @Fintype.card (A.toGA.lab.Γ a) (A.toGA.lab.finiteGroup a) = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨(() : Unit), fun y => Subsingleton.elim (α := Unit) y ()⟩
    rw [h1, Nat.cast_one]
    exact isUnit_one
  refine ⟨hlo, fun l => ?_⟩
  obtain ⟨O, e, he⟩ := ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.orientationExists
    ι ↥(VFC.zeros s) ((n : ℤ) - r) A.toGA R hu hlo
  have hK := fun (I : Finset ι) (x : ↥(VFC.zeros s)) (y : A.toGA.Regular I)
      (p : GA.Foot A.toGA.transitions ∅ I y.val (A.toGA.base x))
      (hy : y.val ∉ A.toGA.charts.bd I) =>
    (@Chart.proved R _ B _ _ n r _ _ E _ _ _ _ _ _ _ ι _ s _ A l I x y p hy).exists
  obtain ⟨θ, hθ, hframe⟩ := @Glue.proved R _ B _ _ n r _ _ E _ _ _ _ _ _ _ ι _ s _ A l O e he
    (fun I x y p hy => (hK I x y p hy).choose)
    (fun I x y p hy => (hK I x y p hy).choose_spec)
  exact ⟨O, θ, e, hθ, hframe, he⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation

end
