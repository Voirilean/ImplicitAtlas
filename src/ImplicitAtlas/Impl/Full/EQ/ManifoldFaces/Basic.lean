import ImplicitAtlas.Specs.Full.EQ.ManifoldFaces

/-!
# EQ05: basic API for MF-sets and MF chains

Elementary consequences of the definitions in `ImplicitAtlas.Specs.Full.EQ.ManifoldFaces`
(Pardon §8.7.1). Everything conditional on a well-posedness statement says so in its hypotheses.
-/

open Set Filter Topology
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Full.EQ

/-- The class of an orientation and the class of its opposite cancel. -/
theorem OrMod.gen_add_gen_neg {N : ℕ} {A : Set (Euc N)} (o : Orientation A) :
    OrMod.gen o + OrMod.gen (-o) = 0 := by
  unfold OrMod.gen
  rw [← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨o, rfl⟩

/-- The class of the opposite orientation is the negative of the class. -/
theorem OrMod.gen_neg {N : ℕ} {A : Set (Euc N)} (o : Orientation A) :
    OrMod.gen (-o) = -OrMod.gen o :=
  eq_neg_of_add_eq_zero_right (OrMod.gen_add_gen_neg o)

/-- Restriction of a function to a face, unfolded. -/
theorem restrictCell_apply {I X : Type} (Y : FaceIndex I) (i : I) (s : Y.face i)
    (f : Y.cell i → X) (x : Y.cell (Y.child i s)) :
    restrictCell Y i s f x = f (Y.incl i s x) := rfl

/-- Restricting twice along nested faces is restricting along the composite face (the
transitivity part of strictness, Pardon Def. 8.7.3). -/
theorem restrictCell_restrictCell {I X : Type} {Y : FaceIndex I} (hY : strictFaces Y) (i : I)
    (s : Y.face i) (t : Y.face (Y.child i s)) (f : Y.cell i → X) :
    ∃ h : Y.child (Y.child i s) t = Y.child i (Y.parentFace i s t),
      ∀ x : Y.cell (Y.child (Y.child i s) t),
        restrictCell Y (Y.child i s) t (restrictCell Y i s f) x =
          restrictCell Y i (Y.parentFace i s t) f (cast (congrArg Y.cell h) x) := by
  refine ⟨hY.2.1 i s t, fun x => ?_⟩
  simp only [restrictCell]
  rw [hY.2.2.1 i s t (hY.2.1 i s t) x]

/-- The identity morphism has the identity index map. -/
@[simp] theorem FaceIndex.Hom.id_toFun {I : Type} (Y : FaceIndex I) (i : I) :
    (FaceIndex.Hom.id Y).toFun i = i := rfl

/-- Composition of morphisms composes the index maps. -/
@[simp] theorem FaceIndex.Hom.comp_toFun {I I' I'' : Type} {Y : FaceIndex I}
    {Y' : FaceIndex I'} {Y'' : FaceIndex I''} (ψ : Y'.Hom Y'') (φ : Y.Hom Y') (i : I) :
    (ψ.comp φ).toFun i = ψ.toFun (φ.toFun i) := rfl

/-- In degree zero every chain is a cycle. -/
theorem mfCycles_zero {I : Type} (Y : FaceIndex I) (X : Type) [TopologicalSpace X] :
    mfCycles Y X 0 = ⊤ := rfl

/-- Cycles in positive degree are the kernel of the differential. -/
theorem mem_mfCycles_succ {I : Type} (Y : FaceIndex I) (X : Type) [TopologicalSpace X] (n : ℕ)
    (c : mfChain Y X (n + 1)) : c ∈ mfCycles Y X (n + 1) ↔ mfDiff Y X n c = 0 :=
  LinearMap.mem_ker

/-- Granted `d ∘ d = 0` (`MFSquareZero`), boundaries are cycles. -/
theorem mfBoundaries_le_mfCycles (hsq : MFSquareZero) {I : Type} (Y : MFSet I) (X : Type)
    [TopologicalSpace X] (n : ℕ) :
    mfBoundaries Y.toFaceIndex X n ≤ mfCycles Y.toFaceIndex X n := by
  cases n with
  | zero => exact le_top
  | succ m =>
    rintro _ ⟨c, rfl⟩
    exact (mem_mfCycles_succ Y.toFaceIndex X m _).2
      (LinearMap.congr_fun (hsq Y X m) c)

end ImplicitAtlas.Full.EQ

end
