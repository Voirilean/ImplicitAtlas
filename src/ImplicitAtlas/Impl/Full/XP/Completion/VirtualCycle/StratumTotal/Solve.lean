import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Slice
import ImplicitAtlas.Impl.Full.VA.StratumTotal.Basic

/-! The stratified complex on the diagonal slices: regraded slice chains, their pushforwards
and the comparison with the vertex complexes. -/

open CategoryTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.StratumTotal ImplicitAtlas.Full.HA
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

variable {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [PartialOrder S] [Fintype S] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (SA : StratifiedAtlas X S ι d) (hv : ClosedStratumValid SA)
  (I : Finset ι) (R : Type) [CommRing R] (K : KSet X)

/-- The chain degree of cochain degree zero on the closed stratum `s`. -/
abbrev sdeg (s : S) : ℤ := SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ)

/-- The regraded slice complex of the closed stratum `s`. -/
abbrev sliceC (s : S) : ComplexOf R :=
  (HA.regradeFunctor R (sdeg SA s)).obj (sliceChains (closedAtlas SA hv s) R I (closedK SA K s))

/-- The slice map into the vertex `(I, I)` of the closed stratum. -/
def sliceToVertex (s : S) :
    sliceC SA hv I R K s ⟶ (partialRel (closedAtlas SA hv s) R I I).obj (closedK SA K s) :=
  (HA.regradeFunctor R (sdeg SA s)).map
    (sliceChainMap (closedAtlas SA hv s) R I (closedK SA K s))

/-- Slice pushforward between closed strata, raising the degree by `k`. -/
def slicePush {s t : S} (hst : s ≤ t) (k : ℤ)
    (hk : SA.baseStrata.dim t = SA.baseStrata.dim s + k) (q q' : ℤ) (hq : q' = q + k) :
    (sliceC SA hv I R K s).X q →ₗ[R] (sliceC SA hv I R K t).X q' :=
  regradeShift (fun i => ((slPush SA hv I R K hst).f i).hom) (sdeg SA s) (sdeg SA t) q q'
    (by unfold sdeg; omega)

theorem slicePush_d {s t : S} (hst : s ≤ t) (k : ℤ)
    (hk : SA.baseStrata.dim t = SA.baseStrata.dim s + k) (q q' q1 q1' : ℤ) (hq : q' = q + k)
    (hq1 : q1' = q1 + k) (h1 : q1 = q + 1) (x : (sliceC SA hv I R K s).X q) :
    (sliceC SA hv I R K t).d q' q1' (slicePush SA hv I R K hst k hk q q' hq x) =
      slicePush SA hv I R K hst k hk q1 q1' hq1 ((sliceC SA hv I R K s).d q q1 x) :=
  regradeShift_d _ (fun i j y => ConcreteCategory.congr_hom
    ((slPush SA hv I R K hst).comm i j) y) _ _ _ _ _ _ _ _ h1 x

theorem sliceToVertex_push {s t : S} (hst : s ≤ t) (k : ℤ)
    (hk : SA.baseStrata.dim t = SA.baseStrata.dim s + k) (q q' : ℤ) (hq : q' = q + k)
    (x : (sliceC SA hv I R K s).X q) :
    (sliceToVertex SA hv I R K t).f q' (slicePush SA hv I R K hst k hk q q' hq x) =
      pushComp SA hv R K hst k hk I I q q' hq ((sliceToVertex SA hv I R K s).f q x) := by
  have key : slPush SA hv I R K hst ≫ sliceChainMap (closedAtlas SA hv t) R I (closedK SA K t) =
      sliceChainMap (closedAtlas SA hv s) R I (closedK SA K s) ≫
        fixStratum SA hv I I R K hst := slPush_slice SA hv I R K hst
  by_cases h : q ≤ sdeg SA s
  · obtain ⟨i, hi⟩ : ∃ i : ℕ, (sdeg SA s) - (i : ℤ) = q := ⟨(sdeg SA s - q).toNat, by omega⟩
    have hi' : sdeg SA t - (i : ℤ) = q' := by unfold sdeg at hi ⊢; omega
    subst hi
    subst hi'
    unfold slicePush pushComp sliceToVertex
    rw [regradeShift_eq _ _ _ _ _ _ i rfl]
    erw [regradeShift_eq _ _ _ _ _ _ i rfl]
    have n1 := fun (n : ℤ) (C D : ChainComplex (ModuleCat.{0} R) ℕ) (f : C ⟶ D) =>
      HomologicalComplex.extendMap_f f (ImplicitAtlas.chainIndex n) (i := i)
        (i' := n - (i : ℤ)) rfl
    simp only [HA.regradeFunctor, ComplexShape.Embedding.extendFunctor_map, n1,
      ModuleCat.hom_comp, LinearMap.comp_apply]
    have hinv : ∀ (C : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℤ) (z : C.X i),
        (C.extendXIso (ImplicitAtlas.chainIndex n) (i := i) (i' := n - (i : ℤ)) rfl).hom.hom
          ((C.extendXIso (ImplicitAtlas.chainIndex n) (i := i) (i' := n - (i : ℤ)) rfl).inv.hom z)
          = z := fun C n z => ConcreteCategory.congr_hom
      (C.extendXIso (ImplicitAtlas.chainIndex n) (i := i) (i' := n - (i : ℤ)) rfl).inv_hom_id z
    erw [hinv, hinv]
    have k' := ConcreteCategory.congr_hom (congrArg (fun φ => φ.f i) key)
      ((((sliceChains (closedAtlas SA hv s) R I (closedK SA K s)).extendXIso
        (ImplicitAtlas.chainIndex (sdeg SA s)) (i := i) (i' := sdeg SA s - (i : ℤ)) rfl).hom.hom) x)
    exact congrArg _ k'
  · have hz : Limits.IsZero ((sliceC SA hv I R K s).X q) := by
      apply HomologicalComplex.isZero_extend_X
      intro i
      change sdeg SA s - (i : ℤ) ≠ q
      omega
    have x0 : x = 0 := by
      have := ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) x
      exact this
    rw [x0]
    simp only [map_zero]

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
end
