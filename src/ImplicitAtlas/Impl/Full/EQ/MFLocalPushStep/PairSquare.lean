import ImplicitAtlas.Impl.Full.EQ.MFLocalPushStep.Geom
import ImplicitAtlas.Impl.Full.EQ.MFLocalPushStep.OrderIndep
import ImplicitAtlas.Impl.Full.EQ.MFLocalPushStep.PairSquareAbstract

/-!
# Flow-category pair-chain naturality square for `EQ_MF_LOCAL_PUSH_STEP`

1. `pairChain_tmul_eq_zero_of_univ`: if the relative subspace is `Set.univ`, every element of
   `PairChain R Y A X S n ⊗[R] L` vanishes.
2. `transStep_degree_eq`: `transStep` and `transObsStep` have the same degree (without unfolding
   `Finset.sum`).
3. `canonical_square_same_order`: specialization of `stepCanonical_push_comm` to `transStep` vs
   `transObsStep` under `obstructionProj`.
4. `canonical_square`: removes the same-order assumption via `Order.lean` and `OrderIndep.lean`
   (or empty support).
-/

noncomputable section
open CategoryTheory
open scoped Classical TensorProduct

namespace ImplicitAtlas.Full.EQ.MFLocalPushStep

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Full.FA.AugmentedFlow

private lemma pairChain_tmul_eq_zero_of_univ
    {R I A X L : Type} [CommRing R] [TopologicalSpace X] [AddCommGroup L] [Module R L]
    {Y : MFSet I} {S : Set X} {n : ℕ}
    (hS : S = Set.univ) (z : PairChain R Y A X S n ⊗[R] L) : z = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => rfl
  | add a b ha hb => rw [ha, hb, add_zero]
  | tmul c l =>
    have hc : c = 0 := by
      induction c using TensorProduct.induction_on with
      | zero => rfl
      | add a b ha hb => rw [ha, hb, add_zero]
      | tmul r q =>
        obtain ⟨ch, rfl⟩ := (augmentedSubspaceChains Y A S n).mkQ_surjective q
        have hmem : ch ∈ augmentedSubspaceChains Y A S n := by
          rw [hS]
          exact mem_subspace_univ n ch
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hmem, TensorProduct.tmul_zero]
    rw [hc, TensorProduct.zero_tmul]

private lemma linear_square_apply
    {R M₁ M₂ M₃ M₄ : Type} [CommRing R]
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [AddCommMonoid M₃] [Module R M₃] [AddCommMonoid M₄] [Module R M₄]
    {a : M₂ →ₗ[R] M₄} {f₁ f₂ : M₁ →ₗ[R] M₂} {g : M₃ →ₗ[R] M₄} {b : M₁ →ₗ[R] M₃}
    {z : M₁} (h12 : f₁ = f₂) (hcomm : a ∘ₗ f₂ = g ∘ₗ b) :
    a (f₁ z) = g (b z) := by
  rw [h12]
  exact LinearMap.congr_fun hcomm z

private lemma linear_eq_of_zero
    {R M₁ M₂ M₃ M₄ : Type} [CommRing R]
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [AddCommMonoid M₃] [Module R M₃] [AddCommMonoid M₄] [Module R M₄]
    {a : M₂ →ₗ[R] M₄} {f : M₁ →ₗ[R] M₂} {g : M₃ →ₗ[R] M₄} {b : M₁ →ₗ[R] M₃}
    {z : M₁} (hz : z = 0) :
    a (f z) = g (b z) := by
  rw [hz, map_zero, map_zero, map_zero, map_zero]

section FlowSquare

variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {D : FA.FlowCategoryDiagram Z P}
  {Ab : FA.CornerAtlas D} [∀ t, Finite (Ab.index t)] {R : Type} [CommRing R]
  (geom : FA.AugmentedFlow.AugmentationData Ab R)
  {I : Type} (Y : MFSet I) {t : FA.FlowTriple P} {s u s' u' : D.X.Strata t}
  (h : s ≤ u) (i : s' ≤ u') (l : s ≤ s') (r : u' ≤ u)

/-- `transStep` and `transObsStep` have the same degree because they share the same `seed`. -/
lemma transStep_degree_eq
    (U : Finset (FA.cornerIndex D Ab.index t u))
    (j : FA.cornerIndex D Ab.index t u → FA.cornerIndex D Ab.index t u')
    (hj : Function.Injective j) (hjr : ∀ a, j a = FA.restrIdx Ab.index r a) :
    (CellSteps.transStep geom h i l r Y U U (Finset.Subset.refl U) j hj hjr).degree =
      (CellSteps.transObsStep geom h i l r Y).degree := by
  unfold StepData.degree
  exact congrArg (fun f : CellSteps.NewIdx (Set.range (FA.restrIdx Ab.index r)) → ℕ =>
      ∑ c, f c)
    (rfl : (fun c => ((CellSteps.transStep geom h i l r Y U U (Finset.Subset.refl U) j hj hjr).seed c).obs.dim) =
      (fun c => ((CellSteps.transObsStep geom h i l r Y).seed c).obs.dim))

/-- Same-order naturality square for `transStep` vs `transObsStep` under `obstructionProj`. -/
theorem canonical_square_same_order
    (U : Finset (FA.cornerIndex D Ab.index t u))
    (j : FA.cornerIndex D Ab.index t u → FA.cornerIndex D Ab.index t u')
    (hj : Function.Injective j) (hjr : ∀ a, j a = FA.restrIdx Ab.index r a)
    (o1 o2 : LinearOrder (implicitAtlasIndex D Ab.index t))
    {k : ℕ} (en : Fin k ≃ CellSteps.NewIdx (Set.range (FA.restrIdx Ab.index r))) (n : ℕ) :
    let κ := CellSteps.transStep geom h i l r Y U U (Finset.Subset.refl U) j hj hjr
    let κ' := CellSteps.transObsStep geom h i l r Y
    let π := VA.obstructionProj (closedA geom t h) U U
    let hπ := VA.obstructionProj_mapsTo (closedA geom t h) U U
    let π' := VA.obstructionProj (closedA geom t i) (U.map ⟨j, hj⟩) (U.map ⟨j, hj⟩)
    let hπ' := VA.obstructionProj_mapsTo (closedA geom t i) (U.map ⟨j, hj⟩) (U.map ⟨j, hj⟩)
    let hdeg : n + κ.degree = n + κ'.degree :=
      congrArg (n + ·) (transStep_degree_eq geom Y h i l r U j hj hjr)
    TensorProduct.map ((pairCast R hdeg).toLinearMap ∘ₗ pushSpace R π' hπ' (n + κ.degree))
        LinearMap.id ∘ₗ stepCanonical κ o1 o2 en n =
      stepCanonical κ' o1 o2 en n ∘ₗ
        TensorProduct.map (pushSpace R π hπ n) LinearMap.id :=
  stepCanonical_push_comm
    (CellSteps.transStep geom h i l r Y U U (Finset.Subset.refl U) j hj hjr)
    (CellSteps.transObsStep geom h i l r Y)
    rfl rfl rfl rfl HEq.rfl
    (VA.obstructionProj (closedA geom t h) U U)
    (VA.obstructionProj_mapsTo (closedA geom t h) U U)
    (VA.obstructionProj (closedA geom t i) (U.map ⟨j, hj⟩) (U.map ⟨j, hj⟩))
    (VA.obstructionProj_mapsTo (closedA geom t i) (U.map ⟨j, hj⟩) (U.map ⟨j, hj⟩))
    (geom_comm geom Y h i l r U j hj hjr)
    o1 o2 en n
    (congrArg (n + ·) (transStep_degree_eq geom Y h i l r U j hj hjr))

/-- Full naturality square for `transStep` vs `transObsStep`, removing the same-order assumption
via `Order.lean` and `OrderIndep.lean` (or empty support). -/
theorem canonical_square
    (M : MFAtlasAssembly (closedA geom t h) Y (implicitAtlasIndex D Ab.index t) R (geom.units t u))
    (N : MFAtlasAssembly (closedA geom t i) Y (implicitAtlasIndex D Ab.index t) R (geom.units t u'))
    (O : MFObstructionModel Y (implicitAtlasIndex D Ab.index t) R
      (Ab.atlas t u).atlas.lab Finset.univ)
    (O' : MFObstructionModel Y (implicitAtlasIndex D Ab.index t) R
      (Ab.atlas t u').atlas.lab Finset.univ)
    (p : MFLocalPush M O) (p' : MFLocalPush N O')
    (U : Finset (FA.cornerIndex D Ab.index t u))
    (j : FA.cornerIndex D Ab.index t u → FA.cornerIndex D Ab.index t u')
    (hj : Function.Injective j) (hjr : ∀ a, j a = FA.restrIdx Ab.index r a)
    {k : ℕ} (en : Fin k ≃ CellSteps.NewIdx (Set.range (FA.restrIdx Ab.index r))) (n : ℕ)
    (z : PairChain R Y (implicitAtlasIndex D Ab.index t)
        ↥(VA.deform (closedA geom t h) U U)
        (VA.supp (closedA geom t h) U U (VA.fullSupport _))ᶜ n ⊗[R]
      Line R (CellSteps.obsSpace (Ab.atlas t u).atlas.lab)) :
    let κ := CellSteps.transStep geom h i l r Y U U (Finset.Subset.refl U) j hj hjr
    let κ' := CellSteps.transObsStep geom h i l r Y
    let π := VA.obstructionProj (closedA geom t h) U U
    let hπ := VA.obstructionProj_mapsTo (closedA geom t h) U U
    let π' := VA.obstructionProj (closedA geom t i) (U.map ⟨j, hj⟩) (U.map ⟨j, hj⟩)
    let hπ' := VA.obstructionProj_mapsTo (closedA geom t i) (U.map ⟨j, hj⟩) (U.map ⟨j, hj⟩)
    let hdeg : n + κ.degree = n + κ'.degree :=
      congrArg (n + ·) (transStep_degree_eq geom Y h i l r U j hj hjr)
    TensorProduct.map ((pairCast R hdeg).toLinearMap ∘ₗ pushSpace R π' hπ' (n + κ.degree))
        LinearMap.id
        (stepCanonical κ (M.term U U).rel.horiz.indexOrder
          (N.term (U.map ⟨j, hj⟩) (U.map ⟨j, hj⟩)).rel.horiz.indexOrder en n z) =
      stepCanonical κ' O.raw.horiz.indexOrder O'.raw.horiz.indexOrder en n
        (TensorProduct.map (pushSpace R π hπ n) LinearMap.id z) := by
  intro κ κ' π hπ π' hπ' hdeg
  by_cases hx : ∃ x₀ : ↥(VA.deform (closedA geom t h) U U), π x₀ = 0
  · obtain ⟨x₀, hx₀⟩ := hx
    have hA : (∀ a b, @LT.lt _ (M.term U U).rel.horiz.indexOrder.toLT a b ↔
          @LT.lt _ O.raw.horiz.indexOrder.toLT a b) ∨
        ∀ {B W : Type} [TopologicalSpace W] {S : Set W} {m : ℕ}
          (w : PairChain R Y B W S m), w = -w := by
      by_cases hord : ∀ a b, @LT.lt _ (M.term U U).rel.horiz.indexOrder.toLT a b ↔
          @LT.lt _ O.raw.horiz.indexOrder.toLT a b
      · exact Or.inl hord
      · exact Or.inr (pairChain_two_torsion (M.term U U).rel O.raw π (p.raw U) (p.raw_eq U) hord
          x₀ (by simp only [Set.mem_compl_iff, not_not, VA.supp_full_iff]; exact hx₀))
    have hA' : (∀ a b, @LT.lt _ (N.term (U.map ⟨j, hj⟩) (U.map ⟨j, hj⟩)).rel.horiz.indexOrder.toLT a b ↔
          @LT.lt _ O'.raw.horiz.indexOrder.toLT a b) ∨
        ∀ {B W : Type} [TopologicalSpace W] {S : Set W} {m : ℕ}
          (w : PairChain R Y B W S m), w = -w := by
      by_cases hord : ∀ a b,
          @LT.lt _ (N.term (U.map ⟨j, hj⟩) (U.map ⟨j, hj⟩)).rel.horiz.indexOrder.toLT a b ↔
          @LT.lt _ O'.raw.horiz.indexOrder.toLT a b
      · exact Or.inl hord
      · let y₀ := κ.g (x₀, 0)
        have hy₀ : π' y₀ = 0 := by
          have hc := geom_comm geom Y h i l r U j hj hjr x₀ 0
          change π' y₀ = κ'.obsEquiv (π x₀, 0) at hc
          rw [hc, hx₀]
          exact map_zero κ'.obsEquiv
        exact Or.inr (pairChain_two_torsion (N.term (U.map ⟨j, hj⟩) (U.map ⟨j, hj⟩)).rel O'.raw
          π' (p'.raw (U.map ⟨j, hj⟩)) (p'.raw_eq (U.map ⟨j, hj⟩)) hord y₀
          (by simp only [Set.mem_compl_iff, not_not, VA.supp_full_iff]; exact hy₀))
    have hindep := stepCanonical_order_indep κ
      (M.term U U).rel.horiz.indexOrder O.raw.horiz.indexOrder
      (N.term (U.map ⟨j, hj⟩) (U.map ⟨j, hj⟩)).rel.horiz.indexOrder O'.raw.horiz.indexOrder
      hA hA' en n
    refine linear_square_apply (R := R) hindep ?_
    exact canonical_square_same_order geom Y h i l r U j hj hjr
      O.raw.horiz.indexOrder O'.raw.horiz.indexOrder en n
  · push_neg at hx
    have huniv : (VA.supp (closedA geom t h) U U (VA.fullSupport _))ᶜ = Set.univ := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_univ, iff_true, VA.supp_full_iff]
      exact hx x
    refine linear_eq_of_zero (R := R) ?_
    exact pairChain_tmul_eq_zero_of_univ huniv z

end FlowSquare

end ImplicitAtlas.Full.EQ.MFLocalPushStep
end
