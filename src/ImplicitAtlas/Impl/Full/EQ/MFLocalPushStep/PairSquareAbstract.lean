import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Composite.Basic
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.Fixed.Basic

/-!
# Abstract pair-chain naturality square for `EQ_MF_LOCAL_PUSH_STEP`

1. `readFixed_induced`: `readFixed` reads `VA.fixedMap ... g` (for an induced chain map `g`) as
   `TensorProduct.map (pushSpace R f hf n) LinearMap.id`.
2. `stepCanonical_push_comm`: abstract naturality square for two `StepData` sharing `(e, seed, obsEquiv)`.
-/

noncomputable section
open CategoryTheory
open scoped Classical TensorProduct

namespace ImplicitAtlas.Full.EQ.MFLocalPushStep

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Composite

set_option maxHeartbeats 1000000

private abbrev relabelWith {I I' A A' X V R : Type} [TopologicalSpace X] [TopologicalSpace V]
    [CommRing R] {Y : MFSet I} {Y' : MFSet I'} {T : Set X} {U : Set V}
    {F F' : ObsSpace} {New : Type} [Fintype New]
    (κ : StepData R Y Y' A A' X V T U F F' New)
    (oA : LinearOrder A) (oA' : LinearOrder A') (n : ℕ) :=
  @StepData.relabelPair R _ I I' Y Y' A A' X V _ _ T U F F' New _ κ oA oA' n

/-- `readFixed` reads an induced equivariant chain map as `pushSpace ⊗ id`. -/
theorem readFixed_induced {I A X V R : Type} [TopologicalSpace X] [TopologicalSpace V] [CommRing R]
    {Y : MFSet I} {T : Set X} {U : Set V}
    {ι : Type} [DecidableEq ι] [Fintype ι] (L : GA.Labels.{0,0} ι)
    (M : MFPairModel Y A T R) (O : MFPairModel Y A U R)
    (actM : GA.Gamma L Finset.univ → (M.C ⟶ M.C))
    (actO : GA.Gamma L Finset.univ → (O.C ⟶ O.C))
    (f : C(X, V)) (hf : Set.MapsTo f T U) (g : M.C ⟶ O.C) (hg : M.Induced O f g)
    (heq : ∀ γ, actM γ ≫ g = g ≫ actO γ) (n : ℕ)
    (x : (VA.fixedChains R L Finset.univ M.C actM).X n) :
    readFixed L O actO n
        (((VA.fixedMap R L Finset.univ M.C actM O.C actO g heq).f n).hom x) =
      TensorProduct.map (pushSpace R f hf n) LinearMap.id (readFixed L M actM n x) := by
  have hrep : (O.rep n).toLinearMap ∘ₗ (g.f n).hom ∘ₗ (M.rep n).symm.toLinearMap =
      pushSpace R f hf n := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | tmul r q =>
      obtain ⟨c, rfl⟩ := (mfPairSupported Y A T n).mkQ_surjective q
      change O.rep n ((g.f n).hom ((M.rep n).symm (r ⊗ₜ[ℤ] (mfPairSupported Y A T n).mkQ c))) =
        r ⊗ₜ[ℤ] (augmentedSubspaceChains Y A U n).mkQ
          (augmentedPush Y Y A X V (FaceIndex.Hom.id Y.toFaceIndex) f n c)
      rw [hg n r c, ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.Fixed.push_id_eq]
      rfl
  have hmap : TensorProduct.map (O.rep n).toLinearMap
        (LinearMap.id (R := R) (M := Module.Dual R (GA.ObsLine L Finset.univ R))) ∘ₗ
      TensorProduct.map (g.f n).hom LinearMap.id =
    TensorProduct.map (pushSpace R f hf n) LinearMap.id ∘ₗ
      TensorProduct.map (M.rep n).toLinearMap LinearMap.id := by
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp]
    congr 1
    apply LinearMap.ext
    intro v
    have h := LinearMap.congr_fun hrep ((M.rep n) v)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h
    exact h
  exact LinearMap.congr_fun hmap (VA.fixedVal R L Finset.univ M.C actM n x)

private theorem liftObs_refl {R A : Type} [CommRing R] :
    ∀ (k : ℕ) (s : Fin k → Seed R A) (F : ObsSpace),
      liftObs R k s F F (ContinuousLinearEquiv.refl ℝ F.V) =
        ContinuousLinearEquiv.refl ℝ (obsAll R k s F).V
  | 0, _, _ => rfl
  | k + 1, s, F => by
    change liftObs R k (Fin.tail s) (F.prod (s 0).obs) (F.prod (s 0).obs)
        ((ContinuousLinearEquiv.refl ℝ F.V).prod (ContinuousLinearEquiv.refl ℝ (s 0).obs.V)) = _
    have hprod : (ContinuousLinearEquiv.refl ℝ F.V).prod
          (ContinuousLinearEquiv.refl ℝ (s 0).obs.V) =
        ContinuousLinearEquiv.refl ℝ (F.prod (s 0).obs).V := by
      ext ⟨x, y⟩ <;> rfl
    rw [hprod]
    exact liftObs_refl k (Fin.tail s) (F.prod (s 0).obs)

private theorem pairCast_pushSpace {I A X V R : Type} [TopologicalSpace X] [TopologicalSpace V]
    [CommRing R] {Y : MFSet I} {T : Set X} {U : Set V}
    (f : C(X, V)) (hf : Set.MapsTo f T U) {a b : ℕ} (hab : a = b) :
    pushSpace R (Y := Y) (A := A) f hf b ∘ₗ (pairCast R hab).toLinearMap =
      (pairCast R hab).toLinearMap ∘ₗ pushSpace R (Y := Y) (A := A) f hf a := by
  subst hab
  rfl

private theorem step_rhs_congr {I A' X' V' R : Type} [LinearOrder A'] [TopologicalSpace X']
    [TopologicalSpace V'] [CommRing R] {Y : MFSet I} {T' : Set X'} {U' : Set V'} {F F' : ObsSpace}
    {k : ℕ} (s₁ s₂ : Fin k → Seed R A') (hs : s₁ = s₂)
    (e₁ : (obsAll R k s₁ F).V ≃L[ℝ] F'.V) (e₂ : (obsAll R k s₂ F).V ≃L[ℝ] F'.V)
    (he : HEq e₁ e₂)
    {n m : ℕ} (h₁ : degAll R k s₁ n = m) (h₂ : degAll R k s₂ n = m)
    (p₁ : PairChain R Y A' (spaceAll R k s₁ (TopCat.of X')) (subAll R k s₁ (TopCat.of X') T')
        (degAll R k s₁ n) →ₗ[R] PairChain R Y A' V' U' (degAll R k s₁ n))
    (p₂ : PairChain R Y A' (spaceAll R k s₂ (TopCat.of X')) (subAll R k s₂ (TopCat.of X') T')
        (degAll R k s₂ n) →ₗ[R] PairChain R Y A' V' U' (degAll R k s₂ n))
    (hp : HEq p₁ p₂) :
    TensorProduct.map ((pairCast R h₁).toLinearMap ∘ₗ p₁) (lineCast R (obsAll R k s₁ F) F' e₁) ∘ₗ
      crossAll R Y k s₁ (TopCat.of X') T' F n =
    TensorProduct.map ((pairCast R h₂).toLinearMap ∘ₗ p₂) (lineCast R (obsAll R k s₂ F) F' e₂) ∘ₗ
      crossAll R Y k s₂ (TopCat.of X') T' F n := by
  subst hs
  cases he
  cases hp
  rfl

theorem pairCast_rfl_toLinearMap
    {I A X R : Type} [TopologicalSpace X] [CommRing R]
    {Y : MFSet I} {T : Set X} {m : ℕ} :
    (pairCast R (Y := Y) (A := A) (X := X) (T := T) (rfl : m = m)).toLinearMap =
      LinearMap.id := by
  apply LinearMap.ext; intro x; rfl

/-- Abstract naturality square for two `StepData` sharing `(e, seed, obsEquiv)` with `φ = id`. -/
theorem stepCanonical_push_comm
    {I A A' X X' V V' R : Type} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace V] [TopologicalSpace V'] [CommRing R]
    {Y : MFSet I} {T : Set X} {T' : Set X'} {U : Set V} {U' : Set V'}
    {F F' : ObsSpace} {New : Type} [Fintype New]
    (κ : StepData R Y Y A A' X V T U F F' New)
    (κ' : StepData R Y Y A A' X' V' T' U' F F' New)
    (hφ : κ.φ = FaceIndex.Hom.id Y.toFaceIndex)
    (hφ' : κ'.φ = FaceIndex.Hom.id Y.toFaceIndex)
    (he : κ.e = κ'.e)
    (hseed : κ.seed = κ'.seed)
    (hobs : HEq κ.obsEquiv κ'.obsEquiv)
    (π : C(X, X')) (hπ : Set.MapsTo π T T')
    (π' : C(V, V')) (hπ' : Set.MapsTo π' U U')
    (hcomm : ∀ (x : X) (v : (c : New) → (κ.seed c).obs.V),
      π' (κ.g (x, v)) = κ'.g (π x, cast (by rw [hseed]) v))
    (o1 : LinearOrder A) (o2 : LinearOrder A')
    {k : ℕ} (en : Fin k ≃ New) (n : ℕ)
    (hdeg : n + κ.degree = n + κ'.degree) :
    TensorProduct.map ((pairCast R hdeg).toLinearMap ∘ₗ pushSpace R π' hπ' (n + κ.degree))
          LinearMap.id ∘ₗ stepCanonical κ o1 o2 en n =
      stepCanonical κ' o1 o2 en n ∘ₗ
        TensorProduct.map (pushSpace R π hπ n) LinearMap.id := by
  rcases κ with ⟨φ, hvalid, e, seed, g, hg, obsEquiv⟩
  rcases κ' with ⟨φ', hvalid', e', seed', g', hg', obsEquiv'⟩
  dsimp only at hφ hφ' he hseed hobs hcomm hdeg
  subst hφ; subst hφ'; subst he; subst hseed
  cases hobs
  let κ : StepData R Y Y A A' X V T U F F' New :=
    ⟨FaceIndex.Hom.id Y.toFaceIndex, hvalid, e, seed, g, hg, obsEquiv⟩
  let κ' : StepData R Y Y A A' X' V' T' U' F F' New :=
    ⟨FaceIndex.Hom.id Y.toFaceIndex, hvalid', e, seed, g', hg', obsEquiv⟩
  rw [pairCast_rfl_toLinearMap, LinearMap.id_comp]
  letI : LinearOrder A := o1
  letI : LinearOrder A' := o2
  have h1 : TensorProduct.map (κ'.relabelPair n) (LinearMap.id (R := R) (M := Line R F)) ∘ₗ
        TensorProduct.map (pushSpace R (A := A) π hπ n) LinearMap.id =
      TensorProduct.map (pushSpace R (A := A') π hπ n) LinearMap.id ∘ₗ
        TensorProduct.map (κ.relabelPair n) LinearMap.id := by
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp]
    congr 1
    exact @rl_pp R _ _ _ _ _ _ _ _ _ _ _ o1 o2 e (FaceIndex.Hom.id Y.toFaceIndex)
      (valid_id Y) π T T' hπ n
  have h2 := crossAll_naturality R (A := A')
    (FaceIndex.Hom.id Y.toFaceIndex) (valid_id Y) k (κ.seeds en)
    (TopCat.of X) (TopCat.of X') π T T' hπ F F (ContinuousLinearEquiv.refl ℝ F.V) n
  rw [lineCast_refl, liftObs_refl, lineCast_refl] at h2
  have hpp : pp R (A := A') (FaceIndex.Hom.id Y.toFaceIndex) π hπ n =
      pushSpace R (A := A') π hπ n := rfl
  rw [hpp] at h2
  have h3 : pushSpace R (A := A') π' hπ' (degAll R k (κ.seeds en) n) ∘ₗ κ.pushPair en n =
      κ'.pushPair en n ∘ₗ
        pp R (A := A') (FaceIndex.Hom.id Y.toFaceIndex)
          (liftMap R k (κ.seeds en) (TopCat.of X) (TopCat.of X') π)
          (liftMap_mapsTo R k (κ.seeds en) (TopCat.of X) (TopCat.of X') π T T' hπ)
          (degAll R k (κ.seeds en) n) := by
    have hL := pp_pp R (A := A') (FaceIndex.Hom.id Y.toFaceIndex) (valid_id Y)
      (FaceIndex.Hom.id Y.toFaceIndex) (valid_id Y) (κ.enumMap en) π'
      (κ.enumMap_mapsTo en) hπ' (degAll R k (κ.seeds en) n)
    have hR := pp_pp R (A := A') (FaceIndex.Hom.id Y.toFaceIndex) (valid_id Y)
      (FaceIndex.Hom.id Y.toFaceIndex) (valid_id Y)
      (liftMap R k (κ.seeds en) (TopCat.of X) (TopCat.of X') π) (κ'.enumMap en)
      (liftMap_mapsTo R k (κ.seeds en) (TopCat.of X) (TopCat.of X') π T T' hπ)
      (κ'.enumMap_mapsTo en) (degAll R k (κ.seeds en) n)
    refine hL.trans (Eq.trans ?_ hR.symm)
    unfold pp
    refine pairLift_congr R ?_ _ _
    have hmap : π'.comp (κ.enumMap en) =
        (κ'.enumMap en).comp (liftMap R k (κ.seeds en) (TopCat.of X) (TopCat.of X') π) := by
      ext p
      change π' (g ((collect R k (κ.seeds en) (TopCat.of X) p).1,
          κ.piEnum en (collect R k (κ.seeds en) (TopCat.of X) p).2)) =
        g' ((collect R k (κ.seeds en) (TopCat.of X')
              (liftMap R k (κ.seeds en) (TopCat.of X) (TopCat.of X') π p)).1,
          κ.piEnum en (collect R k (κ.seeds en) (TopCat.of X')
              (liftMap R k (κ.seeds en) (TopCat.of X) (TopCat.of X') π p)).2)
      rw [collect_liftMap]
      exact hcomm _ _
    rw [hmap]
  have h4 : TensorProduct.map (pushSpace R (A := A') π' hπ' (n + κ.degree)) LinearMap.id ∘ₗ
        TensorProduct.map ((pairCast R (κ.degAll_seeds en n)).toLinearMap ∘ₗ κ.pushPair en n)
          (lineCast R (obsAll R k (κ.seeds en) F) F' (κ.obsEnum en)) =
      TensorProduct.map ((pairCast R (κ.degAll_seeds en n)).toLinearMap ∘ₗ κ'.pushPair en n)
          (lineCast R (obsAll R k (κ.seeds en) F) F' (κ.obsEnum en)) ∘ₗ
        TensorProduct.map
          (pp R (A := A') (FaceIndex.Hom.id Y.toFaceIndex)
            (liftMap R k (κ.seeds en) (TopCat.of X) (TopCat.of X') π)
            (liftMap_mapsTo R k (κ.seeds en) (TopCat.of X) (TopCat.of X') π T T' hπ)
            (degAll R k (κ.seeds en) n))
          LinearMap.id := by
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id]
    refine congrArg₂ TensorProduct.map ?_ rfl
    calc pushSpace R (A := A') π' hπ' (n + κ.degree) ∘ₗ
            ((pairCast R (κ.degAll_seeds en n)).toLinearMap ∘ₗ κ.pushPair en n)
        = (pushSpace R (A := A') π' hπ' (n + κ.degree) ∘ₗ
            (pairCast R (κ.degAll_seeds en n)).toLinearMap) ∘ₗ κ.pushPair en n := by
            rw [LinearMap.comp_assoc]
      _ = ((pairCast R (κ.degAll_seeds en n)).toLinearMap ∘ₗ
            pushSpace R (A := A') π' hπ' (degAll R k (κ.seeds en) n)) ∘ₗ κ.pushPair en n := by
            rw [pairCast_pushSpace]
      _ = (pairCast R (κ.degAll_seeds en n)).toLinearMap ∘ₗ
            (pushSpace R (A := A') π' hπ' (degAll R k (κ.seeds en) n) ∘ₗ κ.pushPair en n) := by
            rw [LinearMap.comp_assoc]
      _ = (pairCast R (κ.degAll_seeds en n)).toLinearMap ∘ₗ
            (κ'.pushPair en n ∘ₗ pp R (A := A') (FaceIndex.Hom.id Y.toFaceIndex)
              (liftMap R k (κ.seeds en) (TopCat.of X) (TopCat.of X') π)
              (liftMap_mapsTo R k (κ.seeds en) (TopCat.of X) (TopCat.of X') π T T' hπ)
              (degAll R k (κ.seeds en) n)) := by
            rw [h3]
      _ = ((pairCast R (κ.degAll_seeds en n)).toLinearMap ∘ₗ κ'.pushPair en n) ∘ₗ
            pp R (A := A') (FaceIndex.Hom.id Y.toFaceIndex)
              (liftMap R k (κ.seeds en) (TopCat.of X) (TopCat.of X') π)
              (liftMap_mapsTo R k (κ.seeds en) (TopCat.of X) (TopCat.of X') π T T' hπ)
              (degAll R k (κ.seeds en) n) := by
            rw [LinearMap.comp_assoc]
  have hsq : TensorProduct.map (pushSpace R (A := A') π' hπ' (n + κ.degree)) LinearMap.id ∘ₗ
        (TensorProduct.map ((pairCast R (κ.degAll_seeds en n)).toLinearMap ∘ₗ κ.pushPair en n)
            (lineCast R (obsAll R k (κ.seeds en) F) F' (κ.obsEnum en)) ∘ₗ
          crossAll R Y k (κ.seeds en) (TopCat.of X) T F n ∘ₗ
          TensorProduct.map (κ.relabelPair n) LinearMap.id) =
      (TensorProduct.map ((pairCast R (κ.degAll_seeds en n)).toLinearMap ∘ₗ κ'.pushPair en n)
          (lineCast R (obsAll R k (κ.seeds en) F) F' (κ.obsEnum en)) ∘ₗ
        crossAll R Y k (κ.seeds en) (TopCat.of X') T' F n ∘ₗ
        TensorProduct.map (κ'.relabelPair n) LinearMap.id) ∘ₗ
        TensorProduct.map (pushSpace R (A := A) π hπ n) LinearMap.id := by
    apply LinearMap.ext
    intro x
    have e4 := LinearMap.congr_fun h4
      (crossAll R Y k (κ.seeds en) (TopCat.of X) T F n
        (TensorProduct.map (κ.relabelPair n) LinearMap.id x))
    have e2 := LinearMap.congr_fun h2 (TensorProduct.map (κ.relabelPair n) LinearMap.id x)
    have e1 := LinearMap.congr_fun h1 x
    simp only [LinearMap.comp_apply] at e1 e2 e4 ⊢
    rw [e4, ← e2, ← e1]
  have hrhs := step_rhs_congr (κ.seeds en) (κ'.seeds en) rfl
    (κ.obsEnum en) (κ'.obsEnum en) HEq.rfl
    (κ.degAll_seeds en n) (κ'.degAll_seeds en n)
    (κ'.pushPair en n) (κ'.pushPair en n) HEq.rfl
  unfold stepCanonical StepData.canonical
  refine hsq.trans ?_
  have hrhs' := congrArg (· ∘ₗ TensorProduct.map (κ'.relabelPair n) LinearMap.id) hrhs
  simp only [LinearMap.comp_assoc] at hrhs'
  exact congrArg (· ∘ₗ TensorProduct.map (pushSpace R (A := A) π hπ n) LinearMap.id) hrhs'

end ImplicitAtlas.Full.EQ.MFLocalPushStep
end
