import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Basic

/-! Relative MF chains and functoriality, Pardon §8.7.3, (8.7.23)–(8.7.25). -/

open CategoryTheory
open scoped TensorProduct Classical

noncomputable section
namespace ImplicitAtlas.Full.EQ.MFPair

open MFChainOps

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 500000

variable {I A X V W : Type} [TopologicalSpace X] [TopologicalSpace V] [TopologicalSpace W]
  {Y : MFSet I} {T : Set X} {U : Set V} {R : Type} [CommRing R]

private def postGen (f : C(X, V)) (g : AugmentedGen Y A X) : AugmentedGen Y A V :=
  ⟨g.i, g.k, fun x => f (g.f x), f.continuous.comp g.cont⟩

private theorem post_augGen (f : C(X, V)) (n : ℕ) (g : AugmentedGen Y A X)
    (x : AugmentedOr Y A X g) :
    mfPostcompose Y A f n (augGen n g x) = augGen n (postGen f g) x := by
  by_cases hg : AugmentedGen.degree Y A g = n
  · rw [augGen_of_degree hg, augGen_of_degree (g := postGen f g) hg]
    unfold mfPostcompose
    rw [DirectSum.toModule_lof]
    rfl
  · rw [augGen_of_ne hg, augGen_of_ne (g := postGen f g) hg, map_zero]

private theorem post_supported (Y : MFSet I) (A : Type) (f : C(X, V))
    (hf : Set.MapsTo f T U) (n : ℕ) :
    mfPairSupported Y A T n ≤ (mfPairSupported Y A U n).comap (mfPostcompose Y A f n) := by
  refine subspaceChains_le_comap _ _ fun g x _ hg => ?_
  rw [post_augGen]
  refine augGen_mem_subspace _ _ ?_
  rintro _ ⟨z, rfl⟩
  exact hf (hg ⟨z, rfl⟩)

private theorem post_vertical (Y : MFSet I) (A : Type) (f : C(X, V)) (n : ℕ) :
    (mfPostcompose Y A f n).comp (augmentedDiff Y A X n) =
      (augmentedDiff Y A V n).comp (mfPostcompose Y A f (n + 1)) := by
  refine augChain_hom_ext _ _ fun g x _ => ?_
  letI ft := Fintype.ofFinite (Y.toFaceIndex.face g.i)
  letI : Fintype (Y.toFaceIndex.face (postGen f g).i) := ft
  rw [LinearMap.comp_apply, LinearMap.comp_apply, post_augGen, augmentedDiff_augGen,
    augmentedDiff_augGen, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  dsimp only [postGen]
  split_ifs
  · rw [post_augGen]
    rfl
  · exact map_zero _

private theorem post_horizontal (Y : MFSet I) (A : Type) [LinearOrder A] (f : C(X, V)) (n : ℕ) :
    (mfPostcompose Y A f n).comp (augmentedHorizDiff Y A X n) =
      (augmentedHorizDiff Y A V n).comp (mfPostcompose Y A f (n + 1)) := by
  refine augChain_hom_ext _ _ fun g x _ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, post_augGen, augmentedHorizDiff_augGen,
    augmentedHorizDiff_augGen, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [postGen]
  split_ifs
  · rw [map_smul, post_augGen]
    rfl
  · exact map_zero _

private theorem post_total (h : AugmentedHorizontal Y A X) (k : AugmentedHorizontal Y A V)
    (hord : h.indexOrder = k.indexOrder) (f : C(X, V)) (n : ℕ) (x : augmentedChain Y A X (n + 1)) :
    mfPostcompose Y A f n (augmentedTotalDiff h n x) =
      augmentedTotalDiff k n (mfPostcompose Y A f (n + 1) x) := by
  unfold augmentedTotalDiff
  rw [h.d_eq, k.d_eq, hord, LinearMap.add_apply, map_add, LinearMap.add_apply]
  exact congrArg₂ (· + ·) (LinearMap.congr_fun (post_vertical Y A f n) x)
    (LinearMap.congr_fun (@post_horizontal _ _ _ _ _ Y A k.indexOrder f n) x)

private theorem post_id (Y : MFSet I) (A X : Type) [TopologicalSpace X] (n : ℕ) :
    mfPostcompose Y A (ContinuousMap.id X) n = LinearMap.id := by
  refine augChain_hom_ext _ _ fun g x _ => ?_
  rw [post_augGen]
  rfl

private theorem post_comp (Y : MFSet I) (A : Type) (f : C(X, V)) (p : C(V, W)) (n : ℕ) :
    mfPostcompose Y A (p.comp f) n =
      (mfPostcompose Y A p n).comp (mfPostcompose Y A f n) := by
  refine augChain_hom_ext _ _ fun g x _ => ?_
  rw [LinearMap.comp_apply, post_augGen, post_augGen, post_augGen]
  rfl

/-- A map preserving the supported submodules descends, then extends scalars. -/
private def descend {B D : Type} [AddCommGroup B] [AddCommGroup D]
    (R : Type) [CommRing R] (S : Submodule ℤ B) (P : Submodule ℤ D) (F : B →ₗ[ℤ] D)
    (h : S ≤ P.comap F) : TensorProduct ℤ R (B ⧸ S) →ₗ[R] TensorProduct ℤ R (D ⧸ P) :=
  (S.mapQ P F h).baseChange R

private theorem descend_apply {B D : Type} [AddCommGroup B] [AddCommGroup D]
    (S : Submodule ℤ B) (P : Submodule ℤ D) (F : B →ₗ[ℤ] D)
    (h : S ≤ P.comap F) (r : R) (x : B) :
    descend R S P F h (r ⊗ₜ[ℤ] S.mkQ x) = r ⊗ₜ[ℤ] P.mkQ (F x) := by
  rw [descend, LinearMap.baseChange_tmul]
  rfl

private theorem tensor_ext {B : Type} [AddCommGroup B] (S : Submodule ℤ B)
    {D : Type} [AddCommGroup D] [Module R D]
    {F G : TensorProduct ℤ R (B ⧸ S) →ₗ[R] D}
    (h : ∀ (r : R) (x : B), F (r ⊗ₜ[ℤ] S.mkQ x) = G (r ⊗ₜ[ℤ] S.mkQ x)) : F = G := by
  apply LinearMap.ext
  intro y
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul r z =>
    obtain ⟨x, rfl⟩ := S.mkQ_surjective z
    exact h r x
  | add y z hy hz => rw [map_add, map_add, hy, hz]

private theorem total_supported (h : AugmentedHorizontal Y A X) (T : Set X) (n : ℕ) :
    mfPairSupported Y A T (n + 1) ≤ (mfPairSupported Y A T n).comap (augmentedTotalDiff h n) := by
  intro c hc
  change augmentedTotalDiff h n c ∈ mfPairSupported Y A T n
  letI := h.indexOrder
  rw [augmentedTotalDiff, h.d_eq, LinearMap.add_apply]
  exact Submodule.add_mem _ (augmentedDiff_mem_subspace c hc) (augmentedHorizDiff_mem_subspace c hc)

private def term (Y : MFSet I) (A : Type) (T : Set X) (R : Type) [CommRing R] (n : ℕ) :
    ModuleCat.{0} R :=
  ModuleCat.of R (TensorProduct ℤ R (augmentedChain Y A X n ⧸ mfPairSupported Y A T n))

private def boundary (h : AugmentedHorizontal Y A X) (T : Set X) (R : Type) [CommRing R] (n : ℕ) :
    term Y A T R (n + 1) ⟶ term Y A T R n :=
  ModuleCat.ofHom (descend R _ _ (augmentedTotalDiff h n) (total_supported h T n))

private theorem boundary_sq (h : AugmentedHorizontal Y A X) (T : Set X) (R : Type) [CommRing R]
    (n : ℕ) : boundary h T R (n + 1) ≫ boundary h T R n = 0 := by
  apply ModuleCat.hom_ext
  refine tensor_ext (mfPairSupported Y A T (n + 1 + 1)) fun r x => ?_
  change descend R _ _ _ (total_supported h T n)
    (descend R _ _ _ (total_supported h T (n+1)) (r ⊗ₜ[ℤ] _)) = 0
  have hx : augmentedTotalDiff h n (augmentedTotalDiff h (n + 1) x) = 0 :=
    LinearMap.congr_fun (augmentedTotalDiff_comp h n) x
  rw [descend_apply, descend_apply, hx, map_zero, TensorProduct.tmul_zero]

/-- Relative chains from the two differentials of the given double complex. -/
theorem exists_model (h : AugmentedHorizontal Y A X) (T : Set X) (R : Type) [CommRing R] :
    ∃ M : MFPairModel Y A T R, M.horiz = h := by
  refine ⟨⟨h, ChainComplex.of (term Y A T R) (boundary h T R) (boundary_sq h T R),
    fun _ => LinearEquiv.refl R _, ?_⟩, rfl⟩
  intro n r x
  rw [ChainComplex.of_d]
  exact descend_apply _ _ _ (total_supported h T n) r x

/-- In any presentation, representatives of elementary tensors determine every component. -/
private theorem rep_ext (M : MFPairModel Y A T R) (n : ℕ)
    {D : ModuleCat.{0} R} {F G : M.C.X n ⟶ D}
    (h : ∀ (r : R) (x : augmentedChain Y A X n),
      F.hom ((M.rep n).symm (r ⊗ₜ[ℤ] (mfPairSupported Y A T n).mkQ x)) =
      G.hom ((M.rep n).symm (r ⊗ₜ[ℤ] (mfPairSupported Y A T n).mkQ x))) : F = G := by
  have he : F.hom.comp (M.rep n).symm.toLinearMap = G.hom.comp (M.rep n).symm.toLinearMap :=
    tensor_ext (mfPairSupported Y A T n) h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨z, rfl⟩ := (M.rep n).symm.surjective y
  exact LinearMap.congr_fun he z

private def component (M : MFPairModel Y A T R) (N : MFPairModel Y A U R)
    (f : C(X, V)) (hf : Set.MapsTo f T U) (n : ℕ) : M.C.X n ⟶ N.C.X n :=
  ModuleCat.ofHom ((N.rep n).symm.toLinearMap.comp
    ((descend R _ _ _ (post_supported Y A f hf n)).comp (M.rep n).toLinearMap))

private theorem component_apply (M : MFPairModel Y A T R) (N : MFPairModel Y A U R)
    (f : C(X, V)) (hf : Set.MapsTo f T U) (n : ℕ) (r : R) (x : augmentedChain Y A X n) :
    (component M N f hf n).hom
      ((M.rep n).symm (r ⊗ₜ[ℤ] (mfPairSupported Y A T n).mkQ x)) =
    (N.rep n).symm (r ⊗ₜ[ℤ] (mfPairSupported Y A U n).mkQ (mfPostcompose Y A f n x)) := by
  change (N.rep n).symm (descend R _ _ _ (post_supported Y A f hf n)
    (M.rep n ((M.rep n).symm _))) = _
  rw [LinearEquiv.apply_symm_apply, descend_apply]

private theorem differential_apply (M : MFPairModel Y A T R) (n : ℕ) (r : R)
    (x : augmentedChain Y A X (n+1)) :
    (M.C.d (n+1) n).hom
      ((M.rep (n+1)).symm (r ⊗ₜ[ℤ] (mfPairSupported Y A T (n+1)).mkQ x)) =
    (M.rep n).symm (r ⊗ₜ[ℤ] (mfPairSupported Y A T n).mkQ (augmentedTotalDiff M.horiz n x)) := by
  apply (M.rep n).injective
  rw [LinearEquiv.apply_symm_apply, M.differential]

/-- The coefficient extension of postcomposition, transported to arbitrary models. -/
theorem existsUnique_induced (M : MFPairModel Y A T R) (N : MFPairModel Y A U R)
    (hord : M.horiz.indexOrder = N.horiz.indexOrder) (f : C(X, V)) (hf : Set.MapsTo f T U) :
    ∃! g : M.C ⟶ N.C, M.Induced N f g := by
  let g : M.C ⟶ N.C :=
    { f := component M N f hf
      comm' := by
        intro i j hij
        rw [ComplexShape.down_Rel] at hij
        subst i
        apply rep_ext M (j + 1)
        intro r x
        change (N.C.d (j + 1) j).hom ((component M N f hf (j + 1)).hom _) =
          (component M N f hf j).hom ((M.C.d (j + 1) j).hom _)
        rw [component_apply, differential_apply, differential_apply, component_apply,
          post_total M.horiz N.horiz hord] }
  have hg : M.Induced N f g := by
    intro n r x
    change N.rep n ((component M N f hf n).hom _) = _
    rw [component_apply, LinearEquiv.apply_symm_apply]
  refine ⟨g, hg, ?_⟩
  intro p hp
  apply HomologicalComplex.Hom.ext
  funext n
  apply rep_ext M n
  intro r x
  exact (N.rep n).injective ((hp n r x).trans (hg n r x).symm)

private theorem induced_id (M : MFPairModel Y A T R) :
    M.Induced M (ContinuousMap.id X) (𝟙 M.C) := by
  intro n r x
  change M.rep n ((M.rep n).symm _) = _
  rw [LinearEquiv.apply_symm_apply, post_id]
  rfl

private theorem induced_comp {S : Set W} (M : MFPairModel Y A T R) (N : MFPairModel Y A U R)
    (P : MFPairModel Y A S R) {f : C(X, V)} {p : C(V, W)} {g : M.C ⟶ N.C} {q : N.C ⟶ P.C}
    (hg : M.Induced N f g) (hq : N.Induced P p q) :
    M.Induced P (p.comp f) (g ≫ q) := by
  intro n r x
  have h : (g.f n).hom ((M.rep n).symm (r ⊗ₜ[ℤ] (mfPairSupported Y A T n).mkQ x)) =
      (N.rep n).symm (r ⊗ₜ[ℤ] (mfPairSupported Y A U n).mkQ (mfPostcompose Y A f n x)) := by
    apply (N.rep n).injective
    rw [LinearEquiv.apply_symm_apply, hg n r x]
  change P.rep n ((q.f n).hom ((g.f n).hom _)) = _
  rw [h, hq n, post_comp, LinearMap.comp_apply]

/-- The action on the punctured pair is forced by the representation on the obstruction space. -/
theorem exists_obstructionModel {ι : Type} [DecidableEq ι] {Jdx : Type}
    {L : GA.Labels.{0, 0} ι} {U : Finset ι} (h : AugmentedHorizontal Y Jdx (GA.E L U)) :
    ∃ O : MFObstructionModel Y Jdx R L U, O.raw.horiz = h := by
  obtain ⟨M, hM⟩ := exists_model h ({0}ᶜ : Set (GA.E L U)) R
  have hu := fun g => existsUnique_induced M M rfl (GA.rhoMap L U g) (GA.rhoMap_mapsTo L U g)
  choose act hact using fun g => (hu g).exists
  refine ⟨⟨M, act, hact, ?_, ?_⟩, hM⟩
  · apply (hu 1).unique (hact 1)
    rw [GA.rhoMap_one]
    exact induced_id M
  · intro g k
    apply (hu (g * k)).unique (hact (g * k))
    rw [GA.rhoMap_mul]
    exact induced_comp M M M (hact k) (hact g)

end ImplicitAtlas.Full.EQ.MFPair
end
