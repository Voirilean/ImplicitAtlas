import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Natural
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Push
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Relabel
import ImplicitAtlas.Impl.Full.HA.LocalExcision.Basic
import ImplicitAtlas.Impl.Full.FA.CycleProduct.Finset
import ImplicitAtlas.Impl.Full.FA.CornerAtlas.Slots
import ImplicitAtlas.Specs.Full.FA.CornerAtlas

/-!
The canonical chain-level formula for the maps of Pardon §7.3 on the MF pair models.

A step consists of a morphism of MF-sets, an embedding of chain index sets, a finite set `New` of
new atomic indices (each with a chain index, an obstruction space and a seed in the top twisted
relative chains), a continuous map of deformation spaces and an identification of obstruction
spaces.  The step is: rename the chain indices, cross with the seeds one new index after the other,
push forward.  The orientation lines of the new indices are multiplied in the same order.

The formula is bilinear in each seed, so no representative of a seed is chosen.  The enumeration
of `New` is an argument of the formula and not part of the data.

Chain index embeddings for faces and products of flow categories are given at the end.
-/

open CategoryTheory Set
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFChainOps.Canonical

open Classical
open ImplicitAtlas.Full.HA (singularPair singularPairProj singularChain pairMap)
open ImplicitAtlas.Full.HA.SmallChains (Pt)
open ImplicitAtlas.Impl.Full.HA.CrossAssoc.EZ (supportedOn single_mem_supportedOn)

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-! ### Obstruction spaces -/

/-- A finite-dimensional real normed space together with its dimension. -/
structure ObsSpace where
  V : Type
  [normed : NormedAddCommGroup V]
  [space : NormedSpace ℝ V]
  [finite : FiniteDimensional ℝ V]
  dim : ℕ
  finrank_eq : Module.finrank ℝ V = dim

attribute [instance] ObsSpace.normed ObsSpace.space ObsSpace.finite

/-- The product of two obstruction spaces. -/
def ObsSpace.prod (F G : ObsSpace) : ObsSpace where
  V := F.V × G.V
  dim := F.dim + G.dim
  finrank_eq := by rw [Module.finrank_prod, F.finrank_eq, G.finrank_eq]

variable (R : Type) [CommRing R]

/-- The dual `o^∨` of the top local homology `H_dim(V, V ∖ 0)`. -/
abbrev Line (F : ObsSpace) : Type :=
  Module.Dual R ((singularPair R ({0}ᶜ : Set F.V)).homology F.dim)

/-- The product of orientation lines. -/
def lineMul (F G : ObsSpace) : Line R F →ₗ[R] Line R G →ₗ[R] Line R (F.prod G) :=
  VA.ExteriorDual.prodDual R (ContinuousLinearEquiv.refl ℝ (F.V × G.V)) F.dim G.dim
    (F.dim + G.dim) rfl F.finrank_eq G.finrank_eq

theorem mapsTo_compl_zero {F G : ObsSpace} (Ψ : F.V ≃L[ℝ] G.V) :
    Set.MapsTo (⟨Ψ.symm, Ψ.symm.continuous⟩ : C(G.V, F.V)) ({0}ᶜ : Set G.V) ({0}ᶜ : Set F.V) := by
  intro v hv h
  refine hv (Ψ.symm.injective ?_)
  rw [map_zero]
  exact h

/-- Change of the degree of a local homology line along an equality of degrees. -/
def lineDeg (F : ObsSpace) {p q : ℕ} (h : p = q) :
    Module.Dual R ((singularPair R ({0}ᶜ : Set F.V)).homology p) →ₗ[R]
      Module.Dual R ((singularPair R ({0}ᶜ : Set F.V)).homology q) := by
  subst h
  exact LinearMap.id

theorem obsDim_eq {F G : ObsSpace} (Ψ : F.V ≃L[ℝ] G.V) : F.dim = G.dim := by
  rw [← F.finrank_eq, ← G.finrank_eq]
  exact Ψ.toLinearEquiv.finrank_eq

/-- Transport of the orientation line along a linear identification of obstruction spaces. -/
def lineCast (F G : ObsSpace) (Ψ : F.V ≃L[ℝ] G.V) : Line R F →ₗ[R] Line R G :=
  (HomologicalComplex.homologyMap
    (pairMap R ({0}ᶜ : Set G.V) ({0}ᶜ : Set F.V) ⟨Ψ.symm, Ψ.symm.continuous⟩
      (mapsTo_compl_zero Ψ)) G.dim).hom.dualMap ∘ₗ lineDeg R F (obsDim_eq Ψ)

theorem lineCast_refl (F : ObsSpace) :
    lineCast R F F (ContinuousLinearEquiv.refl ℝ F.V) = LinearMap.id := by
  have key : ∀ (f : C(F.V, F.V)) (hf : Set.MapsTo f ({0}ᶜ : Set F.V) ({0}ᶜ : Set F.V)),
      f = ContinuousMap.id F.V → pairMap R ({0}ᶜ : Set F.V) ({0}ᶜ : Set F.V) f hf = 𝟙 _ := by
    intro f hf e
    subst e
    exact HA.pairMap_id R _ hf
  unfold lineCast
  rw [key _ (mapsTo_compl_zero (ContinuousLinearEquiv.refl ℝ F.V))
      (ContinuousMap.ext fun _ => rfl), HomologicalComplex.homologyMap_id]
  rfl

/-- Change of the degree of a relative chain group along an equality of degrees. -/
def pairDeg (F : ObsSpace) {p q : ℕ} (h : p = q) :
    (singularPair R ({0}ᶜ : Set F.V)).X p →ₗ[R] (singularPair R ({0}ᶜ : Set F.V)).X q := by
  subst h
  exact LinearMap.id

/-- Transport of the top twisted relative chains of `(E, E ∖ 0)` along a linear identification:
push the chain forward and transport the orientation line. -/
def topCast (F G : ObsSpace) (ρ : F.V ≃L[ℝ] G.V) :
    FA.CycleProduct.Top R F.V F.dim →ₗ[R] FA.CycleProduct.Top R G.V G.dim :=
  TensorProduct.map
    (((pairMap R ({0}ᶜ : Set F.V) ({0}ᶜ : Set G.V) ⟨ρ, ρ.continuous⟩
      (mapsTo_compl_zero ρ.symm)).f G.dim).hom ∘ₗ pairDeg R F (obsDim_eq ρ))
    (lineCast R F G ρ)

/-! ### Seeds -/

/-- A seed at one new atomic index: the chain index, the obstruction space of the index and an
element of the top twisted relative chains of `(E, E ∖ 0)`. -/
structure Seed (A : Type) where
  idx : A
  obs : ObsSpace
  val : FA.CycleProduct.Top R obs.V obs.dim

/-- The seed given by a degree-zero invariant twisted chain of one label, as in
`AugmentationData.seedAt`. -/
def Seed.ofVector {A : Type} (a : A) (l : FA.IndexLabel)
    (s : (VA.vectorMinus R (FA.CycleProduct.unitLabels l) (Finset.univ : Finset Unit)).X 0) :
    Seed R A where
  idx := a
  obs :=
    { V := GA.E (FA.CycleProduct.unitLabels l) (Finset.univ : Finset Unit)
      dim := GA.dimE (FA.CycleProduct.unitLabels l) (Finset.univ : Finset Unit)
      finrank_eq := VA.finrank_obstruction _ _ }
  val := FA.CycleProduct.topVal R (FA.CycleProduct.unitLabels l) (Finset.univ : Finset Unit) s

/-! ### Chains of pairs -/

section PairChain
variable {I I' : Type} {Y : MFSet I} {Y' : MFSet I'} {A A' X X' : Type} [TopologicalSpace X]
  [TopologicalSpace X']

/-- The `R`-linearized augmented chains of the pair `(X, T)`. -/
abbrev PairChain (Y : MFSet I) (A X : Type) [TopologicalSpace X] (T : Set X) (n : ℕ) : Type :=
  R ⊗[ℤ] (augmentedChain Y A X n ⧸ augmentedSubspaceChains Y A T n)

/-- The map of pair chains induced by a map of augmented chains preserving the subspaces. -/
def pairLift {T : Set X} {T' : Set X'} {n n' : ℕ}
    (f : augmentedChain Y A X n →ₗ[ℤ] augmentedChain Y' A' X' n')
    (h : augmentedSubspaceChains Y A T n ≤ (augmentedSubspaceChains Y' A' T' n').comap f) :
    PairChain R Y A X T n →ₗ[R] PairChain R Y' A' X' T' n' :=
  (Submodule.mapQ _ _ f h).baseChange R

theorem pairLift_tmul {T : Set X} {T' : Set X'} {n n' : ℕ}
    (f : augmentedChain Y A X n →ₗ[ℤ] augmentedChain Y' A' X' n')
    (h : augmentedSubspaceChains Y A T n ≤ (augmentedSubspaceChains Y' A' T' n').comap f)
    (r : R) (c : augmentedChain Y A X n) :
    pairLift R f h (r ⊗ₜ[ℤ] Submodule.Quotient.mk c) = r ⊗ₜ[ℤ] Submodule.Quotient.mk (f c) :=
  rfl

/-- Change of the degree index. -/
def pairCast {T : Set X} {n n' : ℕ} (h : n = n') :
    PairChain R Y A X T n ≃ₗ[R] PairChain R Y A X T n' :=
  h ▸ LinearEquiv.refl R (PairChain R Y A X T n)

@[simp] theorem pairCast_rfl {T : Set X} (n : ℕ) :
    pairCast R (Y := Y) (A := A) (T := T) (rfl : n = n) = LinearEquiv.refl R _ :=
  rfl

theorem subspace_mono {T T' : Set X} (h : T ⊆ T') (n : ℕ) :
    augmentedSubspaceChains Y A T n ≤ augmentedSubspaceChains Y A T' n :=
  Submodule.span_mono fun _ ⟨g, a, hg, e⟩ => ⟨g, a, hg.trans h, e⟩

theorem mem_subspace_univ (n : ℕ) (c : augmentedChain Y A X n) :
    c ∈ augmentedSubspaceChains Y A (Set.univ : Set X) n := by
  have h : (augmentedSubspaceChains Y A (Set.univ : Set X) n).mkQ = 0 :=
    augChain_hom_ext _ _ fun g x _ =>
      (Submodule.Quotient.mk_eq_zero _).2 (augGen_mem_subspace g x (Set.subset_univ _))
  exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun h c)

/-- The map of pair chains induced by a map of pairs. -/
def pushSpace (f : C(X, X')) {T : Set X} {T' : Set X'} (h : Set.MapsTo f T T') (n : ℕ) :
    PairChain R Y A X T n →ₗ[R] PairChain R Y A X' T' n :=
  pairLift R (augmentedPush Y Y A X X' (FaceIndex.Hom.id Y.toFaceIndex) f n)
    (fun c hc => augmentedPush_mem_subspace _ _ h _ c hc)

/-- The total differential on pair chains, for the given order of the chain indices. -/
def pairDiff [LinearOrder A] (T : Set X) (n : ℕ) :
    PairChain R Y A X T (n + 1) →ₗ[R] PairChain R Y A X T n :=
  pairLift R (augmentedDiff Y A X n + augmentedHorizDiff Y A X n)
    (fun c hc => Submodule.add_mem _ (augmentedDiff_mem_subspace c hc)
      (augmentedHorizDiff_mem_subspace c hc))

end PairChain

/-! ### One crossing -/

/-- The subspace of the product of the pairs `(X, T)` and `(E, E ∖ 0)`. -/
def crossSub {X : Type} (T : Set X) (E : ObsSpace) : Set (X × E.V) :=
  T ×ˢ Set.univ ∪ Set.univ ×ˢ ({0}ᶜ : Set E.V)

theorem mem_crossSub {X : Type} (T : Set X) (E : ObsSpace) (p : X × E.V) :
    p ∈ crossSub T E ↔ p.1 ∈ T ∨ p.2 ≠ 0 := by
  simp [crossSub]

/-- A linear map vanishing on the kernel of a surjection descends along it. -/
def descend {M N P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] (π : M →ₗ[R] N) (hπ : Function.Surjective π) (f : M →ₗ[R] P)
    (h : LinearMap.ker π ≤ LinearMap.ker f) : N →ₗ[R] P :=
  (LinearMap.ker π).liftQ f h ∘ₗ (π.quotKerEquivOfSurjective hπ).symm.toLinearMap

theorem descend_apply {M N P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] (π : M →ₗ[R] N) (hπ : Function.Surjective π) (f : M →ₗ[R] P)
    (h : LinearMap.ker π ≤ LinearMap.ker f) (x : M) : descend R π hπ f h (π x) = f x := by
  have e : (π.quotKerEquivOfSurjective hπ).symm (π x) = Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  simp only [descend, LinearMap.comp_apply, LinearEquiv.coe_coe, e, Submodule.liftQ_apply]

section Cross
variable {I : Type} {Y : MFSet I} {A X : Type} [LinearOrder A] [TopologicalSpace X] (a : A)
  (E : ObsSpace) (T : Set X) (n : ℕ)

theorem cross_single_le (σ : C(Pt E.dim, E.V)) :
    augmentedSubspaceChains Y A T n ≤
      (augmentedSubspaceChains Y A (crossSub T E) (n + E.dim)).comap
        (augmentedCross a n (n + E.dim) (HA.SmallChains.single ℤ σ 1)) := by
  intro c hc
  exact subspace_mono Set.subset_union_left _
    (augmentedCross_mem_subspace a n (n + E.dim)
      (single_mem_supportedOn ℤ σ (W := Set.univ) (fun _ => Set.mem_univ _) 1) hc)

/-- Crossing pair chains with one singular simplex of `E` at the index `a`. -/
def crossSimplex (σ : C(Pt E.dim, E.V)) :
    PairChain R Y A X T n →ₗ[R] PairChain R Y A (X × E.V) (crossSub T E) (n + E.dim) :=
  pairLift R (augmentedCross a n (n + E.dim) (HA.SmallChains.single ℤ σ 1))
    (cross_single_le a E T n σ)

theorem crossSimplex_eq_zero (σ : C(Pt E.dim, E.V))
    (hσ : Set.range σ ⊆ ({0}ᶜ : Set E.V)) :
    crossSimplex R (Y := Y) a E T n σ = 0 := by
  have h0 : Submodule.mapQ (augmentedSubspaceChains Y A T n)
      (augmentedSubspaceChains Y A (crossSub T E) (n + E.dim))
      (augmentedCross a n (n + E.dim) (HA.SmallChains.single ℤ σ 1))
      (cross_single_le a E T n σ) = 0 := by
    apply Submodule.linearMap_qext
    refine LinearMap.ext fun c => ?_
    have hc : augmentedCross a n (n + E.dim) (HA.SmallChains.single ℤ σ 1) c ∈
        augmentedSubspaceChains Y A (crossSub T E) (n + E.dim) :=
      subspace_mono Set.subset_union_right _
        (augmentedCross_mem_subspace a n (n + E.dim)
          (single_mem_supportedOn ℤ σ (W := ({0}ᶜ : Set E.V)) (fun u => hσ ⟨u, rfl⟩) 1)
          (mem_subspace_univ n c))
    rw [LinearMap.comp_apply, LinearMap.zero_comp, LinearMap.zero_apply, Submodule.mkQ_apply,
      Submodule.mapQ_apply]
    exact (Submodule.Quotient.mk_eq_zero _).2 hc
  unfold crossSimplex pairLift
  rw [h0, LinearMap.baseChange_zero]

/-- Crossing with a singular chain of `E`, linearly in the chain. -/
def crossChain : singularChain R E.V E.dim →ₗ[R]
    (PairChain R Y A X T n →ₗ[R] PairChain R Y A (X × E.V) (crossSub T E) (n + E.dim)) :=
  (Finsupp.linearCombination R fun σ : C(Pt E.dim, E.V) => crossSimplex R (Y := Y) a E T n σ :
    (C(Pt E.dim, E.V) →₀ R) →ₗ[R] _)

theorem crossChain_supp (τ : singularChain R E.V E.dim)
    (hτ : τ ∈ HA.Impl.LocalExcision.supp R ({0}ᶜ : Set E.V) E.dim) :
    crossChain R (Y := Y) a E T n τ = 0 := by
  change Finsupp.linearCombination R
    (fun σ : C(Pt E.dim, E.V) => crossSimplex R (Y := Y) a E T n σ)
    (show C(Pt E.dim, E.V) →₀ R from τ) = 0
  rw [Finsupp.linearCombination_apply]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  dsimp only
  rw [crossSimplex_eq_zero R a E T n σ ((Finsupp.mem_supported R _).1 hτ hσ), smul_zero]

/-- Crossing with a relative chain of `(E, E ∖ 0)`. -/
def crossRel : (singularPair R ({0}ᶜ : Set E.V)).X E.dim →ₗ[R]
    (PairChain R Y A X T n →ₗ[R] PairChain R Y A (X × E.V) (crossSub T E) (n + E.dim)) :=
  descend R ((singularPairProj R ({0}ᶜ : Set E.V)).f E.dim).hom
    (HA.singularPairProj_surjective R _ E.dim) (crossChain R (Y := Y) a E T n)
    (fun τ hτ => crossChain_supp R a E T n τ
      ((HA.Impl.LocalExcision.proj_eq_zero R ({0}ᶜ : Set E.V) E.dim τ).1 hτ))

theorem crossRel_proj (τ : singularChain R E.V E.dim) :
    crossRel R (Y := Y) a E T n (((singularPairProj R ({0}ᶜ : Set E.V)).f E.dim).hom τ) =
      crossChain R (Y := Y) a E T n τ :=
  descend_apply R _ _ _ _ τ

/-- One crossing with the orientation lines: bilinear in the pair chain and line, and linear in
the whole seed element. -/
def step (F : ObsSpace) : FA.CycleProduct.Top R E.V E.dim →ₗ[R]
    (PairChain R Y A X T n ⊗[R] Line R F →ₗ[R]
      PairChain R Y A (X × E.V) (crossSub T E) (n + E.dim) ⊗[R] Line R (F.prod E)) :=
  TensorProduct.lift (LinearMap.mk₂ R
    (fun (z : (singularPair R ({0}ᶜ : Set E.V)).X E.dim) (u : Line R E) =>
      TensorProduct.map (crossRel R (Y := Y) a E T n z) ((lineMul R F E).flip u))
    (fun z z' u => by simp only [map_add, TensorProduct.map_add_left])
    (fun r z u => by simp only [map_smul, TensorProduct.map_smul_left])
    (fun z u u' => by simp only [map_add, TensorProduct.map_add_right])
    (fun r z u => by simp only [map_smul, TensorProduct.map_smul_right]))

theorem step_tmul (F : ObsSpace) (z : (singularPair R ({0}ᶜ : Set E.V)).X E.dim)
    (u : Line R E) (c : PairChain R Y A X T n) (l : Line R F) :
    step R (Y := Y) a E T n F (z ⊗ₜ[R] u) (c ⊗ₜ[R] l) =
      crossRel R (Y := Y) a E T n z c ⊗ₜ[R] lineMul R F E l u :=
  rfl

end Cross

/-! ### Iterated crossings -/

section Iterate
variable {A : Type}

/-- The obstruction space after crossing with the seeds `s`. -/
def obsAll : (k : ℕ) → (Fin k → Seed R A) → ObsSpace → ObsSpace
  | 0, _, F => F
  | k + 1, s, F => obsAll k (Fin.tail s) (F.prod (s 0).obs)

/-- The space after crossing with the seeds `s`. -/
def spaceAll : (k : ℕ) → (Fin k → Seed R A) → TopCat.{0} → TopCat.{0}
  | 0, _, W => W
  | k + 1, s, W => spaceAll k (Fin.tail s) (TopCat.of (W × (s 0).obs.V))

/-- The subspace after crossing with the seeds `s`. -/
def subAll : (k : ℕ) → (s : Fin k → Seed R A) → (W : TopCat.{0}) → Set W → Set (spaceAll R k s W)
  | 0, _, _, T => T
  | k + 1, s, W, T => subAll k (Fin.tail s) (TopCat.of (W × (s 0).obs.V)) (crossSub T (s 0).obs)

/-- The chain degree after crossing with the seeds `s`. -/
def degAll : (k : ℕ) → (Fin k → Seed R A) → ℕ → ℕ
  | 0, _, n => n
  | k + 1, s, n => degAll k (Fin.tail s) (n + (s 0).obs.dim)

theorem degAll_eq : ∀ (k : ℕ) (s : Fin k → Seed R A) (n : ℕ),
    degAll R k s n = n + ∑ i, (s i).obs.dim
  | 0, s, n => by simp [degAll]
  | k + 1, s, n => by
    rw [degAll, degAll_eq k, Fin.sum_univ_succ]
    simp only [Fin.tail]
    omega

/-- Iterated crossing, one seed after the other. -/
def crossAll [LinearOrder A] {I : Type} (Y : MFSet I) :
    (k : ℕ) → (s : Fin k → Seed R A) → (W : TopCat.{0}) → (T : Set W) → (F : ObsSpace) →
      (n : ℕ) →
      PairChain R Y A W T n ⊗[R] Line R F →ₗ[R]
        PairChain R Y A (spaceAll R k s W) (subAll R k s W T) (degAll R k s n) ⊗[R]
          Line R (obsAll R k s F)
  | 0, _, _, _, _, _ => LinearMap.id
  | k + 1, s, W, T, F, n =>
      crossAll Y k (Fin.tail s) (TopCat.of (W × (s 0).obs.V)) (crossSub T (s 0).obs)
          (F.prod (s 0).obs) (n + (s 0).obs.dim) ∘ₗ
        step R (Y := Y) (s 0).idx (s 0).obs T n F (s 0).val

/-- The coordinates of the iterated product space. -/
def collect : (k : ℕ) → (s : Fin k → Seed R A) → (W : TopCat.{0}) →
    C(spaceAll R k s W, W × ((i : Fin k) → (s i).obs.V))
  | 0, _, _ => ⟨fun w => (w, fun i => i.elim0),
      continuous_id.prod_mk (continuous_pi fun i => i.elim0)⟩
  | k + 1, s, W =>
      (⟨fun p => (p.1.1, Fin.cons (α := fun i => (s i).obs.V) p.1.2 p.2),
        (continuous_fst.comp continuous_fst).prod_mk (continuous_pi fun i => by
          refine Fin.cases ?_ (fun j => ?_) i
          · simp only [Fin.cons_zero]
            exact continuous_snd.comp continuous_fst
          · simp only [Fin.cons_succ]
            exact (continuous_apply j).comp continuous_snd)⟩ :
        C((W × (s 0).obs.V) × ((i : Fin k) → (Fin.tail s i).obs.V),
          W × ((i : Fin (k + 1)) → (s i).obs.V))).comp
        (collect k (Fin.tail s) (TopCat.of (W × (s 0).obs.V)))

theorem mem_subAll : ∀ (k : ℕ) (s : Fin k → Seed R A) (W : TopCat.{0}) (T : Set W)
    (p : spaceAll R k s W),
    p ∈ subAll R k s W T ↔ (collect R k s W p).1 ∈ T ∨ (collect R k s W p).2 ≠ 0
  | 0, s, W, T, p => by
    refine ⟨fun h => Or.inl h, fun h => h.elim id fun h' => ?_⟩
    exact absurd (funext fun i : Fin 0 => i.elim0) h'
  | k + 1, s, W, T, p => by
    refine (mem_subAll k (Fin.tail s) (TopCat.of (W × (s 0).obs.V)) (crossSub T (s 0).obs) p).trans
      ?_
    generalize hq : collect R k (Fin.tail s) (TopCat.of (W × (s 0).obs.V)) p = q
    have e : collect R (k + 1) s W p =
        (q.1.1, Fin.cons (α := fun i => (s i).obs.V) q.1.2 q.2) := by
      rw [← hq]
      rfl
    rw [e]
    have h : (Fin.cons (α := fun i => (s i).obs.V) q.1.2 q.2 : (i : Fin (k + 1)) → (s i).obs.V) =
        0 ↔ q.1.2 = 0 ∧ q.2 = 0 := by
      constructor
      · intro h
        exact ⟨congrFun h 0, funext fun j => congrFun h j.succ⟩
      · rintro ⟨h1, h2⟩
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact h1
        · exact congrFun h2 j
    change (q.1 ∈ crossSub T (s 0).obs ∨ q.2 ≠ 0) ↔ (q.1.1 ∈ T ∨
      (Fin.cons (α := fun i => (s i).obs.V) q.1.2 q.2 : (i : Fin (k + 1)) → (s i).obs.V) ≠ 0)
    rw [Ne, Ne, h, not_and_or]
    exact (or_congr (mem_crossSub T (s 0).obs q.1) Iff.rfl).trans or_assoc

/-- `V ≅ V × (no factor)`. -/
def nilEquiv (s : Fin 0 → Seed R A) (F : ObsSpace) :
    F.V ≃L[ℝ] F.V × ((i : Fin 0) → (s i).obs.V) where
  toFun x := (x, fun i => i.elim0)
  invFun p := p.1
  map_add' _ _ := Prod.ext rfl (funext fun i => i.elim0)
  map_smul' _ _ := Prod.ext rfl (funext fun i => i.elim0)
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (funext fun i => i.elim0)
  continuous_toFun := continuous_id.prod_mk (continuous_pi fun i => i.elim0)
  continuous_invFun := continuous_fst

/-- Splitting off the first factor. -/
def consEquiv {k : ℕ} (s : Fin (k + 1) → Seed R A) (F : ObsSpace) :
    ((F.V × (s 0).obs.V) × ((i : Fin k) → (Fin.tail s i).obs.V)) ≃L[ℝ]
      F.V × ((i : Fin (k + 1)) → (s i).obs.V) where
  toFun p := (p.1.1, Fin.cons (α := fun i => (s i).obs.V) p.1.2 p.2)
  invFun q := ((q.1, q.2 0), fun i => q.2 i.succ)
  map_add' p p' := Prod.ext rfl (funext fun i => by
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl)
  map_smul' r p := Prod.ext rfl (funext fun i => by
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl)
  left_inv _ := rfl
  right_inv q := Prod.ext rfl (funext fun i => by
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl)
  continuous_toFun := (continuous_fst.comp continuous_fst).prod_mk (continuous_pi fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      exact continuous_snd.comp continuous_fst
    · simp only [Fin.cons_succ]
      exact (continuous_apply j).comp continuous_snd)
  continuous_invFun :=
    (continuous_fst.prod_mk ((continuous_apply 0).comp continuous_snd)).prod_mk
      (continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd)

/-- The coordinates of the iterated obstruction space. -/
def obsCollect : (k : ℕ) → (s : Fin k → Seed R A) → (F : ObsSpace) →
    (obsAll R k s F).V ≃L[ℝ] F.V × ((i : Fin k) → (s i).obs.V)
  | 0, s, F => nilEquiv R s F
  | k + 1, s, F => (obsCollect k (Fin.tail s) (F.prod (s 0).obs)).trans (consEquiv R s F)

end Iterate

/-! ### The data of a step and the formula -/

/-- The data of one canonical step between the pair models over `(X, T)` and `(X', T')`, with
obstruction spaces `F` and `F'` and new atomic indices `New`. -/
structure StepData {I I' : Type} (Y : MFSet I) (Y' : MFSet I') (A A' X X' : Type)
    [TopologicalSpace X] [TopologicalSpace X'] (T : Set X) (T' : Set X') (F F' : ObsSpace)
    (New : Type) [Fintype New] where
  /-- the morphism of MF-sets -/
  φ : Y.toFaceIndex.Hom Y'.toFaceIndex
  valid : φ.Valid
  /-- the embedding of chain index sets -/
  e : A ↪ A'
  /-- the chain index, obstruction space and seed of every new atomic index -/
  seed : New → Seed R A'
  /-- the map of deformation spaces, composite of (6.2.5) and (4.2.14) -/
  g : C(X × ((c : New) → (seed c).obs.V), X')
  /-- `g` is a map of pairs `(X, T) × ∏ (E_c, E_c ∖ 0) → (X', T')` -/
  mapsTo : ∀ x v, x ∈ T ∨ v ≠ 0 → g (x, v) ∈ T'
  /-- the identification of obstruction spaces -/
  obsEquiv : (F.V × ((c : New) → (seed c).obs.V)) ≃L[ℝ] F'.V

namespace StepData
variable {R}
variable {I I' : Type} {Y : MFSet I} {Y' : MFSet I'} {A A' X X' : Type} [TopologicalSpace X]
  [TopologicalSpace X'] {T : Set X} {T' : Set X'} {F F' : ObsSpace} {New : Type} [Fintype New]
  (κ : StepData R Y Y' A A' X X' T T' F F' New)

/-- The total dimension of the new obstruction spaces. -/
def degree : ℕ := ∑ c, (κ.seed c).obs.dim

/-- The seeds in the order given by the enumeration `en`. -/
abbrev seeds {k : ℕ} (en : Fin k ≃ New) : Fin k → Seed R A' := fun i => κ.seed (en i)

theorem degAll_seeds {k : ℕ} (en : Fin k ≃ New) (n : ℕ) :
    degAll R k (κ.seeds en) n = n + κ.degree := by
  rw [degAll_eq, degree]
  exact congrArg (n + ·) (Equiv.sum_comp en fun c => (κ.seed c).obs.dim)

/-- Reindexing of the new factors. -/
def piEnum {k : ℕ} (en : Fin k ≃ New) :
    ((i : Fin k) → (κ.seeds en i).obs.V) ≃L[ℝ] ((c : New) → (κ.seed c).obs.V) :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun c => (κ.seed c).obs.V) en

/-- The map of the iterated product space to `X'`. -/
def enumMap {k : ℕ} (en : Fin k ≃ New) : C(spaceAll R k (κ.seeds en) (TopCat.of X), X') :=
  κ.g.comp
    ((⟨fun p => (p.1, κ.piEnum en p.2),
      continuous_fst.prod_mk ((κ.piEnum en).continuous.comp continuous_snd)⟩ :
        C(X × ((i : Fin k) → (κ.seeds en i).obs.V), X × ((c : New) → (κ.seed c).obs.V))).comp
      (collect R k (κ.seeds en) (TopCat.of X)))

theorem enumMap_mapsTo {k : ℕ} (en : Fin k ≃ New) :
    ∀ p ∈ subAll R k (κ.seeds en) (TopCat.of X) T, κ.enumMap en p ∈ T' := by
  intro p hp
  have h := (mem_subAll R k (κ.seeds en) (TopCat.of X) T p).1 hp
  refine κ.mapsTo _ _ (h.imp id fun hv h0 => hv ((κ.piEnum en).injective ?_))
  rw [map_zero]
  exact h0

/-- The identification of the iterated obstruction space with `F'`. -/
def obsEnum {k : ℕ} (en : Fin k ≃ New) : (obsAll R k (κ.seeds en) F).V ≃L[ℝ] F'.V :=
  (obsCollect R k (κ.seeds en) F).trans
    (((ContinuousLinearEquiv.refl ℝ F.V).prod (κ.piEnum en)).trans κ.obsEquiv)

/-- The renaming of the chain indices. -/
def relabelPair [LinearOrder A] [LinearOrder A'] (n : ℕ) :
    PairChain R Y A X T n →ₗ[R] PairChain R Y A' X T n :=
  pairLift R (relabel κ.e n) (fun c hc => relabel_mem_subspace κ.e n c hc)

/-- The pushforward after the crossings. -/
def pushPair {k : ℕ} (en : Fin k ≃ New) (n : ℕ) :
    PairChain R Y A' (spaceAll R k (κ.seeds en) (TopCat.of X))
        (subAll R k (κ.seeds en) (TopCat.of X) T) (degAll R k (κ.seeds en) n) →ₗ[R]
      PairChain R Y' A' X' T' (degAll R k (κ.seeds en) n) :=
  pairLift R (augmentedPush Y Y' A' _ X' κ.φ (κ.enumMap en) (degAll R k (κ.seeds en) n))
    (fun c hc => augmentedPush_mem_subspace κ.φ _ (κ.enumMap_mapsTo en) _ c hc)

/-- **The canonical formula** `Φ_{κ,en}`: rename the chain indices, cross with the seeds in the
order `en`, push forward, and multiply the orientation lines in the same order. -/
def canonical [LinearOrder A] [LinearOrder A'] {k : ℕ} (en : Fin k ≃ New) (n : ℕ) :
    PairChain R Y A X T n ⊗[R] Line R F →ₗ[R]
      PairChain R Y' A' X' T' (n + κ.degree) ⊗[R] Line R F' :=
  TensorProduct.map
      ((pairCast R (κ.degAll_seeds en n)).toLinearMap ∘ₗ κ.pushPair en n)
      (lineCast R (obsAll R k (κ.seeds en) F) F' (κ.obsEnum en)) ∘ₗ
    crossAll R Y k (κ.seeds en) (TopCat.of X) T F n ∘ₗ
    TensorProduct.map (κ.relabelPair n) LinearMap.id

/-! ### No new index -/

/-- The map `x ↦ g (x, 0)`. -/
def baseMap : C(X, X') :=
  ⟨fun x => κ.g (x, 0), κ.g.continuous.comp (continuous_id.prod_mk continuous_const)⟩

/-- The renaming followed by the pushforward along `x ↦ g (x, 0)`. -/
def pushRelabel [LinearOrder A] [LinearOrder A'] (n : ℕ) :
    PairChain R Y A X T n →ₗ[R] PairChain R Y' A' X' T' n :=
  pairLift R (augmentedPush Y Y' A' X X' κ.φ κ.baseMap n)
      (fun c hc => augmentedPush_mem_subspace κ.φ _
        (fun x hx => κ.mapsTo x 0 (Or.inl hx)) _ c hc) ∘ₗ
    κ.relabelPair n

/-- With no new index, the identification of obstruction spaces `F ≅ F'`. -/
def baseObs [IsEmpty New] : F.V ≃L[ℝ] F'.V :=
  (show F.V ≃L[ℝ] F.V × ((c : New) → (κ.seed c).obs.V) from
    { toFun := fun x => (x, 0)
      invFun := fun p => p.1
      map_add' := fun _ _ => Prod.ext rfl (Subsingleton.elim _ _)
      map_smul' := fun _ _ => Prod.ext rfl (Subsingleton.elim _ _)
      left_inv := fun _ => rfl
      right_inv := fun _ => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := continuous_id.prod_mk continuous_const
      continuous_invFun := continuous_fst }).trans κ.obsEquiv

/-- With no new index the formula is the pushforward of the renamed chain. -/
theorem canonical_nil [LinearOrder A] [LinearOrder A'] [IsEmpty New] (en : Fin 0 ≃ New) (n : ℕ)
    (h : n = n + κ.degree) :
    κ.canonical en n =
      TensorProduct.map ((pairCast R h).toLinearMap ∘ₗ κ.pushRelabel n)
        (lineCast R F F' κ.baseObs) := by
  have hmap : (κ.enumMap en : X → X') = κ.baseMap :=
    funext fun x => congrArg (fun v => κ.g (x, v)) (Subsingleton.elim _ _)
  have hobs : κ.obsEnum en = κ.baseObs :=
    ContinuousLinearEquiv.ext (funext fun x =>
      congrArg (fun v => κ.obsEquiv (x, v)) (Subsingleton.elim _ _))
  unfold canonical
  rw [hobs]
  change TensorProduct.map ((pairCast R h).toLinearMap ∘ₗ κ.pushPair en n)
      (lineCast R F F' κ.baseObs) ∘ₗ LinearMap.id ∘ₗ
        TensorProduct.map (κ.relabelPair n) LinearMap.id = _
  rw [LinearMap.id_comp, ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.comp_assoc]
  congr 2
  unfold pushRelabel pushPair
  congr 1
  unfold pairLift
  congr 1
  refine Submodule.linearMap_qext _ (LinearMap.ext fun c => ?_)
  show Submodule.Quotient.mk (augmentedPush Y Y' A' X X' κ.φ (κ.enumMap en) n c) =
    Submodule.Quotient.mk (augmentedPush Y Y' A' X X' κ.φ κ.baseMap n c)
  rw [hmap]

/-! ### Composite data -/

/-- Splitting the factors of a disjoint union of new indices. -/
def sumSplit {B : Type} {New₁ New₂ : Type} (s : New₁ ⊕ New₂ → Seed R B) (F : ObsSpace) :
    (F.V × ((c : New₁ ⊕ New₂) → (s c).obs.V)) ≃L[ℝ]
      (F.V × ((c : New₁) → (s (Sum.inl c)).obs.V)) × ((c : New₂) → (s (Sum.inr c)).obs.V) where
  toFun p := ((p.1, fun c => p.2 (Sum.inl c)), fun c => p.2 (Sum.inr c))
  invFun q := (q.1.1, fun c => Sum.rec (motive := fun c => (s c).obs.V) q.1.2 q.2 c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := Prod.ext rfl (funext fun c => by cases c <;> rfl)
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_fst.prod_mk (continuous_pi fun c =>
      (continuous_apply (Sum.inl c)).comp continuous_snd)).prod_mk
      (continuous_pi fun c => (continuous_apply (Sum.inr c)).comp continuous_snd)
  continuous_invFun :=
    (continuous_fst.comp continuous_fst).prod_mk (continuous_pi fun c => by
      cases c with
      | inl c => exact (continuous_apply c).comp (continuous_snd.comp continuous_fst)
      | inr c => exact (continuous_apply c).comp continuous_snd)

/-- **The composite of two steps.**  The new indices are those of both steps; the chain indices of
the first ones are renamed by the second embedding. -/
def comp {I'' : Type} {Y'' : MFSet I''} {A'' X'' : Type} [TopologicalSpace X''] {T'' : Set X''}
    {F'' : ObsSpace} {New' : Type} [Fintype New']
    (κ' : StepData R Y' Y'' A' A'' X' X'' T' T'' F' F'' New') :
    StepData R Y Y'' A A'' X X'' T T'' F F'' (New ⊕ New') where
  φ := κ'.φ.comp κ.φ
  valid := valid_comp κ'.valid κ.valid
  e := κ.e.trans κ'.e
  seed := Sum.elim (fun c => ⟨κ'.e (κ.seed c).idx, (κ.seed c).obs, (κ.seed c).val⟩) κ'.seed
  g := ⟨fun p => κ'.g (κ.g (p.1, fun c => p.2 (Sum.inl c)), fun c => p.2 (Sum.inr c)),
    κ'.g.continuous.comp ((κ.g.continuous.comp (continuous_fst.prod_mk (continuous_pi fun c =>
      (continuous_apply (Sum.inl c)).comp continuous_snd))).prod_mk
        (continuous_pi fun c => (continuous_apply (Sum.inr c)).comp continuous_snd))⟩
  mapsTo x v h := by
    refine κ'.mapsTo _ _ ?_
    by_cases hv : (fun c => v (Sum.inr c)) = 0
    · refine Or.inl (κ.mapsTo _ _ (h.imp id fun h0 h1 => h0 (funext fun c => ?_)))
      cases c with
      | inl c => exact congrFun h1 c
      | inr c => exact congrFun hv c
    · exact Or.inr hv
  obsEquiv :=
    (sumSplit _ F).trans
      ((κ.obsEquiv.prod (ContinuousLinearEquiv.refl ℝ _)).trans κ'.obsEquiv)

end StepData

/-! ### Identity data -/

theorem relabel_refl {I : Type} {Y : MFSet I} {A X : Type} [LinearOrder A] [TopologicalSpace X]
    (n : ℕ) : relabel (Y := Y) (X := X) (Function.Embedding.refl A) n = LinearMap.id := by
  refine augChain_hom_ext _ _ fun g x _ => ?_
  rw [relabel_augGen, LinearMap.id_apply]
  have h1 : koszulSign (Function.Embedding.refl A) g.k = 1 := by
    have h0 : koszul (Function.Embedding.refl A) g.k = 0 := by
      unfold koszul invForm
      exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
        if_neg fun h => lt_asymm h.1 h.2
    rw [koszulSign, h0, pow_zero]
  have h2 : augGen n (relG (Function.Embedding.refl A) g) x = augGen n g x := by
    refine augGen_congr (Finsupp.ext fun a =>
      Finsupp.embDomain_apply (Function.Embedding.refl A) g.k a) (fun u w w' hw => ?_) x
    exact congrArg (fun v => g.f (u, v))
      (funext fun a => sval_injective ((sval_cast _ _).trans (hw a)))
  rw [h1, one_smul, h2]

/-- The identity data: no new index, identity morphism, renaming and maps. -/
def StepData.refl {I : Type} (Y : MFSet I) (A X : Type) [TopologicalSpace X] (T : Set X)
    (F : ObsSpace) : StepData R Y Y A A X X T T F F Empty where
  φ := FaceIndex.Hom.id Y.toFaceIndex
  valid := valid_id Y
  e := Function.Embedding.refl A
  seed c := c.elim
  g := ⟨Prod.fst, continuous_fst⟩
  mapsTo _ _ h := h.resolve_right fun hv => hv (funext fun c => c.elim)
  obsEquiv :=
    { toFun := Prod.fst
      invFun := fun x => (x, 0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => Prod.ext rfl (funext fun c => c.elim)
      right_inv := fun _ => rfl
      continuous_toFun := continuous_fst
      continuous_invFun := continuous_id.prod_mk continuous_const }

/-- With the identity data the formula is the identity (up to the degree index `n + 0`). -/
theorem canonical_refl {I : Type} (Y : MFSet I) (A X : Type) [LinearOrder A] [TopologicalSpace X]
    (T : Set X) (F : ObsSpace) (en : Fin 0 ≃ Empty) (n : ℕ)
    (h : n = n + (StepData.refl R Y A X T F).degree) :
    (StepData.refl R Y A X T F).canonical en n =
      TensorProduct.map (pairCast R h).toLinearMap LinearMap.id := by
  have h1 : (StepData.refl R Y A X T F).pushRelabel n = LinearMap.id := by
    unfold StepData.pushRelabel StepData.relabelPair pairLift
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_id]
    congr 1
    refine Submodule.linearMap_qext _ (LinearMap.ext fun c => ?_)
    show Submodule.Quotient.mk
        (augmentedPush Y Y A X X (FaceIndex.Hom.id Y.toFaceIndex) id n
          (relabel (Function.Embedding.refl A) n c)) = Submodule.Quotient.mk c
    rw [augmentedPush_id, relabel_refl]
    rfl
  have h2 : (StepData.refl R Y A X T F).baseObs = ContinuousLinearEquiv.refl ℝ F.V :=
    ContinuousLinearEquiv.ext (funext fun _ => rfl)
  rw [StepData.canonical_nil _ en n h, h1, h2, lineCast_refl, LinearMap.comp_id]

/-! ### Chain index embeddings for flow categories -/

section Index
variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0, 0} Z} (D : FA.FlowCategoryDiagram Z P)
  (Abar : FA.FlowTriple P → Type)

/-- The chain index of an atomic index of (7.2.1). -/
def chainIdx {t : FA.FlowTriple P} {s : D.X.Strata t} (c : FA.cornerIndex D Abar t s) :
    implicitAtlasIndex D Abar t :=
  ⟨⟨c.1.1.triple, by
      obtain ⟨u, _, i, hi⟩ := c.1.2
      exact ⟨u, i, by rw [← FA.FlowFactors.slot_triple, hi]⟩⟩, c.2⟩

theorem factor_of_face {T X : FA.FlowTriple P} (d : FA.FaceDatum T X) (t' : FA.FlowTriple P)
    (h : ∃ s : FA.FModule.Strata D.X X, ∃ i : Fin s.1.m, s.1.factor i = t') :
    ∃ s : FA.FModule.Strata D.X T, ∃ i : Fin s.1.m, s.1.factor i = t' := by
  obtain ⟨s, i, rfl⟩ := h
  have hx : (s.1.slot i).OccursAbove D.X s := ⟨s, le_rfl, i, rfl⟩
  obtain ⟨u, _, j, hj⟩ := hx.ofFace d
  exact ⟨u, j, by
    rw [← FA.FlowFactors.slot_triple, hj, FA.CornerSlot.triple_ofFace, FA.FlowFactors.slot_triple]⟩

/-- The chain-level version of `faceIdx`. -/
def chainFaceIdx {T X : FA.FlowTriple P} (d : FA.FaceDatum T X) :
    implicitAtlasIndex D Abar X ↪ implicitAtlasIndex D Abar T where
  toFun a := ⟨⟨a.1.1, factor_of_face D d a.1.1 a.1.2⟩, a.2⟩
  inj' a b h := by
    obtain ⟨⟨t1, h1⟩, x1⟩ := a
    obtain ⟨⟨t2, h2⟩, x2⟩ := b
    have e : t1 = t2 := congrArg (fun z : implicitAtlasIndex D Abar T => z.1.1) h
    subst e
    have e2 : x1 = x2 := eq_of_heq (Sigma.mk.inj_iff.1 h).2
    subst e2
    rfl

theorem factor_of_left {T A B : FA.FlowTriple P} (d : FA.ProdDatum T A B)
    (sB : FA.FModule.Strata D.X B) (t' : FA.FlowTriple P)
    (h : ∃ s : FA.FModule.Strata D.X A, ∃ i : Fin s.1.m, s.1.factor i = t') :
    ∃ s : FA.FModule.Strata D.X T, ∃ i : Fin s.1.m, s.1.factor i = t' := by
  obtain ⟨s, i, rfl⟩ := h
  have hx : (s.1.slot i).OccursAbove D.X s := ⟨s, le_rfl, i, rfl⟩
  obtain ⟨u, _, j, hj⟩ := hx.ofLeft d sB
  exact ⟨u, j, by
    rw [← FA.FlowFactors.slot_triple, hj, FA.CornerSlot.triple_ofLeft, FA.FlowFactors.slot_triple]⟩

theorem factor_of_right {T A B : FA.FlowTriple P} (d : FA.ProdDatum T A B)
    (sA : FA.FModule.Strata D.X A) (t' : FA.FlowTriple P)
    (h : ∃ s : FA.FModule.Strata D.X B, ∃ i : Fin s.1.m, s.1.factor i = t') :
    ∃ s : FA.FModule.Strata D.X T, ∃ i : Fin s.1.m, s.1.factor i = t' := by
  obtain ⟨s, i, rfl⟩ := h
  have hx : (s.1.slot i).OccursAbove D.X s := ⟨s, le_rfl, i, rfl⟩
  obtain ⟨u, _, j, hj⟩ := hx.ofRight d sA
  exact ⟨u, j, by
    rw [← FA.FlowFactors.slot_triple, hj, FA.CornerSlot.triple_ofRight, FA.FlowFactors.slot_triple]⟩

end Index

/-- Over the standard simplex, a factor triple of the left side of a product decomposition is never
a factor triple of the right side: they could only share the breaking vertex, and there the actions
on the two sides are separated by the generator of the breaking point. -/
theorem factor_ne_of_prod {N : ℕ} {P : FA.Generators.{0, 0} (FA.SemiBase.stdSimplex N)}
    {T A B : FA.FlowTriple P} (d : FA.ProdDatum T A B) (u : FA.FlowFactors A)
    (v : FA.FlowFactors B) (i : Fin u.m) (j : Fin v.m) : u.factor i ≠ v.factor j := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  intro h
  have hrange : Set.range (u.factor i).σ.1 = Set.range (v.factor j).σ.1 :=
    congrArg (fun s : Σ n, (FA.SemiBase.stdSimplex N).cell n => Set.range s.2.1)
      (congrArg FA.FlowTriple.underlying h)
  have hu : ∀ x : Fin ((u.pos i).m + 1), ((u.pos i).emb x).val = k.val := by
    intro x
    have hx : (u.factor i).σ.1 x ∈ Set.range (v.factor j).σ.1 := hrange ▸ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hx
    have e := T.σ.2.injective (show T.σ.1 ((FA.rightPos k).emb ((v.pos j).emb y)) =
      T.σ.1 ((FA.leftPos k).emb ((u.pos i).emb x)) from hy)
    have e' := congrArg Fin.val e
    change k.val + ((v.pos j).emb y).val = ((u.pos i).emb x).val at e'
    have hlt : ((u.pos i).emb x).val < k.val + 1 := ((u.pos i).emb x).isLt
    omega
  have hv : ∀ y : Fin ((v.pos j).m + 1), ((v.pos j).emb y).val = 0 := by
    intro y
    have hy : (v.factor j).σ.1 y ∈ Set.range (u.factor i).σ.1 := hrange.symm ▸ ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := hy
    have e := T.σ.2.injective (show T.σ.1 ((FA.leftPos k).emb ((u.pos i).emb x)) =
      T.σ.1 ((FA.rightPos k).emb ((v.pos j).emb y)) from hx)
    have e' := congrArg Fin.val e
    change ((u.pos i).emb x).val = k.val + ((v.pos j).emb y).val at e'
    have hlt : ((u.pos i).emb x).val < k.val + 1 := ((u.pos i).emb x).isLt
    omega
  have h1 : u.a i.castSucc = Fin.last u.ell := by
    apply u.j_mono.injective
    rw [u.j_last]
    apply Fin.ext
    rw [← u.pos_first i]
    exact hu 0
  have h2 : u.a i.succ = Fin.last u.ell := by
    apply u.j_mono.injective
    rw [u.j_last]
    apply Fin.ext
    rw [← u.pos_last i]
    exact hu (Fin.last _)
  have h3 : v.a j.castSucc = 0 := by
    apply v.j_mono.injective
    rw [v.j_first]
    apply Fin.ext
    rw [← v.pos_first j]
    exact hv 0
  have h4 : v.a j.succ = 0 := by
    apply v.j_mono.injective
    rw [v.j_first]
    apply Fin.ext
    rw [← v.pos_last j]
    exact hv (Fin.last _)
  let α : Fin (u.m + 1) → ℝ := fun l => P.action _ (u.label l)
  let β : Fin (v.m + 1) → ℝ := fun l => P.action _ (v.label l)
  have hup : α i.succ ≤ α (Fin.last u.m) := by
    have key : ∀ n (hn : i.val + 1 + n < u.m + 1), α i.succ ≤ α ⟨i.val + 1 + n, hn⟩ := by
      intro n
      induction n with
      | zero => intro _; exact le_of_eq rfl
      | succ n ih =>
        intro hn
        let l : Fin u.m := ⟨i.val + 1 + n, by omega⟩
        have hlast : ∀ l' : Fin (u.m + 1), i.succ ≤ l' → u.a l' = Fin.last u.ell := fun l' hl' =>
          le_antisymm (Fin.le_last _) (h2 ▸ u.a_mono hl')
        have e1 := hlast l.castSucc (Fin.le_def.2 (by
          show i.val + 1 ≤ i.val + 1 + n
          omega))
        have e2 := hlast l.succ (Fin.le_def.2 (by
          show i.val + 1 ≤ i.val + 1 + n + 1
          omega))
        rcases u.admissible l with hc | hc
        · rw [e1, e2] at hc
          exact absurd hc (lt_irrefl _)
        · exact le_trans (ih (by omega)) (le_of_lt hc)
    have hn : i.val + 1 + (u.m - (i.val + 1)) < u.m + 1 := by
      have := i.isLt
      omega
    have e : (⟨i.val + 1 + (u.m - (i.val + 1)), hn⟩ : Fin (u.m + 1)) = Fin.last u.m := by
      apply Fin.ext
      have := i.isLt
      show i.val + 1 + (u.m - (i.val + 1)) = u.m
      omega
    exact e ▸ key _ hn
  have hlo : β 0 ≤ β j.castSucc := by
    have key : ∀ n (hn : n ≤ j.val), β 0 ≤ β ⟨n, by have := j.isLt; omega⟩ := by
      intro n
      induction n with
      | zero => intro _; exact le_of_eq rfl
      | succ n ih =>
        intro hn
        let l : Fin v.m := ⟨n, by have := j.isLt; omega⟩
        have hzero : ∀ l' : Fin (v.m + 1), l' ≤ j.castSucc → v.a l' = 0 := fun l' hl' =>
          le_antisymm (h3 ▸ v.a_mono hl') (Fin.zero_le _)
        have e1 := hzero l.castSucc (Fin.le_def.2 (by
          show n ≤ j.val
          omega))
        have e2 := hzero l.succ (Fin.le_def.2 (by
          show n + 1 ≤ j.val
          omega))
        rcases v.admissible l with hc | hc
        · rw [e1, e2] at hc
          exact absurd hc (lt_irrefl _)
        · exact le_trans (ih (by omega)) (le_of_lt hc)
    exact key j.val le_rfl
  have hstrict : β j.castSucc < β j.succ := by
    rcases v.admissible j with hc | hc
    · rw [h3, h4] at hc
      exact absurd hc (lt_irrefl _)
    · exact hc
  have htot : (⟨_, (u.factor i).q⟩ : P.total) = ⟨_, (v.factor j).q⟩ :=
    congrArg (fun t : FA.FlowTriple P =>
      (⟨(FA.SemiBase.stdSimplex N).lastVertex t.σ, t.q⟩ : P.total)) h
  have hq : α i.succ = β j.succ :=
    FA.total_action (((u.factor_q_total i).symm.trans htot).trans (v.factor_q_total j))
  have hAq : α (Fin.last u.m) = P.action _ q :=
    FA.total_action (u.label_last.trans (FA.FlowTriple.sub_q_total _ _ _ _ _ _ _))
  have hBp : β 0 = P.action _ q :=
    FA.total_action (v.label_first.trans (FA.FlowTriple.sub_p_total _ _ _ _ _ _ _))
  linarith

/-- The chain-level version of `prodIdx` over the standard simplex. -/
def chainProdIdx {N : ℕ} {P : FA.Generators.{0, 0} (FA.SemiBase.stdSimplex N)}
    (D : FA.FlowCategoryDiagram (FA.SemiBase.stdSimplex N) P) (Abar : FA.FlowTriple P → Type)
    {T A B : FA.FlowTriple P} (d : FA.ProdDatum T A B) (sA : FA.FModule.Strata D.X A)
    (sB : FA.FModule.Strata D.X B) :
    implicitAtlasIndex D Abar A ⊕ₗ implicitAtlasIndex D Abar B ↪ implicitAtlasIndex D Abar T where
  toFun x := Sum.elim
    (fun a : implicitAtlasIndex D Abar A =>
      (⟨⟨a.1.1, factor_of_left D d sB a.1.1 a.1.2⟩, a.2⟩ : implicitAtlasIndex D Abar T))
    (fun b : implicitAtlasIndex D Abar B =>
      (⟨⟨b.1.1, factor_of_right D d sA b.1.1 b.1.2⟩, b.2⟩ : implicitAtlasIndex D Abar T))
    (ofLex x)
  inj' x y h := by
    have cross : ∀ (a : implicitAtlasIndex D Abar A) (b : implicitAtlasIndex D Abar B),
        a.1.1 ≠ b.1.1 := by
      intro a b e
      obtain ⟨s, i, hi⟩ := a.1.2
      obtain ⟨s', j, hj⟩ := b.1.2
      exact factor_ne_of_prod d s.1 s'.1 i j (hi.trans (e.trans hj.symm))
    obtain ⟨x, rfl⟩ := toLex.surjective x
    obtain ⟨y, rfl⟩ := toLex.surjective y
    have hfst := congrArg (fun z : implicitAtlasIndex D Abar T => z.1.1) h
    rcases x with a | b <;> rcases y with a' | b'
    · obtain ⟨⟨t1, h1⟩, x1⟩ := a
      obtain ⟨⟨t2, h2⟩, x2⟩ := a'
      have e : t1 = t2 := hfst
      subst e
      have e2 : x1 = x2 := eq_of_heq (Sigma.mk.inj_iff.1 h).2
      subst e2
      rfl
    · exact absurd hfst (cross a b')
    · exact absurd hfst.symm (cross a' b)
    · obtain ⟨⟨t1, h1⟩, x1⟩ := b
      obtain ⟨⟨t2, h2⟩, x2⟩ := b'
      have e : t1 = t2 := hfst
      subst e
      have e2 : x1 = x2 := eq_of_heq (Sigma.mk.inj_iff.1 h).2
      subst e2
      rfl

end ImplicitAtlas.Full.EQ.MFChainOps.Canonical
