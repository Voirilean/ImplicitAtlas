import Mathlib
import ImplicitAtlas.Specs.ChainRegrading
import ImplicitAtlas.Specs.Full.HA.SheafOperations
import ImplicitAtlas.Specs.Full.HA.HomotopyDescent

/-!
# HA06 · Pardon, Appendix A.6.1–4 and (A.6.3)–(A.6.8)

Relative singular chains with coefficients in `R`, closed-set supports, orientation sheaves
with and without boundary, and the complex `F•` of (A.6.7).  This is a SPEC card: definitions
and statements only.  Convention A.6.1: no second countability or paracompactness is assumed.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicTopology TopologicalSpace Opposite

noncomputable section
namespace ImplicitAtlas.Full.HA

section ChainsOverR

variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]

/-! ## Non-augmented singular chains and relative chains over `R` -/

/-- Non-augmented singular chains with coefficients in `R`, generalizing `VFC.chainsQ`. -/
def singularFunctor : TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} R) ℕ :=
  TopCat.toSSet ⋙ (SimplicialObject.whiskering _ _).obj (ModuleCat.free R) ⋙
    alternatingFaceMapComplex _

/-- The chain map of the inclusion of a subspace. -/
def subspaceChain (A : Set X) :
    (singularFunctor R).obj (TopCat.of ↥A) ⟶ (singularFunctor R).obj (TopCat.of X) :=
  (singularFunctor R).map (X := TopCat.of ↥A) (Y := TopCat.of X)
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, X))

/-- Relative singular chains of the pair `(X, A)`: the cokernel of `C•(A) → C•(X)`.
For chains supported on `Z`, take `A = Zᶜ`. -/
def singularPair (A : Set X) : ChainComplex (ModuleCat.{0} R) ℕ :=
  cokernel (subspaceChain R A)

/-- The projection of absolute chains to relative chains. -/
def singularPairProj (A : Set X) : (singularFunctor R).obj (TopCat.of X) ⟶ singularPair R A :=
  cokernel.π (subspaceChain R A)

instance singularPairProj_epi (A : Set X) : Epi (singularPairProj R A) := by
  unfold singularPairProj
  infer_instance

variable {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y']

/-- A continuous map of pairs induces a chain map on the quotients. -/
def pairMap (A : Set X) (B : Set Y) (f : C(X,Y)) (hf : Set.MapsTo f A B) :
    singularPair R A ⟶ singularPair R B := by
  refine cokernel.desc (subspaceChain R A)
    ((singularFunctor R).map (X := TopCat.of X) (Y := TopCat.of Y) f ≫ singularPairProj R B) ?_
  let g : C(↥A, ↥B) :=
    ⟨fun a => ⟨f a, hf a.property⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have square : subspaceChain R A ≫
      (singularFunctor R).map (X := TopCat.of X) (Y := TopCat.of Y) f =
      (singularFunctor R).map (X := TopCat.of ↥A) (Y := TopCat.of ↥B) g ≫ subspaceChain R B := by
    unfold subspaceChain
    rw [← (singularFunctor R).map_comp, ← (singularFunctor R).map_comp]
    rfl
  rw [← Category.assoc, square, Category.assoc]
  unfold singularPairProj
  rw [cokernel.condition, comp_zero]

theorem pairMap_proj (A : Set X) (B : Set Y) (f : C(X,Y)) (hf : Set.MapsTo f A B) :
    singularPairProj R A ≫ pairMap R A B f hf =
      (singularFunctor R).map (X := TopCat.of X) (Y := TopCat.of Y) f ≫ singularPairProj R B := by
  unfold singularPairProj pairMap
  exact cokernel.π_desc _ _ _

theorem pairMap_id (A : Set X) (hf : Set.MapsTo (ContinuousMap.id X) A A) :
    pairMap R A A (ContinuousMap.id X) hf = 𝟙 _ := by
  rw [← cancel_epi (singularPairProj R A), pairMap_proj, Category.comp_id]
  have : (singularFunctor R).map (X := TopCat.of X) (Y := TopCat.of X) (ContinuousMap.id X) =
      𝟙 _ := (singularFunctor R).map_id (TopCat.of X)
  rw [this, Category.id_comp]

theorem pairMap_comp (A : Set X) (B : Set Y) (C' : Set Y') (f : C(X,Y)) (g : C(Y,Y'))
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g B C') :
    pairMap R A B f hf ≫ pairMap R B C' g hg =
      pairMap R A C' (g.comp f) (hg.comp hf) := by
  rw [← cancel_epi (singularPairProj R A), ← Category.assoc, pairMap_proj, Category.assoc,
    pairMap_proj, ← Category.assoc, ← (singularFunctor R).map_comp, pairMap_proj]
  rfl

/-! ## Integral reverse grading, padded by zero -/

/-- Chain degree `k ≥ 0` sits in cochain degree `m - k`; every other cochain degree
(chain degree negative) is the zero module.  `m` may be positive, zero or negative. -/
def regradeFunctor (m : ℤ) : ChainComplex (ModuleCat.{0} R) ℕ ⥤ ComplexOf R :=
  (ImplicitAtlas.chainIndex m).extendFunctor (ModuleCat.{0} R)

/-- At a degree in the image of the embedding we recover the original chain group. -/
def regradeIso (m : ℤ) (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) :
    ((regradeFunctor R m).obj K).X (m - (n : ℤ)) ≅ K.X n :=
  K.extendXIso (ImplicitAtlas.chainIndex m) (i := n) rfl

/-- Cochain degrees above `m` carry the zero module, i.e. negative chain degrees. -/
theorem regrade_isZero_of_lt (m q : ℤ) (K : ChainComplex (ModuleCat.{0} R) ℕ) (h : m < q) :
    IsZero (((regradeFunctor R m).obj K).X q) := by
  apply K.isZero_extend_X (ImplicitAtlas.chainIndex m) q
  intro n
  change m - (n : ℤ) ≠ q
  omega

end ChainsOverR

/-! ## Complexes indexed by arbitrary subsets (supports of Lemma A.6.3) -/

/-- A contravariant system of cochain complexes indexed by *all* subsets of `X`:
`res S T : F(S) → F(T)` for `T ⊆ S`.  Used for `S ↦ C_•(X, X ∖ S)`. -/
structure SetComplex (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] where
  obj : Set X → ComplexOf R
  res : ∀ S T : Set X, T ⊆ S → (obj S ⟶ obj T)
  res_id : ∀ S : Set X, res S S (Set.Subset.refl S) = 𝟙 (obj S)
  res_comp : ∀ (S T U : Set X) (h : T ⊆ S) (g : U ⊆ T),
    res S T h ≫ res T U g = res S U (g.trans h)

/-- Relative chains supported near a set `S`, `C_{m-•}(X, X ∖ S)`, in cochain degree `•`;
negative chain degrees are padded by zero.  Restriction `S ⊇ T` is induced by the identity of
`X`, a map of pairs `(X, X ∖ S) → (X, X ∖ T)`. -/
def supportSet (R : Type) [CommRing R] (m : ℤ) (X : Type) [TopologicalSpace X] :
    SetComplex R X where
  obj S := (regradeFunctor R m).obj (singularPair R Sᶜ)
  res S T h := (regradeFunctor R m).map
    (pairMap R Sᶜ Tᶜ (ContinuousMap.id X) (fun x hx hxT => hx (h hxT)))
  res_id S := by
    dsimp only
    rw [pairMap_id, CategoryTheory.Functor.map_id]
  res_comp S T U h g := by
    rw [← CategoryTheory.Functor.map_comp, pairMap_comp]
    rfl

section Supports

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]

/-- Restriction on cohomology of a `SetComplex`. -/
def SetComplex.resH (F : SetComplex R X) (i : ℤ) (S T : Set X) (h : T ⊆ S) :
    (F.obj S).homology i ⟶ (F.obj T).homology i :=
  HomologicalComplex.homologyMap (F.res S T h) i

/-- A.6.3(i) as a predicate: `F(∅)` is acyclic. -/
def SetComplex.emptyAcyclic (F : SetComplex R X) : Prop :=
  Acyclic (F.obj ∅)

/-- A.6.3(ii) as a predicate, in the elementwise form of `mvDescent`: for closed `A, B`, every
cocycle of the three-column complex `F(A ∪ B) → F(A) ⊕ F(B) → F(A ∩ B)` (shifts `0, 1, 2`,
signs `+, −, +`) is a coboundary.  Nothing is assumed for non-closed sets. -/
def SetComplex.closedMayerVietoris (F : SetComplex R X) : Prop :=
  ∀ (A B : Set X), IsClosed A → IsClosed B →
    ∀ (n : ℤ) (z : (F.obj (A ∪ B)).X n) (a : (F.obj A).X (n-1))
      (b : (F.obj B).X (n-1)) (t : (F.obj (A ∩ B)).X (n-2)),
    (F.obj (A ∪ B)).d n (n+1) z = 0 →
    (F.res (A ∪ B) A (fun _ hx => Or.inl hx)).f n z = (F.obj A).d (n-1) n a →
    (F.res (A ∪ B) B (fun _ hx => Or.inr hx)).f n z = (F.obj B).d (n-1) n b →
    (F.res A (A ∩ B) (fun _ hx => hx.1)).f (n-1) a -
      (F.res B (A ∩ B) (fun _ hx => hx.2)).f (n-1) b +
      (F.obj (A ∩ B)).d (n-2) (n-1) t = 0 →
    ∃ (y : (F.obj (A ∪ B)).X (n-1)) (u : (F.obj A).X (n-2))
      (v : (F.obj B).X (n-2)) (w : (F.obj (A ∩ B)).X (n-3)),
      (F.obj (A ∪ B)).d (n-1) n y = z ∧
      (F.res (A ∪ B) A (fun _ hx => Or.inl hx)).f (n-1) y - (F.obj A).d (n-2) (n-1) u = a ∧
      (F.res (A ∪ B) B (fun _ hx => Or.inr hx)).f (n-1) y - (F.obj B).d (n-2) (n-1) v = b ∧
      (F.res A (A ∩ B) (fun _ hx => hx.1)).f (n-2) u -
        (F.res B (A ∩ B) (fun _ hx => hx.2)).f (n-2) v +
        (F.obj (A ∩ B)).d (n-3) (n-2) w = t

/-- A non-empty family of closed sets, closed under finite intersections up to refinement
(a filtered family under reverse inclusion). -/
def FilteredClosedFamily (S : Set (Set X)) : Prop :=
  S.Nonempty ∧ (∀ L ∈ S, IsClosed L) ∧ ∀ L ∈ S, ∀ M ∈ S, ∃ N ∈ S, N ⊆ L ∧ N ⊆ M

/-- Comparison on cohomology along a family `S` of supersets of `K` (as `classComparison`):
every class of `F(K)` extends to some `F(L)`, and a class of `F(L)` vanishing on `K`
vanishes on a smaller member of the family. -/
def SetComplex.classComparison (F : SetComplex R X) (K : Set X) (S : Set (Set X)) (i : ℤ) :
    Prop :=
  (∀ a : (F.obj K).homology i, ∃ (L : Set X) (_ : L ∈ S) (h : K ⊆ L)
    (b : (F.obj L).homology i), F.resH i L K h b = a) ∧
  (∀ L ∈ S, ∀ (h : K ⊆ L) (b : (F.obj L).homology i), F.resH i L K h b = 0 →
    ∃ (M : Set X) (_ : M ∈ S) (g : M ⊆ L), F.resH i L M g b = 0)

/-- The same comparison at the level of chain modules in each cochain degree: this is the
chain-level statement `colim_α F(K_α) ≅ F(K)` ("in fact a chain-level isomorphism"). -/
def SetComplex.chainComparison (F : SetComplex R X) (K : Set X) (S : Set (Set X)) (n : ℤ) :
    Prop :=
  (∀ a : (F.obj K).X n, ∃ (L : Set X) (_ : L ∈ S) (h : K ⊆ L) (b : (F.obj L).X n),
    (F.res L K h).f n b = a) ∧
  (∀ L ∈ S, ∀ (h : K ⊆ L) (b : (F.obj L).X n), (F.res L K h).f n b = 0 →
    ∃ (M : Set X) (_ : M ∈ S) (g : M ⊆ L), (F.res L M g).f n b = 0)

/-- The diagram `L ↦ F(L)` over a family `S` of subsets ordered by inclusion (so that a
smaller member gives a later object after `op`). -/
def SetComplex.familyDiagram (F : SetComplex R X) (S : Set (Set X)) : (↥S)ᵒᵖ ⥤ ComplexOf R where
  obj L := F.obj L.unop.1
  map {L M} f := F.res L.unop.1 M.unop.1 (leOfHom f.unop)
  map_id L := F.res_id L.unop.1
  map_comp {L M N} f g := (F.res_comp L.unop.1 M.unop.1 N.unop.1 (leOfHom f.unop)
    (leOfHom g.unop)).symm

/-- If `K` lies in every member of `S`, the restrictions `F(L) → F(K)` form a cocone. -/
def SetComplex.familyCocone (F : SetComplex R X) (S : Set (Set X)) (K : Set X)
    (hK : ∀ L ∈ S, K ⊆ L) : Cocone (F.familyDiagram S) where
  pt := F.obj K
  ι :=
    { app := fun L => F.res L.unop.1 K (hK L.unop.1 L.unop.2)
      naturality := fun L M f => by
        simp only [SetComplex.familyDiagram, Functor.const_obj_obj, Functor.const_obj_map,
          Category.comp_id]
        exact F.res_comp L.unop.1 M.unop.1 K (leOfHom f.unop) (hK M.unop.1 M.unop.2) }

/-- The natural map `colim_{L ∈ S} F(L) → F(K)` for a family `S` of supersets of `K`
(the map of A.6.3(iii) when `K = ⋂ S`). -/
def SetComplex.familyComparison (F : SetComplex R X) (S : Set (Set X)) (K : Set X)
    (hK : ∀ L ∈ S, K ⊆ L) : colimit (F.familyDiagram S) ⟶ F.obj K :=
  colimit.desc _ (F.familyCocone S K hK)

theorem subset_of_eq_sInter {S : Set (Set X)} {K : Set X} (h : K = ⋂₀ S) : ∀ L ∈ S, K ⊆ L :=
  fun L hL => h ▸ Set.sInter_subset_of_mem hL

/-- Lemma A.6.3(i) for `X`, in cochain regrading `m`: `C_•(X, X)` is acyclic. -/
def SupportEmptyAcyclic (R : Type) [CommRing R] (m : ℤ) (X : Type) [TopologicalSpace X] : Prop :=
  (supportSet R m X).emptyAcyclic

/-- Lemma A.6.3(ii): Mayer–Vietoris acyclicity for closed `A, B`. -/
def SupportClosedMayerVietoris (R : Type) [CommRing R] (m : ℤ) (X : Type) [TopologicalSpace X] :
    Prop :=
  (supportSet R m X).closedMayerVietoris

/-- Lemma A.6.3(iii), cohomological form: for a filtered family of closed sets with
intersection `K`, `colim C_•(X, X ∖ K_α) → C_•(X, X ∖ K)` is a quasi-isomorphism
(surjective on cohomology with the kernel killed in the colimit). -/
def SupportFilteredHomology (R : Type) [CommRing R] (m : ℤ) (X : Type) [TopologicalSpace X] :
    Prop :=
  ∀ (S : Set (Set X)) (K : Set X), FilteredClosedFamily S → K = ⋂₀ S →
    ∀ i : ℤ, (supportSet R m X).classComparison K S i

/-- Lemma A.6.3(iii), chain-level form ("in fact an isomorphism of chain complexes"). -/
def SupportFilteredChains (R : Type) [CommRing R] (m : ℤ) (X : Type) [TopologicalSpace X] :
    Prop :=
  ∀ (S : Set (Set X)) (K : Set X), FilteredClosedFamily S → K = ⋂₀ S →
    ∀ n : ℤ, (supportSet R m X).chainComparison K S n

/-- Lemma A.6.3(iii), the natural map form: for a filtered family of closed sets with
intersection `K`, the canonical map `colim_α C_•(X, X ∖ K_α) → C_•(X, X ∖ K)` induces
isomorphisms on all cohomology modules (a quasi-isomorphism). -/
def SupportFilteredQuasiIso (R : Type) [CommRing R] (m : ℤ) (X : Type) [TopologicalSpace X] :
    Prop :=
  ∀ (S : Set (Set X)) (K : Set X) (h : K = ⋂₀ S), FilteredClosedFamily S → ∀ i : ℤ,
    IsIso (HomologicalComplex.homologyMap
      ((supportSet R m X).familyComparison S K (subset_of_eq_sInter h)) i)

/-- Lemma A.6.3(iii), the natural map is even an isomorphism of chain complexes. -/
def SupportFilteredIso (R : Type) [CommRing R] (m : ℤ) (X : Type) [TopologicalSpace X] :
    Prop :=
  ∀ (S : Set (Set X)) (K : Set X) (h : K = ⋂₀ S), FilteredClosedFamily S →
    IsIso ((supportSet R m X).familyComparison S K (subset_of_eq_sInter h))

/-- The statement of Lemma A.6.3 for an arbitrary topological space `X` (Convention A.6.1):
(i), (ii) and (iii) in its quasi-isomorphism form.  The concrete elementwise forms of (iii)
are `SupportFilteredHomology` and `SupportFilteredChains`; the chain-level isomorphism is
`SupportFilteredIso`. -/
def SupportHomotopyKSheaf (R : Type) [CommRing R] (m : ℤ) (X : Type) [TopologicalSpace X] :
    Prop :=
  SupportEmptyAcyclic R m X ∧ SupportClosedMayerVietoris R m X ∧ SupportFilteredQuasiIso R m X

/-- Restriction of the support system to compact sets, giving the K-presheaf
`K ↦ C_{m-•}(X, X ∖ K)` used in the paper. -/
def supportKComplex (R : Type) [CommRing R] (m : ℤ) (X : Type) [TopologicalSpace X] :
    KComplex R X where
  obj K := (supportSet R m X).obj K.1
  res K L h := (supportSet R m X).res K.1 L.1 h
  res_id K := (supportSet R m X).res_id K.1
  res_comp K L M h g := (supportSet R m X).res_comp K.1 L.1 M.1 h g

end Supports

/-! ## Orientation K-sheaf of a space (Definition A.6.2) -/

section Orientation

variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]

/-- `o(K) = H_n(X, X ∖ K)` (Pardon, Definition A.6.2). -/
def localOrientation (n : ℕ) (K : KSet X) : ModuleCat.{0} R :=
  (singularPair R K.1ᶜ).homology n

/-- Restriction `o(K) → o(L)` for `L ⊆ K`, induced by the identity of `X`. -/
def localOrientationRes (n : ℕ) (K L : KSet X) (h : L.1 ⊆ K.1) :
    localOrientation R n K ⟶ localOrientation R n L :=
  HomologicalComplex.homologyMap
    (pairMap R K.1ᶜ L.1ᶜ (ContinuousMap.id X) (fun x hx hxL => hx (h hxL))) n

/-- The orientation K-sheaf of an `n`-manifold without boundary, `K ↦ H_n(X, X ∖ K)`. -/
def orientationK (n : ℕ) (X : Type) [TopologicalSpace X] : CompactModule R X where
  obj K := localOrientation R n K
  res K L h := localOrientationRes R n K L h
  res_id K := by
    dsimp only
    unfold localOrientationRes
    rw [pairMap_id]
    exact HomologicalComplex.homologyMap_id _ _
  res_comp K L M h g := by
    unfold localOrientationRes
    rw [← HomologicalComplex.homologyMap_comp, pairMap_comp]
    rfl

/-- The orientation sheaf on open sets: the sections over `U` are
`lim_{K ⊆ U} H_n(X, X ∖ K)` (A.1.3). -/
def orientationOpen (n : ℕ) (X : Type) [TopologicalSpace X] : OpenModule R X :=
  alphaToOpen (orientationK R n X)

end Orientation


/-! ## Manifolds with boundary (Convention A.6.1, Definition A.6.2)

A manifold with boundary of dimension `n ≥ 1` is a Hausdorff space with a `ChartedSpace`
structure modelled on the half space `EuclideanHalfSpace n`.  Neither second countability nor
paracompactness is assumed, and no orientation is chosen.  Interior and boundary points are
defined from the atlas (a point is interior when some chart sends it into the open half space);
openness of the interior is then immediate. -/

section Manifold

variable (R : Type) [CommRing R] (n : ℕ) [NeZero n] (M : Type) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

/-- `M ∖ ∂M`: points sent by some chart of the atlas to the open half space. -/
def interiorPoints : Set M :=
  {x | ∃ e ∈ atlas (EuclideanHalfSpace n) M, x ∈ e.source ∧ 0 < (e x).1 0}

/-- `∂M`. -/
def boundaryPoints : Set M := (interiorPoints n M)ᶜ

theorem isOpen_interiorPoints : IsOpen (interiorPoints n M) := by
  have h : interiorPoints n M =
      ⋃ e ∈ atlas (EuclideanHalfSpace n) M, e.source ∩ e ⁻¹' {y | 0 < y.1 0} := by
    ext x
    simp only [interiorPoints, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_preimage, exists_prop]
  rw [h]
  refine isOpen_biUnion fun e _ => ?_
  have hcont : Continuous fun y : EuclideanHalfSpace n => y.1 0 :=
    (EuclideanSpace.proj (0 : Fin n)).continuous.comp continuous_subtype_val
  exact e.continuousOn.isOpen_inter_preimage e.open_source (isOpen_lt continuous_const hcont)

theorem isClosed_boundaryPoints : IsClosed (boundaryPoints n M) :=
  (isOpen_interiorPoints n M).isClosed_compl

/-- The open inclusion `j : M ∖ ∂M ↪ M`. -/
def interiorInclusion : C(↥(interiorPoints n M), M) := ⟨Subtype.val, continuous_subtype_val⟩

theorem interiorInclusion_isOpenEmbedding :
    Topology.IsOpenEmbedding (interiorInclusion n M) :=
  (isOpen_interiorPoints n M).isOpenEmbedding_subtypeVal

/-- The closed inclusion `i : ∂M ↪ M`. -/
def boundaryInclusion : C(↥(boundaryPoints n M), M) := ⟨Subtype.val, continuous_subtype_val⟩

theorem boundaryInclusion_properPreimage (L : KSet M) :
    IsCompact (boundaryInclusion n M ⁻¹' L.1) := by
  have h : Topology.IsClosedEmbedding (boundaryInclusion n M) :=
    (isClosed_boundaryPoints n M).isClosedEmbedding_subtypeVal
  exact h.isCompact_preimage L.2

/-- Local models of a closed tamely embedded codimension-`0` submanifold with boundary of
`∂M ≅ ℝ^{n-1}` inside the half space with coordinates `y 0` (normal) and `y 1, …`:
`∅ ⊆ ℝ^{n-1}`, `ℝ_{≥0} × ℝ^{n-2} ⊆ ℝ^{n-1}` and `ℝ^{n-1} ⊆ ℝ^{n-1}` (A.6.4). -/
def tameModels : Set (Set (EuclideanHalfSpace n)) :=
  {∅, {y | y.1 0 = 0}, {y | y.1 0 = 0 ∧ ∃ h : 1 < n, 0 ≤ y.1 ⟨1, h⟩}}

/-- `N ⊆ ∂M` is a closed tamely embedded codimension-`0` submanifold with boundary: near
every point of `M`, in some chart, `N` is one of the three models of `tameModels`. -/
def IsTameBoundarySubmanifold (N : Set M) : Prop :=
  N ⊆ boundaryPoints n M ∧ IsClosed N ∧
    ∀ x : M, ∃ e ∈ atlas (EuclideanHalfSpace n) M, x ∈ e.source ∧
      ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ e.source ∧
        ∃ S ∈ tameModels n, ∀ z ∈ V, z ∈ N ↔ e z ∈ S

/-- The interior `N°` of `N` as a subset of `∂M` (relative topology of `∂M`). -/
def relativeInterior (N : Set M) : Set M :=
  {x | x ∈ N ∧ ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ∩ boundaryPoints n M ⊆ N}

/-- The domain `M° ∪ N°` of `j` in (A.6.5). -/
def interiorUnion (N : Set M) : Set M := interiorPoints n M ∪ relativeInterior n M N

theorem isOpen_interiorUnion (N : Set M) : IsOpen (interiorUnion n M N) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  rcases hx with hx | ⟨_, V, hV, hxV, hVN⟩
  · exact ⟨interiorPoints n M, fun y hy => Or.inl hy, isOpen_interiorPoints n M, hx⟩
  · refine ⟨V, ?_, hV, hxV⟩
    intro y hy
    by_cases hyI : y ∈ interiorPoints n M
    · exact Or.inl hyI
    · exact Or.inr ⟨hVN ⟨hy, hyI⟩, V, hV, hy, hVN⟩

/-- `M° ∪ N°` as an open subset of `M`. -/
def interiorUnionOpen (N : Set M) : Opens M := ⟨interiorUnion n M N, isOpen_interiorUnion n M N⟩

theorem interiorUnionOpen_isOpenEmbedding (N : Set M) :
    Topology.IsOpenEmbedding (openInclusion (interiorUnionOpen n M N)) :=
  (isOpen_interiorUnion n M N).isOpenEmbedding_subtypeVal

/-- The orientation sheaf `o_{M ∖ ∂M}` of the open `n`-manifold `M ∖ ∂M`. -/
def orientationInterior : OpenModule R ↥(interiorPoints n M) :=
  orientationOpen R n ↥(interiorPoints n M)

/-- Definition A.6.2: `o_M := j_* o_{M ∖ ∂M}`. -/
def orientationM : OpenModule R M :=
  directOpen (interiorInclusion n M) (orientationInterior R n M)

/-- Definition A.6.2: `o_{M rel ∂M} := j_! o_{M ∖ ∂M}`. -/
def orientationRelBoundary : OpenModule R M :=
  extensionByZero (interiorInclusion n M) (interiorInclusion_isOpenEmbedding n M)
    (orientationInterior R n M)

/-- The first map of (A.6.3): `o_{M rel ∂M} → o_M`, the canonical map `j_! → j_*`. -/
def orientationRelBoundaryInclusion : (orientationRelBoundary R n M).Hom (orientationM R n M) :=
  extensionInclusion (interiorInclusion n M) (interiorInclusion_isOpenEmbedding n M)
    (orientationInterior R n M)

/-- The sheaf `i_* o_{∂M}` on `M`, where `o_{∂M}` is the orientation sheaf of the
`(n-1)`-manifold `∂M`. -/
def orientationBoundaryPushforward : OpenModule R M :=
  directOpen (boundaryInclusion n M) (orientationOpen R (n - 1) ↥(boundaryPoints n M))

end Manifold

/-! ## K-complexes of relative chains, cones and K-modules of cohomology -/

section KModules

variable {R : Type} [CommRing R] {Y : Type} [TopologicalSpace Y]

/-- The cohomology of a K-complex in degree `i` as a K-module (compatible restrictions). -/
def homologyModuleK (F : KComplex R Y) (i : ℤ) : CompactModule R Y where
  obj K := (F.obj K).homology i
  res K L h := resH F i K L h
  res_id K := by
    dsimp only
    unfold resH
    rw [F.res_id]
    exact HomologicalComplex.homologyMap_id _ _
  res_comp K L M h g := by
    unfold resH
    rw [← HomologicalComplex.homologyMap_comp, F.res_comp]

/-- A morphism of K-complexes induces a morphism of cohomology K-modules. -/
def homologyModuleMap {F G : KComplex R Y} (u : KArrow F G) (i : ℤ) :
    (homologyModuleK F i).Hom (homologyModuleK G i) where
  app K := HomologicalComplex.homologyMap (u.app K.unop) i
  naturality K L f := by
    show resH F i K.unop L.unop (leOfHom f.unop) ≫
        HomologicalComplex.homologyMap (u.app L.unop) i =
      HomologicalComplex.homologyMap (u.app K.unop) i ≫ resH G i K.unop L.unop (leOfHom f.unop)
    unfold resH
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      u.naturality]

/-- Objectwise shift of a morphism of K-complexes. -/
def objectwiseShiftArrow {F G : KComplex R Y} (u : KArrow F G) (n : ℤ) :
    KArrow (objectwiseShift F n) (objectwiseShift G n) where
  app K := shiftMap (u.app K) n
  naturality K L h := by
    show shiftMap (F.res K L h) n ≫ shiftMap (u.app L) n =
      shiftMap (u.app K) n ≫ shiftMap (G.res K L h) n
    rw [← shiftMap_comp, ← shiftMap_comp, u.naturality]

/-- The projection `cone(u) → F[1]` of the cone sequence, as a morphism of K-complexes. -/
def coneProjK {F G : KComplex R Y} (u : KArrow F G) : KArrow (kCone u) (objectwiseShift F 1) where
  app K := coneProj (u.app K)
  naturality K L h := by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a, b⟩
    rfl

end KModules

/-! ## Support families and the complex `F•` of (A.6.7) -/

section Relief

variable (R : Type) [CommRing R]

/-- A monotone assignment `K ↦ Z(K) ⊆ P` of subsets of a space `P` to compacta of `Y`
(`K ∩ X`, or its preimage in `N`, in (A.6.7)). -/
structure SupportFamily (Y P : Type) [TopologicalSpace Y] where
  set : KSet Y → Set P
  mono : ∀ K L : KSet Y, L.1 ⊆ K.1 → set L ⊆ set K

/-- `K ↦ C_{m-•}(P, P ∖ Z(K))` as a K-complex on `Y`: negative chain degrees padded by zero. -/
def supportPairK (m : ℤ) {Y P : Type} [TopologicalSpace Y] [TopologicalSpace P]
    (Z : SupportFamily Y P) : KComplex R Y where
  obj K := (regradeFunctor R m).obj (singularPair R (Z.set K)ᶜ)
  res K L h := (regradeFunctor R m).map
    (pairMap R (Z.set K)ᶜ (Z.set L)ᶜ (ContinuousMap.id P)
      (fun _ hx hxL => hx (Z.mono K L h hxL)))
  res_id K := by
    dsimp only
    rw [pairMap_id, CategoryTheory.Functor.map_id]
  res_comp K L M h g := by
    dsimp only
    rw [← CategoryTheory.Functor.map_comp, pairMap_comp]
    rfl

/-- The map of pairs `(P, P ∖ Z(K)) → (Q, Q ∖ W(K))` induced by `ι : P → Q` is a morphism of
K-complexes (naturality by functoriality of `pairMap`). -/
def supportPairArrow (m : ℤ) {Y P Q : Type} [TopologicalSpace Y] [TopologicalSpace P]
    [TopologicalSpace Q] (Z : SupportFamily Y P) (W : SupportFamily Y Q) (ι : C(P,Q))
    (hι : ∀ K : KSet Y, Set.MapsTo ι (Z.set K)ᶜ (W.set K)ᶜ) :
    KArrow (supportPairK R m Z) (supportPairK R m W) where
  app K := (regradeFunctor R m).map (pairMap R (Z.set K)ᶜ (W.set K)ᶜ ι (hι K))
  naturality K L h := by
    show (regradeFunctor R m).map _ ≫ (regradeFunctor R m).map _ =
      (regradeFunctor R m).map _ ≫ (regradeFunctor R m).map _
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, pairMap_comp, pairMap_comp]
    rfl

/-- The family `K ↦ K` of compacta of `M` itself. -/
def ambientFamily (M : Type) [TopologicalSpace M] : SupportFamily M M :=
  ⟨fun K => K.1, fun _ _ h => h⟩

/-- The family `K ↦ K ∩ N`, as a subset of the subspace `N ⊆ M`. -/
def subspaceFamily {M : Type} [TopologicalSpace M] (N : Set M) : SupportFamily M ↥N :=
  ⟨fun K => (Subtype.val : N → M) ⁻¹' K.1, fun _ _ h => Set.preimage_mono h⟩

/-- The inclusion of pairs `(N, N ∖ K) → (M, M ∖ K)`, `C_{n-1-•}`, the map in (A.6.7). -/
def subspacePairArrow (n : ℕ) {M : Type} [TopologicalSpace M] (N : Set M) :
    KArrow (supportPairK R ((n : ℤ) - 1) (subspaceFamily N))
      (supportPairK R ((n : ℤ) - 1) (ambientFamily M)) :=
  supportPairArrow R ((n : ℤ) - 1) (subspaceFamily N) (ambientFamily M)
    ⟨Subtype.val, continuous_subtype_val⟩ (fun _ _ hx => hx)

variable {M : Type} [TopologicalSpace M]

/-- The set `K ∩ X ⊆ M` for a compact `K ⊆ X⁺ = OnePoint X` (`K` meaning `K ∩ X`). -/
def onePointClosure (X : Set M) (K : KSet (OnePoint ↥X)) : Set M :=
  Subtype.val '' (OnePoint.some ⁻¹' K.1)

theorem onePointClosure_mono (X : Set M) (K L : KSet (OnePoint ↥X)) (h : L.1 ⊆ K.1) :
    onePointClosure X L ⊆ onePointClosure X K :=
  Set.image_mono (Set.preimage_mono h)

/-- `K ↦ K ∩ X ⊆ M`. -/
def reliefTargetFamily (X : Set M) : SupportFamily (OnePoint ↥X) M :=
  ⟨onePointClosure X, onePointClosure_mono X⟩

/-- `K ↦ K ∩ X ∩ N`, as a subset of `N`. -/
def reliefSourceFamily (X N : Set M) : SupportFamily (OnePoint ↥X) ↥N :=
  ⟨fun K => (Subtype.val : N → M) ⁻¹' onePointClosure X K,
    fun K L h => Set.preimage_mono (onePointClosure_mono X K L h)⟩

/-- The map `C_{n-1-•}(N, N ∖ K) → C_{n-1-•}(M, M ∖ K)` of (A.6.7), `K` meaning `K ∩ X`,
over `X⁺`. -/
def reliefArrow (n : ℕ) (X N : Set M) :
    KArrow (supportPairK R ((n : ℤ) - 1) (reliefSourceFamily X N))
      (supportPairK R ((n : ℤ) - 1) (reliefTargetFamily X)) :=
  supportPairArrow R ((n : ℤ) - 1) (reliefSourceFamily X N) (reliefTargetFamily X)
    ⟨Subtype.val, continuous_subtype_val⟩ (fun _ _ hx => hx)

/-- The K-complex `F•(K) = [C_{n-1-•}(N, N ∖ K) → C_{n-•}(M, M ∖ K)]` of (A.6.7) on `X⁺`
(mapping cone in the convention `[A^• → B^{•-1}]` of A.0.2, i.e. `(cone u)[-1]` as in
`pardonCone`; `K` stands for `K ∩ X`). -/
def reliefComplex (n : ℕ) (X N : Set M) : KComplex R (OnePoint ↥X) :=
  objectwiseShift (kCone (reliefArrow R n X N)) (-1)

/-- The left-hand side of (A.6.5) in degree `i`: `H^i[C_{n-1-•}(N,N∖X) → C_{n-•}(M,M∖X)]`,
that is, `H^i F•(X⁺)` (the whole compact space `X⁺`, so `K ∩ X = X`). -/
def reliefGlobal (n : ℕ) (X N : Set M) (i : ℤ) : ModuleCat.{0} R :=
  ((reliefComplex R n X N).obj ⟨Set.univ, isCompact_univ⟩).homology i

/-- The compact-module version of `H^0 F•` (a presheaf on compacta of `X⁺`). -/
def reliefH0 (n : ℕ) (X N : Set M) : CompactModule R (OnePoint ↥X) :=
  homologyModuleK (reliefComplex R n X N) 0

end Relief

/-! ## The boundary morphism of (A.6.3) and the statements of Lemma A.6.4 -/

section StalkExactness

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] {F G H : OpenModule R X}

/-- `0 → F_x → G_x → H_x → 0` is exact: the first map is injective, the second is surjective
and the kernel of the second is the image of the first.  Stalks are the colimits
`openStalk`, with maps `aroundStalkMap`. -/
def StalkShortExact (u : F.Hom G) (v : G.Hom H) (x : X) : Prop :=
  Function.Injective (aroundStalkMap u {x}) ∧ Function.Surjective (aroundStalkMap v {x}) ∧
    ∀ s, aroundStalkMap v {x} s = 0 ↔ ∃ t, aroundStalkMap u {x} t = s

end StalkExactness

section BoundaryMorphism

variable (R : Type) [CommRing R] (n : ℕ) [NeZero n] (M : Type) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

/-- (A.6.7) with `X = M` and `N = ∂M`: the K-complex
`K ↦ [C_{n-1-•}(∂M, ∂M ∖ K) → C_{n-•}(M, M ∖ K)]` (mapping cone, convention A.0.2).  Its
`H^0` is the K-module of `o_M` (A.6.5 with `N = ∂M`). -/
def boundaryReliefComplex : KComplex R M :=
  objectwiseShift (kCone (subspacePairArrow R n (boundaryPoints n M))) (-1)

/-- The K-module `H^0 F•` computing `o_M`. -/
def orientationConeK : CompactModule R M :=
  homologyModuleK (boundaryReliefComplex R n M) 0

/-- The shifted complex `C_{n-1-•}(∂M, ∂M ∖ K)` onto which the cone projects (A.0.2, `[1]`
followed by the `[-1]` of the convention). -/
def boundaryTargetComplex : KComplex R M :=
  objectwiseShift (objectwiseShift (supportPairK R ((n : ℤ) - 1)
    (subspaceFamily (boundaryPoints n M))) 1) (-1)

/-- The K-module `H^0` of the target of the boundary map. -/
def boundaryTargetK : CompactModule R M :=
  homologyModuleK (boundaryTargetComplex R n M) 0

/-- The (A.6.3) boundary morphism on K-modules: `H^0` of the projection `cone(u) → F[1]` of
the cone of `C_{n-1-•}(∂M, ∂M ∖ K) → C_{n-•}(M, M ∖ K)`, i.e. the boundary map of the long exact
sequence of the pair `(M, ∂M)`. -/
def orientationBoundaryMap : (orientationConeK R n M).Hom (boundaryTargetK R n M) :=
  homologyModuleMap
    (objectwiseShiftArrow (coneProjK (subspacePairArrow R n (boundaryPoints n M))) (-1)) 0

/-- `i_* o_{∂M}` on compacta: `K ↦ H_{n-1}(∂M, ∂M ∖ (K ∩ ∂M))`. -/
def boundaryOrientationK : CompactModule R M :=
  directCompact (boundaryInclusion n M) (boundaryInclusion_properPreimage n M)
    (orientationK R (n - 1) ↥(boundaryPoints n M))

/-- A.6.5 with `N = ∂M`: the K-sheaf `H^0 F•` is the K-sheaf of `o_M = j_* o_{M ∖ ∂M}`. -/
def OrientationConeComparison : Prop :=
  Nonempty ((alphaToCompact (orientationM R n M)).diagram ≅ (orientationConeK R n M).diagram)

/-- The target `H^0` of the cone projection is the K-module of `i_* o_{∂M}`. -/
def BoundaryTargetComparison : Prop :=
  Nonempty ((boundaryTargetK R n M).diagram ≅ (boundaryOrientationK R n M).diagram)

/-- (A.6.3): there is a morphism `ψ : o_M → i_* o_{∂M}` of sheaves, given on K-modules by the
boundary map of the pair `(M, ∂M)` (compatibility with the identifications `φ`, `φ'`), such
that `0 → o_{M rel ∂M} → o_M → i_* o_{∂M} → 0` is exact on stalks at every point of `M`. -/
def OrientationBoundarySequence : Prop :=
  ∃ (ψ : (orientationM R n M).Hom (orientationBoundaryPushforward R n M))
    (φ : (alphaToCompact (orientationM R n M)).diagram ≅ (orientationConeK R n M).diagram)
    (φ' : (alphaToCompact (orientationBoundaryPushforward R n M)).diagram ≅
      (boundaryTargetK R n M).diagram),
    φ.hom ≫ orientationBoundaryMap R n M = alphaToCompactMap ψ ≫ φ'.hom ∧
    ∀ x : M, StalkShortExact (orientationRelBoundaryInclusion R n M) ψ x

/-- The orientation sheaf `o_M` is a locally constant sheaf of rank-`1` free modules on the
interior `M ∖ ∂M` (each point of `M ∖ ∂M` has a neighbourhood on which `o_{M ∖ ∂M}` is
isomorphic to the constant sheaf `R`); no global orientability is assumed. -/
def OrientationInteriorLocallyFree : Prop :=
  LocallyFiniteFree (orientationInterior R n M)

end BoundaryMorphism

section Relief

variable (R : Type) [CommRing R] (n : ℕ) [NeZero n] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] (X N : Set M)

/-- `f : X ↪ X⁺`. -/
def onePointInclusion (X : Type) [TopologicalSpace X] : C(X, OnePoint X) :=
  ⟨OnePoint.some, OnePoint.isOpenEmbedding_coe.continuous⟩

theorem onePointInclusion_isOpenEmbedding (X : Type) [TopologicalSpace X] :
    Topology.IsOpenEmbedding (onePointInclusion X) :=
  OnePoint.isOpenEmbedding_coe

/-- `i : X ↪ M`. -/
def subsetInclusion {M : Type} [TopologicalSpace M] (X : Set M) : C(↥X, M) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The sheaf `f_! i^* j_! j^* o_M` on `X⁺` of (A.6.5), with `j : M° ∪ N° ↪ M`,
`i : X ↪ M` and `f : X ↪ X⁺`. -/
def reliefSheaf : OpenModule R (OnePoint ↥X) :=
  extensionByZero (onePointInclusion ↥X) (onePointInclusion_isOpenEmbedding ↥X)
    (inverseOpen (subsetInclusion X)
      (extensionByZero (openInclusion (interiorUnionOpen n M N))
        (interiorUnionOpen_isOpenEmbedding n M N)
        (restrictOpen (orientationM R n M) (interiorUnionOpen n M N))))

/-- The sheaf `f_! i^* o_{M rel ∂M}` on `X⁺`, the right-hand side of (A.6.6). -/
def reliefRelSheaf : OpenModule R (OnePoint ↥X) :=
  extensionByZero (onePointInclusion ↥X) (onePointInclusion_isOpenEmbedding ↥X)
    (inverseOpen (subsetInclusion X) (orientationRelBoundary R n M))

/-- (A.6.7): the K-presheaf `F•` is a homotopy K-sheaf. -/
def ReliefHomotopyKSheaf : Prop := homK (reliefComplex R n X N)

/-- (A.6.7): the K-presheaf `F•` is pure. -/
def ReliefPure : Prop := pureK (reliefComplex R n X N)

/-- (A.6.8): the stalks of `F•` are concentrated in degree `0` where they are `R` at
`p ∈ M° ∪ N°` and vanish at other points of `X` and at the added point `∞`. -/
def ReliefStalks : Prop :=
  (∀ q : ℤ, Subsingleton ↥((pointValue (reliefComplex R n X N) OnePoint.infty).homology q)) ∧
  ∀ x : ↥X,
    (∀ q : ℤ, q ≠ 0 →
      Subsingleton ↥((pointValue (reliefComplex R n X N) (OnePoint.some x)).homology q)) ∧
    (x.1 ∈ interiorUnion n M N →
      Nonempty ((pointValue (reliefComplex R n X N) (OnePoint.some x)).homology 0 ≅
        ModuleCat.of R R)) ∧
    (x.1 ∉ interiorUnion n M N →
      Subsingleton ↥((pointValue (reliefComplex R n X N) (OnePoint.some x)).homology 0))

/-- (A.6.8), the lifting of the stalk computations to an isomorphism of sheaves
`f_! i^* j_! j^* o_M ≅ H^0 F•` (on the K-modules of `X⁺`). -/
def ReliefSheafComparison : Prop :=
  Nonempty ((alphaToCompact (reliefSheaf R n X N)).diagram ≅ (reliefH0 R n X N).diagram)

/-- Lemma A.6.4, the sheaf-theoretic part: for `X ⊆ M` closed and `N ⊆ ∂M` closed and
tamely embedded, `F•` is a pure homotopy K-sheaf with the stalks (A.6.8) and `H^0 F•` is the
sheaf `f_! i^* j_! j^* o_M`. -/
def ReliefDuality (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] :
    Prop :=
  ∀ X N : Set M, IsClosed X → IsTameBoundarySubmanifold n M N →
    ReliefHomotopyKSheaf R n X N ∧ ReliefPure R n X N ∧ ReliefStalks R n X N ∧
      ReliefSheafComparison R n X N

/-- (A.6.5), the identification of cohomology: the left-hand side
`H^i[C_{n-1-•}(N, N ∖ X) → C_{n-•}(M, M ∖ X)] = reliefGlobal` is identified with a family of
modules `Hc i`, to be instantiated by the compactly supported Čech cohomology
`Ȟ_c^i(X; i^* j_! j^* o_M)` (the Čech construction is not part of this card; see HA08). -/
def ReliefGlobalComparison (Hc : ℤ → ModuleCat.{0} R) : Prop :=
  ∀ i : ℤ, Nonempty (reliefGlobal R n X N i ≅ Hc i)

/-- (A.6.6), `N = ∅`: `H_{n-•}(M, M ∖ X) = Ȟ_c^•(X; i^* o_{M rel ∂M})`, as the statement that
the complex `F•` for `N = ∅` computes the relative chains in all degrees and the sheaf is
`f_! i^* o_{M rel ∂M}`. -/
def NoBoundaryRelief (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] :
    Prop :=
  ∀ X : Set M, IsClosed X →
    (∀ i : ℤ, Nonempty (reliefGlobal R n X ∅ i ≅
      ((regradeFunctor R (n : ℤ)).obj (singularPair R Xᶜ)).homology i)) ∧
    Nonempty ((alphaToCompact (reliefRelSheaf R n X)).diagram ≅ (reliefH0 R n X ∅).diagram)

end Relief

end ImplicitAtlas.Full.HA
end
