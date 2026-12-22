import ImplicitAtlas.Specs.Full.HA.LocalHomologyProduct

/-! Pardon, Remark 4.2.2 and Definition A.6.2.
Naturality of the signed local product when the first chart changes. -/
noncomputable section
open CategoryTheory HomologicalComplex AlgebraicTopology
open scoped TensorProduct
namespace ImplicitAtlas.Full.GA.Impl.BoundaryExact
open ImplicitAtlas.Full.HA
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R]
variable {U V N : Type} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace N]

private theorem mapGenerator (A : Set U) (C : Set V) (f : C(U,V))
    (hf : Set.MapsTo f A C) (p : ℕ) (σ : C(HA.stdSimplex p,U)) (a : R) :
    ((pairMap R A C f hf).f p).hom'
      (((singularPairProj R A).f p).hom' (Finsupp.single σ a)) =
    ((singularPairProj R C).f p).hom' (Finsupp.single (f.comp σ) a) := by
  have hs : (((singularFunctor R).map (X := TopCat.of U) (Y := TopCat.of V) f).f p).hom'
      (Finsupp.single σ a) = Finsupp.single (f.comp σ) a := by
    unfold singularFunctor
    try simp only [AlternatingFaceMapComplex.map_f]
    show Finsupp.lmapDomain R R _ (Finsupp.single σ a) = _
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl
  rw [← hs]
  exact congrArg (fun u : (singularFunctor R).obj (TopCat.of U) ⟶ singularPair R C =>
    (u.f p).hom' (Finsupp.single σ a)) (pairMap_proj R A C f hf)

private theorem relativeInduction (A : Set U) (p : ℕ)
    {P : (singularPair R A).X p → Prop}
    (x : (singularPair R A).X p) (hz : P 0)
    (ha : ∀ a b, P a → P b → P (a+b))
    (hs : ∀ (σ : C(HA.stdSimplex p,U)) (r : R),
      P (((singularPairProj R A).f p).hom' (Finsupp.single σ r))) : P x := by
  obtain ⟨w, rfl⟩ := singularPairProj_surjective R A p x
  refine Finsupp.induction_linear (p := fun c : singularChain R U p =>
    P (((singularPairProj R A).f p).hom' c)) w ?_ ?_ hs
  · dsimp only; rwa [map_zero]
  · intro a b h k
    rw [map_add]
    exact ha _ _ h k

private theorem mapShuffle (A : Set U) (B : Set N) (C : Set V) (f : C(U,V))
    (hf : Set.MapsTo f A C) (p q : ℕ)
    (a : (singularPair R A).X p) (b : (singularPair R B).X q) :
    ((pairMap R (relativeShuffleSet A B) (relativeShuffleSet C B)
      (f.prodMap (ContinuousMap.id N))
      (relativeShuffleSet_mapsTo f (ContinuousMap.id N) hf (fun _ h => h))).f (p+q)).hom'
        (relativeShuffle R A B p q a b) =
    relativeShuffle R C B p q (((pairMap R A C f hf).f p).hom' a) b := by
  induction a using relativeInduction R A p
  · simp
  · rename_i a a' h h'
    simp only [map_add, LinearMap.add_apply, h, h']
  · rename_i σ r
    induction b using relativeInduction R B q
    · simp
    · rename_i b b' h h'
      simp only [map_add, h, h']
    · rename_i τ s
      rw [mapGenerator, relativeShuffle_apply_single, relativeShuffle_apply_single, map_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [mapGenerator]
      rfl

private theorem mapClass {K L : ChainComplex (ModuleCat.{0} R) ℕ} (f : K ⟶ L)
    (p : ℕ) (a : K.cycles p) :
    (homologyMap f p).hom ((K.homologyπ p).hom a) =
      (L.homologyπ p).hom ((cyclesMap f p).hom a) :=
  CategoryTheory.congr_fun (homologyπ_naturality f p) a

private theorem mapCycle {K L : ChainComplex (ModuleCat.{0} R) ℕ} (f : K ⟶ L)
    (p : ℕ) (a : K.cycles p) :
    (L.iCycles p).hom ((cyclesMap f p).hom a) =
      (f.f p).hom' ((K.iCycles p).hom a) :=
  CategoryTheory.congr_fun (cyclesMap_i f p) a

private theorem mapShuffleCycle (l : RelativeShuffleLeibniz R)
    (A : Set U) (B : Set N) (C : Set V) (f : C(U,V))
    (hf : Set.MapsTo f A C) (p q : ℕ)
    (a : (singularPair R A).cycles p) (b : (singularPair R B).cycles q) :
    (cyclesMap (pairMap R (relativeShuffleSet A B) (relativeShuffleSet C B)
      (f.prodMap (ContinuousMap.id N))
      (relativeShuffleSet_mapsTo f (ContinuousMap.id N) hf (fun _ h => h))) (p+q)).hom
      (LocalProduct.shuffleCycle R A B p q l a b) =
    LocalProduct.shuffleCycle R C B p q l ((cyclesMap (pairMap R A C f hf) p).hom a) b := by
  apply (show Function.Injective ((singularPair R (relativeShuffleSet C B)).iCycles (p+q)).hom from
    (ModuleCat.mono_iff_injective _).mp inferInstance)
  rw [mapCycle, LocalProduct.shuffleCycle_rep, LocalProduct.shuffleCycle_rep, mapCycle]
  exact mapShuffle R A B C f hf p q _ _

/-- Identify the two descriptions of the punctured product by equality of subsets. -/
private theorem mapCast {A A' : Set U} {C C' : Set V} (hA : A = A') (hC : C = C')
    (f : C(U,V)) (hf : Set.MapsTo f A C) (hf' : Set.MapsTo f A' C') (p : ℕ)
    (a : (singularPair R A).homology p) :
    (homologyMap (pairMap R A' C' f hf') p).hom
      (relCast R (congrArg (fun S => (singularPair R S).homology p) hA) a) =
    relCast R (congrArg (fun S => (singularPair R S).homology p) hC)
      ((homologyMap (pairMap R A C f hf) p).hom a) := by
  subst A' C'
  rfl

/-- A change of the first chart commutes with the local product, in the given order. -/
theorem crossLeftHomeomorph (R : Type) [CommRing R] (l : HA.RelativeShuffleLeibniz R)
    {U U' N : Type} [TopologicalSpace U] [TopologicalSpace U'] [TopologicalSpace N]
    (e : U ≃ₜ U') (y : U) (z : N) (m n : ℕ)
    (a : HA.pointH R y m) (b : HA.pointH R z n) :
    HA.pointHomeomorph R (e.prodCongr (Homeomorph.refl N)) (y,z) (m+n)
      (HA.pointCross R l y z m n (a ⊗ₜ[R] b)) =
    HA.pointCross R l (e y) z m n (HA.pointHomeomorph R e y m a ⊗ₜ[R] b) :=
by
  let f : C(U,U') := ⟨e, e.continuous⟩
  have hf : Set.MapsTo f {y}ᶜ {e y}ᶜ := fun _ h he => h (e.injective he)
  let g := f.prodMap (ContinuousMap.id N)
  have hg := relativeShuffleSet_mapsTo f (ContinuousMap.id N) hf
    (show Set.MapsTo (ContinuousMap.id N) {z}ᶜ {z}ᶜ from fun _ h => h)
  have hg' : Set.MapsTo g {(y,z)}ᶜ {(e y,z)}ᶜ := by
    rw [← pointShuffleSet, ← pointShuffleSet]
    exact hg
  obtain ⟨u,rfl⟩ := LocalProduct.class_surjective (singularPair R {y}ᶜ) m a
  obtain ⟨v,rfl⟩ := LocalProduct.class_surjective (singularPair R {z}ᶜ) n b
  change (homologyMap (pairMap R _ _ g hg') (m+n)).hom _ =
    pointCross R l (e y) z m n
      ((homologyMap (pairMap R _ _ f hf) m).hom (((singularPair R {y}ᶜ).homologyπ m).hom u) ⊗ₜ[R]
        ((singularPair R {z}ᶜ).homologyπ n).hom v)
  rw [mapClass, pointCross_rep, pointCross_rep,
    mapCast R (pointShuffleSet y z) (pointShuffleSet (e y) z) g hg hg',
    mapClass, mapShuffleCycle]

end ImplicitAtlas.Full.GA.Impl.BoundaryExact
end
