import ImplicitAtlas.Specs.Full.HA.LocalHomologyProduct
import ImplicitAtlas.Impl.Full.HA.GenericShuffle.Main
import ImplicitAtlas.Impl.Full.HA.PointHomology.Main
import ImplicitAtlas.Impl.Full.HA.LocalExcision.Basic
import ImplicitAtlas.Impl.Full.VA.ShufflePairNaturality

/-! Pardon, Remarks 4.2.2 and Definition A.6.2: the point cross product is bijective at
points with Euclidean charts. Excision and the charts reduce to the origins of
`ℝ^p` and `ℝ^q`; there the product of two affine generators is, up to sign, the single
shuffle simplex through the origin, which again generates. -/

noncomputable section
open CategoryTheory HomologicalComplex
open scoped TensorProduct

namespace ImplicitAtlas.Full.HA.Impl.LocalCross

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

variable (R : Type) [CommRing R]

/-- A map injective at the marked point is a map of punctured pairs. -/
theorem mapsTo_punctured {U Z : Type} (g : U → Z) (hg : Function.Injective g) (u : U) (z : Z)
    (hz : g u = z) : Set.MapsTo g {u}ᶜ {z}ᶜ :=
  fun _ hw he => hw (hg (he.trans hz.symm))

/-- Maps of punctured pairs compose on point homology. -/
theorem pointMap_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (x : X) (y : Y) (z : Z) (n : ℕ) (f : C(X,Y)) (g : C(Y,Z))
    (hf : Set.MapsTo f {x}ᶜ {y}ᶜ) (hg : Set.MapsTo g {y}ᶜ {z}ᶜ) (a : pointH R x n) :
    pointMap R x z n (g.comp f) (hg.comp hf) a =
      pointMap R y z n g hg (pointMap R x y n f hf a) := by
  have h := congrArg (fun m => HomologicalComplex.homologyMap m n)
    (pairMap_comp R {x}ᶜ {y}ᶜ {z}ᶜ f g hf hg)
  simp only [HomologicalComplex.homologyMap_comp] at h
  exact (congrArg (fun m => m.hom a) h).symm

/-- An open embedding induces an isomorphism on point homology. -/
theorem pointMap_bijective {U Z : Type} [TopologicalSpace U] [TopologicalSpace Z] [T2Space Z]
    (g : C(U,Z)) (hg : Topology.IsOpenEmbedding g) (u : U) (z : Z) (hz : g u = z) (n : ℕ)
    (hm : Set.MapsTo g {u}ᶜ {z}ᶜ) : Function.Bijective (pointMap R u z n g hm) := by
  subst hz
  let W : Set Z := Set.range g
  have hW : IsOpen W := hg.isOpen_range
  let e : U ≃ₜ W := Homeomorph.ofIsEmbedding g hg.isEmbedding
  have hu : g u ∈ W := ⟨u, rfl⟩
  let k : C(U,W) := ⟨e, e.continuous⟩
  let i : C(W,Z) := ⟨Subtype.val, continuous_subtype_val⟩
  have hk : Set.MapsTo k {u}ᶜ {(⟨g u, hu⟩ : W)}ᶜ :=
    fun _ hw he => hw (hg.injective (congrArg Subtype.val he))
  have hi : Set.MapsTo i {(⟨g u, hu⟩ : W)}ᶜ {g u}ᶜ := fun _ hw he => hw (Subtype.ext he)
  have key : ∀ a, pointMap R u (g u) n g hm a =
      pointInclusion R W (g u) hu n (pointHomeomorph R e u n a) := fun a =>
    pointMap_comp R u (⟨g u, hu⟩ : W) (g u) n k i hk hi a
  have hfun : ⇑(pointMap R u (g u) n g hm) =
      fun a => pointInclusion R W (g u) hu n (pointHomeomorph R e u n a) := funext key
  rw [hfun]
  exact (LocalExcision.pointExcision R Z W hW (g u) hu n).comp
    (pointHomeomorph R e u n).bijective

/-- Point maps commute with the identification of equal subspaces. -/
theorem homologyMap_cast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A A' : Set X} {B B' : Set Y} (hA : A = A') (hB : B = B') (f : C(X,Y))
    (h : Set.MapsTo f A B) (h' : Set.MapsTo f A' B') (n : ℕ) (w : (singularPair R A).homology n) :
    (HomologicalComplex.homologyMap (pairMap R A' B' f h') n).hom
        (relCast R (congrArg (fun S => (singularPair R S).homology n) hA) w) =
      relCast R (congrArg (fun S => (singularPair R S).homology n) hB)
        ((HomologicalComplex.homologyMap (pairMap R A B f h) n).hom w) := by
  subst hA hB
  rfl

/-- Naturality of the point cross product. -/
theorem pointCross_natural (h : RelativeShuffleLeibniz R) {X Y X' Y' : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    (x : X) (y : Y) (x' : X') (y' : Y') (f : C(X,X')) (g : C(Y,Y'))
    (hf : Set.MapsTo f {x}ᶜ {x'}ᶜ) (hg : Set.MapsTo g {y}ᶜ {y'}ᶜ)
    (hfg : Set.MapsTo (ContinuousMap.prodMap f g) {(x,y)}ᶜ {(x',y')}ᶜ)
    (p q : ℕ) (a : pointH R x p) (b : pointH R y q) :
    pointMap R (x,y) (x',y') (p+q) (ContinuousMap.prodMap f g) hfg
        (pointCross R h x y p q (a ⊗ₜ[R] b)) =
      pointCross R h x' y' p q (pointMap R x x' p f hf a ⊗ₜ[R] pointMap R y y' q g hg b) := by
  obtain ⟨a0, rfl⟩ := LocalProduct.class_surjective (singularPair R ({x}ᶜ : Set X)) p a
  obtain ⟨b0, rfl⟩ := LocalProduct.class_surjective (singularPair R ({y}ᶜ : Set Y)) q b
  let φ := pairMap R ({x}ᶜ : Set X) ({x'}ᶜ : Set X') f hf
  let ψ := pairMap R ({y}ᶜ : Set Y) ({y'}ᶜ : Set Y') g hg
  let Φ := pairMap R (relativeShuffleSet ({x}ᶜ : Set X) ({y}ᶜ : Set Y))
    (relativeShuffleSet ({x'}ᶜ : Set X') ({y'}ᶜ : Set Y')) (ContinuousMap.prodMap f g)
    (relativeShuffleSet_mapsTo f g hf hg)
  let a1 := (HomologicalComplex.cyclesMap φ p).hom a0
  let b1 := (HomologicalComplex.cyclesMap ψ q).hom b0
  have ha : pointMap R x x' p f hf (((singularPair R ({x}ᶜ : Set X)).homologyπ p).hom a0) =
      ((singularPair R ({x'}ᶜ : Set X')).homologyπ p).hom a1 :=
    congrArg (fun m => m.hom a0) (HomologicalComplex.homologyπ_naturality φ p)
  have hb : pointMap R y y' q g hg (((singularPair R ({y}ᶜ : Set Y)).homologyπ q).hom b0) =
      ((singularPair R ({y'}ᶜ : Set Y')).homologyπ q).hom b1 :=
    congrArg (fun m => m.hom b0) (HomologicalComplex.homologyπ_naturality ψ q)
  have ia : ((singularPair R ({x'}ᶜ : Set X')).iCycles p).hom a1 =
      (φ.f p).hom' (((singularPair R ({x}ᶜ : Set X)).iCycles p).hom a0) :=
    congrArg (fun m => m.hom a0) (HomologicalComplex.cyclesMap_i φ p)
  have ib : ((singularPair R ({y'}ᶜ : Set Y')).iCycles q).hom b1 =
      (ψ.f q).hom' (((singularPair R ({y}ᶜ : Set Y)).iCycles q).hom b0) :=
    congrArg (fun m => m.hom b0) (HomologicalComplex.cyclesMap_i ψ q)
  have hs : (HomologicalComplex.cyclesMap Φ (p+q)).hom
      (LocalProduct.shuffleCycle R {x}ᶜ {y}ᶜ p q h a0 b0) =
      LocalProduct.shuffleCycle R {x'}ᶜ {y'}ᶜ p q h a1 b1 := by
    apply (ModuleCat.mono_iff_injective
      ((singularPair R (relativeShuffleSet ({x'}ᶜ : Set X') ({y'}ᶜ : Set Y'))).iCycles
        (p+q))).mp inferInstance
    have h1 : ((singularPair R (relativeShuffleSet ({x'}ᶜ : Set X')
          ({y'}ᶜ : Set Y'))).iCycles (p+q)).hom
          ((HomologicalComplex.cyclesMap Φ (p+q)).hom
            (LocalProduct.shuffleCycle R {x}ᶜ {y}ᶜ p q h a0 b0)) =
        (Φ.f (p+q)).hom' (((singularPair R (relativeShuffleSet ({x}ᶜ : Set X)
          ({y}ᶜ : Set Y))).iCycles (p+q)).hom
            (LocalProduct.shuffleCycle R {x}ᶜ {y}ᶜ p q h a0 b0)) :=
      congrArg (fun m => m.hom (LocalProduct.shuffleCycle R {x}ᶜ {y}ᶜ p q h a0 b0))
        (HomologicalComplex.cyclesMap_i Φ (p+q))
    refine h1.trans ?_
    rw [LocalProduct.shuffleCycle_rep]
    refine (ImplicitAtlas.Full.VA.adjoin_pairMap_shuffle R {x}ᶜ {y}ᶜ {x'}ᶜ {y'}ᶜ f g hf hg
      p q _ _).trans ?_
    refine Eq.trans ?_ (LocalProduct.shuffleCycle_rep R {x'}ᶜ {y'}ᶜ p q h a1 b1).symm
    rw [ia, ib]
  have hc : (HomologicalComplex.homologyMap Φ (p+q)).hom
      (((singularPair R (relativeShuffleSet ({x}ᶜ : Set X) ({y}ᶜ : Set Y))).homologyπ (p+q)).hom
        (LocalProduct.shuffleCycle R {x}ᶜ {y}ᶜ p q h a0 b0)) =
      ((singularPair R (relativeShuffleSet ({x'}ᶜ : Set X') ({y'}ᶜ : Set Y'))).homologyπ
        (p+q)).hom (LocalProduct.shuffleCycle R {x'}ᶜ {y'}ᶜ p q h a1 b1) := by
    rw [← hs]
    exact congrArg (fun m => m.hom (LocalProduct.shuffleCycle R {x}ᶜ {y}ᶜ p q h a0 b0))
      (HomologicalComplex.homologyπ_naturality Φ (p+q))
  rw [ha, hb, pointCross_rep, pointCross_rep]
  refine (homologyMap_cast R (pointShuffleSet x y) (pointShuffleSet x' y')
    (ContinuousMap.prodMap f g) (relativeShuffleSet_mapsTo f g hf hg) hfg (p+q) _).trans ?_
  exact congrArg _ hc

/-- A signed representative identifies a class after changing the subspace description. -/
theorem cast_class {Z : Type} [TopologicalSpace Z] {S T : Set Z} (hST : S = T) (n : ℕ)
    (z : (singularPair R S).cycles n) (z₀ : (singularPair R T).cycles n) (ε : R)
    (s : singularChain R Z n)
    (hz : ((singularPair R S).iCycles n).hom z = ε • ((singularPairProj R S).f n).hom' s)
    (hz₀ : ((singularPair R T).iCycles n).hom z₀ = ((singularPairProj R T).f n).hom' s) :
    relCast R (congrArg (fun S => (singularPair R S).homology n) hST)
        (((singularPair R S).homologyπ n).hom z) =
      ε • ((singularPair R T).homologyπ n).hom z₀ := by
  subst hST
  have h : z = ε • z₀ := by
    apply (ModuleCat.mono_iff_injective ((singularPair R S).iCycles n)).mp inferInstance
    rw [map_smul, hz₀]
    exact hz
  rw [h, map_smul]
  rfl

/-- The model case: the two origins. -/
theorem pointCross_origin (h : RelativeShuffleLeibniz R) (p q : ℕ) :
    Function.Bijective (pointCross R h (0 : EuclideanSpace ℝ (Fin p))
      (0 : EuclideanSpace ℝ (Fin q)) p q) := by
  obtain ⟨v, w, σ, τ, a, b, π, c, hv, hw, hσ, hτ, ha, hσa, hb, hτb, hc, hc0, hvw, haff, hsh⟩ :=
    genericShuffleSimplex R (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q)) p q
      finrank_euclideanSpace_fin finrank_euclideanSpace_fin
  obtain ⟨z1, hz1, hb1⟩ := affineSimplex_generates R (EuclideanSpace ℝ (Fin p)) p
    finrank_euclideanSpace_fin v hv σ hσ a ha hσa
  obtain ⟨z2, hz2, hb2⟩ := affineSimplex_generates R (EuclideanSpace ℝ (Fin q)) q
    finrank_euclideanSpace_fin w hw τ hτ b hb hτb
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) = p + q := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  obtain ⟨z0, hz0, hb0⟩ := affineSimplex_generates R
    (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) (p+q) hn
    (fun k => (v (π.pos k).1, w (π.pos k).2)) hvw (shuffleSimplex π σ τ) haff c hc hc0
  let z1h := ((singularPair R ({0}ᶜ : Set (EuclideanSpace ℝ (Fin p)))).homologyπ p).hom z1
  let z2h := ((singularPair R ({0}ᶜ : Set (EuclideanSpace ℝ (Fin q)))).homologyπ q).hom z2
  have e1 : ((singularPair R ({0}ᶜ : Set (EuclideanSpace ℝ (Fin p)))).iCycles p).hom z1 =
      ((singularPairProj R ({0}ᶜ : Set (EuclideanSpace ℝ (Fin p)))).f p).hom'
        (Finsupp.single σ (1 : R)) := hz1
  have e2 : ((singularPair R ({0}ᶜ : Set (EuclideanSpace ℝ (Fin q)))).iCycles q).hom z2 =
      ((singularPairProj R ({0}ᶜ : Set (EuclideanSpace ℝ (Fin q)))).f q).hom'
        (Finsupp.single τ (1 : R)) := hz2
  have hcyc : ((singularPair R (relativeShuffleSet ({0}ᶜ : Set (EuclideanSpace ℝ (Fin p)))
        ({0}ᶜ : Set (EuclideanSpace ℝ (Fin q))))).iCycles (p+q)).hom
        (LocalProduct.shuffleCycle R {0}ᶜ {0}ᶜ p q h z1 z2) =
      (-1 : R) ^ (p*q + π.invCount) •
        ((singularPairProj R (relativeShuffleSet ({0}ᶜ : Set (EuclideanSpace ℝ (Fin p)))
          ({0}ᶜ : Set (EuclideanSpace ℝ (Fin q))))).f (p+q)).hom'
          (Finsupp.single (shuffleSimplex π σ τ) (1 : R)) := by
    rw [LocalProduct.shuffleCycle_rep, e1, e2]
    exact hsh
  have hcross : pointCross R h (0 : EuclideanSpace ℝ (Fin p)) (0 : EuclideanSpace ℝ (Fin q)) p q
        (z1h ⊗ₜ[R] z2h) =
      (-1 : R) ^ (p*q + π.invCount) •
        ((singularPair R ({((0 : EuclideanSpace ℝ (Fin p)), (0 : EuclideanSpace ℝ (Fin q)))}ᶜ :
          Set (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)))).homologyπ (p+q)).hom z0 := by
    refine (pointCross_rep R h 0 0 p q z1 z2).trans ?_
    exact cast_class R (pointShuffleSet (0 : EuclideanSpace ℝ (Fin p))
      (0 : EuclideanSpace ℝ (Fin q))) (p+q) _ z0 _
      (Finsupp.single (shuffleSimplex π σ τ) (1 : R)) hcyc hz0
  have hsurj : ∀ t : pointH R (0 : EuclideanSpace ℝ (Fin p)) p ⊗[R]
      pointH R (0 : EuclideanSpace ℝ (Fin q)) q, ∃ r : R, r • (z1h ⊗ₜ[R] z2h) = t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, zero_smul _ _⟩
    | tmul s t =>
      obtain ⟨r, hr⟩ := hb1.2 s
      obtain ⟨r', hr'⟩ := hb2.2 t
      have hs : r • z1h = s := hr
      have ht : r' • z2h = t := hr'
      refine ⟨r * r', ?_⟩
      rw [← hs, ← ht, TensorProduct.smul_tmul_smul]
    | add s t hs ht =>
      obtain ⟨r, hr⟩ := hs
      obtain ⟨r', hr'⟩ := ht
      exact ⟨r + r', by rw [add_smul, hr, hr']⟩
  have hcomp : Function.Bijective (fun r : R =>
      pointCross R h (0 : EuclideanSpace ℝ (Fin p)) (0 : EuclideanSpace ℝ (Fin q)) p q
        (r • (z1h ⊗ₜ[R] z2h))) := by
    obtain ⟨u, hu⟩ : IsUnit ((-1 : R) ^ (p*q + π.invCount)) := (isUnit_one.neg).pow _
    have he : (fun r : R =>
          pointCross R h (0 : EuclideanSpace ℝ (Fin p)) (0 : EuclideanSpace ℝ (Fin q)) p q
            (r • (z1h ⊗ₜ[R] z2h))) =
        (fun r : R => r • ((singularPair R
          ({(0 : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))}ᶜ :
            Set (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)))).homologyπ (p+q)).hom z0) ∘
          (Units.mulRight u) := by
      funext r
      rw [map_smul, hcross, ← hu, smul_smul]
      rfl
    rw [he]
    exact Function.Bijective.comp hb0 (Units.mulRight u).bijective
  constructor
  · intro s t hst
    obtain ⟨r, rfl⟩ := hsurj s
    obtain ⟨r', rfl⟩ := hsurj t
    exact congrArg (fun r : R => r • (z1h ⊗ₜ[R] z2h)) (hcomp.1 hst)
  · intro y
    obtain ⟨r, hr⟩ := hcomp.2 y
    exact ⟨_, hr⟩

/-- Bijectivity transfers along a commutative square with bijective sides. -/
theorem bijective_square {A B C D : Type*} {f : A → B} {g : C → D} {α : A → C} {β : B → D}
    (hsq : ∀ a, β (f a) = g (α a)) (hα : Function.Bijective α) (hβ : Function.Bijective β) :
    Function.Bijective f ↔ Function.Bijective g := by
  have e : β ∘ f = g ∘ α := funext hsq
  constructor
  · intro hf
    have : Function.Bijective (g ∘ α) := e ▸ hβ.comp hf
    exact (Function.Bijective.of_comp_iff g hα).mp this
  · intro hg
    have : Function.Bijective (β ∘ f) := e.symm ▸ hg.comp hα
    exact (Function.Bijective.of_comp_iff' hβ f).mp this

/-- Naturality on all tensors, with bijective maps, transports bijectivity. -/
theorem pointCross_bijective_iff (h : RelativeShuffleLeibniz R) {X Y X' Y' : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    [T2Space X'] [T2Space Y'] (x : X) (y : Y) (x' : X') (y' : Y') (f : C(X,X')) (g : C(Y,Y'))
    (hf : Topology.IsOpenEmbedding f) (hg : Topology.IsOpenEmbedding g)
    (hx : f x = x') (hy : g y = y') (p q : ℕ) :
    Function.Bijective (pointCross R h x y p q) ↔
      Function.Bijective (pointCross R h x' y' p q) := by
  have mf := mapsTo_punctured f hf.injective x x' hx
  have mg := mapsTo_punctured g hg.injective y y' hy
  have hxy : ContinuousMap.prodMap f g (x,y) = (x',y') := Prod.ext hx hy
  have hfg : Topology.IsOpenEmbedding (ContinuousMap.prodMap f g) := hf.prodMap hg
  have mfg := mapsTo_punctured (ContinuousMap.prodMap f g) hfg.injective (x,y) (x',y') hxy
  have bf := pointMap_bijective R f hf x x' hx p mf
  have bg := pointMap_bijective R g hg y y' hy q mg
  have bfg := pointMap_bijective R (ContinuousMap.prodMap f g) hfg (x,y) (x',y') hxy (p+q) mfg
  have bT : Function.Bijective
      (TensorProduct.map (pointMap R x x' p f mf) (pointMap R y y' q g mg)) :=
    (TensorProduct.congr (LinearEquiv.ofBijective _ bf)
      (LinearEquiv.ofBijective _ bg)).bijective
  refine bijective_square (fun t => ?_) bT bfg
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b =>
    rw [TensorProduct.map_tmul]
    exact pointCross_natural R h x y x' y' f g mf mg mfg p q a b
  | add a b ha hb => simp only [map_add, ha, hb]

/-- **The point cross product is bijective at points with Euclidean charts.** -/
theorem pointCrossLocalIso : HA.PointCrossLocalIso R := by
  intro h X Y _ _ _ _ x y p q e f hx hy
  let x0 : e.source := ⟨x, hx⟩
  let y0 : f.source := ⟨y, hy⟩
  let iX : C(e.source, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let iY : C(f.source, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  have hiX : Topology.IsOpenEmbedding iX := e.open_source.isOpenEmbedding_subtypeVal
  have hiY : Topology.IsOpenEmbedding iY := f.open_source.isOpenEmbedding_subtypeVal
  have hjX0 : Topology.IsOpenEmbedding (fun u : e.source => e u.1 + -(e x)) :=
    (Homeomorph.addRight (-(e x))).isOpenEmbedding.comp e.isOpenEmbedding_restrict
  have hjY0 : Topology.IsOpenEmbedding (fun u : f.source => f u.1 + -(f y)) :=
    (Homeomorph.addRight (-(f y))).isOpenEmbedding.comp f.isOpenEmbedding_restrict
  let jX : C(e.source, EuclideanSpace ℝ (Fin p)) := ⟨_, hjX0.continuous⟩
  let jY : C(f.source, EuclideanSpace ℝ (Fin q)) := ⟨_, hjY0.continuous⟩
  have h1 := pointCross_bijective_iff R h x0 y0 x y iX iY hiX hiY rfl rfl p q
  have h2 := pointCross_bijective_iff R h x0 y0 (0 : EuclideanSpace ℝ (Fin p))
    (0 : EuclideanSpace ℝ (Fin q)) jX jY hjX0 hjY0 (add_neg_cancel _) (add_neg_cancel _) p q
  exact h1.mp (h2.mpr (pointCross_origin R h p q))

end ImplicitAtlas.Full.HA.Impl.LocalCross

end
