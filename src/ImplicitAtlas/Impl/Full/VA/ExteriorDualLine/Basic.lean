import ImplicitAtlas.Impl.Full.HA.PointHomology.Main
import ImplicitAtlas.Impl.Full.HA.GenericShuffle.Main
import ImplicitAtlas.Impl.Full.VA.ShuffleAlternatingFaces
import ImplicitAtlas.Specs.Full.HA.LocalHomologyProduct

/-!
Pardon, arXiv:1309.2370v6, Definition 4.1.1, (4.2.13) and Definition A.6.2.

The signed lattice-path product of chains of two real vector spaces relative to the
complements of their origins.  It descends to homology by the Leibniz rule of the
corrected product.  In the top degrees it carries generators to a generator, which
gives the product of the dual lines.
-/

open CategoryTheory HomologicalComplex
noncomputable section
namespace ImplicitAtlas.Full.VA.ExteriorDual
open ImplicitAtlas.Full.HA

set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R]

section Generator
variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V]

/-- A map of pairs sends the class of a singular simplex to the composite simplex. -/
theorem map_generator (A : Set U) (C : Set V) (f : C(U,V))
    (hf : Set.MapsTo f A C) (p : ℕ) (σ : C(HA.stdSimplex p,U)) (a : R) :
    ((pairMap R A C f hf).f p).hom'
      (((singularPairProj R A).f p).hom' (Finsupp.single σ a)) =
    ((singularPairProj R C).f p).hom' (Finsupp.single (f.comp σ) a) := by
  have hs : (((singularFunctor R).map (X := TopCat.of U) (Y := TopCat.of V) f).f p).hom'
      (Finsupp.single σ a) = Finsupp.single (f.comp σ) a := by
    unfold singularFunctor
    try simp only [AlgebraicTopology.AlternatingFaceMapComplex.map_f]
    show Finsupp.lmapDomain R R _ (Finsupp.single σ a) = _
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl
  rw [← hs]
  exact congrArg (fun u : (singularFunctor R).obj (TopCat.of U) ⟶ singularPair R C =>
    (u.f p).hom' (Finsupp.single σ a)) (pairMap_proj R A C f hf)

/-- Induction over relative chains through the classes of singular simplices. -/
theorem chain_induction (A : Set U) (p : ℕ)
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

/-- A chain map sends boundaries to boundaries. -/
theorem boundary_map {K L : ChainComplex (ModuleCat.{0} R) ℕ} (f : K ⟶ L) (n : ℕ)
    (z : K.X n) (hz : LocalProduct.Boundary K n z) :
    LocalProduct.Boundary L n ((f.f n).hom' z) := by
  obtain ⟨i, w, hw⟩ := hz
  refine ⟨i, (f.f i).hom' w, ?_⟩
  rw [← hw]
  exact CategoryTheory.congr_fun (f.comm i n) w

end Generator

section Shuffle
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X) (B : Set Y)

/-- The lattice-path product with the sign `(-1)^(pq)` of the left-factor-first convention. -/
def sh (p q : ℕ) :
    (singularPair R A).X p →ₗ[R] (singularPair R B).X q →ₗ[R]
      (singularPair R (relativeShuffleSet A B)).X (p+q) :=
  (-1 : R)^(p*q) • relativeShuffle R A B p q

theorem sh_closed (p q : ℕ) (x : (singularPair R A).cycles p) (y : (singularPair R B).cycles q) :
    ((singularPair R (relativeShuffleSet A B)).d (p+q) ((ComplexShape.down ℕ).next (p+q))).hom'
      (sh R A B p q (((singularPair R A).iCycles p).hom x)
        (((singularPair R B).iCycles q).hom y)) = 0 := by
  have hν (n : ℕ) : (ComplexShape.down ℕ).next (n+1) = n :=
    (ComplexShape.down ℕ).next_eq' (ComplexShape.down_mk _ _ rfl)
  have hν' (i j : ℕ) : (ComplexShape.down ℕ).next (i+(j+1)) = i+j := hν (i+j)
  obtain ⟨h1, h2, h3⟩ := adjoin_shuffle_boundary R A B
  rcases p with _|p <;> rcases q with _|q
  · rw [(singularPair R (relativeShuffleSet A B)).shape _ _
      (by rw [ComplexShape.down_Rel]; omega)]
    rfl
  · rw [hν' 0 q]
    refine (h2 q _ _).trans ?_
    rw [LocalProduct.cycle_d]
    exact map_zero _
  · rw [hν p]
    refine (h3 p _ _).trans ?_
    rw [LocalProduct.cycle_d]
    simp only [map_zero, LinearMap.zero_apply]
  · rw [hν' (p+1) q]
    refine (h1 p q _ _).trans ?_
    rw [LocalProduct.cycle_d, LocalProduct.cycle_d]
    simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero]

theorem sh_boundary_left (p q : ℕ) (x : (singularPair R A).cycles p)
    (y : (singularPair R B).cycles q) (hx : ((singularPair R A).homologyπ p).hom x = 0) :
    LocalProduct.Boundary (singularPair R (relativeShuffleSet A B)) (p+q)
      (sh R A B p q (((singularPair R A).iCycles p).hom x)
        (((singularPair R B).iCycles q).hom y)) := by
  obtain ⟨w, hw⟩ := LocalProduct.class_zero_rep (singularPair R A) p x hx
  rw [← hw]
  obtain ⟨h1, _, h3⟩ := adjoin_shuffle_boundary R A B
  cases q with
  | zero =>
    exact LocalProduct.boundary_cast _ (Nat.add_zero p) _
      ⟨p+1+0, sh R A B (p+1) 0 w (((singularPair R B).iCycles 0).hom y), h3 p w _⟩
  | succ q =>
    refine LocalProduct.boundary_cast _
      ((Nat.add_assoc p q 1).symm.trans (Nat.add_right_comm p 1 q).symm) _
      ⟨p+1+(q+1), sh R A B (p+1) (q+1) w (((singularPair R B).iCycles (q+1)).hom y), ?_⟩
    refine (h1 p q w _).trans ?_
    rw [LocalProduct.cycle_d, map_zero, smul_zero, add_zero]
    rfl

theorem sh_boundary_right (p q : ℕ) (x : (singularPair R A).cycles p)
    (y : (singularPair R B).cycles q) (hy : ((singularPair R B).homologyπ q).hom y = 0) :
    LocalProduct.Boundary (singularPair R (relativeShuffleSet A B)) (p+q)
      (sh R A B p q (((singularPair R A).iCycles p).hom x)
        (((singularPair R B).iCycles q).hom y)) := by
  obtain ⟨w, hw⟩ := LocalProduct.class_zero_rep (singularPair R B) q y hy
  rw [← hw]
  obtain ⟨h1, h2, _⟩ := adjoin_shuffle_boundary R A B
  cases p with
  | zero =>
    exact ⟨0+(q+1), sh R A B 0 (q+1) (((singularPair R A).iCycles 0).hom x) w, h2 q _ w⟩
  | succ p =>
    refine ⟨p+1+(q+1), (-1 : R)^(p+1) •
      sh R A B (p+1) (q+1) (((singularPair R A).iCycles (p+1)).hom x) w, ?_⟩
    have hh := h1 p q (((singularPair R A).iCycles (p+1)).hom x) w
    rw [LocalProduct.cycle_d, map_zero, LinearMap.zero_apply, map_zero, zero_add] at hh
    rw [map_smul]
    refine (congrArg (fun z => (-1 : R)^(p+1) • z) hh).trans ?_
    simp only [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
    rfl

end Shuffle

section Product
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  (Φ : (E × F) ≃L[ℝ] G)

/-- The identification of the product with the total space as a continuous map. -/
def prodMapC : C(E × F, G) := ⟨Φ, Φ.continuous⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
theorem prod_mapsTo : Set.MapsTo (prodMapC Φ)
    (relativeShuffleSet ({0}ᶜ : Set E) ({0}ᶜ : Set F)) ({0}ᶜ : Set G) := by
  intro z hz h0
  have h' : Φ z = Φ 0 := by
    rw [map_zero]
    exact h0
  have h'' : z = 0 := Φ.injective h'
  subst h''
  rcases hz with h | h
  · exact h.1 rfl
  · exact h.2 rfl

variable (p q n : ℕ) (h : p + q = n)

/-- The product of chains, pushed to the total space and put in degree `n`. -/
def prodChain :
    (singularPair R ({0}ᶜ : Set E)).X p →ₗ[R] (singularPair R ({0}ᶜ : Set F)).X q →ₗ[R]
      (singularPair R ({0}ᶜ : Set G)).X n :=
  (sh R ({0}ᶜ : Set E) ({0}ᶜ : Set F) p q).compr₂
    (relCast R (congrArg (singularPair R ({0}ᶜ : Set G)).X h) ∘ₗ
      ((pairMap R _ _ (prodMapC Φ) (prod_mapsTo Φ)).f (p+q)).hom')

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
theorem prodChain_closed (x : (singularPair R ({0}ᶜ : Set E)).cycles p)
    (y : (singularPair R ({0}ᶜ : Set F)).cycles q) :
    ((singularPair R ({0}ᶜ : Set G)).d n ((ComplexShape.down ℕ).next n)).hom
      (prodChain R Φ p q n h (((singularPair R {0}ᶜ).iCycles p).hom x)
        (((singularPair R {0}ᶜ).iCycles q).hom y)) = 0 := by
  subst h
  have c := (pairMap R _ _ (prodMapC Φ) (prod_mapsTo Φ)).comm (p+q)
    ((ComplexShape.down ℕ).next (p+q))
  refine (CategoryTheory.congr_fun c _).trans ?_
  change ((pairMap R _ _ (prodMapC Φ) (prod_mapsTo Φ)).f _).hom'
    (((singularPair R (relativeShuffleSet ({0}ᶜ : Set E) ({0}ᶜ : Set F))).d (p+q) _).hom'
      (sh R ({0}ᶜ : Set E) ({0}ᶜ : Set F) p q (((singularPair R {0}ᶜ).iCycles p).hom x)
        (((singularPair R {0}ᶜ).iCycles q).hom y))) = 0
  rw [sh_closed]
  exact map_zero _

/-- The product of two cycles. -/
def prodCycle :
    (singularPair R ({0}ᶜ : Set E)).cycles p →ₗ[R]
      (singularPair R ({0}ᶜ : Set F)).cycles q →ₗ[R] (singularPair R ({0}ᶜ : Set G)).cycles n :=
  LocalProduct.lift₂ (singularPair R ({0}ᶜ : Set G))
    ((prodChain R Φ p q n h).compl₁₂ ((singularPair R {0}ᶜ).iCycles p).hom
      ((singularPair R {0}ᶜ).iCycles q).hom)
    (prodChain_closed R Φ p q n h)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
theorem prodCycle_rep (x : (singularPair R ({0}ᶜ : Set E)).cycles p)
    (y : (singularPair R ({0}ᶜ : Set F)).cycles q) :
    ((singularPair R ({0}ᶜ : Set G)).iCycles n).hom (prodCycle R Φ p q n h x y) =
      prodChain R Φ p q n h (((singularPair R {0}ᶜ).iCycles p).hom x)
        (((singularPair R {0}ᶜ).iCycles q).hom y) :=
  LocalProduct.lift₂_apply _ _ _ x y

/-- The homology class of the product of two cycles. -/
def prodClass :
    (singularPair R ({0}ᶜ : Set E)).cycles p →ₗ[R]
      (singularPair R ({0}ᶜ : Set F)).cycles q →ₗ[R] (singularPair R ({0}ᶜ : Set G)).homology n :=
  (prodCycle R Φ p q n h).compr₂ ((singularPair R {0}ᶜ).homologyπ n).hom

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
theorem prodClass_apply (x : (singularPair R ({0}ᶜ : Set E)).cycles p)
    (y : (singularPair R ({0}ᶜ : Set F)).cycles q) :
    prodClass R Φ p q n h x y =
      ((singularPair R ({0}ᶜ : Set G)).homologyπ n).hom (prodCycle R Φ p q n h x y) := rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
theorem prodClass_left_zero (x : (singularPair R ({0}ᶜ : Set E)).cycles p)
    (y : (singularPair R ({0}ᶜ : Set F)).cycles q)
    (hx : ((singularPair R ({0}ᶜ : Set E)).homologyπ p).hom x = 0) :
    prodClass R Φ p q n h x y = 0 := by
  apply LocalProduct.class_zero
  rw [prodCycle_rep]
  subst h
  exact boundary_map R (pairMap R _ _ (prodMapC Φ) (prod_mapsTo Φ)) (p+q) _
    (sh_boundary_left R _ _ p q x y hx)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
theorem prodClass_right_zero (x : (singularPair R ({0}ᶜ : Set E)).cycles p)
    (y : (singularPair R ({0}ᶜ : Set F)).cycles q)
    (hy : ((singularPair R ({0}ᶜ : Set F)).homologyπ q).hom y = 0) :
    prodClass R Φ p q n h x y = 0 := by
  apply LocalProduct.class_zero
  rw [prodCycle_rep]
  subst h
  exact boundary_map R (pairMap R _ _ (prodMapC Φ) (prod_mapsTo Φ)) (p+q) _
    (sh_boundary_right R _ _ p q x y hy)

/-- There are cycles whose classes generate the two factors and whose product generates
the total space. -/
theorem exists_generators (hp : Module.finrank ℝ E = p) (hq : Module.finrank ℝ F = q) :
    ∃ (g₁ : (singularPair R ({0}ᶜ : Set E)).cycles p)
      (g₂ : (singularPair R ({0}ᶜ : Set F)).cycles q),
      Function.Bijective (fun r : R => r • ((singularPair R {0}ᶜ).homologyπ p).hom g₁) ∧
      Function.Bijective (fun r : R => r • ((singularPair R {0}ᶜ).homologyπ q).hom g₂) ∧
      Function.Bijective (fun r : R => r • prodClass R Φ p q n h g₁ g₂) := by
  subst h
  obtain ⟨v, w, σ, τ, a, b, π, c, hv, hw, hσ, hτ, ha, hσa, hb, hτb, hc, hsc, hai, haff, hprod⟩ :=
    genericShuffleSimplex R E F p q hp hq
  obtain ⟨g₁, hg₁, hb₁⟩ := affineSimplex_generates R E p hp v hv σ hσ a ha hσa
  obtain ⟨g₂, hg₂, hb₂⟩ := affineSimplex_generates R F q hq w hw τ hτ b hb hτb
  have hn : Module.finrank ℝ G = p + q := by
    rw [← Φ.toLinearEquiv.finrank_eq, Module.finrank_prod, hp, hq]
  have hv' : AffineIndependent ℝ
      (fun k : Fin (p+q+1) => Φ (v (π.pos k).1, w (π.pos k).2)) :=
    hai.map' Φ.toLinearEquiv.toLinearMap.toAffineMap Φ.injective
  obtain ⟨g₃, hg₃, hb₃⟩ := affineSimplex_generates R G (p+q) hn _ hv'
    ((prodMapC Φ).comp (shuffleSimplex π σ τ))
    (fun u => by
      change Φ (shuffleSimplex π σ τ u) = _
      rw [haff u, map_sum]
      simp only [map_smul]
      rfl)
    c hc (by
      change Φ (shuffleSimplex π σ τ c) = 0
      rw [hsc, map_zero])
  refine ⟨g₁, g₂, hb₁, hb₂, ?_⟩
  have hval : prodCycle R Φ p q (p+q) rfl g₁ g₂ =
      ((-1 : R)^(p*q) * (-1 : R)^π.invCount) • g₃ := by
    apply (show Function.Injective ((singularPair R ({0}ᶜ : Set G)).iCycles (p+q)).hom from
      (ModuleCat.mono_iff_injective _).mp inferInstance)
    rw [prodCycle_rep, map_smul]
    refine Eq.trans ?_ (congrArg (fun z => ((-1 : R)^(p*q) * (-1 : R)^π.invCount) • z) hg₃.symm)
    rw [hg₁, hg₂]
    change ((pairMap R _ _ (prodMapC Φ) (prod_mapsTo Φ)).f (p+q)).hom'
      ((-1 : R)^(p*q) • relativeShuffle R ({0}ᶜ : Set E) ({0}ᶜ : Set F) p q
        (((singularPairProj R ({0}ᶜ : Set E)).f p).hom' (Finsupp.single σ (1 : R)))
        (((singularPairProj R ({0}ᶜ : Set F)).f q).hom' (Finsupp.single τ (1 : R)))) = _
    rw [hprod, smul_smul, map_smul, map_generator]
  have hε : ((-1 : R)^(p*q) * (-1 : R)^π.invCount) *
      ((-1 : R)^(p*q) * (-1 : R)^π.invCount) = 1 := by
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_pow, one_mul]
  have hmul : Function.Bijective
      (fun r : R => r * ((-1 : R)^(p*q) * (-1 : R)^π.invCount)) :=
    Function.Involutive.bijective fun r => by
      simp only [mul_assoc, hε, mul_one]
  have heq : (fun r : R => r • prodClass R Φ p q (p+q) rfl g₁ g₂) =
      (fun r : R => r • ((singularPair R {0}ᶜ).homologyπ (p+q)).hom g₃) ∘
        (fun r : R => r * ((-1 : R)^(p*q) * (-1 : R)^π.invCount)) := by
    funext r
    rw [prodClass_apply, hval, map_smul, smul_smul]
    rfl
  rw [heq]
  exact hb₃.comp hmul

end Product

/-! ### Coordinates on a free line -/

section Line
variable {M : Type} [AddCommGroup M] [Module R M] (g : M)
  (hg : Function.Bijective (fun r : R => r • g))

/-- The coordinate with respect to a free generator. -/
def coord : M →ₗ[R] R :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R M g) hg).symm.toLinearMap

theorem coord_smul (m : M) : coord R g hg m • g = m :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R M g) hg).apply_symm_apply m

theorem coord_self : coord R g hg g = 1 := by
  apply hg.1
  change coord R g hg g • g = (1 : R) • g
  rw [coord_smul, one_smul]

end Line

section Dual
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  (Φ : (E × F) ≃L[ℝ] G) (p q n : ℕ) (h : p + q = n)
  (hp : Module.finrank ℝ E = p) (hq : Module.finrank ℝ F = q)

/-- The chosen generating cycle of the first factor. -/
def gen₁ : (singularPair R ({0}ᶜ : Set E)).cycles p :=
  (exists_generators R Φ p q n h hp hq).choose

/-- The chosen generating cycle of the second factor. -/
def gen₂ : (singularPair R ({0}ᶜ : Set F)).cycles q :=
  (exists_generators R Φ p q n h hp hq).choose_spec.choose

theorem gen₁_bijective : Function.Bijective (fun r : R =>
    r • ((singularPair R ({0}ᶜ : Set E)).homologyπ p).hom (gen₁ R Φ p q n h hp hq)) :=
  (exists_generators R Φ p q n h hp hq).choose_spec.choose_spec.1

theorem gen₂_bijective : Function.Bijective (fun r : R =>
    r • ((singularPair R ({0}ᶜ : Set F)).homologyπ q).hom (gen₂ R Φ p q n h hp hq)) :=
  (exists_generators R Φ p q n h hp hq).choose_spec.choose_spec.2.1

theorem gen_bijective : Function.Bijective (fun r : R =>
    r • prodClass R Φ p q n h (gen₁ R Φ p q n h hp hq) (gen₂ R Φ p q n h hp hq)) :=
  (exists_generators R Φ p q n h hp hq).choose_spec.choose_spec.2.2

/-- The product of the dual lines: it takes the product of the two values on the product of
the two classes. -/
def prodDual :
    Module.Dual R ((singularPair R ({0}ᶜ : Set E)).homology p) →ₗ[R]
      Module.Dual R ((singularPair R ({0}ᶜ : Set F)).homology q) →ₗ[R]
        Module.Dual R ((singularPair R ({0}ᶜ : Set G)).homology n) :=
  LinearMap.mk₂ R
    (fun u v =>
      (u (((singularPair R {0}ᶜ).homologyπ p).hom (gen₁ R Φ p q n h hp hq)) *
        v (((singularPair R {0}ᶜ).homologyπ q).hom (gen₂ R Φ p q n h hp hq))) •
      coord R _ (gen_bijective R Φ p q n h hp hq))
    (fun u u' v => by simp only [LinearMap.add_apply, add_mul, add_smul])
    (fun r u v => by
      simp only [LinearMap.smul_apply, smul_eq_mul, mul_assoc, smul_smul])
    (fun u v v' => by simp only [LinearMap.add_apply, mul_add, add_smul])
    (fun r u v => by
      simp only [LinearMap.smul_apply, smul_eq_mul, smul_smul, mul_left_comm])

theorem prodDual_apply (u : Module.Dual R ((singularPair R ({0}ᶜ : Set E)).homology p))
    (v : Module.Dual R ((singularPair R ({0}ᶜ : Set F)).homology q))
    (x : (singularPair R ({0}ᶜ : Set E)).cycles p)
    (y : (singularPair R ({0}ᶜ : Set F)).cycles q) :
    prodDual R Φ p q n h hp hq u v (prodClass R Φ p q n h x y) =
      u (((singularPair R {0}ᶜ).homologyπ p).hom x) *
        v (((singularPair R {0}ᶜ).homologyπ q).hom y) := by
  set g₁ := gen₁ R Φ p q n h hp hq with hg₁
  set g₂ := gen₂ R Φ p q n h hp hq with hg₂
  set a := coord R _ (gen₁_bijective R Φ p q n h hp hq)
    (((singularPair R {0}ᶜ).homologyπ p).hom x) with ha
  set b := coord R _ (gen₂_bijective R Φ p q n h hp hq)
    (((singularPair R {0}ᶜ).homologyπ q).hom y) with hb
  have hx : ((singularPair R {0}ᶜ).homologyπ p).hom x =
      a • ((singularPair R {0}ᶜ).homologyπ p).hom g₁ :=
    (coord_smul R _ (gen₁_bijective R Φ p q n h hp hq) _).symm
  have hy : ((singularPair R {0}ᶜ).homologyπ q).hom y =
      b • ((singularPair R {0}ᶜ).homologyπ q).hom g₂ :=
    (coord_smul R _ (gen₂_bijective R Φ p q n h hp hq) _).symm
  have e₁ : prodClass R Φ p q n h x y = a • prodClass R Φ p q n h g₁ y := by
    have hz := prodClass_left_zero R Φ p q n h (x - a • g₁) y
      (by rw [map_sub, map_smul, ← hx, sub_self])
    rwa [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero] at hz
  have e₂ : prodClass R Φ p q n h g₁ y = b • prodClass R Φ p q n h g₁ g₂ := by
    have hz := prodClass_right_zero R Φ p q n h g₁ (y - b • g₂)
      (by rw [map_sub, map_smul, ← hy, sub_self])
    rwa [map_sub, map_smul, sub_eq_zero] at hz
  rw [e₁, e₂, hx, hy]
  change (u (((singularPair R {0}ᶜ).homologyπ p).hom g₁) *
      v (((singularPair R {0}ᶜ).homologyπ q).hom g₂)) •
    coord R _ (gen_bijective R Φ p q n h hp hq) (a • b • prodClass R Φ p q n h g₁ g₂) = _
  rw [map_smul, map_smul, coord_self, map_smul, map_smul]
  simp only [smul_eq_mul, mul_one]
  ring

/-- A functional with the product values on all pairs of cycles is the product. -/
theorem prodDual_unique (u : Module.Dual R ((singularPair R ({0}ᶜ : Set E)).homology p))
    (v : Module.Dual R ((singularPair R ({0}ᶜ : Set F)).homology q))
    (f : Module.Dual R ((singularPair R ({0}ᶜ : Set G)).homology n))
    (hf : ∀ (x : (singularPair R ({0}ᶜ : Set E)).cycles p)
      (y : (singularPair R ({0}ᶜ : Set F)).cycles q),
      f (prodClass R Φ p q n h x y) =
        u (((singularPair R {0}ᶜ).homologyπ p).hom x) *
          v (((singularPair R {0}ᶜ).homologyπ q).hom y)) :
    f = prodDual R Φ p q n h hp hq u v := by
  apply LinearMap.ext
  intro t
  rw [← coord_smul R _ (gen_bijective R Φ p q n h hp hq) t, map_smul, map_smul, hf,
    prodDual_apply]

end Dual

section Natural
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  (Φ : (E × F) ≃L[ℝ] G) (p q n : ℕ) (h : p + q = n)
  (α : C(E,E)) (hα : Set.MapsTo α ({0}ᶜ : Set E) ({0}ᶜ : Set E))
  (β : C(F,F)) (hβ : Set.MapsTo β ({0}ᶜ : Set F) ({0}ᶜ : Set F))
  (γ : C(G,G)) (hγ : Set.MapsTo γ ({0}ᶜ : Set G) ({0}ᶜ : Set G))
  (hΦ : ∀ z : E × F, γ (Φ z) = Φ (α z.1, β z.2))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
include hΦ in
theorem prodChain_natural (a : (singularPair R ({0}ᶜ : Set E)).X p)
    (b : (singularPair R ({0}ᶜ : Set F)).X q) :
    ((pairMap R _ _ γ hγ).f n).hom' (prodChain R Φ p q n h a b) =
      prodChain R Φ p q n h (((pairMap R _ _ α hα).f p).hom' a)
        (((pairMap R _ _ β hβ).f q).hom' b) := by
  subst h
  change ((pairMap R _ _ γ hγ).f (p+q)).hom'
      (((pairMap R _ _ (prodMapC Φ) (prod_mapsTo Φ)).f (p+q)).hom'
        (sh R ({0}ᶜ : Set E) ({0}ᶜ : Set F) p q a b)) =
    ((pairMap R _ _ (prodMapC Φ) (prod_mapsTo Φ)).f (p+q)).hom'
      (sh R ({0}ᶜ : Set E) ({0}ᶜ : Set F) p q (((pairMap R _ _ α hα).f p).hom' a)
        (((pairMap R _ _ β hβ).f q).hom' b))
  induction a using chain_induction R ({0}ᶜ : Set E) p
  · simp only [map_zero, LinearMap.zero_apply]
  · rename_i a a' h h'
    simp only [map_add, LinearMap.add_apply, h, h']
  · rename_i σ r
    induction b using chain_induction R ({0}ᶜ : Set F) q
    · simp only [map_zero]
    · rename_i b b' h h'
      simp only [map_add, h, h']
    · rename_i τ s
      rw [map_generator, map_generator]
      change ((pairMap R _ _ γ hγ).f (p+q)).hom'
          (((pairMap R _ _ (prodMapC Φ) (prod_mapsTo Φ)).f (p+q)).hom'
            ((-1 : R)^(p*q) • relativeShuffle R ({0}ᶜ : Set E) ({0}ᶜ : Set F) p q
              (((singularPairProj R ({0}ᶜ : Set E)).f p).hom' (Finsupp.single σ r))
              (((singularPairProj R ({0}ᶜ : Set F)).f q).hom' (Finsupp.single τ s)))) =
        ((pairMap R _ _ (prodMapC Φ) (prod_mapsTo Φ)).f (p+q)).hom'
          ((-1 : R)^(p*q) • relativeShuffle R ({0}ᶜ : Set E) ({0}ᶜ : Set F) p q
            (((singularPairProj R ({0}ᶜ : Set E)).f p).hom' (Finsupp.single (α.comp σ) r))
            (((singularPairProj R ({0}ᶜ : Set F)).f q).hom' (Finsupp.single (β.comp τ) s)))
      rw [relativeShuffle_apply_single, relativeShuffle_apply_single]
      simp only [map_smul, map_sum]
      refine congrArg (fun z => (-1 : R)^(p*q) • z) (Finset.sum_congr rfl fun π _ => ?_)
      rw [map_generator, map_generator, map_generator]
      have hmap : γ.comp ((prodMapC Φ).comp (shuffleSimplex π σ τ)) =
          (prodMapC Φ).comp (shuffleSimplex π (α.comp σ) (β.comp τ)) :=
        ContinuousMap.ext fun t => hΦ (shuffleSimplex π σ τ t)
      rw [hmap]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
include hΦ in
theorem prodClass_natural (x : (singularPair R ({0}ᶜ : Set E)).cycles p)
    (y : (singularPair R ({0}ᶜ : Set F)).cycles q) :
    (homologyMap (pairMap R _ _ γ hγ) n).hom (prodClass R Φ p q n h x y) =
      prodClass R Φ p q n h ((cyclesMap (pairMap R _ _ α hα) p).hom x)
        ((cyclesMap (pairMap R _ _ β hβ) q).hom y) := by
  have hc : (cyclesMap (pairMap R _ _ γ hγ) n).hom (prodCycle R Φ p q n h x y) =
      prodCycle R Φ p q n h ((cyclesMap (pairMap R _ _ α hα) p).hom x)
        ((cyclesMap (pairMap R _ _ β hβ) q).hom y) := by
    apply (show Function.Injective ((singularPair R ({0}ᶜ : Set G)).iCycles n).hom from
      (ModuleCat.mono_iff_injective _).mp inferInstance)
    have m₁ := CategoryTheory.congr_fun (cyclesMap_i (pairMap R _ _ γ hγ) n)
      (prodCycle R Φ p q n h x y)
    have m₂ := CategoryTheory.congr_fun (cyclesMap_i (pairMap R _ _ α hα) p) x
    have m₃ := CategoryTheory.congr_fun (cyclesMap_i (pairMap R _ _ β hβ) q) y
    refine m₁.trans ?_
    change ((pairMap R _ _ γ hγ).f n).hom'
      (((singularPair R ({0}ᶜ : Set G)).iCycles n).hom (prodCycle R Φ p q n h x y)) = _
    rw [prodCycle_rep, prodCycle_rep, prodChain_natural R Φ p q n h α hα β hβ γ hγ hΦ]
    exact congr (congrArg (fun a => ⇑(prodChain R Φ p q n h a)) m₂.symm) m₃.symm
  rw [prodClass_apply, prodClass_apply, ← hc]
  exact CategoryTheory.congr_fun (homologyπ_naturality (pairMap R _ _ γ hγ) n)
    (prodCycle R Φ p q n h x y)

end Natural

end ImplicitAtlas.Full.VA.ExteriorDual
end
