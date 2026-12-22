import Mathlib
import ImplicitAtlas.Specs.Full.HA.HomotopyTensor
import ImplicitAtlas.Specs.Full.HA.RelativeDuality

/-! Tools for the stratified virtual cochain complex (Pardon, Section 6.2): maps between total
terms which change the cochain degree, regrading shifts, and multiplication of relative singular
chains by a locally constant function. -/
open CategoryTheory CategoryTheory.Limits
open scoped DirectSum NNReal TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA.StratumTotal
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000
open scoped Classical

variable {R : Type} [CommRing R]

/-- Componentwise maps between two interval diagrams which raise the cochain degree by `k`
induce a map of total terms. No compatibility with differentials is asserted. -/
def flagShift {T : Type} [PartialOrder T] [Fintype T] (F G : HA.Diagram R T) (k : ℤ)
    (f : ∀ (a b : T) (h : a ≤ b) (m m' : ℤ), m' = m + k →
      ((F.obj a b h).X m →ₗ[R] (G.obj a b h).X m'))
    (q q' : ℤ) (hq : q' = q + k) : HA.flagSum F q →ₗ[R] HA.flagSum G q' :=
  DirectSum.toModule R ℕ (HA.flagSum G q') fun p =>
    (HA.flagSumIn G p q').comp
      (DirectSum.toModule R (HA.BarFlag T p) (HA.flagColumn G p (q' + (p : ℤ))) fun σ =>
        (HA.flagIn G p (q' + (p : ℤ)) σ).comp
          (f (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)) (q + (p : ℤ)) (q' + (p : ℤ))
            (by omega)))

theorem chainIndex_toNat (n m : ℤ) (h : m ≤ n) : (chainIndex n).f (n - m).toNat = m := by
  show n - (((n - m).toNat : ℕ) : ℤ) = m
  omega

/-- A degreewise map of chain complexes, read between two regradings: cochain degree `m` of the
source and `m'` of the target refer to the same chain degree `n - m = n' - m'`. -/
def regradeShift {C D : ChainComplex (ModuleCat.{0} R) ℕ} (g : ∀ i : ℕ, C.X i →ₗ[R] D.X i)
    (n n' m m' : ℤ) (e : n' - m' = n - m) :
    ((HA.regradeFunctor R n).obj C).X m →ₗ[R] ((HA.regradeFunctor R n').obj D).X m' :=
  if h : m ≤ n then
    ((D.extendXIso (chainIndex n') (i := (n - m).toNat) (i' := m')
        (by show n' - (((n - m).toNat : ℕ) : ℤ) = m'; omega)).inv.hom).comp
      ((g (n - m).toNat).comp
        (C.extendXIso (chainIndex n) (i := (n - m).toNat) (i' := m)
          (chainIndex_toNat n m h)).hom.hom)
  else 0

/-! ## Locally constant weights on singular chains -/

/-- Points of the standard topological simplex. -/
abbrev SPt (n : ℕ) : Type := ↥(SimplexCategory.toTop.obj (SimplexCategory.mk n))

theorem preconnectedSpace_SPt (n : ℕ) : PreconnectedSpace (SPt n) := by
  have h : _root_.IsPreconnected (_root_.stdSimplex ℝ (Fin (n+1))) :=
    (convex_stdSimplex ℝ _).isPreconnected
  haveI : PreconnectedSpace ↥(_root_.stdSimplex ℝ (Fin (n+1))) := Subtype.preconnectedSpace h
  have hsum : ∀ x : ↥(_root_.stdSimplex ℝ (Fin (n+1))),
      ∑ i : Fin (n+1), (x.1 i).toNNReal = 1 := by
    intro x
    apply NNReal.eq
    push_cast
    rw [← x.2.2]
    exact Finset.sum_congr rfl fun i _ => max_eq_left (x.2.1 i)
  let g : ↥(_root_.stdSimplex ℝ (Fin (n+1))) → SPt n :=
    fun x => ⟨fun i : Fin (n+1) => (x.1 i).toNNReal, hsum x⟩
  have hg : Continuous g := by
    refine Continuous.subtype_mk (continuous_pi fun (i : Fin (n+1)) => ?_) _
    exact continuous_real_toNNReal.comp ((continuous_apply i).comp continuous_subtype_val)
  have hs : Function.Surjective g := by
    intro y
    have hy : ∑ i : Fin (n+1), y.val i = 1 := y.property
    have hy' : ∑ i : Fin (n+1), (y.val i : ℝ) = 1 := by
      have := congrArg NNReal.toReal hy
      push_cast at this
      exact this
    refine ⟨⟨fun (i : Fin (n+1)) => (y.val i : ℝ), fun i => NNReal.coe_nonneg _, hy'⟩, ?_⟩
    exact Subtype.ext (funext fun (i : Fin (n+1)) => Real.toNNReal_coe)
  refine ⟨?_⟩
  rw [← hs.range_eq]
  exact isPreconnected_range hg

def vertex0 (k : ℕ) : SPt k :=
  ⟨fun i : Fin (k+1) => if i = 0 then 1 else 0, by
    change ∑ i : Fin (k+1), (if i = 0 then (1:ℝ≥0) else 0) = 1
    simp⟩

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

/-- Multiply each singular simplex by the value of `c` at its first vertex. -/
def weightAt (c : Y → R) (k : ℕ) :
    ((HA.singularFunctor R).obj (TopCat.of Y)).X k ⟶
      ((HA.singularFunctor R).obj (TopCat.of Y)).X k :=
  ModuleCat.ofHom (Finsupp.linearCombination R
    (fun σ : C(SPt k, Y) => Finsupp.single σ (c (σ (vertex0 k)))))

theorem weightAt_single (c : Y → R) (k : ℕ) (σ : C(SPt k, Y)) (b : R) :
    (weightAt c k).hom (Finsupp.single σ b) = Finsupp.single σ (b * c (σ (vertex0 k))) := by
  change Finsupp.linearCombination R
    (fun σ : C(SPt k, Y) => Finsupp.single σ (c (σ (vertex0 k)))) (Finsupp.single σ b) = _
  rw [Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]

theorem free_map_single' {S T : Type} (g : S → T) (s : S) (a : R) :
    ConcreteCategory.hom ((ModuleCat.free R).map g) (Finsupp.single s a) =
      Finsupp.single (g s) a := by
  show Finsupp.lmapDomain R R g (Finsupp.single s a) = _
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Multiplication by a locally constant function commutes with the boundary. -/
def weightChain (c : Y → R) (hc : IsLocallyConstant c) :
    (HA.singularFunctor R).obj (TopCat.of Y) ⟶ (HA.singularFunctor R).obj (TopCat.of Y) where
  f k := weightAt c k
  comm' := by
    intro i j hij
    rw [ComplexShape.down_Rel] at hij
    subst hij
    have hd := AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq
      (((SimplicialObject.whiskering (Type) (ModuleCat.{0} R)).obj (ModuleCat.free R)).obj
        (TopCat.toSSet.obj (TopCat.of Y))) j
    refine (congrArg (fun f => weightAt c (j+1) ≫ f) hd).trans
      (Eq.trans ?_ (congrArg (fun f => f ≫ weightAt c j) hd).symm)
    rw [Preadditive.comp_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    congr 1
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext fun σ b => ?_
    let τ : C(SPt (j+1), Y) := σ
    let δ : C(SPt j, SPt (j+1)) := SimplexCategory.toTop.map (SimplexCategory.δ a)
    have key : c (τ (δ (vertex0 j))) = c (τ (vertex0 (j+1))) := by
      haveI := preconnectedSpace_SPt (j+1)
      exact (hc.comp_continuous τ.continuous).apply_eq_of_preconnectedSpace _ _
    change (ConcreteCategory.hom ((ModuleCat.free R).map
          ((TopCat.toSSet.obj (TopCat.of Y)).δ a)))
        ((weightAt c (j+1)).hom (Finsupp.single τ b)) =
      (weightAt c j).hom ((ConcreteCategory.hom ((ModuleCat.free R).map
          ((TopCat.toSSet.obj (TopCat.of Y)).δ a))) (Finsupp.single τ b))
    rw [weightAt_single, free_map_single', free_map_single']
    change Finsupp.single (τ.comp δ) (b * c (τ (vertex0 (j+1)))) =
      (weightAt c j).hom (Finsupp.single (τ.comp δ) b)
    rw [weightAt_single, ← key]
    rfl

theorem weightChain_natural (f : C(Y,Z)) (c : Y → R) (hc : IsLocallyConstant c)
    (c' : Z → R) (hc' : IsLocallyConstant c') (h : ∀ y, c' (f y) = c y) :
    weightChain c hc ≫ (HA.singularFunctor R).map (X := TopCat.of Y) (Y := TopCat.of Z) f =
      (HA.singularFunctor R).map (X := TopCat.of Y) (Y := TopCat.of Z) f ≫ weightChain c' hc' := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  refine Finsupp.lhom_ext fun σ b => ?_
  let τ : C(SPt k, Y) := σ
  have hmap : ∀ a : R, (((HA.singularFunctor R).map (X := TopCat.of Y) (Y := TopCat.of Z) f).f k).hom
      (Finsupp.single τ a) = Finsupp.single (f.comp τ) a := by
    intro a
    exact free_map_single' _ _ _
  change (((HA.singularFunctor R).map (X := TopCat.of Y) (Y := TopCat.of Z) f).f k).hom
      ((weightAt c k).hom (Finsupp.single τ b)) =
    (weightAt c' k).hom ((((HA.singularFunctor R).map (X := TopCat.of Y)
      (Y := TopCat.of Z) f).f k).hom (Finsupp.single τ b))
  rw [weightAt_single, hmap, hmap, weightAt_single]
  show _ = Finsupp.single (f.comp τ) (b * c' (f (τ (vertex0 k))))
  rw [h]

/-- Multiplication by a locally constant function on relative chains. -/
def weightPair (A : Set Y) (c : Y → R) (hc : IsLocallyConstant c) :
    HA.singularPair R A ⟶ HA.singularPair R A :=
  cokernel.desc (HA.subspaceChain R A) (weightChain c hc ≫ HA.singularPairProj R A) (by
    have e : HA.subspaceChain R A ≫ weightChain c hc =
        weightChain (fun a : ↥A => c a.val) (hc.comp_continuous continuous_subtype_val) ≫
          HA.subspaceChain R A :=
      (weightChain_natural (⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, Y))
        (fun a : ↥A => c a.val) (hc.comp_continuous continuous_subtype_val) c hc
        (fun _ => rfl)).symm
    rw [← Category.assoc, e, Category.assoc]
    unfold HA.singularPairProj
    rw [cokernel.condition, comp_zero])

theorem weightPair_proj (A : Set Y) (c : Y → R) (hc : IsLocallyConstant c) :
    HA.singularPairProj R A ≫ weightPair A c hc =
      weightChain c hc ≫ HA.singularPairProj R A := by
  unfold HA.singularPairProj weightPair
  exact cokernel.π_desc _ _ _

theorem weightPair_natural (A : Set Y) (B : Set Z) (f : C(Y,Z)) (hf : Set.MapsTo f A B)
    (c : Y → R) (hc : IsLocallyConstant c) (c' : Z → R) (hc' : IsLocallyConstant c')
    (h : ∀ y, c' (f y) = c y) :
    weightPair A c hc ≫ HA.pairMap R A B f hf = HA.pairMap R A B f hf ≫ weightPair B c' hc' := by
  rw [← cancel_epi (HA.singularPairProj R A), ← Category.assoc, ← Category.assoc,
    weightPair_proj, HA.pairMap_proj, Category.assoc, Category.assoc, HA.pairMap_proj,
    weightPair_proj, ← Category.assoc, ← Category.assoc, weightChain_natural f c hc c' hc' h]

/-- The weighted map of relative chains along a map of pairs. -/
def weightedPush (A : Set Y) (B : Set Z) (f : C(Y,Z)) (hf : Set.MapsTo f A B)
    (c : Y → R) (hc : IsLocallyConstant c) : HA.singularPair R A ⟶ HA.singularPair R B :=
  weightPair A c hc ≫ HA.pairMap R A B f hf

theorem weightedPush_equivariant (A : Set Y) (B : Set Z) (f : C(Y,Z)) (hf : Set.MapsTo f A B)
    (c : Y → R) (hc : IsLocallyConstant c)
    (ρ : C(Y,Y)) (hρ : Set.MapsTo ρ A A) (τ : C(Z,Z)) (hτ : Set.MapsTo τ B B)
    (hfe : ∀ y, f (ρ y) = τ (f y)) (hcρ : ∀ y, c (ρ y) = c y) :
    HA.pairMap R A A ρ hρ ≫ weightedPush A B f hf c hc =
      weightedPush A B f hf c hc ≫ HA.pairMap R B B τ hτ := by
  have e : HA.pairMap R A A ρ hρ ≫ HA.pairMap R A B f hf =
      HA.pairMap R A B f hf ≫ HA.pairMap R B B τ hτ := by
    rw [HA.pairMap_comp, HA.pairMap_comp]
    have q : f.comp ρ = τ.comp f := ContinuousMap.ext hfe
    congr 1
  unfold weightedPush
  rw [← Category.assoc, ← weightPair_natural A A ρ hρ c hc c hc hcρ, Category.assoc, e,
    Category.assoc]


/-! ## Calculus of `flagShift` -/

section FlagCalculus
variable {T : Type} [PartialOrder T] [Fintype T] {F G H : HA.Diagram R T}

theorem flagShift_in (k : ℤ)
    (f : ∀ (a b : T) (h : a ≤ b) (m m' : ℤ), m' = m + k →
      ((F.obj a b h).X m →ₗ[R] (G.obj a b h).X m'))
    (q q' : ℤ) (hq : q' = q + k) (p : ℕ) (σ : HA.BarFlag T p)
    (x : (HA.flagValue F σ).X (q + (p : ℤ))) :
    flagShift F G k f q q' hq (HA.flagSumIn F p q (HA.flagIn F p (q + (p : ℤ)) σ x)) =
      HA.flagSumIn G p q' (HA.flagIn G p (q' + (p : ℤ)) σ
        (f (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)) (q + (p : ℤ)) (q' + (p : ℤ))
          (by omega) x)) := by
  simp only [flagShift, HA.flagSumIn, HA.flagIn, DirectSum.toModule_lof, LinearMap.comp_apply]
  rfl

/-- Linear maps out of a total term agree when they agree on the generators. -/
theorem flagSum_linearMap_ext {M : Type} [AddCommGroup M] [Module R M] {q : ℤ}
    {u v : HA.flagSum F q →ₗ[R] M}
    (h : ∀ (p : ℕ) (σ : HA.BarFlag T p) (x : (HA.flagValue F σ).X (q + (p : ℤ))),
      u (HA.flagSumIn F p q (HA.flagIn F p (q + (p : ℤ)) σ x)) =
        v (HA.flagSumIn F p q (HA.flagIn F p (q + (p : ℤ)) σ x))) : u = v :=
  DirectSum.linearMap_ext R fun p => DirectSum.linearMap_ext R fun σ => LinearMap.ext fun x =>
    h p σ x

theorem flagHStep_in (p : ℕ) {a b : ℤ} (e : a = b) (σ : HA.BarFlag T (p+1))
    (x : (HA.flagValue F σ).X a) :
    HA.flagHStep F p e (HA.flagIn F (p+1) a σ x) =
      ∑ i : Fin (p+2), ((-1 : R) ^ i.val) •
        HA.flagIn F p b (HA.flagFace σ i)
          (HA.castX (HA.flagValue F (HA.flagFace σ i)) e ((HA.flagFaceMap F σ i).f a x)) := by
  subst e
  exact HA.flagHorizontal_in F p a σ x

/-- Componentwise maps compatible with the structure maps commute with the horizontal part of the
total differential. -/
theorem flagShift_flagHor (k : ℤ)
    (f : ∀ (a b : T) (h : a ≤ b) (m m' : ℤ), m' = m + k →
      ((F.obj a b h).X m →ₗ[R] (G.obj a b h).X m'))
    (hm : ∀ (a b c e : T) (h : a ≤ b) (i : c ≤ e) (l : a ≤ c) (r : e ≤ b) (m m' : ℤ)
      (em : m' = m + k) (x : (F.obj a b h).X m),
      (G.map h i l r).f m' (f a b h m m' em x) = f c e i m m' em ((F.map h i l r).f m x))
    (q q' q1 q1' : ℤ) (hq : q' = q + k) (hq1 : q1 = q + 1) (hq1' : q1' = q' + 1)
    (x : HA.flagSum F q) :
    HA.flagHor G q' (flagShift F G k f q q' hq x) =
      flagShift F G k f (q+1) (q'+1) (by omega) (HA.flagHor F q x) := by
  have key : (HA.flagHor G q').comp (flagShift F G k f q q' hq) =
      (flagShift F G k f (q+1) (q'+1) (by omega)).comp (HA.flagHor F q) := by
    refine flagSum_linearMap_ext fun p σ y => ?_
    simp only [LinearMap.comp_apply]
    rw [flagShift_in]
    cases p with
    | zero => rw [HA.flagHor_in_zero, HA.flagHor_in_zero, map_zero]
    | succ p =>
      rw [HA.flagHor_in_succ, HA.flagHor_in_succ, flagHStep_in, flagHStep_in, map_sum, map_sum,
        map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, map_smul, flagShift_in]
      refine congrArg (fun z => ((-1 : R) ^ i.val) •
        HA.flagSumIn G p (q'+1) (HA.flagIn G p (q'+1+(p:ℤ)) (HA.flagFace σ i) z)) ?_
      have hcast : ∀ (C D : HA.ComplexOf R)
          (g : ∀ (m m' : ℤ), m' = m + k → (C.X m →ₗ[R] D.X m'))
          (m m' n n' : ℤ) (em : m' = m + k) (en : n' = n + k) (u : m = n) (u' : m' = n')
          (w : C.X m), HA.castX D u' (g m m' em w) = g n n' en (HA.castX C u w) := by
        intro C D g m m' n n' em en u u' w
        subst u
        subst u'
        rfl
      have h1 := hm _ _ _ _ (σ.monotone (Fin.zero_le (Fin.last (p+1))))
        ((HA.flagFace σ i).monotone (Fin.zero_le (Fin.last p)))
        (σ.monotone (Fin.zero_le (i.succAbove 0)))
        (σ.monotone (Fin.le_last (i.succAbove (Fin.last p))))
        (q + ((p+1 : ℕ) : ℤ)) (q' + ((p+1 : ℕ) : ℤ)) (by omega) y
      refine (congrArg (HA.castX (HA.flagValue G (HA.flagFace σ i))
        (show q' + ((p+1 : ℕ) : ℤ) = q' + 1 + (p : ℤ) by omega)) h1).trans ?_
      exact hcast (HA.flagValue F (HA.flagFace σ i)) (HA.flagValue G (HA.flagFace σ i))
        (f _ _ _) _ _ _ _ _ _ _ _ _
  exact LinearMap.congr_fun key x

/-- A componentwise map of degree `k` commutes with the total differential as soon as it commutes
with the internal differentials and with the structure maps of the diagrams. -/
theorem flagShift_flagD (k : ℤ)
    (f : ∀ (a b : T) (h : a ≤ b) (m m' : ℤ), m' = m + k →
      ((F.obj a b h).X m →ₗ[R] (G.obj a b h).X m'))
    (hd : ∀ (a b : T) (h : a ≤ b) (m m' m1 m1' : ℤ) (e : m' = m + k) (e1 : m1' = m1 + k)
      (_ : m1 = m + 1) (x : (F.obj a b h).X m),
      (G.obj a b h).d m' m1' (f a b h m m' e x) =
        f a b h m1 m1' e1 ((F.obj a b h).d m m1 x))
    (hm : ∀ (a b c e : T) (h : a ≤ b) (i : c ≤ e) (l : a ≤ c) (r : e ≤ b) (m m' : ℤ)
      (em : m' = m + k) (x : (F.obj a b h).X m),
      (G.map h i l r).f m' (f a b h m m' em x) = f c e i m m' em ((F.map h i l r).f m x))
    (q q' q1 q1' : ℤ) (hq : q' = q + k) (hq1 : q1 = q + 1) (hq1' : q1' = q' + 1)
    (x : HA.flagSum F q) :
    HA.flagD G q' (flagShift F G k f q q' hq x) =
      flagShift F G k f (q+1) (q'+1) (by omega) (HA.flagD F q x) := by
  have key : (HA.flagD G q').comp (flagShift F G k f q q' hq) =
      (flagShift F G k f (q+1) (q'+1) (by omega)).comp (HA.flagD F q) := by
    refine flagSum_linearMap_ext fun p σ y => ?_
    show HA.flagD G q' (flagShift F G k f q q' hq
        (HA.flagSumIn F p q (HA.flagIn F p (q + (p : ℤ)) σ y))) =
      flagShift F G k f (q+1) (q'+1) (by omega)
        (HA.flagD F q (HA.flagSumIn F p q (HA.flagIn F p (q + (p : ℤ)) σ y)))
    simp only [HA.flagD, LinearMap.add_apply, map_add]
    congr 1
    · exact flagShift_flagHor k f hm q q' (q+1) (q'+1) hq rfl rfl _
    · rw [flagShift_in, HA.flagVer_in, HA.flagVer_in, HA.flagInternal_in, HA.flagInternal_in,
        map_smul, flagShift_in]
      refine congrArg (fun z => ((-1 : R) ^ p) •
        HA.flagSumIn G p (q'+1) (HA.flagIn G p (q'+1+(p:ℤ)) σ z)) ?_
      exact hd _ _ _ _ _ _ _ _ _ (by omega) y
  exact LinearMap.congr_fun key x

theorem flagShift_comp (k k' k'' : ℤ)
    (f : ∀ (a b : T) (h : a ≤ b) (m m' : ℤ), m' = m + k →
      ((F.obj a b h).X m →ₗ[R] (G.obj a b h).X m'))
    (g : ∀ (a b : T) (h : a ≤ b) (m m' : ℤ), m' = m + k' →
      ((G.obj a b h).X m →ₗ[R] (H.obj a b h).X m'))
    (c : ∀ (a b : T) (h : a ≤ b) (m m' : ℤ), m' = m + k'' →
      ((F.obj a b h).X m →ₗ[R] (H.obj a b h).X m'))
    (hk : k'' = k + k')
    (hc : ∀ (a b : T) (h : a ≤ b) (m m' m'' : ℤ) (e : m' = m + k) (e' : m'' = m' + k')
      (e'' : m'' = m + k'') (x : (F.obj a b h).X m),
      g a b h m' m'' e' (f a b h m m' e x) = c a b h m m'' e'' x)
    (q q' q'' : ℤ) (hq : q' = q + k) (hq' : q'' = q' + k') (hq'' : q'' = q + k'')
    (x : HA.flagSum F q) :
    flagShift G H k' g q' q'' hq' (flagShift F G k f q q' hq x) =
      flagShift F H k'' c q q'' hq'' x := by
  have key : (flagShift G H k' g q' q'' hq').comp (flagShift F G k f q q' hq) =
      flagShift F H k'' c q q'' hq'' := by
    refine flagSum_linearMap_ext fun p σ y => ?_
    rw [LinearMap.comp_apply, flagShift_in, flagShift_in, flagShift_in]
    exact congrArg (fun z => HA.flagSumIn H p q'' (HA.flagIn H p (q''+(p:ℤ)) σ z))
      (hc _ _ _ _ _ _ _ _ _ y)
  exact LinearMap.congr_fun key x

theorem flagShift_sum {J : Type} (s : Finset J) (k : ℤ)
    (f : J → ∀ (a b : T) (h : a ≤ b) (m m' : ℤ), m' = m + k →
      ((F.obj a b h).X m →ₗ[R] (G.obj a b h).X m'))
    (c : ∀ (a b : T) (h : a ≤ b) (m m' : ℤ), m' = m + k →
      ((F.obj a b h).X m →ₗ[R] (G.obj a b h).X m'))
    (hc : ∀ (a b : T) (h : a ≤ b) (m m' : ℤ) (e : m' = m + k) (x : (F.obj a b h).X m),
      c a b h m m' e x = ∑ j ∈ s, f j a b h m m' e x)
    (q q' : ℤ) (hq : q' = q + k) (x : HA.flagSum F q) :
    flagShift F G k c q q' hq x = ∑ j ∈ s, flagShift F G k (f j) q q' hq x := by
  have key : flagShift F G k c q q' hq = ∑ j ∈ s, flagShift F G k (f j) q q' hq := by
    refine flagSum_linearMap_ext fun p σ y => ?_
    simp only [LinearMap.coeFn_sum, Finset.sum_apply, flagShift_in]
    rw [hc, map_sum, map_sum]
  rw [key]
  simp only [LinearMap.coeFn_sum, Finset.sum_apply]

theorem flagShift_add (k : ℤ)
    (f g c : ∀ (a b : T) (h : a ≤ b) (m m' : ℤ), m' = m + k →
      ((F.obj a b h).X m →ₗ[R] (G.obj a b h).X m'))
    (hc : ∀ (a b : T) (h : a ≤ b) (m m' : ℤ) (e : m' = m + k) (x : (F.obj a b h).X m),
      c a b h m m' e x = f a b h m m' e x + g a b h m m' e x)
    (q q' : ℤ) (hq : q' = q + k) (x : HA.flagSum F q) :
    flagShift F G k c q q' hq x =
      flagShift F G k f q q' hq x + flagShift F G k g q q' hq x := by
  have key : flagShift F G k c q q' hq =
      flagShift F G k f q q' hq + flagShift F G k g q q' hq := by
    refine flagSum_linearMap_ext fun p σ y => ?_
    simp only [LinearMap.add_apply, flagShift_in]
    rw [hc, map_add, map_add]
  rw [key]
  rfl

theorem flagShift_neg (k : ℤ)
    (f c : ∀ (a b : T) (h : a ≤ b) (m m' : ℤ), m' = m + k →
      ((F.obj a b h).X m →ₗ[R] (G.obj a b h).X m'))
    (hc : ∀ (a b : T) (h : a ≤ b) (m m' : ℤ) (e : m' = m + k) (x : (F.obj a b h).X m),
      c a b h m m' e x = - f a b h m m' e x)
    (q q' : ℤ) (hq : q' = q + k) (x : HA.flagSum F q) :
    flagShift F G k c q q' hq x = - flagShift F G k f q q' hq x := by
  have key : flagShift F G k c q q' hq = - flagShift F G k f q q' hq := by
    refine flagSum_linearMap_ext fun p σ y => ?_
    simp only [LinearMap.neg_apply, flagShift_in]
    rw [hc, map_neg, map_neg]
  rw [key]
  rfl

theorem flagShift_zero (k : ℤ)
    (c : ∀ (a b : T) (h : a ≤ b) (m m' : ℤ), m' = m + k →
      ((F.obj a b h).X m →ₗ[R] (G.obj a b h).X m'))
    (hc : ∀ (a b : T) (h : a ≤ b) (m m' : ℤ) (e : m' = m + k) (x : (F.obj a b h).X m),
      c a b h m m' e x = 0)
    (q q' : ℤ) (hq : q' = q + k) (x : HA.flagSum F q) :
    flagShift F G k c q q' hq x = 0 := by
  have key : flagShift F G k c q q' hq = 0 := by
    refine flagSum_linearMap_ext fun p σ y => ?_
    simp only [LinearMap.zero_apply, flagShift_in]
    rw [hc, map_zero, map_zero]
  rw [key]
  rfl

theorem flagSum_eq_zero (h0 : ∀ (a b : T) (h : a ≤ b) (m : ℤ) (x : (F.obj a b h).X m), x = 0)
    (q : ℤ) (x : HA.flagSum F q) : x = 0 := by
  have key : (LinearMap.id : HA.flagSum F q →ₗ[R] HA.flagSum F q) = 0 := by
    refine flagSum_linearMap_ext fun p σ y => ?_
    rw [h0 _ _ _ _ y]
    simp only [map_zero]
  exact LinearMap.congr_fun key x

end FlagCalculus

/-! ## Calculus of `regradeShift` -/

theorem eq_zero_of_isZero {M : ModuleCat.{0} R} (h : IsZero M) (x : M) : x = 0 := by
  have e : 𝟙 M = 0 := h.eq_of_src _ _
  have := congrArg (fun f : M ⟶ M => f.hom x) e
  simpa using this

theorem iso_hom_inv {M N : ModuleCat.{0} R} (f : M ≅ N) (y : N) : f.hom (f.inv y) = y := by
  change (f.inv ≫ f.hom) y = y
  rw [f.inv_hom_id]
  rfl

section Regrade
variable {C D E : ChainComplex (ModuleCat.{0} R) ℕ}

theorem regradeShift_eq (g : ∀ i : ℕ, C.X i →ₗ[R] D.X i) (n n' m m' : ℤ) (e : n' - m' = n - m)
    (i : ℕ) (hi : n - (i : ℤ) = m) (x : ((HA.regradeFunctor R n).obj C).X m) :
    regradeShift g n n' m m' e x =
      (D.extendXIso (chainIndex n') (i := i) (i' := m')
          (by show n' - (i : ℤ) = m'; omega)).inv
        (g i ((C.extendXIso (chainIndex n) (i := i) (i' := m) hi).hom x)) := by
  have h : i = (n - m).toNat := by omega
  subst h
  unfold regradeShift
  rw [dif_pos (show m ≤ n by omega)]
  rfl

theorem regradeShift_of_lt (g : ∀ i : ℕ, C.X i →ₗ[R] D.X i) (n n' m m' : ℤ)
    (e : n' - m' = n - m) (h : n < m) : regradeShift g n n' m m' e = 0 :=
  dif_neg (by omega)

theorem regradeShift_comp (g : ∀ i : ℕ, C.X i →ₗ[R] D.X i) (g' : ∀ i : ℕ, D.X i →ₗ[R] E.X i)
    (c : ∀ i : ℕ, C.X i →ₗ[R] E.X i) (hc : ∀ i x, g' i (g i x) = c i x)
    (n n' n'' m m' m'' : ℤ) (e : n' - m' = n - m) (e' : n'' - m'' = n' - m')
    (e'' : n'' - m'' = n - m) (x : ((HA.regradeFunctor R n).obj C).X m) :
    regradeShift g' n' n'' m' m'' e' (regradeShift g n n' m m' e x) =
      regradeShift c n n'' m m'' e'' x := by
  by_cases h : m ≤ n
  · rw [regradeShift_eq g n n' m m' e (n - m).toNat (by omega),
      regradeShift_eq g' n' n'' m' m'' e' (n - m).toNat (by omega),
      regradeShift_eq c n n'' m m'' e'' (n - m).toNat (by omega), ← hc]
    exact congrArg (fun z => (E.extendXIso (chainIndex n'') (i := (n - m).toNat) (i' := m'')
      (by show n'' - (((n - m).toNat : ℕ) : ℤ) = m''; omega)).inv (g' (n - m).toNat z))
      (iso_hom_inv _ _)
  · rw [regradeShift_of_lt g _ _ _ _ _ (by omega), regradeShift_of_lt c _ _ _ _ _ (by omega)]
    simp only [LinearMap.zero_apply, map_zero]

theorem regradeShift_d (g : ∀ i : ℕ, C.X i →ₗ[R] D.X i)
    (hg : ∀ (i j : ℕ) (x : C.X i), D.d i j (g i x) = g j (C.d i j x))
    (n n' m m' m1 m1' : ℤ) (e : n' - m' = n - m) (e1 : n' - m1' = n - m1) (h1 : m1 = m + 1)
    (x : ((HA.regradeFunctor R n).obj C).X m) :
    ((HA.regradeFunctor R n').obj D).d m' m1' (regradeShift g n n' m m' e x) =
      regradeShift g n n' m1 m1' e1 (((HA.regradeFunctor R n).obj C).d m m1 x) := by
  by_cases h : m1 ≤ n
  · have hC : ((HA.regradeFunctor R n).obj C).d m m1 =
        (C.extendXIso (chainIndex n) (i := (n - m).toNat) (i' := m)
          (chainIndex_toNat n m (by omega))).hom ≫
        C.d (n - m).toNat (n - m1).toNat ≫
        (C.extendXIso (chainIndex n) (i := (n - m1).toNat) (i' := m1)
          (chainIndex_toNat n m1 h)).inv :=
      HomologicalComplex.extend_d_eq C (chainIndex n) _ _
    have hD : ((HA.regradeFunctor R n').obj D).d m' m1' =
        (D.extendXIso (chainIndex n') (i := (n - m).toNat) (i' := m')
          (by show n' - (((n - m).toNat : ℕ) : ℤ) = m'; omega)).hom ≫
        D.d (n - m).toNat (n - m1).toNat ≫
        (D.extendXIso (chainIndex n') (i := (n - m1).toNat) (i' := m1')
          (by show n' - (((n - m1).toNat : ℕ) : ℤ) = m1'; omega)).inv :=
      HomologicalComplex.extend_d_eq D (chainIndex n') _ _
    rw [regradeShift_eq g n n' m m' e (n - m).toNat (by omega),
      regradeShift_eq g n n' m1 m1' e1 (n - m1).toNat (by omega), hC, hD]
    simp only [ModuleCat.comp_apply]
    refine congrArg (D.extendXIso (chainIndex n') (i := (n - m1).toNat) (i' := m1')
      (by show n' - (((n - m1).toNat : ℕ) : ℤ) = m1'; omega)).inv ?_
    refine (congrArg (D.d (n - m).toNat (n - m1).toNat) (iso_hom_inv _ _)).trans ?_
    exact (hg _ _ _).trans (congrArg (g (n - m1).toNat) (iso_hom_inv _ _).symm)
  · have z1 : ((HA.regradeFunctor R n).obj C).d m m1 x = 0 :=
      eq_zero_of_isZero (HA.regrade_isZero_of_lt R n m1 C (by omega)) _
    have z2 : ∀ y : ((HA.regradeFunctor R n').obj D).X m1', y = 0 :=
      fun y => eq_zero_of_isZero (HA.regrade_isZero_of_lt R n' m1' D (by omega)) y
    rw [z1, map_zero]
    exact z2 _

theorem regradeShift_add (g g' c : ∀ i : ℕ, C.X i →ₗ[R] D.X i)
    (hc : ∀ i x, c i x = g i x + g' i x) (n n' m m' : ℤ) (e : n' - m' = n - m)
    (x : ((HA.regradeFunctor R n).obj C).X m) :
    regradeShift c n n' m m' e x =
      regradeShift g n n' m m' e x + regradeShift g' n n' m m' e x := by
  by_cases h : m ≤ n
  · rw [regradeShift_eq g n n' m m' e (n - m).toNat (by omega),
      regradeShift_eq g' n n' m m' e (n - m).toNat (by omega),
      regradeShift_eq c n n' m m' e (n - m).toNat (by omega), hc, map_add]
  · rw [regradeShift_of_lt g _ _ _ _ _ (by omega), regradeShift_of_lt g' _ _ _ _ _ (by omega),
      regradeShift_of_lt c _ _ _ _ _ (by omega)]
    simp only [LinearMap.zero_apply, add_zero]

theorem regradeShift_natural {C' D' : ChainComplex (ModuleCat.{0} R) ℕ}
    (g : ∀ i : ℕ, C.X i →ₗ[R] D.X i) (g' : ∀ i : ℕ, C'.X i →ₗ[R] D'.X i) (α : C ⟶ C') (β : D ⟶ D')
    (hc : ∀ i x, β.f i (g i x) = g' i (α.f i x)) (n n' m m' : ℤ) (e : n' - m' = n - m)
    (x : ((HA.regradeFunctor R n).obj C).X m) :
    ((HA.regradeFunctor R n').map β).f m' (regradeShift g n n' m m' e x) =
      regradeShift g' n n' m m' e (((HA.regradeFunctor R n).map α).f m x) := by
  by_cases h : m ≤ n
  · have hα : ((HA.regradeFunctor R n).map α).f m =
        (C.extendXIso (chainIndex n) (i := (n - m).toNat) (i' := m)
          (chainIndex_toNat n m h)).hom ≫ α.f (n - m).toNat ≫
        (C'.extendXIso (chainIndex n) (i := (n - m).toNat) (i' := m)
          (chainIndex_toNat n m h)).inv :=
      HomologicalComplex.extendMap_f α (chainIndex n) _
    have hβ : ((HA.regradeFunctor R n').map β).f m' =
        (D.extendXIso (chainIndex n') (i := (n - m).toNat) (i' := m')
          (by show n' - (((n - m).toNat : ℕ) : ℤ) = m'; omega)).hom ≫ β.f (n - m).toNat ≫
        (D'.extendXIso (chainIndex n') (i := (n - m).toNat) (i' := m')
          (by show n' - (((n - m).toNat : ℕ) : ℤ) = m'; omega)).inv :=
      HomologicalComplex.extendMap_f β (chainIndex n') _
    rw [regradeShift_eq g n n' m m' e (n - m).toNat (by omega),
      regradeShift_eq g' n n' m m' e (n - m).toNat (by omega), hα, hβ]
    simp only [ModuleCat.comp_apply]
    refine congrArg (D'.extendXIso (chainIndex n') (i := (n - m).toNat) (i' := m')
      (by show n' - (((n - m).toNat : ℕ) : ℤ) = m'; omega)).inv ?_
    refine (congrArg (β.f (n - m).toNat) (iso_hom_inv _ _)).trans ?_
    exact (hc _ _).trans (congrArg (g' (n - m).toNat) (iso_hom_inv _ _).symm)
  · rw [regradeShift_of_lt g _ _ _ _ _ (by omega), regradeShift_of_lt g' _ _ _ _ _ (by omega)]
    simp only [LinearMap.zero_apply, map_zero]

end Regrade

/-! ## Lines and linearity in the weight -/

/-- An additive family of linear maps indexed by an orientation line, extended to the base change
of the line. -/
def liftLine {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {L : Type} [AddCommGroup L] (φ : L →+ (M →ₗ[R] N)) : M ⊗[R] (R ⊗[ℤ] L) →ₗ[R] N :=
  TensorProduct.lift (LinearMap.flip (LinearMap.liftBaseChange R φ.toIntLinearMap))

theorem liftLine_tmul {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {L : Type} [AddCommGroup L] (φ : L →+ (M →ₗ[R] N)) (m : M) (r : R) (l : L) :
    liftLine φ (m ⊗ₜ[R] (r ⊗ₜ[ℤ] l)) = r • φ l m := by
  simp [liftLine, LinearMap.liftBaseChange_tmul]

/-- Linear maps on `M ⊗ (R ⊗ L)` agree when they agree on `m ⊗ (1 ⊗ l)`. -/
theorem line_ext {M N : Type} [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N]
    {L : Type} [AddCommGroup L] {u v : M ⊗[R] (R ⊗[ℤ] L) →ₗ[R] N}
    (h : ∀ (m : M) (l : L), u (m ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] l)) = v (m ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] l))) :
    u = v := by
  refine TensorProduct.ext' fun m z => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | tmul r l =>
    have e : m ⊗ₜ[R] (r ⊗ₜ[ℤ] l) = r • (m ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] l)) := by
      rw [← TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul, h]
  | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]

/-! ## Linearity of the weighted chain maps -/

theorem weightChain_add (c c' e : Y → R) (hc : IsLocallyConstant c) (hc' : IsLocallyConstant c')
    (he : IsLocallyConstant e) (h : ∀ y, e y = c y + c' y) :
    weightChain e he = weightChain c hc + weightChain c' hc' := by
  apply HomologicalComplex.hom_ext
  intro k
  rw [HomologicalComplex.add_f_apply]
  apply ModuleCat.hom_ext
  refine Finsupp.lhom_ext fun σ b => ?_
  change (weightAt e k).hom (Finsupp.single σ b) =
    (weightAt c k).hom (Finsupp.single σ b) + (weightAt c' k).hom (Finsupp.single σ b)
  rw [weightAt_single, weightAt_single, weightAt_single, h, mul_add, Finsupp.single_add]

theorem weightPair_add (A : Set Y) (c c' e : Y → R) (hc : IsLocallyConstant c)
    (hc' : IsLocallyConstant c') (he : IsLocallyConstant e) (h : ∀ y, e y = c y + c' y) :
    weightPair A e he = weightPair A c hc + weightPair A c' hc' := by
  rw [← cancel_epi (HA.singularPairProj R A), Preadditive.comp_add, weightPair_proj,
    weightPair_proj, weightPair_proj, weightChain_add c c' e hc hc' he h, Preadditive.add_comp]

theorem weightedPush_add (A : Set Y) (B : Set Z) (f : C(Y,Z)) (hf : Set.MapsTo f A B)
    (c c' e : Y → R) (hc : IsLocallyConstant c) (hc' : IsLocallyConstant c')
    (he : IsLocallyConstant e) (h : ∀ y, e y = c y + c' y) :
    weightedPush A B f hf e he = weightedPush A B f hf c hc + weightedPush A B f hf c' hc' := by
  unfold weightedPush
  rw [weightPair_add A c c' e hc hc' he h, Preadditive.add_comp]

theorem smul_inl_comp_add {M A B : Type} [AddCommGroup M] [Module R M] [AddCommGroup A]
    [Module R A] [AddCommGroup B] [Module R B] (r : R) (f g c : M →ₗ[R] A) (x : M)
    (h : c x = f x + g x) :
    (r • (LinearMap.inl R A B).comp c) x =
      (r • (LinearMap.inl R A B).comp f) x + (r • (LinearMap.inl R A B).comp g) x := by
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, h, map_add, smul_add]

theorem shiftSign_add_nat (i : ℤ) (p : ℕ) :
    HA.shiftSign R (i + (p : ℤ)) = HA.shiftSign R i * (-1 : R) ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.cast_succ, ← add_assoc, HA.shiftSign_succ, ih, pow_succ]
    ring

section Homotopy
variable {T : Type} [PartialOrder T] [Fintype T] {F G : HA.Diagram R T}

/-- A componentwise map of degree `k` which commutes with the differentials up to a map of degree
`k + 1` commutes with the total differentials up to the induced map of total terms. -/
theorem flagShift_flagD_homotopy (k : ℤ)
    (f : ∀ (a b : T) (h : a ≤ b) (m m' : ℤ), m' = m + k →
      ((F.obj a b h).X m →ₗ[R] (G.obj a b h).X m'))
    (g : ∀ (a b : T) (h : a ≤ b) (m m' : ℤ), m' = m + (k+1) →
      ((F.obj a b h).X m →ₗ[R] (G.obj a b h).X m'))
    (hd : ∀ (a b : T) (h : a ≤ b) (m m' m1 m1' : ℤ) (e : m' = m + k) (e1 : m1' = m1 + k)
      (e2 : m1' = m + (k+1)) (_ : m1 = m + 1) (x : (F.obj a b h).X m),
      (G.obj a b h).d m' m1' (f a b h m m' e x) =
        f a b h m1 m1' e1 ((F.obj a b h).d m m1 x) + HA.shiftSign R m • g a b h m m1' e2 x)
    (hm : ∀ (a b c e : T) (h : a ≤ b) (i : c ≤ e) (l : a ≤ c) (r : e ≤ b) (m m' : ℤ)
      (em : m' = m + k) (x : (F.obj a b h).X m),
      (G.map h i l r).f m' (f a b h m m' em x) = f c e i m m' em ((F.map h i l r).f m x))
    (q q' q1 q1' : ℤ) (hq : q' = q + k) (hq1 : q1 = q + 1) (hq1' : q1' = q' + 1)
    (x : HA.flagSum F q) :
    HA.flagD G q' (flagShift F G k f q q' hq x) =
      flagShift F G k f (q+1) (q'+1) (by omega) (HA.flagD F q x) +
        HA.shiftSign R q • flagShift F G (k+1) g q (q'+1) (by omega) x := by
  have key : (HA.flagD G q').comp (flagShift F G k f q q' hq) =
      (flagShift F G k f (q+1) (q'+1) (by omega)).comp (HA.flagD F q) +
        HA.shiftSign R q • flagShift F G (k+1) g q (q'+1) (by omega) := by
    refine flagSum_linearMap_ext fun p σ y => ?_
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    simp only [HA.flagD, LinearMap.add_apply, map_add]
    refine (congrArg (· + HA.flagVer G q' (flagShift F G k f q q' hq
      (HA.flagSumIn F p q (HA.flagIn F p (q + (p : ℤ)) σ y))))
      (flagShift_flagHor k f hm q q' (q+1) (q'+1) hq rfl rfl _)).trans ?_
    refine Eq.trans ?_ (add_assoc _ _ _).symm
    refine congrArg _ ?_
    rw [flagShift_in, flagShift_in, HA.flagVer_in, HA.flagVer_in, HA.flagInternal_in,
      HA.flagInternal_in, map_smul, flagShift_in]
    have e := hd _ _ (σ.monotone (Fin.zero_le (Fin.last p))) (q + (p : ℤ)) (q' + (p : ℤ))
      (q + 1 + (p : ℤ)) (q' + 1 + (p : ℤ)) (by omega) (by omega) (by omega) (by omega) y
    refine (congrArg (fun z => ((-1 : R) ^ p) •
      HA.flagSumIn G p (q'+1) (HA.flagIn G p (q'+1+(p:ℤ)) σ z)) e).trans ?_
    have hs : ((-1 : R) ^ p) * HA.shiftSign R (q + (p : ℤ)) = HA.shiftSign R q := by
      rw [shiftSign_add_nat, mul_left_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
    simp only [map_add, map_smul, smul_add, smul_smul, hs]
    rfl
  exact LinearMap.congr_fun key x

end Homotopy

end ImplicitAtlas.Full.VA.StratumTotal
end
