import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.VA.GlobalObstructionPush.RawPush
import ImplicitAtlas.Impl.Full.VA.TwistedPartial.Projection
import ImplicitAtlas.Impl.Full.VA.VirtualPresheaves.Diagrams
import ImplicitAtlas.Impl.Full.DR.ProjectiveModels.Basic

/-! # Virtual cochains of a disjoint union (Pardon, Lemma 5.2.3)

The deformation spaces of `A ⊔ B` are the disjoint unions of those of `A` and of `B`, so the
relative chains split.  The splitting is equivariant and natural in the interval, hence passes to
the invariant chains, to the homotopy colimit, and is compatible with (4.2.12). -/
open CategoryTheory CategoryTheory.Limits Topology
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.Naturality

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Binary splittings -/

structure Split {V : Type*} [Category V] [Preadditive V] {K1 K2 K : V}
    (i1 : K1 ⟶ K) (i2 : K2 ⟶ K) (p1 : K ⟶ K1) (p2 : K ⟶ K2) : Prop where
  h11 : i1 ≫ p1 = 𝟙 K1
  h12 : i1 ≫ p2 = 0
  h21 : i2 ≫ p1 = 0
  h22 : i2 ≫ p2 = 𝟙 K2
  sum : p1 ≫ i1 + p2 ≫ i2 = 𝟙 K

namespace Split

variable {V : Type*} [Category V] [Preadditive V] {K1 K2 K L1 L2 L : V}
  {i1 : K1 ⟶ K} {i2 : K2 ⟶ K} {p1 : K ⟶ K1} {p2 : K ⟶ K2}
  {j1 : L1 ⟶ L} {j2 : L2 ⟶ L} {q1 : L ⟶ L1} {q2 : L ⟶ L2}

theorem natural (s : Split i1 i2 p1 p2) (t : Split j1 j2 q1 q2) (f1 : K1 ⟶ L1) (f2 : K2 ⟶ L2)
    (f : K ⟶ L) (e1 : i1 ≫ f = f1 ≫ j1) (e2 : i2 ≫ f = f2 ≫ j2) :
    f ≫ q1 = p1 ≫ f1 ∧ f ≫ q2 = p2 ≫ f2 := by
  have key : f = p1 ≫ f1 ≫ j1 + p2 ≫ f2 ≫ j2 := by
    calc f = (p1 ≫ i1 + p2 ≫ i2) ≫ f := by rw [s.sum, Category.id_comp]
      _ = p1 ≫ f1 ≫ j1 + p2 ≫ f2 ≫ j2 := by
        rw [Preadditive.add_comp, Category.assoc, Category.assoc, e1, e2]
  constructor
  · conv_lhs => rw [key]
    rw [Preadditive.add_comp]
    simp only [Category.assoc, t.h11, t.h21, comp_zero, add_zero, Category.comp_id]
  · conv_lhs => rw [key]
    rw [Preadditive.add_comp]
    simp only [Category.assoc, t.h12, t.h22, comp_zero, zero_add, Category.comp_id]

theorem map {W : Type*} [Category W] [Preadditive W] (s : Split i1 i2 p1 p2) (F : V ⥤ W)
    [F.Additive] : Split (F.map i1) (F.map i2) (F.map p1) (F.map p2) where
  h11 := by rw [← F.map_comp, s.h11, F.map_id]
  h12 := by rw [← F.map_comp, s.h12, F.map_zero]
  h21 := by rw [← F.map_comp, s.h21, F.map_zero]
  h22 := by rw [← F.map_comp, s.h22, F.map_id]
  sum := by rw [← F.map_comp, ← F.map_comp, ← F.map_add, s.sum, F.map_id]

end Split

theorem split_bijective_module {R : Type} [CommRing R] {M1 M2 M : ModuleCat.{0} R}
    {i1 : M1 ⟶ M} {i2 : M2 ⟶ M} {p1 : M ⟶ M1} {p2 : M ⟶ M2} (s : Split i1 i2 p1 p2) :
    Function.Bijective fun x => (p1 x, p2 x) := by
  have e11 : ∀ a, p1 (i1 a) = a := fun a => ConcreteCategory.congr_hom s.h11 a
  have e12 : ∀ a, p2 (i1 a) = 0 := fun a => ConcreteCategory.congr_hom s.h12 a
  have e21 : ∀ b, p1 (i2 b) = 0 := fun b => ConcreteCategory.congr_hom s.h21 b
  have e22 : ∀ b, p2 (i2 b) = b := fun b => ConcreteCategory.congr_hom s.h22 b
  have es : ∀ x, i1 (p1 x) + i2 (p2 x) = x := fun x => ConcreteCategory.congr_hom s.sum x
  constructor
  · intro x y hxy
    have h1 : p1 x = p1 y := congrArg Prod.fst hxy
    have h2 : p2 x = p2 y := congrArg Prod.snd hxy
    rw [← es x, ← es y, h1, h2]
  · rintro ⟨a, b⟩
    refine ⟨i1 a + i2 b, ?_⟩
    simp only [map_add, e11, e12, e21, e22, add_zero, zero_add]

theorem split_of_bijective {R : Type} [CommRing R] {K1 K2 K : ChainComplex (ModuleCat.{0} R) ℕ}
    (i1 : K1 ⟶ K) (i2 : K2 ⟶ K)
    (hb : ∀ n, Function.Bijective (LinearMap.coprod (i1.f n).hom (i2.f n).hom)) :
    ∃ (p1 : K ⟶ K1) (p2 : K ⟶ K2), Split i1 i2 p1 p2 := by
  let e := fun n => LinearEquiv.ofBijective (LinearMap.coprod (i1.f n).hom (i2.f n).hom) (hb n)
  have he : ∀ (n : ℕ) (a : K1.X n) (b : K2.X n), e n (a, b) = i1.f n a + i2.f n b :=
    fun n a b => rfl
  have hd : ∀ (i j : ℕ) (x : K.X i), (e j).symm ((K.d i j).hom x) =
      ((K1.d i j).hom ((e i).symm x).1, (K2.d i j).hom ((e i).symm x).2) := by
    intro i j x
    apply (e j).injective
    rw [(e j).apply_symm_apply, he]
    have hx : i1.f i ((e i).symm x).1 + i2.f i ((e i).symm x).2 = x := (e i).apply_symm_apply x
    conv_lhs => rw [← hx]
    rw [map_add]
    exact congrArg₂ (· + ·) (ConcreteCategory.congr_hom (i1.comm i j) _)
      (ConcreteCategory.congr_hom (i2.comm i j) _)
  let p1 : K ⟶ K1 :=
    { f := fun n => ModuleCat.ofHom (LinearMap.fst R _ _ ∘ₗ (e n).symm.toLinearMap)
      comm' := fun i j _ => by
        refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        exact (congrArg Prod.fst (hd i j x)).symm }
  let p2 : K ⟶ K2 :=
    { f := fun n => ModuleCat.ofHom (LinearMap.snd R _ _ ∘ₗ (e n).symm.toLinearMap)
      comm' := fun i j _ => by
        refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        exact (congrArg Prod.snd (hd i j x)).symm }
  have h1 : ∀ (n : ℕ) (a : K1.X n), (e n).symm (i1.f n a) = (a, 0) := by
    intro n a
    apply (e n).injective
    rw [(e n).apply_symm_apply, he, map_zero, add_zero]
  have h2 : ∀ (n : ℕ) (b : K2.X n), (e n).symm (i2.f n b) = (0, b) := by
    intro n b
    apply (e n).injective
    rw [(e n).apply_symm_apply, he, map_zero, zero_add]
  refine ⟨p1, p2, ?_, ?_, ?_, ?_, ?_⟩
  · refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    exact congrArg Prod.fst (h1 n a)
  · refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    exact congrArg Prod.snd (h1 n a)
  · refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    exact congrArg Prod.fst (h2 n a)
  · refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    exact congrArg Prod.snd (h2 n a)
  · refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact (e n).apply_symm_apply x

/-! ## Relative chains of a disjoint union -/

section Pair
variable {R : Type} [CommRing R] {Z1 Z2 Z : Type} [TopologicalSpace Z1] [TopologicalSpace Z2]
  [TopologicalSpace Z]

def simplexMap (n : ℕ) (f : stdSimplex ℝ (Fin (n+1))) : HA.stdSimplex n :=
  (⟨fun i => (f.1 i).toNNReal, by
    change ∑ i : Fin (n+1), (f.1 i).toNNReal = 1
    apply NNReal.coe_injective
    rw [NNReal.coe_sum, NNReal.coe_one]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) f.2.2
    exact Real.coe_toNNReal _ (f.2.1 i)⟩ : (SimplexCategory.mk n).toTopObj)

instance preconnected_simplex (n : ℕ) : PreconnectedSpace (HA.stdSimplex n) := by
  have hg : Continuous (simplexMap n) := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact continuous_real_toNNReal.comp ((continuous_apply i).comp continuous_subtype_val)
  have hs : Function.Surjective (simplexMap n) := by
    intro u
    have hu : (∑ i : Fin (n+1), ((u.val i : NNReal) : ℝ)) = 1 := by
      rw [← NNReal.coe_sum]
      exact_mod_cast u.property
    refine ⟨⟨fun i => ((u.val i : NNReal) : ℝ), fun i => NNReal.coe_nonneg _, hu⟩, ?_⟩
    apply Subtype.ext
    funext i
    exact Real.toNNReal_coe
  haveI : PreconnectedSpace (stdSimplex ℝ (Fin (n+1))) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (n+1))).isPreconnected
  exact hs.denseRange.preconnectedSpace hg

theorem simplex_nonempty (n : ℕ) : Nonempty (HA.stdSimplex n) :=
  ⟨simplexMap n ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩⟩

theorem chain_single (f : C(Z1, Z)) (n : ℕ) (σ : C(HA.stdSimplex n, Z1)) (r : R) :
    ((((HA.singularFunctor R).map (X := TopCat.of Z1) (Y := TopCat.of Z) f).f n).hom
      (Finsupp.single σ r) : C(HA.stdSimplex n, Z) →₀ R) = Finsupp.single (f.comp σ) r := by
  unfold HA.singularFunctor
  try simp only [AlgebraicTopology.AlternatingFaceMapComplex.map_f]
  show Finsupp.lmapDomain R R _ (Finsupp.single σ r) = _
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rfl

theorem chain_map (f : C(Z1, Z)) (n : ℕ) (c : C(HA.stdSimplex n, Z1) →₀ R) :
    ((((HA.singularFunctor R).map (X := TopCat.of Z1) (Y := TopCat.of Z) f).f n).hom
      c : C(HA.stdSimplex n, Z) →₀ R) = Finsupp.mapDomain (fun σ => f.comp σ) c := by
  induction c using Finsupp.induction_linear with
  | h0 =>
    rw [Finsupp.mapDomain_zero]
    exact map_zero (((HA.singularFunctor R).map (X := TopCat.of Z1) (Y := TopCat.of Z) f).f n).hom
  | hadd a b ha hb =>
    rw [Finsupp.mapDomain_add, ← ha, ← hb]
    exact map_add (((HA.singularFunctor R).map (X := TopCat.of Z1) (Y := TopCat.of Z) f).f n).hom a b
  | hsingle σ r => rw [Finsupp.mapDomain_single, chain_single]

/-- Simplices in the support of a chain of a subspace lie in the subspace. -/
theorem support_of_subspace (S : Set Z) (n : ℕ) (c : C(HA.stdSimplex n, Z) →₀ R)
    (hc : c ∈ LinearMap.range ((HA.subspaceChain R S).f n).hom) :
    ∀ τ ∈ c.support, ∀ u, τ u ∈ S := by
  classical
  obtain ⟨z0, rfl⟩ := hc
  let z : C(HA.stdSimplex n, ↥S) →₀ R := z0
  have e : ((((HA.subspaceChain R S).f n).hom z0) : C(HA.stdSimplex n, Z) →₀ R) =
      Finsupp.mapDomain (fun σ : C(HA.stdSimplex n, ↥S) =>
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, Z)).comp σ) z :=
    chain_map (R := R) (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, Z)) n z
  intro τ hτ u
  have hτ' : τ ∈ (Finsupp.mapDomain (fun σ : C(HA.stdSimplex n, ↥S) =>
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, Z)).comp σ) z).support :=
    (congrArg (fun w : C(HA.stdSimplex n, Z) →₀ R => τ ∈ w.support) e).mp hτ
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hτ')
  exact (σ u).2

theorem pair_surj (S : Set Z) (n : ℕ) (x : (HA.singularPair R S).X n) :
    ∃ c : C(HA.stdSimplex n, Z) →₀ R, ((HA.singularPairProj R S).f n).hom c = x :=
  HA.singularPairProj_surjective R S n x

theorem pair_single (S : Set Z) (n : ℕ) (c : C(HA.stdSimplex n, Z) →₀ R)
    (hc : ∀ τ ∈ c.support, ∀ u, τ u ∈ S) :
    (((HA.singularPairProj R S).f n).hom c : (HA.singularPair R S).X n) = 0 := by
  have key : (((HA.singularPairProj R S).f n).hom (c.sum Finsupp.single) :
      (HA.singularPair R S).X n) = 0 := by
    rw [Finsupp.sum]
    refine Eq.trans (map_sum ((HA.singularPairProj R S).f n).hom _ _) ?_
    exact Finset.sum_eq_zero fun τ hτ =>
      HA.singularPairProj_single_of_mem R S n τ (hc τ hτ) (c τ)
  rwa [Finsupp.sum_single] at key

theorem pair_natural (S : Set Z1) (T : Set Z) (f : C(Z1, Z)) (hf : Set.MapsTo f S T) (n : ℕ)
    (c : C(HA.stdSimplex n, Z1) →₀ R) :
    (((HA.pairMap R S T f hf).f n).hom (((HA.singularPairProj R S).f n).hom c) :
        (HA.singularPair R T).X n) =
      ((HA.singularPairProj R T).f n).hom
        (Finsupp.mapDomain (fun σ => f.comp σ) c) := by
  have h1 := congrArg (fun u : (HA.singularFunctor R).obj (TopCat.of Z1) ⟶ HA.singularPair R T =>
    (u.f n).hom c) (HA.pairMap_proj R S T f hf)
  refine h1.trans ?_
  exact congrArg (fun t => ((HA.singularPairProj R T).f n).hom t) (chain_map (R := R) f n c)

theorem pair_bijective (j1 : C(Z1, Z)) (j2 : C(Z2, Z)) (e1 : IsEmbedding j1)
    (e2 : IsEmbedding j2) (o1 : IsOpen (Set.range j1)) (o2 : IsOpen (Set.range j2))
    (dj : Disjoint (Set.range j1) (Set.range j2)) (cv : Set.range j1 ∪ Set.range j2 = Set.univ)
    (S1 : Set Z1) (S2 : Set Z2) (S : Set Z) (h1 : ∀ z, j1 z ∈ S ↔ z ∈ S1)
    (h2 : ∀ z, j2 z ∈ S ↔ z ∈ S2) (m1 : Set.MapsTo j1 S1 S) (m2 : Set.MapsTo j2 S2 S) (n : ℕ) :
    Function.Bijective (LinearMap.coprod ((HA.pairMap R S1 S j1 m1).f n).hom
      ((HA.pairMap R S2 S j2 m2).f n).hom) := by
  classical
  haveI := simplex_nonempty n
  set L := LinearMap.coprod ((HA.pairMap R S1 S j1 m1).f n).hom
      ((HA.pairMap R S2 S j2 m2).f n).hom with hL
  have lift : ∀ {W : Type} [TopologicalSpace W] (j : C(W, Z)), IsEmbedding j →
      ∀ σ : C(HA.stdSimplex n, Z), Set.range σ ⊆ Set.range j →
      ∃ τ : C(HA.stdSimplex n, W), j.comp τ = σ := by
    intro W _ j ej σ hσ
    let h := Homeomorph.ofIsEmbedding j ej
    refine ⟨⟨fun u => h.symm ⟨σ u, hσ ⟨u, rfl⟩⟩, h.symm.continuous.comp
      (σ.continuous.subtype_mk _)⟩, ?_⟩
    refine ContinuousMap.ext fun u => ?_
    exact congrArg Subtype.val (h.apply_symm_apply ⟨σ u, hσ ⟨u, rfl⟩⟩)
  have inj1 : Function.Injective (fun σ : C(HA.stdSimplex n, Z1) => j1.comp σ) := by
    intro a b hab
    refine ContinuousMap.ext fun u => e1.injective ?_
    exact congrArg (fun k : C(HA.stdSimplex n, Z) => k u) hab
  have inj2 : Function.Injective (fun σ : C(HA.stdSimplex n, Z2) => j2.comp σ) := by
    intro a b hab
    refine ContinuousMap.ext fun u => e2.injective ?_
    exact congrArg (fun k : C(HA.stdSimplex n, Z) => k u) hab
  have ne12 : ∀ (a : C(HA.stdSimplex n, Z1)) (b : C(HA.stdSimplex n, Z2)),
      j1.comp a ≠ j2.comp b := by
    intro a b hab
    obtain ⟨u⟩ := (inferInstance : Nonempty (HA.stdSimplex n))
    have h : j1 (a u) = j2 (b u) := congrArg (fun k : C(HA.stdSimplex n, Z) => k u) hab
    exact Set.disjoint_left.mp dj ⟨a u, rfl⟩ ⟨b u, h.symm⟩
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x1, x2⟩ hx
    obtain ⟨c1, rfl⟩ := pair_surj S1 n x1
    obtain ⟨c2, rfl⟩ := pair_surj S2 n x2
    change (((HA.pairMap R S1 S j1 m1).f n).hom (((HA.singularPairProj R S1).f n).hom c1) +
      ((HA.pairMap R S2 S j2 m2).f n).hom (((HA.singularPairProj R S2).f n).hom c2) :
        (HA.singularPair R S).X n) = 0 at hx
    rw [pair_natural, pair_natural] at hx
    set d1 := Finsupp.mapDomain (fun σ => j1.comp σ) c1 with hd1
    set d2 := Finsupp.mapDomain (fun σ => j2.comp σ) c2 with hd2
    have hker : d1 + d2 ∈ LinearMap.range ((HA.subspaceChain R S).f n).hom := by
      refine (SetLike.ext_iff.mp (HA.singularPairProj_ker_eq_range R S n) (d1 + d2)).mp ?_
      refine LinearMap.mem_ker.mpr ?_
      exact Eq.trans (map_add ((HA.singularPairProj R S).f n).hom d1 d2) hx
    have hsupp := support_of_subspace (R := R) S n (d1 + d2) hker
    have z2 : ∀ a : C(HA.stdSimplex n, Z1), d2 (j1.comp a) = 0 := by
      intro a
      refine Finsupp.mapDomain_notin_range _ _ fun ⟨b, hb⟩ => ?_
      exact ne12 a b hb.symm
    have z1 : ∀ b : C(HA.stdSimplex n, Z2), d1 (j2.comp b) = 0 := by
      intro b
      refine Finsupp.mapDomain_notin_range _ _ fun ⟨a, ha⟩ => ?_
      exact ne12 a b ha
    have s1 : ∀ τ ∈ c1.support, ∀ u, τ u ∈ S1 := by
      intro τ hτ u
      refine (h1 _).mp (hsupp (j1.comp τ) ?_ u)
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, z2, add_zero, hd1,
        Finsupp.mapDomain_apply inj1]
      exact Finsupp.mem_support_iff.mp hτ
    have s2 : ∀ τ ∈ c2.support, ∀ u, τ u ∈ S2 := by
      intro τ hτ u
      refine (h2 _).mp (hsupp (j2.comp τ) ?_ u)
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, z1, zero_add, hd2,
        Finsupp.mapDomain_apply inj2]
      exact Finsupp.mem_support_iff.mp hτ
    exact Prod.ext (pair_single S1 n c1 s1) (pair_single S2 n c2 s2)
  · intro x
    obtain ⟨c, rfl⟩ := pair_surj S n x
    change (((HA.singularPairProj R S).f n).hom c : (HA.singularPair R S).X n) ∈
      LinearMap.range L
    induction c using Finsupp.induction_linear with
    | h0 =>
      rw [show (((HA.singularPairProj R S).f n).hom (0 : C(HA.stdSimplex n, Z) →₀ R) :
        (HA.singularPair R S).X n) = 0 from map_zero ((HA.singularPairProj R S).f n).hom]
      exact zero_mem _
    | hadd a b ha hb =>
      rw [show (((HA.singularPairProj R S).f n).hom (a + b) : (HA.singularPair R S).X n) =
        ((HA.singularPairProj R S).f n).hom a + ((HA.singularPairProj R S).f n).hom b from
        map_add ((HA.singularPairProj R S).f n).hom a b]
      exact add_mem ha hb
    | hsingle σ r =>
      have hr : _root_.IsPreconnected (Set.range σ) := isPreconnected_range σ.continuous
      have hsub : Set.range σ ⊆ Set.range j1 ∨ Set.range σ ⊆ Set.range j2 :=
        hr.subset_or_subset o1 o2 dj (by rw [cv]; exact Set.subset_univ _)
      rcases hsub with h | h
      · obtain ⟨τ, hτ⟩ := lift j1 e1 σ h
        refine ⟨(((HA.singularPairProj R S1).f n).hom (Finsupp.single τ r), 0), ?_⟩
        rw [hL, LinearMap.coprod_apply, map_zero, add_zero, pair_natural,
          Finsupp.mapDomain_single, hτ]
      · obtain ⟨τ, hτ⟩ := lift j2 e2 σ h
        refine ⟨(0, ((HA.singularPairProj R S2).f n).hom (Finsupp.single τ r)), ?_⟩
        rw [hL, LinearMap.coprod_apply, map_zero, zero_add, pair_natural,
          Finsupp.mapDomain_single, hτ]

end Pair

/-! ## The deformation spaces of a subatlas of a disjoint union -/

/-- An open and closed piece of an atlas over the same labels. -/
structure PreEmb {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {ι : Type}
    [DecidableEq ι] {lab : GA.Labels.{0,0} ι} (P : GA.PreAtlas X lab) (S : GA.PreAtlas Z lab) where
  f : ∀ J : Finset ι, P.charts.space J → S.charts.space J
  emb : ∀ J, IsEmbedding (f J)
  opn : ∀ J, IsOpen (Set.range (f J))
  reg : ∀ J z, f J z ∈ S.charts.reg J ↔ z ∈ P.charts.reg J
  coord : ∀ (J : Finset ι) (a : ↥J) z, S.charts.coord J a (f J z) = P.charts.coord J a z
  act : ∀ J g z, S.charts.act J g (f J z) = f J (P.charts.act J g z)
  foot : ∀ (I J : Finset ι) z y', GA.Foot S.transitions I J (f J z) y' ↔
    ∃ y, y' = f I y ∧ GA.Foot P.transitions I J z y

namespace PreEmb

variable {X Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Z]
  [CompactSpace Z] [T2Space Z] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  {lab : GA.Labels.{0,0} ι} {P : GA.PreAtlas X lab} {S : GA.PreAtlas Z lab} (E : PreEmb P S)
  (hP : P.Valid d) (hS : S.Valid d)

theorem mem_iff (I J : Finset ι)
    (p : GA.E lab Finset.univ × (ι → ℝ) × P.charts.space J) :
    (show GA.E lab Finset.univ × (ι → ℝ) × S.charts.space J from (p.1, p.2.1, E.f J p.2.2)) ∈
        VA.deform (GA.Atlas.ofPre S hS) I J ↔
      p ∈ VA.deform (GA.Atlas.ofPre P hP) I J := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, y', hy', hf⟩
    obtain ⟨y, rfl, hy⟩ := (E.foot _ _ _ _).mp hf
    refine ⟨h1, (E.reg _ _).mp h2, h3, h4, fun a => ?_, y, (E.reg _ _).mp hy', hy⟩
    exact (E.coord J a p.2.2).symm.trans (h5 a)
  · rintro ⟨h1, h2, h3, h4, h5, y, hy, hf⟩
    refine ⟨h1, (E.reg _ _).mpr h2, h3, h4, fun a => ?_, E.f _ y, (E.reg _ _).mpr hy,
      (E.foot _ _ _ _).mpr ⟨y, rfl, hf⟩⟩
    exact (E.coord J a p.2.2).trans (h5 a)

/-- The induced map of deformation spaces. -/
def deform (I J : Finset ι) :
    C(↥(VA.deform (GA.Atlas.ofPre P hP) I J), ↥(VA.deform (GA.Atlas.ofPre S hS) I J)) where
  toFun p := ⟨(p.val.1, p.val.2.1, E.f J p.val.2.2), (E.mem_iff hP hS I J p.val).mpr p.property⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_fst.comp continuous_subtype_val).prod_mk
      ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prod_mk
        ((E.emb J).continuous.comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))

theorem deform_embedding (I J : Finset ι) : IsEmbedding (E.deform hP hS I J) := by
  have h : IsEmbedding (Prod.map (id : GA.E lab Finset.univ → _)
      (Prod.map (id : (ι → ℝ) → _) (E.f J))) :=
    IsEmbedding.id.prodMap (IsEmbedding.id.prodMap (E.emb J))
  exact IsEmbedding.of_comp (E.deform hP hS I J).continuous continuous_subtype_val
    (h.comp IsEmbedding.subtypeVal)

theorem deform_range (I J : Finset ι) : Set.range (E.deform hP hS I J) =
    (fun q : ↥(VA.deform (GA.Atlas.ofPre S hS) I J) => q.val.2.2) ⁻¹' Set.range (E.f J) := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.val.2.2, rfl⟩
  · rintro ⟨z, hz⟩
    have hq : (show GA.E lab Finset.univ × (ι → ℝ) × S.charts.space J from
        (q.val.1, q.val.2.1, E.f J z)) = q.val := Prod.ext rfl (Prod.ext rfl hz)
    refine ⟨⟨(q.val.1, q.val.2.1, z), (E.mem_iff hP hS I J (q.val.1, q.val.2.1, z)).mp
      (by rw [hq]; exact q.property)⟩, Subtype.ext hq⟩

theorem deform_open (I J : Finset ι) : IsOpen (Set.range (E.deform hP hS I J)) := by
  rw [E.deform_range]
  exact (E.opn J).preimage (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))

theorem supp_iff (I J : Finset ι) (p : ↥(VA.deform (GA.Atlas.ofPre P hP) I J)) :
    E.deform hP hS I J p ∈ (VA.supp (GA.Atlas.ofPre S hS) I J (VA.fullSupport Z))ᶜ ↔
      p ∈ (VA.supp (GA.Atlas.ofPre P hP) I J (VA.fullSupport X))ᶜ := by
  rw [Set.mem_compl_iff, Set.mem_compl_iff, VA.supp_full_iff, VA.supp_full_iff]
  exact Iff.rfl

theorem deform_map (I J I' J' : Finset ι) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J)
    (p : ↥(VA.deform (GA.Atlas.ofPre P hP) I J)) :
    VA.deformMap (GA.Atlas.ofPre S hS) I J a b c (E.deform hP hS I J p) =
      E.deform hP hS I' J' (VA.deformMap (GA.Atlas.ofPre P hP) I J a b c p) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
  have h1 := VA.deform_foot_proj (GA.Atlas.ofPre S hS) I J a b c (E.deform hP hS I J p)
  have h2 := VA.deform_foot_proj (GA.Atlas.ofPre P hP) I J a b c p
  obtain ⟨y, hy, hf⟩ := (E.foot J' J p.val.2.2 _).mp h1
  change VA.deformProj (GA.Atlas.ofPre S hS) I J a b c (E.deform hP hS I J p) =
    E.f J' (VA.deformProj (GA.Atlas.ofPre P hP) I J a b c p)
  rw [hy, VA.foot_unique (GA.Atlas.ofPre P hP) (K := J') (L := J) hf h2]

theorem deform_act (I J : Finset ι) (g : GA.Gamma lab Finset.univ)
    (p : ↥(VA.deform (GA.Atlas.ofPre P hP) I J)) :
    VA.deformAct (GA.Atlas.ofPre S hS) I J g (E.deform hP hS I J p) =
      E.deform hP hS I J (VA.deformAct (GA.Atlas.ofPre P hP) I J g p) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
  exact E.act J _ _

variable (R : Type) [CommRing R]

/-- The pushforward of relative chains. -/
def raw (I J : Finset ι) :
    HA.singularPair R (VA.supp (GA.Atlas.ofPre P hP) I J (VA.fullSupport X))ᶜ ⟶
      HA.singularPair R (VA.supp (GA.Atlas.ofPre S hS) I J (VA.fullSupport Z))ᶜ :=
  HA.pairMap R _ _ (E.deform hP hS I J) (fun p hp => (E.supp_iff hP hS I J p).mpr hp)

theorem raw_transfer (I J I' J' : Finset ι) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J) :
    E.raw hP hS R I J ≫ VA.rawTransfer (GA.Atlas.ofPre S hS) R I J a b c (VA.fullSupport Z) =
      VA.rawTransfer (GA.Atlas.ofPre P hP) R I J a b c (VA.fullSupport X) ≫
        E.raw hP hS R I' J' := by
  unfold raw VA.rawTransfer
  rw [HA.pairMap_comp, HA.pairMap_comp]
  exact VA.RelativePartial.pairCongr (fun p => E.deform_map hP hS I J I' J' a b c p)

theorem raw_act (I J : Finset ι) (g : GA.Gamma lab Finset.univ) :
    VA.deformChainAct (GA.Atlas.ofPre P hP) R I J (VA.fullSupport X) g ≫ E.raw hP hS R I J =
      E.raw hP hS R I J ≫ VA.deformChainAct (GA.Atlas.ofPre S hS) R I J (VA.fullSupport Z) g := by
  unfold raw VA.deformChainAct
  rw [HA.pairMap_comp, HA.pairMap_comp]
  exact VA.RelativePartial.pairCongr (fun p => (E.deform_act hP hS I J g p).symm)

theorem raw_obstruction (I J : Finset ι) :
    E.raw hP hS R I J ≫ VA.rawObstruction (GA.Atlas.ofPre S hS) R I J =
      VA.rawObstruction (GA.Atlas.ofPre P hP) R I J := by
  unfold raw VA.rawObstruction
  rw [HA.pairMap_comp]
  exact VA.RelativePartial.pairCongr (fun p => rfl)

/-- The pushforward of the invariant twisted chains. -/
def twisted (I J : Finset ι) :
    VA.twistedChains (GA.Atlas.ofPre P hP) R I J (VA.fullSupport X) ⟶
      VA.twistedChains (GA.Atlas.ofPre S hS) R I J (VA.fullSupport Z) :=
  VA.fixedMap R lab Finset.univ _
    (VA.deformChainAct (GA.Atlas.ofPre P hP) R I J (VA.fullSupport X)) _
    (VA.deformChainAct (GA.Atlas.ofPre S hS) R I J (VA.fullSupport Z)) (E.raw hP hS R I J)
    (E.raw_act hP hS R I J)

theorem twisted_transfer (I J I' J' : Finset ι) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J) :
    E.twisted hP hS R I J ≫
        VA.twistedTransfer (GA.Atlas.ofPre S hS) R I J a b c (VA.fullSupport Z) =
      VA.twistedTransfer (GA.Atlas.ofPre P hP) R I J a b c (VA.fullSupport X) ≫
        E.twisted hP hS R I' J' := by
  unfold twisted VA.twistedTransfer
  exact (VA.fixedMap_comp _ _ _ _ _ _ _ _ _ _ _ _ _).trans
    ((VA.RelativePartial.fixedCongr (E.raw_transfer hP hS R I J I' J' a b c)).trans
      (VA.fixedMap_comp _ _ _ _ _ _ _ _ _ _ _ _ _).symm)

theorem twisted_obstruction (I J : Finset ι) :
    E.twisted hP hS R I J ≫ VA.twistedObstruction (GA.Atlas.ofPre S hS) R I J =
      VA.twistedObstruction (GA.Atlas.ofPre P hP) R I J := by
  unfold twisted VA.twistedObstruction
  exact (VA.fixedMap_comp _ _ _ _ _ _ _ _ _ _ _ _ _).trans
    (VA.RelativePartial.fixedCongr (E.raw_obstruction hP hS R I J))

end PreEmb

/-! ## Splitting of the invariant chains -/

section Fixed
variable {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] (L : GA.Labels.{0,0} ι)
  (I : Finset ι) [Fintype (GA.Gamma L I)]
  {C1 C2 C : ChainComplex (ModuleCat.{0} R) ℕ} {ρ1 : GA.Gamma L I → (C1 ⟶ C1)}
  {ρ2 : GA.Gamma L I → (C2 ⟶ C2)} {ρ : GA.Gamma L I → (C ⟶ C)}
  {i1 : C1 ⟶ C} {i2 : C2 ⟶ C} {p1 : C ⟶ C1} {p2 : C ⟶ C2}

theorem fixed_split (s : Split i1 i2 p1 p2)
    (a1 : ∀ g, ρ1 g ≫ i1 = i1 ≫ ρ g) (a2 : ∀ g, ρ2 g ≫ i2 = i2 ≫ ρ g)
    (b1 : ∀ g, ρ g ≫ p1 = p1 ≫ ρ1 g) (b2 : ∀ g, ρ g ≫ p2 = p2 ≫ ρ2 g) :
    Split (VA.fixedMap R L I C1 ρ1 C ρ i1 a1) (VA.fixedMap R L I C2 ρ2 C ρ i2 a2)
      (VA.fixedMap R L I C ρ C1 ρ1 p1 b1) (VA.fixedMap R L I C ρ C2 ρ2 p2 b2) := by
  have comp : ∀ {D E F : ChainComplex (ModuleCat.{0} R) ℕ}
      {σ : GA.Gamma L I → (D ⟶ D)} {τ : GA.Gamma L I → (E ⟶ E)}
      {υ : GA.Gamma L I → (F ⟶ F)} (f : D ⟶ E) (g : E ⟶ F) (hf : ∀ γ, σ γ ≫ f = f ≫ τ γ)
      (hg : ∀ γ, τ γ ≫ g = g ≫ υ γ) (n : ℕ) (z : (VA.fixedChains R L I D σ).X n),
      VA.fixedVal R L I F υ n ((VA.fixedMap R L I D σ E τ f hf ≫
        VA.fixedMap R L I E τ F υ g hg).f n z) =
      TensorProduct.map ((f ≫ g).f n).hom
        (LinearMap.id (M := Module.Dual R (GA.ObsLine L I R))) (VA.fixedVal R L I D σ n z) := by
    intro D E F σ τ υ f g hf hg n z
    change VA.fixedVal R L I F υ n ((VA.fixedMap R L I E τ F υ g hg).f n
      ((VA.fixedMap R L I D σ E τ f hf).f n z)) = _
    rw [VA.fixedMap_val, VA.fixedMap_val, HomologicalComplex.comp_f, ModuleCat.hom_comp]
    exact (LinearMap.congr_fun (TensorProduct.map_comp (g.f n).hom (f.f n).hom
      (LinearMap.id (M := Module.Dual R (GA.ObsLine L I R))) LinearMap.id) _).symm
  have idm : ∀ {D : ChainComplex (ModuleCat.{0} R) ℕ} (f : D ⟶ D), f = 𝟙 D → ∀ (n : ℕ)
      (v : D.X n ⊗[R] Module.Dual R (GA.ObsLine L I R)),
      TensorProduct.map (f.f n).hom
        (LinearMap.id (M := Module.Dual R (GA.ObsLine L I R))) v = v := by
    intro D f hf n v
    subst hf
    exact LinearMap.congr_fun TensorProduct.map_id v
  have zm : ∀ {D E : ChainComplex (ModuleCat.{0} R) ℕ} (f : D ⟶ E), f = 0 → ∀ (n : ℕ)
      (v : D.X n ⊗[R] Module.Dual R (GA.ObsLine L I R)),
      TensorProduct.map (f.f n).hom
        (LinearMap.id (M := Module.Dual R (GA.ObsLine L I R))) v = 0 := by
    intro D E f hf n v
    subst hf
    rw [HomologicalComplex.zero_f, ModuleCat.hom_zero, TensorProduct.map_zero_left,
      LinearMap.zero_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    apply VA.fixedVal_injective R L I C1 ρ1 n
    exact (comp i1 p1 a1 b1 n z).trans (idm _ s.h11 n _)
  · refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    apply VA.fixedVal_injective R L I C2 ρ2 n
    exact ((comp i1 p2 a1 b2 n z).trans (zm _ s.h12 n _)).trans
      (map_zero (VA.fixedVal R L I C2 ρ2 n)).symm
  · refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    apply VA.fixedVal_injective R L I C1 ρ1 n
    exact ((comp i2 p1 a2 b1 n z).trans (zm _ s.h21 n _)).trans
      (map_zero (VA.fixedVal R L I C1 ρ1 n)).symm
  · refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    apply VA.fixedVal_injective R L I C2 ρ2 n
    exact (comp i2 p2 a2 b2 n z).trans (idm _ s.h22 n _)
  · refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    apply VA.fixedVal_injective R L I C ρ n
    change VA.fixedVal R L I C ρ n
      ((VA.fixedMap R L I C ρ C1 ρ1 p1 b1 ≫ VA.fixedMap R L I C1 ρ1 C ρ i1 a1).f n z +
        (VA.fixedMap R L I C ρ C2 ρ2 p2 b2 ≫ VA.fixedMap R L I C2 ρ2 C ρ i2 a2).f n z) =
      VA.fixedVal R L I C ρ n z
    rw [map_add, comp p1 i1 b1 a1 n z, comp p2 i2 b2 a2 n z, ← LinearMap.add_apply,
      ← TensorProduct.map_add_left]
    exact idm (p1 ≫ i1 + p2 ≫ i2) s.sum n _

end Fixed

/-! ## Total complexes -/

section Total
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
  {F G : HA.Diagram R (Finset ι)}

theorem totalMap_add_eq (u v w : HA.DiagramHom F G)
    (e : ∀ a b (h : a ≤ b) (m : ℤ) (z : (F.obj a b h).X m),
      (u.app a b h).f m z + (v.app a b h).f m z = (w.app a b h).f m z) :
    HA.totalMap u + HA.totalMap v = HA.totalMap w := by
  refine HomologicalComplex.hom_ext _ _ fun q => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  change (HA.totalMap u).f q x + (HA.totalMap v).f q x = (HA.totalMap w).f q x
  refine VA.flagSum_induction F q (P := fun x =>
    (HA.totalMap u).f q x + (HA.totalMap v).f q x = (HA.totalMap w).f q x) ?_ ?_ ?_ x
  · simp only [map_zero, add_zero]
  · intro x y hx hy
    simp only [map_add, ← hx, ← hy]
    abel
  · intro p σ z
    rw [VA.totalMap_flag, VA.totalMap_flag, VA.totalMap_flag]
    refine (map_add (HA.flagSumIn G p q) _ _).symm.trans (congrArg (HA.flagSumIn G p q) ?_)
    refine (map_add (HA.flagIn G p (q + (p : ℤ)) σ) _ _).symm.trans ?_
    exact congrArg (HA.flagIn G p (q + (p : ℤ)) σ) (e _ _ _ _ z)

theorem totalMap_eq_zero (u : HA.DiagramHom F G)
    (e : ∀ a b (h : a ≤ b) (m : ℤ) (z : (F.obj a b h).X m), (u.app a b h).f m z = 0) :
    HA.totalMap u = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun q => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  change (HA.totalMap u).f q x = 0
  refine VA.flagSum_induction F q (P := fun x => (HA.totalMap u).f q x = 0) ?_ ?_ ?_ x
  · simp only [map_zero]
  · intro x y hx hy
    simp only [map_add, hx, hy, add_zero]
  · intro p σ z
    rw [VA.totalMap_flag]
    have h0 : (u.app (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).f (q + (p : ℤ)) z = 0 :=
      e _ _ _ _ z
    rw [h0, map_zero, map_zero]

end Total

/-! ## The disjoint union -/

section Union
variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {ι : Type} [DecidableEq ι] {lab : GA.Labels.{0,0} ι}
  (P : GA.PreAtlas X lab) (Q : GA.PreAtlas Y lab)

def embLeft : PreEmb P (P.union Q) where
  f _ := Sum.inl
  emb _ := IsEmbedding.inl
  opn _ := isOpen_range_inl
  reg _ _ := Iff.rfl
  coord _ _ _ := rfl
  act _ _ _ := rfl
  foot I J z y' := by
    constructor
    · rintro ⟨h, hz, e⟩
      exact ⟨(P.transitions.psi I J h ⟨z, hz⟩).val, e.symm, h, hz, rfl⟩
    · rintro ⟨y, rfl, h, hz, e⟩
      exact ⟨h, hz, congrArg Sum.inl e⟩

def embRight : PreEmb Q (P.union Q) where
  f _ := Sum.inr
  emb _ := IsEmbedding.inr
  opn _ := isOpen_range_inr
  reg _ _ := Iff.rfl
  coord _ _ _ := rfl
  act _ _ _ := rfl
  foot I J z y' := by
    constructor
    · rintro ⟨h, hz, e⟩
      exact ⟨(Q.transitions.psi I J h ⟨z, hz⟩).val, e.symm, h, hz, rfl⟩
    · rintro ⟨y, rfl, h, hz, e⟩
      exact ⟨h, hz, congrArg Sum.inr e⟩

end Union

theorem disjoint_union (R : Type) [CommRing R] (ι : Type) [DecidableEq ι] [Fintype ι] (d : ℤ)
    (lab : GA.Labels.{0,0} ι) (X Y : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (P : GA.PreAtlas X lab) (Q : GA.PreAtlas Y lab) (hP : P.Valid d) (hQ : Q.Valid d)
    (hU : (P.union Q).Valid d) (h : GA.UnitsAt lab R) :
    let A := GA.Atlas.ofPre P hP
    let B := GA.Atlas.ofPre Q hQ
    let C := GA.Atlas.ofPre (P.union Q) hU
    ∃ (rA : (VA.virtualRel C R h).obj (VA.fullSupport (X ⊕ Y)) ⟶
          (VA.virtualRel A R h).obj (VA.fullSupport X))
      (rB : (VA.virtualRel C R h).obj (VA.fullSupport (X ⊕ Y)) ⟶
          (VA.virtualRel B R h).obj (VA.fullSupport Y)),
      DR.Homotopic (D := VA.vectorMinus R lab Finset.univ) (VA.virtualPush C R h)
        ((show VA.Offset.translate d
              ((VA.virtualRel C R h).obj (VA.fullSupport (X ⊕ Y))) ⟶
              VA.vectorMinus R lab Finset.univ from
            VA.Offset.translateMap d rA ≫ VA.virtualPush A R h) +
          (show VA.Offset.translate d
              ((VA.virtualRel C R h).obj (VA.fullSupport (X ⊕ Y))) ⟶
              VA.vectorMinus R lab Finset.univ from
            VA.Offset.translateMap d rB ≫ VA.virtualPush B R h)) ∧
      ∀ q : ℤ, Function.Bijective fun x =>
        (HomologicalComplex.homologyMap rA q x, HomologicalComplex.homologyMap rB q x) := by
  classical
  intro A B C
  let E1 := embLeft P Q
  let E2 := embRight P Q
  -- relative chains
  have raw : ∀ I J : Finset ι, ∃ (p1 : HA.singularPair R (VA.supp C I J (VA.fullSupport (X ⊕ Y)))ᶜ ⟶
        HA.singularPair R (VA.supp A I J (VA.fullSupport X))ᶜ)
      (p2 : HA.singularPair R (VA.supp C I J (VA.fullSupport (X ⊕ Y)))ᶜ ⟶
        HA.singularPair R (VA.supp B I J (VA.fullSupport Y))ᶜ),
      Split (E1.raw hP hU R I J) (E2.raw hQ hU R I J) p1 p2 := by
    intro I J
    refine split_of_bijective _ _ fun n => ?_
    refine pair_bijective (E1.deform hP hU I J) (E2.deform hQ hU I J)
      (E1.deform_embedding hP hU I J) (E2.deform_embedding hQ hU I J)
      (E1.deform_open hP hU I J) (E2.deform_open hQ hU I J) ?_ ?_ _ _ _
      (fun z => E1.supp_iff hP hU I J z) (fun z => E2.supp_iff hQ hU I J z) _ _ n
    · rw [E1.deform_range, E2.deform_range]
      refine Disjoint.preimage _ (Set.disjoint_left.mpr ?_)
      rintro w ⟨a, rfl⟩ ⟨b, hb⟩
      exact Sum.inr_ne_inl hb
    · rw [E1.deform_range, E2.deform_range, ← Set.preimage_union]
      refine Set.eq_univ_of_forall fun q => ?_
      change (q.val.2.2 : P.charts.space J ⊕ Q.charts.space J) ∈
        Set.range (Sum.inl : _ → P.charts.space J ⊕ Q.charts.space J) ∪ Set.range Sum.inr
      rw [Set.range_inl_union_range_inr]
      trivial
  choose p1 p2 sraw using raw
  have act1 : ∀ (I J : Finset ι) (g : GA.Gamma lab Finset.univ),
      VA.deformChainAct C R I J (VA.fullSupport (X ⊕ Y)) g ≫ p1 I J =
        p1 I J ≫ VA.deformChainAct A R I J (VA.fullSupport X) g ∧
      VA.deformChainAct C R I J (VA.fullSupport (X ⊕ Y)) g ≫ p2 I J =
        p2 I J ≫ VA.deformChainAct B R I J (VA.fullSupport Y) g := by
    intro I J g
    exact (sraw I J).natural (sraw I J) _ _ _ (E1.raw_act hP hU R I J g).symm
      (E2.raw_act hQ hU R I J g).symm
  -- invariant chains
  let q1 : ∀ I J : Finset ι, VA.twistedChains C R I J (VA.fullSupport (X ⊕ Y)) ⟶
      VA.twistedChains A R I J (VA.fullSupport X) := fun I J =>
    VA.fixedMap R lab Finset.univ _ (VA.deformChainAct C R I J (VA.fullSupport (X ⊕ Y))) _
      (VA.deformChainAct A R I J (VA.fullSupport X)) (p1 I J) (fun g => (act1 I J g).1)
  let q2 : ∀ I J : Finset ι, VA.twistedChains C R I J (VA.fullSupport (X ⊕ Y)) ⟶
      VA.twistedChains B R I J (VA.fullSupport Y) := fun I J =>
    VA.fixedMap R lab Finset.univ _ (VA.deformChainAct C R I J (VA.fullSupport (X ⊕ Y))) _
      (VA.deformChainAct B R I J (VA.fullSupport Y)) (p2 I J) (fun g => (act1 I J g).2)
  have stw : ∀ I J : Finset ι, Split (E1.twisted hP hU R I J) (E2.twisted hQ hU R I J)
      (q1 I J) (q2 I J) := fun I J =>
    fixed_split lab Finset.univ (sraw I J) (E1.raw_act hP hU R I J) (E2.raw_act hQ hU R I J)
      (fun g => (act1 I J g).1) (fun g => (act1 I J g).2)
  have natq : ∀ (I J I' J' : Finset ι) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J),
      VA.twistedTransfer C R I J a b c (VA.fullSupport (X ⊕ Y)) ≫ q1 I' J' =
        q1 I J ≫ VA.twistedTransfer A R I J a b c (VA.fullSupport X) ∧
      VA.twistedTransfer C R I J a b c (VA.fullSupport (X ⊕ Y)) ≫ q2 I' J' =
        q2 I J ≫ VA.twistedTransfer B R I J a b c (VA.fullSupport Y) := by
    intro I J I' J' a b c
    exact (stw I J).natural (stw I' J') _ _ _ (E1.twisted_transfer hP hU R I J I' J' a b c)
      (E2.twisted_transfer hQ hU R I J I' J' a b c)
  -- diagrams
  let F := HA.regradeFunctor R (d + (GA.dimE lab Finset.univ : ℤ))
  haveI : F.Additive := inferInstanceAs
    ((ImplicitAtlas.chainIndex (d + (GA.dimE lab Finset.univ : ℤ))).extendFunctor
      (ModuleCat.{0} R)).Additive
  have sreg : ∀ I J : Finset ι, Split (F.map (E1.twisted hP hU R I J))
      (F.map (E2.twisted hQ hU R I J)) (F.map (q1 I J)) (F.map (q2 I J)) := fun I J =>
    (stw I J).map F
  let GC := VA.relDiagram C R h (VA.fullSupport (X ⊕ Y))
  let GA' := VA.relDiagram A R h (VA.fullSupport X)
  let GB := VA.relDiagram B R h (VA.fullSupport Y)
  let uA : HA.DiagramHom GC GA' :=
    { app := fun I J _ => F.map (q1 I J)
      naturality := fun {I J I' J'} e e' a b => by
        change (VA.transitionWeight lab R h J J' •
            F.map (VA.twistedTransfer C R I J a e' b (VA.fullSupport (X ⊕ Y)))) ≫
              F.map (q1 I' J') =
          F.map (q1 I J) ≫ (VA.transitionWeight lab R h J J' •
            F.map (VA.twistedTransfer A R I J a e' b (VA.fullSupport X)))
        rw [Linear.smul_comp, Linear.comp_smul, ← F.map_comp, ← F.map_comp,
          (natq I J I' J' a e' b).1] }
  let uB : HA.DiagramHom GC GB :=
    { app := fun I J _ => F.map (q2 I J)
      naturality := fun {I J I' J'} e e' a b => by
        change (VA.transitionWeight lab R h J J' •
            F.map (VA.twistedTransfer C R I J a e' b (VA.fullSupport (X ⊕ Y)))) ≫
              F.map (q2 I' J') =
          F.map (q2 I J) ≫ (VA.transitionWeight lab R h J J' •
            F.map (VA.twistedTransfer B R I J a e' b (VA.fullSupport Y)))
        rw [Linear.smul_comp, Linear.comp_smul, ← F.map_comp, ← F.map_comp,
          (natq I J I' J' a e' b).2] }
  let vA : HA.DiagramHom GA' GC :=
    { app := fun I J _ => F.map (E1.twisted hP hU R I J)
      naturality := fun {I J I' J'} e e' a b => by
        change (VA.transitionWeight lab R h J J' •
            F.map (VA.twistedTransfer A R I J a e' b (VA.fullSupport X))) ≫
              F.map (E1.twisted hP hU R I' J') =
          F.map (E1.twisted hP hU R I J) ≫ (VA.transitionWeight lab R h J J' •
            F.map (VA.twistedTransfer C R I J a e' b (VA.fullSupport (X ⊕ Y))))
        rw [Linear.smul_comp, Linear.comp_smul, ← F.map_comp, ← F.map_comp,
          E1.twisted_transfer hP hU R I J I' J' a e' b] }
  let vB : HA.DiagramHom GB GC :=
    { app := fun I J _ => F.map (E2.twisted hQ hU R I J)
      naturality := fun {I J I' J'} e e' a b => by
        change (VA.transitionWeight lab R h J J' •
            F.map (VA.twistedTransfer B R I J a e' b (VA.fullSupport Y))) ≫
              F.map (E2.twisted hQ hU R I' J') =
          F.map (E2.twisted hQ hU R I J) ≫ (VA.transitionWeight lab R h J J' •
            F.map (VA.twistedTransfer C R I J a e' b (VA.fullSupport (X ⊕ Y))))
        rw [Linear.smul_comp, Linear.comp_smul, ← F.map_comp, ← F.map_comp,
          E2.twisted_transfer hQ hU R I J I' J' a e' b] }
  -- total complexes
  have stot : Split (HA.totalMap vA) (HA.totalMap vB) (HA.totalMap uA) (HA.totalMap uB) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← HA.totalMap_comp, ← HA.totalMap_id]
      exact congrArg HA.totalMap (HA.DiagramHom.ext _ _ fun I J _ => (sreg I J).h11)
    · rw [← HA.totalMap_comp]
      refine totalMap_eq_zero _ fun I J _ m z => ?_
      exact congrArg (fun k => k.f m z) (sreg I J).h12
    · rw [← HA.totalMap_comp]
      refine totalMap_eq_zero _ fun I J _ m z => ?_
      exact congrArg (fun k => k.f m z) (sreg I J).h21
    · rw [← HA.totalMap_comp, ← HA.totalMap_id]
      exact congrArg HA.totalMap (HA.DiagramHom.ext _ _ fun I J _ => (sreg I J).h22)
    · rw [← HA.totalMap_comp, ← HA.totalMap_comp, ← HA.totalMap_id]
      refine totalMap_add_eq _ _ _ fun I J _ m z => ?_
      exact congrArg (fun k => k.f m z) (sreg I J).sum
  -- compatibility with the obstruction projection
  have push : ∀ {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
      (T : GA.PreAtlas W lab) (hT : T.Valid d) (E : PreEmb T (P.union Q))
      (v : HA.DiagramHom (VA.relDiagram (GA.Atlas.ofPre T hT) R h (VA.fullSupport W)) GC),
      (∀ I J e, v.app I J e = F.map (E.twisted hT hU R I J)) →
      VA.Offset.translateMap d (HA.totalMap v) ≫ VA.virtualPush C R h =
        VA.virtualPush (GA.Atlas.ofPre T hT) R h := by
    intro W _ _ _ T hT E v hv
    let A' := GA.Atlas.ofPre T hT
    let w : HA.DiagramHom (VA.rawRelDiagram A' R (VA.fullSupport W))
        (VA.rawRelDiagram C R (VA.fullSupport (X ⊕ Y))) :=
      { app := fun I J _ => F.map (E.twisted hT hU R I J)
        naturality := fun {I J I' J'} e e' a b => by
          change F.map (VA.twistedTransfer A' R I J a e' b (VA.fullSupport W)) ≫
              F.map (E.twisted hT hU R I' J') =
            F.map (E.twisted hT hU R I J) ≫
              F.map (VA.twistedTransfer C R I J a e' b (VA.fullSupport (X ⊕ Y)))
          rw [← F.map_comp, ← F.map_comp, E.twisted_transfer hT hU R I J I' J' a e' b] }
    have hw : v.comp (VA.toRawHom C R h (VA.fullSupport (X ⊕ Y))) =
        (VA.toRawHom A' R h (VA.fullSupport W)).comp w := by
      refine HA.DiagramHom.ext _ _ fun I J e => ?_
      change v.app I J e ≫ (VA.transitionWeight lab R h J ∅ • 𝟙 _) =
        (VA.transitionWeight lab R h J ∅ • 𝟙 _) ≫ F.map (E.twisted hT hU R I J)
      rw [hv, Linear.comp_smul, Linear.smul_comp]
      exact congrArg (VA.transitionWeight lab R h J ∅ • ·)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
    have key : VA.Offset.translateMap d (HA.totalMap w) ≫ VA.rawPush C R = VA.rawPush A' R := by
      refine HomologicalComplex.hom_ext _ _ fun q =>
        ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      change (VA.rawPush C R).f q ((HA.totalMap w).f (d+q) x) = (VA.rawPush A' R).f q x
      refine VA.flagSum_induction (VA.rawRelDiagram A' R (VA.fullSupport W)) (d+q)
        (P := fun x => (VA.rawPush C R).f q ((HA.totalMap w).f (d+q) x) =
          (VA.rawPush A' R).f q x) ?_ ?_ ?_ x
      · simp only [map_zero]
      · intro x y hx hy
        simp only [map_add, hx, hy]
      · intro p σ z
        rw [VA.totalMap_flag]
        cases p with
        | zero =>
          change VA.rawPushLin C R q (d+q) rfl (HA.flagSumIn _ 0 (d+q) (HA.flagIn _ 0 _ σ
              ((w.app (σ 0) (σ (Fin.last 0)) _).f (d+q + ((0 : ℕ) : ℤ)) z))) =
            VA.rawPushLin A' R q (d+q) rfl (HA.flagSumIn _ 0 (d+q) (HA.flagIn _ 0 _ σ z))
          rw [VA.rawPushLin_zero, VA.rawPushLin_zero, VA.rawColumnZero_in, VA.rawColumnZero_in]
          have hb : d + q + ((0 : ℕ) : ℤ) = d + q := by simp
          have cast : ∀ {K L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L) {a b : ℤ}
              (e : a = b) (y : K.X a), HA.castX L e (f.f a y) = f.f b (HA.castX K e y) := by
            intro K L f a b e y
            subst e
            simp [HA.castX]
          have obst : VA.Offset.translateMap d (F.map (E.twisted hT hU R (σ 0) (σ (Fin.last 0)))) ≫
              VA.partialPush C R (σ 0) (σ (Fin.last 0)) =
              VA.partialPush A' R (σ 0) (σ (Fin.last 0)) :=
            (VA.Offset.map_precomp d (GA.dimE lab Finset.univ : ℤ) _ _).trans
              (congrArg (VA.Offset.map d (GA.dimE lab Finset.univ : ℤ))
                (E.twisted_obstruction hT hU R (σ 0) (σ (Fin.last 0))))
          refine Eq.trans (congrArg (fun t => (VA.partialPush C R (σ 0) (σ (Fin.last 0))).f q t)
            (cast (F.map (E.twisted hT hU R (σ 0) (σ (Fin.last 0)))) hb z)) ?_
          exact congrArg (fun k => k.f q (HA.castX
            (HA.flagValue (VA.rawRelDiagram A' R (VA.fullSupport W)) σ) hb z)) obst
        | succ p =>
          rw [VA.rawPush_positive, VA.rawPush_positive]
    have tm : ∀ {K L M : CochainComplex (ModuleCat.{0} R) ℤ} (a : K ⟶ L) (b : L ⟶ M),
        VA.Offset.translateMap d (a ≫ b) =
          VA.Offset.translateMap d a ≫ VA.Offset.translateMap d b := fun a b => rfl
    have h2 : HA.totalMap v ≫ HA.totalMap (VA.toRawHom C R h (VA.fullSupport (X ⊕ Y))) =
        HA.totalMap (VA.toRawHom A' R h (VA.fullSupport W)) ≫ HA.totalMap w := by
      rw [← HA.totalMap_comp, ← HA.totalMap_comp, hw]
    have vC : VA.virtualPush C R h = VA.Offset.translateMap d
        (HA.totalMap (VA.toRawHom C R h (VA.fullSupport (X ⊕ Y)))) ≫ VA.rawPush C R := rfl
    have vT : VA.virtualPush A' R h = VA.Offset.translateMap d
        (HA.totalMap (VA.toRawHom A' R h (VA.fullSupport W))) ≫ VA.rawPush A' R := rfl
    refine (congrArg (VA.Offset.translateMap d (HA.totalMap v) ≫ ·) vC).trans
      (Eq.trans ?_ vT.symm)
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ VA.rawPush C R) ((tm _ _).symm.trans
      ((congrArg (VA.Offset.translateMap d) h2).trans (tm _ _)))).trans ?_
    exact (Category.assoc _ _ _).trans
      (congrArg (VA.Offset.translateMap d (HA.totalMap (VA.toRawHom A' R h
        (VA.fullSupport W))) ≫ ·) key)
  refine ⟨HA.totalMap uA, HA.totalMap uB, ?_, fun q => ?_⟩
  · have hA := push P hP E1 vA (fun _ _ _ => rfl)
    have hB := push Q hQ E2 vB (fun _ _ _ => rfl)
    have eq : VA.virtualPush C R h =
        (show VA.Offset.translate d ((VA.virtualRel C R h).obj (VA.fullSupport (X ⊕ Y))) ⟶
              VA.vectorMinus R lab Finset.univ from
            VA.Offset.translateMap d (HA.totalMap uA) ≫ VA.virtualPush A R h) +
          (show VA.Offset.translate d ((VA.virtualRel C R h).obj (VA.fullSupport (X ⊕ Y))) ⟶
              VA.vectorMinus R lab Finset.univ from
            VA.Offset.translateMap d (HA.totalMap uB) ≫ VA.virtualPush B R h) := by
      have hs : VA.Offset.translateMap d (HA.totalMap uA ≫ HA.totalMap vA) +
          VA.Offset.translateMap d (HA.totalMap uB ≫ HA.totalMap vB) = 𝟙 _ := by
        change VA.Offset.translateMap d (HA.totalMap uA ≫ HA.totalMap vA +
          HA.totalMap uB ≫ HA.totalMap vB) = 𝟙 _
        rw [stot.sum]
        rfl
      have h3 := congrArg (fun k => k ≫ VA.virtualPush C R h) hs
      simp only [Preadditive.add_comp, Category.id_comp] at h3
      refine h3.symm.trans ?_
      refine congrArg₂ (· + ·) ?_ ?_
      · exact (Category.assoc (VA.Offset.translateMap d (HA.totalMap uA))
          (VA.Offset.translateMap d (HA.totalMap vA)) (VA.virtualPush C R h)).trans
          (congrArg (VA.Offset.translateMap d (HA.totalMap uA) ≫ ·) hA)
      · exact (Category.assoc (VA.Offset.translateMap d (HA.totalMap uB))
          (VA.Offset.translateMap d (HA.totalMap vB)) (VA.virtualPush C R h)).trans
          (congrArg (VA.Offset.translateMap d (HA.totalMap uB) ≫ ·) hB)
    exact eq ▸ DR.homotopic_refl _
  · exact split_bijective_module (stot.map
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℤ) q))

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.Naturality
end
