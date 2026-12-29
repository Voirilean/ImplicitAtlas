import ImplicitAtlas.Impl.Full.HA.ShuffleLeibniz.Basic
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic
import ImplicitAtlas.Impl.Full.SA.SectionEuler.Coefficients
import ImplicitAtlas.Impl.Full.HA.PointHomology.Main

import ImplicitAtlas.Impl.Full.HA.PointHomotopy.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.Alg
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.Support
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Vanish.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Limit.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClass
import ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Augmented.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkCore.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Local
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart.Product
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Euler.Basic
import ImplicitAtlas.Specs.Full.SA.SectionEulerSignReduction
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Cup
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedStalkVanishing.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.SheafEquivalence
import ImplicitAtlas.Impl.Full.VA.PartialOrientation.Rel.Basic

import ImplicitAtlas.Impl.Full.EQ.OrbitComparison.Naturality
import ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.Basic
import ImplicitAtlas.Impl.Full.GA.StabilizerOrientation.Free
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.AlphaComparison.Proof

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open CategoryTheory CategoryTheory.Limits ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.PointHomology
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 500000


section IntegralChange
open ImplicitAtlas.Full.HA
variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def extendInt (X : Type) [TopologicalSpace X] (k : ℕ) :
    singularChain ℤ X k →ₗ[ℤ] singularChain R X k :=
  Finsupp.linearCombination ℤ (fun σ : C(Pt k,X) => single R σ 1)

theorem extendInt_single (k : ℕ) (σ : C(Pt k,X)) (a : ℤ) :
    extendInt R X k (single ℤ σ a) = (a : R) • single R σ 1 := by
  change Finsupp.linearCombination ℤ (fun τ : C(Pt k,X) => single R τ 1) (Finsupp.single σ a) = _
  rw [Finsupp.linearCombination_single,Int.cast_smul_eq_zsmul]

theorem extendInt_bd (k : ℕ) (c : singularChain ℤ X (k+1)) :
    extendInt R X k (bd ℤ k c) = bd R k (extendInt R X (k+1) c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | hsingle σ a =>
    change extendInt R X k (bd ℤ k (single ℤ σ a)) =
      bd R k (extendInt R X (k+1) (single ℤ σ a))
    rw [bd_single',extendInt_single,map_smul,bd_single,map_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul,extendInt_single,Int.cast_one,one_smul, ← Int.cast_smul_eq_zsmul R,
      Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,smul_smul,mul_comm]

theorem extendInt_push (k : ℕ) (f : C(X,Y)) (c : singularChain ℤ X k) :
    extendInt R Y k (push ℤ k f c) = push R k f (extendInt R X k c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | hsingle σ a =>
    change extendInt R Y k (push ℤ k f (single ℤ σ a)) =
      push R k f (extendInt R X k (single ℤ σ a))
    rw [push_single,extendInt_single,extendInt_single,map_smul,push_single]

theorem projected_eq (A : Set X) (k : ℕ) (c : singularChain R X k) :
    ((singularPairProj R A).f k).hom' c = 0 ↔
      ∃ a : singularChain R ↥A k, push R k (⟨Subtype.val,continuous_subtype_val⟩ : C(↥A,X)) a = c := by
  rw [← LinearMap.mem_ker,singularPairProj_ker_eq_range]
  rfl

theorem extendInt_kernel (A : Set X) (k : ℕ) (c : singularChain ℤ X k)
    (h : ((singularPairProj ℤ A).f k).hom' c = 0) :
    ((singularPairProj R A).f k).hom' (extendInt R X k c) = 0 := by
  rw [projected_eq] at h ⊢
  obtain ⟨a,rfl⟩ := h
  exact ⟨extendInt R _ _ a, (extendInt_push R k ⟨Subtype.val,continuous_subtype_val⟩ a).symm⟩

end IntegralChange

section IntegralRelation
open ImplicitAtlas.Full.HA
variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]

def ModBoundary (A : Set X) (k : ℕ) (c : singularChain R X k) : Prop :=
  ∃ t : singularChain R X (k+1), ((singularPairProj R A).f k).hom' (c - bd R k t) = 0

theorem extendInt_relation (A : Set X) (k : ℕ) (c : singularChain ℤ X k)
    (h : ModBoundary ℤ A k c) : ModBoundary R A k (extendInt R X k c) := by
  obtain ⟨t,ht⟩ := h
  exact ⟨extendInt R X (k+1) t,by simpa only [map_sub,extendInt_bd] using extendInt_kernel R A k _ ht⟩

theorem class_zero_iff_relation (A : Set X) (k : ℕ) (c : singularChain R X k)
    (z : (singularPair R A).cycles k)
    (hz : ((singularPair R A).iCycles k).hom' z = ((singularPairProj R A).f k).hom' c) :
    ((singularPair R A).homologyπ k).hom' z = 0 ↔ ModBoundary R A k c := by
  let K := singularPair R A
  let P := fun m => ((singularPairProj R A).f m).hom'
  let S := ShortComplex.mk (K.toCycles (k+1) k) (K.homologyπ k)
    (K.toCycles_comp_homologyπ (k+1) k)
  have hS : S.Exact := ShortComplex.exact_of_g_is_cokernel S
    (K.homologyIsCokernel (k+1) k (by simp))
  have he (t : singularChain R X (k+1)) :
      (K.iCycles k).hom' ((K.toCycles (k+1) k).hom' (P (k+1) t)) = P k (bd R k t) :=
    (ConcreteCategory.congr_hom (K.toCycles_i (k+1) k) (P (k+1) t)).trans
      (ConcreteCategory.congr_hom ((singularPairProj R A).comm (k+1) k) t)
  change (K.iCycles k).hom' z = P k c at hz
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (ShortComplex.moduleCat_exact_iff S).mp hS z h
    obtain ⟨t,rfl⟩ := singularPairProj_surjective R A (k+1) a
    refine ⟨t,?_⟩
    change P k _ = 0
    rw [map_sub,← he]
    exact sub_eq_zero.mpr (hz.symm.trans (congrArg (K.iCycles k).hom' ha.symm))
  · rintro ⟨t,ht⟩
    have hy := ht
    change P k _ = 0 at hy
    rw [map_sub,sub_eq_zero] at hy
    have h : z = (K.toCycles (k+1) k).hom' (P (k+1) t) := by
      apply (ModuleCat.mono_iff_injective (K.iCycles k)).mp inferInstance
      exact hz.trans (hy.trans (he t).symm)
    rw [h]
    exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ (k+1) k) _

end IntegralRelation

section ProductRepresentative
open ImplicitAtlas.Full.HA
variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def shuffleForm (p q : ℕ) (σ : C(Pt p,X)) (τ : C(Pt q,Y)) : singularChain R (X × Y) (p+q) :=
  ∑ route : LatticePath p q, single R (shuffleSimplex route σ τ) ((-1 : R)^(p*q+route.invCount))

theorem extendInt_shuffle (p q : ℕ) (σ : C(Pt p,X)) (τ : C(Pt q,Y)) :
    extendInt R _ _ (shuffleForm ℤ p q σ τ) = shuffleForm R p q σ τ := by
  rw [shuffleForm,shuffleForm,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [extendInt_single,Int.cast_pow,Int.cast_neg,Int.cast_one]
  exact (single_eq_smul R _ _).symm

def Represented (A : Set X) (k : ℕ) (a : (singularPair R A).homology k)
    (c : singularChain R X k) : Prop :=
  ∃ z : (singularPair R A).cycles k,
    ((singularPair R A).homologyπ k).hom z = a ∧
    ((singularPair R A).iCycles k).hom z = ((singularPairProj R A).f k).hom' c

theorem represented_cast (A B : Set X) (h : A = B) (k : ℕ)
    (a : (singularPair R A).homology k) (c : singularChain R X k)
    (ha : Represented R A k a c) :
    Represented R B k (relCast R (congrArg (fun S => (singularPair R S).homology k) h) a) c := by
  subst B
  exact ha

theorem represented_pointCross (l : RelativeShuffleLeibniz R)
    (x : X) (y : Y) (p q : ℕ) (a : pointH R x p) (b : pointH R y q)
    (σ : C(Pt p,X)) (τ : C(Pt q,Y))
    (ha : Represented R {x}ᶜ p a (single R σ 1)) (hb : Represented R {y}ᶜ q b (single R τ 1)) :
    Represented R {(x,y)}ᶜ (p+q) (pointCross R l x y p q (a ⊗ₜ[R] b)) (shuffleForm R p q σ τ) := by
  obtain ⟨u,rfl,hu⟩ := ha
  obtain ⟨v,rfl,hv⟩ := hb
  rw [pointCross_rep]
  refine represented_cast R _ _ (pointShuffleSet x y) _ _ _ ⟨_,rfl,?_⟩
  rw [LocalProduct.shuffleCycle_rep,hu,hv]
  unfold single
  rw [relativeShuffle_apply_single,shuffleForm,map_sum]
  simp only [one_mul]
  rfl

end ProductRepresentative

section Transfer
open ImplicitAtlas.Full.HA
variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem represented_smul_iff (A : Set X) (k : ℕ)
    (a b : (singularPair R A).homology k) (c d : singularChain R X k)
    (ha : Represented R A k a c) (hb : Represented R A k b d) (s : R) :
    a = s • b ↔ ModBoundary R A k (c - s • d) := by
  obtain ⟨z,rfl,hz⟩ := ha
  obtain ⟨w,rfl,hw⟩ := hb
  have he := class_zero_iff_relation R A k (c - s • d) (z - s • w) (by
    change ((singularPair R A).iCycles k).hom (z - s • w) = _
    rw [map_sub,map_smul,hz,hw,map_sub,map_smul])
  change ((singularPair R A).homologyπ k).hom (z - s • w) = 0 ↔ _ at he
  rwa [map_sub,map_smul,sub_eq_zero] at he

theorem represented_zsmul_iff (A : Set X) (k : ℕ)
    (a b : (singularPair R A).homology k) (c d : singularChain R X k)
    (ha : Represented R A k a c) (hb : Represented R A k b d) (s : ℤ) :
    a = s • b ↔ ModBoundary R A k (c - s • d) := by
  rw [← Int.cast_smul_eq_zsmul R,← Int.cast_smul_eq_zsmul R]
  exact represented_smul_iff R A k a b c d ha hb _

theorem represented_transfer (A : Set X) (k : ℕ)
    (a b : (singularPair ℤ A).homology k) (c d : singularChain ℤ X k)
    (ha : Represented ℤ A k a c) (hb : Represented ℤ A k b d)
    (a' b' : (singularPair R A).homology k)
    (ha' : Represented R A k a' (extendInt R X k c)) (hb' : Represented R A k b' (extendInt R X k d))
    (s : ℤ) (h : a = s • b) : a' = (s : R) • b' := by
  rw [represented_smul_iff R A k _ _ _ _ ha' hb']
  have he := extendInt_relation R A k _ ((represented_zsmul_iff ℤ A k a b c d ha hb s).mp h)
  rwa [map_sub,map_zsmul,← Int.cast_smul_eq_zsmul R] at he

theorem represented_push (A : Set X) (B : Set Y) (k : ℕ)
    (f : C(X,Y)) (hf : Set.MapsTo f A B)
    (a : (singularPair R A).homology k) (c : singularChain R X k)
    (ha : Represented R A k a c) :
    Represented R B k (HomologicalComplex.homologyMap (pairMap R _ _ f hf) k a) (push R k f c) := by
  obtain ⟨z,rfl,hz⟩ := ha
  let P := pairMap R _ _ f hf
  refine ⟨HomologicalComplex.cyclesMap P k z,
    (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality P k) z).symm,?_⟩
  exact (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i P k) z).trans
    ((congrArg (P.f k).hom hz).trans
      (ConcreteCategory.congr_hom (congrArg (fun m => m.f k) (pairMap_proj R A B f hf)) c))

end Transfer

section ModelCross
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.Impl.LocalCross
variable (R : Type) [CommRing R]

def modelGamma (p : ℕ) : pointH R (0 : VFC.Rn p) p :=
  relCast R (vectorOrientation_eq R p (VFC.Rn p)) (standardGenerator R p)

def modelSimplex (p : ℕ) : C(Pt p,VFC.Rn p) := GenericShuffle.affineSimplex (standardVertices p)

theorem modelGamma_rep (p : ℕ) :
    Represented R {(0 : VFC.Rn p)}ᶜ p (modelGamma R p) (single R (modelSimplex p) 1) := by
  refine ⟨Classical.choose (exists_standardCycle R p),?_,(Classical.choose_spec (exists_standardCycle R p)).1⟩
  unfold modelGamma standardGenerator
  rfl'

theorem modelGamma_basis (p : ℕ) :
    Function.Bijective (fun a : R => a • modelGamma R p) := by
  have trans (V W : ModuleCat.{0} R) (e : V = W) (a : V)
      (ha : Function.Bijective (fun r : R => r • a)) :
      Function.Bijective (fun r : R => r • relCast R e a) := by
    subst W
    exact ha
  exact trans _ _ _ _ (standardGenerator_bijective R p)

def modelCross (l : RelativeShuffleLeibniz R) (p q : ℕ) :
    pointH R ((0 : VFC.Rn p),(0 : VFC.Rn q)) (p+q) :=
  pointCross R l (0 : VFC.Rn p) (0 : VFC.Rn q) p q (modelGamma R p ⊗ₜ[R] modelGamma R q)

theorem modelCross_rep (l : RelativeShuffleLeibniz R) (p q : ℕ) :
    Represented R {((0 : VFC.Rn p),(0 : VFC.Rn q))}ᶜ (p+q) (modelCross R l p q)
      (shuffleForm R p q (modelSimplex p) (modelSimplex q)) :=
  represented_pointCross R l 0 0 p q _ _ _ _ (modelGamma_rep R p) (modelGamma_rep R q)

theorem modelCross_spans (l : RelativeShuffleLeibniz R) (p q : ℕ) :
    Function.Surjective (fun a : R => a • modelCross R l p q) := by
  intro x
  obtain ⟨t,rfl⟩ := (pointCross_origin R l p q).2 x
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0,by simp⟩
  | tmul s t =>
    obtain ⟨r,hr⟩ := (modelGamma_basis R p).2 s
    obtain ⟨r',hr'⟩ := (modelGamma_basis R q).2 t
    refine ⟨r*r',?_⟩
    change r • modelGamma R p = s at hr
    change r' • modelGamma R q = t at hr'
    rw [← hr,← hr',TensorProduct.smul_tmul_smul,map_smul]
    rfl
  | add s t h g =>
    obtain ⟨r,hr⟩ := h
    obtain ⟨r',hr'⟩ := g
    refine ⟨r+r',?_⟩
    dsimp only at hr hr' ⊢
    rw [add_smul,map_add,hr,hr']

end ModelCross

section UniformCross
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.Impl.LocalCross
open ImplicitAtlas.Full.HA.Impl.ShuffleLeibniz
variable (R : Type) [CommRing R]

theorem span_unit {M : Type} [AddCommGroup M] [Module R M] (a b : M)
    (ha : Function.Surjective (fun r : R => r • a))
    (hb : Function.Bijective (fun r : R => r • b)) :
    ∃ s : Rˣ, a = s.val • b := by
  obtain ⟨s,hs⟩ := hb.2 a
  obtain ⟨t,ht⟩ := ha b
  change s • b = a at hs
  change t • a = b at ht
  have hts : t * s = 1 := hb.1 (by
    change (t*s) • b = (1:R) • b
    rw [← smul_smul,hs,ht,one_smul])
  exact ⟨⟨s,t,(mul_comm _ _).trans hts,hts⟩,hs.symm⟩

variable (p q : ℕ) (f : C(VFC.Rn (p+q),VFC.Rn p × VFC.Rn q))
    (hf : Topology.IsOpenEmbedding f) (h0 : f 0 = (0,0))

def joinedGamma :
    pointH R ((0 : VFC.Rn p),(0 : VFC.Rn q)) (p+q) :=
  pointMap R 0 (0,0) (p+q) f (mapsTo_punctured f hf.injective _ _ h0) (modelGamma R (p+q))

theorem joinedGamma_rep :
    Represented R {((0 : VFC.Rn p),(0 : VFC.Rn q))}ᶜ (p+q) (joinedGamma R p q f hf h0)
      (push R (p+q) f (single R (modelSimplex (p+q)) 1)) :=
  represented_push R _ _ _ f (mapsTo_punctured f hf.injective _ _ h0) _ _ (modelGamma_rep R _)


private theorem basic_product_t2 (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] : T2Space (X × Y) := inferInstance

private theorem metric_t2 (X : Type) [MetricSpace X] : T2Space X := by
  constructor
  intro x y h
  let d := dist x y / 2
  have hd : 0 < d := half_pos (dist_pos.mpr h)
  refine ⟨Metric.ball x d,Metric.ball y d, Metric.isOpen_ball,Metric.isOpen_ball,
    Metric.mem_ball_self hd,Metric.mem_ball_self hd, Set.disjoint_left.mpr ?_⟩
  intro z hx hy
  have h₁ : dist x z < d := by rw [dist_comm]; exact hx
  have h₂ : dist z y < d := hy
  exact (not_lt_of_ge (dist_triangle x z y)) ((add_lt_add h₁ h₂).trans_eq (add_halves _))

private theorem euclidean_t2 (p : ℕ) : T2Space (VFC.Rn p) :=
  metric_t2 (EuclideanSpace ℝ (Fin p))

private theorem blocks_t2 (p q : ℕ) : T2Space (VFC.Rn p × VFC.Rn q) :=
  @basic_product_t2 (VFC.Rn p) (VFC.Rn q) _ _ (euclidean_t2 p) (euclidean_t2 q)

theorem joinedGamma_basis :
    Function.Bijective (fun r : R => r • joinedGamma R p q f hf h0) := by
  let m := pointMap R 0 (0,0) (p+q) f (mapsTo_punctured f hf.injective _ _ h0)
  have he : (fun r : R => r • joinedGamma R p q f hf h0) =
      m ∘ (fun r : R => r • modelGamma R (p+q)) :=
    funext fun r => (map_smul m r (modelGamma R (p+q))).symm
  rw [he]
  letI : T2Space (VFC.Rn p × VFC.Rn q) := blocks_t2 p q
  have hj : Function.Bijective m := pointMap_bijective R f hf 0 (0,0) h0 (p+q)
    (mapsTo_punctured f hf.injective _ _ h0)
  exact hj.comp (modelGamma_basis R (p+q))

theorem signed_cross (l : RelativeShuffleLeibniz R) :
    ∃ s : Rˣ, modelCross R l p q = s.val • joinedGamma R p q f hf h0 :=
  span_unit R _ _ (modelCross_spans R l p q) (joinedGamma_basis R p q f hf h0)

theorem joinedGamma_integer (s : ℤ) :
    (s : R) • joinedGamma R p q f hf h0 = s • joinedGamma R p q f hf h0 :=
  Int.cast_smul_eq_zsmul R s _

include hf h0 in
theorem uniform_cross :
    ∃ s : ℤˣ, ∀ (S : Type) [CommRing S] (l : RelativeShuffleLeibniz S),
      modelCross S l p q = (s.val : S) • joinedGamma S p q f hf h0 := by
  let l₀ : RelativeShuffleLeibniz ℤ := relativeShuffleLeibniz ℤ
  obtain ⟨s,hs⟩ := signed_cross ℤ p q f hf h0 l₀
  refine ⟨s,?_⟩
  intro S _ l
  refine represented_transfer S _ _ _ _ _ _ (modelCross_rep ℤ l₀ p q)
    (joinedGamma_rep ℤ p q f hf h0) _ _ ?_ ?_ s.val ?_
  · rw [extendInt_shuffle]
    exact modelCross_rep S l p q
  · rw [extendInt_push,extendInt_single,Int.cast_one,one_smul]
    exact joinedGamma_rep S p q f hf h0
  · have he := joinedGamma_integer ℤ p q f hf h0 s.val
    rw [Int.cast_id] at he
    exact hs.trans he

end UniformCross

section OrderedBlocks
open ImplicitAtlas.Full.HA

def blocks {p q k : ℕ} (e : Fin p ⊕ Fin q ≃ Fin k) :
    VFC.Rn k ≃ₜ (VFC.Rn p × VFC.Rn q) where
  toFun x := ((EuclideanSpace.equiv (Fin p) ℝ).symm (fun i => x (e (.inl i))),
    (EuclideanSpace.equiv (Fin q) ℝ).symm (fun j => x (e (.inr j))))
  invFun u := (EuclideanSpace.equiv (Fin k) ℝ).symm
    (fun i => Sum.elim (fun j => u.1 j) (fun j => u.2 j) (e.symm i))
  left_inv x := by
    apply PiLp.ext
    intro i
    obtain ⟨a,rfl⟩ := e.surjective i
    change Sum.elim (fun j => x (e (.inl j))) (fun j => x (e (.inr j))) (e.symm (e a)) = x (e a)
    rw [e.symm_apply_apply]
    cases a <;> rfl
  right_inv u := by
    refine Prod.ext (PiLp.ext (fun i => ?_)) (PiLp.ext (fun i => ?_))
    · change Sum.elim (fun j => u.1 j) (fun j => u.2 j) (e.symm (e (.inl i))) = u.1 i
      rw [e.symm_apply_apply]; rfl
    · change Sum.elim (fun j => u.1 j) (fun j => u.2 j) (e.symm (e (.inr i))) = u.2 i
      rw [e.symm_apply_apply]; rfl
  continuous_toFun := ((EuclideanSpace.equiv (Fin p) ℝ).symm.continuous.comp
    (continuous_pi fun i => (EuclideanSpace.proj (𝕜 := ℝ) (e (.inl i))).continuous)).prod_mk
    ((EuclideanSpace.equiv (Fin q) ℝ).symm.continuous.comp
      (continuous_pi fun j => (EuclideanSpace.proj (𝕜 := ℝ) (e (.inr j))).continuous))
  continuous_invFun := by
    refine (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    cases e.symm i with
    | inl j => exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_fst
    | inr j => exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd

/-- The section frame puts the p normal coordinates first. The cochain model
uses the q test coordinates first. This permutation is fixed before taking
any coefficient ring. -/
def normalBlocks (p q : ℕ) : VFC.Rn (p+q) ≃ₜ (VFC.Rn p × VFC.Rn q) :=
  blocks (((Equiv.sumComm (Fin p) (Fin q)).trans finSumFinEquiv).trans (finCongr (Nat.add_comm q p)))

theorem normalBlocks_zero (p q : ℕ) : normalBlocks p q 0 = (0,0) := rfl

def crossSign (p q : ℕ) : ℤˣ :=
  Classical.choose (uniform_cross p q (toContinuousMap (normalBlocks p q))
    (normalBlocks p q).isOpenEmbedding (normalBlocks_zero p q))

theorem crossSign_eq (R : Type) [CommRing R] (p q : ℕ) (l : RelativeShuffleLeibniz R) :
    modelCross R l p q = ((crossSign p q).val : R) • joinedGamma R p q
      (toContinuousMap (normalBlocks p q)) (normalBlocks p q).isOpenEmbedding (normalBlocks_zero p q) :=
  Classical.choose_spec (uniform_cross p q (toContinuousMap (normalBlocks p q))
    (normalBlocks p q).isOpenEmbedding (normalBlocks_zero p q)) R l

end OrderedBlocks
#print axioms span_unit
#print axioms joinedGamma_rep
#print axioms joinedGamma_basis
#print axioms signed_cross
#print axioms joinedGamma_integer
#print axioms uniform_cross
#print axioms normalBlocks_zero
#print axioms crossSign_eq
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end

