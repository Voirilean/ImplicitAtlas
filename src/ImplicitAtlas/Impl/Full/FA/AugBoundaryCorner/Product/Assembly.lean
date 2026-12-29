import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.PValue
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.Cycle
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.Witness
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.Germ
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.PProd
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.Geom
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.Vertex
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.OddOmega.Main
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Lines

/-!
# The value of an exterior product at an interior point of a product stratum
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugConeScalar
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugConePin
open ImplicitAtlas.Full.FA.AugBoundaryCornerProd
open ImplicitAtlas.Full.GA.Impl.ScalarOrient (Chg chg_exists chg_unique chg_smul)
open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Point
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone
open scoped TensorProduct Classical

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

/-! ### Signs -/

theorem shiftSign_negOnePow (R : Type) [CommRing R] (n : ℤ) :
    HA.shiftSign R n = (((n.negOnePow : ℤˣ) : ℤ) : R) := by
  unfold HA.shiftSign HA.parityOf
  rcases Int.even_or_odd n with h | h
  · have h0 : (n : ZMod 2) = 0 := by
      obtain ⟨m, rfl⟩ := h
      rw [Int.cast_add]
      exact CharTwo.add_self_eq_zero _
    rw [if_pos h0, Int.negOnePow_even n h]
    simp
  · have h1 : (n : ZMod 2) = 1 := by
      obtain ⟨m, rfl⟩ := h
      rw [Int.cast_add, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_mul, zero_add,
        Int.cast_one]
    rw [if_neg (by rw [h1]; decide), Int.negOnePow_odd n h]
    simp

theorem paritySign_negOnePow (n : ℤ) : paritySign n = ((n.negOnePow : ℤˣ) : ℤ) := by
  unfold paritySign
  rcases Int.even_or_odd n with h | h
  · rw [if_pos (Int.even_iff.1 h), Int.negOnePow_even n h]
    rfl
  · rw [if_neg (by rw [Int.odd_iff.1 h]; decide), Int.negOnePow_odd n h]
    rfl

theorem neg_one_pow_negOnePow (R : Type) [CommRing R] (k : ℕ) :
    (-1 : R) ^ k = ((((k : ℤ).negOnePow : ℤˣ) : ℤ) : R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_succ, Int.negOnePow_succ, Units.val_neg, Int.cast_neg, mul_neg,
      mul_one]

theorem sign_cancel (R : Type) [CommRing R] (a b cc e f : ℕ) (dB : ℤ) (ha : a = b + cc)
    (hf : (f : ℤ) = dB + e) :
    HA.shiftSign R ((a : ℤ) * dB) * (-1) ^ (cc * e) * (-1) ^ (cc * f) *
      ((paritySign ((b : ℤ) * dB) : ℤ) : R) = 1 := by
  rw [shiftSign_negOnePow, neg_one_pow_negOnePow, neg_one_pow_negOnePow, paritySign_negOnePow]
  simp only [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
  rw [Int.negOnePow_even, Units.val_one, Int.cast_one]
  refine ⟨(b : ℤ) * dB + cc * dB + cc * e, ?_⟩
  subst ha
  push_cast
  rw [hf]
  ring

/-! ### Small lemmas on local classes -/

theorem eqToHom_hom_heq {R : Type} [CommRing R] {A B : ModuleCat.{0} R} (h : A = B) (x : A) :
    HEq ((eqToHom h).hom x) x := by
  subst h
  rfl

theorem eqToHom_hom_symm {R : Type} [CommRing R] {A B : ModuleCat.{0} R} (h : A = B) (x : B) :
    (eqToHom h).hom ((eqToHom h.symm).hom x) = x := by
  subst h
  rfl

theorem obsLineMap_heq {ι κ : Type} {L : GA.Labels.{0, 0} ι} {M : GA.Labels.{0, 0} κ}
    {I : Finset ι} {J : Finset κ} (φ : C(GA.E L I, GA.E M J)) (hφ : Set.MapsTo φ {0}ᶜ {0}ᶜ)
    (hd : GA.dimE L I = GA.dimE M J) (w : GA.ObsLine L I ℤ) :
    HEq ((obsLineMap φ hφ hd).hom w)
      (HA.pointMap ℤ (0 : GA.E L I) (0 : GA.E M J) (GA.dimE L I) φ hφ w) := by
  unfold obsLineMap
  exact eqToHom_hom_heq _ _

theorem chg_crossN (R : Type) [CommRing R] {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    (x : U) (y : V) (p q n : ℕ) (h : p + q = n) (lZ : HA.RelativeShuffleLeibniz ℤ)
    (lR : HA.RelativeShuffleLeibniz R) {a : HA.pointH ℤ x p} {a' : HA.pointH R x p}
    {b : HA.pointH ℤ y q} {b' : HA.pointH R y q} (ha : Chg ℤ R ({x}ᶜ : Set U) p a a')
    (hb : Chg ℤ R ({y}ᶜ : Set V) q b b') :
    Chg ℤ R ({(x, y)}ᶜ : Set (U × V)) n (crossN ℤ lZ x y p q n h a b)
      (crossN R lR x y p q n h a' b') := by
  subst h
  exact chg_cross ℤ R x y p q lZ lR a a' b b' ha hb

/-- The product of two pushed classes, pushed by `φ`, is the push of the product class by `ψ`. -/
theorem cross_obs_heq (R : Type) [CommRing R] (l : HA.RelativeShuffleLeibniz R)
    {U V U' V' Z : Type} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace U']
    [TopologicalSpace V'] [TopologicalSpace Z] (x : U) (y : V) (x' : U') (y' : V') (z : Z)
    (fa : C(U, U')) (fb : C(V, V')) (ha : Set.MapsTo fa {x}ᶜ {x'}ᶜ)
    (hb : Set.MapsTo fb {y}ᶜ {y'}ᶜ) (φ : C(U' × V', Z)) (ψ : C(U × V, Z))
    (hcomp : ∀ u v, ψ (u, v) = φ (fa u, fb v)) (hz : φ (x', y') = z)
    (hm1 : Set.MapsTo ψ {(x, y)}ᶜ {z}ᶜ) (hm2 : Set.MapsTo φ {(x', y')}ᶜ {z}ᶜ)
    (p q n p' q' n' : ℕ) (hp : p = p') (hq : q = q') (hn : n = n') (h : p + q = n)
    (h' : p' + q' = n') (a : HA.pointH R x p) (b : HA.pointH R y q) (a' : HA.pointH R x' p')
    (b' : HA.pointH R y' q') (haa : HEq a' (HA.pointMap R x x' p fa ha a))
    (hbb : HEq b' (HA.pointMap R y y' q fb hb b)) :
    HEq (HA.pointMap R (x, y) z n ψ hm1 (crossN R l x y p q n h a b))
      (HA.pointMap R (x', y') z n' φ hm2 (crossN R l x' y' p' q' n' h' a' b')) := by
  subst hp hq hn
  obtain rfl := eq_of_heq haa
  obtain rfl := eq_of_heq hbb
  have hfg : Set.MapsTo (ContinuousMap.prodMap fa fb) {(x, y)}ᶜ {(x', y')}ᶜ := by
    intro w hw e
    refine hm1 hw ?_
    change ψ w = z
    have e' : (fa w.1, fb w.2) = (x', y') := e
    rw [show ψ w = φ (fa w.1, fb w.2) from hcomp w.1 w.2, e', hz]
  apply heq_of_eq
  rw [← crossN_natural R l x y x' y' fa fb ha hb hfg p q n h a b,
    ← ImplicitAtlas.Full.HA.Impl.LocalCross.pointMap_comp R (x, y) (x', y') z n
      (ContinuousMap.prodMap fa fb) φ hfg hm2]
  have e : ψ = φ.comp (ContinuousMap.prodMap fa fb) :=
    ContinuousMap.ext fun w => hcomp w.1 w.2
  subst e
  rfl

theorem foot_cast {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [DecidableEq ι]
    [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) {J J' I : Finset ι} (h : J = J')
    {y : A.charts.space I} {x : A.charts.space J} {x' : A.charts.space J'} (hx : HEq x x')
    (p : GA.Foot A.transitions J I y x) : GA.Foot A.transitions J' I y x' := by
  subst h
  rw [eq_of_heq hx] at p
  exact p

def subtypeHomeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (p : X → Prop) (q : Y → Prop) (h : ∀ x, p x ↔ q (e x)) : {x // p x} ≃ₜ {y // q y} where
  toFun x := ⟨e x.1, (h x.1).1 x.2⟩
  invFun y := ⟨e.symm y.1, (h _).2 (by rw [e.apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv y := Subtype.ext (e.apply_symm_apply _)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem dimE_split {ι : Type} [DecidableEq ι] [Fintype ι] (L : GA.Labels.{0, 0} ι) (I : Finset ι) :
    GA.dimE L I + GA.dimE L (Finset.univ \ I) = GA.dimE L Finset.univ := by
  unfold GA.dimE
  rw [add_comm]
  exact Finset.sum_sdiff (Finset.subset_univ I)

/-! ### Coordinates of the product chart -/

section Coords

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
  [CompactSpace Y] [T2Space Y] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι]
  [Fintype κ] {dA dB : ℤ} (A : GA.Atlas X ι dA) (B : GA.Atlas Y κ dB)
  (P : GA.Atlas (X × Y) (ι ⊕ κ) (dA + dB))
  (Φ : (GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) ≃L[ℝ] GA.E P.lab Finset.univ)

theorem prodIn_inl (hΦ : IsProductObsEquiv Φ) (I : Finset ι) (J : Finset κ) (a : GA.E A.lab I)
    (b : GA.E B.lab J) (α : ι) (hα : α ∈ I) (hm : Sum.inl α ∈ productIndex I J) :
    HEq (prodIn A B P Φ I J (a, b) ⟨Sum.inl α, hm⟩) (a ⟨α, hα⟩) := by
  change HEq (Φ (joinMap A I (a, 0), joinMap B J (b, 0)) ⟨Sum.inl α, Finset.mem_univ _⟩) _
  refine (hΦ.1 _ α).trans (heq_of_eq ?_)
  exact joinMap_mem A I a 0 α hα _

theorem prodIn_inr (hΦ : IsProductObsEquiv Φ) (I : Finset ι) (J : Finset κ) (a : GA.E A.lab I)
    (b : GA.E B.lab J) (β : κ) (hβ : β ∈ J) (hm : Sum.inr β ∈ productIndex I J) :
    HEq (prodIn A B P Φ I J (a, b) ⟨Sum.inr β, hm⟩) (b ⟨β, hβ⟩) := by
  change HEq (Φ (joinMap A I (a, 0), joinMap B J (b, 0)) ⟨Sum.inr β, Finset.mem_univ _⟩) _
  refine (hΦ.2 _ β).trans (heq_of_eq ?_)
  exact joinMap_mem B J b 0 β hβ _

theorem joinMap_surj (I : Finset ι) (z : GA.E A.lab Finset.univ) :
    ∃ a c, joinMap A I (a, c) = z := by
  refine ⟨(ImplicitAtlas.Full.GA.NormalProduct.coordinates A.lab (Finset.subset_univ I) z).1,
    (ImplicitAtlas.Full.GA.NormalProduct.coordinates A.lab (Finset.subset_univ I) z).2, ?_⟩
  exact (ImplicitAtlas.Full.GA.NormalProduct.coordinates A.lab
    (Finset.subset_univ I)).symm_apply_apply z

/-- A continuous inverse of the product coordinate map. -/
def prodInInv (I : Finset ι) (J : Finset κ) :
    C(GA.E P.lab (productIndex I J), GA.E A.lab I × GA.E B.lab J) :=
  ⟨fun x =>
    ((ImplicitAtlas.Full.GA.NormalProduct.coordinates A.lab (Finset.subset_univ I)
        (Φ.symm (joinMap P (productIndex I J) (x, 0))).1).1,
      (ImplicitAtlas.Full.GA.NormalProduct.coordinates B.lab (Finset.subset_univ J)
        (Φ.symm (joinMap P (productIndex I J) (x, 0))).2).1), by
    have h : Continuous fun x : GA.E P.lab (productIndex I J) =>
        Φ.symm (joinMap P (productIndex I J) (x, 0)) :=
      Φ.symm.continuous.comp ((joinMap P (productIndex I J)).continuous.comp
        (continuous_id.prod_mk continuous_const))
    exact (continuous_fst.comp ((ImplicitAtlas.Full.GA.NormalProduct.coordinates A.lab
        (Finset.subset_univ I)).continuous.comp (continuous_fst.comp h))).prod_mk
      (continuous_fst.comp ((ImplicitAtlas.Full.GA.NormalProduct.coordinates B.lab
        (Finset.subset_univ J)).continuous.comp (continuous_snd.comp h)))⟩

/-- A continuous inverse of the complementary product coordinate map. -/
def prodOutInv (I : Finset ι) (J : Finset κ) :
    C(GA.E P.lab (Finset.univ \ productIndex I J),
      GA.E A.lab (Finset.univ \ I) × GA.E B.lab (Finset.univ \ J)) :=
  ⟨fun x =>
    ((ImplicitAtlas.Full.GA.NormalProduct.coordinates A.lab (Finset.subset_univ I)
        (Φ.symm (joinMap P (productIndex I J) (0, x))).1).2,
      (ImplicitAtlas.Full.GA.NormalProduct.coordinates B.lab (Finset.subset_univ J)
        (Φ.symm (joinMap P (productIndex I J) (0, x))).2).2), by
    have h : Continuous fun x : GA.E P.lab (Finset.univ \ productIndex I J) =>
        Φ.symm (joinMap P (productIndex I J) (0, x)) :=
      Φ.symm.continuous.comp ((joinMap P (productIndex I J)).continuous.comp
        (continuous_const.prod_mk continuous_id))
    exact (continuous_snd.comp ((ImplicitAtlas.Full.GA.NormalProduct.coordinates A.lab
        (Finset.subset_univ I)).continuous.comp (continuous_fst.comp h))).prod_mk
      (continuous_snd.comp ((ImplicitAtlas.Full.GA.NormalProduct.coordinates B.lab
        (Finset.subset_univ J)).continuous.comp (continuous_snd.comp h)))⟩

theorem coords_joinMap (I : Finset ι) (a : GA.E A.lab I) (c : GA.E A.lab (Finset.univ \ I)) :
    ImplicitAtlas.Full.GA.NormalProduct.coordinates A.lab (Finset.subset_univ I)
      (joinMap A I (a, c)) = (a, c) :=
  (ImplicitAtlas.Full.GA.NormalProduct.coordinates A.lab
    (Finset.subset_univ I)).apply_symm_apply (a, c)

theorem prodInInv_prodIn (hΦ : IsProductObsEquiv Φ) (I : Finset ι) (J : Finset κ)
    (v : GA.E A.lab I × GA.E B.lab J) :
    prodInInv A B P Φ I J (prodIn A B P Φ I J v) = v := by
  obtain ⟨a, b⟩ := v
  have h := prod_coords A B P Φ hΦ I J a 0 b 0
  rw [prodOut_zero] at h
  have e : Φ.symm (joinMap P (productIndex I J) (prodIn A B P Φ I J (a, b), 0)) =
      (joinMap A I (a, 0), joinMap B J (b, 0)) := by
    rw [← h, Φ.symm_apply_apply]
  change (_, _) = (a, b)
  rw [e, coords_joinMap, coords_joinMap]

theorem prodIn_prodInInv (hΦ : IsProductObsEquiv Φ) (I : Finset ι) (J : Finset κ)
    (x : GA.E P.lab (productIndex I J)) :
    prodIn A B P Φ I J (prodInInv A B P Φ I J x) = x := by
  obtain ⟨a, c, h1⟩ := joinMap_surj A I (Φ.symm (joinMap P (productIndex I J) (x, 0))).1
  obtain ⟨b, e, h2⟩ := joinMap_surj B J (Φ.symm (joinMap P (productIndex I J) (x, 0))).2
  have h := prod_coords A B P Φ hΦ I J a c b e
  rw [h1, h2, Prod.mk.eta, Φ.apply_symm_apply] at h
  have h3 := (Prod.mk.inj (joinMap_injective P (productIndex I J) h)).1
  have h4 : prodInInv A B P Φ I J x = (a, b) := by
    change (_, _) = (a, b)
    rw [← h1, ← h2, coords_joinMap, coords_joinMap]
  rw [h4, ← h3]

theorem prodOutInv_prodOut (hΦ : IsProductObsEquiv Φ) (I : Finset ι) (J : Finset κ)
    (v : GA.E A.lab (Finset.univ \ I) × GA.E B.lab (Finset.univ \ J)) :
    prodOutInv A B P Φ I J (prodOut A B P Φ I J v) = v := by
  obtain ⟨c, e⟩ := v
  have h := prod_coords A B P Φ hΦ I J 0 c 0 e
  rw [prodIn_zero] at h
  have e' : Φ.symm (joinMap P (productIndex I J) (0, prodOut A B P Φ I J (c, e))) =
      (joinMap A I (0, c), joinMap B J (0, e)) := by
    rw [← h, Φ.symm_apply_apply]
  change (_, _) = (c, e)
  rw [e', coords_joinMap, coords_joinMap]

theorem prodOut_prodOutInv (hΦ : IsProductObsEquiv Φ) (I : Finset ι) (J : Finset κ)
    (x : GA.E P.lab (Finset.univ \ productIndex I J)) :
    prodOut A B P Φ I J (prodOutInv A B P Φ I J x) = x := by
  obtain ⟨a, c, h1⟩ := joinMap_surj A I (Φ.symm (joinMap P (productIndex I J) (0, x))).1
  obtain ⟨b, e, h2⟩ := joinMap_surj B J (Φ.symm (joinMap P (productIndex I J) (0, x))).2
  have h := prod_coords A B P Φ hΦ I J a c b e
  rw [h1, h2, Prod.mk.eta, Φ.apply_symm_apply] at h
  have h3 := (Prod.mk.inj (joinMap_injective P (productIndex I J) h)).2
  have h4 : prodOutInv A B P Φ I J x = (c, e) := by
    change (_, _) = (c, e)
    rw [← h1, ← h2, coords_joinMap, coords_joinMap]
  rw [h4, ← h3]

end Coords

/-! ### Transport of the data of a slice representative -/

section Transport

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
  [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
  (u : GA.NormalProductLaws A R)

theorem transport_rep (M : KSet X) (x : X) (hM : M = pointK x) (I : Finset ι) (y : A.Regular I)
    (p : GA.Foot A.transitions ∅ I y.val (A.base x)) (hx : x ∈ M.1) (n : ℕ)
    (hN : (chainIndex (chainShift A)).f n = 0) (b : (sliceChains A R I M).X n)
    (zx : ((virtualRel A R h).obj M).cycles 0)
    (hzx : (((virtualRel A R h).obj M).iCycles 0).hom zx =
      ((HA.vertexIncl (relDiagram A R h M) I).f 0).hom
        (((twistedChains A R I I M).extendXIso (chainIndex (chainShift A)) hN).inv.hom
          (((sliceChainMap A R I M).f n).hom b)))
    (za : ((virtualRel A R h).obj M).cycles 0)
    (hcls : (((virtualRel A R h).obj M).homologyπ 0).hom za =
      (((virtualRel A R h).obj M).homologyπ 0).hom zx)
    (c1 : ((virtualRel A R h).obj (fullSupport X)).X 0)
    (hc1 : (((virtualRel A R h).obj M).iCycles 0).hom za =
      (((virtualRel A R h).res (fullSupport _) M (Set.subset_univ _)).f 0).hom c1)
    (w : GA.ObsLine A.lab I R) (v : GA.ObsLine A.lab (Finset.univ \ I) R)
    (ζ : (slicePair A R I y).cycles n)
    (hζ : ((slicePair A R I y).iCycles n).hom ζ =
      ((evalChains A.lab Finset.univ _ (sliceChainAct A R I M) (obsCross A R u I w v) ≫
        toPoint (sliceSupport A I M) (y, 0) (slice_point_mem A I M x hx y p)).f n).hom b) :
    ∃ (b' : (sliceChains A R I (pointK x)).X n)
      (zx' za' : ((virtualRel A R h).obj (pointK x)).cycles 0),
      (((virtualRel A R h).obj (pointK x)).iCycles 0).hom zx' =
          ((HA.vertexIncl (relDiagram A R h (pointK x)) I).f 0).hom
            (((twistedChains A R I I (pointK x)).extendXIso (chainIndex (chainShift A)) hN).inv.hom
              (((sliceChainMap A R I (pointK x)).f n).hom b')) ∧
      (((virtualRel A R h).obj (pointK x)).iCycles 0).hom za' =
        (((virtualRel A R h).res (fullSupport _) (pointK x) (Set.subset_univ _)).f 0).hom c1 ∧
      (((virtualRel A R h).obj (pointK x)).homologyπ 0).hom za' =
        (((virtualRel A R h).obj (pointK x)).homologyπ 0).hom zx' ∧
      ((slicePair A R I y).iCycles n).hom ζ =
        ((evalChains A.lab Finset.univ _ (sliceChainAct A R I (pointK x))
            (obsCross A R u I w v) ≫
          toPoint (sliceSupport A I (pointK x)) (y, 0)
            (slice_point_mem A I (pointK x) x (Set.mem_singleton x) y p)).f n).hom b' := by
  subst hM
  exact ⟨b, zx, za, hzx, hc1, hcls, hζ⟩

end Transport

/-! ### Referred values -/

theorem refValue_zsmul {X Z ι μ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [DecidableEq ι] [Fintype ι] [DecidableEq μ]
    {d d' : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (pA : GA.Atlas Z μ d')
    (O : GA.OrientationSystem Z ℤ) (e : GA.OrientationIdentification pA ℤ O) (f : ι → μ)
    (m : ∀ I : Finset ι, C(A.charts.space I, pA.charts.space (I.image f))) (p : Z)
    (sx : R ⊗[ℤ] ↥(O.fiber p)) (I : Finset ι) (y : A.Regular I) (hy : y.val ∉ A.charts.bd I)
    (w : GA.ObsLine A.lab I R) (c : GA.interiorLine A I y R) (k : ℤ)
    (h : RefValue A R pA O e f m p sx I y hy w c) :
    RefValue A R pA O e f m p (k • sx) I y hy w (k • c) := by
  obtain ⟨g, r, hs, y', h1, hf', hy', φ, h2, hφ, hd, χ, h3, hχ, hn, wz, cz, cR, h4, h5, h6,
    h7⟩ := h
  refine ⟨g, k • r, ?_, y', h1, hf', hy', φ, h2, hφ, hd, χ, h3, hχ, hn, wz, cz, cR, h4, h5, h6,
    ?_⟩
  · rw [hs, TensorProduct.smul_tmul']
  · rw [h7, smul_assoc]

/-! ### The closed strata of the factors -/

section Context

variable (c : GeomContext)

/-- The closed stratum of the top stratum of an atlas is the whole corner space. -/
def fullHomeo (t : FlowTriple c.P) (s : c.F.X.Strata t) :
    ↥(VA.closedStratum (c.subB.atlas t s).baseStrata ⟨s, le_refl _⟩) ≃ₜ
      CornerSpace c.F.toFlowCategoryDiagram t s where
  toFun x := x.val
  invFun u := ⟨u, ((c.subB.atlas t s).baseStrata.level u).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

def mR (t : FlowTriple c.P) (s : c.F.X.Strata t)
    (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t s)) :
    C((closedA c.data t (le_refl s)).charts.space I,
      (c.Atl.atlas t s).atlas.charts.space (I.image (Resolution.incIdx c.e t s))) :=
  ⟨fun y => c.hc t s I y.val, (c.hc t s I).continuous.comp continuous_subtype_val⟩

theorem hdimF (t : FlowTriple c.P) (s : c.F.X.Strata t) :
    (c.subB.atlas t s).baseStrata.dim ⟨s, le_refl s⟩ =
      cornerDim c.F.toFlowCategoryDiagram t s := by
  rw [c.subB.baseStrata_eq]
  change (c.F.toFlowCategoryDiagram.stratification t).dim s = _
  rw [c.F.toFlowCategoryDiagram.stratification_dim]
  unfold cornerDim FlowTriple.vdim
  omega

theorem notMem_boundary (t : FlowTriple c.P) (s : c.F.X.Strata t)
    (x : ↥(VA.closedStratum (c.subB.atlas t s).baseStrata ⟨s, le_refl _⟩))
    (hl : (c.subB.atlas t s).baseStrata.level x.val = ⟨s, le_refl _⟩) :
    x ∉ (closedA c.data t (le_refl s)).boundary := by
  intro hx
  have h1 : (c.subB.atlas t s).chartLevel ∅ ((c.subB.atlas t s).atlas.base x.val) <
      ⟨s, le_refl s⟩ := hx
  rw [(c.subB.atlas t s).agree.2.1 x.val, hl] at h1
  exact lt_irrefl _ h1

variable {T A B : FlowTriple c.P} (d : ProdDatum T A B) (sA : c.F.X.Strata A)
  (sB : c.F.X.Strata B)

theorem prodBase_injective : Function.Injective (prodBase c d sA sB) := by
  intro x x' hx
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hbase⟩ :=
    c.Atl.identification.prod_isRestrictionOfProd d sA sB
  have h1 := hbase (x.1.val, x.2.val) (prodBase c d sA sB x) (prodBase_spec c d sA sB x)
  have h2 := hbase (x'.1.val, x'.2.val) (prodBase c d sA sB x)
    (by rw [hx]; exact prodBase_spec c d sA sB x')
  have h3 := (c.Atl.identification.prod d sA sB ∅ ∅).injective (eq_of_heq (h1.trans h2.symm))
  obtain ⟨h4, h5⟩ := Prod.mk.inj h3
  exact Prod.ext (Subtype.ext ((c.Atl.atlas A sA).atlas.base.injective h4))
    (Subtype.ext ((c.Atl.atlas B sB).atlas.base.injective h5))

theorem prodBase_continuous : Continuous (prodBase c d sA sB) := by
  have h : Continuous fun x => (prodBase c d sA sB x).1 := by
    rw [show (fun x => (prodBase c d sA sB x).1) = fun x => c.F.X.toFModuleData.prodMap d
      ((TopCat.tensorHomeo (c.F.X.obj A) (c.F.X.obj B)).symm (x.1.val.val, x.2.val.val))
      from funext (prodBase_spec c d sA sB)]
    have h2 : Continuous fun x : ↥(VA.closedStratum (c.subB.atlas A sA).baseStrata
        ⟨sA, le_refl _⟩) × ↥(VA.closedStratum (c.subB.atlas B sB).baseStrata ⟨sB, le_refl _⟩) =>
        (TopCat.tensorHomeo (c.F.X.obj A) (c.F.X.obj B)).symm (x.1.val.val, x.2.val.val) :=
      (TopCat.tensorHomeo (c.F.X.obj A) (c.F.X.obj B)).symm.continuous.comp
        ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prod_mk
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
    exact (ContinuousMap.continuous_toFun _).comp h2
  exact h.subtype_mk _

def prodHomeo :
    ↥(VA.closedStratum (c.subB.atlas A sA).baseStrata ⟨sA, le_refl _⟩) ×
        ↥(VA.closedStratum (c.subB.atlas B sB).baseStrata ⟨sB, le_refl _⟩) ≃ₜ
      CornerSpace c.F.toFlowCategoryDiagram T (prodStratum c.F.X d sA sB) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (prodBase c d sA sB)
      ⟨prodBase_injective c d sA sB, prodBase_surjective c d sA sB⟩)
    (prodBase_continuous c d sA sB)

theorem hdimP :
    (c.subB.atlas A sA).baseStrata.dim ⟨sA, le_refl sA⟩ +
        (c.subB.atlas B sB).baseStrata.dim ⟨sB, le_refl sB⟩ =
      cornerDim c.F.toFlowCategoryDiagram T (prodStratum c.F.X d sA sB) := by
  rw [hdimF, hdimF]
  unfold cornerDim
  rw [codim_prodStratum]
  have v := ImplicitAtlas.Full.FA.AugmentedCoherence.OddOmega.vdim_prod' d
  push_cast
  omega

end Context

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

end
