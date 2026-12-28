import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.OddOmega.Unique
import ImplicitAtlas.Impl.Full.VA.ShufflePairNaturality
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.RelAbs

/-!
The boundary of a product chart germ.

If two interior germs of the factor charts have the product germ `v₃` in the product chart, then at
a boundary point of one factor the product of the boundary germ with the interior germ of the other
factor is the boundary germ of `v₃` (with the Koszul sign `(−1)^{n₁}` when the boundary is in the
second factor). The proof builds a product relief cycle from relief cycles of the two factors and
compares the two sections it determines with the uniqueness of sections.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2000000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceProd

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Full.FA.AugmentedCoherence.OddOmega
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

/-! ## Chain level tools -/

section Chains

variable {R : Type} [CommRing R]

/-- Transport of chains along an equality of degrees. -/
def dcast (P : ChainComplex (ModuleCat.{0} R) ℕ) {a b : ℕ} (h : a = b) : P.X a →ₗ[R] P.X b :=
  relCast R (congrArg P.X h)

variable {P Q : ChainComplex (ModuleCat.{0} R) ℕ}

theorem dcast_self {a : ℕ} (h : a = a) (x : P.X a) : dcast P h x = x := rfl

theorem dcast_dcast {a b c : ℕ} (h : a = b) (h' : b = c) (x : P.X a) :
    dcast P h' (dcast P h x) = dcast P (h.trans h') x := by
  subst h
  rfl

theorem dcast_cancel {a b : ℕ} (h : a = b) (h' : b = a) (x : P.X b) :
    dcast P h (dcast P h' x) = x := by
  subst h
  rfl

theorem d_dcast {a b : ℕ} (h : a = b) (c : ℕ) (x : P.X a) :
    (P.d b c).hom (dcast P h x) = (P.d a c).hom x := by
  subst h
  rfl

theorem d_dcast' {a b c : ℕ} (h : b = c) (x : P.X a) :
    (P.d a c).hom x = dcast P h ((P.d a b).hom x) := by
  subst h
  rfl

theorem f_dcast (φ : P ⟶ Q) {a b : ℕ} (h : a = b) (x : P.X a) :
    (φ.f b).hom (dcast P h x) = dcast Q h ((φ.f a).hom x) := by
  subst h
  rfl

theorem f_comm (φ : P ⟶ Q) (a b : ℕ) (x : P.X a) :
    (Q.d a b).hom ((φ.f a).hom x) = (φ.f b).hom ((P.d a b).hom x) :=
  CategoryTheory.congr_fun (φ.comm a b) x

/-- A chain with vanishing boundary, as a cycle. -/
def cyc (P : ChainComplex (ModuleCat.{0} R) ℕ) (k : ℕ) (b : P.X k)
    (h : (P.d k ((ComplexShape.down ℕ).next k)).hom b = 0) : P.cycles k :=
  (P.liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton R (P.X k) b))
    ((ComplexShape.down ℕ).next k) rfl (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      simp [h])).hom 1

theorem iCycles_cyc (k : ℕ) (b : P.X k) (h : (P.d k ((ComplexShape.down ℕ).next k)).hom b = 0) :
    (P.iCycles k).hom (cyc P k b h) = b := by
  have := CategoryTheory.congr_fun
    (P.liftCycles_i (ModuleCat.ofHom (LinearMap.toSpanSingleton R (P.X k) b))
      ((ComplexShape.down ℕ).next k) rfl (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro r
        simp [h])) (1 : R)
  refine this.trans ?_
  exact one_smul R b

theorem isClassOf_iff (k : ℕ) (b : P.X k) (v : P.homology k) :
    GA.IsClassOf P k b v ↔
      ∃ w : P.cycles k, (P.iCycles k).hom w = b ∧ v = (P.homologyπ k).hom w := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨cyc P k b h, iCycles_cyc k b h, rfl⟩
  · rintro ⟨w, rfl, rfl⟩
    have h : (P.d k ((ComplexShape.down ℕ).next k)).hom ((P.iCycles k).hom w) = 0 :=
      LocalProduct.cycle_d P k _ w
    refine ⟨h, ?_⟩
    show (P.homologyπ k).hom w = (P.homologyπ k).hom (cyc P k _ h)
    congr 1
    apply (ModuleCat.mono_iff_injective (P.iCycles k)).mp inferInstance
    rw [iCycles_cyc]

theorem isClassOf_unique {k : ℕ} {b : P.X k} {v v' : P.homology k}
    (h : GA.IsClassOf P k b v) (h' : GA.IsClassOf P k b v') : v = v' := by
  obtain ⟨h1, rfl⟩ := h
  obtain ⟨_, rfl⟩ := h'
  rfl

theorem homologyMap_pi (φ : P ⟶ Q) (n : ℕ) (w : P.cycles n) :
    (HomologicalComplex.homologyMap φ n).hom ((P.homologyπ n).hom w) =
      (Q.homologyπ n).hom ((HomologicalComplex.cyclesMap φ n).hom w) :=
  CategoryTheory.congr_fun (HomologicalComplex.homologyπ_naturality φ n) w

theorem iCycles_cyclesMap (φ : P ⟶ Q) (n : ℕ) (w : P.cycles n) :
    (Q.iCycles n).hom ((HomologicalComplex.cyclesMap φ n).hom w) =
      (φ.f n).hom ((P.iCycles n).hom w) :=
  CategoryTheory.congr_fun (HomologicalComplex.cyclesMap_i φ n) w

/-- Transport of homology along an equality of degrees. -/
def hcast (P : ChainComplex (ModuleCat.{0} R) ℕ) {a b : ℕ} (h : a = b) :
    P.homology a →ₗ[R] P.homology b :=
  relCast R (congrArg (fun n => P.homology n) h)

theorem hcast_heq {a b : ℕ} (h : a = b) (v : P.homology a) : HEq (hcast P h v) v := by
  subst h
  rfl

theorem isClassOf_dcast {a b : ℕ} (h : a = b) {x : P.X a} {v : P.homology a}
    (H : GA.IsClassOf P a x v) : GA.IsClassOf P b (dcast P h x) (hcast P h v) := by
  subst h
  exact H

end Chains

/-! ## Pair maps and shuffles -/

section Pairs

variable {R : Type} [CommRing R]

variable {X Y X' Y' Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
  [TopologicalSpace Y'] [TopologicalSpace Z]

theorem pm_comp (A : Set X) (B : Set Y) (C' : Set Z) (f : C(X, Y)) (g : C(Y, Z))
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g B C') (n : ℕ) (x : (singularPair R A).X n) :
    ((pairMap R B C' g hg).f n).hom (((pairMap R A B f hf).f n).hom x) =
      ((pairMap R A C' (g.comp f) (hg.comp hf)).f n).hom x := by
  rw [← pairMap_comp R A B C' f g hf hg]
  rfl

theorem pm_congr (A : Set X) (B : Set Y) (f g : C(X, Y)) (e : f = g) (hf : Set.MapsTo f A B)
    (n : ℕ) (x : (singularPair R A).X n) :
    ((pairMap R A B f hf).f n).hom x = ((pairMap R A B g (e ▸ hf)).f n).hom x := by
  subst e
  rfl

theorem pm_id (A : Set X) (hf : Set.MapsTo (ContinuousMap.id X) A A) (n : ℕ)
    (x : (singularPair R A).X n) : ((pairMap R A A (ContinuousMap.id X) hf).f n).hom x = x := by
  rw [pairMap_id]
  rfl

theorem shuffle_push (A : Set X) (B : Set Y) (A' : Set X') (B' : Set Y') (f : C(X, X'))
    (g : C(Y, Y')) (hA : Set.MapsTo f A A') (hB : Set.MapsTo g B B') (p q : ℕ)
    (a : (singularPair R A).X p) (b : (singularPair R B).X q) :
    ((pairMap R (relativeShuffleSet A B) (relativeShuffleSet A' B') (f.prodMap g)
        (relativeShuffleSet_mapsTo f g hA hB)).f (p + q)).hom (relativeShuffle R A B p q a b) =
      relativeShuffle R A' B' p q (((pairMap R A A' f hA).f p).hom a)
        (((pairMap R B B' g hB).f q).hom b) :=
  ImplicitAtlas.Full.VA.adjoin_shuffle_natural R A B A' B' f g hA hB p q a b

/-- Vanishing of every boundary of a chain. -/
def IsCyc {A : Set X} {p : ℕ} (a : (singularPair R A).X p) : Prop :=
  ∀ j, ((singularPair R A).d p j).hom a = 0

theorem isCyc_of_next {A : Set X} {p : ℕ} (a : (singularPair R A).X p)
    (h : ((singularPair R A).d p ((ComplexShape.down ℕ).next p)).hom a = 0) : IsCyc a := by
  intro j
  by_cases hj : (ComplexShape.down ℕ).Rel p j
  · have := (ComplexShape.down ℕ).next_eq' hj
    rw [this] at h
    exact h
  · rw [(singularPair R A).shape _ _ hj]
    rfl

theorem isCyc_of_pred {A : Set X} {p : ℕ} (a : (singularPair R A).X p)
    (h : ((singularPair R A).d p (p - 1)).hom a = 0) : IsCyc a := by
  intro j
  by_cases hj : (ComplexShape.down ℕ).Rel p j
  · have hjp : j = p - 1 := by
      rw [ComplexShape.down_Rel] at hj
      omega
    subst hjp
    exact h
  · rw [(singularPair R A).shape _ _ hj]
    rfl

theorem leib_left (l : RelativeShuffleLeibniz R) (A : Set X) (B : Set Y) (p q : ℕ)
    (a : (singularPair R A).X (p + 1)) (b : (singularPair R B).X q) (hb : IsCyc b) :
    ((singularPair R (relativeShuffleSet A B)).d (p + 1 + q) (p + q)).hom
        (relativeShuffle R A B (p + 1) q a b) =
      relativeShuffle R A B p q (((singularPair R A).d (p + 1) p).hom a) b := by
  cases q with
  | zero => exact (l A B).2.2 p a b
  | succ k =>
    have h := (l A B).1 p k a b
    have hb' : ((singularPair R B).d (k + 1) k).hom' b = 0 := hb k
    rw [hb', map_zero, smul_zero, add_zero] at h
    have hk : p + 1 + k = p + (k + 1) := by omega
    rw [d_dcast' hk]
    exact (congrArg (dcast (singularPair R (relativeShuffleSet A B)) hk) h).trans
      (dcast_cancel hk hk.symm _)

theorem leib_right (l : RelativeShuffleLeibniz R) (A : Set X) (B : Set Y) (p q : ℕ)
    (a : (singularPair R A).X p) (b : (singularPair R B).X (q + 1)) (ha : IsCyc a) :
    ((singularPair R (relativeShuffleSet A B)).d (p + (q + 1)) (p + q)).hom
        (relativeShuffle R A B p (q + 1) a b) =
      (-1 : R) ^ p • relativeShuffle R A B p q a (((singularPair R B).d (q + 1) q).hom b) := by
  cases p with
  | zero =>
    rw [pow_zero, one_smul]
    exact (l A B).2.1 q a b
  | succ p =>
    have h := (l A B).1 p q a b
    have ha' : ((singularPair R A).d (p + 1) p).hom' a = 0 := ha p
    rw [ha', map_zero, LinearMap.zero_apply, map_zero, zero_add] at h
    exact h

theorem shuffle_isCyc (l : RelativeShuffleLeibniz R) (A : Set X) (B : Set Y) (p q : ℕ)
    (a : (singularPair R A).X p) (b : (singularPair R B).X q) (ha : IsCyc a) (hb : IsCyc b) :
    IsCyc (relativeShuffle R A B p q a b) := by
  apply isCyc_of_next
  have h := LocalProduct.closed R A B p q l (cyc _ p a (ha _)) (cyc _ q b (hb _))
  change ((singularPair R (relativeShuffleSet A B)).d (p + q) _).hom
    (relativeShuffle R A B p q (((singularPair R A).iCycles p).hom (cyc _ p a (ha _)))
      (((singularPair R B).iCycles q).hom (cyc _ q b (hb _)))) = 0 at h
  rwa [iCycles_cyc, iCycles_cyc] at h

end Pairs

/-! ## Point classes of a pushed shuffle -/

section Cross

variable {R : Type} [CommRing R]

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem pointMap_relCast {S T : Set X} (e : S = T) {B : Set Y} (F : C(X, Y))
    (hF : Set.MapsTo F T B) (n : ℕ) (u : (singularPair R S).homology n) :
    (HomologicalComplex.homologyMap (pairMap R T B F hF) n).hom
        (relCast R (congrArg (fun S => (singularPair R S).homology n) e) u) =
      (HomologicalComplex.homologyMap (pairMap R S B F (e ▸ hF)) n).hom u := by
  subst e
  rfl

theorem mapsTo_shuffle {x : X} {y : Y} {z : Z} (F : C(X × Y, Z))
    (hF : Set.MapsTo F {(x, y)}ᶜ {z}ᶜ) :
    Set.MapsTo F (relativeShuffleSet ({x}ᶜ : Set X) ({y}ᶜ : Set Y)) {z}ᶜ := by
  rw [pointShuffleSet]
  exact hF

theorem push_cross (l : RelativeShuffleLeibniz R) (F : C(X × Y, Z)) (x : X) (y : Y) (z : Z)
    (hF : Set.MapsTo F {(x, y)}ᶜ {z}ᶜ) (p q : ℕ)
    (a : (singularPair R ({x}ᶜ : Set X)).X p) (b : (singularPair R ({y}ᶜ : Set Y)).X q)
    (u : pointH R x p) (v : pointH R y q)
    (hu : GA.IsClassOf _ p a u) (hv : GA.IsClassOf _ q b v) :
    GA.IsClassOf (singularPair R ({z}ᶜ : Set Z)) (p + q)
      (((pairMap R (relativeShuffleSet ({x}ᶜ : Set X) ({y}ᶜ : Set Y)) ({z}ᶜ : Set Z) F
        (mapsTo_shuffle F hF)).f (p + q)).hom (relativeShuffle R _ _ p q a b))
      (pointMap R (x, y) z (p + q) F hF (pointCrossBilinear R l x y p q u v)) := by
  obtain ⟨wa, rfl, rfl⟩ := (isClassOf_iff p a u).1 hu
  obtain ⟨wb, rfl, rfl⟩ := (isClassOf_iff q b v).1 hv
  rw [isClassOf_iff]
  refine ⟨(HomologicalComplex.cyclesMap (pairMap R (relativeShuffleSet ({x}ᶜ : Set X) ({y}ᶜ : Set Y))
    ({z}ᶜ : Set Z) F (mapsTo_shuffle F hF)) (p + q)).hom
      (LocalProduct.shuffleCycle R ({x}ᶜ : Set X) ({y}ᶜ : Set Y) p q l wa wb), ?_, ?_⟩
  · rw [iCycles_cyclesMap, LocalProduct.shuffleCycle_rep]
  · have h := pointCross_rep R l x y p q wa wb
    rw [pointCross, TensorProduct.lift.tmul] at h
    rw [h]
    change (HomologicalComplex.homologyMap (pairMap R ({(x, y)}ᶜ : Set (X × Y)) ({z}ᶜ : Set Z) F hF)
      (p + q)).hom _ = _
    rw [pointMap_relCast (pointShuffleSet x y), homologyMap_pi]

theorem cross_heq (l : RelativeShuffleLeibniz R) (F : C(X × Y, Z)) (x : X) (y : Y) (z : Z)
    (hF : Set.MapsTo F {(x, y)}ᶜ {z}ᶜ) {p p' q q' : ℕ} (hp : p = p') (hq : q = q')
    (a : pointH R x p) (a' : pointH R x p') (ha : HEq a a')
    (b : pointH R y q) (b' : pointH R y q') (hb : HEq b b') :
    HEq (pointMap R (x, y) z (p + q) F hF (pointCrossBilinear R l x y p q a b))
      (pointMap R (x, y) z (p' + q') F hF (pointCrossBilinear R l x y p' q' a' b')) := by
  subst hp
  subst hq
  cases ha
  cases hb
  rfl

end Cross

/-! ## Relief cycles -/

section Relief

variable {R : Type} [CommRing R]
  {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [DecidableEq ι] {d : ℤ}
  {A : GA.Atlas X ι d} {I : Finset ι} {K : KSet (A.Regular I)}

/-- A relief cycle away from the boundary has no boundary chain. -/
theorem chain_isCyc_of_interior (c : GA.ReliefCycle A I R K)
    (hK : ∀ z ∈ K.1, z.val ∉ A.charts.bd I) : IsCyc c.chain := by
  have he : (GA.reliefBdSet A I K)ᶜ = Set.univ := by
    refine Set.eq_univ_of_forall fun y h => ?_
    exact hK y.1 h y.2
  have hs : Subsingleton ((singularPair R (GA.reliefBdSet A I K)ᶜ).X (GA.regDim A I - 1)) := by
    refine subsingleton_of_isZero' ?_
    rw [he]
    exact (HomologicalComplex.eval _ (ComplexShape.down ℕ) _).map_isZero
      (isZero_singularPair_univ R _)
  apply isCyc_of_pred
  rw [c.boundary_eq, Subsingleton.elim c.bdChain 0, map_zero, neg_zero]

theorem bdChain_isCyc (c : GA.ReliefCycle A I R K) : IsCyc c.bdChain :=
  isCyc_of_next _ c.bd_closed

end Relief

section Reps

variable {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [DecidableEq ι] {d : ℤ}
  {A : GA.Atlas X ι d} {I : Finset ι} {K : KSet (A.Regular I)}

theorem rep_int (c : GA.ReliefCycle A I ℤ K) (z : A.Regular I) (hz : z ∈ K.1)
    (h : z.val ∉ A.charts.bd I) (v : GA.chartLine A I z ℤ) :
    c.Represents z hz v ↔
      GA.IsClassOf (singularPair ℤ ({z}ᶜ : Set (A.Regular I))) (GA.regDim A I)
        (c.pointChain z hz) (FA.intPart z h v) := by
  unfold GA.ReliefCycle.Represents
  rw [dif_neg h]
  rfl

theorem rep_bd (c : GA.ReliefCycle A I ℤ K) (z : A.Regular I) (hz : z ∈ K.1)
    (h : z.val ∈ A.charts.bd I) (v : GA.chartLine A I z ℤ) :
    c.Represents z hz v ↔
      GA.IsClassOf (singularPair ℤ ({⟨z, h⟩}ᶜ : Set (GA.BoundaryRegular A I))) (GA.regDim A I - 1)
        (c.pointBdChain z h hz) (FA.bdPart z h v) := by
  unfold GA.ReliefCycle.Represents
  rw [dif_pos h]
  rfl

theorem intPart_zsmul (z : A.Regular I) (h : z.val ∉ A.charts.bd I) (s : ℤ)
    (v : GA.chartLine A I z ℤ) : FA.intPart z h (s • v) = s • FA.intPart z h v := by
  unfold FA.intPart
  rw [map_zsmul]

theorem bdPart_zsmul (z : A.Regular I) (h : z.val ∈ A.charts.bd I) (s : ℤ)
    (v : GA.chartLine A I z ℤ) : FA.bdPart z h (s • v) = s • FA.bdPart z h v := by
  unfold FA.bdPart
  rw [map_zsmul]

end Reps

/-! ## The product of two charts -/

section Product

variable {R : Type} [CommRing R]

variable {X₁ X₂ X₃ ι₁ ι₂ ι₃ : Type} [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁]
  [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂] [TopologicalSpace X₃] [CompactSpace X₃]
  [T2Space X₃] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃] {d₁ d₂ d₃ : ℤ}
  {A₁ : GA.Atlas X₁ ι₁ d₁} {A₂ : GA.Atlas X₂ ι₂ d₂} {A₃ : GA.Atlas X₃ ι₃ d₃}
  {I₁ : Finset ι₁} {I₂ : Finset ι₂} {I₃ : Finset ι₃}

variable (f : A₁.Regular I₁ × A₂.Regular I₂ ≃ₜ A₃.Regular I₃)
  (hbd : ∀ p, (f p).val ∈ A₃.charts.bd I₃ ↔ p.1.val ∈ A₁.charts.bd I₁ ∨ p.2.val ∈ A₂.charts.bd I₂)

/-- The product chart map as a continuous map. -/
def cmap : C(A₁.Regular I₁ × A₂.Regular I₂, A₃.Regular I₃) := ⟨f, f.continuous⟩

/-- The product chart on the boundary of the first factor. -/
def bdMapL : C(GA.BoundaryRegular A₁ I₁ × A₂.Regular I₂, GA.BoundaryRegular A₃ I₃) :=
  ⟨fun z => ⟨f (z.1.1, z.2), (hbd _).2 (Or.inl z.1.2)⟩,
    Continuous.subtype_mk (f.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd)) _⟩

/-- The product chart on the boundary of the second factor. -/
def bdMapR : C(A₁.Regular I₁ × GA.BoundaryRegular A₂ I₂, GA.BoundaryRegular A₃ I₃) :=
  ⟨fun z => ⟨f (z.1, z.2.1), (hbd _).2 (Or.inr z.2.2)⟩,
    Continuous.subtype_mk (f.continuous.comp
      (continuous_fst.prod_mk (continuous_subtype_val.comp continuous_snd))) _⟩

/-- The same maps on the boundary subsets used by relief cycles. -/
def sbdMapL : C(↥(GA.bdSet A₁ I₁) × A₂.Regular I₂, ↥(GA.bdSet A₃ I₃)) :=
  ⟨fun z => ⟨f (z.1.1, z.2), (hbd _).2 (Or.inl z.1.2)⟩,
    Continuous.subtype_mk (f.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd)) _⟩

def sbdMapR : C(A₁.Regular I₁ × ↥(GA.bdSet A₂ I₂), ↥(GA.bdSet A₃ I₃)) :=
  ⟨fun z => ⟨f (z.1, z.2.1), (hbd _).2 (Or.inr z.2.2)⟩,
    Continuous.subtype_mk (f.continuous.comp
      (continuous_fst.prod_mk (continuous_subtype_val.comp continuous_snd))) _⟩

/-- The image of a product of compact sets. -/
def kprod (K₁ : KSet (A₁.Regular I₁)) (K₂ : KSet (A₂.Regular I₂)) : KSet (A₃.Regular I₃) :=
  ⟨f '' (K₁.1 ×ˢ K₂.1), (K₁.2.prod K₂.2).image f.continuous⟩

variable (K₁ : KSet (A₁.Regular I₁)) (K₂ : KSet (A₂.Regular I₂))

theorem mem_kprod {p : A₁.Regular I₁ × A₂.Regular I₂} (hp : f p ∈ (kprod f K₁ K₂).1) :
    p.1 ∈ K₁.1 ∧ p.2 ∈ K₂.1 := by
  obtain ⟨q, hq, e⟩ := hp
  have := f.injective e
  subst this
  exact hq

theorem mapsTo_chain : Set.MapsTo (cmap f) (relativeShuffleSet K₁.1ᶜ K₂.1ᶜ) (kprod f K₁ K₂).1ᶜ := by
  intro p hp h
  obtain ⟨h1, h2⟩ := mem_kprod f K₁ K₂ h
  rcases hp with hp | hp
  · exact hp.1 h1
  · exact hp.2 h2

theorem mapsTo_bdL : Set.MapsTo (sbdMapL f hbd)
    (relativeShuffleSet (GA.reliefBdSet A₁ I₁ K₁)ᶜ K₂.1ᶜ)
    (GA.reliefBdSet A₃ I₃ (kprod f K₁ K₂))ᶜ := by
  intro p hp h
  obtain ⟨h1, h2⟩ := mem_kprod f K₁ K₂ (p := (p.1.1, p.2)) h
  rcases hp with hp | hp
  · exact hp.1 h1
  · exact hp.2 h2

theorem mapsTo_bdR : Set.MapsTo (sbdMapR f hbd)
    (relativeShuffleSet K₁.1ᶜ (GA.reliefBdSet A₂ I₂ K₂)ᶜ)
    (GA.reliefBdSet A₃ I₃ (kprod f K₁ K₂))ᶜ := by
  intro p hp h
  obtain ⟨h1, h2⟩ := mem_kprod f K₁ K₂ (p := (p.1, p.2.1)) h
  rcases hp with hp | hp
  · exact hp.1 h1
  · exact hp.2 h2

variable {K₁ K₂}

/-- The interior chain of the product of two relief cycles, in degree `n`. -/
def pchain (c₁ : GA.ReliefCycle A₁ I₁ R K₁) (c₂ : GA.ReliefCycle A₂ I₂ R K₂) {p q n : ℕ}
    (h₁ : GA.regDim A₁ I₁ = p) (h₂ : GA.regDim A₂ I₂ = q) (e : p + q = n) :
    (singularPair R (kprod f K₁ K₂).1ᶜ).X n :=
  dcast _ e (((pairMap R (relativeShuffleSet K₁.1ᶜ K₂.1ᶜ) (kprod f K₁ K₂).1ᶜ (cmap f)
    (mapsTo_chain f K₁ K₂)).f (p + q)).hom
      (relativeShuffle R K₁.1ᶜ K₂.1ᶜ p q (dcast _ h₁ c₁.chain) (dcast _ h₂ c₂.chain)))

/-- The point restriction of the product chain is the pushed shuffle of the point restrictions. -/
theorem pchain_point (l : RelativeShuffleLeibniz R) (c₁ : GA.ReliefCycle A₁ I₁ R K₁)
    (c₂ : GA.ReliefCycle A₂ I₂ R K₂) {p q n : ℕ}
    (h₁ : GA.regDim A₁ I₁ = p) (h₂ : GA.regDim A₂ I₂ = q) (e : p + q = n)
    (x₁ : A₁.Regular I₁) (x₂ : A₂.Regular I₂) (m₁ : x₁ ∈ K₁.1) (m₂ : x₂ ∈ K₂.1)
    (z : A₃.Regular I₃) (mz : z ∈ (kprod f K₁ K₂).1)
    (hF : Set.MapsTo (cmap f) {(x₁, x₂)}ᶜ {z}ᶜ)
    (u : pointH R x₁ p) (v : pointH R x₂ q)
    (hu : GA.IsClassOf _ p (dcast _ h₁ (c₁.pointChain x₁ m₁)) u)
    (hv : GA.IsClassOf _ q (dcast _ h₂ (c₂.pointChain x₂ m₂)) v) :
    GA.IsClassOf (singularPair R ({z}ᶜ : Set (A₃.Regular I₃))) n
      (((pairMap R (kprod f K₁ K₂).1ᶜ ({z}ᶜ : Set (A₃.Regular I₃)) (ContinuousMap.id _)
        (GA.mapsTo_compl_singleton z mz)).f n).hom (pchain f c₁ c₂ h₁ h₂ e))
      (hcast _ e (pointMap R (x₁, x₂) z (p + q) (cmap f) hF
        (pointCrossBilinear R l x₁ x₂ p q u v))) := by
  have key : ((pairMap R (kprod f K₁ K₂).1ᶜ ({z}ᶜ : Set (A₃.Regular I₃)) (ContinuousMap.id _)
      (GA.mapsTo_compl_singleton z mz)).f n).hom (pchain f c₁ c₂ h₁ h₂ e) =
      dcast _ e (((pairMap R (relativeShuffleSet ({x₁}ᶜ : Set (A₁.Regular I₁))
        ({x₂}ᶜ : Set (A₂.Regular I₂))) ({z}ᶜ : Set (A₃.Regular I₃)) (cmap f)
        (mapsTo_shuffle (cmap f) hF)).f (p + q)).hom (relativeShuffle R _ _ p q
          (dcast _ h₁ (c₁.pointChain x₁ m₁)) (dcast _ h₂ (c₂.pointChain x₂ m₂)))) := by
    unfold pchain
    rw [f_dcast]
    congr 1
    rw [pm_comp]
    have e1 : dcast _ h₁ (c₁.pointChain x₁ m₁) =
        ((pairMap R K₁.1ᶜ ({x₁}ᶜ : Set (A₁.Regular I₁)) (ContinuousMap.id _)
          (GA.mapsTo_compl_singleton x₁ m₁)).f p).hom (dcast _ h₁ c₁.chain) :=
      (f_dcast _ _ _).symm
    have e2 : dcast _ h₂ (c₂.pointChain x₂ m₂) =
        ((pairMap R K₂.1ᶜ ({x₂}ᶜ : Set (A₂.Regular I₂)) (ContinuousMap.id _)
          (GA.mapsTo_compl_singleton x₂ m₂)).f q).hom (dcast _ h₂ c₂.chain) :=
      (f_dcast _ _ _).symm
    rw [e1, e2, ← shuffle_push, pm_comp]
    rfl
  rw [key]
  exact isClassOf_dcast e (push_cross l (cmap f) x₁ x₂ z hF p q _ _ u v hu hv)

/-- The product relief cycle when the second cycle avoids the boundary. -/
def prodCycleL (l : RelativeShuffleLeibniz R) (c₁ : GA.ReliefCycle A₁ I₁ R K₁)
    (c₂ : GA.ReliefCycle A₂ I₂ R K₂) (hK₂ : ∀ z ∈ K₂.1, z.val ∉ A₂.charts.bd I₂)
    {m q : ℕ} (h₁ : GA.regDim A₁ I₁ = m + 1) (h₁' : GA.regDim A₁ I₁ - 1 = m)
    (h₂ : GA.regDim A₂ I₂ = q) (e : m + 1 + q = GA.regDim A₃ I₃)
    (e' : m + q = GA.regDim A₃ I₃ - 1) :
    GA.ReliefCycle A₃ I₃ R (kprod f K₁ K₂) where
  chain := pchain f c₁ c₂ h₁ h₂ e
  bdChain := dcast _ e' (((pairMap R (relativeShuffleSet (GA.reliefBdSet A₁ I₁ K₁)ᶜ K₂.1ᶜ)
    (GA.reliefBdSet A₃ I₃ (kprod f K₁ K₂))ᶜ (sbdMapL f hbd)
    (mapsTo_bdL f hbd K₁ K₂)).f (m + q)).hom
      (relativeShuffle R _ _ m q (dcast _ h₁' c₁.bdChain) (dcast _ h₂ c₂.chain)))
  bd_closed := by
    have ha : IsCyc (dcast _ h₁' c₁.bdChain) := fun j => by
      rw [d_dcast]; exact bdChain_isCyc c₁ j
    have hb : IsCyc (dcast _ h₂ c₂.chain) := fun j => by
      rw [d_dcast]; exact chain_isCyc_of_interior c₂ hK₂ j
    rw [d_dcast, f_comm]
    exact (congrArg _ (shuffle_isCyc l _ _ _ _ _ _ ha hb _)).trans (map_zero _)
  boundary_eq := by
    have hb : IsCyc (dcast _ h₂ c₂.chain) := fun j => by
      rw [d_dcast]; exact chain_isCyc_of_interior c₂ hK₂ j
    have hd : ((singularPair R K₁.1ᶜ).d (m + 1) m).hom (dcast _ h₁ c₁.chain) =
        -(((pairMap R (GA.reliefBdSet A₁ I₁ K₁)ᶜ K₁.1ᶜ (GA.bdSetIncl A₁ I₁)
          (fun _ hy => hy)).f m).hom (dcast _ h₁' c₁.bdChain)) := by
      rw [d_dcast, d_dcast' h₁', c₁.boundary_eq, map_neg, f_dcast]
    have key : ((pairMap R (relativeShuffleSet K₁.1ᶜ K₂.1ᶜ) (kprod f K₁ K₂).1ᶜ (cmap f)
        (mapsTo_chain f K₁ K₂)).f (m + q)).hom (relativeShuffle R K₁.1ᶜ K₂.1ᶜ m q
          (((pairMap R (GA.reliefBdSet A₁ I₁ K₁)ᶜ K₁.1ᶜ (GA.bdSetIncl A₁ I₁)
            (fun _ hy => hy)).f m).hom (dcast _ h₁' c₁.bdChain)) (dcast _ h₂ c₂.chain)) =
        ((pairMap R (GA.reliefBdSet A₃ I₃ (kprod f K₁ K₂))ᶜ (kprod f K₁ K₂).1ᶜ
          (GA.bdSetIncl A₃ I₃) (fun _ hy => hy)).f (m + q)).hom
          (((pairMap R (relativeShuffleSet (GA.reliefBdSet A₁ I₁ K₁)ᶜ K₂.1ᶜ)
            (GA.reliefBdSet A₃ I₃ (kprod f K₁ K₂))ᶜ (sbdMapL f hbd)
            (mapsTo_bdL f hbd K₁ K₂)).f (m + q)).hom
              (relativeShuffle R _ _ m q (dcast _ h₁' c₁.bdChain) (dcast _ h₂ c₂.chain))) := by
      have hb' : dcast _ h₂ c₂.chain =
          ((pairMap R K₂.1ᶜ K₂.1ᶜ (ContinuousMap.id _) (fun _ h => h)).f q).hom
            (dcast _ h₂ c₂.chain) := (pm_id _ _ _ _).symm
      conv_lhs => rw [hb']
      rw [← shuffle_push]
      simp only [pm_comp]
      exact pm_congr _ _ _ _ (ContinuousMap.ext fun _ => rfl) _ _ _
    unfold pchain
    rw [d_dcast, d_dcast' e', f_comm, leib_left l _ _ _ _ _ _ hb, hd]
    simp only [map_neg, LinearMap.neg_apply]
    rw [key]
    exact congrArg Neg.neg (f_dcast _ _ _).symm

theorem prodCycleL_bdChain (l : RelativeShuffleLeibniz R) (c₁ : GA.ReliefCycle A₁ I₁ R K₁)
    (c₂ : GA.ReliefCycle A₂ I₂ R K₂) (hK₂ : ∀ z ∈ K₂.1, z.val ∉ A₂.charts.bd I₂)
    {m q : ℕ} (h₁ : GA.regDim A₁ I₁ = m + 1) (h₁' : GA.regDim A₁ I₁ - 1 = m)
    (h₂ : GA.regDim A₂ I₂ = q) (e : m + 1 + q = GA.regDim A₃ I₃)
    (e' : m + q = GA.regDim A₃ I₃ - 1) :
    (prodCycleL f hbd l c₁ c₂ hK₂ h₁ h₁' h₂ e e').bdChain =
      dcast _ e' (((pairMap R (relativeShuffleSet (GA.reliefBdSet A₁ I₁ K₁)ᶜ K₂.1ᶜ)
        (GA.reliefBdSet A₃ I₃ (kprod f K₁ K₂))ᶜ (sbdMapL f hbd)
        (mapsTo_bdL f hbd K₁ K₂)).f (m + q)).hom
          (relativeShuffle R _ _ m q (dcast _ h₁' c₁.bdChain) (dcast _ h₂ c₂.chain))) := rfl

/-- The product relief cycle when the first cycle avoids the boundary. -/
def prodCycleR (l : RelativeShuffleLeibniz R) (c₁ : GA.ReliefCycle A₁ I₁ R K₁)
    (c₂ : GA.ReliefCycle A₂ I₂ R K₂) (hK₁ : ∀ z ∈ K₁.1, z.val ∉ A₁.charts.bd I₁)
    {p m : ℕ} (h₁ : GA.regDim A₁ I₁ = p) (h₂ : GA.regDim A₂ I₂ = m + 1)
    (h₂' : GA.regDim A₂ I₂ - 1 = m) (e : p + (m + 1) = GA.regDim A₃ I₃)
    (e' : p + m = GA.regDim A₃ I₃ - 1) :
    GA.ReliefCycle A₃ I₃ R (kprod f K₁ K₂) where
  chain := pchain f c₁ c₂ h₁ h₂ e
  bdChain := (-1 : R) ^ p • dcast _ e' (((pairMap R
    (relativeShuffleSet K₁.1ᶜ (GA.reliefBdSet A₂ I₂ K₂)ᶜ)
    (GA.reliefBdSet A₃ I₃ (kprod f K₁ K₂))ᶜ (sbdMapR f hbd)
    (mapsTo_bdR f hbd K₁ K₂)).f (p + m)).hom
      (relativeShuffle R _ _ p m (dcast _ h₁ c₁.chain) (dcast _ h₂' c₂.bdChain)))
  bd_closed := by
    have ha : IsCyc (dcast _ h₁ c₁.chain) := fun j => by
      rw [d_dcast]; exact chain_isCyc_of_interior c₁ hK₁ j
    have hb : IsCyc (dcast _ h₂' c₂.bdChain) := fun j => by
      rw [d_dcast]; exact bdChain_isCyc c₂ j
    rw [map_smul, d_dcast, f_comm]
    refine (congrArg _ ((congrArg _ (shuffle_isCyc l _ _ _ _ _ _ ha hb _)).trans (map_zero _))).trans
      (smul_zero _)
  boundary_eq := by
    have ha : IsCyc (dcast _ h₁ c₁.chain) := fun j => by
      rw [d_dcast]; exact chain_isCyc_of_interior c₁ hK₁ j
    have hd : ((singularPair R K₂.1ᶜ).d (m + 1) m).hom (dcast _ h₂ c₂.chain) =
        -(((pairMap R (GA.reliefBdSet A₂ I₂ K₂)ᶜ K₂.1ᶜ (GA.bdSetIncl A₂ I₂)
          (fun _ hy => hy)).f m).hom (dcast _ h₂' c₂.bdChain)) := by
      rw [d_dcast, d_dcast' h₂', c₂.boundary_eq, map_neg, f_dcast]
    have key : ((pairMap R (relativeShuffleSet K₁.1ᶜ K₂.1ᶜ) (kprod f K₁ K₂).1ᶜ (cmap f)
        (mapsTo_chain f K₁ K₂)).f (p + m)).hom (relativeShuffle R K₁.1ᶜ K₂.1ᶜ p m
          (dcast _ h₁ c₁.chain) (((pairMap R (GA.reliefBdSet A₂ I₂ K₂)ᶜ K₂.1ᶜ (GA.bdSetIncl A₂ I₂)
            (fun _ hy => hy)).f m).hom (dcast _ h₂' c₂.bdChain))) =
        ((pairMap R (GA.reliefBdSet A₃ I₃ (kprod f K₁ K₂))ᶜ (kprod f K₁ K₂).1ᶜ
          (GA.bdSetIncl A₃ I₃) (fun _ hy => hy)).f (p + m)).hom
          (((pairMap R (relativeShuffleSet K₁.1ᶜ (GA.reliefBdSet A₂ I₂ K₂)ᶜ)
            (GA.reliefBdSet A₃ I₃ (kprod f K₁ K₂))ᶜ (sbdMapR f hbd)
            (mapsTo_bdR f hbd K₁ K₂)).f (p + m)).hom
              (relativeShuffle R _ _ p m (dcast _ h₁ c₁.chain) (dcast _ h₂' c₂.bdChain))) := by
      have ha' : dcast _ h₁ c₁.chain =
          ((pairMap R K₁.1ᶜ K₁.1ᶜ (ContinuousMap.id _) (fun _ h => h)).f p).hom
            (dcast _ h₁ c₁.chain) := (pm_id _ _ _ _).symm
      conv_lhs => rw [ha']
      rw [← shuffle_push]
      simp only [pm_comp]
      exact pm_congr _ _ _ _ (ContinuousMap.ext fun _ => rfl) _ _ _
    unfold pchain
    rw [d_dcast, d_dcast' e', f_comm, leib_right l _ _ _ _ _ _ ha, hd]
    simp only [map_neg, map_smul, smul_neg, LinearMap.neg_apply]
    rw [key]
    exact congrArg Neg.neg (congrArg _ (f_dcast _ _ _).symm)

theorem prodCycleR_bdChain (l : RelativeShuffleLeibniz R) (c₁ : GA.ReliefCycle A₁ I₁ R K₁)
    (c₂ : GA.ReliefCycle A₂ I₂ R K₂) (hK₁ : ∀ z ∈ K₁.1, z.val ∉ A₁.charts.bd I₁)
    {p m : ℕ} (h₁ : GA.regDim A₁ I₁ = p) (h₂ : GA.regDim A₂ I₂ = m + 1)
    (h₂' : GA.regDim A₂ I₂ - 1 = m) (e : p + (m + 1) = GA.regDim A₃ I₃)
    (e' : p + m = GA.regDim A₃ I₃ - 1) :
    (prodCycleR f hbd l c₁ c₂ hK₁ h₁ h₂ h₂' e e').bdChain =
      (-1 : R) ^ p • dcast _ e' (((pairMap R
        (relativeShuffleSet K₁.1ᶜ (GA.reliefBdSet A₂ I₂ K₂)ᶜ)
        (GA.reliefBdSet A₃ I₃ (kprod f K₁ K₂))ᶜ (sbdMapR f hbd)
        (mapsTo_bdR f hbd K₁ K₂)).f (p + m)).hom
          (relativeShuffle R _ _ p m (dcast _ h₁ c₁.chain) (dcast _ h₂' c₂.bdChain))) := rfl

theorem prodCycleL_pointBdChain (l : RelativeShuffleLeibniz R) (c₁ : GA.ReliefCycle A₁ I₁ R K₁)
    (c₂ : GA.ReliefCycle A₂ I₂ R K₂) (hK₂ : ∀ z ∈ K₂.1, z.val ∉ A₂.charts.bd I₂)
    {m q : ℕ} (h₁ : GA.regDim A₁ I₁ = m + 1) (h₁' : GA.regDim A₁ I₁ - 1 = m)
    (h₂ : GA.regDim A₂ I₂ = q) (e : m + 1 + q = GA.regDim A₃ I₃)
    (e' : m + q = GA.regDim A₃ I₃ - 1)
    (x₁ : A₁.Regular I₁) (x₂ : A₂.Regular I₂) (m₁ : x₁ ∈ K₁.1) (m₂ : x₂ ∈ K₂.1)
    (hb₁ : x₁.val ∈ A₁.charts.bd I₁)
    (mz : f (x₁, x₂) ∈ (kprod f K₁ K₂).1) (hb : (f (x₁, x₂)).val ∈ A₃.charts.bd I₃)
    (hF : Set.MapsTo (bdMapL f hbd) {(⟨x₁, hb₁⟩, x₂)}ᶜ {⟨f (x₁, x₂), hb⟩}ᶜ) :
    (prodCycleL f hbd l c₁ c₂ hK₂ h₁ h₁' h₂ e e').pointBdChain (f (x₁, x₂)) hb mz =
      dcast _ e' (((pairMap R (relativeShuffleSet ({⟨x₁, hb₁⟩}ᶜ : Set (GA.BoundaryRegular A₁ I₁))
        ({x₂}ᶜ : Set (A₂.Regular I₂)))
        ({⟨f (x₁, x₂), hb⟩}ᶜ : Set (GA.BoundaryRegular A₃ I₃)) (bdMapL f hbd)
        (mapsTo_shuffle (bdMapL f hbd) hF)).f (m + q)).hom (relativeShuffle R _ _ m q
          (dcast _ h₁' (c₁.pointBdChain x₁ hb₁ m₁)) (dcast _ h₂ (c₂.pointChain x₂ m₂)))) := by
  have e1 : dcast _ h₁' (c₁.pointBdChain x₁ hb₁ m₁) =
      ((pairMap R (GA.reliefBdSet A₁ I₁ K₁)ᶜ ({⟨x₁, hb₁⟩}ᶜ : Set (GA.BoundaryRegular A₁ I₁))
        (GA.bdSetIdent A₁ I₁) (GA.mapsTo_bd_singleton x₁ hb₁ m₁)).f m).hom
        (dcast _ h₁' c₁.bdChain) := (f_dcast _ _ _).symm
  have e2 : dcast _ h₂ (c₂.pointChain x₂ m₂) =
      ((pairMap R K₂.1ᶜ ({x₂}ᶜ : Set (A₂.Regular I₂)) (ContinuousMap.id _)
        (GA.mapsTo_compl_singleton x₂ m₂)).f q).hom (dcast _ h₂ c₂.chain) :=
    (f_dcast _ _ _).symm
  rw [e1, e2, ← shuffle_push, pm_comp]
  unfold GA.ReliefCycle.pointBdChain
  rw [prodCycleL_bdChain, f_dcast, pm_comp]
  exact congrArg _ (pm_congr _ _ _ _ (ContinuousMap.ext fun _ => rfl) _ _ _)


theorem prodCycleR_pointBdChain (l : RelativeShuffleLeibniz R) (c₁ : GA.ReliefCycle A₁ I₁ R K₁)
    (c₂ : GA.ReliefCycle A₂ I₂ R K₂) (hK₁ : ∀ z ∈ K₁.1, z.val ∉ A₁.charts.bd I₁)
    {p m : ℕ} (h₁ : GA.regDim A₁ I₁ = p) (h₂ : GA.regDim A₂ I₂ = m + 1)
    (h₂' : GA.regDim A₂ I₂ - 1 = m) (e : p + (m + 1) = GA.regDim A₃ I₃)
    (e' : p + m = GA.regDim A₃ I₃ - 1)
    (x₁ : A₁.Regular I₁) (x₂ : A₂.Regular I₂) (m₁ : x₁ ∈ K₁.1) (m₂ : x₂ ∈ K₂.1)
    (hb₂ : x₂.val ∈ A₂.charts.bd I₂)
    (mz : f (x₁, x₂) ∈ (kprod f K₁ K₂).1) (hb : (f (x₁, x₂)).val ∈ A₃.charts.bd I₃)
    (hF : Set.MapsTo (bdMapR f hbd) {(x₁, ⟨x₂, hb₂⟩)}ᶜ {⟨f (x₁, x₂), hb⟩}ᶜ) :
    (prodCycleR f hbd l c₁ c₂ hK₁ h₁ h₂ h₂' e e').pointBdChain (f (x₁, x₂)) hb mz =
      (-1 : R) ^ p • dcast _ e' (((pairMap R (relativeShuffleSet ({x₁}ᶜ : Set (A₁.Regular I₁))
        ({⟨x₂, hb₂⟩}ᶜ : Set (GA.BoundaryRegular A₂ I₂)))
        ({⟨f (x₁, x₂), hb⟩}ᶜ : Set (GA.BoundaryRegular A₃ I₃)) (bdMapR f hbd)
        (mapsTo_shuffle (bdMapR f hbd) hF)).f (p + m)).hom (relativeShuffle R _ _ p m
          (dcast _ h₁ (c₁.pointChain x₁ m₁)) (dcast _ h₂' (c₂.pointBdChain x₂ hb₂ m₂)))) := by
  have e1 : dcast _ h₁ (c₁.pointChain x₁ m₁) =
      ((pairMap R K₁.1ᶜ ({x₁}ᶜ : Set (A₁.Regular I₁)) (ContinuousMap.id _)
        (GA.mapsTo_compl_singleton x₁ m₁)).f p).hom (dcast _ h₁ c₁.chain) :=
    (f_dcast _ _ _).symm
  have e2 : dcast _ h₂' (c₂.pointBdChain x₂ hb₂ m₂) =
      ((pairMap R (GA.reliefBdSet A₂ I₂ K₂)ᶜ ({⟨x₂, hb₂⟩}ᶜ : Set (GA.BoundaryRegular A₂ I₂))
        (GA.bdSetIdent A₂ I₂) (GA.mapsTo_bd_singleton x₂ hb₂ m₂)).f m).hom
        (dcast _ h₂' c₂.bdChain) := (f_dcast _ _ _).symm
  rw [e1, e2, ← shuffle_push, pm_comp]
  unfold GA.ReliefCycle.pointBdChain
  rw [prodCycleR_bdChain, map_smul, f_dcast, pm_comp]
  exact congrArg _ (congrArg _ (pm_congr _ _ _ _ (ContinuousMap.ext fun _ => rfl) _ _ _))


end Product

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceProd

end
