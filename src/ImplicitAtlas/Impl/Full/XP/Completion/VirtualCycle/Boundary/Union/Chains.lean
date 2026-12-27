import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.Naturality.Union
import ImplicitAtlas.Specs.Full.VA.VirtualFunctional

/-!
# Virtual cochains of an atlas with two open and closed pieces

For every compactum the relative virtual cochains of a disjoint union split into the two
pieces. The splitting is natural in the compactum, the inclusions of the pieces are natural,
and the obstruction projection is the sum of the projections of the pieces.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.Naturality

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-- A map of pairs with image in the subspace vanishes on relative chains. -/
theorem pairMap_zero {R : Type} [CommRing R] {U V : Type} [TopologicalSpace U]
    [TopologicalSpace V] (S : Set U) (T : Set V) (f : C(U, V)) (hf : Set.MapsTo f S T)
    (h : ∀ x, f x ∈ T) : HA.pairMap R S T f hf = 0 := by
  classical
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨c, rfl⟩ := pair_surj S n x
  change ((HA.pairMap R S T f hf).f n).hom (((HA.singularPairProj R S).f n).hom c) = 0
  rw [pair_natural]
  refine pair_single T n _ (fun τ hτ u => ?_)
  obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hτ)
  exact h _

variable {ι : Type} [DecidableEq ι] {lab : GA.Labels.{0,0} ι}
  {X Y Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]

/-- An open and closed piece of a pre-atlas together with the inclusion of its space. -/
structure Piece (P : GA.PreAtlas X lab) (S : GA.PreAtlas Z lab) where
  E : PreEmb P S
  j : C(X, Z)
  hj : IsOpenEmbedding j
  base : ∀ x, S.base (j x) = E.f ∅ (P.base x)
  bd : ∀ J z, E.f J z ∈ S.charts.bd J ↔ z ∈ P.charts.bd J

/-- Two pieces which decompose every chart. -/
structure Splits {P : GA.PreAtlas X lab} {Q : GA.PreAtlas Y lab} {S : GA.PreAtlas Z lab}
    (A : Piece P S) (B : Piece Q S) : Prop where
  disj : ∀ J, Disjoint (Set.range (A.E.f J)) (Set.range (B.E.f J))
  cover : ∀ J, Set.range (A.E.f J) ∪ Set.range (B.E.f J) = Set.univ

theorem Splits.symm {P : GA.PreAtlas X lab} {Q : GA.PreAtlas Y lab} {S : GA.PreAtlas Z lab}
    {A : Piece P S} {B : Piece Q S} (W : Splits A B) : Splits B A :=
  ⟨fun J => (W.disj J).symm, fun J => by rw [Set.union_comm]; exact W.cover J⟩

namespace Piece

variable {P : GA.PreAtlas X lab} {Q : GA.PreAtlas Y lab} {S : GA.PreAtlas Z lab}
  (A : Piece P S) (B : Piece Q S)

/-- The part of a compactum of the union lying in the piece. -/
def pre (K : KSet Z) : KSet X :=
  ⟨A.j ⁻¹' K.1, (K.2.isClosed.preimage A.j.continuous).isCompact⟩

/-- A compactum of the piece seen in the union. -/
def img (L : KSet X) : KSet Z := ⟨A.j '' L.1, L.2.image A.j.continuous⟩

theorem pre_mono {K K' : KSet Z} (h : K'.1 ⊆ K.1) : (A.pre K').1 ⊆ (A.pre K).1 :=
  Set.preimage_mono h

theorem img_mono {L L' : KSet X} (h : L'.1 ⊆ L.1) : (A.img L').1 ⊆ (A.img L).1 :=
  Set.image_mono h

theorem sub_pre_img (L : KSet X) : L.1 ⊆ (A.pre (A.img L)).1 := Set.subset_preimage_image _ _

theorem pre_img_sub (L : KSet X) : (A.pre (A.img L)).1 ⊆ L.1 :=
  (Set.preimage_image_eq _ A.hj.injective).subset

theorem img_pre_sub (K : KSet Z) : (A.img (A.pre K)).1 ⊆ K.1 := Set.image_preimage_subset _ _

variable [Fintype ι] {d : ℤ} (hP : P.Valid d) (hQ : Q.Valid d) (hS : S.Valid d)

theorem supp_iff (I J : Finset ι) (K : KSet Z)
    (p : ↥(VA.deform (GA.Atlas.ofPre P hP) I J)) :
    A.E.deform hP hS I J p ∈ VA.supp (GA.Atlas.ofPre S hS) I J K ↔
      p ∈ VA.supp (GA.Atlas.ofPre P hP) I J (A.pre K) := by
  constructor
  · rintro ⟨h0, x, hx, hf⟩
    obtain ⟨y, e, hf'⟩ := (A.E.foot _ _ _ _).mp hf
    have hx' : A.j (P.base.symm y) = x := by
      apply S.base.injective
      rw [A.base, P.base.apply_symm_apply]
      exact e.symm
    refine ⟨h0, P.base.symm y, ?_, ?_⟩
    · show A.j (P.base.symm y) ∈ K.1
      rw [hx']
      exact hx
    · show GA.Foot P.transitions ∅ J p.val.2.2 (P.base (P.base.symm y))
      rw [P.base.apply_symm_apply]
      exact hf'
  · rintro ⟨h0, x, hx, hf⟩
    exact ⟨h0, A.j x, hx, (A.E.foot _ _ _ _).mpr ⟨P.base x, A.base x, hf⟩⟩

/-- The other piece misses the supports over the first. -/
theorem other_not_mem (W : Splits A B) (I J : Finset ι) (L : KSet X)
    (q : ↥(VA.deform (GA.Atlas.ofPre Q hQ) I J)) :
    B.E.deform hQ hS I J q ∉ VA.supp (GA.Atlas.ofPre S hS) I J (A.img L) := by
  rintro ⟨_, _, ⟨x, _, rfl⟩, hf⟩
  obtain ⟨y, e, _⟩ := (B.E.foot _ _ _ _).mp hf
  exact Set.disjoint_left.mp (W.disj ∅) ⟨P.base x, (A.base x).symm⟩ ⟨y, e.symm⟩

variable (R : Type) [CommRing R]

/-- The pushforward of relative chains of the piece. -/
def raw (I J : Finset ι) (K : KSet Z) (L : KSet X)
    (hm : ∀ p, A.E.deform hP hS I J p ∈ VA.supp (GA.Atlas.ofPre S hS) I J K →
      p ∈ VA.supp (GA.Atlas.ofPre P hP) I J L) :
    HA.singularPair R (VA.supp (GA.Atlas.ofPre P hP) I J L)ᶜ ⟶
      HA.singularPair R (VA.supp (GA.Atlas.ofPre S hS) I J K)ᶜ :=
  HA.pairMap R _ _ (A.E.deform hP hS I J) (fun p hp h => hp (hm p h))

theorem raw_act (I J : Finset ι) (K : KSet Z) (L : KSet X) (hm) (g : GA.Gamma lab Finset.univ) :
    VA.deformChainAct (GA.Atlas.ofPre P hP) R I J L g ≫ A.raw hP hS R I J K L hm =
      A.raw hP hS R I J K L hm ≫ VA.deformChainAct (GA.Atlas.ofPre S hS) R I J K g := by
  unfold raw VA.deformChainAct
  rw [HA.pairMap_comp, HA.pairMap_comp]
  exact VA.RelativePartial.pairCongr (fun p => (A.E.deform_act hP hS I J g p).symm)

theorem raw_transfer (I J I' J' : Finset ι) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J)
    (K : KSet Z) (L : KSet X) (hm hm') :
    A.raw hP hS R I J K L hm ≫ VA.rawTransfer (GA.Atlas.ofPre S hS) R I J a b c K =
      VA.rawTransfer (GA.Atlas.ofPre P hP) R I J a b c L ≫ A.raw hP hS R I' J' K L hm' := by
  unfold raw VA.rawTransfer
  rw [HA.pairMap_comp, HA.pairMap_comp]
  exact VA.RelativePartial.pairCongr (fun p => A.E.deform_map hP hS I J I' J' a b c p)

theorem raw_res (I J : Finset ι) (K K' : KSet Z) (L L' : KSet X) (hm hm')
    (h : K'.1 ⊆ K.1) (h' : L'.1 ⊆ L.1) :
    A.raw hP hS R I J K L hm ≫ VA.rawRestrict (GA.Atlas.ofPre S hS) R I J K K' h =
      VA.rawRestrict (GA.Atlas.ofPre P hP) R I J L L' h' ≫ A.raw hP hS R I J K' L' hm' := by
  unfold raw VA.rawRestrict
  rw [HA.pairMap_comp, HA.pairMap_comp]
  exact VA.RelativePartial.pairCongr (fun p => rfl)

/-- The pushforward of invariant twisted chains of the piece. -/
def tw (I J : Finset ι) (K : KSet Z) (L : KSet X)
    (hm : ∀ p, A.E.deform hP hS I J p ∈ VA.supp (GA.Atlas.ofPre S hS) I J K →
      p ∈ VA.supp (GA.Atlas.ofPre P hP) I J L) :
    VA.twistedChains (GA.Atlas.ofPre P hP) R I J L ⟶
      VA.twistedChains (GA.Atlas.ofPre S hS) R I J K :=
  VA.fixedMap R lab Finset.univ _ (VA.deformChainAct (GA.Atlas.ofPre P hP) R I J L) _
    (VA.deformChainAct (GA.Atlas.ofPre S hS) R I J K) (A.raw hP hS R I J K L hm)
    (A.raw_act hP hS R I J K L hm)

theorem tw_transfer (I J I' J' : Finset ι) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J)
    (K : KSet Z) (L : KSet X) (hm hm') :
    A.tw hP hS R I J K L hm ≫ VA.twistedTransfer (GA.Atlas.ofPre S hS) R I J a b c K =
      VA.twistedTransfer (GA.Atlas.ofPre P hP) R I J a b c L ≫ A.tw hP hS R I' J' K L hm' := by
  unfold tw VA.twistedTransfer
  exact (VA.fixedMap_comp _ _ _ _ _ _ _ _ _ _ _ _ _).trans
    ((VA.RelativePartial.fixedCongr
      (A.raw_transfer hP hS R I J I' J' a b c K L hm hm')).trans
      (VA.fixedMap_comp _ _ _ _ _ _ _ _ _ _ _ _ _).symm)

theorem tw_res (I J : Finset ι) (K K' : KSet Z) (L L' : KSet X) (hm hm')
    (h : K'.1 ⊆ K.1) (h' : L'.1 ⊆ L.1) :
    A.tw hP hS R I J K L hm ≫ VA.twistedRestrict (GA.Atlas.ofPre S hS) R I J K K' h =
      VA.twistedRestrict (GA.Atlas.ofPre P hP) R I J L L' h' ≫ A.tw hP hS R I J K' L' hm' := by
  unfold tw VA.twistedRestrict
  exact (VA.fixedMap_comp _ _ _ _ _ _ _ _ _ _ _ _ _).trans
    ((VA.RelativePartial.fixedCongr
      (A.raw_res hP hS R I J K K' L L' hm hm' h h')).trans
      (VA.fixedMap_comp _ _ _ _ _ _ _ _ _ _ _ _ _).symm)

/-- The inclusion condition for the part of `K` in the piece. -/
theorem hmPre (I J : Finset ι) (K : KSet Z) (p : ↥(VA.deform (GA.Atlas.ofPre P hP) I J))
    (h : A.E.deform hP hS I J p ∈ VA.supp (GA.Atlas.ofPre S hS) I J K) :
    p ∈ VA.supp (GA.Atlas.ofPre P hP) I J (A.pre K) :=
  (A.supp_iff hP hS I J K p).mp h

/-- The inclusion condition for a compactum of the piece. -/
theorem hmImg (I J : Finset ι) (L : KSet X) (p : ↥(VA.deform (GA.Atlas.ofPre P hP) I J))
    (h : A.E.deform hP hS I J p ∈ VA.supp (GA.Atlas.ofPre S hS) I J (A.img L)) :
    p ∈ VA.supp (GA.Atlas.ofPre P hP) I J L :=
  VA.supp_mono (GA.Atlas.ofPre P hP) I J _ _ (A.pre_img_sub L) (A.hmPre hP hS I J _ p h)

theorem raw_split (W : Splits A B) (I J : Finset ι) (K : KSet Z) :
    ∃ (p1 : HA.singularPair R (VA.supp (GA.Atlas.ofPre S hS) I J K)ᶜ ⟶
          HA.singularPair R (VA.supp (GA.Atlas.ofPre P hP) I J (A.pre K))ᶜ)
      (p2 : HA.singularPair R (VA.supp (GA.Atlas.ofPre S hS) I J K)ᶜ ⟶
          HA.singularPair R (VA.supp (GA.Atlas.ofPre Q hQ) I J (B.pre K))ᶜ),
      Split (A.raw hP hS R I J K (A.pre K) (A.hmPre hP hS I J K))
        (B.raw hQ hS R I J K (B.pre K) (B.hmPre hQ hS I J K)) p1 p2 := by
  refine split_of_bijective _ _ fun n => ?_
  refine pair_bijective (A.E.deform hP hS I J) (B.E.deform hQ hS I J)
    (A.E.deform_embedding hP hS I J) (B.E.deform_embedding hQ hS I J)
    (A.E.deform_open hP hS I J) (B.E.deform_open hQ hS I J) ?_ ?_ _ _ _
    (fun z => not_congr (A.supp_iff hP hS I J K z))
    (fun z => not_congr (B.supp_iff hQ hS I J K z)) _ _ n
  · rw [A.E.deform_range, B.E.deform_range]
    exact Disjoint.preimage _ (W.disj J)
  · rw [A.E.deform_range, B.E.deform_range, ← Set.preimage_union, W.cover J, Set.preimage_univ]

/-- The projection of relative chains onto the piece. -/
def p1 (W : Splits A B) (I J : Finset ι) (K : KSet Z) :
    HA.singularPair R (VA.supp (GA.Atlas.ofPre S hS) I J K)ᶜ ⟶
      HA.singularPair R (VA.supp (GA.Atlas.ofPre P hP) I J (A.pre K))ᶜ :=
  (A.raw_split B hP hQ hS R W I J K).choose

def p2 (W : Splits A B) (I J : Finset ι) (K : KSet Z) :
    HA.singularPair R (VA.supp (GA.Atlas.ofPre S hS) I J K)ᶜ ⟶
      HA.singularPair R (VA.supp (GA.Atlas.ofPre Q hQ) I J (B.pre K))ᶜ :=
  (A.raw_split B hP hQ hS R W I J K).choose_spec.choose

theorem sp (W : Splits A B) (I J : Finset ι) (K : KSet Z) :
    Split (A.raw hP hS R I J K (A.pre K) (A.hmPre hP hS I J K))
      (B.raw hQ hS R I J K (B.pre K) (B.hmPre hQ hS I J K))
      (A.p1 B hP hQ hS R W I J K) (A.p2 B hP hQ hS R W I J K) :=
  (A.raw_split B hP hQ hS R W I J K).choose_spec.choose_spec

theorem p_act (W : Splits A B) (I J : Finset ι) (K : KSet Z) (g : GA.Gamma lab Finset.univ) :
    VA.deformChainAct (GA.Atlas.ofPre S hS) R I J K g ≫ A.p1 B hP hQ hS R W I J K =
        A.p1 B hP hQ hS R W I J K ≫
          VA.deformChainAct (GA.Atlas.ofPre P hP) R I J (A.pre K) g ∧
      VA.deformChainAct (GA.Atlas.ofPre S hS) R I J K g ≫ A.p2 B hP hQ hS R W I J K =
        A.p2 B hP hQ hS R W I J K ≫
          VA.deformChainAct (GA.Atlas.ofPre Q hQ) R I J (B.pre K) g :=
  (A.sp B hP hQ hS R W I J K).natural (A.sp B hP hQ hS R W I J K) _ _ _
    (A.raw_act hP hS R I J K _ _ g).symm (B.raw_act hQ hS R I J K _ _ g).symm

/-- The projection of invariant twisted chains onto the piece. -/
def pr (W : Splits A B) (I J : Finset ι) (K : KSet Z) :
    VA.twistedChains (GA.Atlas.ofPre S hS) R I J K ⟶
      VA.twistedChains (GA.Atlas.ofPre P hP) R I J (A.pre K) :=
  VA.fixedMap R lab Finset.univ _ (VA.deformChainAct (GA.Atlas.ofPre S hS) R I J K) _
    (VA.deformChainAct (GA.Atlas.ofPre P hP) R I J (A.pre K)) (A.p1 B hP hQ hS R W I J K)
    (fun g => (A.p_act B hP hQ hS R W I J K g).1)

def pr' (W : Splits A B) (I J : Finset ι) (K : KSet Z) :
    VA.twistedChains (GA.Atlas.ofPre S hS) R I J K ⟶
      VA.twistedChains (GA.Atlas.ofPre Q hQ) R I J (B.pre K) :=
  VA.fixedMap R lab Finset.univ _ (VA.deformChainAct (GA.Atlas.ofPre S hS) R I J K) _
    (VA.deformChainAct (GA.Atlas.ofPre Q hQ) R I J (B.pre K)) (A.p2 B hP hQ hS R W I J K)
    (fun g => (A.p_act B hP hQ hS R W I J K g).2)

theorem tsplit (W : Splits A B) (I J : Finset ι) (K : KSet Z) :
    Split (A.tw hP hS R I J K (A.pre K) (A.hmPre hP hS I J K))
      (B.tw hQ hS R I J K (B.pre K) (B.hmPre hQ hS I J K))
      (A.pr B hP hQ hS R W I J K) (A.pr' B hP hQ hS R W I J K) :=
  fixed_split lab Finset.univ (A.sp B hP hQ hS R W I J K) (A.raw_act hP hS R I J K _ _)
    (B.raw_act hQ hS R I J K _ _) (fun g => (A.p_act B hP hQ hS R W I J K g).1)
    (fun g => (A.p_act B hP hQ hS R W I J K g).2)

theorem pr_transfer (W : Splits A B) (I J I' J' : Finset ι) (a : I ⊆ I') (b : I' ⊆ J')
    (c : J' ⊆ J) (K : KSet Z) :
    VA.twistedTransfer (GA.Atlas.ofPre S hS) R I J a b c K ≫ A.pr B hP hQ hS R W I' J' K =
      A.pr B hP hQ hS R W I J K ≫
        VA.twistedTransfer (GA.Atlas.ofPre P hP) R I J a b c (A.pre K) :=
  ((A.tsplit B hP hQ hS R W I J K).natural (A.tsplit B hP hQ hS R W I' J' K) _ _ _
    (A.tw_transfer hP hS R I J I' J' a b c K _ _ _)
    (B.tw_transfer hQ hS R I J I' J' a b c K _ _ _)).1

theorem pr_res (W : Splits A B) (I J : Finset ι) (K K' : KSet Z) (h : K'.1 ⊆ K.1) :
    VA.twistedRestrict (GA.Atlas.ofPre S hS) R I J K K' h ≫ A.pr B hP hQ hS R W I J K' =
      A.pr B hP hQ hS R W I J K ≫
        VA.twistedRestrict (GA.Atlas.ofPre P hP) R I J (A.pre K) (A.pre K') (A.pre_mono h) :=
  ((A.tsplit B hP hQ hS R W I J K).natural (A.tsplit B hP hQ hS R W I J K') _ _ _
    (A.tw_res hP hS R I J K K' _ _ _ _ h (A.pre_mono h))
    (B.tw_res hQ hS R I J K K' _ _ _ _ h (B.pre_mono h))).1

/-- Restricting to the part of `K` in the piece is projecting and including. -/
theorem pr_tw (W : Splits A B) (I J : Finset ι) (K : KSet Z) (hm) :
    VA.twistedRestrict (GA.Atlas.ofPre S hS) R I J K (A.img (A.pre K)) (A.img_pre_sub K) =
      A.pr B hP hQ hS R W I J K ≫ A.tw hP hS R I J (A.img (A.pre K)) (A.pre K) hm := by
  have s := A.sp B hP hQ hS R W I J K
  have e1 : A.raw hP hS R I J K (A.pre K) (A.hmPre hP hS I J K) ≫
      VA.rawRestrict (GA.Atlas.ofPre S hS) R I J K (A.img (A.pre K)) (A.img_pre_sub K) =
      A.raw hP hS R I J (A.img (A.pre K)) (A.pre K) hm := by
    unfold raw VA.rawRestrict
    rw [HA.pairMap_comp]
    exact VA.RelativePartial.pairCongr (fun p => rfl)
  have e2 : B.raw hQ hS R I J K (B.pre K) (B.hmPre hQ hS I J K) ≫
      VA.rawRestrict (GA.Atlas.ofPre S hS) R I J K (A.img (A.pre K)) (A.img_pre_sub K) = 0 := by
    unfold raw VA.rawRestrict
    rw [HA.pairMap_comp]
    exact pairMap_zero _ _ _ _ (fun q => A.other_not_mem B hQ hS W I J (A.pre K) q)
  have e : VA.rawRestrict (GA.Atlas.ofPre S hS) R I J K (A.img (A.pre K)) (A.img_pre_sub K) =
      A.p1 B hP hQ hS R W I J K ≫ A.raw hP hS R I J (A.img (A.pre K)) (A.pre K) hm := by
    refine (Category.id_comp _).symm.trans ?_
    rw [← s.sum, Preadditive.add_comp, Category.assoc, Category.assoc, e1, e2, comp_zero,
      add_zero]
  unfold VA.twistedRestrict pr tw
  exact (VA.RelativePartial.fixedCongr e).trans (VA.fixedMap_comp _ _ _ _ _ _ _ _ _ _ _ _ _).symm

/-! ## The interval diagrams -/

variable (h : GA.UnitsAt lab R)

/-- The restriction of the diagram of the union to the piece. -/
def rhoD (W : Splits A B) (K : KSet Z) :
    HA.DiagramHom (VA.relDiagram (GA.Atlas.ofPre S hS) R h K)
      (VA.relDiagram (GA.Atlas.ofPre P hP) R h (A.pre K)) where
  app I J _ := (HA.regradeFunctor R (d + (GA.dimE lab Finset.univ : ℤ))).map
    (A.pr B hP hQ hS R W I J K)
  naturality {I J I' J'} e e' a b := by
    change (VA.transitionWeight lab R h J J' •
        (HA.regradeFunctor R (d + (GA.dimE lab Finset.univ : ℤ))).map
          (VA.twistedTransfer (GA.Atlas.ofPre S hS) R I J a e' b K)) ≫
        (HA.regradeFunctor R (d + (GA.dimE lab Finset.univ : ℤ))).map
          (A.pr B hP hQ hS R W I' J' K) =
      (HA.regradeFunctor R (d + (GA.dimE lab Finset.univ : ℤ))).map
          (A.pr B hP hQ hS R W I J K) ≫
        (VA.transitionWeight lab R h J J' •
          (HA.regradeFunctor R (d + (GA.dimE lab Finset.univ : ℤ))).map
            (VA.twistedTransfer (GA.Atlas.ofPre P hP) R I J a e' b (A.pre K)))
    rw [Linear.smul_comp, Linear.comp_smul, ← Functor.map_comp, ← Functor.map_comp,
      A.pr_transfer B hP hQ hS R W I J I' J' a e' b K]

/-- The inclusion of the diagram of the piece into that of the union. -/
def incD (K : KSet Z) (L : KSet X)
    (hm : ∀ I J p, A.E.deform hP hS I J p ∈ VA.supp (GA.Atlas.ofPre S hS) I J K →
      p ∈ VA.supp (GA.Atlas.ofPre P hP) I J L) :
    HA.DiagramHom (VA.relDiagram (GA.Atlas.ofPre P hP) R h L)
      (VA.relDiagram (GA.Atlas.ofPre S hS) R h K) where
  app I J _ := (HA.regradeFunctor R (d + (GA.dimE lab Finset.univ : ℤ))).map
    (A.tw hP hS R I J K L (hm I J))
  naturality {I J I' J'} e e' a b := by
    change (VA.transitionWeight lab R h J J' •
        (HA.regradeFunctor R (d + (GA.dimE lab Finset.univ : ℤ))).map
          (VA.twistedTransfer (GA.Atlas.ofPre P hP) R I J a e' b L)) ≫
        (HA.regradeFunctor R (d + (GA.dimE lab Finset.univ : ℤ))).map
          (A.tw hP hS R I' J' K L (hm I' J')) =
      (HA.regradeFunctor R (d + (GA.dimE lab Finset.univ : ℤ))).map
          (A.tw hP hS R I J K L (hm I J)) ≫
        (VA.transitionWeight lab R h J J' •
          (HA.regradeFunctor R (d + (GA.dimE lab Finset.univ : ℤ))).map
            (VA.twistedTransfer (GA.Atlas.ofPre S hS) R I J a e' b K))
    rw [Linear.smul_comp, Linear.comp_smul, ← Functor.map_comp, ← Functor.map_comp,
      A.tw_transfer hP hS R I J I' J' a e' b K L (hm I J) (hm I' J')]

/-- The restriction of virtual cochains of the union to the piece. -/
def rho (W : Splits A B) (K : KSet Z) :
    (VA.virtualRel (GA.Atlas.ofPre S hS) R h).obj K ⟶
      (VA.virtualRel (GA.Atlas.ofPre P hP) R h).obj (A.pre K) :=
  HA.totalMap (A.rhoD B hP hQ hS R h W K)

/-- The inclusion of virtual cochains of the piece. -/
def inc (K : KSet Z) (L : KSet X)
    (hm : ∀ I J p, A.E.deform hP hS I J p ∈ VA.supp (GA.Atlas.ofPre S hS) I J K →
      p ∈ VA.supp (GA.Atlas.ofPre P hP) I J L) :
    (VA.virtualRel (GA.Atlas.ofPre P hP) R h).obj L ⟶
      (VA.virtualRel (GA.Atlas.ofPre S hS) R h).obj K :=
  HA.totalMap (A.incD hP hS R h K L hm)

theorem rho_res (W : Splits A B) (K K' : KSet Z) (hK : K'.1 ⊆ K.1) :
    (VA.virtualRel (GA.Atlas.ofPre S hS) R h).res K K' hK ≫ A.rho B hP hQ hS R h W K' =
      A.rho B hP hQ hS R h W K ≫
        (VA.virtualRel (GA.Atlas.ofPre P hP) R h).res (A.pre K) (A.pre K') (A.pre_mono hK) := by
  change HA.totalMap (VA.relDiagramRes (GA.Atlas.ofPre S hS) R h K K' hK) ≫
      HA.totalMap (A.rhoD B hP hQ hS R h W K') =
    HA.totalMap (A.rhoD B hP hQ hS R h W K) ≫
      HA.totalMap (VA.relDiagramRes (GA.Atlas.ofPre P hP) R h (A.pre K) (A.pre K')
        (A.pre_mono hK))
  rw [← HA.totalMap_comp, ← HA.totalMap_comp]
  refine congrArg HA.totalMap (HA.DiagramHom.ext _ _ fun I J _ => ?_)
  change (HA.regradeFunctor R (d + (GA.dimE lab Finset.univ : ℤ))).map
        (VA.twistedRestrict (GA.Atlas.ofPre S hS) R I J K K' hK) ≫
      (HA.regradeFunctor R (d + (GA.dimE lab Finset.univ : ℤ))).map
        (A.pr B hP hQ hS R W I J K') =
    (HA.regradeFunctor R (d + (GA.dimE lab Finset.univ : ℤ))).map
        (A.pr B hP hQ hS R W I J K) ≫
      (HA.regradeFunctor R (d + (GA.dimE lab Finset.univ : ℤ))).map
        (VA.twistedRestrict (GA.Atlas.ofPre P hP) R I J (A.pre K) (A.pre K') (A.pre_mono hK))
  rw [← Functor.map_comp, ← Functor.map_comp, A.pr_res B hP hQ hS R W I J K K' hK]

theorem inc_res (K K' : KSet Z) (L L' : KSet X) (hm hm') (hK : K'.1 ⊆ K.1) (hL : L'.1 ⊆ L.1) :
    A.inc hP hS R h K L hm ≫ (VA.virtualRel (GA.Atlas.ofPre S hS) R h).res K K' hK =
      (VA.virtualRel (GA.Atlas.ofPre P hP) R h).res L L' hL ≫ A.inc hP hS R h K' L' hm' := by
  change HA.totalMap (A.incD hP hS R h K L hm) ≫
      HA.totalMap (VA.relDiagramRes (GA.Atlas.ofPre S hS) R h K K' hK) =
    HA.totalMap (VA.relDiagramRes (GA.Atlas.ofPre P hP) R h L L' hL) ≫
      HA.totalMap (A.incD hP hS R h K' L' hm')
  rw [← HA.totalMap_comp, ← HA.totalMap_comp]
  refine congrArg HA.totalMap (HA.DiagramHom.ext _ _ fun I J _ => ?_)
  change (HA.regradeFunctor R (d + (GA.dimE lab Finset.univ : ℤ))).map
        (A.tw hP hS R I J K L (hm I J)) ≫
      (HA.regradeFunctor R (d + (GA.dimE lab Finset.univ : ℤ))).map
        (VA.twistedRestrict (GA.Atlas.ofPre S hS) R I J K K' hK) =
    (HA.regradeFunctor R (d + (GA.dimE lab Finset.univ : ℤ))).map
        (VA.twistedRestrict (GA.Atlas.ofPre P hP) R I J L L' hL) ≫
      (HA.regradeFunctor R (d + (GA.dimE lab Finset.univ : ℤ))).map
        (A.tw hP hS R I J K' L' (hm' I J))
  rw [← Functor.map_comp, ← Functor.map_comp,
    A.tw_res hP hS R I J K K' L L' (hm I J) (hm' I J) hK hL]

theorem rho_inc (W : Splits A B) (K : KSet Z) (hm) :
    A.rho B hP hQ hS R h W K ≫ A.inc hP hS R h (A.img (A.pre K)) (A.pre K) hm =
      (VA.virtualRel (GA.Atlas.ofPre S hS) R h).res K (A.img (A.pre K)) (A.img_pre_sub K) := by
  change HA.totalMap (A.rhoD B hP hQ hS R h W K) ≫
      HA.totalMap (A.incD hP hS R h (A.img (A.pre K)) (A.pre K) hm) =
    HA.totalMap (VA.relDiagramRes (GA.Atlas.ofPre S hS) R h K (A.img (A.pre K))
      (A.img_pre_sub K))
  rw [← HA.totalMap_comp]
  refine congrArg HA.totalMap (HA.DiagramHom.ext _ _ fun I J _ => ?_)
  change (HA.regradeFunctor R (d + (GA.dimE lab Finset.univ : ℤ))).map
        (A.pr B hP hQ hS R W I J K) ≫
      (HA.regradeFunctor R (d + (GA.dimE lab Finset.univ : ℤ))).map
        (A.tw hP hS R I J (A.img (A.pre K)) (A.pre K) (hm I J)) =
    (HA.regradeFunctor R (d + (GA.dimE lab Finset.univ : ℤ))).map
      (VA.twistedRestrict (GA.Atlas.ofPre S hS) R I J K (A.img (A.pre K)) (A.img_pre_sub K))
  rw [← Functor.map_comp, ← A.pr_tw B hP hQ hS R W I J K (hm I J)]

/-! ## The obstruction projection -/

/-- The obstruction projection of the union restricts to that of the piece. -/
theorem push_piece (hm) :
    VA.Offset.translateMap d (A.inc hP hS R h (VA.fullSupport Z) (VA.fullSupport X) hm) ≫
        VA.virtualPush (GA.Atlas.ofPre S hS) R h =
      VA.virtualPush (GA.Atlas.ofPre P hP) R h := by
  let A' := GA.Atlas.ofPre P hP
  let C := GA.Atlas.ofPre S hS
  let F := HA.regradeFunctor R (d + (GA.dimE lab Finset.univ : ℤ))
  let v := A.incD hP hS R h (VA.fullSupport Z) (VA.fullSupport X) hm
  have hv : ∀ I J e, v.app I J e = F.map (A.E.twisted hP hS R I J) := fun _ _ _ => rfl
  let w : HA.DiagramHom (VA.rawRelDiagram A' R (VA.fullSupport X))
      (VA.rawRelDiagram C R (VA.fullSupport Z)) :=
    { app := fun I J _ => F.map (A.E.twisted hP hS R I J)
      naturality := fun {I J I' J'} e e' a b => by
        change F.map (VA.twistedTransfer A' R I J a e' b (VA.fullSupport X)) ≫
            F.map (A.E.twisted hP hS R I' J') =
          F.map (A.E.twisted hP hS R I J) ≫
            F.map (VA.twistedTransfer C R I J a e' b (VA.fullSupport Z))
        rw [← F.map_comp, ← F.map_comp, A.E.twisted_transfer hP hS R I J I' J' a e' b] }
  have hw : v.comp (VA.toRawHom C R h (VA.fullSupport Z)) =
      (VA.toRawHom A' R h (VA.fullSupport X)).comp w := by
    refine HA.DiagramHom.ext _ _ fun I J e => ?_
    change v.app I J e ≫ (VA.transitionWeight lab R h J ∅ • 𝟙 _) =
      (VA.transitionWeight lab R h J ∅ • 𝟙 _) ≫ F.map (A.E.twisted hP hS R I J)
    rw [hv, Linear.comp_smul, Linear.smul_comp]
    exact congrArg (VA.transitionWeight lab R h J ∅ • ·)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  have key : VA.Offset.translateMap d (HA.totalMap w) ≫ VA.rawPush C R = VA.rawPush A' R := by
    refine HomologicalComplex.hom_ext _ _ fun q =>
      ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    change (VA.rawPush C R).f q ((HA.totalMap w).f (d+q) x) = (VA.rawPush A' R).f q x
    refine VA.flagSum_induction (VA.rawRelDiagram A' R (VA.fullSupport X)) (d+q)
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
        have obst : VA.Offset.translateMap d (F.map (A.E.twisted hP hS R (σ 0) (σ (Fin.last 0)))) ≫
            VA.partialPush C R (σ 0) (σ (Fin.last 0)) =
            VA.partialPush A' R (σ 0) (σ (Fin.last 0)) :=
          (VA.Offset.map_precomp d (GA.dimE lab Finset.univ : ℤ) _ _).trans
            (congrArg (VA.Offset.map d (GA.dimE lab Finset.univ : ℤ))
              (A.E.twisted_obstruction hP hS R (σ 0) (σ (Fin.last 0))))
        refine Eq.trans (congrArg (fun t => (VA.partialPush C R (σ 0) (σ (Fin.last 0))).f q t)
          (cast (F.map (A.E.twisted hP hS R (σ 0) (σ (Fin.last 0)))) hb z)) ?_
        exact congrArg (fun k => k.f q (HA.castX
          (HA.flagValue (VA.rawRelDiagram A' R (VA.fullSupport X)) σ) hb z)) obst
      | succ p =>
        rw [VA.rawPush_positive, VA.rawPush_positive]
  have tm : ∀ {K L M : CochainComplex (ModuleCat.{0} R) ℤ} (a : K ⟶ L) (b : L ⟶ M),
      VA.Offset.translateMap d (a ≫ b) =
        VA.Offset.translateMap d a ≫ VA.Offset.translateMap d b := fun a b => rfl
  have h2 : HA.totalMap v ≫ HA.totalMap (VA.toRawHom C R h (VA.fullSupport Z)) =
      HA.totalMap (VA.toRawHom A' R h (VA.fullSupport X)) ≫ HA.totalMap w := by
    rw [← HA.totalMap_comp, ← HA.totalMap_comp, hw]
  have vC : VA.virtualPush C R h = VA.Offset.translateMap d
      (HA.totalMap (VA.toRawHom C R h (VA.fullSupport Z))) ≫ VA.rawPush C R := rfl
  have vT : VA.virtualPush A' R h = VA.Offset.translateMap d
      (HA.totalMap (VA.toRawHom A' R h (VA.fullSupport X))) ≫ VA.rawPush A' R := rfl
  refine (congrArg (VA.Offset.translateMap d (HA.totalMap v) ≫ ·) vC).trans
    (Eq.trans ?_ vT.symm)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ VA.rawPush C R) ((tm _ _).symm.trans
    ((congrArg (VA.Offset.translateMap d) h2).trans (tm _ _)))).trans ?_
  exact (Category.assoc _ _ _).trans
    (congrArg (VA.Offset.translateMap d (HA.totalMap (VA.toRawHom A' R h
      (VA.fullSupport X))) ≫ ·) key)

/-- The obstruction projection of the union is the sum over the two pieces. -/
theorem push_sum (W : Splits A B) :
    VA.virtualPush (GA.Atlas.ofPre S hS) R h =
      (show VA.Offset.translate d
            ((VA.virtualRel (GA.Atlas.ofPre S hS) R h).obj (VA.fullSupport Z)) ⟶
            VA.vectorMinus R lab Finset.univ from
          VA.Offset.translateMap d (A.rho B hP hQ hS R h W (VA.fullSupport Z)) ≫
            VA.virtualPush (GA.Atlas.ofPre P hP) R h) +
        (show VA.Offset.translate d
            ((VA.virtualRel (GA.Atlas.ofPre S hS) R h).obj (VA.fullSupport Z)) ⟶
            VA.vectorMinus R lab Finset.univ from
          VA.Offset.translateMap d (B.rho A hQ hP hS R h W.symm (VA.fullSupport Z)) ≫
            VA.virtualPush (GA.Atlas.ofPre Q hQ) R h) := by
  have hmA : ∀ I J p, A.E.deform hP hS I J p ∈
      VA.supp (GA.Atlas.ofPre S hS) I J (VA.fullSupport Z) →
      p ∈ VA.supp (GA.Atlas.ofPre P hP) I J (VA.fullSupport X) :=
    fun I J p hp => A.hmPre hP hS I J _ p hp
  have hmB : ∀ I J p, B.E.deform hQ hS I J p ∈
      VA.supp (GA.Atlas.ofPre S hS) I J (VA.fullSupport Z) →
      p ∈ VA.supp (GA.Atlas.ofPre Q hQ) I J (VA.fullSupport Y) :=
    fun I J p hp => B.hmPre hQ hS I J _ p hp
  have hA := A.push_piece hP hS R h hmA
  have hB := B.push_piece hQ hS R h hmB
  have hsum : A.rho B hP hQ hS R h W (VA.fullSupport Z) ≫
        A.inc hP hS R h (VA.fullSupport Z) (VA.fullSupport X) hmA +
      B.rho A hQ hP hS R h W.symm (VA.fullSupport Z) ≫
        B.inc hQ hS R h (VA.fullSupport Z) (VA.fullSupport Y) hmB =
      𝟙 ((VA.virtualRel (GA.Atlas.ofPre S hS) R h).obj (VA.fullSupport Z)) := by
    change HA.totalMap (A.rhoD B hP hQ hS R h W (VA.fullSupport Z)) ≫
          HA.totalMap (A.incD hP hS R h (VA.fullSupport Z) (VA.fullSupport X) hmA) +
        HA.totalMap (B.rhoD A hQ hP hS R h W.symm (VA.fullSupport Z)) ≫
          HA.totalMap (B.incD hQ hS R h (VA.fullSupport Z) (VA.fullSupport Y) hmB) =
      𝟙 (HA.totalDiagram (VA.relDiagram (GA.Atlas.ofPre S hS) R h (VA.fullSupport Z)))
    rw [← HA.totalMap_comp, ← HA.totalMap_comp, ← HA.totalMap_id]
    refine totalMap_add_eq _ _ _ fun I J _ m z => ?_
    have key : (HA.regradeFunctor R (d + (GA.dimE lab Finset.univ : ℤ))).map
          (A.pr B hP hQ hS R W I J (VA.fullSupport Z)) ≫
          (HA.regradeFunctor R (d + (GA.dimE lab Finset.univ : ℤ))).map
            (A.tw hP hS R I J (VA.fullSupport Z) (VA.fullSupport X) (hmA I J)) +
        (HA.regradeFunctor R (d + (GA.dimE lab Finset.univ : ℤ))).map
          (B.pr A hQ hP hS R W.symm I J (VA.fullSupport Z)) ≫
          (HA.regradeFunctor R (d + (GA.dimE lab Finset.univ : ℤ))).map
            (B.tw hQ hS R I J (VA.fullSupport Z) (VA.fullSupport Y) (hmB I J)) =
        𝟙 _ := by
      haveI : (HA.regradeFunctor R (d + (GA.dimE lab Finset.univ : ℤ))).Additive :=
        inferInstanceAs ((ImplicitAtlas.chainIndex
          (d + (GA.dimE lab Finset.univ : ℤ))).extendFunctor (ModuleCat.{0} R)).Additive
      rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add]
      refine (congrArg _ ?_).trans (CategoryTheory.Functor.map_id _ _)
      have hsp := (A.tsplit B hP hQ hS R W I J (VA.fullSupport Z)).sum
      have hsw : B.pr A hQ hP hS R W.symm I J (VA.fullSupport Z) ≫
            B.tw hQ hS R I J (VA.fullSupport Z) (VA.fullSupport Y) (hmB I J) =
          A.pr' B hP hQ hS R W I J (VA.fullSupport Z) ≫
            B.tw hQ hS R I J (VA.fullSupport Z) (VA.fullSupport Y) (hmB I J) := by
        have e : B.pr A hQ hP hS R W.symm I J (VA.fullSupport Z) =
            A.pr' B hP hQ hS R W I J (VA.fullSupport Z) := by
          have s := B.tsplit A hQ hP hS R W.symm I J (VA.fullSupport Z)
          have t := A.tsplit B hP hQ hS R W I J (VA.fullSupport Z)
          have t' : Split (B.tw hQ hS R I J (VA.fullSupport Z) (B.pre (VA.fullSupport Z))
                (B.hmPre hQ hS I J _))
              (A.tw hP hS R I J (VA.fullSupport Z) (A.pre (VA.fullSupport Z))
                (A.hmPre hP hS I J _))
              (A.pr' B hP hQ hS R W I J (VA.fullSupport Z))
              (A.pr B hP hQ hS R W I J (VA.fullSupport Z)) :=
            ⟨t.h22, t.h21, t.h12, t.h11, (add_comm _ _).trans t.sum⟩
          have := (s.natural t' (𝟙 _) (𝟙 _) (𝟙 _) (by rw [Category.comp_id, Category.id_comp])
            (by rw [Category.comp_id, Category.id_comp])).1
          rw [Category.id_comp, Category.comp_id] at this
          exact this.symm
        rw [e]
      rw [hsw]
      exact hsp
    exact congrArg (fun k => k.f m z) key
  have hs : VA.Offset.translateMap d (A.rho B hP hQ hS R h W (VA.fullSupport Z) ≫
          A.inc hP hS R h (VA.fullSupport Z) (VA.fullSupport X) hmA) +
      VA.Offset.translateMap d (B.rho A hQ hP hS R h W.symm (VA.fullSupport Z) ≫
          B.inc hQ hS R h (VA.fullSupport Z) (VA.fullSupport Y) hmB) = 𝟙 _ := by
    change VA.Offset.translateMap d (A.rho B hP hQ hS R h W (VA.fullSupport Z) ≫
          A.inc hP hS R h (VA.fullSupport Z) (VA.fullSupport X) hmA +
        B.rho A hQ hP hS R h W.symm (VA.fullSupport Z) ≫
          B.inc hQ hS R h (VA.fullSupport Z) (VA.fullSupport Y) hmB) = 𝟙 _
    rw [hsum]
    rfl
  have h3 := congrArg (fun k => k ≫ VA.virtualPush (GA.Atlas.ofPre S hS) R h) hs
  simp only [Preadditive.add_comp, Category.id_comp] at h3
  refine h3.symm.trans ?_
  refine congrArg₂ (· + ·) ?_ ?_
  · exact (Category.assoc (VA.Offset.translateMap d
        (A.rho B hP hQ hS R h W (VA.fullSupport Z)))
      (VA.Offset.translateMap d (A.inc hP hS R h (VA.fullSupport Z) (VA.fullSupport X) hmA))
      (VA.virtualPush (GA.Atlas.ofPre S hS) R h)).trans
      (congrArg (VA.Offset.translateMap d (A.rho B hP hQ hS R h W (VA.fullSupport Z)) ≫ ·) hA)
  · exact (Category.assoc (VA.Offset.translateMap d
        (B.rho A hQ hP hS R h W.symm (VA.fullSupport Z)))
      (VA.Offset.translateMap d (B.inc hQ hS R h (VA.fullSupport Z) (VA.fullSupport Y) hmB))
      (VA.virtualPush (GA.Atlas.ofPre S hS) R h)).trans
      (congrArg (VA.Offset.translateMap d (B.rho A hQ hP hS R h W.symm (VA.fullSupport Z)) ≫ ·)
        hB)

end Piece

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union
end
