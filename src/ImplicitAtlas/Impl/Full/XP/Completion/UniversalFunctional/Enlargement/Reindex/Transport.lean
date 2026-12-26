import Mathlib
import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.AtlasTransport

/-!
Pardon, arXiv:1309.2370v6, §5.1 and Definition A.7.2 (support for the finite formula (5.1.1)).

A map of implicit atlases over the same space which preserves the supports over every
compactum, and whose maps of deformation spaces have inverses, induces an isomorphism of the
relative virtual cochain K-presheaves (4.2.10).
-/
open CategoryTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA.AugmentedFlow

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Homotopy colimits -/

section Hocolim

variable {R : Type} [CommRing R] {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T]
  [Fintype T]

/-- The restriction of a morphism of homotopy diagrams along a strictly monotone map. -/
def comapHom (φ : S → T) (hφ : StrictMono φ) {G G' : HA.Diagram R T} (f : HA.DiagramHom G G') :
    HA.DiagramHom (comapDiagram φ hφ G) (comapDiagram φ hφ G') where
  app a b h := f.app (φ a) (φ b) (hφ.monotone h)
  naturality h i l r := f.naturality (hφ.monotone h) (hφ.monotone i) (hφ.monotone l)
    (hφ.monotone r)

theorem reindexTotal_natural (φ : S → T) (hφ : StrictMono φ) {G G' : HA.Diagram R T}
    (f : HA.DiagramHom G G') :
    HA.totalMap (comapHom φ hφ f) ≫ reindexTotal φ hφ G' =
      reindexTotal φ hφ G ≫ HA.totalMap f := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  show reindexSum φ hφ G' q (HA.flagSumMap (comapHom φ hφ f) q x) =
    HA.flagSumMap f q (reindexSum φ hφ G q x)
  refine flagSum_induction (comapDiagram φ hφ G) q
    (P := fun x => reindexSum φ hφ G' q (HA.flagSumMap (comapHom φ hφ f) q x) =
      HA.flagSumMap f q (reindexSum φ hφ G q x)) ?_ ?_ ?_ x
  · simp only [map_zero]
  · intro a b ha hb
    simp only [map_add, ha, hb]
  · intro p σ z
    rw [HA.flagSumMap_in, HA.flagColumnMap_in, reindexSum_in, reindexColumn_in, reindexSum_in,
      reindexColumn_in, HA.flagSumMap_in, HA.flagColumnMap_in]
    rfl

theorem totalMap_isIso {F G : HA.Diagram R S} (u : HA.DiagramHom F G)
    (hu : ∀ (a b : S) (h : a ≤ b), IsIso (u.app a b h)) : IsIso (HA.totalMap u) := by
  let v : HA.DiagramHom G F :=
    { app := fun a b h => letI := hu a b h; inv (u.app a b h)
      naturality := fun h i l r => by
        letI := hu _ _ h
        letI := hu _ _ i
        dsimp only
        rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, u.naturality] }
  have h1 : HA.DiagramHom.comp u v = HA.DiagramHom.id F := by
    refine HA.DiagramHom.ext _ _ fun a b h => ?_
    letI := hu a b h
    exact IsIso.hom_inv_id (u.app a b h)
  have h2 : HA.DiagramHom.comp v u = HA.DiagramHom.id G := by
    refine HA.DiagramHom.ext _ _ fun a b h => ?_
    letI := hu a b h
    exact IsIso.inv_hom_id (u.app a b h)
  refine ⟨HA.totalMap v, ?_, ?_⟩
  · rw [← HA.totalMap_comp, h1, HA.totalMap_id]
  · rw [← HA.totalMap_comp, h2, HA.totalMap_id]

omit [Fintype S] [Fintype T] in
theorem pushFlag_injective (φ : S → T) (hφ : StrictMono φ) (hinj : Function.Injective φ)
    (p : ℕ) :
    Function.Injective (pushFlag φ hφ : HA.BarFlag S p → HA.BarFlag T p) := by
  intro σ τ h
  refine DFunLike.ext _ _ fun i => hinj ?_
  exact DFunLike.congr_fun h i

theorem pushFlag_surjective (φ : S ≃o T) (hφ : StrictMono φ) (p : ℕ) :
    Function.Surjective (pushFlag φ hφ : HA.BarFlag S p → HA.BarFlag T p) := by
  intro τ
  refine ⟨τ.trans φ.symm.toOrderEmbedding, DFunLike.ext _ _ fun i => ?_⟩
  exact φ.apply_symm_apply (τ i)

theorem reindexColumn_injective (φ : S → T) (hφ : StrictMono φ)
    (hinj : Function.Injective φ) (G : HA.Diagram R T) (p : ℕ) (a : ℤ) : Function.Injective (reindexColumn φ hφ G p a) := by
  classical
  intro x y h
  refine DirectSum.ext_component R fun σ => ?_
  have key : ∀ z : HA.flagColumn (comapDiagram φ hφ G) p a,
      DirectSum.component R (HA.BarFlag T p) (fun τ => ↥((HA.flagValue G τ).X a))
          (pushFlag φ hφ σ) (reindexColumn φ hφ G p a z) =
        DirectSum.component R (HA.BarFlag S p)
          (fun τ => ↥((HA.flagValue (comapDiagram φ hφ G) τ).X a)) σ z := by
    have e : (DirectSum.component R (HA.BarFlag T p) (fun τ => ↥((HA.flagValue G τ).X a))
          (pushFlag φ hφ σ)).comp (reindexColumn φ hφ G p a) =
        DirectSum.component R (HA.BarFlag S p)
          (fun τ => ↥((HA.flagValue (comapDiagram φ hφ G) τ).X a)) σ := by
      refine DirectSum.linearMap_ext R fun τ => LinearMap.ext fun w => ?_
      show DirectSum.component R (HA.BarFlag T p) (fun τ => ↥((HA.flagValue G τ).X a))
          (pushFlag φ hφ σ) (reindexColumn φ hφ G p a
            (HA.flagIn (comapDiagram φ hφ G) p a τ w)) =
        DirectSum.component R (HA.BarFlag S p)
          (fun τ => ↥((HA.flagValue (comapDiagram φ hφ G) τ).X a)) σ
          (HA.flagIn (comapDiagram φ hφ G) p a τ w)
      rw [reindexColumn_in]
      unfold HA.flagIn
      by_cases hτ : τ = σ
      · subst hτ
        rw [DirectSum.component.lof_self, DirectSum.component.lof_self]
      · have h1 : DirectSum.component R (HA.BarFlag S p)
            (fun τ => ↥((HA.flagValue (comapDiagram φ hφ G) τ).X a)) σ
            (DirectSum.lof R (HA.BarFlag S p)
              (fun τ => ↥((HA.flagValue (comapDiagram φ hφ G) τ).X a)) τ w) = 0 := by
          rw [DirectSum.component.of, dif_neg hτ]
        have h2 : DirectSum.component R (HA.BarFlag T p) (fun τ => ↥((HA.flagValue G τ).X a))
            (pushFlag φ hφ σ) (DirectSum.lof R (HA.BarFlag T p)
              (fun τ => ↥((HA.flagValue G τ).X a)) (pushFlag φ hφ τ) w) = 0 := by
          rw [DirectSum.component.of, dif_neg (fun e => hτ (pushFlag_injective φ hφ hinj p e))]
        rw [h1, h2]
    exact fun z => LinearMap.congr_fun e z
  rw [← key, ← key, h]

theorem reindexSum_injective (φ : S → T) (hφ : StrictMono φ)
    (hinj : Function.Injective φ) (G : HA.Diagram R T) (q : ℤ) :
    Function.Injective (reindexSum φ hφ G q) := by
  classical
  intro x y h
  refine DirectSum.ext_component R fun p => ?_
  have key : ∀ z : HA.flagSum (comapDiagram φ hφ G) q,
      DirectSum.component R ℕ (fun r => HA.flagColumn G r (q + (r : ℤ))) p
          (reindexSum φ hφ G q z) =
        reindexColumn φ hφ G p (q + (p : ℤ))
          (DirectSum.component R ℕ
            (fun r => HA.flagColumn (comapDiagram φ hφ G) r (q + (r : ℤ))) p z) := by
    have e : (DirectSum.component R ℕ (fun r => HA.flagColumn G r (q + (r : ℤ))) p).comp
          (reindexSum φ hφ G q) =
        (reindexColumn φ hφ G p (q + (p : ℤ))).comp
          (DirectSum.component R ℕ
            (fun r => HA.flagColumn (comapDiagram φ hφ G) r (q + (r : ℤ))) p) := by
      refine DirectSum.linearMap_ext R fun r => LinearMap.ext fun w => ?_
      show DirectSum.component R ℕ (fun r => HA.flagColumn G r (q + (r : ℤ))) p
          (reindexSum φ hφ G q (HA.flagSumIn (comapDiagram φ hφ G) r q w)) =
        reindexColumn φ hφ G p (q + (p : ℤ))
          (DirectSum.component R ℕ
            (fun r => HA.flagColumn (comapDiagram φ hφ G) r (q + (r : ℤ))) p
            (HA.flagSumIn (comapDiagram φ hφ G) r q w))
      rw [reindexSum_in]
      unfold HA.flagSumIn
      by_cases hr : r = p
      · subst hr
        rw [DirectSum.component.lof_self, DirectSum.component.lof_self]
      · have h1 : DirectSum.component R ℕ
            (fun r => HA.flagColumn (comapDiagram φ hφ G) r (q + (r : ℤ))) p
            (DirectSum.lof R ℕ
              (fun r => HA.flagColumn (comapDiagram φ hφ G) r (q + (r : ℤ))) r w) = 0 := by
          rw [DirectSum.component.of, dif_neg hr]
        have h2 : DirectSum.component R ℕ (fun r => HA.flagColumn G r (q + (r : ℤ))) p
            (DirectSum.lof R ℕ (fun r => HA.flagColumn G r (q + (r : ℤ))) r
              (reindexColumn φ hφ G r (q + (r : ℤ)) w)) = 0 := by
          rw [DirectSum.component.of, dif_neg hr]
        rw [h1, h2, map_zero]
    exact fun z => LinearMap.congr_fun e z
  apply reindexColumn_injective φ hφ hinj G p (q + (p : ℤ))
  rw [← key, ← key, h]

theorem reindexSum_surjective (φ : S ≃o T) (hφ : StrictMono φ) (G : HA.Diagram R T) (q : ℤ) :
    Function.Surjective (reindexSum φ hφ G q) := by
  intro y
  have h : y ∈ LinearMap.range (reindexSum φ hφ G q) := by
    refine flagSum_induction G q (P := fun y => y ∈ LinearMap.range (reindexSum φ hφ G q))
      (zero_mem _) (fun a b ha hb => add_mem ha hb) ?_ y
    intro p τ z
    obtain ⟨σ, rfl⟩ := pushFlag_surjective φ hφ p τ
    refine ⟨HA.flagSumIn (comapDiagram φ hφ G) p q
      (HA.flagIn (comapDiagram φ hφ G) p (q + (p : ℤ)) σ z), ?_⟩
    rw [reindexSum_in, reindexColumn_in]
  exact h

theorem reindexTotal_isIso (φ : S ≃o T) (hφ : StrictMono φ) (G : HA.Diagram R T) :
    IsIso (reindexTotal φ hφ G) := by
  have h : ∀ q, IsIso ((reindexTotal φ hφ G).f q) := fun q => by
    have hb : Function.Bijective (reindexSum (R := R) φ hφ G q) :=
      ⟨reindexSum_injective _ _ φ.injective _ _, reindexSum_surjective _ _ _ _⟩
    exact (LinearEquiv.ofBijective _ hb).toModuleIso.isIso_hom
  exact HomologicalComplex.Hom.isIso_of_components _

end Hocolim

/-! ## The maps of virtual cochains -/

section Atlas

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {d : ℤ}
  {P : GA.Atlas X ι d} {Q : GA.Atlas X κ d} (φ : AtlasMap P Q)

/-- The map of deformation spaces over the induced map of intervals. -/
abbrev dmap (I J : Finset ι) :
    C(↥(deform P I J), ↥(deform Q (φ.intervalEmb I) (φ.intervalEmb J))) :=
  deformTo φ I J (φ.intervalEmb I) (φ.intervalEmb J) (φ.mem_intervalEmb I) (φ.mem_intervalEmb J)

/-- The supports over every compactum correspond. -/
def SuppIff : Prop :=
  ∀ (I J : Finset ι) (Z : KSet X) (p : ↥(deform P I J)),
    dmap φ I J p ∈ supp Q (φ.intervalEmb I) (φ.intervalEmb J) Z ↔ p ∈ supp P I J Z

/-- The maps of deformation spaces are homeomorphisms. -/
structure DeformInverse where
  inv : ∀ I J : Finset ι,
    C(↥(deform Q (φ.intervalEmb I) (φ.intervalEmb J)), ↥(deform P I J))
  left : ∀ (I J : Finset ι) p, inv I J (dmap φ I J p) = p
  right : ∀ (I J : Finset ι) q, dmap φ I J (inv I J q) = q

variable (hs : SuppIff φ) (R : Type) [CommRing R]

/-- The map of relative singular chains. -/
def raw (I J : Finset ι) (Z : KSet X) :
    HA.singularPair R (supp P I J Z)ᶜ ⟶
      HA.singularPair R (supp Q (φ.intervalEmb I) (φ.intervalEmb J) Z)ᶜ :=
  HA.pairMap R _ _ (dmap φ I J) (fun p hp hq => hp ((hs I J Z p).1 hq))

theorem raw_equivariant (I J : Finset ι) (Z : KSet X) (g : GA.Gamma P.lab Finset.univ) :
    deformChainAct P R I J Z g ≫ raw φ hs R I J Z =
      raw φ hs R I J Z ≫ deformChainAct Q R (φ.intervalEmb I) (φ.intervalEmb J) Z
        (gamEq (φ.fin _ _ φ.mem_univ) g) := by
  unfold deformChainAct raw
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr
    (deformTo_act φ I J _ _ (φ.mem_intervalEmb I) (φ.mem_intervalEmb J) g)

theorem raw_isIso (hinv : DeformInverse φ) (I J : Finset ι) (Z : KSet X) :
    IsIso (raw φ hs R I J Z) := by
  have hm : Set.MapsTo (hinv.inv I J) (supp Q (φ.intervalEmb I) (φ.intervalEmb J) Z)ᶜ
      (supp P I J Z)ᶜ := by
    intro q hq hp
    have h := (hs I J Z (hinv.inv I J q)).2 hp
    rw [hinv.right I J q] at h
    exact hq h
  refine ⟨HA.pairMap R _ _ (hinv.inv I J) hm, ?_, ?_⟩
  · unfold raw
    rw [HA.pairMap_comp]
    refine Eq.trans ?_ (HA.pairMap_id R (supp P I J Z)ᶜ (fun _ h => h))
    exact RelativePartial.pairCongr (fun p => hinv.left I J p)
  · unfold raw
    rw [HA.pairMap_comp]
    refine Eq.trans ?_ (HA.pairMap_id R
      (supp Q (φ.intervalEmb I) (φ.intervalEmb J) Z)ᶜ (fun _ h => h))
    exact RelativePartial.pairCongr (fun q => hinv.right I J q)

/-- The map of invariant twisted chains. -/
def twisted (I J : Finset ι) (Z : KSet X) :
    twistedChains P R I J Z ⟶ twistedChains Q R (φ.intervalEmb I) (φ.intervalEmb J) Z :=
  fixedTransport (φ.fin _ _ φ.mem_univ) R _
    (deformChainAct P R I J Z) _ (deformChainAct Q R (φ.intervalEmb I) (φ.intervalEmb J) Z)
    (raw φ hs R I J Z) (raw_equivariant φ hs R I J Z)

theorem twisted_isIso (hinv : DeformInverse φ) (I J : Finset ι) (Z : KSet X) :
    IsIso (twisted φ hs R I J Z) := by
  have hcomp : ∀ n, IsIso ((twisted φ hs R I J Z).f n) := by
    intro n
    haveI := raw_isIso φ hs R hinv I J Z
    haveI : IsIso ((raw φ hs R I J Z).f n) :=
      (inferInstance : IsIso ((HomologicalComplex.eval _ _ n).map (raw φ hs R I J Z)))
    have h1 : Function.Bijective ((raw φ hs R I J Z).f n).hom :=
      (asIso ((raw φ hs R I J Z).f n)).toLinearEquiv.bijective
    have h2 : Function.Bijective (dualObsMap (φ.fin _ _ φ.mem_univ) R) :=
      (LinearEquiv.dualMap
        (obsLineIso (φ.fin _ _ φ.mem_univ) R).symm.toLinearEquiv).bijective
    let e := TensorProduct.congr (LinearEquiv.ofBijective _ h1) (LinearEquiv.ofBijective _ h2)
    have ht : ∀ w, twistMap (φ.fin _ _ φ.mem_univ) R _ _ (raw φ hs R I J Z) n w = e w :=
      fun w => rfl
    have hb : Function.Bijective ((twisted φ hs R I J Z).f n).hom := by
      constructor
      · intro a b hab
        apply fixedVal_injective R P.lab Finset.univ _ (deformChainAct P R I J Z) n
        have h3 := congrArg (fixedVal R Q.lab Finset.univ _
          (deformChainAct Q R (φ.intervalEmb I) (φ.intervalEmb J) Z) n) hab
        exact e.injective (by rw [← ht, ← ht]; exact h3)
      · intro w
        letI : AddCommGroup ↥(fixedPart R P.lab Finset.univ _ (deformChainAct P R I J Z) n) :=
          Module.addCommMonoidToAddCommGroup R
        set v := fixedVal R Q.lab Finset.univ _
          (deformChainAct Q R (φ.intervalEmb I) (φ.intervalEmb J) Z) n w with hv
        have hfix : e.symm v ∈ fixedPart R P.lab Finset.univ _ (deformChainAct P R I J Z) n := by
          intro g
          apply e.injective
          have h4 := LinearMap.congr_fun (twistMap_diagonal (φ.fin _ _ φ.mem_univ) R _
            (deformChainAct P R I J Z) _
            (deformChainAct Q R (φ.intervalEmb I) (φ.intervalEmb J) Z)
            (raw φ hs R I J Z) (raw_equivariant φ hs R I J Z) g n) (e.symm v)
          simp only [LinearMap.comp_apply, ht, LinearEquiv.apply_symm_apply] at h4
          rw [LinearEquiv.apply_symm_apply, ← h4]
          exact w.property (gamEq (φ.fin _ _ φ.mem_univ) g)
        refine ⟨⟨e.symm v, hfix⟩, ?_⟩
        apply fixedVal_injective R Q.lab Finset.univ _
          (deformChainAct Q R (φ.intervalEmb I) (φ.intervalEmb J) Z) n
        exact (ht _).trans (e.apply_symm_apply v)
    exact (LinearEquiv.ofBijective _ hb).toModuleIso.isIso_hom
  exact HomologicalComplex.Hom.isIso_of_components _

theorem twisted_restrict (I J : Finset ι) (K L : KSet X) (h : L.1 ⊆ K.1) :
    twisted φ hs R I J K ≫
        twistedRestrict Q R (φ.intervalEmb I) (φ.intervalEmb J) K L h =
      twistedRestrict P R I J K L h ≫ twisted φ hs R I J L := by
  unfold twisted twistedRestrict
  apply fixedTransport_natural
  unfold raw rawRestrict
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr fun _ => rfl

theorem twisted_transfer (I J : Finset ι) {I' J' : Finset ι} (a : I ⊆ I') (b : I' ⊆ J')
    (c : J' ⊆ J) (Z : KSet X) :
    twisted φ hs R I J Z ≫
        twistedTransfer Q R (φ.intervalEmb I) (φ.intervalEmb J)
          (φ.intervalEmb.monotone a) (φ.intervalEmb.monotone b) (φ.intervalEmb.monotone c) Z =
      twistedTransfer P R I J a b c Z ≫ twisted φ hs R I' J' Z := by
  unfold twisted twistedTransfer
  apply fixedTransport_natural
  unfold raw rawTransfer
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr
    (fun p => (deformTo_deformMap φ I J _ _ (φ.mem_intervalEmb I) (φ.mem_intervalEmb J)
      (φ.mem_intervalEmb I') (φ.mem_intervalEmb J') a b c _ _ _ p).symm)

/-- The map of relative partial virtual cochains. -/
def part (I J : Finset ι) (Z : KSet X) :
    (partialRel P R I J).obj Z ⟶ (partialRel Q R (φ.intervalEmb I) (φ.intervalEmb J)).obj Z :=
  (HA.regradeFunctor R (d + (GA.dimE P.lab Finset.univ : ℤ))).map (twisted φ hs R I J Z) ≫
    eqToHom (congrArg (fun n : ℤ => (HA.regradeFunctor R n).obj
      (twistedChains Q R (φ.intervalEmb I) (φ.intervalEmb J) Z)) φ.total_eq)

theorem part_isIso (hinv : DeformInverse φ) (I J : Finset ι) (Z : KSet X) :
    IsIso (part φ hs R I J Z) := by
  haveI := twisted_isIso φ hs R hinv I J Z
  unfold part
  infer_instance

theorem part_restrict (I J : Finset ι) (K L : KSet X) (h : L.1 ⊆ K.1) :
    (partialRel P R I J).res K L h ≫ part φ hs R I J L =
      part φ hs R I J K ≫ (partialRel Q R (φ.intervalEmb I) (φ.intervalEmb J)).res K L h := by
  have e := congrArg (HA.regradeFunctor R (d + (GA.dimE P.lab Finset.univ : ℤ))).map
    (twisted_restrict φ hs R I J K L h)
  rw [Functor.map_comp, Functor.map_comp] at e
  have e2 := regradeMap_eqToHom R
    (twistedRestrict Q R (φ.intervalEmb I) (φ.intervalEmb J) K L h) φ.total_eq
  unfold part
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun m => m ≫ eqToHom (congrArg (fun n : ℤ => (HA.regradeFunctor R n).obj
    (twistedChains Q R (φ.intervalEmb I) (φ.intervalEmb J) L)) φ.total_eq)) e.symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (fun m => (HA.regradeFunctor R (d + (GA.dimE P.lab Finset.univ : ℤ))).map
    (twisted φ hs R I J K) ≫ m) e2

theorem part_transfer (I J : Finset ι) {I' J' : Finset ι} (a : I ⊆ I') (b : I' ⊆ J')
    (c : J' ⊆ J) (Z : KSet X) :
    (relTransfer P R I J a b c).app Z ≫ part φ hs R I' J' Z =
      part φ hs R I J Z ≫ (relTransfer Q R (φ.intervalEmb I) (φ.intervalEmb J)
        (φ.intervalEmb.monotone a) (φ.intervalEmb.monotone b)
        (φ.intervalEmb.monotone c)).app Z := by
  have e := congrArg (HA.regradeFunctor R (d + (GA.dimE P.lab Finset.univ : ℤ))).map
    (twisted_transfer φ hs R I J a b c Z)
  rw [Functor.map_comp, Functor.map_comp] at e
  have e2 := regradeMap_eqToHom R
    (twistedTransfer Q R (φ.intervalEmb I) (φ.intervalEmb J) (φ.intervalEmb.monotone a)
      (φ.intervalEmb.monotone b) (φ.intervalEmb.monotone c) Z) φ.total_eq
  rw [relTransfer_app, relTransfer_app]
  unfold part
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun m => m ≫ eqToHom (congrArg (fun n : ℤ => (HA.regradeFunctor R n).obj
    (twistedChains Q R (φ.intervalEmb I') (φ.intervalEmb J') Z)) φ.total_eq)) e.symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (fun m => (HA.regradeFunctor R (d + (GA.dimE P.lab Finset.univ : ℤ))).map
    (twisted φ hs R I J Z) ≫ m) e2

variable (hP : GA.UnitsAt P.lab R) (hQ : GA.UnitsAt Q.lab R)

/-- The morphism of normalized interval diagrams. -/
def diagHom (Z : KSet X) :
    HA.DiagramHom (relDiagram P R hP Z)
      (comapDiagram φ.intervalEmb φ.intervalEmb.strictMono (relDiagram Q R hQ Z)) where
  app I J _ := part φ hs R I J Z
  naturality {I J I' J'} h i l r := by
    change (transitionWeight P.lab R hP J J' • (relTransfer P R I J l i r).app Z) ≫
        part φ hs R I' J' Z =
      part φ hs R I J Z ≫
        (transitionWeight Q.lab R hQ (φ.intervalEmb J) (φ.intervalEmb J') •
          (relTransfer Q R (φ.intervalEmb I) (φ.intervalEmb J) (φ.intervalEmb.monotone l)
            (φ.intervalEmb.monotone i) (φ.intervalEmb.monotone r)).app Z)
    rw [Linear.smul_comp, Linear.comp_smul,
      ← transitionWeight_transport φ R hP hQ J J' _ _ (φ.mem_intervalEmb J)
        (φ.mem_intervalEmb J'),
      part_transfer φ hs R I J l i r Z]

/-- The morphism of relative virtual cochain K-presheaves. -/
def phi : HA.KArrow (virtualRel P R hP) (virtualRel Q R hQ) where
  app Z := HA.totalMap (diagHom φ hs R hP hQ Z) ≫
    reindexTotal φ.intervalEmb φ.intervalEmb.strictMono (relDiagram Q R hQ Z)
  naturality K L h := by
    have hsq : HA.DiagramHom.comp (relDiagramRes P R hP K L h) (diagHom φ hs R hP hQ L) =
        HA.DiagramHom.comp (diagHom φ hs R hP hQ K)
          (comapHom φ.intervalEmb φ.intervalEmb.strictMono (relDiagramRes Q R hQ K L h)) :=
      HA.DiagramHom.ext _ _ fun I J _ => part_restrict φ hs R I J K L h
    change HA.totalMap (relDiagramRes P R hP K L h) ≫
        HA.totalMap (diagHom φ hs R hP hQ L) ≫
          reindexTotal φ.intervalEmb φ.intervalEmb.strictMono (relDiagram Q R hQ L) =
      (HA.totalMap (diagHom φ hs R hP hQ K) ≫
          reindexTotal φ.intervalEmb φ.intervalEmb.strictMono (relDiagram Q R hQ K)) ≫
        HA.totalMap (relDiagramRes Q R hQ K L h)
    rw [← Category.assoc, ← HA.totalMap_comp, hsq, HA.totalMap_comp, Category.assoc,
      Category.assoc, reindexTotal_natural]

theorem phi_vertex (Z : KSet X) (I : Finset ι) :
    HA.vertexIncl (relDiagram P R hP Z) I ≫ (phi φ hs R hP hQ).app Z =
      part φ hs R I I Z ≫ HA.vertexIncl (relDiagram Q R hQ Z) (φ.intervalEmb I) := by
  have h1 : HA.vertexIncl (relDiagram P R hP Z) I ≫ HA.totalMap (diagHom φ hs R hP hQ Z) =
      part φ hs R I I Z ≫ HA.vertexIncl
        (comapDiagram φ.intervalEmb φ.intervalEmb.strictMono (relDiagram Q R hQ Z)) I :=
    HA.vertexIncl_naturality (diagHom φ hs R hP hQ Z) I |>.symm
  have h2 : HA.vertexIncl
        (comapDiagram φ.intervalEmb φ.intervalEmb.strictMono (relDiagram Q R hQ Z)) I ≫
        reindexTotal φ.intervalEmb φ.intervalEmb.strictMono (relDiagram Q R hQ Z) =
      HA.vertexIncl (relDiagram Q R hQ Z) (φ.intervalEmb I) := by
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    show reindexSum φ.intervalEmb φ.intervalEmb.strictMono (relDiagram Q R hQ Z) q
        (HA.vertexInclAux _ I q x) = HA.vertexInclAux (relDiagram Q R hQ Z) (φ.intervalEmb I) q x
    unfold HA.vertexInclAux
    simp only [LinearMap.comp_apply]
    rw [reindexSum_in, reindexColumn_in]
    have hv : pushFlag φ.intervalEmb φ.intervalEmb.strictMono (HA.vertexFlag I) =
        HA.vertexFlag (φ.intervalEmb I) := DFunLike.ext _ _ fun _ => rfl
    have key : ∀ (σ τ : HA.BarFlag (Finset κ) 0) (e : σ = τ) (m : ℤ)
        (z : (HA.flagValue (relDiagram Q R hQ Z) σ).X m)
        (w : (HA.flagValue (relDiagram Q R hQ Z) τ).X m), HEq z w →
        HA.flagIn (relDiagram Q R hQ Z) 0 m σ z = HA.flagIn (relDiagram Q R hQ Z) 0 m τ w := by
      intro σ τ e m z w h
      subst e
      rw [eq_of_heq h]
    exact congrArg (HA.flagSumIn (relDiagram Q R hQ Z) 0 q) (key _ _ hv _ _ _ HEq.rfl)
  unfold phi
  dsimp only
  rw [← Category.assoc, h1, Category.assoc, h2]

theorem phi_isIso (hinv : DeformInverse φ) (Z : KSet X) :
    IsIso ((phi φ hs R hP hQ).app Z) := by
  have h1 : IsIso (HA.totalMap (diagHom φ hs R hP hQ Z)) := by
    have hcomp : ∀ (a b : Finset ι) (h : a ≤ b), IsIso ((diagHom φ hs R hP hQ Z).app a b h) :=
      fun a b _ => part_isIso φ hs R hinv a b Z
    exact totalMap_isIso _ hcomp
  have h2 : IsIso (reindexTotal φ.intervalEmb φ.intervalEmb.strictMono (relDiagram Q R hQ Z)) := by
    let e : Finset ι ≃o Finset κ :=
      { toEquiv := φ.idx.finsetCongr
        map_rel_iff' := fun {_ _} => Finset.map_subset_map }
    exact reindexTotal_isIso e e.strictMono (relDiagram Q R hQ Z)
  unfold phi
  dsimp only
  infer_instance

end Atlas

end ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex
end
