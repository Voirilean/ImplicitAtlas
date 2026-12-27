/-
XT3_FLOER_AUG_TERMS_PUSH.

Pardon, arXiv:1309.2370v6, §7.3: on the augmented terms, decreasing `u` (the identification of
Definition 7.2.4 (i) followed by the enlargement (4.2.14)) commutes with the pushforward between
closed strata (increasing `s`).

The proof reduces to the summand of a single flag, then to a single pair of chains, where it
follows from two pointwise identities of deformation spaces.
-/
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Diagrams
import ImplicitAtlas.Impl.Full.VA.ExteriorDeformationProduct.Basic
import ImplicitAtlas.Impl.Full.VA.AdjoinObstructions.Coordinates

open CategoryTheory
open scoped TensorProduct DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence
namespace ExtendPush

open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal ImplicitAtlas.Full.FA.AugmentedFlow

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R]

/-! ### Elements of regraded complexes -/

theorem regradeShift_rg {C D : ChainComplex (ModuleCat.{0} R) ℕ} (g : ∀ i : ℕ, C.X i →ₗ[R] D.X i)
    (n n' m m' : ℤ) (e : n' - m' = n - m) (i : ℕ) (hi : n - (i : ℤ) = m)
    (hi' : n' - (i : ℤ) = m') (w : C.X i) :
    regradeShift g n n' m m' e ((RegradedPairing.atDegree C i hi).inv w) =
      (RegradedPairing.atDegree D i hi').inv (g i w) := by
  rw [regradeShift_eq g n n' m m' e i hi]
  exact congrArg (fun z => (RegradedPairing.atDegree D i hi').inv (g i z))
    (RegradedPairing.unpack C i hi w)

theorem regradeMap_eqToHom_rg {C D : ChainComplex (ModuleCat.{0} R) ℕ} (F : C ⟶ D) {a b : ℤ}
    (e : a = b) (p : ℕ) {n : ℤ} (h : a - (p : ℤ) = n) (h' : b - (p : ℤ) = n) (y : C.X p) :
    ((HA.regradeFunctor R a).map F ≫
        eqToHom (congrArg (fun k : ℤ => (HA.regradeFunctor R k).obj D) e)).f n
        ((RegradedPairing.atDegree C p h).inv y) =
      (RegradedPairing.atDegree D p h').inv (F.f p y) := by
  subst e
  rw [eqToHom_refl, Category.comp_id]
  exact RegradedPairing.map_degree F p h y

/-! ### The product (4.2.13) on regraded elements -/

section Adjoin

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (A : GA.Atlas X ι d) (S : Set ι) [Fintype ↥S]
  (g : GA.RestrictionValid A S) (I J : Finset ↥S) (e : I ⊆ J) (K : KSet X)

/-- The chain level pairing underlying (4.2.13). -/
def adjPairing :=
  DeformationProduct.pairing R A.lab S (supp (A.restrict S g) I J K)ᶜ
    (adjoinOldAct A S g I J) (adjoinOldAct_mapsTo A S g I J K)
    (supp A (GA.upSet S I) (GA.upSet S J) K)ᶜ
    (adjoinNewAct A S I J) (adjoinNewAct_mapsTo A S I J K)
    (extendDeformation A S g I J e) (extendDeformation_mapsTo A S g I J e K)
    (fun γ p v => extendDeformation_equivariant A S g I J e p v γ)

theorem adjoinRel_rg (r : ℤ) (p q : ℕ)
    (hp : (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ)) - (p : ℤ) = r)
    (hq : (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) - (q : ℤ) = 0)
    (hpq : (d + (GA.dimE A.lab Finset.univ : ℤ)) - ((p + q : ℕ) : ℤ) = r)
    (x : (twistedChains (A.restrict S g) R I J K).X p)
    (y : (vectorChains R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X q) :
    (adjoinRel A R S g I J e K).f r
        (HA.tensorIn ((partialRel (A.restrict S g) R I J).obj K)
          (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) r r 0 (add_zero r)
          ((RegradedPairing.atDegree (twistedChains (A.restrict S g) R I J K) p hp).inv x ⊗ₜ[R]
            (RegradedPairing.atDegree
              (vectorChains R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) q hq).inv y)) =
      (RegradedPairing.atDegree (twistedChains A R (GA.upSet S I) (GA.upSet S J) K) (p + q) hpq).inv
        (adjPairing (R := R) A S g I J e K p q x y) := by
  change RegradedPairing.total (adjoin_degree A S g) (adjPairing (R := R) A S g I J e K) r _ = _
  refine (RegradedPairing.total_in (adjoin_degree A S g) _ (add_zero r) p q hp hq x y).trans ?_
  rw [mul_zero, show HA.shiftSign R 0 = 1 by unfold HA.shiftSign; exact if_pos (by decide),
    one_smul]
  rfl

end Adjoin

/-! ### Naturality of the chain level pairing -/

theorem pairing_natural {ι : Type} [DecidableEq ι] [Fintype ι] (L : GA.Labels.{0, 0} ι)
    (S : Set ι) [Fintype ↥S]
    {Y₁ : Type} [TopologicalSpace Y₁] (Z₁ : Set Y₁)
    (s₁ : GA.Gamma (L.restrict S) Finset.univ → C(Y₁, Y₁)) (hs₁ : ∀ γ, Set.MapsTo (s₁ γ) Z₁ Z₁)
    {Y₁' : Type} [TopologicalSpace Y₁'] (Z₁' : Set Y₁')
    (t₁ : GA.Gamma L Finset.univ → C(Y₁', Y₁')) (ht₁ : ∀ γ, Set.MapsTo (t₁ γ) Z₁' Z₁')
    (f₁ : C(Y₁ × GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι), Y₁'))
    (hf₁ : Set.MapsTo f₁ (HA.relativeShuffleSet Z₁
      ({0}ᶜ : Set (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))) Z₁')
    (heq₁ : ∀ (γ : GA.Gamma L Finset.univ) (y : Y₁)
        (v : GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)),
      f₁ (s₁ (Adjoin.oldGroup S L γ) y,
        GA.rhoMap L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
          (GA.gammaCompl L (Finset.subset_univ (GA.upSet S Finset.univ)) γ) v) = t₁ γ (f₁ (y, v)))
    {Y₂ : Type} [TopologicalSpace Y₂] (Z₂ : Set Y₂)
    (s₂ : GA.Gamma (L.restrict S) Finset.univ → C(Y₂, Y₂)) (hs₂ : ∀ γ, Set.MapsTo (s₂ γ) Z₂ Z₂)
    {Y₂' : Type} [TopologicalSpace Y₂'] (Z₂' : Set Y₂')
    (t₂ : GA.Gamma L Finset.univ → C(Y₂', Y₂')) (ht₂ : ∀ γ, Set.MapsTo (t₂ γ) Z₂' Z₂')
    (f₂ : C(Y₂ × GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι), Y₂'))
    (hf₂ : Set.MapsTo f₂ (HA.relativeShuffleSet Z₂
      ({0}ᶜ : Set (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))) Z₂')
    (heq₂ : ∀ (γ : GA.Gamma L Finset.univ) (y : Y₂)
        (v : GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)),
      f₂ (s₂ (Adjoin.oldGroup S L γ) y,
        GA.rhoMap L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)
          (GA.gammaCompl L (Finset.subset_univ (GA.upSet S Finset.univ)) γ) v) = t₂ γ (f₂ (y, v)))
    (φ : C(Y₁, Y₂)) (hφ : Set.MapsTo φ Z₁ Z₂) (ψ : C(Y₁', Y₂')) (hψ : Set.MapsTo ψ Z₁' Z₂')
    (hψf : ∀ (y : Y₁) (v : GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)),
      ψ (f₁ (y, v)) = f₂ (φ y, v))
    (F : DeformationProduct.src R L S Z₁ s₁ hs₁ ⟶ DeformationProduct.src R L S Z₂ s₂ hs₂)
    (H : DeformationProduct.tgt R L Z₁' t₁ ht₁ ⟶ DeformationProduct.tgt R L Z₂' t₂ ht₂)
    (hF : ∀ (p : ℕ) (x : (DeformationProduct.src R L S Z₁ s₁ hs₁).X p),
      fixedVal R (L.restrict S) Finset.univ _ _ p (F.f p x) =
        TensorProduct.map ((HA.pairMap R Z₁ Z₂ φ hφ).f p).hom' LinearMap.id
          (fixedVal R (L.restrict S) Finset.univ _ _ p x))
    (hH : ∀ (p : ℕ) (x : (DeformationProduct.tgt R L Z₁' t₁ ht₁).X p),
      fixedVal R L Finset.univ _ _ p (H.f p x) =
        TensorProduct.map ((HA.pairMap R Z₁' Z₂' ψ hψ).f p).hom' LinearMap.id
          (fixedVal R L Finset.univ _ _ p x))
    (p q : ℕ) (x : (DeformationProduct.src R L S Z₁ s₁ hs₁).X p)
    (y : (DeformationProduct.new R L S).X q) :
    H.f (p + q)
        (DeformationProduct.pairing R L S Z₁ s₁ hs₁ Z₁' t₁ ht₁ f₁ hf₁ heq₁ p q x y) =
      DeformationProduct.pairing R L S Z₂ s₂ hs₂ Z₂' t₂ ht₂ f₂ hf₂ heq₂ p q (F.f p x) y := by
  apply fixedVal_injective R L Finset.univ (HA.singularPair R Z₂')
    (fun γ => HA.pairMap R Z₂' Z₂' (t₂ γ) (ht₂ γ)) (p + q)
  rw [hH]
  change TensorProduct.map ((HA.pairMap R Z₁' Z₂' ψ hψ).f (p + q)).hom' LinearMap.id
      (TensorProduct.map ((HA.pairMap R _ _ f₁ hf₁).f (p + q)).hom' LinearMap.id
        (adjoinRaw L R S Z₁ p q (fixedVal R (L.restrict S) Finset.univ _ _ p x)
          (fixedVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) _ _ q y))) =
    TensorProduct.map ((HA.pairMap R _ _ f₂ hf₂).f (p + q)).hom' LinearMap.id
      (adjoinRaw L R S Z₂ p q (fixedVal R (L.restrict S) Finset.univ _ _ p (F.f p x))
        (fixedVal R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) _ _ q y))
  rw [hF, ← adjoinRaw_natural L R S Z₁ Z₂ φ hφ p q]
  have e : HA.pairMap R _ _ f₁ hf₁ ≫ HA.pairMap R Z₁' Z₂' ψ hψ =
      HA.pairMap R _ _ (φ.prodMap (ContinuousMap.id
          (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))
        (HA.relativeShuffleSet_mapsTo (B := ({0}ᶜ : Set
            (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))
          (B' := {0}ᶜ) φ _ hφ (fun _ h => h)) ≫ HA.pairMap R _ _ f₂ hf₂ := by
    rw [HA.pairMap_comp, HA.pairMap_comp]
    apply RelativePartial.pairCongr
    rintro ⟨y, v⟩
    exact hψf y v
  have e' : ((HA.pairMap R Z₁' Z₂' ψ hψ).f (p + q)).hom' ∘ₗ
        ((HA.pairMap R _ _ f₁ hf₁).f (p + q)).hom' =
      ((HA.pairMap R _ _ f₂ hf₂).f (p + q)).hom' ∘ₗ
        ((HA.pairMap R _ _ (φ.prodMap (ContinuousMap.id
            (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))
          (HA.relativeShuffleSet_mapsTo (B := ({0}ᶜ : Set
              (GA.E L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))))
            (B' := {0}ᶜ) φ _ hφ (fun _ h => h))).f (p + q)).hom' :=
    congrArg (fun k => (k.f (p + q)).hom') e
  exact DeformationProduct.map_square R _ _ _ _ _ e' _

/-! ### Inclusion of closed strata after restriction of the index set -/

section Restricted

variable {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
  (hv : ClosedStratumValid SA) (T : Set ι) [Fintype ↥T] {s s' : S} (hst : s ≤ s')
  (g : GA.RestrictionValid (closedAtlas SA hv s) T)
  (g' : GA.RestrictionValid (closedAtlas SA hv s') T)
  (I J : Finset ↥T)

theorem inclRestr_mem (p : ↥(deform ((closedAtlas SA hv s).restrict T g) I J)) :
    (p.val.1, p.val.2.1,
      (⟨(show (closedAtlas SA hv s).charts.space (GA.upSet T J) from p.val.2.2).val,
        le_trans (show (closedAtlas SA hv s).charts.space (GA.upSet T J) from p.val.2.2).property
          hst⟩ : (closedAtlas SA hv s').charts.space (GA.upSet T J))) ∈
      deform ((closedAtlas SA hv s').restrict T g') I J := by
  have hp := p.property
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, ?_⟩
  obtain ⟨y, hy, hf⟩ := hp.2.2.2.2.2
  let y0 : (closedAtlas SA hv s).charts.space (GA.upSet T (positiveIndex p.val.2.1)) := y
  refine ⟨(⟨y0.val, le_trans y0.property hst⟩ :
    (closedAtlas SA hv s').charts.space (GA.upSet T (positiveIndex p.val.2.1))), hy, ?_⟩
  exact (Adjoin.foot_iff T _ g' _ J _ _).2 ((foot_closed SA hv s' _ _ _ _).2
    ((foot_closed SA hv s _ _ _ _).1 ((Adjoin.foot_iff T _ g _ J _ _).1 hf)))

/-- The inclusion of the deformation spaces of the restricted atlases of two closed strata. -/
def inclRestr : C(↥(deform ((closedAtlas SA hv s).restrict T g) I J),
    ↥(deform ((closedAtlas SA hv s').restrict T g') I J)) where
  toFun p := ⟨_, inclRestr_mem SA hv T hst g g' I J p⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (Continuous.prod_mk (continuous_fst.comp continuous_subtype_val)
        (Continuous.prod_mk (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
          (Continuous.subtype_mk (continuous_subtype_val.comp
            (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))) _))) _

theorem inclRestr_mapsTo (K : KSet X) :
    Set.MapsTo (inclRestr SA hv T hst g g' I J)
      (supp ((closedAtlas SA hv s).restrict T g) I J (closedK SA K s))ᶜ
      (supp ((closedAtlas SA hv s').restrict T g') I J (closedK SA K s'))ᶜ := by
  intro p hp hq
  apply hp
  have e : I ⊆ J := p.property.1
  have h1 := (extendDeformation_supp (closedAtlas SA hv s') T g' I J e
    (inclRestr SA hv T hst g g' I J p) 0 (closedK SA K s')).2 ⟨hq, rfl⟩
  have h2 := (mem_supp_inclStratum SA hv (GA.upSet T I) (GA.upSet T J) hst K
    (extendDeformation (closedAtlas SA hv s) T g I J e (p, 0))).1 h1
  exact ((extendDeformation_supp (closedAtlas SA hv s) T g I J e p 0 (closedK SA K s)).1 h2).1

/-- The induced map of invariant chains of the restricted atlases. -/
def fixRestr (R : Type) [CommRing R] (K : KSet X) :
    twistedChains ((closedAtlas SA hv s).restrict T g) R I J (closedK SA K s) ⟶
      twistedChains ((closedAtlas SA hv s').restrict T g') R I J (closedK SA K s') :=
  fixedMap R ((closedAtlas SA hv s).restrict T g).lab Finset.univ
    (HA.singularPair R (supp ((closedAtlas SA hv s).restrict T g) I J (closedK SA K s))ᶜ)
    (deformChainAct ((closedAtlas SA hv s).restrict T g) R I J (closedK SA K s))
    (HA.singularPair R (supp ((closedAtlas SA hv s').restrict T g') I J (closedK SA K s'))ᶜ)
    (deformChainAct ((closedAtlas SA hv s').restrict T g') R I J (closedK SA K s'))
    (HA.pairMap R _ _ (inclRestr SA hv T hst g g' I J) (inclRestr_mapsTo SA hv T hst g g' I J K))
    (fun γ => by
      unfold deformChainAct
      erw [HA.pairMap_comp, HA.pairMap_comp]
      exact RelativePartial.pairCongr (fun _ => Subtype.ext rfl))

end Restricted

/-! ### The augmented terms -/

section Main

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)]
  (data : AugmentationData A R) (t : FlowTriple P)

/-- The map decreasing `u` on one interval of the homotopy diagram. -/
def vertexExt {s u' u : D.X.Strata t} (hs : s ≤ u') (hu : u' ≤ u)
    (I J : Finset (cornerIndex D A.index t u)) (hIJ : I ⊆ J) (n : ℤ)
    (x : ((partialRel (closedA data t (hs.trans hu)) R I J).obj (fullSupport _)).X n) :
    ((partialRel (closedA data t hs) R
        (GA.upSet (Set.range (restrIdx A.index hu)) ((restrMap data t hs hu).intervalEmb I))
        (GA.upSet (Set.range (restrIdx A.index hu)) ((restrMap data t hs hu).intervalEmb J))).obj
      (fullSupport _)).X n :=
  (adjoinRel (closedA data t hs) R (Set.range (restrIdx A.index hu))
      (data.restrValid t s u u' hs hu)
      ((restrMap data t hs hu).intervalEmb I) ((restrMap data t hs hu).intervalEmb J)
      ((restrMap data t hs hu).intervalEmb.monotone hIJ) (fullSupport _)).f n
    (HA.tensorIn
      ((partialRel ((closedA data t hs).restrict (Set.range (restrIdx A.index hu))
          (data.restrValid t s u u' hs hu)) R
        ((restrMap data t hs hu).intervalEmb I) ((restrMap data t hs hu).intervalEmb J)).obj
          (fullSupport _))
      (vectorMinus R (A.atlas t u').atlas.lab
        (Finset.univ \ GA.upSet (Set.range (restrIdx A.index hu)) Finset.univ))
      n n 0 (add_zero n)
      ((partialTransport (restrMap data t hs hu) I J _ _
          ((restrMap data t hs hu).mem_intervalEmb I)
          ((restrMap data t hs hu).mem_intervalEmb J) R).f n x ⊗ₜ[R]
        (data.restrCycle t u' u hu).val))

/-- The map decreasing `u` on the summand of one flag. -/
theorem extendMap_flag {s u' u : D.X.Strata t} (hs : s ≤ u') (hu : u' ≤ u) (m : ℤ) (π : ℕ)
    (σ : HA.BarFlag (Finset (cornerIndex D A.index t u)) π)
    (x : (HA.flagValue (relDiagram (closedA data t (hs.trans hu)) R (data.units t u)
      (fullSupport _)) σ).X (m + (π : ℤ))) :
    (extendMap data t hs hu).f m
        (HA.flagSumIn (relDiagram (closedA data t (hs.trans hu)) R (data.units t u)
          (fullSupport _)) π m (HA.flagIn _ π (m + (π : ℤ)) σ x)) =
      HA.flagSumIn (relDiagram (closedA data t hs) R (data.units t u') (fullSupport _)) π m
        (HA.flagIn (relDiagram (closedA data t hs) R (data.units t u') (fullSupport _)) π
          (m + (π : ℤ))
          (extendFlag (Set.range (restrIdx A.index hu))
            (pushFlag (restrMap data t hs hu).intervalEmb
              (restrMap data t hs hu).intervalEmb.strictMono σ))
          (vertexExt data t hs hu (σ 0) (σ (Fin.last π)) (σ.monotone (Fin.zero_le _))
            (m + (π : ℤ)) x)) := by
  change (extendVirtualRel (closedA data t hs) R (data.units t u')
      (Set.range (restrIdx A.index hu)) (data.restrValid t s u u' hs hu)
      (fun a => data.units t u' a.val) (fullSupport _)).f m
    ((tensorCycle _ _ (data.restrCycle t u' u hu).val (data.restrCycle t u' u hu).closed).f m
      (reindexSum (restrMap data t hs hu).intervalEmb
        (restrMap data t hs hu).intervalEmb.strictMono
        (relDiagram ((closedA data t hs).restrict (Set.range (restrIdx A.index hu))
          (data.restrValid t s u u' hs hu)) R (fun a => data.units t u' a.val) (fullSupport _)) m
        (HA.flagSumMap (relDiagramTransport (restrMap data t hs hu) R (data.units t u)
            (fun a => data.units t u' a.val)) m
          (HA.flagSumIn (relDiagram (closedA data t (hs.trans hu)) R (data.units t u)
            (fullSupport _)) π m (HA.flagIn _ π (m + (π : ℤ)) σ x))))) = _
  rw [HA.flagSumMap_in, HA.flagColumnMap_in, reindexSum_in, reindexColumn_in]
  exact extendVirtualRel_flag (closedA data t hs) R (data.units t u')
    (Set.range (restrIdx A.index hu)) (data.restrValid t s u u' hs hu)
    (fun a => data.units t u' a.val) (fullSupport _) m m 0 (add_zero m) π _ _ _

/-- The vertexwise commutation: decreasing `u` commutes with the pushforward on every interval. -/
theorem vertex_comm {s s' u' u : D.X.Strata t} (h : s ≤ s') (h' : s' ≤ u') (hu : u' ≤ u)
    (I J : Finset (cornerIndex D A.index t u)) (hIJ : I ⊆ J) (n n' : ℤ)
    (e : n' = n + ((s.codim : ℤ) - s'.codim))
    (x : ((partialRel (closedA data t (h.trans (h'.trans hu))) R I J).obj (fullSupport _)).X n) :
    pushComp (A.atlas t u') (data.valid t u') R (fullSupport _)
        (s := ⟨s, h.trans h'⟩) (t := ⟨s', h'⟩) h ((s.codim : ℤ) - s'.codim) (codim_dim t h h')
        (GA.upSet (Set.range (restrIdx A.index hu))
          ((restrMap data t (h.trans h') hu).intervalEmb I))
        (GA.upSet (Set.range (restrIdx A.index hu))
          ((restrMap data t (h.trans h') hu).intervalEmb J)) n n' e
        (vertexExt data t (h.trans h') hu I J hIJ n x) =
      vertexExt data t h' hu I J hIJ n'
        (pushComp (A.atlas t u) (data.valid t u) R (fullSupport _)
          (s := ⟨s, h.trans (h'.trans hu)⟩) (t := ⟨s', h'.trans hu⟩) h
          ((s.codim : ℤ) - s'.codim) (codim_dim t h (h'.trans hu)) I J n n' e x) := by
  -- the atlases
  let Au := closedA data t (h.trans (h'.trans hu))
  let Au' := closedA data t (h'.trans hu)
  let Av := closedA data t (h.trans h')
  let Av' := closedA data t h'
  let φ := restrMap data t (h.trans h') hu
  let φ' := restrMap data t h' hu
  let K := φ.intervalEmb I
  let M := φ.intervalEmb J
  have hKM : K ⊆ M := φ.intervalEmb.monotone hIJ
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ, c = GA.dimE (A.atlas t u').atlas.lab
      (Finset.univ \ GA.upSet (Set.range (restrIdx A.index hu)) Finset.univ) := ⟨_, rfl⟩
  -- degrees
  have hk := codim_dim (A := A) t h (h'.trans hu)
  have hk' := codim_dim (A := A) t h h'
  have hb : (A.atlas t u).baseStrata.dim ⟨s, h.trans (h'.trans hu)⟩ +
        (GA.dimE (A.atlas t u).atlas.lab Finset.univ : ℤ) =
      (A.atlas t u').baseStrata.dim ⟨s, h.trans h'⟩ +
        (GA.dimE (Av.restrict (Set.range (restrIdx A.index hu)) (data.restrValid t s u u' (h.trans h') hu)).lab Finset.univ : ℤ) :=
    φ.total_eq
  have hb' : (A.atlas t u).baseStrata.dim ⟨s', h'.trans hu⟩ +
        (GA.dimE (A.atlas t u).atlas.lab Finset.univ : ℤ) =
      (A.atlas t u').baseStrata.dim ⟨s', h'⟩ +
        (GA.dimE (Av'.restrict (Set.range (restrIdx A.index hu)) (data.restrValid t s' u u' h' hu)).lab Finset.univ : ℤ) :=
    φ'.total_eq
  have hadj : (A.atlas t u').baseStrata.dim ⟨s, h.trans h'⟩ +
        (GA.dimE (A.atlas t u').atlas.lab Finset.univ : ℤ) =
      ((A.atlas t u').baseStrata.dim ⟨s, h.trans h'⟩ +
        (GA.dimE (Av.restrict (Set.range (restrIdx A.index hu)) (data.restrValid t s u u' (h.trans h') hu)).lab Finset.univ : ℤ)) +
        (c : ℤ) :=
    by
      rw [hcdef]
      exact adjoin_degree Av (Set.range (restrIdx A.index hu))
        (data.restrValid t s u u' (h.trans h') hu)
  by_cases hn : n ≤ (A.atlas t u).baseStrata.dim ⟨s, h.trans (h'.trans hu)⟩ +
      (GA.dimE (A.atlas t u).atlas.lab Finset.univ : ℤ)
  swap
  · have hx : x = 0 := RegradedPairing.high (twistedChains Au R I J (fullSupport _))
      (lt_of_not_le hn) x
    subst hx
    unfold vertexExt
    simp only [map_zero, TensorProduct.zero_tmul]
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (A.atlas t u).baseStrata.dim ⟨s, h.trans (h'.trans hu)⟩ +
      (GA.dimE (A.atlas t u).atlas.lab Finset.univ : ℤ) - (p : ℤ) = n :=
    ⟨((A.atlas t u).baseStrata.dim ⟨s, h.trans (h'.trans hu)⟩ +
      (GA.dimE (A.atlas t u).atlas.lab Finset.univ : ℤ) - n).toNat, by omega⟩
  obtain ⟨xp, rfl⟩ : ∃ xp : (twistedChains Au R I J (fullSupport _)).X p,
      (RegradedPairing.atDegree (twistedChains Au R I J (fullSupport _)) p hp).inv xp = x :=
    ⟨(RegradedPairing.atDegree (twistedChains Au R I J (fullSupport _)) p hp).hom x,
      RegradedPairing.repack (twistedChains Au R I J (fullSupport _)) p hp x⟩
  -- the fundamental cycle of the added obstruction spaces
  have hc : (GA.dimE (A.atlas t u').atlas.lab
      (Finset.univ \ GA.upSet (Set.range (restrIdx A.index hu)) Finset.univ) : ℤ) - (c : ℤ) = 0 := by
    rw [hcdef]; exact sub_self _
  obtain ⟨z, hz⟩ : ∃ z : (vectorChains R (A.atlas t u').atlas.lab
        (Finset.univ \ GA.upSet (Set.range (restrIdx A.index hu)) Finset.univ)).X c,
      (RegradedPairing.atDegree (vectorChains R (A.atlas t u').atlas.lab
        (Finset.univ \ GA.upSet (Set.range (restrIdx A.index hu)) Finset.univ)) c hc).inv z =
        (data.restrCycle t u' u hu).val :=
    ⟨(RegradedPairing.atDegree (vectorChains R (A.atlas t u').atlas.lab
        (Finset.univ \ GA.upSet (Set.range (restrIdx A.index hu)) Finset.univ)) c hc).hom (data.restrCycle t u' u hu).val,
      RegradedPairing.repack (vectorChains R (A.atlas t u').atlas.lab
        (Finset.univ \ GA.upSet (Set.range (restrIdx A.index hu)) Finset.univ)) c hc _⟩
  -- the chain level maps
  let tw := twistedTransport φ I J K M (φ.mem_intervalEmb I) (φ.mem_intervalEmb J) R
  let tw' := twistedTransport φ' I J K M (φ'.mem_intervalEmb I) (φ'.mem_intervalEmb J) R
  let fixu := fixStratum (A.atlas t u) (data.valid t u) I J R (fullSupport _)
    (s := ⟨s, h.trans (h'.trans hu)⟩) (t := ⟨s', h'.trans hu⟩) h
  let fixv := fixStratum (A.atlas t u') (data.valid t u') (GA.upSet (Set.range (restrIdx A.index hu)) K) (GA.upSet (Set.range (restrIdx A.index hu)) M) R
    (fullSupport _) (s := ⟨s, h.trans h'⟩) (t := ⟨s', h'⟩) h
  have hpb : (A.atlas t u').baseStrata.dim ⟨s, h.trans h'⟩ +
      (GA.dimE (Av.restrict (Set.range (restrIdx A.index hu))
        (data.restrValid t s u u' (h.trans h') hu)).lab Finset.univ : ℤ) - (p : ℤ) = n := by
    omega
  have hp2 : (A.atlas t u).baseStrata.dim ⟨s', h'.trans hu⟩ +
      (GA.dimE (A.atlas t u).atlas.lab Finset.univ : ℤ) - (p : ℤ) = n' := by omega
  have hpb' : (A.atlas t u').baseStrata.dim ⟨s', h'⟩ +
      (GA.dimE (Av'.restrict (Set.range (restrIdx A.index hu))
        (data.restrValid t s' u u' h' hu)).lab Finset.univ : ℤ) - (p : ℤ) = n' := by
    omega
  -- the transports, the products and the pushforwards on regraded elements
  have hT : (partialTransport φ I J K M (φ.mem_intervalEmb I) (φ.mem_intervalEmb J) R).f n
        ((RegradedPairing.atDegree (twistedChains Au R I J (fullSupport _)) p hp).inv xp) =
      (RegradedPairing.atDegree
        (twistedChains (Av.restrict (Set.range (restrIdx A.index hu)) (data.restrValid t s u u' (h.trans h') hu)) R K M
          (fullSupport _)) p hpb).inv (tw.f p xp) :=
    regradeMap_eqToHom_rg tw φ.total_eq p hp hpb xp
  have hU : pushComp (A.atlas t u) (data.valid t u) R (fullSupport _)
        (s := ⟨s, h.trans (h'.trans hu)⟩) (t := ⟨s', h'.trans hu⟩) h
        ((s.codim : ℤ) - s'.codim) hk I J n n' e
        ((RegradedPairing.atDegree (twistedChains Au R I J (fullSupport _)) p hp).inv xp) =
      (RegradedPairing.atDegree (twistedChains Au' R I J (fullSupport _)) p hp2).inv
        (fixu.f p xp) :=
    regradeShift_rg (fun i => (fixu.f i).hom) _ _ n n' (by omega) p hp hp2 xp
  have hT' : (partialTransport φ' I J K M (φ'.mem_intervalEmb I) (φ'.mem_intervalEmb J) R).f n'
        ((RegradedPairing.atDegree (twistedChains Au' R I J (fullSupport _)) p hp2).inv
          (fixu.f p xp)) =
      (RegradedPairing.atDegree
        (twistedChains (Av'.restrict (Set.range (restrIdx A.index hu)) (data.restrValid t s' u u' h' hu)) R K M
          (fullSupport _)) p hpb').inv (tw'.f p (fixu.f p xp)) :=
    regradeMap_eqToHom_rg tw' φ'.total_eq p hp2 hpb' (fixu.f p xp)
  have hadj' : (A.atlas t u').baseStrata.dim ⟨s', h'⟩ +
        (GA.dimE (A.atlas t u').atlas.lab Finset.univ : ℤ) =
      ((A.atlas t u').baseStrata.dim ⟨s', h'⟩ +
        (GA.dimE (Av'.restrict (Set.range (restrIdx A.index hu)) (data.restrValid t s' u u' h' hu)).lab Finset.univ : ℤ)) +
        (c : ℤ) :=
    by
      rw [hcdef]
      exact adjoin_degree Av' (Set.range (restrIdx A.index hu))
        (data.restrValid t s' u u' h' hu)
  have hpc : (A.atlas t u').baseStrata.dim ⟨s, h.trans h'⟩ +
      (GA.dimE (A.atlas t u').atlas.lab Finset.univ : ℤ) - ((p + c : ℕ) : ℤ) = n := by
    push_cast
    omega
  have hpc' : (A.atlas t u').baseStrata.dim ⟨s', h'⟩ +
      (GA.dimE (A.atlas t u').atlas.lab Finset.univ : ℤ) - ((p + c : ℕ) : ℤ) = n' := by
    push_cast
    omega
  have hL := adjoinRel_rg (R := R) Av (Set.range (restrIdx A.index hu)) (data.restrValid t s u u' (h.trans h') hu) K M hKM
    (fullSupport _) n p c hpb hc hpc (tw.f p xp) z
  have hR := adjoinRel_rg (R := R) Av' (Set.range (restrIdx A.index hu)) (data.restrValid t s' u u' h' hu) K M hKM
    (fullSupport _) n' p c hpb' hc hpc' (tw'.f p (fixu.f p xp)) z
  have hV : vertexExt data t (h.trans h') hu I J hIJ n
        ((RegradedPairing.atDegree (twistedChains Au R I J (fullSupport _)) p hp).inv xp) =
      (RegradedPairing.atDegree (twistedChains Av R (GA.upSet (Set.range (restrIdx A.index hu)) K) (GA.upSet (Set.range (restrIdx A.index hu)) M)
        (fullSupport _)) (p + c) hpc).inv
        (adjPairing (R := R) Av (Set.range (restrIdx A.index hu)) (data.restrValid t s u u' (h.trans h') hu) K M hKM
          (fullSupport _) p c (tw.f p xp) z) := by
    refine Eq.trans ?_ hL
    unfold vertexExt
    exact congrArg₂ (fun w v => (adjoinRel Av R (Set.range (restrIdx A.index hu)) (data.restrValid t s u u' (h.trans h') hu) K M hKM
      (fullSupport _)).f n (HA.tensorIn _ _ n n 0 (add_zero n) (w ⊗ₜ[R] v))) hT hz.symm
  have hV' : vertexExt data t h' hu I J hIJ n'
        ((RegradedPairing.atDegree (twistedChains Au' R I J (fullSupport _)) p hp2).inv
          (fixu.f p xp)) =
      (RegradedPairing.atDegree (twistedChains Av' R (GA.upSet (Set.range (restrIdx A.index hu)) K) (GA.upSet (Set.range (restrIdx A.index hu)) M)
        (fullSupport _)) (p + c) hpc').inv
        (adjPairing (R := R) Av' (Set.range (restrIdx A.index hu)) (data.restrValid t s' u u' h' hu) K M hKM
          (fullSupport _) p c (tw'.f p (fixu.f p xp)) z) := by
    refine Eq.trans ?_ hR
    unfold vertexExt
    exact congrArg₂ (fun w v => (adjoinRel Av' R (Set.range (restrIdx A.index hu)) (data.restrValid t s' u u' h' hu) K M hKM
      (fullSupport _)).f n' (HA.tensorIn _ _ n' n' 0 (add_zero n') (w ⊗ₜ[R] v))) hT' hz.symm
  have hW : ∀ w : (twistedChains Av R (GA.upSet (Set.range (restrIdx A.index hu)) K) (GA.upSet (Set.range (restrIdx A.index hu)) M) (fullSupport _)).X (p + c),
      pushComp (A.atlas t u') (data.valid t u') R (fullSupport _)
          (s := ⟨s, h.trans h'⟩) (t := ⟨s', h'⟩) h ((s.codim : ℤ) - s'.codim) hk'
          (GA.upSet (Set.range (restrIdx A.index hu)) K) (GA.upSet (Set.range (restrIdx A.index hu)) M) n n' e
          ((RegradedPairing.atDegree (twistedChains Av R (GA.upSet (Set.range (restrIdx A.index hu)) K) (GA.upSet (Set.range (restrIdx A.index hu)) M)
            (fullSupport _)) (p + c) hpc).inv w) =
        (RegradedPairing.atDegree (twistedChains Av' R (GA.upSet (Set.range (restrIdx A.index hu)) K) (GA.upSet (Set.range (restrIdx A.index hu)) M)
          (fullSupport _)) (p + c) hpc').inv (fixv.f (p + c) w) := fun w =>
    regradeShift_rg (fun i => (fixv.f i).hom) _ _ n n' (by omega) (p + c) hpc hpc' w
  refine (congrArg (pushComp (A.atlas t u') (data.valid t u') R (fullSupport _)
    (s := ⟨s, h.trans h'⟩) (t := ⟨s', h'⟩) h ((s.codim : ℤ) - s'.codim) hk'
    (GA.upSet (Set.range (restrIdx A.index hu)) K) (GA.upSet (Set.range (restrIdx A.index hu)) M) n n' e) hV).trans ((hW _).trans ?_)
  refine Eq.trans ?_ (congrArg (vertexExt data t h' hu I J hIJ n') hU).symm
  refine Eq.trans ?_ hV'.symm
  refine congrArg _ ?_
  -- the chain level identity
  let F := fixRestr (A.atlas t u') (data.valid t u') (Set.range (restrIdx A.index hu))
    (s := ⟨s, h.trans h'⟩) (s' := ⟨s', h'⟩) h
    (data.restrValid t s u u' (h.trans h') hu) (data.restrValid t s' u u' h' hu) K M R
    (fullSupport _)
  have htw : tw ≫ F = fixu ≫ tw' := by
    refine fixedTransport_natural (φ.fin _ _ φ.mem_univ) R _ _ _ _
      (rawTransport φ I J K M (φ.mem_intervalEmb I) (φ.mem_intervalEmb J) R) _ _ _ _
      (rawTransport φ' I J K M (φ'.mem_intervalEmb I) (φ'.mem_intervalEmb J) R)
      (rawTransport_equivariant φ I J K M (φ.mem_intervalEmb I) (φ.mem_intervalEmb J) R)
      (rawTransport_equivariant φ' I J K M (φ'.mem_intervalEmb I) (φ'.mem_intervalEmb J) R)
      _ _ _ _ ?_
    unfold rawTransport rawStratum
    erw [HA.pairMap_comp, HA.pairMap_comp]
    exact RelativePartial.pairCongr (fun _ => Subtype.ext rfl)
  have htwx : tw'.f p (fixu.f p xp) = F.f p (tw.f p xp) :=
    (ConcreteCategory.congr_hom (congrArg (fun k => k.f p) htw) xp).symm
  rw [htwx]
  exact pairing_natural (R := R) (A.atlas t u').atlas.lab (Set.range (restrIdx A.index hu))
    (supp (Av.restrict (Set.range (restrIdx A.index hu)) (data.restrValid t s u u' (h.trans h') hu)) K M (fullSupport _))ᶜ
    (adjoinOldAct Av (Set.range (restrIdx A.index hu)) (data.restrValid t s u u' (h.trans h') hu) K M)
    (adjoinOldAct_mapsTo Av (Set.range (restrIdx A.index hu)) (data.restrValid t s u u' (h.trans h') hu) K M (fullSupport _))
    (supp Av (GA.upSet (Set.range (restrIdx A.index hu)) K) (GA.upSet (Set.range (restrIdx A.index hu)) M) (fullSupport _))ᶜ
    (adjoinNewAct Av (Set.range (restrIdx A.index hu)) K M) (adjoinNewAct_mapsTo Av (Set.range (restrIdx A.index hu)) K M (fullSupport _))
    (extendDeformation Av (Set.range (restrIdx A.index hu)) (data.restrValid t s u u' (h.trans h') hu) K M hKM)
    (extendDeformation_mapsTo Av (Set.range (restrIdx A.index hu)) (data.restrValid t s u u' (h.trans h') hu) K M hKM
      (fullSupport _))
    (fun γ q v => extendDeformation_equivariant Av (Set.range (restrIdx A.index hu)) (data.restrValid t s u u' (h.trans h') hu)
      K M hKM q v γ)
    (supp (Av'.restrict (Set.range (restrIdx A.index hu)) (data.restrValid t s' u u' h' hu)) K M (fullSupport _))ᶜ
    (adjoinOldAct Av' (Set.range (restrIdx A.index hu)) (data.restrValid t s' u u' h' hu) K M)
    (adjoinOldAct_mapsTo Av' (Set.range (restrIdx A.index hu)) (data.restrValid t s' u u' h' hu) K M (fullSupport _))
    (supp Av' (GA.upSet (Set.range (restrIdx A.index hu)) K) (GA.upSet (Set.range (restrIdx A.index hu)) M) (fullSupport _))ᶜ
    (adjoinNewAct Av' (Set.range (restrIdx A.index hu)) K M) (adjoinNewAct_mapsTo Av' (Set.range (restrIdx A.index hu)) K M (fullSupport _))
    (extendDeformation Av' (Set.range (restrIdx A.index hu)) (data.restrValid t s' u u' h' hu) K M hKM)
    (extendDeformation_mapsTo Av' (Set.range (restrIdx A.index hu)) (data.restrValid t s' u u' h' hu) K M hKM (fullSupport _))
    (fun γ q v => extendDeformation_equivariant Av' (Set.range (restrIdx A.index hu)) (data.restrValid t s' u u' h' hu)
      K M hKM q v γ)
    (inclRestr (A.atlas t u') (data.valid t u') (Set.range (restrIdx A.index hu)) (s := ⟨s, h.trans h'⟩) (s' := ⟨s', h'⟩) h
      (data.restrValid t s u u' (h.trans h') hu) (data.restrValid t s' u u' h' hu) K M)
    (inclRestr_mapsTo (A.atlas t u') (data.valid t u') (Set.range (restrIdx A.index hu)) (s := ⟨s, h.trans h'⟩)
      (s' := ⟨s', h'⟩) h
      (data.restrValid t s u u' (h.trans h') hu) (data.restrValid t s' u u' h' hu) K M
      (fullSupport _))
    (inclStratum (A.atlas t u') (data.valid t u') (GA.upSet (Set.range (restrIdx A.index hu)) K) (GA.upSet (Set.range (restrIdx A.index hu)) M)
      (s := ⟨s, h.trans h'⟩) (t := ⟨s', h'⟩) h)
    (fun q hq hq' => hq ((mem_supp_inclStratum (A.atlas t u') (data.valid t u')
      (GA.upSet (Set.range (restrIdx A.index hu)) K) (GA.upSet (Set.range (restrIdx A.index hu)) M) (s := ⟨s, h.trans h'⟩) (t := ⟨s', h'⟩) h (fullSupport _) q).1
        hq'))
    (fun _ _ => Subtype.ext rfl) F fixv (fun _ _ => rfl) (fun _ _ => rfl) p c (tw.f p xp) z

/-- The commutation on the total complexes. -/
theorem push_extend {s s' u' u : D.X.Strata t} (h : s ≤ s') (h' : s' ≤ u') (hu : u' ≤ u)
    (m m' : ℤ) (e : m' = m + ((s.codim : ℤ) - s'.codim))
    (x : HA.flagSum (relDiagram (closedA data t (h.trans (h'.trans hu))) R (data.units t u)
      (fullSupport _)) m) :
    pushOp (A.atlas t u') (data.valid t u') R (data.units t u') (fullSupport _)
        (s := ⟨s, h.trans h'⟩) (t := ⟨s', h'⟩) h ((s.codim : ℤ) - s'.codim) (codim_dim t h h')
        m m' e ((extendMap data t (h.trans h') hu).f m x) =
      (extendMap data t h' hu).f m'
        (pushOp (A.atlas t u) (data.valid t u) R (data.units t u) (fullSupport _)
          (s := ⟨s, h.trans (h'.trans hu)⟩) (t := ⟨s', h'.trans hu⟩) h
          ((s.codim : ℤ) - s'.codim) (codim_dim t h (h'.trans hu)) m m' e x) := by
  have key : (pushOp (A.atlas t u') (data.valid t u') R (data.units t u') (fullSupport _)
        (s := ⟨s, h.trans h'⟩) (t := ⟨s', h'⟩) h ((s.codim : ℤ) - s'.codim) (codim_dim t h h')
        m m' e).comp ((extendMap data t (h.trans h') hu).f m).hom =
      ((extendMap data t h' hu).f m').hom.comp
        (pushOp (A.atlas t u) (data.valid t u) R (data.units t u) (fullSupport _)
          (s := ⟨s, h.trans (h'.trans hu)⟩) (t := ⟨s', h'.trans hu⟩) h
          ((s.codim : ℤ) - s'.codim) (codim_dim t h (h'.trans hu)) m m' e) := by
    refine flagSum_linearMap_ext fun π σ y => ?_
    refine (congrArg (pushOp (A.atlas t u') (data.valid t u') R (data.units t u') (fullSupport _)
      (s := ⟨s, h.trans h'⟩) (t := ⟨s', h'⟩) h ((s.codim : ℤ) - s'.codim) (codim_dim t h h')
      m m' e) (extendMap_flag data t (h.trans h') hu m π σ y)).trans ?_
    refine (flagShift_in _ _ _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg ((extendMap data t h' hu).f m')
      (flagShift_in _ _ _ _ _ _ _ _)).symm
    refine Eq.trans ?_ (extendMap_flag data t h' hu m' π σ _).symm
    refine congrArg (fun w => HA.flagSumIn _ π m' (HA.flagIn _ π (m' + (π : ℤ)) _ w)) ?_
    exact vertex_comm data t h h' hu (σ 0) (σ (Fin.last π)) (σ.monotone (Fin.zero_le _))
      (m + (π : ℤ)) (m' + (π : ℤ)) (by omega) y
  exact LinearMap.congr_fun key x

end Main

end ExtendPush

open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal ImplicitAtlas.Full.FA.AugmentedFlow

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-- §7.3: the enlargement maps commute with the pushforwards between closed strata. -/
theorem extendPush {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
    {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
    (data : AugmentationData A R) (t : FlowTriple P)
    {s s' u' u : D.X.Strata t} (h : s ≤ s') (h' : s' ≤ u') (hu : u' ≤ u) :
    shiftMap (extendMap data t (h.trans h') hu) (s.codim : ℤ) ≫ pushMap data t h h' =
      pushMap data t h (h'.trans hu) ≫ shiftMap (extendMap data t h' hu) (s'.codim : ℤ) := by
  by_cases e : s = s'
  · subst e
    rw [pushMap_self, pushMap_self]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  rw [pushMap_of_ne data t _ _ e, pushMap_of_ne data t _ _ e]
  ext q : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact ExtendPush.push_extend data t h h' hu (q - (s.codim : ℤ)) (q - (s'.codim : ℤ))
    (by omega) x

end ImplicitAtlas.Full.FA.AugmentedCoherence
end
