import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.ObsTriple
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.TripleIndex
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM
open HA VA VA.ExteriorDual CycleProduct AugmentedFlow Enlarge FaceObs ProdNatural
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]


open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator

theorem tripleHEq {α β γ ι κ S : Type}
    [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β] [DecidableEq γ] [Fintype γ]
    [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    {μ : S → Type} [∀ u, DecidableEq (μ u)] [∀ u, Fintype (μ u)]
    (T : ∀ u, GA.Labels.{0,0} (μ u)) (st : ∀ u, Seeds R (T u)) {x y : S} (e : x = y)
    {i : α ⊕ β → ι} {j : ι ⊕ γ → μ x} {k : β ⊕ γ → κ} {l : α ⊕ κ → μ y}
    {L : GA.Labels.{0,0} α} {M : GA.Labels.{0,0} β} {N : GA.Labels.{0,0} γ}
    {U : GA.Labels.{0,0} ι} {W : GA.Labels.{0,0} κ}
    {Q₁ : GA.Labels.{0,0} (α ⊕ β)} {Q₂ : GA.Labels.{0,0} (ι ⊕ γ)}
    {Q₃ : GA.Labels.{0,0} (β ⊕ γ)} {Q₄ : GA.Labels.{0,0} (α ⊕ κ)}
    (hA : ∀ a, HEq (j (.inl (i (.inl a)))) (l (.inl a)))
    (hB : ∀ b, HEq (j (.inl (i (.inr b)))) (l (.inr (k (.inl b)))))
    (hC : ∀ c, HEq (j (.inr c)) (l (.inr (k (.inr c)))))
    (su : Seeds R U) (sw : Seeds R W)
    (hu : Preserves R U (T x) su (st x) (j ∘ Sum.inl))
    (hw : Preserves R W (T y) sw (st y) (l ∘ Sum.inr))
    (hj : Function.Injective j) (hl : Function.Injective l)
    {a : HA.tensorCx (complex R L) (complex R M) ⟶ complex R Q₁}
    {a' : complex R Q₁ ⟶ complex R U}
    {b : HA.tensorCx (complex R U) (complex R N) ⟶ complex R Q₂}
    {b' : complex R Q₂ ⟶ complex R (T x)}
    {c : HA.tensorCx (complex R M) (complex R N) ⟶ complex R Q₃}
    {c' : complex R Q₃ ⟶ complex R W}
    {d : HA.tensorCx (complex R L) (complex R W) ⟶ complex R Q₄}
    {d' : complex R Q₄ ⟶ complex R (T y)}
    (ha : RepresentsCross R L M Q₁ a) (ha' : IsAdded R Q₁ U su i a')
    (hb : RepresentsCross R U N Q₂ b) (hb' : IsAdded R Q₂ (T x) (st x) j b')
    (hc : RepresentsCross R M N Q₃ c) (hc' : IsAdded R Q₃ W sw k c')
    (hd : RepresentsCross R L W Q₄ d) (hd' : IsAdded R Q₄ (T y) (st y) l d') :
    HEq ((assocIso (complex R L) (complex R M) (complex R N)).inv ≫
      HA.tensorMap (a ≫ a') (𝟙 _) ≫ b ≫ b') (HA.tensorMap (𝟙 _) (c ≫ c') ≫ d ≫ d') := by
  subst y
  apply heq_of_eq
  rw [obsTriple R (i := i) (j := j) (k := k) (l := l)
    (fun a => eq_of_heq (hA a)) (fun b => eq_of_heq (hB b)) (fun c => eq_of_heq (hC c))
    su sw (st x) hu hw hj hl ha ha' hb hb' hc hc' hd hd', Iso.inv_hom_id_assoc]

variable {R}
open ResolutionPinning

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  {data : AugmentationData A R}

open ResolutionPullback.Atlas ActObs
variable {T T₁ T₂ A₁ B C : FlowTriple P} (d₁ : ProdDatum T₁ A₁ B)
  (d₂ : ProdDatum T T₁ C) (d₃ : ProdDatum T₂ B C) (d₄ : ProdDatum T A₁ T₂)
  (s : D.X.Strata A₁) (t : D.X.Strata B) (u : D.X.Strata C)

theorem tripleApp (p₁ : ProductInput data d₁) (p₂ : ProductInput data d₂)
    (p₃ : ProductInput data d₃) (p₄ : ProductInput data d₄) :
    HEq ((assocIso (complex R (A.atlas A₁ s).atlas.lab) (complex R (A.atlas B t).atlas.lab)
        (complex R (A.atlas C u).atlas.lab)).inv ≫
        HA.tensorMap (obsProdApp data p₁ s t) (𝟙 _) ≫
          obsProdApp data p₂ (prodStratum D.X d₁ s t) u)
      (HA.tensorMap (𝟙 _) (obsProdApp data p₃ t u) ≫
        obsProdApp data p₄ s (prodStratum D.X d₃ t u)) := by
  rw [obsProdApp_eq, obsProdApp_eq, obsProdApp_eq, obsProdApp_eq]
  exact tripleHEq R (μ := cornerIndex D A.index T) (fun v => (A.atlas T v).atlas.lab)
    (data.seedAt T) (prodStratum_assoc D.X d₁ d₂ d₃ d₄ s t u)
    (idxA (A := A) d₁ d₂ d₃ d₄ s t u) (idxB (A := A) d₁ d₂ d₃ d₄ s t u)
    (idxC (A := A) d₁ d₂ d₃ d₄ s t u) _ _
    (leftSeeds data d₂ (prodStratum D.X d₁ s t) u)
    (rightSeeds data d₄ s (prodStratum D.X d₃ t u))
    (data.ident.prod_isRestrictionOfProd d₂ _ _).1 (data.ident.prod_isRestrictionOfProd d₄ _ _).1
    (prodQ_cross data d₁ p₁ s t) (isAdded_prodW p₁ s t)
    (prodQ_cross data d₂ p₂ _ u) (isAdded_prodW p₂ _ u)
    (prodQ_cross data d₃ p₃ t u) (isAdded_prodW p₃ t u)
    (prodQ_cross data d₄ p₄ s _) (isAdded_prodW p₄ s _)

end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
