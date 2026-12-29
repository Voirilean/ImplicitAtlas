import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.CellFace
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.TripleIndex

noncomputable section

open CategoryTheory MonoidalCategory
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM
open AugmentedFlow ResolutionPinning

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  {data : AugmentationData A R}
open ResolutionPullback.Atlas FaceObs ActObs ProdNatural VA
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 500000


open scoped TensorProduct DirectSum
open HA VA.ExteriorDual CycleProduct Enlarge
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex (comapHom)
variable {T X Y : FlowTriple P}

theorem Stage.pi_image (d : ProdDatum T X Y) (pin : ProductInput data d)
    (w : Stage data X) (v : Stage data Y) (I : Finset w.idx) (J : Finset v.idx) :
    Stage.pi d pin w v (I,J) = (productIndex I J).image (prodIdx A.index d w.t v.t) := by
  unfold Stage.pi
  rw [joint_image,ProdInput.disjSum_eq_productIndex]

theorem mix_image {α β γ ι κ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq ι] [DecidableEq κ] {w v : Stage data T} (e : w=v)
    (r : α → ι) (s : β → κ) (i : ι ⊕ κ → w.idx) (j : α ⊕ β → γ) (t : γ → v.idx)
    (eq : ∀ a, HEq (i (Sum.map r s a)) (t (j a))) (I : Finset α) (J : Finset β) :
    HEq ((productIndex (I.image r) (J.image s)).image i)
      (((productIndex I J).image j).image t) := by
  subst v
  exact heq_of_eq (index_square (fun a => eq_of_heq (eq a)) I J)

theorem assoc_image {α β γ ι κ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq ι] [DecidableEq κ] {w v : Stage data T} (e : w=v)
    (i : α ⊕ β → ι) (j : ι ⊕ γ → w.idx) (k : β ⊕ γ → κ) (l : α ⊕ κ → v.idx)
    (hA : ∀ a, HEq (j (.inl (i (.inl a)))) (l (.inl a)))
    (hB : ∀ b, HEq (j (.inl (i (.inr b)))) (l (.inr (k (.inl b)))))
    (hC : ∀ c, HEq (j (.inr c)) (l (.inr (k (.inr c)))))
    (I : Finset α) (J : Finset β) (K : Finset γ) :
    HEq ((productIndex ((productIndex I J).image i) K).image j)
      ((productIndex I ((productIndex J K).image k)).image l) := by
  subst v
  apply heq_of_eq
  unfold productIndex
  simp only [Finset.image_union,Finset.image_image,Finset.union_assoc]
  have ea : j ∘ Sum.inl ∘ i ∘ Sum.inl = l ∘ Sum.inl := funext fun a => eq_of_heq (hA a)
  have eb : j ∘ Sum.inl ∘ i ∘ Sum.inr = l ∘ Sum.inr ∘ k ∘ Sum.inl :=
    funext fun b => eq_of_heq (hB b)
  have ec : j ∘ Sum.inr = l ∘ Sum.inr ∘ k ∘ Sum.inr := funext fun c => eq_of_heq (hC c)
  exact congrArg₂ (· ∪ ·) (congrArg (fun f => I.image f) ea)
    (congrArg₂ (· ∪ ·) (congrArg (fun f => J.image f) eb) (congrArg (fun f => K.image f) ec))

section
variable {T X Y X' T' : FlowTriple P}
  (d : ProdDatum T X Y) (e : FaceDatum X X') (d' : ProdDatum T' X' Y) (e' : FaceDatum T T')
  (h₁ : e'.k.val = e.k.val) (h₂ : d'.k.val + 1 = d.k.val)
include h₁ h₂


theorem leftStage (w : Stage data X') (v : Stage data Y) :
    Stage.p d (w.f e) v = (Stage.p d' w v).f e' :=
  Stage.ext' (prodStratum_faceStratum_left D.X d e d' e' h₁ h₂ w.s v.s)
    (prodStratum_faceStratum_left D.X d e d' e' h₁ h₂ w.t v.t)

theorem leftFin (pin : ProductInput data d) (pin' : ProductInput data d')
    (w : Stage data X') (v : Stage data Y) (I : Finset w.idx) (J : Finset v.idx) :
    HEq (Stage.pi d pin (w.f e) v (w.fi e I,J))
      ((Stage.p d' w v).fi e' (Stage.pi d' pin' w v (I,J))) := by
  rw [Stage.fi_image,Stage.fi_image,Stage.pi_image,Stage.pi_image]
  have h := mix_image (leftStage d e d' e' h₁ h₂ w v) (faceIdx A.index e w.t) id
    (prodIdx A.index d (w.f e).t v.t) (prodIdx A.index d' w.t v.t) (faceIdx A.index e' _)
    (leftIdx (A:=A) d e d' e' h₁ h₂ w.t v.t) I J
  simpa only [Finset.image_id] using h
end
section
variable {T X Y Y' T' : FlowTriple P}
  (d : ProdDatum T X Y) (e : FaceDatum Y Y') (d' : ProdDatum T' X Y') (e' : FaceDatum T T')
  (h₁ : d'.k.val = d.k.val) (h₂ : e'.k.val = d.k.val + e.k.val)
include h₁ h₂


theorem rightStage (w : Stage data X) (v : Stage data Y') :
    Stage.p d w (v.f e) = (Stage.p d' w v).f e' :=
  Stage.ext' (prodStratum_faceStratum_right D.X d e d' e' h₁ h₂ w.s v.s)
    (prodStratum_faceStratum_right D.X d e d' e' h₁ h₂ w.t v.t)

theorem rightFin (pin : ProductInput data d) (pin' : ProductInput data d')
    (w : Stage data X) (v : Stage data Y') (I : Finset w.idx) (J : Finset v.idx) :
    HEq (Stage.pi d pin w (v.f e) (I,v.fi e J))
      ((Stage.p d' w v).fi e' (Stage.pi d' pin' w v (I,J))) := by
  rw [Stage.fi_image,Stage.fi_image,Stage.pi_image,Stage.pi_image]
  have h := mix_image (rightStage d e d' e' h₁ h₂ w v) id (faceIdx A.index e v.t)
    (prodIdx A.index d w.t (v.f e).t) (prodIdx A.index d' w.t v.t) (faceIdx A.index e' _)
    (rightIdx (A:=A) d e d' e' h₁ h₂ w.t v.t) I J
  simpa only [Finset.image_id] using h
end
section
variable {T₁ T₂ A₁ B C : FlowTriple P} (d₁ : ProdDatum T₁ A₁ B)
  (d₂ : ProdDatum T T₁ C) (d₃ : ProdDatum T₂ B C) (d₄ : ProdDatum T A₁ T₂)

theorem tripleStage (w : Stage data A₁) (v : Stage data B) (u : Stage data C) :
    Stage.p d₂ (Stage.p d₁ w v) u=Stage.p d₄ w (Stage.p d₃ v u) :=
  Stage.ext' (prodStratum_assoc D.X d₁ d₂ d₃ d₄ w.s v.s u.s)
    (prodStratum_assoc D.X d₁ d₂ d₃ d₄ w.t v.t u.t)

theorem tripleFin (p₁ : ProductInput data d₁) (p₂ : ProductInput data d₂)
    (p₃ : ProductInput data d₃) (p₄ : ProductInput data d₄)
    (w : Stage data A₁) (v : Stage data B) (u : Stage data C)
    (I : Finset w.idx) (J : Finset v.idx) (K : Finset u.idx) :
    HEq (Stage.pi d₂ p₂ (Stage.p d₁ w v) u (Stage.pi d₁ p₁ w v (I,J),K))
      (Stage.pi d₄ p₄ w (Stage.p d₃ v u) (I,Stage.pi d₃ p₃ v u (J,K))) := by
  rw [Stage.pi_image,Stage.pi_image,Stage.pi_image,Stage.pi_image]
  exact assoc_image (tripleStage d₁ d₂ d₃ d₄ w v u)
    (prodIdx A.index d₁ w.t v.t) (prodIdx A.index d₂ _ u.t)
    (prodIdx A.index d₃ v.t u.t) (prodIdx A.index d₄ w.t _)
    (idxA (A:=A) d₁ d₂ d₃ d₄ w.t v.t u.t) (idxB (A:=A) d₁ d₂ d₃ d₄ w.t v.t u.t)
    (idxC (A:=A) d₁ d₂ d₃ d₄ w.t v.t u.t) I J K
end
end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
