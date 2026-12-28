/-
XT3_FLOER_AUG_ACT_PROD, part 1: the product of two maps of implicit atlases as a map of the
product atlases, and its compatibility with the deformation spaces and the dual orientation
lines (Pardon, arXiv:1309.2370v6, Definitions 6.3.1 and 6.3.2).
-/
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.AtlasTransport
import ImplicitAtlas.Specs.Full.VA.AtlasProductCore
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Input.Main
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.PartialAssoc.Basic

open CategoryTheory
open scoped TensorProduct DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ActProd

open ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence.ProdInput
open ImplicitAtlas.Full.HA (singularPair pairMap relativeShuffleSet relativeShuffle)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.PartialAssoc (pm_pm pm_congr)

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-! ### The labels of a product atlas -/

section SumLabel

variable {ι κ ι' κ' : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ']
  {L₁ : GA.Labels.{0, 0} ι} {L₂ : GA.Labels.{0, 0} κ} {M₁ : GA.Labels.{0, 0} ι'}
  {M₂ : GA.Labels.{0, 0} κ'}

theorem mem_productIndex_inl {I : Finset ι} {J : Finset κ} {a : ι} :
    Sum.inl a ∈ productIndex I J ↔ a ∈ I := by
  simp [productIndex]

theorem mem_productIndex_inr {I : Finset ι} {J : Finset κ} {b : κ} :
    Sum.inr b ∈ productIndex I J ↔ b ∈ J := by
  simp [productIndex]

theorem exists_sumLabel {L : GA.Labels.{0, 0} (ι ⊕ κ)} {M : GA.Labels.{0, 0} (ι' ⊕ κ')}
    (hL : L = productLabels L₁ L₂) (hM : M = productLabels M₁ M₂)
    (φ : LabelIso L₁ M₁) (ψ : LabelIso L₂ M₂) :
    ∃ β : LabelIso L M, (∀ c, β.idx c = Sum.map φ.idx ψ.idx c) ∧
      (∀ a (g : L.Γ (Sum.inl a)) (g' : L₁.Γ a), HEq g g' → HEq (β.gam (Sum.inl a) g) (φ.gam a g')) ∧
      (∀ b (g : L.Γ (Sum.inr b)) (g' : L₂.Γ b), HEq g g' → HEq (β.gam (Sum.inr b) g) (ψ.gam b g')) ∧
      (∀ a (v : L.E (Sum.inl a)) (v' : L₁.E a), HEq v v' → HEq (β.obs (Sum.inl a) v) (φ.obs a v')) ∧
      (∀ b (v : L.E (Sum.inr b)) (v' : L₂.E b), HEq v v' → HEq (β.obs (Sum.inr b) v) (ψ.obs b v')) := by
  subst hL hM
  let β : LabelIso (productLabels L₁ L₂) (productLabels M₁ M₂) :=
    { idx := Equiv.sumCongr φ.idx ψ.idx
      gam := fun c => match c with
        | .inl a => φ.gam a
        | .inr b => ψ.gam b
      obs := fun c => match c with
        | .inl a => φ.obs a
        | .inr b => ψ.obs b
      obs_act := fun c => match c with
        | .inl a => φ.obs_act a
        | .inr b => ψ.obs_act b }
  refine ⟨β, fun c => by cases c <;> rfl, ?_, ?_, ?_, ?_⟩
  all_goals
    intro x g g' h
    cases eq_of_heq h
    exact HEq.rfl

end SumLabel

/-- Transport of a family of spaces along an equality of indices. -/
def famHom {α : Type} (S : α → Type) [∀ a, TopologicalSpace (S a)] {a b : α} (h : a = b) :
    C(S a, S b) := by
  subst h
  exact ContinuousMap.id _

/-! ### The product of two maps of atlases -/

section SumMap

variable {X₁ X₂ Y₁ Y₂ : Type} [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁]
  [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂] [TopologicalSpace Y₁] [CompactSpace Y₁]
  [T2Space Y₁] [TopologicalSpace Y₂] [CompactSpace Y₂] [T2Space Y₂]
  {ι κ ι' κ' : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ']
  [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] {d e d' e' : ℤ}
  {A : GA.Atlas X₁ ι d} {B : GA.Atlas X₂ κ e} {P : GA.Atlas (X₁ × X₂) (ι ⊕ κ) (d + e)}
  {A' : GA.Atlas Y₁ ι' d'} {B' : GA.Atlas Y₂ κ' e'}
  {P' : GA.Atlas (Y₁ × Y₂) (ι' ⊕ κ') (d' + e')}
  {c : ∀ (I : Finset ι) (J : Finset κ),
    P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J}
  {c' : ∀ (I : Finset ι') (J : Finset κ'),
    P'.charts.space (productIndex I J) ≃ₜ A'.charts.space I × B'.charts.space J}

theorem exists_sumMap (hc : IsProductCharts A B P c) (hc' : IsProductCharts A' B' P' c')
    (φ : AtlasMap A A') (ψ : AtlasMap B B') :
    ∃ χ : AtlasMap P P',
      (∀ c₀, χ.idx c₀ = Sum.map φ.idx ψ.idx c₀) ∧
      (∀ a (g : P.lab.Γ (Sum.inl a)) (g' : A.lab.Γ a), HEq g g' →
        HEq (χ.gam (Sum.inl a) g) (φ.gam a g')) ∧
      (∀ b (g : P.lab.Γ (Sum.inr b)) (g' : B.lab.Γ b), HEq g g' →
        HEq (χ.gam (Sum.inr b) g) (ψ.gam b g')) ∧
      (∀ a (v : P.lab.E (Sum.inl a)) (v' : A.lab.E a), HEq v v' →
        HEq (χ.obs (Sum.inl a) v) (φ.obs a v')) ∧
      (∀ b (v : P.lab.E (Sum.inr b)) (v' : B.lab.E b), HEq v v' →
        HEq (χ.obs (Sum.inr b) v) (ψ.obs b v')) ∧
      (∀ (I₁ : Finset ι) (I₂ : Finset κ) (K₁ : Finset ι') (K₂ : Finset κ')
        (hK : ∀ a, a ∈ productIndex I₁ I₂ ↔ χ.idx a ∈ productIndex K₁ K₂)
        (h₁ : ∀ a, a ∈ I₁ ↔ φ.idx a ∈ K₁) (h₂ : ∀ b, b ∈ I₂ ↔ ψ.idx b ∈ K₂)
        (z : P.charts.space (productIndex I₁ I₂)),
        c' K₁ K₂ (χ.chart (productIndex I₁ I₂) (productIndex K₁ K₂) hK z) =
          (φ.chart I₁ K₁ h₁ (c I₁ I₂ z).1, ψ.chart I₂ K₂ h₂ (c I₁ I₂ z).2)) := by
  obtain ⟨β, hβ, hβgl, hβgr, hβol, hβor⟩ := exists_sumLabel hc.lab hc'.lab φ.toLabelIso ψ.toLabelIso
  have hm₁ : ∀ (I : Finset (ι ⊕ κ)) (K : Finset (ι' ⊕ κ')), (∀ a, a ∈ I ↔ β.idx a ∈ K) →
      ∀ a, a ∈ I.toLeft ↔ φ.idx a ∈ K.toLeft := fun I K hK a => by
    simp only [Finset.mem_toLeft, hK, hβ, Sum.map_inl]
  have hm₂ : ∀ (I : Finset (ι ⊕ κ)) (K : Finset (ι' ⊕ κ')), (∀ a, a ∈ I ↔ β.idx a ∈ K) →
      ∀ b, b ∈ I.toRight ↔ ψ.idx b ∈ K.toRight := fun I K hK b => by
    simp only [Finset.mem_toRight, hK, hβ, Sum.map_inr]
  let ch : ∀ (I : Finset (ι ⊕ κ)) (K : Finset (ι' ⊕ κ')), (∀ a, a ∈ I ↔ β.idx a ∈ K) →
      C(P.charts.space I, P'.charts.space K) := fun I K hK =>
    (famHom P'.charts.space (productIndex_toLeft_toRight K)).comp
      ((⟨(c' K.toLeft K.toRight).symm, (c' K.toLeft K.toRight).symm.continuous⟩ : C(_, _)).comp
        ((ContinuousMap.prodMap (φ.chart I.toLeft K.toLeft (hm₁ I K hK))
            (ψ.chart I.toRight K.toRight (hm₂ I K hK))).comp
          ((⟨c I.toLeft I.toRight, (c I.toLeft I.toRight).continuous⟩ : C(_, _)).comp
            (famHom P.charts.space (productIndex_toLeft_toRight I).symm))))
  have spec : ∀ (I₁ : Finset ι) (I₂ : Finset κ) (K₁ : Finset ι') (K₂ : Finset κ')
      (hK : ∀ a, a ∈ productIndex I₁ I₂ ↔ β.idx a ∈ productIndex K₁ K₂)
      (h₁ : ∀ a, a ∈ I₁ ↔ φ.idx a ∈ K₁) (h₂ : ∀ b, b ∈ I₂ ↔ ψ.idx b ∈ K₂)
      (z : P.charts.space (productIndex I₁ I₂)),
      c' K₁ K₂ (ch _ _ hK z) =
        (φ.chart I₁ K₁ h₁ (c I₁ I₂ z).1, ψ.chart I₂ K₂ h₂ (c I₁ I₂ z).2) := by
    intro I₁ I₂ K₁ K₂ hK h₁ h₂ z
    have key : ∀ (J₁ : Finset ι) (J₂ : Finset κ) (L₁ : Finset ι') (L₂ : Finset κ')
        (eI : productIndex J₁ J₂ = productIndex I₁ I₂) (eL : productIndex L₁ L₂ = productIndex K₁ K₂)
        (m₁ : ∀ a, a ∈ J₁ ↔ φ.idx a ∈ L₁) (m₂ : ∀ b, b ∈ J₂ ↔ ψ.idx b ∈ L₂),
        famHom P'.charts.space eL ((c' L₁ L₂).symm
          (φ.chart J₁ L₁ m₁ (c J₁ J₂ (famHom P.charts.space eI.symm z)).1,
            ψ.chart J₂ L₂ m₂ (c J₁ J₂ (famHom P.charts.space eI.symm z)).2)) =
        (c' K₁ K₂).symm (φ.chart I₁ K₁ h₁ (c I₁ I₂ z).1, ψ.chart I₂ K₂ h₂ (c I₁ I₂ z).2) := by
      intro J₁ J₂ L₁ L₂ eI eL m₁ m₂
      have a₁ : J₁ = I₁ := by rw [← toLeft_productIndex J₁ J₂, eI, toLeft_productIndex]
      have a₂ : J₂ = I₂ := by rw [← toRight_productIndex J₁ J₂, eI, toRight_productIndex]
      have b₁ : L₁ = K₁ := by rw [← toLeft_productIndex L₁ L₂, eL, toLeft_productIndex]
      have b₂ : L₂ = K₂ := by rw [← toRight_productIndex L₁ L₂, eL, toRight_productIndex]
      subst a₁ a₂ b₁ b₂
      rfl
    have this : ch _ _ hK z =
        (c' K₁ K₂).symm (φ.chart I₁ K₁ h₁ (c I₁ I₂ z).1, ψ.chart I₂ K₂ h₂ (c I₁ I₂ z).2) :=
      key _ _ _ _ (productIndex_toLeft_toRight _) (productIndex_toLeft_toRight _)
        (hm₁ _ _ hK) (hm₂ _ _ hK)
    rw [this, Homeomorph.apply_symm_apply]
  have split : ∀ (I : Finset (ι ⊕ κ)), ∃ I₁ I₂, I = productIndex I₁ I₂ := fun I =>
    ⟨_, _, (productIndex_toLeft_toRight I).symm⟩
  have split' : ∀ (K : Finset (ι' ⊕ κ')), ∃ K₁ K₂, K = productIndex K₁ K₂ := fun K =>
    ⟨_, _, (productIndex_toLeft_toRight K).symm⟩
  have fac : ∀ (I₁ : Finset ι) (I₂ : Finset κ) (K₁ : Finset ι') (K₂ : Finset κ'),
      (∀ a, a ∈ productIndex I₁ I₂ ↔ β.idx a ∈ productIndex K₁ K₂) →
      (∀ a, a ∈ I₁ ↔ φ.idx a ∈ K₁) ∧ (∀ b, b ∈ I₂ ↔ ψ.idx b ∈ K₂) := by
    intro I₁ I₂ K₁ K₂ h
    refine ⟨fun a => ?_, fun b => ?_⟩
    · have := h (Sum.inl a)
      rwa [mem_productIndex_inl, hβ, Sum.map_inl, mem_productIndex_inl] at this
    · have := h (Sum.inr b)
      rwa [mem_productIndex_inr, hβ, Sum.map_inr, mem_productIndex_inr] at this
  have hact : ∀ (I : Finset (ι ⊕ κ)) (K : Finset (ι' ⊕ κ')) (h : ∀ a, a ∈ I ↔ β.idx a ∈ K)
      (g : GA.Gamma P.lab I) (x : P.charts.space I),
      ch I K h (P.charts.act I g x) = P'.charts.act K (gamEq (β.fin I K h) g) (ch I K h x) := by
    intro I K h g x
    obtain ⟨I₁, I₂, rfl⟩ := split I
    obtain ⟨K₁, K₂, rfl⟩ := split' K
    obtain ⟨h₁, h₂⟩ := fac I₁ I₂ K₁ K₂ h
    apply (c' K₁ K₂).injective
    rw [spec I₁ I₂ K₁ K₂ h h₁ h₂]
    let g₁ : GA.Gamma A.lab I₁ := fun a =>
      cast (congrArg (fun L : GA.Labels.{0, 0} (ι ⊕ κ) => L.Γ (Sum.inl a.1)) hc.lab)
        (g ⟨Sum.inl a.1, mem_productIndex_inl.2 a.2⟩)
    let g₂ : GA.Gamma B.lab I₂ := fun b =>
      cast (congrArg (fun L : GA.Labels.{0, 0} (ι ⊕ κ) => L.Γ (Sum.inr b.1)) hc.lab)
        (g ⟨Sum.inr b.1, mem_productIndex_inr.2 b.2⟩)
    have e₁ := hc.act I₁ I₂ g g₁ g₂ (fun a ha ha' => (cast_heq _ _).symm)
      (fun b hb hb' => (cast_heq _ _).symm) x
    have e₂ := hc'.act K₁ K₂ (gamEq (β.fin _ _ h) g) (gamEq (φ.fin I₁ K₁ h₁) g₁)
      (gamEq (ψ.fin I₂ K₂ h₂) g₂) (by
        intro a' ha ha'
        obtain ⟨a, rfl⟩ := φ.idx.surjective a'
        have ha₀ : a ∈ I₁ := (h₁ a).2 ha
        have hx : (⟨Sum.inl (φ.idx a), ha'⟩ : ↥(productIndex K₁ K₂)) =
            (β.fin _ _ h).idx ⟨Sum.inl a, mem_productIndex_inl.2 ha₀⟩ :=
          Subtype.ext (by
            change Sum.inl (φ.idx a) = β.idx (Sum.inl a)
            rw [hβ, Sum.map_inl])
        have hy : (⟨φ.idx a, ha⟩ : ↥K₁) = (φ.fin _ _ h₁).idx ⟨a, ha₀⟩ := rfl
        rw [hx, hy]
        erw [gamEq_apply, gamEq_apply]
        exact hβgl a _ _ (cast_heq _ _).symm) (by
        intro b' hb hb'
        obtain ⟨b, rfl⟩ := ψ.idx.surjective b'
        have hb₀ : b ∈ I₂ := (h₂ b).2 hb
        have hx : (⟨Sum.inr (ψ.idx b), hb'⟩ : ↥(productIndex K₁ K₂)) =
            (β.fin _ _ h).idx ⟨Sum.inr b, mem_productIndex_inr.2 hb₀⟩ :=
          Subtype.ext (by
            change Sum.inr (ψ.idx b) = β.idx (Sum.inr b)
            rw [hβ, Sum.map_inr])
        have hy : (⟨ψ.idx b, hb⟩ : ↥K₂) = (ψ.fin _ _ h₂).idx ⟨b, hb₀⟩ := rfl
        rw [hx, hy]
        erw [gamEq_apply, gamEq_apply]
        exact hβgr b _ _ (cast_heq _ _).symm) (ch _ _ h x)
    rw [e₂, spec I₁ I₂ K₁ K₂ h h₁ h₂]
    refine (congrArg (fun w => (φ.chart I₁ K₁ h₁ w.1, ψ.chart I₂ K₂ h₂ w.2)) e₁).trans ?_
    exact Prod.ext (φ.chart_act _ _ h₁ g₁ _) (ψ.chart_act _ _ h₂ g₂ _)
  have coordc : ∀ (K : Finset (ι' ⊕ κ')) (s t : K) (_ : s = t) (z : P'.charts.space K),
      HEq (P'.charts.coord K s z) (P'.charts.coord K t z) := by
    intro K s t e z
    subst e
    rfl
  have hcoord : ∀ (I : Finset (ι ⊕ κ)) (K : Finset (ι' ⊕ κ')) (h : ∀ a, a ∈ I ↔ β.idx a ∈ K)
      (a : I) (x : P.charts.space I),
      P'.charts.coord K (memEquiv β.idx I K h a) (ch I K h x) = β.obs a.val (P.charts.coord I a x) := by
    intro I K h a x
    obtain ⟨I₁, I₂, rfl⟩ := split I
    obtain ⟨K₁, K₂, rfl⟩ := split' K
    obtain ⟨h₁, h₂⟩ := fac I₁ I₂ K₁ K₂ h
    obtain ⟨c₀, hc₀⟩ := a
    cases c₀ with
    | inl a =>
      have ha : a ∈ I₁ := mem_productIndex_inl.1 hc₀
      have hx : memEquiv β.idx _ _ h ⟨Sum.inl a, hc₀⟩ =
          ⟨Sum.inl (φ.idx a), mem_productIndex_inl.2 ((h₁ a).1 ha)⟩ :=
        Subtype.ext (by
          change β.idx (Sum.inl a) = Sum.inl (φ.idx a)
          rw [hβ, Sum.map_inl])
      apply eq_of_heq
      refine (coordc _ _ _ hx _).trans ?_
      refine (hc'.coord_left K₁ K₂ _ (φ.idx a) ((h₁ a).1 ha) _).trans ?_
      rw [spec I₁ I₂ K₁ K₂ h h₁ h₂]
      refine (heq_of_eq (φ.chart_coord I₁ K₁ h₁ ⟨a, ha⟩ (c I₁ I₂ x).1)).trans ?_
      exact (hβol a _ _ (hc.coord_left I₁ I₂ x a ha hc₀)).symm
    | inr b =>
      have hb : b ∈ I₂ := mem_productIndex_inr.1 hc₀
      have hx : memEquiv β.idx _ _ h ⟨Sum.inr b, hc₀⟩ =
          ⟨Sum.inr (ψ.idx b), mem_productIndex_inr.2 ((h₂ b).1 hb)⟩ :=
        Subtype.ext (by
          change β.idx (Sum.inr b) = Sum.inr (ψ.idx b)
          rw [hβ, Sum.map_inr])
      apply eq_of_heq
      refine (coordc _ _ _ hx _).trans ?_
      refine (hc'.coord_right K₁ K₂ _ (ψ.idx b) ((h₂ b).1 hb) _).trans ?_
      rw [spec I₁ I₂ K₁ K₂ h h₁ h₂]
      refine (heq_of_eq (ψ.chart_coord I₂ K₂ h₂ ⟨b, hb⟩ (c I₁ I₂ x).2)).trans ?_
      exact (hβor b _ _ (hc.coord_right I₁ I₂ x b hb hc₀)).symm
  have hreg : ∀ (I : Finset (ι ⊕ κ)) (K : Finset (ι' ⊕ κ')) (h : ∀ a, a ∈ I ↔ β.idx a ∈ K)
      (x : P.charts.space I), x ∈ P.charts.reg I → ch I K h x ∈ P'.charts.reg K := by
    intro I K h x hx
    obtain ⟨I₁, I₂, rfl⟩ := split I
    obtain ⟨K₁, K₂, rfl⟩ := split' K
    obtain ⟨h₁, h₂⟩ := fac I₁ I₂ K₁ K₂ h
    refine (hc'.reg K₁ K₂ _).2 ?_
    rw [spec I₁ I₂ K₁ K₂ h h₁ h₂]
    have := (hc.reg I₁ I₂ x).1 hx
    exact ⟨φ.chart_reg _ _ h₁ _ this.1, ψ.chart_reg _ _ h₂ _ this.2⟩
  have hfoot : ∀ (I : Finset (ι ⊕ κ)) (K : Finset (ι' ⊕ κ')) (h : ∀ a, a ∈ I ↔ β.idx a ∈ K)
      (J : Finset (ι ⊕ κ)) (L : Finset (ι' ⊕ κ')) (h' : ∀ a, a ∈ J ↔ β.idx a ∈ L)
      (y : P.charts.space J) (x : P.charts.space I),
      GA.Foot P.transitions I J y x → GA.Foot P'.transitions K L (ch J L h' y) (ch I K h x) := by
    intro I K h J L h' y x hf
    obtain ⟨I₁, I₂, rfl⟩ := split I
    obtain ⟨K₁, K₂, rfl⟩ := split' K
    obtain ⟨J₁, J₂, rfl⟩ := split J
    obtain ⟨L₁, L₂, rfl⟩ := split' L
    obtain ⟨h₁, h₂⟩ := fac I₁ I₂ K₁ K₂ h
    obtain ⟨h₁', h₂'⟩ := fac J₁ J₂ L₁ L₂ h'
    have := (hc.foot I₁ I₂ J₁ J₂ y x).1 hf
    refine (hc'.foot K₁ K₂ L₁ L₂ _ _).2 ?_
    rw [spec J₁ J₂ L₁ L₂ h' h₁' h₂', spec I₁ I₂ K₁ K₂ h h₁ h₂]
    exact ⟨φ.chart_foot _ _ h₁ _ _ h₁' _ _ this.1, ψ.chart_foot _ _ h₂ _ _ h₂' _ _ this.2⟩
  exact ⟨{ β with
      dim_eq := by rw [φ.dim_eq, ψ.dim_eq]
      chart := ch
      chart_act := hact
      chart_coord := hcoord
      chart_reg := hreg
      chart_foot := hfoot }, hβ, hβgl, hβgr, hβol, hβor, spec⟩

/-! ### Obstruction spaces and deformation spaces -/

theorem obsEq_sum (χ : AtlasMap P P') (φ : AtlasMap A A') (ψ : AtlasMap B B')
    (hidx : ∀ c₀, χ.idx c₀ = Sum.map φ.idx ψ.idx c₀)
    (hl : ∀ a (v : P.lab.E (Sum.inl a)) (v' : A.lab.E a), HEq v v' →
      HEq (χ.obs (Sum.inl a) v) (φ.obs a v'))
    (hr : ∀ b (v : P.lab.E (Sum.inr b)) (v' : B.lab.E b), HEq v v' →
      HEq (χ.obs (Sum.inr b) v) (ψ.obs b v'))
    (Φ : (GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) ≃L[ℝ] GA.E P.lab Finset.univ)
    (hΦ : IsProductObsEquiv Φ)
    (Φ' : (GA.E A'.lab Finset.univ × GA.E B'.lab Finset.univ) ≃L[ℝ] GA.E P'.lab Finset.univ)
    (hΦ' : IsProductObsEquiv Φ')
    (v : GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) :
    obsEq (χ.fin _ _ χ.mem_univ) (Φ v) =
      Φ' (obsEq (φ.fin _ _ φ.mem_univ) v.1, obsEq (ψ.fin _ _ ψ.mem_univ) v.2) := by
  funext ⟨k, hk⟩
  rcases k with a' | b'
  · obtain ⟨a, rfl⟩ := φ.idx.surjective a'
    have hx : (⟨Sum.inl (φ.idx a), hk⟩ : ↥(Finset.univ : Finset (ι' ⊕ κ'))) =
        (χ.fin _ _ χ.mem_univ).idx ⟨Sum.inl a, Finset.mem_univ _⟩ :=
      Subtype.ext (by
        change Sum.inl (φ.idx a) = χ.idx (Sum.inl a)
        rw [hidx, Sum.map_inl])
    apply eq_of_heq
    refine HEq.trans ?_ (hΦ'.1 (obsEq (φ.fin _ _ φ.mem_univ) v.1, obsEq (ψ.fin _ _ ψ.mem_univ) v.2)
      (φ.idx a)).symm
    rw [hx]
    erw [obsEq_apply]
    have hy : (⟨φ.idx a, Finset.mem_univ _⟩ : ↥(Finset.univ : Finset ι')) =
        (φ.fin _ _ φ.mem_univ).idx ⟨a, Finset.mem_univ _⟩ := rfl
    change HEq _ (obsEq (φ.fin _ _ φ.mem_univ) v.1 ⟨φ.idx a, Finset.mem_univ _⟩)
    rw [hy]
    erw [obsEq_apply]
    exact hl a _ _ (hΦ.1 v a)
  · obtain ⟨b, rfl⟩ := ψ.idx.surjective b'
    have hx : (⟨Sum.inr (ψ.idx b), hk⟩ : ↥(Finset.univ : Finset (ι' ⊕ κ'))) =
        (χ.fin _ _ χ.mem_univ).idx ⟨Sum.inr b, Finset.mem_univ _⟩ :=
      Subtype.ext (by
        change Sum.inr (ψ.idx b) = χ.idx (Sum.inr b)
        rw [hidx, Sum.map_inr])
    apply eq_of_heq
    refine HEq.trans ?_ (hΦ'.2 (obsEq (φ.fin _ _ φ.mem_univ) v.1, obsEq (ψ.fin _ _ ψ.mem_univ) v.2)
      (ψ.idx b)).symm
    rw [hx]
    erw [obsEq_apply]
    have hy : (⟨ψ.idx b, Finset.mem_univ _⟩ : ↥(Finset.univ : Finset κ')) =
        (ψ.fin _ _ ψ.mem_univ).idx ⟨b, Finset.mem_univ _⟩ := rfl
    change HEq _ (obsEq (ψ.fin _ _ ψ.mem_univ) v.2 ⟨ψ.idx b, Finset.mem_univ _⟩)
    rw [hy]
    erw [obsEq_apply]
    exact hr b _ _ (hΦ.2 v b)

theorem deformTo_sum (χ : AtlasMap P P') (φ : AtlasMap A A') (ψ : AtlasMap B B')
    (hidx : ∀ c₀, χ.idx c₀ = Sum.map φ.idx ψ.idx c₀)
    (hl : ∀ a (v : P.lab.E (Sum.inl a)) (v' : A.lab.E a), HEq v v' →
      HEq (χ.obs (Sum.inl a) v) (φ.obs a v'))
    (hr : ∀ b (v : P.lab.E (Sum.inr b)) (v' : B.lab.E b), HEq v v' →
      HEq (χ.obs (Sum.inr b) v) (ψ.obs b v'))
    (hχc : ∀ (I₁ : Finset ι) (I₂ : Finset κ) (K₁ : Finset ι') (K₂ : Finset κ')
      (hK : ∀ a, a ∈ productIndex I₁ I₂ ↔ χ.idx a ∈ productIndex K₁ K₂)
      (h₁ : ∀ a, a ∈ I₁ ↔ φ.idx a ∈ K₁) (h₂ : ∀ b, b ∈ I₂ ↔ ψ.idx b ∈ K₂)
      (z : P.charts.space (productIndex I₁ I₂)),
      c' K₁ K₂ (χ.chart (productIndex I₁ I₂) (productIndex K₁ K₂) hK z) =
        (φ.chart I₁ K₁ h₁ (c I₁ I₂ z).1, ψ.chart I₂ K₂ h₂ (c I₁ I₂ z).2))
    (Φ : (GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) ≃L[ℝ] GA.E P.lab Finset.univ)
    (hΦ : IsProductObsEquiv Φ)
    (Φ' : (GA.E A'.lab Finset.univ × GA.E B'.lab Finset.univ) ≃L[ℝ] GA.E P'.lab Finset.univ)
    (hΦ' : IsProductObsEquiv Φ')
    (I1 J1 : Finset ι) (I2 J2 : Finset κ) (K1 L1 : Finset ι') (K2 L2 : Finset κ')
    (hI : ∀ a, a ∈ productIndex I1 I2 ↔ χ.idx a ∈ productIndex K1 K2)
    (hJ : ∀ a, a ∈ productIndex J1 J2 ↔ χ.idx a ∈ productIndex L1 L2)
    (hI1 : ∀ a, a ∈ I1 ↔ φ.idx a ∈ K1) (hJ1 : ∀ a, a ∈ J1 ↔ φ.idx a ∈ L1)
    (hI2 : ∀ b, b ∈ I2 ↔ ψ.idx b ∈ K2) (hJ2 : ∀ b, b ∈ J2 ↔ ψ.idx b ∈ L2)
    (ψ₀ : C(↥(deform A I1 J1) × ↥(deform B I2 J2),
      ↥(deform P (productIndex I1 I2) (productIndex J1 J2))))
    (hψ₀ : IsProductDeformMap A B P c Φ I1 J1 I2 J2 ψ₀)
    (ψ₀' : C(↥(deform A' K1 L1) × ↥(deform B' K2 L2),
      ↥(deform P' (productIndex K1 K2) (productIndex L1 L2))))
    (hψ₀' : IsProductDeformMap A' B' P' c' Φ' K1 L1 K2 L2 ψ₀')
    (z : ↥(deform A I1 J1) × ↥(deform B I2 J2)) :
    deformTo χ (productIndex I1 I2) (productIndex J1 J2) (productIndex K1 K2) (productIndex L1 L2)
        hI hJ (ψ₀ z) =
      ψ₀' (deformTo φ I1 J1 K1 L1 hI1 hJ1 z.1, deformTo ψ I2 J2 K2 L2 hI2 hJ2 z.2) := by
  have h := hψ₀ z
  have h' := hψ₀' (deformTo φ I1 J1 K1 L1 hI1 hJ1 z.1, deformTo ψ I2 J2 K2 L2 hI2 hJ2 z.2)
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [deformTo_vec, h.1, h'.1]
    exact obsEq_sum χ φ ψ hidx hl hr Φ hΦ Φ' hΦ' _
  · funext k
    obtain ⟨k₀, rfl⟩ := χ.idx.surjective k
    change (ψ₀ z).val.2.1 (χ.idx.symm (χ.idx k₀)) = (ψ₀' _).val.2.1 (χ.idx k₀)
    rw [Equiv.symm_apply_apply]
    rcases k₀ with a | b
    · rw [hidx, Sum.map_inl, h.2.1, h'.2.1]
      change z.1.val.2.1 a = z.1.val.2.1 (φ.idx.symm (φ.idx a))
      rw [Equiv.symm_apply_apply]
    · rw [hidx, Sum.map_inr, h.2.2.1, h'.2.2.1]
      change z.2.val.2.1 b = z.2.val.2.1 (ψ.idx.symm (ψ.idx b))
      rw [Equiv.symm_apply_apply]
  · apply (c' L1 L2).injective
    rw [deformTo_foot, hχc J1 J2 L1 L2 hJ hJ1 hJ2, h'.2.2.2, h.2.2.2]
    rfl

end SumMap

/-! ### Dual orientation lines -/

section DualLines

variable (R : Type) [CommRing R]
  {E F G E' F' G' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G']

theorem prodClass_nat (Φ : (E × F) ≃L[ℝ] G) (Φ' : (E' × F') ≃L[ℝ] G')
    (α : E ≃L[ℝ] E') (β : F ≃L[ℝ] F') (γ : G ≃L[ℝ] G')
    (hγ : ∀ x y, γ (Φ (x, y)) = Φ' (α x, β y)) (p q n : ℕ) (h : p + q = n)
    (x : (singularPair R ({0}ᶜ : Set E)).cycles p)
    (y : (singularPair R ({0}ᶜ : Set F)).cycles q) :
    (HomologicalComplex.homologyMap (originPairIso R γ).hom n).hom
        (ExteriorDual.prodClass R Φ p q n h x y) =
      ExteriorDual.prodClass R Φ' p q n h
        ((HomologicalComplex.cyclesMap (originPairIso R α).hom p).hom x)
        ((HomologicalComplex.cyclesMap (originPairIso R β).hom q).hom y) := by
  have hchain : ∀ (a : (singularPair R ({0}ᶜ : Set E)).X p)
      (b : (singularPair R ({0}ᶜ : Set F)).X q),
      ((originPairIso R γ).hom.f n).hom (ExteriorDual.prodChain R Φ p q n h a b) =
        ExteriorDual.prodChain R Φ' p q n h (((originPairIso R α).hom.f p).hom a)
          (((originPairIso R β).hom.f q).hom b) := by
    intro a b
    subst h
    have hα : Set.MapsTo (⟨α, α.continuous⟩ : C(E, E')) ({0}ᶜ) ({0}ᶜ) :=
      fun v hv h0 => hv (α.map_eq_zero_iff.mp h0)
    have hβ : Set.MapsTo (⟨β, β.continuous⟩ : C(F, F')) ({0}ᶜ) ({0}ᶜ) :=
      fun v hv h0 => hv (β.map_eq_zero_iff.mp h0)
    have hγ' : Set.MapsTo (⟨γ, γ.continuous⟩ : C(G, G')) ({0}ᶜ) ({0}ᶜ) :=
      fun v hv h0 => hv (γ.map_eq_zero_iff.mp h0)
    change ((pairMap R _ _ (⟨γ, γ.continuous⟩ : C(G, G')) hγ').f (p + q)).hom'
        (((pairMap R _ _ (ExteriorDual.prodMapC Φ) (ExteriorDual.prod_mapsTo Φ)).f (p + q)).hom'
          (relativeShuffle R ({0}ᶜ : Set E) ({0}ᶜ : Set F) p q a b)) =
      ((pairMap R _ _ (ExteriorDual.prodMapC Φ') (ExteriorDual.prod_mapsTo Φ')).f (p + q)).hom'
        (relativeShuffle R ({0}ᶜ : Set E') ({0}ᶜ : Set F') p q
          (((pairMap R _ _ (⟨α, α.continuous⟩ : C(E, E')) hα).f p).hom' a)
          (((pairMap R _ _ (⟨β, β.continuous⟩ : C(F, F')) hβ).f q).hom' b))
    rw [← adjoin_pairMap_shuffle R _ _ _ _ _ _ hα hβ p q a b, pm_pm, pm_pm]
    exact pm_congr R _ _ _ _ _ _ (fun z => hγ z.1 z.2) _ _
  have hc : (HomologicalComplex.cyclesMap (originPairIso R γ).hom n).hom
        (ExteriorDual.prodCycle R Φ p q n h x y) =
      ExteriorDual.prodCycle R Φ' p q n h
        ((HomologicalComplex.cyclesMap (originPairIso R α).hom p).hom x)
        ((HomologicalComplex.cyclesMap (originPairIso R β).hom q).hom y) := by
    apply (show Function.Injective ((singularPair R ({0}ᶜ : Set G')).iCycles n).hom from
      (ModuleCat.mono_iff_injective _).mp inferInstance)
    have m₁ := CategoryTheory.congr_fun (HomologicalComplex.cyclesMap_i (originPairIso R γ).hom n)
      (ExteriorDual.prodCycle R Φ p q n h x y)
    have m₂ := CategoryTheory.congr_fun (HomologicalComplex.cyclesMap_i (originPairIso R α).hom p) x
    have m₃ := CategoryTheory.congr_fun (HomologicalComplex.cyclesMap_i (originPairIso R β).hom q) y
    refine m₁.trans ?_
    change ((originPairIso R γ).hom.f n).hom (((singularPair R ({0}ᶜ : Set G)).iCycles n).hom
      (ExteriorDual.prodCycle R Φ p q n h x y)) = _
    rw [ExteriorDual.prodCycle_rep, ExteriorDual.prodCycle_rep, hchain]
    exact congr (congrArg (fun a => ⇑(ExteriorDual.prodChain R Φ' p q n h a)) m₂.symm) m₃.symm
  rw [ExteriorDual.prodClass_apply, ExteriorDual.prodClass_apply, ← hc]
  exact CategoryTheory.congr_fun
    (HomologicalComplex.homologyπ_naturality (originPairIso R γ).hom n)
    (ExteriorDual.prodCycle R Φ p q n h x y)

/-- The transport of dual orientation lines, with a free degree. -/
def dualDeg {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (α : V ≃L[ℝ] W) (p p' : ℕ) (e : p = p') :
    Module.Dual R ((singularPair R ({0}ᶜ : Set V)).homology p) →ₗ[R]
      Module.Dual R ((singularPair R ({0}ᶜ : Set W)).homology p') :=
  (((HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) p).mapIso
      (originPairIso R α) ≪≫
    eqToIso (congrArg (fun k => (singularPair R ({0}ᶜ : Set W)).homology k) e)).inv.hom).dualMap

theorem dualObsMap_eq_dualDeg {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    {L : GA.Labels.{0, 0} ι} {M : GA.Labels.{0, 0} κ} {I : Finset ι} {K : Finset κ}
    (ψ : FinIso L I M K) :
    dualObsMap ψ R = dualDeg R (obsEq ψ) (GA.dimE L I) (GA.dimE M K) (dimE_eq ψ) := rfl

theorem dualDeg_apply_rfl {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (α : V ≃L[ℝ] W) (p : ℕ)
    (u : Module.Dual R ((singularPair R ({0}ᶜ : Set V)).homology p))
    (t : (singularPair R ({0}ᶜ : Set W)).homology p) :
    dualDeg R α p p rfl u t =
      u ((HomologicalComplex.homologyMap (originPairIso R α).inv p).hom t) := by
  change u (((eqToIso (rfl : (singularPair R ({0}ᶜ : Set W)).homology p = _)).inv ≫
    HomologicalComplex.homologyMap (originPairIso R α).inv p).hom t) = _
  rw [eqToIso.inv, eqToHom_refl, Category.id_comp]

theorem prodDual_nat (Φ : (E × F) ≃L[ℝ] G) (Φ' : (E' × F') ≃L[ℝ] G')
    (α : E ≃L[ℝ] E') (β : F ≃L[ℝ] F') (γ : G ≃L[ℝ] G')
    (hγ : ∀ x y, γ (Φ (x, y)) = Φ' (α x, β y)) (p q n p' q' n' : ℕ) (h : p + q = n)
    (h' : p' + q' = n') (ep : p = p') (eq : q = q') (en : n = n')
    (hp : Module.finrank ℝ E = p) (hq : Module.finrank ℝ F = q)
    (hp' : Module.finrank ℝ E' = p') (hq' : Module.finrank ℝ F' = q')
    (u : Module.Dual R ((singularPair R ({0}ᶜ : Set E)).homology p))
    (v : Module.Dual R ((singularPair R ({0}ᶜ : Set F)).homology q)) :
    dualDeg R γ n n' en (ExteriorDual.prodDual R Φ p q n h hp hq u v) =
      ExteriorDual.prodDual R Φ' p' q' n' h' hp' hq' (dualDeg R α p p' ep u)
        (dualDeg R β q q' eq v) := by
  subst ep eq en
  apply ExteriorDual.prodDual_unique R Φ' p q n h' hp' hq'
  intro x y
  have key := prodClass_nat R Φ' Φ α.symm β.symm γ.symm (fun a b => by
    rw [γ.symm_apply_eq, hγ, α.apply_symm_apply, β.apply_symm_apply]) p q n h' x y
  rw [dualDeg_apply_rfl, dualDeg_apply_rfl, dualDeg_apply_rfl]
  change (ExteriorDual.prodDual R Φ p q n h hp hq u v)
      ((HomologicalComplex.homologyMap (originPairIso R γ.symm).hom n).hom
        (ExteriorDual.prodClass R Φ' p q n h' x y)) =
    u ((HomologicalComplex.homologyMap (originPairIso R α.symm).hom p).hom
        (((singularPair R ({0}ᶜ : Set E')).homologyπ p).hom x)) *
      v ((HomologicalComplex.homologyMap (originPairIso R β.symm).hom q).hom
        (((singularPair R ({0}ᶜ : Set F')).homologyπ q).hom y))
  rw [key]
  refine (ExteriorDual.prodDual_apply R Φ p q n h hp hq u v _ _).trans ?_
  refine congrArg₂ (· * ·) (congrArg u ?_) (congrArg v ?_)
  · exact (CategoryTheory.congr_fun
      (HomologicalComplex.homologyπ_naturality (originPairIso R α.symm).hom p) x).symm
  · exact (CategoryTheory.congr_fun
      (HomologicalComplex.homologyπ_naturality (originPairIso R β.symm).hom q) y).symm

end DualLines

end ImplicitAtlas.Full.FA.AugmentedCoherence.ActProd
end
