import ImplicitAtlas.Impl.Full.EQ.FAOpenRestriction.Atlas
noncomputable section
namespace ImplicitAtlas.Full.EQ.OpenCorner
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
open FA

/-- Pull a homeomorphism across embeddings with corresponding images. -/
theorem across {X X' Y Y' : Type} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] [TopologicalSpace Y'] {e : X → X'} {f : Y → Y'}
    (he : Topology.IsEmbedding e) (hf : Topology.IsEmbedding f) (g : X' ≃ₜ Y')
    (hr : ∀ x, g x ∈ Set.range f ↔ x ∈ Set.range e) :
    ∃ h : X ≃ₜ Y, ∀ x, f (h x) = g (e x) := by
  choose u hu using fun x => (hr (e x)).mpr ⟨x,rfl⟩
  have bij : Function.Bijective u := by
    constructor
    · intro x y h
      exact he.injective (g.injective ((hu x).symm.trans ((congrArg f h).trans (hu y))))
    · intro y
      obtain ⟨x,hx⟩ := (hr (g.symm (f y))).mp (by rw [g.apply_symm_apply]; exact ⟨_,rfl⟩)
      exact ⟨x,hf.injective ((hu x).trans ((congrArg g hx).trans (g.apply_symm_apply _)))⟩
  let b := Equiv.ofBijective u bij
  have h1 : f ∘ b = g ∘ e := funext hu
  have h2 : e ∘ b.symm = g.symm ∘ f := by
    funext y
    apply g.injective
    exact (hu (b.symm y)).symm.trans ((congrArg f (b.apply_symm_apply y)).trans
      (g.apply_symm_apply _).symm)
  exact ⟨⟨b,hf.isInducing.continuous_iff.mpr (h1.symm ▸ g.continuous.comp he.continuous),
    he.isInducing.continuous_iff.mpr (h2.symm ▸ g.symm.continuous.comp hf.continuous)⟩,hu⟩

open GA
variable {X X₀ : Type} [TopologicalSpace X] [TopologicalSpace X₀]
  {ι ι₀ : Type} [DecidableEq ι] {L : Labels.{0,0} ι} {L₀ : Labels.{0,0} ι₀}

/-- The part of a chart comparison that also passes to closed strata. -/
structure Branch (P : PreAtlas X₀ L₀) (Q : PreAtlas X L)
    (f : ι₀ ≃ ι) (j : X₀ → X) where
  label : ∀ a, FA.labelAt L (f a) = FA.labelAt L₀ a
  e : ∀ I : Finset ι₀, P.charts.space I → Q.charts.space (I.image f)
  emb : ∀ I, Topology.IsEmbedding (e I)
  act : ∀ (I : Finset ι₀) (g : Gamma L₀ I) (g' : Gamma L (I.image f)),
    (∀ a : ↥I, HEq (g' ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (g a)) →
      ∀ y, e I (P.charts.act I g y) = Q.charts.act (I.image f) g' (e I y)
  coord : ∀ (I : Finset ι₀) (a : ↥I) (y : P.charts.space I),
    HEq (Q.charts.coord (I.image f) ⟨f a.1, Finset.mem_image_of_mem f a.2⟩ (e I y))
      (P.charts.coord I a y)
  foot : ∀ (I J : Finset ι₀), I ⊆ J → ∀ y : P.charts.space I,
    y ∈ P.charts.foot I J ↔ e I y ∈ Q.charts.foot (I.image f) (J.image f)
  reg : ∀ (I : Finset ι₀) (y : P.charts.space I),
    y ∈ P.charts.reg I ↔ e I y ∈ Q.charts.reg (I.image f)
  bd : ∀ (I : Finset ι₀) (y : P.charts.space I),
    y ∈ P.charts.bd I ↔ e I y ∈ Q.charts.bd (I.image f)
  foot_iff : ∀ (I J : Finset ι₀) (y : P.charts.space J) (x : P.charts.space I),
    GA.Foot P.transitions I J y x ↔
      GA.Foot Q.transitions (I.image f) (J.image f) (e J y) (e I x)
  base : ∀ x : X₀, HEq (e ∅ (P.base x)) (Q.base (j x))

namespace Branch
variable {P : PreAtlas X₀ L₀} {Q : PreAtlas X L} {f : ι₀ ≃ ι} {j : X₀ → X}
  (b : Branch P Q f j) {I J : Finset ι₀} {U W : Finset ι}

def atSet (I : Finset ι₀) (U : Finset ι) (hu : I.image f = U) :
    P.charts.space I → Q.charts.space U := fun x => cast (congrArg Q.charts.space hu) (b.e I x)

theorem embAt (hu : I.image f = U) : Topology.IsEmbedding (b.atSet I U hu) := by
  subst U
  exact b.emb I

theorem heqAt (hu : I.image f = U) (x : P.charts.space I) :
    HEq (b.e I x) (b.atSet I U hu x) := (cast_heq _ _).symm

theorem coordAt (hu : I.image f = U) (a : ↥I) (c : ↥U) (hc : f a = c.val) (x) :
    HEq (Q.charts.coord U c (b.atSet I U hu x)) (P.charts.coord I a x) := by
  subst U
  have h : c = ⟨f a, Finset.mem_image_of_mem f a.2⟩ := Subtype.ext hc.symm
  subst c
  exact b.coord I a x

theorem footAt (hu : I.image f = U) (hw : J.image f = W) (h : I ⊆ J) (x) :
    x ∈ P.charts.foot I J ↔ b.atSet I U hu x ∈ Q.charts.foot U W := by
  subst U W
  exact b.foot I J h x

theorem graphAt (hu : I.image f = U) (hw : J.image f = W) (y x) :
    GA.Foot P.transitions I J y x ↔ GA.Foot Q.transitions U W (b.atSet J W hw y) (b.atSet I U hu x) := by
  subst U W
  exact b.foot_iff I J y x

theorem regAt (hu : I.image f = U) (x) :
    x ∈ P.charts.reg I ↔ b.atSet I U hu x ∈ Q.charts.reg U := by
  subst U
  exact b.reg I x

theorem bdAt (hu : I.image f = U) (x) :
    x ∈ P.charts.bd I ↔ b.atSet I U hu x ∈ Q.charts.bd U := by
  subst U
  exact b.bd I x

def Matches (f : ι₀ ≃ ι) (g : Gamma L₀ I) (g' : Gamma L U) :=
  ∀ (a : ↥I) (c : ↥U), f a = c.val → HEq (g' c) (g a)

include b in
theorem push (hu : I.image f = U) (g : Gamma L₀ I) :
    ∃ g' : Gamma L U, Matches f g g' := by
  have aux (c : ↥U) : ∃ a : ↥I, f a = c.val := by
    obtain ⟨a,ha,h⟩ := Finset.mem_image.mp (hu.symm ▸ c.2 : c.val ∈ I.image f)
    exact ⟨⟨a,ha⟩,h⟩
  choose a ha using aux
  have ty (c : ↥U) : L₀.Γ (a c) = L.Γ c :=
    (congrArg IndexLabel.Γ (b.label (a c))).symm.trans (congrArg L.Γ (ha c))
  refine ⟨fun c => cast (ty c) (g (a c)), ?_⟩
  intro x c h
  have eq : x = a c := Subtype.ext (f.injective (h.trans (ha c).symm))
  subst x
  exact cast_heq _ _

theorem actAt (hu : I.image f = U) {g : Gamma L₀ I} {g' : Gamma L U}
    (hg : Matches f g g') (x) :
    b.atSet I U hu (P.charts.act I g x) = Q.charts.act U g' (b.atSet I U hu x) := by
  subst U
  exact b.act I g g' (fun a => hg a _ rfl) x

end Branch
end ImplicitAtlas.Full.EQ.OpenCorner
end
