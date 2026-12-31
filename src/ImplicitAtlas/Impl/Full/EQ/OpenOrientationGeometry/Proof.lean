import ImplicitAtlas.Specs.Full.EQ.OpenOrientationPieces
import ImplicitAtlas.Impl.Full.HA.LocalExcision.Basic
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Orientation.Pinned
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Orientation.PinnedProd
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Orientation.Theta
import ImplicitAtlas.Impl.Full.FA.PosetOfStrata.Codimension
import ImplicitAtlas.Impl.Full.FA.TrivialDecomposition

/-! Pardon, arXiv:1309.2370v6, Definitions 4.1.3, 7.2.4, 7.2.6, (7.2.2)–(7.2.5) and
Theorem 8.7.13, Part I.

The orientation data `c` of the open restriction is given, together with stalk maps `β`
identifying its lines with the ambient ones on every open chart. The boundary, face, product
and action germs of `c` are pulled back from the germs of the ambient orientation along the
open chart embeddings, using the three germ implications of `GermTransfer`. -/

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable section

open scoped TensorProduct

namespace ImplicitAtlas.Impl.Full.EQ.OpenOrientationGeometry.Proof

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.CornerAtlas
  ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.OpenOrientation
open ImplicitAtlas.Full.FA.ResolutionPullback.Orient (pushesTo_forward dimE_image dimE_prod
  obsMatches_transport obsMatchesProd_transport cross_transport' strataAct_top cornerDim_act)

/-! ### Obstruction spaces -/

attribute [local instance] FA.IndexLabel.group FA.IndexLabel.finiteGroup FA.IndexLabel.normed
  FA.IndexLabel.normedSpace FA.IndexLabel.finiteDimensional in
theorem labelHomeo {p q : FA.IndexLabel} (h : p = q) :
    ∃ e : p.E ≃ₜ q.E, e 0 = 0 ∧ ∀ x, HEq (e x) x := by
  subst h
  exact ⟨Homeomorph.refl _, rfl, fun _ => HEq.rfl⟩

/-- A label preserving injection of index sets identifies the obstruction spaces. -/
theorem obsHomeo {ι₀ ι : Type} [DecidableEq ι] (L₀ : GA.Labels.{0, 0} ι₀)
    (L : GA.Labels.{0, 0} ι) (r : ι₀ → ι) (hr : Function.Injective r)
    (hl : ∀ a, FA.labelAt L (r a) = FA.labelAt L₀ a) (I : Finset ι₀) :
    ∃ p : GA.E L₀ I ≃ₜ GA.E L (I.image r), p 0 = 0 ∧
      ∀ w (a : ↥I) (ha : r a.1 ∈ I.image r), HEq (p w ⟨r a.1, ha⟩) (w a) := by
  have hq : ∀ a : ↥I, ∃ e : L₀.E a.1 ≃ₜ L.E (r a.1), e 0 = 0 ∧ ∀ x, HEq (e x) x :=
    fun a => labelHomeo (hl a.1).symm
  choose e he0 he using hq
  let idx : ↥I ≃ ↥(I.image r) :=
    Equiv.ofBijective (fun a => ⟨r a.1, Finset.mem_image_of_mem r a.2⟩)
      ⟨fun a b hab => Subtype.ext (hr (congrArg Subtype.val hab)),
        fun b => by
          obtain ⟨a, ha, hab⟩ := Finset.mem_image.1 b.2
          exact ⟨⟨a, ha⟩, Subtype.ext hab⟩⟩
  let p : GA.E L₀ I ≃ₜ GA.E L (I.image r) :=
    (Homeomorph.piCongrRight e).trans
      (Homeomorph.piCongrLeft (Y := fun b : ↥(I.image r) => L.E b.1) idx)
  have hp : ∀ w (a : ↥I), p w (idx a) = e a (w a) := by
    intro w a
    exact Equiv.piCongrLeft_apply_apply (fun b : ↥(I.image r) => L.E b.1) idx
      (fun a => e a (w a)) a
  refine ⟨p, ?_, fun w a ha => ?_⟩
  · funext b
    obtain ⟨a, rfl⟩ := idx.surjective b
    rw [hp]
    exact he0 a
  · have h1 : (⟨r a.1, ha⟩ : ↥(I.image r)) = idx a := rfl
    rw [h1, hp]
    exact he a (w a)

theorem mapsTo_zero {U V : Type} [TopologicalSpace U] [TopologicalSpace V] [Zero U] [Zero V]
    (p : U ≃ₜ V) (hp : p 0 = 0) :
    Set.MapsTo (⟨p, p.continuous⟩ : C(U, V)) {(0 : U)}ᶜ {(0 : V)}ᶜ := by
  intro x hx hx'
  exact hx (p.injective (Eq.trans hx' hp.symm))

/-! ### Slots and strata -/

theorem corner_ext {Z : FA.SemiBase.{0}} {P : FA.Generators.{0, 0} Z}
    {D : FA.FlowCategoryDiagram Z P} {Abar : FA.FlowTriple P → Type} {t : FA.FlowTriple P}
    {s : D.X.Strata t} {a b : cornerIndex D Abar t s} (h₁ : a.1.1 = b.1.1)
    (h₂ : HEq a.2 b.2) : a = b := by
  obtain ⟨⟨x, hx⟩, y⟩ := a
  obtain ⟨⟨x', hx'⟩, y'⟩ := b
  dsimp only at h₁ h₂
  subst h₁
  cases h₂
  rfl

variable {Z : FA.SimpBase.{0}} {P : FA.Generators.{0, 0} Z.toSemiBase}
  {H : Type} [Group H] {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
  {A : FA.EquivariantCornerAtlas E} {C : CircleFlowStructure E A}
  {B : ClosedFlowPartition C} {V : CornerDomains A}
  (L : EquivariantCornerRestriction B V)
  (ω : EquivariantCoherentOrientation E A)
  (c : CoherentOrientationCore L.atlas.toCornerAtlas)
  (β : Stalks L ω c)

theorem restr_slot (t : FA.FlowTriple P) (s s' : L.diagram.X.Strata t) (h : s' ≤ s)
    (h' : L.inclusion.stratum t s' ≤ L.inclusion.stratum t s)
    (a : cornerIndex L.diagram.toFlowCategoryDiagram L.atlas.index t s) :
    restrIdx A.index h' (L.cmp.r t s a) = L.cmp.r t s' (restrIdx L.atlas.index h a) := by
  obtain ⟨h1, h2⟩ := L.cmp.slot t s a
  obtain ⟨h3, h4⟩ := L.cmp.slot t s' (restrIdx L.atlas.index h a)
  apply corner_ext
  · exact h1.trans h3.symm
  · exact h2.trans h4.symm

/-! ### Dimensions and face/product incidences -/

theorem grade_total {W : FA.SemiBase.{0}} {Q : FA.Generators.{0, 0} W} {x y : Q.total}
    (h : x = y) : Q.grade x.1 x.2 = Q.grade y.1 y.2 := by
  subst h
  rfl

theorem vdim_face {W : FA.SemiBase.{0}} {Q : FA.Generators.{0, 0} W} (T : FA.FlowTriple Q)
    (k : Fin (T.n + 1)) (h0 : 0 < k.val) (hn : k.val < T.n) :
    T.vdim = (T.omit k h0 hn).vdim + 1 := by
  have hp := grade_total (T.omit_p_total k h0 hn)
  have hq := grade_total (T.omit_q_total k h0 hn)
  dsimp only at hp hq
  simp only [FA.FlowTriple.vdim, FA.FlowTriple.omit_n]
  rw [hp, hq]
  omega

theorem vdim_prod {W : FA.SemiBase.{0}} {Q : FA.Generators.{0, 0} W} (T : FA.FlowTriple Q)
    (k : Fin (T.n + 1)) (q : Q.gen (W.vertexAt T.σ k))
    (hl : 0 < k.val ∨ Q.action _ T.p < Q.action _ q)
    (hr : k.val < T.n ∨ Q.action _ q < Q.action _ T.q) :
    T.vdim = (T.left k q hl).vdim + (T.right k q hr).vdim + 1 := by
  have h1 := grade_total (T.left_p_total k q hl)
  have h2 := grade_total (T.left_q_total k q hl)
  have h3 := grade_total (T.right_p_total k q hr)
  have h4 := grade_total (T.right_q_total k q hr)
  dsimp only at h1 h2 h3 h4
  simp only [FA.FlowTriple.vdim, FA.FlowTriple.left_n, FA.FlowTriple.right_n]
  rw [h1, h2, h3, h4]
  have := k.isLt
  omega

theorem stratum_top (t : FA.FlowTriple P) (h : L.diagram.X.Supp t) (h' : E.X.Supp t) :
    L.inclusion.stratum t (FA.FModule.Strata.top L.diagram.X t h) =
      FA.FModule.Strata.top E.X t h' := by
  refine Subtype.ext ?_
  rw [L.inclusion.stratum_factors]
  rfl

theorem stratum_face (t : FA.FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val)
    (hn : k.val < t.n) (h : L.diagram.X.Supp (t.omit k h0 hn))
    (h' : E.X.Supp (t.omit k h0 hn)) :
    L.inclusion.stratum t (omittedFace (D := L.diagram.toFlowCategoryDiagram) t k h0 hn h) =
      omittedFace (D := E.toFlowCategoryDiagram) t k h0 hn h' := by
  refine Subtype.ext ?_
  rw [L.inclusion.stratum_factors]
  rfl

theorem stratum_prod (t : FA.FlowTriple P) (k : Fin (t.n + 1))
    (q : P.gen (Z.toSemiBase.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (h₁ : L.diagram.X.Supp (t.left k q hl)) (h₂ : L.diagram.X.Supp (t.right k q hr))
    (h₁' : E.X.Supp (t.left k q hl)) (h₂' : E.X.Supp (t.right k q hr)) :
    L.inclusion.stratum t (productFace (D := L.diagram.toFlowCategoryDiagram) t k q hl hr h₁ h₂) =
      productFace (D := E.toFlowCategoryDiagram) t k q hl hr h₁' h₂' := by
  refine Subtype.ext ?_
  rw [L.inclusion.stratum_factors]
  rfl

theorem image_heq {W : FA.SemiBase.{0}} {Q : FA.Generators.{0, 0} W}
    {D : FA.FlowCategoryDiagram W Q} {Abar : FA.FlowTriple Q → Type}
    {t t' : FA.FlowTriple Q}
    (ht : t = t') {s : D.X.Strata t} {s' : D.X.Strata t'} (hs : HEq s s') {α : Type}
    (I : Finset α) (f : α → cornerIndex D Abar t s) (g : α → cornerIndex D Abar t' s')
    [DecidableEq (cornerIndex D Abar t s)] [DecidableEq (cornerIndex D Abar t' s')]
    (h : ∀ a, HEq (f a) (g a)) : HEq (I.image f) (I.image g) := by
  subst ht
  obtain rfl := eq_of_heq hs
  have : f = g := funext fun a => eq_of_heq (h a)
  subst this
  refine heq_of_eq (Finset.ext fun x => ?_)
  simp only [Finset.mem_image]

theorem corner_heq_parts {W : FA.SemiBase.{0}} {Q : FA.Generators.{0, 0} W}
    {D : FA.FlowCategoryDiagram W Q} {Abar : FA.FlowTriple Q → Type} {t : FA.FlowTriple Q}
    {s s' : D.X.Strata t} (hs : s = s') {a : cornerIndex D Abar t s}
    {b : cornerIndex D Abar t s'} (h : HEq a b) : a.1.1 = b.1.1 ∧ HEq a.2 b.2 := by
  subst hs
  obtain rfl := eq_of_heq h
  exact ⟨rfl, HEq.rfl⟩

theorem corner_heq {W : FA.SemiBase.{0}} {Q : FA.Generators.{0, 0} W}
    {D : FA.FlowCategoryDiagram W Q} {Abar : FA.FlowTriple Q → Type} {t : FA.FlowTriple Q}
    {s s' : D.X.Strata t} (hs : s = s') {a : cornerIndex D Abar t s}
    {b : cornerIndex D Abar t s'} (h₁ : a.1.1 = b.1.1) (h₂ : HEq a.2 b.2) : HEq a b := by
  subst hs
  exact heq_of_eq (corner_ext h₁ h₂)

theorem mem_heq {W : FA.SemiBase.{0}} {Q : FA.Generators.{0, 0} W}
    {D : FA.FlowCategoryDiagram W Q} {Abar : FA.FlowTriple Q → Type} {t : FA.FlowTriple Q}
    {s s' : D.X.Strata t} (hs : s = s') {α : Type} (I : Finset α)
    (f : α → cornerIndex D Abar t s') [DecidableEq (cornerIndex D Abar t s')]
    (K : Finset (cornerIndex D Abar t s)) (hK : HEq K (I.image f))
    (b : cornerIndex D Abar t s) (hb : b ∈ K) : ∃ a ∈ I, HEq b (f a) := by
  subst hs
  rw [eq_of_heq hK] at hb
  obtain ⟨a, ha, hab⟩ := Finset.mem_image.1 hb
  exact ⟨a, ha, heq_of_eq hab.symm⟩

/-! ### Obstruction matching through the chart homeomorphisms -/

theorem obs_square {κ₁ κ₂ ι₁ ι₂ : Type} [DecidableEq κ₂] [DecidableEq ι₂]
    (L₁ : GA.Labels.{0, 0} κ₁) (L₂ : GA.Labels.{0, 0} κ₂) (L₁' : GA.Labels.{0, 0} ι₁)
    (L₂' : GA.Labels.{0, 0} ι₂) (μ : κ₁ → κ₂) (μ' : ι₁ → ι₂) (I : Finset κ₁) (K : Finset ι₁)
    (φ : C(GA.E L₁ I, GA.E L₂ (I.image μ))) (hφ : FA.ObsMatches L₁ L₂ μ I φ)
    (p₁ : GA.E L₁ I ≃ₜ GA.E L₁' K) (p₂ : GA.E L₂ (I.image μ) ≃ₜ GA.E L₂' (K.image μ'))
    (h₁z : p₁ 0 = 0) (h₂z : p₂ 0 = 0)
    (hsl : ∀ b : ↥K, ∃ a : ↥I, (∀ w, HEq (p₁ w b) (w a)) ∧
      ∀ w, HEq (p₂ w ⟨μ' b.1, Finset.mem_image_of_mem μ' b.2⟩)
        (w ⟨μ a.1, Finset.mem_image_of_mem μ a.2⟩))
    (φ' : C(GA.E L₁' K, GA.E L₂' (K.image μ'))) (hφ' : ∀ w, φ' w = p₂ (φ (p₁.symm w))) :
    FA.ObsMatches L₁' L₂' μ' K φ' := by
  refine ⟨?_, ?_, fun e b => ?_⟩
  · intro w w' h
    rw [hφ', hφ'] at h
    exact p₁.symm.injective (hφ.1 (p₂.injective h))
  · have : p₁.symm 0 = 0 := by rw [← h₁z, p₁.symm_apply_apply]
    rw [hφ', this, hφ.2.1, h₂z]
  · obtain ⟨a, h1, h2⟩ := hsl b
    have e1 := h1 (p₁.symm e)
    rw [p₁.apply_symm_apply] at e1
    rw [hφ']
    exact (h2 _).trans ((hφ.2.2 _ a).trans e1.symm)

theorem obs_square_prod {κ₁ κ₂ κ₃ ι₁ ι₂ ι₃ : Type} [DecidableEq κ₁] [DecidableEq κ₂]
    [DecidableEq κ₃] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    (L₁ : GA.Labels.{0, 0} κ₁) (L₂ : GA.Labels.{0, 0} κ₂) (L₃ : GA.Labels.{0, 0} κ₃)
    (L₁' : GA.Labels.{0, 0} ι₁) (L₂' : GA.Labels.{0, 0} ι₂) (L₃' : GA.Labels.{0, 0} ι₃)
    (μ : κ₁ ⊕ κ₂ → κ₃) (μ' : ι₁ ⊕ ι₂ → ι₃) (I : Finset κ₁) (J : Finset κ₂)
    (K : Finset ι₁) (K' : Finset ι₂)
    (φ : C(GA.E L₁ I × GA.E L₂ J, GA.E L₃ ((I.disjSum J).image μ)))
    (hφ : FA.ObsMatchesProd L₁ L₂ L₃ μ I J φ)
    (p₁ : GA.E L₁ I ≃ₜ GA.E L₁' K) (p₂ : GA.E L₂ J ≃ₜ GA.E L₂' K')
    (p₃ : GA.E L₃ ((I.disjSum J).image μ) ≃ₜ GA.E L₃' ((K.disjSum K').image μ'))
    (h₁z : p₁ 0 = 0) (h₂z : p₂ 0 = 0) (h₃z : p₃ 0 = 0)
    (hsl : ∀ b : ↥K, ∃ a : ↥I, (∀ w, HEq (p₁ w b) (w a)) ∧
      ∀ w, HEq (p₃ w ⟨μ' (Sum.inl b.1),
          Finset.mem_image_of_mem μ' (Finset.inl_mem_disjSum.mpr b.2)⟩)
        (w ⟨μ (Sum.inl a.1), Finset.mem_image_of_mem μ (Finset.inl_mem_disjSum.mpr a.2)⟩))
    (hsr : ∀ b : ↥K', ∃ a : ↥J, (∀ w, HEq (p₂ w b) (w a)) ∧
      ∀ w, HEq (p₃ w ⟨μ' (Sum.inr b.1),
          Finset.mem_image_of_mem μ' (Finset.inr_mem_disjSum.mpr b.2)⟩)
        (w ⟨μ (Sum.inr a.1), Finset.mem_image_of_mem μ (Finset.inr_mem_disjSum.mpr a.2)⟩))
    (φ' : C(GA.E L₁' K × GA.E L₂' K', GA.E L₃' ((K.disjSum K').image μ')))
    (hφ' : ∀ w, φ' w = p₃ (φ (p₁.symm w.1, p₂.symm w.2))) :
    FA.ObsMatchesProd L₁' L₂' L₃' μ' K K' φ' := by
  have e1 : p₁.symm 0 = 0 := by rw [← h₁z, p₁.symm_apply_apply]
  have e2 : p₂.symm 0 = 0 := by rw [← h₂z, p₂.symm_apply_apply]
  refine ⟨?_, ?_, fun e b => ?_, fun e b => ?_⟩
  · intro w w' h
    rw [hφ', hφ'] at h
    have h' := hφ.1 (p₃.injective h)
    exact Prod.ext (p₁.symm.injective (congrArg Prod.fst h'))
      (p₂.symm.injective (congrArg Prod.snd h'))
  · rw [hφ']
    show p₃ (φ (p₁.symm 0, p₂.symm 0)) = 0
    rw [e1, e2]
    have h0 : φ (0, 0) = 0 := hφ.2.1
    rw [h0, h₃z]
  · obtain ⟨a, h1, h2⟩ := hsl b
    have h3 := h1 (p₁.symm e.1)
    rw [p₁.apply_symm_apply] at h3
    rw [hφ']
    exact (h2 _).trans ((hφ.2.2.1 _ a).trans h3.symm)
  · obtain ⟨a, h1, h2⟩ := hsr b
    have h3 := h1 (p₂.symm e.2)
    rw [p₂.apply_symm_apply] at h3
    rw [hφ']
    exact (h2 _).trans ((hφ.2.2.2 _ a).trans h3.symm)

/-! ### The corner identifications commute with the open inclusion on indices -/

theorem face_slots {T X : FA.FlowTriple P} (d : FA.FaceDatum T X) (s : L.diagram.X.Strata X)
    (I : Finset (cornerIndex L.diagram.toFlowCategoryDiagram L.atlas.index X s))
    (σ : E.X.Strata X) (hσ : σ = L.inclusion.stratum X s)
    (K : Finset (cornerIndex E.toFlowCategoryDiagram A.index X σ))
    (hK : HEq K (I.image (L.cmp.r X s)))
    (hτ : FA.faceStratum E.X d σ = L.inclusion.stratum T (FA.faceStratum L.diagram.X d s)) :
    HEq (K.image (faceIdx A.index d σ))
      ((I.image (faceIdx L.atlas.index d s)).image
        (L.cmp.r T (FA.faceStratum L.diagram.X d s))) := by
  subst hσ
  obtain rfl := eq_of_heq hK
  rw [Finset.image_image, Finset.image_image]
  refine image_heq rfl (heq_of_eq hτ) I _ _ (fun a => ?_)
  show HEq (faceIdx A.index d (L.inclusion.stratum X s) (L.cmp.r X s a))
    (L.cmp.r T (FA.faceStratum L.diagram.X d s) (faceIdx L.atlas.index d s a))
  obtain ⟨h1, h2⟩ := L.cmp.slot X s a
  obtain ⟨h3, h4⟩ := L.cmp.slot T (FA.faceStratum L.diagram.X d s) (faceIdx L.atlas.index d s a)
  refine corner_heq hτ ?_ ?_
  · exact (congrArg (fun z => FA.CornerSlot.ofFace d z) h1).trans h3.symm
  · exact (cast_heq _ _).trans (h2.trans ((cast_heq _ _).symm.trans h4.symm))

theorem prod_slots {T X Y : FA.FlowTriple P} (d : FA.ProdDatum T X Y)
    (s : L.diagram.X.Strata X) (u : L.diagram.X.Strata Y)
    (I : Finset (cornerIndex L.diagram.toFlowCategoryDiagram L.atlas.index X s))
    (J : Finset (cornerIndex L.diagram.toFlowCategoryDiagram L.atlas.index Y u))
    (σ : E.X.Strata X) (hσ : σ = L.inclusion.stratum X s)
    (τ : E.X.Strata Y) (hτ : τ = L.inclusion.stratum Y u)
    (K : Finset (cornerIndex E.toFlowCategoryDiagram A.index X σ))
    (hK : HEq K (I.image (L.cmp.r X s)))
    (K' : Finset (cornerIndex E.toFlowCategoryDiagram A.index Y τ))
    (hK' : HEq K' (J.image (L.cmp.r Y u)))
    (hρ : FA.prodStratum E.X d σ τ = L.inclusion.stratum T (FA.prodStratum L.diagram.X d s u)) :
    HEq ((K.disjSum K').image (prodIdx A.index d σ τ))
      (((I.disjSum J).image (prodIdx L.atlas.index d s u)).image
        (L.cmp.r T (FA.prodStratum L.diagram.X d s u))) := by
  subst hσ
  subst hτ
  obtain rfl := eq_of_heq hK
  obtain rfl := eq_of_heq hK'
  have hd : (I.image (L.cmp.r X s)).disjSum (J.image (L.cmp.r Y u)) =
      (I.disjSum J).image (Sum.map (L.cmp.r X s) (L.cmp.r Y u)) := by
    ext (a | b)
    · rw [Finset.inl_mem_disjSum, Finset.mem_image, Finset.mem_image]
      constructor
      · rintro ⟨i, hi, h⟩
        exact ⟨Sum.inl i, Finset.inl_mem_disjSum.mpr hi, congrArg Sum.inl h⟩
      · rintro ⟨y, hy, h⟩
        rcases y with i | j
        · exact ⟨i, Finset.inl_mem_disjSum.mp hy, Sum.inl.inj h⟩
        · simp [Sum.map] at h
    · rw [Finset.inr_mem_disjSum, Finset.mem_image, Finset.mem_image]
      constructor
      · rintro ⟨j, hj, h⟩
        exact ⟨Sum.inr j, Finset.inr_mem_disjSum.mpr hj, congrArg Sum.inr h⟩
      · rintro ⟨y, hy, h⟩
        rcases y with i | j
        · simp [Sum.map] at h
        · exact ⟨j, Finset.inr_mem_disjSum.mp hy, Sum.inr.inj h⟩
  rw [hd, Finset.image_image, Finset.image_image]
  refine image_heq rfl (heq_of_eq hρ) (I.disjSum J) _ _ (fun a => ?_)
  rcases a with a | b
  · show HEq (prodIdx A.index d (L.inclusion.stratum X s) (L.inclusion.stratum Y u)
        (Sum.inl (L.cmp.r X s a)))
      (L.cmp.r T (FA.prodStratum L.diagram.X d s u) (prodIdx L.atlas.index d s u (Sum.inl a)))
    obtain ⟨h1, h2⟩ := L.cmp.slot X s a
    obtain ⟨h3, h4⟩ := L.cmp.slot T (FA.prodStratum L.diagram.X d s u)
      (prodIdx L.atlas.index d s u (Sum.inl a))
    refine corner_heq hρ ?_ ?_
    · exact (congrArg (fun z => FA.CornerSlot.ofLeft d z) h1).trans h3.symm
    · exact (cast_heq _ _).trans (h2.trans ((cast_heq _ _).symm.trans h4.symm))
  · show HEq (prodIdx A.index d (L.inclusion.stratum X s) (L.inclusion.stratum Y u)
        (Sum.inr (L.cmp.r Y u b)))
      (L.cmp.r T (FA.prodStratum L.diagram.X d s u) (prodIdx L.atlas.index d s u (Sum.inr b)))
    obtain ⟨h1, h2⟩ := L.cmp.slot Y u b
    obtain ⟨h3, h4⟩ := L.cmp.slot T (FA.prodStratum L.diagram.X d s u)
      (prodIdx L.atlas.index d s u (Sum.inr b))
    refine corner_heq hρ ?_ ?_
    · exact (congrArg (fun z => FA.CornerSlot.ofRight d z) h1).trans h3.symm
    · exact (cast_heq _ _).trans (h2.trans ((cast_heq _ _).symm.trans h4.symm))

theorem face_congr {W : FA.SemiBase.{0}} {Q : FA.Generators.{0, 0} W}
    {D : FA.FlowCategoryDiagram W Q} {A' : FA.CornerAtlas D}
    (idn : FA.CornerIdentification A') {T X : FA.FlowTriple Q} (d : FA.FaceDatum T X)
    {σ σ' : D.X.Strata X} (hσ : σ = σ') {K : Finset (cornerIndex D A'.index X σ)}
    {K' : Finset (cornerIndex D A'.index X σ')} (hK : HEq K K')
    (z : (A'.atlas X σ).atlas.charts.space K) (z' : (A'.atlas X σ').atlas.charts.space K')
    (hz : HEq z z') : HEq (idn.face d σ K z) (idn.face d σ' K' z') := by
  subst hσ
  obtain rfl := eq_of_heq hK
  obtain rfl := eq_of_heq hz
  rfl

theorem prod_congr {W : FA.SemiBase.{0}} {Q : FA.Generators.{0, 0} W}
    {D : FA.FlowCategoryDiagram W Q} {A' : FA.CornerAtlas D}
    (idn : FA.CornerIdentification A') {T X Y : FA.FlowTriple Q} (d : FA.ProdDatum T X Y)
    {σ σ' : D.X.Strata X} (hσ : σ = σ') {τ τ' : D.X.Strata Y} (hτ : τ = τ')
    {K : Finset (cornerIndex D A'.index X σ)} {K' : Finset (cornerIndex D A'.index X σ')}
    (hK : HEq K K')
    {J : Finset (cornerIndex D A'.index Y τ)} {J' : Finset (cornerIndex D A'.index Y τ')}
    (hJ : HEq J J')
    (z : (A'.atlas X σ).atlas.charts.space K) (z' : (A'.atlas X σ').atlas.charts.space K')
    (hz : HEq z z')
    (u : (A'.atlas Y τ).atlas.charts.space J) (u' : (A'.atlas Y τ').atlas.charts.space J')
    (hu : HEq u u') :
    HEq (idn.prod d σ τ K J (z, u)) (idn.prod d σ' τ' K' J' (z', u')) := by
  subst hσ
  subst hτ
  obtain rfl := eq_of_heq hK
  obtain rfl := eq_of_heq hJ
  obtain rfl := eq_of_heq hz
  obtain rfl := eq_of_heq hu
  rfl

/-! ### One open chart of the restriction, inside the ambient chart -/

theorem chart (hV : Valid L ω (coreLayers L ω c β)) (t : FA.FlowTriple P)
    (s : L.diagram.X.Strata t)
    (I : Finset (cornerIndex L.diagram.toFlowCategoryDiagram L.atlas.index t s))
    (σ : E.X.Strata t) (hσ : σ = L.inclusion.stratum t s)
    (K : Finset (cornerIndex E.toFlowCategoryDiagram A.index t σ))
    (hK : HEq K (I.image (L.cmp.r t s))) :
    ∃ (pair : ChartPair (L.atlas.atlas t s).atlas I (A.atlas t σ).atlas K)
      (p : GA.E (L.atlas.atlas t s).atlas.lab I ≃ₜ GA.E (A.atlas t σ).atlas.lab K)
      (ψ : GA.ObsLine (L.atlas.atlas t s).atlas.lab I ℤ ≃ₗ[ℤ]
        GA.ObsLine (A.atlas t σ).atlas.lab K ℤ),
      pair.Open ∧ (∀ y, HEq (pair.e y).val ((L.cmp.geo t s).e I y.val)) ∧ p 0 = 0 ∧
      GA.dimE (A.atlas t σ).atlas.lab K = GA.dimE (L.atlas.atlas t s).atlas.lab I ∧
      (∀ w (a : ↥I) (b : cornerIndex E.toFlowCategoryDiagram A.index t σ) (hb : b ∈ K),
        HEq b (L.cmp.r t s a.1) → HEq (p w ⟨b, hb⟩) (w a)) ∧
      (∀ w, FA.PushesTo (⟨p, p.continuous⟩ : C(GA.E (L.atlas.atlas t s).atlas.lab I,
          GA.E (A.atlas t σ).atlas.lab K)) 0 0
        (n := GA.dimE (L.atlas.atlas t s).atlas.lab I)
        (m := GA.dimE (A.atlas t σ).atlas.lab K) w (ψ w)) ∧
      ∀ (x : FA.CornerSpace L.diagram.toFlowCategoryDiagram t s)
        (y : (L.atlas.atlas t s).atlas.Regular I)
        (foot : GA.Foot (L.atlas.atlas t s).atlas.transitions ∅ I y.val
          ((L.atlas.atlas t s).atlas.base x))
        (x' : FA.CornerSpace E.toFlowCategoryDiagram t σ)
        (_ : x'.val = (L.inclusion.incl t x.val).val)
        (z : (A.atlas t σ).atlas.Regular K) (_ : pair.e y = z),
        ∃ q : GA.Foot (A.atlas t σ).atlas.transitions ∅ K z.val ((A.atlas t σ).atlas.base x'),
          ∀ (v : (c.O t s).fiber x) (v' : (ω.O t σ).fiber x') (_ : HEq v' (β t s x v))
            (w : GA.ObsLine (L.atlas.atlas t s).atlas.lab I ℤ),
            pair.At y z (c.isOrientation t s I x y foot v w)
              (ω.isOrientation t σ K x' z q v' (ψ w)) := by
  subst hσ
  have hK' : K = I.image (L.cmp.r t s) := eq_of_heq hK
  subst hK'
  obtain ⟨e, b, φ, ψ, he, hb, heo, hbo, hφ, hpush, hval⟩ := (hV t s).2.2.2 I
  have hreg : GA.regDim (L.atlas.atlas t s).atlas I =
      GA.regDim (A.atlas t (L.inclusion.stratum t s)).atlas (I.image (L.cmp.r t s)) := by
    obtain ⟨hd, -⟩ := L.cmp.strat t s
    have h1 := dimE_image (L.atlas.atlas t s).atlas.lab
      (A.atlas t (L.inclusion.stratum t s)).atlas.lab (L.cmp.r t s) (L.cmp.r t s).injective
      (L.cmp.geo t s).label I
    unfold GA.regDim
    omega
  obtain ⟨p, hp0, hp⟩ := obsHomeo (L.atlas.atlas t s).atlas.lab
    (A.atlas t (L.inclusion.stratum t s)).atlas.lab (L.cmp.r t s) (L.cmp.r t s).injective
    (L.cmp.geo t s).label I
  have hφp : φ = ⟨p, p.continuous⟩ := by
    refine ContinuousMap.ext fun w => funext fun b' => ?_
    obtain ⟨a, ha, hab⟩ := Finset.mem_image.1 b'.2
    have h1 : b' = ⟨L.cmp.r t s a, Finset.mem_image_of_mem _ ha⟩ := Subtype.ext hab.symm
    subst h1
    exact eq_of_heq ((hφ.2.2 w ⟨a, ha⟩).trans (hp w ⟨a, ha⟩ _).symm)
  subst hφp
  refine ⟨⟨e, b⟩, p, ψ, ⟨heo, hbo, hb, fun y => ?_, hreg⟩, fun y => heq_of_eq (he y), hp0,
    dimE_image (L.atlas.atlas t s).atlas.lab (A.atlas t (L.inclusion.stratum t s)).atlas.lab
      (L.cmp.r t s) (L.cmp.r t s).injective (L.cmp.geo t s).label I,
    fun w a b' hb' hab => ?_, hpush, ?_⟩
  · have h1 := (L.cmp.geo t s).bd I y.val
    rw [← he y] at h1
    exact h1
  · obtain rfl := eq_of_heq hab
    exact hp w a hb'
  · intro x y foot x' hx' z hz
    have hxx : x' = L.inclusion.cornerJ t s x := Subtype.ext hx'
    subst hxx
    subst hz
    obtain ⟨q, hq⟩ := hval x y foot
    refine ⟨q, fun v v' hv w => ?_⟩
    obtain rfl := eq_of_heq hv
    exact ⟨rfl, (hq v w).1, (hq v w).2⟩

/-! ### Boundary incidences -/

theorem boundary (hV : Valid L ω (coreLayers L ω c β)) (hBd : BoundaryTransfer)
    (hBV : BoundaryValues L ω c β)
    (hpin : ω.toCoherentOrientationCore.Pinned A.identification) :
    ∀ (t : FlowTriple P) (s s' : L.diagram.X.Strata t) (h : FaceIncidence (D := L.diagram.toFlowCategoryDiagram) t s' s)
    (x : L.diagram.X.obj t) (hx : (L.diagram.stratification t).level x ≤ s')
    (I : Finset (cornerIndex L.diagram.toFlowCategoryDiagram L.atlas.index t s))
    (y : (L.atlas.atlas t s').atlas.Regular (I.image (restrIdx L.atlas.index h.1)))
    (foot : GA.Foot (L.atlas.atlas t s').atlas.transitions ∅ (I.image (restrIdx L.atlas.index h.1)) y.val
      ((L.atlas.atlas t s').atlas.base ⟨x, hx⟩))
    (j : C((L.atlas.atlas t s').atlas.Regular (I.image (restrIdx L.atlas.index h.1)),
      GA.BoundaryRegular (L.atlas.atlas t s).atlas I))
    (_ : Function.Injective j)
    (_ : ∀ y', (j y').val.val = ((L.atlas.identification.restr t s' s h.1 I).symm y'.val).val)
    (foot₂ : GA.Foot (L.atlas.atlas t s).atlas.transitions ∅ I (j y).val.val
      ((L.atlas.atlas t s).atlas.base ⟨x, hx.trans h.1⟩))
    (φ : C(GA.E (L.atlas.atlas t s).atlas.lab I,
      GA.E (L.atlas.atlas t s').atlas.lab (I.image (restrIdx L.atlas.index h.1))))
    (_ : ObsMatches (L.atlas.atlas t s).atlas.lab (L.atlas.atlas t s').atlas.lab (restrIdx L.atlas.index h.1) I φ)
    (v : ↥((c.O t s).fiber ⟨x, hx.trans h.1⟩))
    (w : ↥(GA.ObsLine (L.atlas.atlas t s).atlas.lab I ℤ))
    (w' : ↥(GA.ObsLine (L.atlas.atlas t s').atlas.lab (I.image (restrIdx L.atlas.index h.1)) ℤ)),
    PushesTo φ 0 0 (n := GA.dimE (L.atlas.atlas t s).atlas.lab I)
        (m := GA.dimE (L.atlas.atlas t s').atlas.lab (I.image (restrIdx L.atlas.index h.1))) w w' →
    GermBoundary j y
      (c.isOrientation t s' _ ⟨x, hx⟩ y foot (c.boundaryIso t s s' h x hx v) w')
      (c.isOrientation t s I ⟨x, hx.trans h.1⟩ (j y).val foot₂ v w) := by
  intro t s s' h x hx I y foot j hj hjval foot₂ φ hφ v w w' hww'
  obtain ⟨h', hbv⟩ := hBV t s s' h
  let K : Finset (cornerIndex E.toFlowCategoryDiagram A.index t (L.inclusion.stratum t s)) :=
    I.image (L.cmp.r t s)
  let K' := K.image (restrIdx A.index h'.1)
  let J := I.image (restrIdx L.atlas.index h.1)
  have hK' : K' = J.image (L.cmp.r t s') := by
    simp only [K', K, J, Finset.image_image]
    exact Finset.image_congr (fun a _ => restr_slot L t s s' h.1 h'.1 a)
  obtain ⟨P₂, p₂, ψ₂, hO₂, hv₂, hz₂, -, hl₂, hP₂, hA₂⟩ :=
    chart L ω c β hV t s I _ rfl K HEq.rfl
  obtain ⟨P₁, p₁, ψ₁, hO₁, hv₁, hz₁, -, hl₁, hP₁, hA₁⟩ :=
    chart L ω c β hV t s' J _ rfl K' (heq_of_eq hK')
  have hr := A.identification.restr_isRestriction t (L.inclusion.stratum t s')
    (L.inclusion.stratum t s) h'.1
  have hreg : ∀ z : (A.atlas t (L.inclusion.stratum t s')).atlas.Regular K',
      ((A.identification.restr t _ _ h'.1 K).symm z.val).val ∈
        (A.atlas t (L.inclusion.stratum t s)).atlas.charts.reg K := by
    intro z
    refine (hr.2.2.2.2.2.1 K ((A.identification.restr t _ _ h'.1 K).symm z.val)).mpr ?_
    exact Set.mem_of_eq_of_mem
      ((A.identification.restr t _ _ h'.1 K).apply_symm_apply z.val) z.2
  have hlt : L.inclusion.stratum t s' < L.inclusion.stratum t s :=
    lt_of_le_of_ne h'.1 (fun e => by
      have h1 := h'.2.2
      rw [e] at h1
      omega)
  have hbd : ∀ z : (A.atlas t (L.inclusion.stratum t s')).atlas.Regular K',
      ((A.identification.restr t _ _ h'.1 K).symm z.val).val ∈
        (A.atlas t (L.inclusion.stratum t s)).atlas.charts.bd K := by
    intro z
    rw [← (A.atlas t (L.inclusion.stratum t s)).chart_bd K]
    show (A.atlas t (L.inclusion.stratum t s)).chartLevel K _ ∈
      (A.atlas t (L.inclusion.stratum t s)).baseStrata.boundary
    rw [A.baseStrata_eq t (L.inclusion.stratum t s)]
    exact lt_of_le_of_lt
      (show ((A.atlas t (L.inclusion.stratum t s)).chartLevel K
          ((A.identification.restr t _ _ h'.1 K).symm z.val).val).val ≤
            L.inclusion.stratum t s' from
        ((A.identification.restr t _ _ h'.1 K).symm z.val).2) hlt
  let jE : C((A.atlas t (L.inclusion.stratum t s')).atlas.Regular K',
      GA.BoundaryRegular (A.atlas t (L.inclusion.stratum t s)).atlas K) :=
    ⟨fun z => ⟨⟨((A.identification.restr t _ _ h'.1 K).symm z.val).val, hreg z⟩, hbd z⟩,
      Continuous.subtype_mk (Continuous.subtype_mk (continuous_subtype_val.comp
        ((A.identification.restr t _ _ h'.1 K).symm.continuous.comp continuous_subtype_val)) _) _⟩
  have jEinj : Function.Injective jE := by
    intro z z' hz
    have h1 := congrArg (fun w : GA.BoundaryRegular
      (A.atlas t (L.inclusion.stratum t s)).atlas K => w.val.val) hz
    have h2 : (A.identification.restr t _ _ h'.1 K).symm z.val =
        (A.identification.restr t _ _ h'.1 K).symm z'.val := Subtype.ext h1
    exact Subtype.ext ((A.identification.restr t _ _ h'.1 K).symm.injective h2)
  have hcomm : ∀ y', (jE (P₁.e y')).val = P₂.e (j y').val := by
    intro y'
    apply Subtype.ext
    let u := (L.atlas.identification.restr t s' s h.1 I).symm y'.val
    obtain ⟨hz, he⟩ := L.cmp.restr t s' s h.1 I u.val u.property
    have hu : L.atlas.identification.restr t s' s h.1 I ⟨u.val, u.property⟩ = y'.val :=
      (L.atlas.identification.restr t s' s h.1 I).apply_symm_apply y'.val
    rw [hu] at he
    have h1 : (P₁.e y').val = A.identification.restr t _ _ h'.1 K
        ⟨(L.cmp.geo t s).e I u.val, hz⟩ :=
      eq_of_heq ((hv₁ y').trans he)
    have h2 : (A.identification.restr t _ _ h'.1 K).symm (P₁.e y').val =
        ⟨(L.cmp.geo t s).e I u.val, hz⟩ := by
      rw [h1, Homeomorph.symm_apply_apply]
    have h3 : (P₂.e (j y').val).val = (L.cmp.geo t s).e I (j y').val.val := eq_of_heq (hv₂ _)
    have h4 : (j y').val.val = u.val := hjval y'
    show ((A.identification.restr t _ _ h'.1 K).symm (P₁.e y').val).val = (P₂.e (j y').val).val
    rw [h2, h3, h4]
  obtain ⟨q₁, hq₁⟩ := hA₁ ⟨x, hx⟩ y foot (L.inclusion.cornerJ t s' ⟨x, hx⟩) rfl (P₁.e y) rfl
  obtain ⟨q₂, hq₂⟩ := hA₂ ⟨x, hx.trans h.1⟩ (j y).val foot₂
    ⟨(L.inclusion.incl t x).val, le_trans (L.inclusion.cornerJ t s' ⟨x, hx⟩).property h'.1⟩ rfl
    (jE (P₁.e y)).val (hcomm y).symm
  let φE : C(GA.E (A.atlas t (L.inclusion.stratum t s)).atlas.lab K,
      GA.E (A.atlas t (L.inclusion.stratum t s')).atlas.lab K') :=
    ⟨fun z => p₁ (φ (p₂.symm z)), p₁.continuous.comp (φ.continuous.comp p₂.symm.continuous)⟩
  have hr0 := L.atlas.identification.restr_isRestriction t s' s h.1
  have hdim : GA.dimE (L.atlas.atlas t s').atlas.lab J =
      GA.dimE (L.atlas.atlas t s).atlas.lab I :=
    dimE_image (L.atlas.atlas t s).atlas.lab (L.atlas.atlas t s').atlas.lab
      (restrIdx L.atlas.index h.1) hr0.1 hr0.2.1 I
  have hφE : FA.ObsMatches (A.atlas t (L.inclusion.stratum t s)).atlas.lab
      (A.atlas t (L.inclusion.stratum t s')).atlas.lab (restrIdx A.index h'.1) K φE :=
    obsMatches_transport (L.atlas.atlas t s).atlas.lab
      (A.atlas t (L.inclusion.stratum t s)).atlas.lab (L.atlas.atlas t s').atlas.lab
      (A.atlas t (L.inclusion.stratum t s')).atlas.lab (L.cmp.r t s) (L.cmp.r t s')
      (restrIdx L.atlas.index h.1) (restrIdx A.index h'.1)
      (restr_slot L t s s' h.1 h'.1) I φ hφ p₂ p₁
      (fun z a => hl₂ z a _ _ HEq.rfl) (fun z b hb => hl₁ z b _ hb HEq.rfl) hz₂ hz₁ φE
      (fun _ => rfl)
  have hPush : FA.PushesTo φE 0 0 (n := GA.dimE (A.atlas t (L.inclusion.stratum t s)).atlas.lab K)
      (m := GA.dimE (A.atlas t (L.inclusion.stratum t s')).atlas.lab K') (ψ₂ w) (ψ₁ w') :=
    pushesTo_forward p₂ p₁ φ φE
      (fun u => by
        show p₁ (φ (p₂.symm (p₂ u))) = p₁ (φ u)
        rw [Homeomorph.symm_apply_apply])
      0 0 0 0 hz₂ hz₁ hφ.2.1
      (dimE_image (L.atlas.atlas t s).atlas.lab (A.atlas t (L.inclusion.stratum t s)).atlas.lab
        (L.cmp.r t s) (L.cmp.r t s).injective (L.cmp.geo t s).label I)
      ((congrArg (GA.dimE (A.atlas t (L.inclusion.stratum t s')).atlas.lab) hK').trans
        (dimE_image (L.atlas.atlas t s').atlas.lab
          (A.atlas t (L.inclusion.stratum t s')).atlas.lab (L.cmp.r t s')
          (L.cmp.r t s').injective (L.cmp.geo t s').label J))
      hdim.symm w w' (ψ₂ w) (ψ₁ w')
      (hP₂ w (mapsTo_zero p₂ hz₂)).symm (hP₁ w' (mapsTo_zero p₁ hz₁)).symm hww'
  have germE := hpin.boundary_value t (L.inclusion.stratum t s) (L.inclusion.stratum t s') h'
    (L.inclusion.incl t x).val (L.inclusion.cornerJ t s' ⟨x, hx⟩).property K (P₁.e y) q₁ jE jEinj
    (fun _ => rfl) q₂ φE hφE (β t s ⟨x, hx.trans h.1⟩ v) (ψ₂ w) (ψ₁ w') hPush
  refine hBd P₁ P₂ j jE y
    (c.isOrientation t s' J ⟨x, hx⟩ y foot (c.boundaryIso t s s' h x hx v) w')
    (c.isOrientation t s I ⟨x, hx.trans h.1⟩ (j y).val foot₂ v w)
    _ _ hO₁ hO₂ hj jEinj
    (fun z => Subtype.ext ((hO₂.2.2.1 (j z)).trans (hcomm z).symm)) ?_
    (hq₁ (c.boundaryIso t s s' h x hx v) _ (heq_of_eq (hbv x hx v).symm) w')
    (hq₂ v _ HEq.rfl w) germE
  have h1 : cornerDim L.diagram.toFlowCategoryDiagram t s' =
      cornerDim L.diagram.toFlowCategoryDiagram t s - 1 := by
    have h2 := h.2.2
    unfold cornerDim
    omega
  have h3 := ((L.atlas.atlas t s).atlas.regular_dimension I (j y).val.val
    (j y).val.property).2 (j y).property
  unfold GA.regDim
  omega

/-! ### Omitted vertices -/

theorem face (hV : Valid L ω (coreLayers L ω c β)) (hPu : PushTransfer)
    (hFV : FaceValues L ω c β)
    (hpin : ω.toCoherentOrientationCore.Pinned A.identification) :
    ∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
    (h' : L.diagram.X.Supp (t.omit k h0 hn))
    (x : CornerSpace L.diagram.toFlowCategoryDiagram (t.omit k h0 hn) (FModule.Strata.top L.diagram.X _ h'))
    (I : Finset (cornerIndex L.diagram.toFlowCategoryDiagram L.atlas.index (t.omit k h0 hn) (FModule.Strata.top L.diagram.X _ h')))
    (y : (L.atlas.atlas (t.omit k h0 hn) (FModule.Strata.top L.diagram.X _ h')).atlas.Regular I)
    (foot : GA.Foot (L.atlas.atlas (t.omit k h0 hn) (FModule.Strata.top L.diagram.X _ h')).atlas.transitions ∅ I
      y.val ((L.atlas.atlas (t.omit k h0 hn) (FModule.Strata.top L.diagram.X _ h')).atlas.base x))
    (f : C((L.atlas.atlas (t.omit k h0 hn) (FModule.Strata.top L.diagram.X _ h')).atlas.Regular I,
      (L.atlas.atlas t (omittedFace t k h0 hn h')).atlas.Regular
        (I.image (faceIdx L.atlas.index ⟨k, h0, hn, rfl⟩ (FModule.Strata.top L.diagram.X _ h')))))
    (_ : Function.Injective f)
    (_ : ∀ y', (f y').val = L.atlas.identification.face ⟨k, h0, hn, rfl⟩ (FModule.Strata.top L.diagram.X _ h') I y'.val)
    (foot₂ : GA.Foot (L.atlas.atlas t (omittedFace t k h0 hn h')).atlas.transitions ∅
      (I.image (faceIdx L.atlas.index ⟨k, h0, hn, rfl⟩ (FModule.Strata.top L.diagram.X _ h'))) (f y).val
      ((L.atlas.atlas t (omittedFace t k h0 hn h')).atlas.base
        ⟨facePoint t k h0 hn x.val, omittedFace_point_le t k h0 hn h' x⟩))
    (φ : C(GA.E (L.atlas.atlas (t.omit k h0 hn) (FModule.Strata.top L.diagram.X _ h')).atlas.lab I,
      GA.E (L.atlas.atlas t (omittedFace t k h0 hn h')).atlas.lab
        (I.image (faceIdx L.atlas.index ⟨k, h0, hn, rfl⟩ (FModule.Strata.top L.diagram.X _ h')))))
    (_ : ObsMatches (L.atlas.atlas (t.omit k h0 hn) (FModule.Strata.top L.diagram.X _ h')).atlas.lab
      (L.atlas.atlas t (omittedFace t k h0 hn h')).atlas.lab
      (faceIdx L.atlas.index ⟨k, h0, hn, rfl⟩ (FModule.Strata.top L.diagram.X _ h')) I φ)
    (v : ↥((c.O (t.omit k h0 hn) (FModule.Strata.top L.diagram.X _ h')).fiber x))
    (w : ↥(GA.ObsLine (L.atlas.atlas (t.omit k h0 hn) (FModule.Strata.top L.diagram.X _ h')).atlas.lab I ℤ))
    (w' : ↥(GA.ObsLine (L.atlas.atlas t (omittedFace t k h0 hn h')).atlas.lab
      (I.image (faceIdx L.atlas.index ⟨k, h0, hn, rfl⟩ (FModule.Strata.top L.diagram.X _ h'))) ℤ)),
    PushesTo φ 0 0 (n := GA.dimE (L.atlas.atlas (t.omit k h0 hn) (FModule.Strata.top L.diagram.X _ h')).atlas.lab I)
        (m := GA.dimE (L.atlas.atlas t (omittedFace t k h0 hn h')).atlas.lab
          (I.image (faceIdx L.atlas.index ⟨k, h0, hn, rfl⟩ (FModule.Strata.top L.diagram.X _ h')))) w w' →
    GermPush f y
      (c.isOrientation (t.omit k h0 hn) _ I x y foot v w)
      (c.isOrientation t (omittedFace t k h0 hn h') _
        ⟨facePoint t k h0 hn x.val, omittedFace_point_le t k h0 hn h' x⟩ (f y) foot₂
        (c.faceIso t k h0 hn h' x v) w') := by
  intro t k h0 hn h' x I y foot f hf hfval foot₂ φ hφ v w w' hww'
  obtain ⟨h'', hfv⟩ := hFV t k h0 hn h'
  obtain ⟨x', v', hx', hvv, hface⟩ := hfv x v
  let d : FA.FaceDatum t (t.omit k h0 hn) := ⟨k, h0, hn, rfl⟩
  have hsX : FA.FModule.Strata.top E.X (t.omit k h0 hn) h'' =
      L.inclusion.stratum (t.omit k h0 hn) (FA.FModule.Strata.top L.diagram.X _ h') :=
    (stratum_top L _ h' h'').symm
  have hτ : omittedFace (D := E.toFlowCategoryDiagram) t k h0 hn h'' =
      L.inclusion.stratum t (omittedFace (D := L.diagram.toFlowCategoryDiagram) t k h0 hn h') :=
    (stratum_face L t k h0 hn h' h'').symm
  obtain ⟨K, hK⟩ : ∃ K : Finset (cornerIndex E.toFlowCategoryDiagram A.index (t.omit k h0 hn)
      (FA.FModule.Strata.top E.X _ h'')),
      HEq K (I.image (L.cmp.r _ (FA.FModule.Strata.top L.diagram.X _ h'))) := by
    rw [hsX]
    exact ⟨_, HEq.rfl⟩
  have hK' := face_slots L d (FA.FModule.Strata.top L.diagram.X _ h') I _ hsX K hK hτ
  obtain ⟨P₁, p₁, ψ₁, hO₁, hv₁, hz₁, hd₁, hl₁, hP₁, hA₁⟩ :=
    chart L ω c β hV (t.omit k h0 hn) (FA.FModule.Strata.top L.diagram.X _ h') I
      (FA.FModule.Strata.top E.X _ h'') hsX K hK
  obtain ⟨P₂, p₂, ψ₂, hO₂, hv₂, hz₂, hd₂, hl₂, hP₂, hA₂⟩ :=
    chart L ω c β hV t (omittedFace (D := L.diagram.toFlowCategoryDiagram) t k h0 hn h')
      (I.image (faceIdx L.atlas.index d (FA.FModule.Strata.top L.diagram.X _ h')))
      (omittedFace (D := E.toFlowCategoryDiagram) t k h0 hn h'') hτ
      (K.image (faceIdx A.index d (FA.FModule.Strata.top E.X _ h''))) hK'
  have hr := A.identification.face_isRestriction d (FA.FModule.Strata.top E.X _ h'')
  let F : C((A.atlas (t.omit k h0 hn) (FA.FModule.Strata.top E.X _ h'')).atlas.Regular K,
      (A.atlas t (omittedFace (D := E.toFlowCategoryDiagram) t k h0 hn h'')).atlas.Regular
        (K.image (faceIdx A.index d (FA.FModule.Strata.top E.X _ h'')))) :=
    ⟨fun z => ⟨A.identification.face d _ K z.val, (hr.2.2.2.2.2.1 K z.val).mp z.2⟩,
      Continuous.subtype_mk ((A.identification.face d _ K).continuous.comp
        continuous_subtype_val) _⟩
  have Finj : Function.Injective F := fun z z' hz =>
    Subtype.ext ((A.identification.face d _ K).injective (congrArg Subtype.val hz))
  have hcomm : ∀ z, P₂.e (f z) = F (P₁.e z) := by
    intro z
    refine Subtype.ext (eq_of_heq ?_)
    refine (hv₂ (f z)).trans ?_
    rw [hfval z]
    refine (L.cmp.face d _ I z.val).trans ?_
    exact face_congr A.identification d hsX.symm hK.symm _ _ (hv₁ z).symm
  have hr0 := L.atlas.identification.face_isRestriction d (FA.FModule.Strata.top L.diagram.X _ h')
  have hdim : GA.dimE (L.atlas.atlas t
        (omittedFace (D := L.diagram.toFlowCategoryDiagram) t k h0 hn h')).atlas.lab
        (I.image (faceIdx L.atlas.index d (FA.FModule.Strata.top L.diagram.X _ h'))) =
      GA.dimE (L.atlas.atlas (t.omit k h0 hn)
        (FA.FModule.Strata.top L.diagram.X _ h')).atlas.lab I :=
    dimE_image (L.atlas.atlas (t.omit k h0 hn) (FA.FModule.Strata.top L.diagram.X _ h')).atlas.lab
      (L.atlas.atlas t (omittedFace (D := L.diagram.toFlowCategoryDiagram) t k h0 hn h')).atlas.lab
      (faceIdx L.atlas.index d (FA.FModule.Strata.top L.diagram.X _ h')) hr0.1 hr0.2.1 I
  have hreg : GA.regDim (L.atlas.atlas (t.omit k h0 hn)
        (FA.FModule.Strata.top L.diagram.X _ h')).atlas I =
      GA.regDim (L.atlas.atlas t
          (omittedFace (D := L.diagram.toFlowCategoryDiagram) t k h0 hn h')).atlas
        (I.image (faceIdx L.atlas.index d (FA.FModule.Strata.top L.diagram.X _ h'))) := by
    have h1 : (omittedFace (D := L.diagram.toFlowCategoryDiagram) t k h0 hn h').codim = 1 := by
      show (FA.FModule.Strata.innerFace L.diagram.X t k h0 hn
        (FA.FModule.Strata.top L.diagram.X _ h')).codim = 1
      rw [FA.FModule.Strata.codim_innerFace]
      show (FA.FlowFactors.top (t.omit k h0 hn)).codim + 1 = 1
      rw [FA.FlowFactors.codim_top]
    have h2 := vdim_face t k h0 hn
    have h3 : (FA.FModule.Strata.top L.diagram.X (t.omit k h0 hn) h').codim = 0 :=
      FA.FlowFactors.codim_top _
    unfold GA.regDim
    rw [hdim]
    congr 1
    unfold cornerDim
    omega
  have hx₂ : facePoint (D := E.toFlowCategoryDiagram) t k h0 hn x'.val =
      (L.inclusion.incl t
        (facePoint (D := L.diagram.toFlowCategoryDiagram) t k h0 hn x.val)).val :=
    (congrArg (fun z => E.X.face t k h0 hn z) hx').trans (L.inclusion.face t k h0 hn x.val).symm
  obtain ⟨q₁, hq₁⟩ := hA₁ x y foot x' hx' (P₁.e y) rfl
  obtain ⟨q₂, hq₂⟩ := hA₂ ⟨facePoint (D := L.diagram.toFlowCategoryDiagram) t k h0 hn x.val,
      omittedFace_point_le (D := L.diagram.toFlowCategoryDiagram) t k h0 hn h' x⟩ (f y) foot₂
    ⟨facePoint (D := E.toFlowCategoryDiagram) t k h0 hn x'.val,
      omittedFace_point_le (D := E.toFlowCategoryDiagram) t k h0 hn h'' x'⟩ hx₂ (F (P₁.e y))
    (hcomm y)
  let φE : C(GA.E (A.atlas (t.omit k h0 hn) (FA.FModule.Strata.top E.X _ h'')).atlas.lab K,
      GA.E (A.atlas t (omittedFace (D := E.toFlowCategoryDiagram) t k h0 hn h'')).atlas.lab
        (K.image (faceIdx A.index d (FA.FModule.Strata.top E.X _ h'')))) :=
    ⟨fun z => p₂ (φ (p₁.symm z)), p₂.continuous.comp (φ.continuous.comp p₁.symm.continuous)⟩
  have hφE : FA.ObsMatches (A.atlas (t.omit k h0 hn) (FA.FModule.Strata.top E.X _ h'')).atlas.lab
      (A.atlas t (omittedFace (D := E.toFlowCategoryDiagram) t k h0 hn h'')).atlas.lab
      (faceIdx A.index d (FA.FModule.Strata.top E.X _ h'')) K φE := by
    refine obs_square
      (L.atlas.atlas (t.omit k h0 hn) (FA.FModule.Strata.top L.diagram.X _ h')).atlas.lab
      (L.atlas.atlas t (omittedFace (D := L.diagram.toFlowCategoryDiagram) t k h0 hn h')).atlas.lab
      _ _ (faceIdx L.atlas.index d (FA.FModule.Strata.top L.diagram.X _ h'))
      (faceIdx A.index d (FA.FModule.Strata.top E.X _ h'')) I K φ hφ p₁ p₂ hz₁ hz₂ ?_ φE
      (fun _ => rfl)
    intro b
    obtain ⟨a, ha, hab⟩ := mem_heq hsX I (L.cmp.r _ (FA.FModule.Strata.top L.diagram.X _ h')) K hK
      b.1 b.2
    refine ⟨⟨a, ha⟩, fun w => hl₁ w ⟨a, ha⟩ b.1 b.2 hab, fun w => hl₂ w
      ⟨faceIdx L.atlas.index d (FA.FModule.Strata.top L.diagram.X _ h') a,
        Finset.mem_image_of_mem _ ha⟩
      (faceIdx A.index d (FA.FModule.Strata.top E.X _ h'') b.1)
      (Finset.mem_image_of_mem _ b.2) ?_⟩
    obtain ⟨g1, g2⟩ := corner_heq_parts hsX hab
    obtain ⟨u1, u2⟩ := L.cmp.slot (t.omit k h0 hn) (FA.FModule.Strata.top L.diagram.X _ h') a
    obtain ⟨u3, u4⟩ := L.cmp.slot t
      (omittedFace (D := L.diagram.toFlowCategoryDiagram) t k h0 hn h')
      (faceIdx L.atlas.index d (FA.FModule.Strata.top L.diagram.X _ h') a)
    refine corner_heq hτ ?_ ?_
    · exact (congrArg (fun z => FA.CornerSlot.ofFace d z) (g1.trans u1)).trans u3.symm
    · exact (cast_heq _ _).trans ((g2.trans u2).trans ((cast_heq _ _).symm.trans u4.symm))
  have hPush : FA.PushesTo φE 0 0
      (n := GA.dimE (A.atlas (t.omit k h0 hn) (FA.FModule.Strata.top E.X _ h'')).atlas.lab K)
      (m := GA.dimE (A.atlas t
          (omittedFace (D := E.toFlowCategoryDiagram) t k h0 hn h'')).atlas.lab
        (K.image (faceIdx A.index d (FA.FModule.Strata.top E.X _ h''))))
      (ψ₁ w) (ψ₂ w') :=
    pushesTo_forward p₁ p₂ φ φE
      (fun u => by
        show p₂ (φ (p₁.symm (p₁ u))) = p₂ (φ u)
        rw [Homeomorph.symm_apply_apply])
      0 0 0 0 hz₁ hz₂ hφ.2.1 hd₁ hd₂ hdim.symm w w' (ψ₁ w) (ψ₂ w')
      (hP₁ w (mapsTo_zero p₁ hz₁)).symm (hP₂ w' (mapsTo_zero p₂ hz₂)).symm hww'
  have germE := hpin.face_value t k h0 hn h'' x' K (P₁.e y) q₁ F Finj (fun _ => rfl) q₂ φE hφE v'
    (ψ₁ w) (ψ₂ w') hPush
  exact hPu P₁ P₂ f F y _ _ _ _ hO₁ hO₂ hf Finj hcomm hreg (hq₁ v v' hvv.symm w)
    (hq₂ (c.faceIso t k h0 hn h' x v) _ hface.symm w') germE

/-! ### Products -/

theorem prod (hV : Valid L ω (coreLayers L ω c β)) (hPr : ProductTransfer)
    (hPV : ProdValues L ω c β)
    (hpin : ω.toCoherentOrientationCore.Pinned A.identification) :
    ∀ (l : HA.RelativeShuffleLeibniz ℤ) (t : FlowTriple P) (k : Fin (t.n + 1))
    (q : P.gen (Z.toSemiBase.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q) (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (h₁ : L.diagram.X.Supp (t.left k q hl)) (h₂ : L.diagram.X.Supp (t.right k q hr))
    (x : CornerSpace L.diagram.toFlowCategoryDiagram (t.left k q hl) (FModule.Strata.top L.diagram.X _ h₁))
    (x' : CornerSpace L.diagram.toFlowCategoryDiagram (t.right k q hr) (FModule.Strata.top L.diagram.X _ h₂))
    (I : Finset (cornerIndex L.diagram.toFlowCategoryDiagram L.atlas.index (t.left k q hl) (FModule.Strata.top L.diagram.X _ h₁)))
    (J : Finset (cornerIndex L.diagram.toFlowCategoryDiagram L.atlas.index (t.right k q hr) (FModule.Strata.top L.diagram.X _ h₂)))
    (y : (L.atlas.atlas (t.left k q hl) (FModule.Strata.top L.diagram.X _ h₁)).atlas.Regular I)
    (y' : (L.atlas.atlas (t.right k q hr) (FModule.Strata.top L.diagram.X _ h₂)).atlas.Regular J)
    (foot : GA.Foot (L.atlas.atlas (t.left k q hl) (FModule.Strata.top L.diagram.X _ h₁)).atlas.transitions ∅ I
      y.val ((L.atlas.atlas (t.left k q hl) (FModule.Strata.top L.diagram.X _ h₁)).atlas.base x))
    (foot' : GA.Foot (L.atlas.atlas (t.right k q hr) (FModule.Strata.top L.diagram.X _ h₂)).atlas.transitions ∅ J
      y'.val ((L.atlas.atlas (t.right k q hr) (FModule.Strata.top L.diagram.X _ h₂)).atlas.base x'))
    (f : C((L.atlas.atlas (t.left k q hl) (FModule.Strata.top L.diagram.X _ h₁)).atlas.Regular I ×
      (L.atlas.atlas (t.right k q hr) (FModule.Strata.top L.diagram.X _ h₂)).atlas.Regular J,
      (L.atlas.atlas t (productFace t k q hl hr h₁ h₂)).atlas.Regular
        ((I.disjSum J).image (prodIdx L.atlas.index ⟨k, q, hl, hr, rfl, rfl⟩
          (FModule.Strata.top L.diagram.X _ h₁) (FModule.Strata.top L.diagram.X _ h₂)))))
    (_ : Function.Injective f)
    (_ : ∀ p, (f p).val = L.atlas.identification.prod ⟨k, q, hl, hr, rfl, rfl⟩ (FModule.Strata.top L.diagram.X _ h₁)
      (FModule.Strata.top L.diagram.X _ h₂) I J (p.1.val, p.2.val))
    (foot₃ : GA.Foot (L.atlas.atlas t (productFace t k q hl hr h₁ h₂)).atlas.transitions ∅
      ((I.disjSum J).image (prodIdx L.atlas.index ⟨k, q, hl, hr, rfl, rfl⟩
        (FModule.Strata.top L.diagram.X _ h₁) (FModule.Strata.top L.diagram.X _ h₂))) (f (y, y')).val
      ((L.atlas.atlas t (productFace t k q hl hr h₁ h₂)).atlas.base
        ⟨prodPoint t k q hl hr x.val x'.val, productFace_point_le t k q hl hr h₁ h₂ x x'⟩))
    (φ : C(GA.E (L.atlas.atlas (t.left k q hl) (FModule.Strata.top L.diagram.X _ h₁)).atlas.lab I ×
        GA.E (L.atlas.atlas (t.right k q hr) (FModule.Strata.top L.diagram.X _ h₂)).atlas.lab J,
      GA.E (L.atlas.atlas t (productFace t k q hl hr h₁ h₂)).atlas.lab
        ((I.disjSum J).image (prodIdx L.atlas.index ⟨k, q, hl, hr, rfl, rfl⟩
          (FModule.Strata.top L.diagram.X _ h₁) (FModule.Strata.top L.diagram.X _ h₂)))))
    (_ : ObsMatchesProd (L.atlas.atlas (t.left k q hl) (FModule.Strata.top L.diagram.X _ h₁)).atlas.lab
      (L.atlas.atlas (t.right k q hr) (FModule.Strata.top L.diagram.X _ h₂)).atlas.lab
      (L.atlas.atlas t (productFace t k q hl hr h₁ h₂)).atlas.lab
      (prodIdx L.atlas.index ⟨k, q, hl, hr, rfl, rfl⟩
        (FModule.Strata.top L.diagram.X _ h₁) (FModule.Strata.top L.diagram.X _ h₂)) I J φ)
    (v : ↥((c.O (t.left k q hl) (FModule.Strata.top L.diagram.X _ h₁)).fiber x))
    (v' : ↥((c.O (t.right k q hr) (FModule.Strata.top L.diagram.X _ h₂)).fiber x'))
    (w : ↥(GA.ObsLine (L.atlas.atlas (t.left k q hl) (FModule.Strata.top L.diagram.X _ h₁)).atlas.lab I ℤ))
    (w' : ↥(GA.ObsLine (L.atlas.atlas (t.right k q hr) (FModule.Strata.top L.diagram.X _ h₂)).atlas.lab J ℤ))
    (W : ↥(GA.ObsLine (L.atlas.atlas t (productFace t k q hl hr h₁ h₂)).atlas.lab
      ((I.disjSum J).image (prodIdx L.atlas.index ⟨k, q, hl, hr, rfl, rfl⟩
        (FModule.Strata.top L.diagram.X _ h₁) (FModule.Strata.top L.diagram.X _ h₂))) ℤ)),
    PushesTo φ (0, 0) 0
        (HA.pointCrossBilinear ℤ l (0 : GA.E (L.atlas.atlas (t.left k q hl) (FModule.Strata.top L.diagram.X _ h₁)).atlas.lab I)
          (0 : GA.E (L.atlas.atlas (t.right k q hr) (FModule.Strata.top L.diagram.X _ h₂)).atlas.lab J)
          (GA.dimE _ I) (GA.dimE _ J) w w')
        (m := GA.dimE (L.atlas.atlas t (productFace t k q hl hr h₁ h₂)).atlas.lab
          ((I.disjSum J).image (prodIdx L.atlas.index ⟨k, q, hl, hr, rfl, rfl⟩
            (FModule.Strata.top L.diagram.X _ h₁) (FModule.Strata.top L.diagram.X _ h₂)))) W →
    GermProd l f y y'
      (paritySign ((GA.dimE (L.atlas.atlas (t.left k q hl) (FModule.Strata.top L.diagram.X _ h₁)).atlas.lab I : ℤ) *
        cornerDim L.diagram.toFlowCategoryDiagram (t.right k q hr) (FModule.Strata.top L.diagram.X _ h₂)))
      (c.isOrientation (t.left k q hl) _ I x y foot v w)
      (c.isOrientation (t.right k q hr) _ J x' y' foot' v' w')
      (c.isOrientation t (productFace t k q hl hr h₁ h₂) _
        ⟨prodPoint t k q hl hr x.val x'.val, productFace_point_le t k q hl hr h₁ h₂ x x'⟩
        (f (y, y')) foot₃ (c.prodIso t k q hl hr h₁ h₂ x x' (v ⊗ₜ[ℤ] v')) W) := by
  intro l t k q hl hr h₁ h₂ x x' I J y y' foot foot' f hf hfval foot₃ φ hφ v v' w w' W hW
  obtain ⟨h₁', h₂', hpv⟩ := hPV t k q hl hr h₁ h₂
  obtain ⟨xE, yE, vE, wE, hxE, hyE, hvvE, hwwE, hprodE⟩ := hpv x x' v v'
  let d : FA.ProdDatum t (t.left k q hl) (t.right k q hr) := ⟨k, q, hl, hr, rfl, rfl⟩
  have hsX : FA.FModule.Strata.top E.X (t.left k q hl) h₁' =
      L.inclusion.stratum (t.left k q hl) (FA.FModule.Strata.top L.diagram.X _ h₁) :=
    (stratum_top L _ h₁ h₁').symm
  have hsY : FA.FModule.Strata.top E.X (t.right k q hr) h₂' =
      L.inclusion.stratum (t.right k q hr) (FA.FModule.Strata.top L.diagram.X _ h₂) :=
    (stratum_top L _ h₂ h₂').symm
  have hτ : productFace (D := E.toFlowCategoryDiagram) t k q hl hr h₁' h₂' =
      L.inclusion.stratum t
        (productFace (D := L.diagram.toFlowCategoryDiagram) t k q hl hr h₁ h₂) :=
    (stratum_prod L t k q hl hr h₁ h₂ h₁' h₂').symm
  obtain ⟨K, hK⟩ : ∃ K : Finset (cornerIndex E.toFlowCategoryDiagram A.index (t.left k q hl)
      (FA.FModule.Strata.top E.X _ h₁')),
      HEq K (I.image (L.cmp.r _ (FA.FModule.Strata.top L.diagram.X _ h₁))) := by
    rw [hsX]
    exact ⟨_, HEq.rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K' : Finset (cornerIndex E.toFlowCategoryDiagram A.index (t.right k q hr)
      (FA.FModule.Strata.top E.X _ h₂')),
      HEq K' (J.image (L.cmp.r _ (FA.FModule.Strata.top L.diagram.X _ h₂))) := by
    rw [hsY]
    exact ⟨_, HEq.rfl⟩
  have hKK := prod_slots L d (FA.FModule.Strata.top L.diagram.X _ h₁)
    (FA.FModule.Strata.top L.diagram.X _ h₂) I J (FA.FModule.Strata.top E.X _ h₁') hsX
    (FA.FModule.Strata.top E.X _ h₂') hsY K hK K' hK' hτ
  obtain ⟨P₁, p₁, ψ₁, hO₁, hv₁, hz₁, hd₁, hl₁, hP₁, hA₁⟩ :=
    chart L ω c β hV (t.left k q hl) (FA.FModule.Strata.top L.diagram.X _ h₁) I
      (FA.FModule.Strata.top E.X _ h₁') hsX K hK
  obtain ⟨P₂, p₂, ψ₂, hO₂, hv₂, hz₂, hd₂, hl₂, hP₂, hA₂⟩ :=
    chart L ω c β hV (t.right k q hr) (FA.FModule.Strata.top L.diagram.X _ h₂) J
      (FA.FModule.Strata.top E.X _ h₂') hsY K' hK'
  obtain ⟨P₃, p₃, ψ₃, hO₃, hv₃, hz₃, hd₃, hl₃, hP₃, hA₃⟩ :=
    chart L ω c β hV t (productFace (D := L.diagram.toFlowCategoryDiagram) t k q hl hr h₁ h₂)
      ((I.disjSum J).image (prodIdx L.atlas.index d (FA.FModule.Strata.top L.diagram.X _ h₁)
        (FA.FModule.Strata.top L.diagram.X _ h₂)))
      (productFace (D := E.toFlowCategoryDiagram) t k q hl hr h₁' h₂') hτ
      ((K.disjSum K').image (prodIdx A.index d (FA.FModule.Strata.top E.X _ h₁')
        (FA.FModule.Strata.top E.X _ h₂'))) hKK
  have hr' := A.identification.prod_isRestrictionOfProd d (FA.FModule.Strata.top E.X _ h₁')
    (FA.FModule.Strata.top E.X _ h₂')
  let F : C((A.atlas (t.left k q hl) (FA.FModule.Strata.top E.X _ h₁')).atlas.Regular K ×
        (A.atlas (t.right k q hr) (FA.FModule.Strata.top E.X _ h₂')).atlas.Regular K',
      (A.atlas t (productFace (D := E.toFlowCategoryDiagram) t k q hl hr h₁' h₂')).atlas.Regular
        ((K.disjSum K').image (prodIdx A.index d (FA.FModule.Strata.top E.X _ h₁')
          (FA.FModule.Strata.top E.X _ h₂')))) :=
    ⟨fun p => ⟨A.identification.prod d (FA.FModule.Strata.top E.X _ h₁')
          (FA.FModule.Strata.top E.X _ h₂') K K' (p.1.val, p.2.val),
        (hr'.2.2.2.2.2.2.2.1 K K' (p.1.val, p.2.val)).mp ⟨p.1.2, p.2.2⟩⟩,
      Continuous.subtype_mk ((A.identification.prod d _ _ K K').continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prod_mk
          (continuous_subtype_val.comp continuous_snd))) _⟩
  have Finj : Function.Injective F := by
    intro p p' hp
    have h1 := (A.identification.prod d _ _ K K').injective (congrArg Subtype.val hp)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h1)) (Subtype.ext (congrArg Prod.snd h1))
  have hcomm : ∀ z z', P₃.e (f (z, z')) = F (P₁.e z, P₂.e z') := by
    intro z z'
    refine Subtype.ext (eq_of_heq ?_)
    refine (hv₃ _).trans ?_
    rw [hfval (z, z')]
    refine (L.cmp.prod d _ _ I J z.val z'.val).trans ?_
    exact prod_congr A.identification d hsX.symm hsY.symm hK.symm hK'.symm _ _ (hv₁ z).symm _ _
      (hv₂ z').symm
  have hr0 := L.atlas.identification.prod_isRestrictionOfProd d
    (FA.FModule.Strata.top L.diagram.X _ h₁) (FA.FModule.Strata.top L.diagram.X _ h₂)
  have hdim : GA.dimE (L.atlas.atlas t
        (productFace (D := L.diagram.toFlowCategoryDiagram) t k q hl hr h₁ h₂)).atlas.lab
        ((I.disjSum J).image (prodIdx L.atlas.index d (FA.FModule.Strata.top L.diagram.X _ h₁)
          (FA.FModule.Strata.top L.diagram.X _ h₂))) =
      GA.dimE (L.atlas.atlas (t.left k q hl)
          (FA.FModule.Strata.top L.diagram.X _ h₁)).atlas.lab I +
        GA.dimE (L.atlas.atlas (t.right k q hr)
          (FA.FModule.Strata.top L.diagram.X _ h₂)).atlas.lab J :=
    dimE_prod (L.atlas.atlas (t.left k q hl) (FA.FModule.Strata.top L.diagram.X _ h₁)).atlas.lab
      (L.atlas.atlas (t.right k q hr) (FA.FModule.Strata.top L.diagram.X _ h₂)).atlas.lab
      (L.atlas.atlas t
        (productFace (D := L.diagram.toFlowCategoryDiagram) t k q hl hr h₁ h₂)).atlas.lab
      (prodIdx L.atlas.index d (FA.FModule.Strata.top L.diagram.X _ h₁)
        (FA.FModule.Strata.top L.diagram.X _ h₂)) hr0.1 hr0.2.1 hr0.2.2.1 I J
  have htop₁ : (FA.FModule.Strata.top L.diagram.X (t.left k q hl) h₁).codim = 0 :=
    FA.FlowFactors.codim_top _
  have htop₂ : (FA.FModule.Strata.top L.diagram.X (t.right k q hr) h₂).codim = 0 :=
    FA.FlowFactors.codim_top _
  have hreg : GA.regDim (L.atlas.atlas (t.left k q hl)
          (FA.FModule.Strata.top L.diagram.X _ h₁)).atlas I +
        GA.regDim (L.atlas.atlas (t.right k q hr)
          (FA.FModule.Strata.top L.diagram.X _ h₂)).atlas J =
      GA.regDim (L.atlas.atlas t
          (productFace (D := L.diagram.toFlowCategoryDiagram) t k q hl hr h₁ h₂)).atlas
        ((I.disjSum J).image (prodIdx L.atlas.index d (FA.FModule.Strata.top L.diagram.X _ h₁)
          (FA.FModule.Strata.top L.diagram.X _ h₂))) := by
    have h1 : (productFace (D := L.diagram.toFlowCategoryDiagram) t k q hl hr h₁ h₂).codim = 1 := by
      show (FA.FModule.Strata.product L.diagram.X t k q hl hr
        (FA.FModule.Strata.top L.diagram.X _ h₁)
        (FA.FModule.Strata.top L.diagram.X _ h₂)).codim = 1
      rw [FA.FModule.Strata.codim_product]
      show (FA.FlowFactors.top (t.left k q hl)).codim +
        (FA.FlowFactors.top (t.right k q hr)).codim + 1 = 1
      rw [FA.FlowFactors.codim_top, FA.FlowFactors.codim_top]
    have h2 := vdim_prod t k q hl hr
    have h5 := ((L.atlas.atlas (t.left k q hl)
      (FA.FModule.Strata.top L.diagram.X _ h₁)).atlas.regular_dimension I y.val y.property).1
    have h6 := ((L.atlas.atlas (t.right k q hr)
      (FA.FModule.Strata.top L.diagram.X _ h₂)).atlas.regular_dimension J y'.val y'.property).1
    unfold GA.regDim
    rw [hdim]
    unfold cornerDim at h5 h6 ⊢
    push_cast
    omega
  obtain ⟨q₁, hq₁⟩ := hA₁ x y foot xE hxE (P₁.e y) rfl
  obtain ⟨q₂, hq₂⟩ := hA₂ x' y' foot' yE hyE (P₂.e y') rfl
  have hx₃ : prodPoint (D := E.toFlowCategoryDiagram) t k q hl hr xE.val yE.val =
      (L.inclusion.incl t
        (prodPoint (D := L.diagram.toFlowCategoryDiagram) t k q hl hr x.val x'.val)).val := by
    rw [hxE, hyE]
    exact (L.inclusion.prod t k q hl hr x.val x'.val).symm
  obtain ⟨q₃, hq₃⟩ := hA₃
    ⟨prodPoint (D := L.diagram.toFlowCategoryDiagram) t k q hl hr x.val x'.val,
      productFace_point_le (D := L.diagram.toFlowCategoryDiagram) t k q hl hr h₁ h₂ x x'⟩
    (f (y, y')) foot₃
    ⟨prodPoint (D := E.toFlowCategoryDiagram) t k q hl hr xE.val yE.val,
      productFace_point_le (D := E.toFlowCategoryDiagram) t k q hl hr h₁' h₂' xE yE⟩
    hx₃ (F (P₁.e y, P₂.e y')) (hcomm y y')
  let φE : C(GA.E (A.atlas (t.left k q hl) (FA.FModule.Strata.top E.X _ h₁')).atlas.lab K ×
        GA.E (A.atlas (t.right k q hr) (FA.FModule.Strata.top E.X _ h₂')).atlas.lab K',
      GA.E (A.atlas t (productFace (D := E.toFlowCategoryDiagram) t k q hl hr h₁' h₂')).atlas.lab
        ((K.disjSum K').image (prodIdx A.index d (FA.FModule.Strata.top E.X _ h₁')
          (FA.FModule.Strata.top E.X _ h₂')))) :=
    ⟨fun z => p₃ (φ (p₁.symm z.1, p₂.symm z.2)),
      p₃.continuous.comp (φ.continuous.comp
        ((p₁.symm.continuous.comp continuous_fst).prod_mk
          (p₂.symm.continuous.comp continuous_snd)))⟩
  have hφE : FA.ObsMatchesProd
      (A.atlas (t.left k q hl) (FA.FModule.Strata.top E.X _ h₁')).atlas.lab
      (A.atlas (t.right k q hr) (FA.FModule.Strata.top E.X _ h₂')).atlas.lab
      (A.atlas t (productFace (D := E.toFlowCategoryDiagram) t k q hl hr h₁' h₂')).atlas.lab
      (prodIdx A.index d (FA.FModule.Strata.top E.X _ h₁') (FA.FModule.Strata.top E.X _ h₂'))
      K K' φE := by
    refine obs_square_prod
      (L.atlas.atlas (t.left k q hl) (FA.FModule.Strata.top L.diagram.X _ h₁)).atlas.lab
      (L.atlas.atlas (t.right k q hr) (FA.FModule.Strata.top L.diagram.X _ h₂)).atlas.lab
      (L.atlas.atlas t
        (productFace (D := L.diagram.toFlowCategoryDiagram) t k q hl hr h₁ h₂)).atlas.lab
      _ _ _
      (prodIdx L.atlas.index d (FA.FModule.Strata.top L.diagram.X _ h₁)
        (FA.FModule.Strata.top L.diagram.X _ h₂))
      (prodIdx A.index d (FA.FModule.Strata.top E.X _ h₁') (FA.FModule.Strata.top E.X _ h₂'))
      I J K K' φ hφ p₁ p₂ p₃ hz₁ hz₂ hz₃ ?_ ?_ φE (fun _ => rfl)
    · intro b
      obtain ⟨a, ha, hab⟩ := mem_heq hsX I (L.cmp.r _ (FA.FModule.Strata.top L.diagram.X _ h₁)) K
        hK b.1 b.2
      refine ⟨⟨a, ha⟩, fun w => hl₁ w ⟨a, ha⟩ b.1 b.2 hab, fun w => hl₃ w
        ⟨prodIdx L.atlas.index d (FA.FModule.Strata.top L.diagram.X _ h₁)
            (FA.FModule.Strata.top L.diagram.X _ h₂) (Sum.inl a),
          Finset.mem_image_of_mem _ (Finset.inl_mem_disjSum.mpr ha)⟩
        (prodIdx A.index d (FA.FModule.Strata.top E.X _ h₁')
          (FA.FModule.Strata.top E.X _ h₂') (Sum.inl b.1))
        (Finset.mem_image_of_mem _ (Finset.inl_mem_disjSum.mpr b.2)) ?_⟩
      obtain ⟨g1, g2⟩ := corner_heq_parts hsX hab
      obtain ⟨u1, u2⟩ := L.cmp.slot (t.left k q hl) (FA.FModule.Strata.top L.diagram.X _ h₁) a
      obtain ⟨u3, u4⟩ := L.cmp.slot t
        (productFace (D := L.diagram.toFlowCategoryDiagram) t k q hl hr h₁ h₂)
        (prodIdx L.atlas.index d (FA.FModule.Strata.top L.diagram.X _ h₁)
          (FA.FModule.Strata.top L.diagram.X _ h₂) (Sum.inl a))
      refine corner_heq hτ ?_ ?_
      · exact (congrArg (fun z => FA.CornerSlot.ofLeft d z) (g1.trans u1)).trans u3.symm
      · exact (cast_heq _ _).trans ((g2.trans u2).trans ((cast_heq _ _).symm.trans u4.symm))
    · intro b
      obtain ⟨a, ha, hab⟩ := mem_heq hsY J (L.cmp.r _ (FA.FModule.Strata.top L.diagram.X _ h₂)) K'
        hK' b.1 b.2
      refine ⟨⟨a, ha⟩, fun w => hl₂ w ⟨a, ha⟩ b.1 b.2 hab, fun w => hl₃ w
        ⟨prodIdx L.atlas.index d (FA.FModule.Strata.top L.diagram.X _ h₁)
            (FA.FModule.Strata.top L.diagram.X _ h₂) (Sum.inr a),
          Finset.mem_image_of_mem _ (Finset.inr_mem_disjSum.mpr ha)⟩
        (prodIdx A.index d (FA.FModule.Strata.top E.X _ h₁')
          (FA.FModule.Strata.top E.X _ h₂') (Sum.inr b.1))
        (Finset.mem_image_of_mem _ (Finset.inr_mem_disjSum.mpr b.2)) ?_⟩
      obtain ⟨g1, g2⟩ := corner_heq_parts hsY hab
      obtain ⟨u1, u2⟩ := L.cmp.slot (t.right k q hr) (FA.FModule.Strata.top L.diagram.X _ h₂) a
      obtain ⟨u3, u4⟩ := L.cmp.slot t
        (productFace (D := L.diagram.toFlowCategoryDiagram) t k q hl hr h₁ h₂)
        (prodIdx L.atlas.index d (FA.FModule.Strata.top L.diagram.X _ h₁)
          (FA.FModule.Strata.top L.diagram.X _ h₂) (Sum.inr a))
      refine corner_heq hτ ?_ ?_
      · exact (congrArg (fun z => FA.CornerSlot.ofRight d z) (g1.trans u1)).trans u3.symm
      · exact (cast_heq _ _).trans ((g2.trans u2).trans ((cast_heq _ _).symm.trans u4.symm))
  have hPush : FA.PushesTo φE (0, 0) 0
      (HA.pointCrossBilinear ℤ l
        (0 : GA.E (A.atlas (t.left k q hl) (FA.FModule.Strata.top E.X _ h₁')).atlas.lab K)
        (0 : GA.E (A.atlas (t.right k q hr) (FA.FModule.Strata.top E.X _ h₂')).atlas.lab K')
        (GA.dimE (A.atlas (t.left k q hl) (FA.FModule.Strata.top E.X _ h₁')).atlas.lab K)
        (GA.dimE (A.atlas (t.right k q hr) (FA.FModule.Strata.top E.X _ h₂')).atlas.lab K')
        (ψ₁ w) (ψ₂ w'))
      (m := GA.dimE (A.atlas t
          (productFace (D := E.toFlowCategoryDiagram) t k q hl hr h₁' h₂')).atlas.lab
        ((K.disjSum K').image (prodIdx A.index d (FA.FModule.Strata.top E.X _ h₁')
          (FA.FModule.Strata.top E.X _ h₂'))))
      (ψ₃ W) :=
    pushesTo_forward (p₁.prodCongr p₂) p₃ φ φE
      (fun u => by
        show p₃ (φ (p₁.symm (p₁ u.1), p₂.symm (p₂ u.2))) = p₃ (φ u)
        rw [p₁.symm_apply_apply, p₂.symm_apply_apply])
      (0, 0) 0 (0, 0) 0 (Prod.ext hz₁ hz₂) hz₃ hφ.2.1 (congrArg₂ (· + ·) hd₁ hd₂) hd₃ hdim.symm
      _ W _ (ψ₃ W)
      (cross_transport' l p₁ p₂ 0 0 0 0 hz₁ hz₂ hd₁ hd₂ w w' (ψ₁ w) (ψ₂ w')
        (hP₁ w (mapsTo_zero p₁ hz₁)).symm (hP₂ w' (mapsTo_zero p₂ hz₂)).symm)
      (hP₃ W (mapsTo_zero p₃ hz₃)).symm hW
  have germE := hpin.prod_value l t k q hl hr h₁' h₂' xE yE K K' (P₁.e y) (P₂.e y') q₁ q₂ F Finj
    (fun _ => rfl) q₃ φE hφE vE wE (ψ₁ w) (ψ₂ w') (ψ₃ W) hPush
  have hsgn : paritySign ((GA.dimE (A.atlas (t.left k q hl)
          (FA.FModule.Strata.top E.X _ h₁')).atlas.lab K : ℤ) *
        cornerDim E.toFlowCategoryDiagram (t.right k q hr) (FA.FModule.Strata.top E.X _ h₂')) =
      paritySign ((GA.dimE (L.atlas.atlas (t.left k q hl)
          (FA.FModule.Strata.top L.diagram.X _ h₁)).atlas.lab I : ℤ) *
        cornerDim L.diagram.toFlowCategoryDiagram (t.right k q hr)
          (FA.FModule.Strata.top L.diagram.X _ h₂)) := by
    have hc : cornerDim E.toFlowCategoryDiagram (t.right k q hr)
          (FA.FModule.Strata.top E.X _ h₂') =
        cornerDim L.diagram.toFlowCategoryDiagram (t.right k q hr)
          (FA.FModule.Strata.top L.diagram.X _ h₂) := by
      have e1 : (FA.FModule.Strata.top E.X (t.right k q hr) h₂').codim = 0 :=
        FA.FlowFactors.codim_top _
      unfold cornerDim
      rw [e1, htop₂]
    rw [hd₁, hc]
  rw [hsgn] at germE
  exact hPr P₁ P₂ P₃ l _ f F y y' _ _ _ _ _ _ hO₁ hO₂ hO₃ hf Finj hcomm hreg
    (hq₁ v vE hvvE.symm w) (hq₂ v' wE hwwE.symm w')
    (hq₃ (c.prodIso t k q hl hr h₁ h₂ x x' (v ⊗ₜ[ℤ] v')) _ hprodE.symm W) germE

/-! ### The action -/

theorem theta_value_at (hθ : ω.toEquivariantCoherentOrientationCore.ThetaPinned) (g : H)
    (t : FA.FlowTriple P) (h : E.X.Supp t) (T : FA.FlowTriple P) (hT : T = E.gen.triple g t)
    (hTs : E.X.Supp T)
    (x : FA.CornerSpace E.toFlowCategoryDiagram t (FA.FModule.Strata.top E.X t h))
    (I : Finset (cornerIndex E.toFlowCategoryDiagram A.index t (FA.FModule.Strata.top E.X t h)))
    (y : (A.atlas t (FA.FModule.Strata.top E.X t h)).atlas.Regular I)
    (foot : GA.Foot (A.atlas t (FA.FModule.Strata.top E.X t h)).atlas.transitions ∅ I y.val
      ((A.atlas t (FA.FModule.Strata.top E.X t h)).atlas.base x))
    (I' : Finset (cornerIndex E.toFlowCategoryDiagram A.index T (FA.FModule.Strata.top E.X T hTs)))
    (hI' : HEq I' (I.image (A.lift g t (FA.FModule.Strata.top E.X t h))))
    (f : C((A.atlas t (FA.FModule.Strata.top E.X t h)).atlas.Regular I,
      (A.atlas T (FA.FModule.Strata.top E.X T hTs)).atlas.Regular I'))
    (finj : Function.Injective f)
    (hf : ∀ y'', HEq (f y'').val (A.chartAct g t (FA.FModule.Strata.top E.X t h) I y''.val))
    (x' : FA.CornerSpace E.toFlowCategoryDiagram T (FA.FModule.Strata.top E.X T hTs))
    (hx' : HEq x'.val (E.act g t x.val))
    (foot' : GA.Foot (A.atlas T (FA.FModule.Strata.top E.X T hTs)).atlas.transitions ∅ I' (f y).val
      ((A.atlas T (FA.FModule.Strata.top E.X T hTs)).atlas.base x'))
    (φ : C(GA.E (A.atlas t (FA.FModule.Strata.top E.X t h)).atlas.lab I,
      GA.E (A.atlas T (FA.FModule.Strata.top E.X T hTs)).atlas.lab I'))
    (φinj : Function.Injective φ) (φ0 : φ 0 = 0)
    (hφ : ∀ (e : GA.E (A.atlas t (FA.FModule.Strata.top E.X t h)).atlas.lab I) (a : ↥I)
      (b : ↥I'), HEq b.val (A.lift g t (FA.FModule.Strata.top E.X t h) a.val) → HEq (φ e b) (e a))
    (v : (ω.O t (FA.FModule.Strata.top E.X t h)).fiber x)
    (v' : (ω.O T (FA.FModule.Strata.top E.X T hTs)).fiber x')
    (hv : HEq (ω.θ g t h x v) v')
    (w : GA.ObsLine (A.atlas t (FA.FModule.Strata.top E.X t h)).atlas.lab I ℤ)
    (w' : GA.ObsLine (A.atlas T (FA.FModule.Strata.top E.X T hTs)).atlas.lab I' ℤ)
    (hP : FA.PushesTo φ 0 0 (n := GA.dimE (A.atlas t (FA.FModule.Strata.top E.X t h)).atlas.lab I)
      (m := GA.dimE (A.atlas T (FA.FModule.Strata.top E.X T hTs)).atlas.lab I') w w') :
    FA.GermPush f y (ω.isOrientation t (FA.FModule.Strata.top E.X t h) I x y foot v w)
      (ω.isOrientation T (FA.FModule.Strata.top E.X T hTs) I' x' (f y) foot' v' w') := by
  subst hT
  exact hθ.theta_value g t h x I y foot I' hI' f finj hf x' (eq_of_heq hx') foot' φ φinj φ0 hφ
    v v' hv w w' hP

theorem act_reg (g : H) (t : FA.FlowTriple P) (h : E.X.Supp t) (T : FA.FlowTriple P)
    (hT : T = E.gen.triple g t) (hTs : E.X.Supp T)
    (K : Finset (cornerIndex E.toFlowCategoryDiagram A.index t (FA.FModule.Strata.top E.X t h)))
    (K' : Finset (cornerIndex E.toFlowCategoryDiagram A.index T (FA.FModule.Strata.top E.X T hTs)))
    (hK : HEq K' (K.image (A.lift g t (FA.FModule.Strata.top E.X t h)))) :
    ∃ F : C((A.atlas t (FA.FModule.Strata.top E.X t h)).atlas.Regular K,
        (A.atlas T (FA.FModule.Strata.top E.X T hTs)).atlas.Regular K'),
      Function.Injective F ∧
      ∀ z, HEq (F z).val (A.chartAct g t (FA.FModule.Strata.top E.X t h) K z.val) := by
  subst hT
  have hs : E.strataAct g (FA.FModule.Strata.top E.X t h) =
      FA.FModule.Strata.top E.X (E.gen.triple g t) hTs := strataAct_top A g t h
  have key : ∀ (σ : E.X.Strata (E.gen.triple g t))
      (_ : σ = E.strataAct g (FA.FModule.Strata.top E.X t h))
      (K' : Finset (cornerIndex E.toFlowCategoryDiagram A.index (E.gen.triple g t) σ))
      (_ : HEq K' (K.image (A.lift g t (FA.FModule.Strata.top E.X t h)))),
      ∃ F : C((A.atlas t (FA.FModule.Strata.top E.X t h)).atlas.Regular K,
          (A.atlas (E.gen.triple g t) σ).atlas.Regular K'),
        Function.Injective F ∧
        ∀ z, HEq (F z).val (A.chartAct g t (FA.FModule.Strata.top E.X t h) K z.val) := by
    intro σ hσ K' hK
    subst hσ
    obtain rfl := eq_of_heq hK
    have hr := (A.chartAct_isRestriction g t
      (FA.FModule.Strata.top E.X t h)).2.2.2.2.2.1
    refine ⟨⟨fun z => ⟨A.chartAct g t _ K z.val, (hr K z.val).mp z.2⟩,
      Continuous.subtype_mk ((A.chartAct g t _ K).continuous.comp continuous_subtype_val) _⟩,
      fun z z' hz => Subtype.ext ((A.chartAct g t _ K).injective (congrArg Subtype.val hz)),
      fun z => HEq.rfl⟩
  exact key _ hs.symm K' hK

theorem dim_act {D : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
    (A'' : FA.EquivariantCornerAtlas D) (g : H) (t : FA.FlowTriple P) (s : D.X.Strata t)
    (u : D.X.Strata (D.gen.triple g t)) (hu : u = D.strataAct g s)
    (I : Finset (cornerIndex D.toFlowCategoryDiagram A''.index t s))
    (I' : Finset (cornerIndex D.toFlowCategoryDiagram A''.index (D.gen.triple g t) u))
    (hI : HEq I' (I.image (A''.lift g t s))) :
    GA.dimE (A''.atlas (D.gen.triple g t) u).atlas.lab I' = GA.dimE (A''.atlas t s).atlas.lab I := by
  subst hu
  obtain rfl := eq_of_heq hI
  exact dimE_image _ _ (A''.lift g t s) (A''.chartAct_isRestriction g t s).1
    (A''.chartAct_isRestriction g t s).2.1 I

theorem lift_image (hAS : ActionSquares L) (g : H) (t : FA.FlowTriple P)
    (s : L.diagram.X.Strata t)
    (I : Finset (cornerIndex L.diagram.toFlowCategoryDiagram L.atlas.index t s))
    (u : L.diagram.X.Strata (L.diagram.gen.triple g t)) (hu : u = L.diagram.strataAct g s)
    (I' : Finset (cornerIndex L.diagram.toFlowCategoryDiagram L.atlas.index
      (L.diagram.gen.triple g t) u))
    (hI' : HEq I' (I.image (L.atlas.lift g t s)))
    (σ : E.X.Strata t) (hσ : σ = L.inclusion.stratum t s)
    (K : Finset (cornerIndex E.toFlowCategoryDiagram A.index t σ))
    (hK : HEq K (I.image (L.cmp.r t s)))
    (τ : E.X.Strata (L.diagram.gen.triple g t))
    (hτ : τ = L.inclusion.stratum (L.diagram.gen.triple g t) u)
    (K' : Finset (cornerIndex E.toFlowCategoryDiagram A.index (L.diagram.gen.triple g t) τ))
    (hK' : HEq K' (I'.image (L.cmp.r (L.diagram.gen.triple g t) u))) :
    HEq K' (K.image (A.lift g t σ)) := by
  subst hu
  subst hσ
  subst hτ
  obtain rfl := eq_of_heq hI'
  obtain rfl := eq_of_heq hK
  obtain rfl := eq_of_heq hK'
  have hT : L.diagram.gen.triple g t = E.gen.triple g t := by rw [L.inclusion.gen_eq]
  rw [Finset.image_image, Finset.image_image]
  exact image_heq hT (hAS.2.1 g t s) I _ _ (fun a => hAS.2.2.1 g t s a)

theorem geo_congr (T : FA.FlowTriple P) (u u' : L.diagram.X.Strata T) (hu : u = u')
    (I : Finset (cornerIndex L.diagram.toFlowCategoryDiagram L.atlas.index T u))
    (I' : Finset (cornerIndex L.diagram.toFlowCategoryDiagram L.atlas.index T u'))
    (hI : HEq I I') (y : (L.atlas.atlas T u).atlas.charts.space I)
    (y' : (L.atlas.atlas T u').atlas.charts.space I') (hy : HEq y y') :
    HEq ((L.cmp.geo T u).e I y) ((L.cmp.geo T u').e I' y') := by
  subst hu
  obtain rfl := eq_of_heq hI
  obtain rfl := eq_of_heq hy
  rfl

theorem chartAct_congr (g : H) (t : FA.FlowTriple P) (σ σ' : E.X.Strata t) (hσ : σ = σ')
    (K : Finset (cornerIndex E.toFlowCategoryDiagram A.index t σ))
    (K' : Finset (cornerIndex E.toFlowCategoryDiagram A.index t σ')) (hK : HEq K K')
    (z : (A.atlas t σ).atlas.charts.space K) (z' : (A.atlas t σ').atlas.charts.space K')
    (hz : HEq z z') : HEq (A.chartAct g t σ K z) (A.chartAct g t σ' K' z') := by
  subst hσ
  obtain rfl := eq_of_heq hK
  obtain rfl := eq_of_heq hz
  rfl

theorem lift_congr (g : H) (t : FA.FlowTriple P) (σ σ' : E.X.Strata t) (hσ : σ = σ')
    (a : cornerIndex E.toFlowCategoryDiagram A.index t σ)
    (a' : cornerIndex E.toFlowCategoryDiagram A.index t σ') (ha : HEq a a') :
    HEq (A.lift g t σ a) (A.lift g t σ' a') := by
  subst hσ
  obtain rfl := eq_of_heq ha
  rfl

theorem slot_unique (T : FA.FlowTriple P) (u u' : L.diagram.X.Strata T) (h : u = u')
    (i : cornerIndex L.diagram.toFlowCategoryDiagram L.atlas.index T u)
    (j : cornerIndex L.diagram.toFlowCategoryDiagram L.atlas.index T u')
    (hr : HEq (L.cmp.r T u i) (L.cmp.r T u' j)) : HEq i j := by
  subst h
  exact heq_of_eq ((L.cmp.r T u).injective (eq_of_heq hr))

theorem fiber_exists (T : FA.FlowTriple P) (σ σ' : E.X.Strata T) (h : σ = σ')
    (x₁ : FA.CornerSpace E.toFlowCategoryDiagram T σ)
    (x₂ : FA.CornerSpace E.toFlowCategoryDiagram T σ') (hx : x₁.val = x₂.val)
    (v : (ω.O T σ').fiber x₂) : ∃ v₁ : (ω.O T σ).fiber x₁, HEq v₁ v := by
  subst h
  obtain rfl : x₁ = x₂ := Subtype.ext hx
  exact ⟨v, HEq.rfl⟩

theorem stalk_congr (t : FA.FlowTriple P) (s : L.diagram.X.Strata t)
    (x₁ x₂ : FA.CornerSpace L.diagram.toFlowCategoryDiagram t s) (hx : x₁ = x₂)
    (v₁ : (c.O t s).fiber x₁) (v₂ : (c.O t s).fiber x₂) (hv : HEq v₁ v₂) :
    HEq (β t s x₁ v₁) (β t s x₂ v₂) := by
  subst hx
  obtain rfl := eq_of_heq hv
  rfl

theorem theta (hV : Valid L ω (coreLayers L ω c β)) (hPu : PushTransfer) (θ : Action L c)
    (hTop : TopValues L ω c β θ) (hAS : ActionSquares L) : ThetaValue L c θ := by
  intro g t h x I y foot I' hI' f finj hf x' hx' foot' φ φinj hφ0 hφ v v' hv w w' hww'
  have hT : L.diagram.gen.triple g t = E.gen.triple g t := by rw [L.inclusion.gen_eq]
  have hsT : L.diagram.strataAct g (FA.FModule.Strata.top L.diagram.X t h) =
      FA.FModule.Strata.top L.diagram.X (L.diagram.gen.triple g t)
        (L.diagram.suppAct g t h) :=
    strataAct_top L.atlas g t h
  obtain ⟨h₁, H1⟩ := hTop t h
  obtain ⟨h₂, H2⟩ := hTop (L.diagram.gen.triple g t) (L.diagram.suppAct g t h)
  obtain ⟨xE, hxE, -, Hθ⟩ := H1 x
  obtain ⟨vE, hvE, hθE⟩ := Hθ g v
  obtain ⟨xT, hxT, -, -⟩ := H2 x'
  have hs1 : FA.FModule.Strata.top E.X t h₁ =
      L.inclusion.stratum t (FA.FModule.Strata.top L.diagram.X t h) :=
    (stratum_top L t h h₁).symm
  have hs2 : FA.FModule.Strata.top E.X (L.diagram.gen.triple g t) h₂ =
      L.inclusion.stratum (L.diagram.gen.triple g t)
        (FA.FModule.Strata.top L.diagram.X _ (L.diagram.suppAct g t h)) :=
    (stratum_top L _ _ h₂).symm
  obtain ⟨K, hK⟩ : ∃ K : Finset (cornerIndex E.toFlowCategoryDiagram A.index t
      (FA.FModule.Strata.top E.X t h₁)),
      HEq K (I.image (L.cmp.r t (FA.FModule.Strata.top L.diagram.X t h))) := by
    rw [hs1]
    exact ⟨_, HEq.rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K' : Finset (cornerIndex E.toFlowCategoryDiagram A.index
      (L.diagram.gen.triple g t) (FA.FModule.Strata.top E.X _ h₂)),
      HEq K' (I'.image (L.cmp.r (L.diagram.gen.triple g t)
        (FA.FModule.Strata.top L.diagram.X _ (L.diagram.suppAct g t h)))) := by
    rw [hs2]
    exact ⟨_, HEq.rfl⟩
  obtain ⟨P₁, p₁, ψ₁, hO₁, hv₁, hz₁, hd₁, hl₁, hP₁, hA₁⟩ :=
    chart L ω c β hV t (FA.FModule.Strata.top L.diagram.X t h) I
      (FA.FModule.Strata.top E.X t h₁) hs1 K hK
  obtain ⟨P₂, p₂, ψ₂, hO₂, hv₂, hz₂, hd₂, hl₂, hP₂, hA₂⟩ :=
    chart L ω c β hV (L.diagram.gen.triple g t)
      (FA.FModule.Strata.top L.diagram.X _ (L.diagram.suppAct g t h)) I'
      (FA.FModule.Strata.top E.X _ h₂) hs2 K' hK'
  have hKK := lift_image L hAS g t (FA.FModule.Strata.top L.diagram.X t h) I
    (FA.FModule.Strata.top L.diagram.X _ (L.diagram.suppAct g t h)) hsT.symm I' hI'
    (FA.FModule.Strata.top E.X t h₁) hs1 K hK (FA.FModule.Strata.top E.X _ h₂) hs2 K' hK'
  obtain ⟨F, Finj, hF⟩ := act_reg g t h₁ (L.diagram.gen.triple g t) hT h₂ K K' hKK
  have hcomm : ∀ z, P₂.e (f z) = F (P₁.e z) := by
    intro z
    refine Subtype.ext (eq_of_heq ?_)
    refine (hv₂ (f z)).trans ?_
    refine (geo_congr L (L.diagram.gen.triple g t)
      (FA.FModule.Strata.top L.diagram.X _ (L.diagram.suppAct g t h))
      (L.diagram.strataAct g (FA.FModule.Strata.top L.diagram.X t h)) hsT.symm I'
      (I.image (L.atlas.lift g t (FA.FModule.Strata.top L.diagram.X t h))) hI' _
      (L.atlas.chartAct g t (FA.FModule.Strata.top L.diagram.X t h) I z.val) (hf z)).trans ?_
    refine (hAS.2.2.2 g t (FA.FModule.Strata.top L.diagram.X t h) I z.val).trans ?_
    refine (chartAct_congr g t
      (L.inclusion.stratum t (FA.FModule.Strata.top L.diagram.X t h))
      (FA.FModule.Strata.top E.X t h₁) hs1.symm _ K hK.symm _ (P₁.e z).val (hv₁ z).symm).trans ?_
    exact (hF (P₁.e z)).symm
  have hreg : GA.regDim (L.atlas.atlas t (FA.FModule.Strata.top L.diagram.X t h)).atlas I =
      GA.regDim (L.atlas.atlas (L.diagram.gen.triple g t)
        (FA.FModule.Strata.top L.diagram.X _ (L.diagram.suppAct g t h))).atlas I' := by
    have h1 := cornerDim_act L.atlas g t (FA.FModule.Strata.top L.diagram.X t h)
    rw [hsT] at h1
    have h2 := dim_act L.atlas g t (FA.FModule.Strata.top L.diagram.X t h)
      (FA.FModule.Strata.top L.diagram.X _ (L.diagram.suppAct g t h)) hsT.symm I I' hI'
    unfold GA.regDim
    congr 1
    omega
  obtain ⟨q₁, hq₁⟩ := hA₁ x y foot xE hxE (P₁.e y) rfl
  obtain ⟨q₂, hq₂⟩ := hA₂ x' (f y) foot' xT hxT (F (P₁.e y)) (hcomm y)
  obtain ⟨vT, hvT⟩ := fiber_exists ω (L.diagram.gen.triple g t) (FA.FModule.Strata.top E.X _ h₂)
    (L.inclusion.stratum (L.diagram.gen.triple g t)
      (FA.FModule.Strata.top L.diagram.X _ (L.diagram.suppAct g t h))) hs2 xT
    (L.inclusion.cornerJ (L.diagram.gen.triple g t)
      (FA.FModule.Strata.top L.diagram.X _ (L.diagram.suppAct g t h)) x') hxT
    (β (L.diagram.gen.triple g t)
      (FA.FModule.Strata.top L.diagram.X _ (L.diagram.suppAct g t h)) x' v')
  have hxx : HEq xT.val (E.act g t xE.val) := by
    rw [hxT, hx', hxE]
    exact L.inclusion.Hcomm g t x.val
  have hθv : HEq (ω.θ g t h₁ xE vE) vT :=
    hθE.symm.trans ((stalk_congr L ω c β _ _ _ x' (Subtype.ext hx'.symm) _ _ hv).trans hvT.symm)
  let φE : C(GA.E (A.atlas t (FA.FModule.Strata.top E.X t h₁)).atlas.lab K,
      GA.E (A.atlas (L.diagram.gen.triple g t)
        (FA.FModule.Strata.top E.X _ h₂)).atlas.lab K') :=
    ⟨fun z => p₂ (φ (p₁.symm z)), p₂.continuous.comp (φ.continuous.comp p₁.symm.continuous)⟩
  have φEinj : Function.Injective φE := fun a b hab =>
    p₁.symm.injective (φinj (p₂.injective hab))
  have φE0 : φE 0 = 0 := by
    have e1 : p₁.symm 0 = 0 := by rw [← hz₁, p₁.symm_apply_apply]
    show p₂ (φ (p₁.symm 0)) = 0
    rw [e1, hφ0, hz₂]
  have hφE : ∀ (e : GA.E (A.atlas t (FA.FModule.Strata.top E.X t h₁)).atlas.lab K) (a : ↥K)
      (b : ↥K'), HEq b.val (A.lift g t (FA.FModule.Strata.top E.X t h₁) a.val) →
      HEq (φE e b) (e a) := by
    intro e a b hab
    obtain ⟨i, hi, hai⟩ := mem_heq hs1 I (L.cmp.r t (FA.FModule.Strata.top L.diagram.X t h)) K hK
      a.1 a.2
    obtain ⟨i', hi', hbi⟩ := mem_heq hs2 I' (L.cmp.r (L.diagram.gen.triple g t)
      (FA.FModule.Strata.top L.diagram.X _ (L.diagram.suppAct g t h))) K' hK' b.1 b.2
    have hii : HEq i' (L.atlas.lift g t (FA.FModule.Strata.top L.diagram.X t h) i) :=
      slot_unique L (L.diagram.gen.triple g t) _ _ hsT.symm i' _
        (hbi.symm.trans (hab.trans ((lift_congr g t _ _ hs1 a.1 _ hai).trans
          (hAS.2.2.1 g t (FA.FModule.Strata.top L.diagram.X t h) i).symm)))
    have h1 := hl₂ (φ (p₁.symm e)) ⟨i', hi'⟩ b.1 b.2 hbi
    have h2 := hφ (p₁.symm e) ⟨i, hi⟩ ⟨i', hi'⟩ hii
    have h3 := hl₁ (p₁.symm e) ⟨i, hi⟩ a.1 a.2 hai
    rw [p₁.apply_symm_apply] at h3
    exact h1.trans (h2.trans h3.symm)
  have hPush : FA.PushesTo φE 0 0
      (n := GA.dimE (A.atlas t (FA.FModule.Strata.top E.X t h₁)).atlas.lab K)
      (m := GA.dimE (A.atlas (L.diagram.gen.triple g t)
        (FA.FModule.Strata.top E.X _ h₂)).atlas.lab K') (ψ₁ w) (ψ₂ w') :=
    pushesTo_forward p₁ p₂ φ φE
      (fun u => by
        show p₂ (φ (p₁.symm (p₁ u))) = p₂ (φ u)
        rw [Homeomorph.symm_apply_apply])
      0 0 0 0 hz₁ hz₂ hφ0 hd₁ hd₂
      (dim_act L.atlas g t (FA.FModule.Strata.top L.diagram.X t h)
        (FA.FModule.Strata.top L.diagram.X _ (L.diagram.suppAct g t h)) hsT.symm I I' hI').symm
      w w' (ψ₁ w) (ψ₂ w')
      (hP₁ w (mapsTo_zero p₁ hz₁)).symm (hP₂ w' (mapsTo_zero p₂ hz₂)).symm hww'
  have germE := theta_value_at ω ω.theta_pinned g t h₁ (L.diagram.gen.triple g t) hT h₂ xE K
    (P₁.e y) q₁ K' hKK F Finj hF xT hxx q₂ φE φEinj φE0 hφE vE vT hθv (ψ₁ w) (ψ₂ w') hPush
  exact hPu P₁ P₂ f F y _ _ _ _ hO₁ hO₂ finj Finj hcomm hreg (hq₁ v vE hvE.symm w)
    (hq₂ v' vT hvT w') germE

/-! ### Assembly -/

theorem proved : Geometry := by
  intro hG Z P H _ E A C B V L hAS ω c β θ hV hVal
  obtain ⟨hPush, hBd, hProd⟩ := hG (ImplicitAtlas.Full.HA.Impl.LocalExcision.pointExcision ℤ)
  obtain ⟨hTop, hBoundary, hFace, hProdV⟩ := hVal
  have hpin : ω.toCoherentOrientationCore.Pinned A.identification := by
    have h := ω.pinned
    rw [ω.identification_eq] at h
    exact h
  exact ⟨⟨boundary L ω c β hV hBd hBoundary hpin, face L ω c β hV hPush hFace hpin,
    prod L ω c β hV hProd hProdV hpin⟩, theta L ω c β hV hPush θ hTop hAS⟩

end ImplicitAtlas.Impl.Full.EQ.OpenOrientationGeometry.Proof

end
