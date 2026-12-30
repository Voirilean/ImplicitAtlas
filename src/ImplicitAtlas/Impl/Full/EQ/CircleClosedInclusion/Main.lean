import ImplicitAtlas.Specs.Full.EQ.FlowLocalization
import ImplicitAtlas.Specs.Full.FA.FModuleModels
import ImplicitAtlas.Specs.Full.FA.FModuleStep
import ImplicitAtlas.Specs.Full.FA.FModuleCompose
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdFace.Natural
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdFace.Components

/-!
EQ_CIRCLE_CLOSED_INCLUSION.  Pardon, arXiv:1309.2370v6, Theorem 8.7.13, (8.7.37) and (8.7.41):
the flow category diagram `E₀` whose spaces are the first pieces of a closed flow partition,
together with its closed inclusion into the original diagram.

The only non-formal point is that the composition map (7.1.6) of the original diagram reflects
the first pieces: a tensor word whose composite lies in the first piece is itself a word of
points of the first pieces.  This follows, by induction on the codimension, from the product
rules (8.7.37)–(8.7.40) and the face rules (8.7.41)–(8.7.42).
-/

noncomputable section
namespace ImplicitAtlas.Full.EQ.CircleClosedInclusion

open CategoryTheory MonoidalCategory Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.FlowFactors
open ImplicitAtlas.Full.FA.ProdFaceDiamond
open scoped Classical

set_option maxHeartbeats 1000000

/-! ### Tensor products of spaces -/

theorem tensorHomeo_map {A A' B B' : TopCat.{0}} (f : A ⟶ A') (g : B ⟶ B') (z : ↥(A ⊗ B)) :
    FA.TopCat.tensorHomeo A' B' ((f ⊗ g) z) =
      (f (FA.TopCat.tensorHomeo A B z).1, g (FA.TopCat.tensorHomeo A B z).2) := by
  change (TopCat.prodIsoProd A' B').hom ((Limits.prod.map f g) z) =
    (f ((TopCat.prodIsoProd A B).hom z).1, g ((TopCat.prodIsoProd A B).hom z).2)
  rw [TopCat.prodIsoProd_hom_apply, TopCat.prodIsoProd_hom_apply]
  refine Prod.ext ?_ ?_
  · exact ConcreteCategory.congr_hom (Limits.prod.map_fst f g) z
  · exact ConcreteCategory.congr_hom (Limits.prod.map_snd f g) z

theorem isEmbedding_tensorHom {A A' B B' : TopCat.{0}} {f : A ⟶ A'} {g : B ⟶ B'}
    (hf : IsEmbedding f) (hg : IsEmbedding g) : IsEmbedding (f ⊗ g) := by
  have e : ⇑(f ⊗ g) = (FA.TopCat.tensorHomeo A' B').symm ∘ Prod.map f g ∘
      FA.TopCat.tensorHomeo A B := by
    funext z
    apply (FA.TopCat.tensorHomeo A' B').injective
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
    exact tensorHomeo_map f g z
  rw [e]
  exact (Homeomorph.isEmbedding _).comp ((hf.prodMap hg).comp (Homeomorph.isEmbedding _))

theorem isEmbedding_tensorFamMap (n : ℕ) : ∀ {X Y : Fin n → TopCat.{0}} (f : ∀ i, X i ⟶ Y i),
    (∀ i, IsEmbedding (f i)) → IsEmbedding (tensorFamMap n f) := by
  induction n with
  | zero =>
    intro X Y f _
    change IsEmbedding (𝟙 (𝟙_ TopCat.{0}) : 𝟙_ TopCat.{0} ⟶ 𝟙_ TopCat.{0})
    exact IsEmbedding.id
  | succ n ih =>
    intro X Y f hf
    exact isEmbedding_tensorHom
      (ih (fun i => f i.castSucc) (fun i => hf i.castSucc)) (hf (Fin.last n))

theorem nonempty_factors (n : ℕ) : ∀ (X : Fin n → TopCat.{0}), ↥(tensorFam n X) →
    ∀ i, Nonempty ↥(X i) := by
  induction n with
  | zero => intro X _ i; exact i.elim0
  | succ n ih =>
    intro X z i
    let w := FA.TopCat.tensorHomeo (tensorFam n (fun i => X i.castSucc)) (X (Fin.last n)) z
    induction i using Fin.lastCases with
    | last => exact ⟨w.2⟩
    | cast i => exact ih _ w.1 i

theorem nonempty_tensorFam (n : ℕ) : ∀ (X : Fin n → TopCat.{0}), (∀ i, Nonempty ↥(X i)) →
    Nonempty ↥(tensorFam n X) := by
  induction n with
  | zero =>
    intro X _
    exact ⟨(Limits.terminal.from (TopCat.of PUnit.{1})) PUnit.unit⟩
  | succ n ih =>
    intro X h
    obtain ⟨a⟩ := ih (fun i => X i.castSucc) (fun i => h i.castSucc)
    obtain ⟨b⟩ := h (Fin.last n)
    exact ⟨(FA.TopCat.tensorHomeo (tensorFam n (fun i => X i.castSucc)) (X (Fin.last n))).symm
      (a, b)⟩

theorem isIso_tensorPair (n : ℕ) : ∀ (X : Fin (n + 1) → TopCat.{0}) (k : Fin n),
    IsIso (tensorPair n X k) := by
  induction n with
  | zero => intro X k; exact k.elim0
  | succ n ih =>
    intro X k
    induction k using Fin.lastCases with
    | last =>
      have hX : tensorPair (n + 1) X (Fin.last n) =
          (α_ (tensorFam n (fun i => X i.castSucc.castSucc)) (X (Fin.last n).castSucc)
            (X (Fin.last (n + 1)))).hom ≫ eqToHom (pairFam_last n X).symm := by
        simp [tensorPair]
      rw [hX]
      exact IsIso.comp_isIso
    | cast i =>
      have hX : tensorPair (n + 1) X i.castSucc =
          (tensorPair n (fun j => X j.castSucc) i ⊗ 𝟙 (X (Fin.last (n + 1)))) ≫
            eqToHom (pairFam_castSucc n X i).symm := by
        simp [tensorPair]
      rw [hX]
      haveI := ih (fun j => X j.castSucc) i
      exact IsIso.comp_isIso

/-! ### Reflection of images -/

/-- `g` reflects the images: what lands in the image of `β` comes from the image of `α`. -/
def Reflects {X X' Y Y' : TopCat.{0}} (α : X ⟶ X') (β : Y ⟶ Y') (g : X' ⟶ Y') : Prop :=
  ∀ x', g x' ∈ Set.range β → x' ∈ Set.range α

theorem Reflects.comp {X X' Y Y' Z Z' : TopCat.{0}} {α : X ⟶ X'} {β : Y ⟶ Y'} {γ : Z ⟶ Z'}
    {g : X' ⟶ Y'} {h : Y' ⟶ Z'} (hg : Reflects α β g) (hh : Reflects β γ h) :
    Reflects α γ (g ≫ h) := fun x hx => hg x (hh (g x) hx)

theorem Reflects.of_isIso {X X' Y Y' : TopCat.{0}} {α : X ⟶ X'} {β : Y ⟶ Y'} {g : X' ⟶ Y'}
    (g' : X ⟶ Y) [IsIso g'] [IsIso g] (comm : g' ≫ β = α ≫ g) : Reflects α β g := by
  rintro x ⟨y, hy⟩
  refine ⟨(inv g') y, ?_⟩
  have h1 : β (g' ((inv g') y)) = g (α ((inv g') y)) :=
    ConcreteCategory.congr_hom comm ((inv g') y)
  have h2 : g' ((inv g') y) = y := ConcreteCategory.congr_hom (IsIso.inv_hom_id g') y
  have h3 : g (α ((inv g') y)) = g x := by rw [← h1, h2, hy]
  have h4 := congrArg (inv g) h3
  have h5 : ∀ z, (inv g) (g z) = z := fun z =>
    ConcreteCategory.congr_hom (IsIso.hom_inv_id g) z
  rwa [h5, h5] at h4

theorem Reflects.tensor {A A' A₂ A₂' B B' B₂ B₂' : TopCat.{0}} {α : A ⟶ A'} {β : A₂ ⟶ A₂'}
    {g : A' ⟶ A₂'} {γ : B ⟶ B'} {δ : B₂ ⟶ B₂'} {h : B' ⟶ B₂'}
    (h1 : Reflects α β g) (h2 : Reflects γ δ h) : Reflects (α ⊗ γ) (β ⊗ δ) (g ⊗ h) := by
  rintro z ⟨y, hy⟩
  have e := congrArg (FA.TopCat.tensorHomeo A₂' B₂') hy
  rw [tensorHomeo_map, tensorHomeo_map] at e
  obtain ⟨a, ha⟩ := h1 _ ⟨_, (Prod.ext_iff.1 e).1⟩
  obtain ⟨b, hb⟩ := h2 _ ⟨_, (Prod.ext_iff.1 e).2⟩
  refine ⟨(FA.TopCat.tensorHomeo A B).symm (a, b), ?_⟩
  apply (FA.TopCat.tensorHomeo A' B').injective
  rw [tensorHomeo_map, Homeomorph.apply_symm_apply]
  exact Prod.ext ha hb

theorem Reflects.fam (n : ℕ) : ∀ {X X' Y Y' : Fin n → TopCat.{0}} (α : ∀ i, X i ⟶ X' i)
    (β : ∀ i, Y i ⟶ Y' i) (g : ∀ i, X' i ⟶ Y' i), (∀ i, Reflects (α i) (β i) (g i)) →
    Reflects (tensorFamMap n α) (tensorFamMap n β) (tensorFamMap n g) := by
  induction n with
  | zero => intro X X' Y Y' α β g _ x _; exact ⟨x, rfl⟩
  | succ n ih =>
    intro X X' Y Y' α β g h
    exact Reflects.tensor (ih (fun i => α i.castSucc) (fun i => β i.castSucc)
      (fun i => g i.castSucc) (fun i => h i.castSucc)) (h (Fin.last n))

/-! ### Submodules of an F-module -/

section Sub

variable {Z : SemiBase} {P : Generators Z}
variable (D0 : FModuleData TopCat.{0} P) (W : FModule TopCat.{0} P)
  (f : ∀ t : FlowTriple P, D0.obj t ⟶ W.obj t)
  (hp : ∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q),
    D0.prod t k q hl hr ≫ f t =
      (f (t.left k q hl) ⊗ f (t.right k q hr)) ≫ W.prod t k q hl hr)
  (hf : ∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n),
    D0.face t k h0 hn ≫ f t = f (t.omit k h0 hn) ≫ W.face t k h0 hn)

theorem eqToHom_f {s s' : FlowTriple P} (h : s = s') :
    eqToHom (congrArg D0.obj h) ≫ f s' = f s ≫ eqToHom (congrArg W.obj h) := by
  subst h
  simp

include hp in
theorem prodMap_nat {T A B : FlowTriple P} (d : ProdDatum T A B) :
    D0.prodMap d ≫ f T = (f A ⊗ f B) ≫ W.toFModuleData.prodMap d := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  simp only [FModuleData.prodMap, eqToHom_refl, tensor_id, Category.id_comp]
  exact hp T k q hl hr

include hf in
theorem faceMap_nat {T X : FlowTriple P} (d : FaceDatum T X) :
    D0.faceMap d ≫ f T = f X ≫ W.toFModuleData.faceMap d := by
  obtain ⟨k, h0, hn, rfl⟩ := d
  simp only [FModuleData.faceMap, eqToHom_refl, Category.id_comp]
  exact hf T k h0 hn

variable [∀ t, Mono (f t)]

/-- A family of subobjects stable under the product and face maps is an F-module. -/
def subFModule : FModule TopCat.{0} P where
  toFModuleData := D0
  assoc := by
    intro T T1 T2 A B E d1 d2 d3 d4
    rw [← cancel_mono (f T)]
    simp only [Category.assoc]
    have e1 : (D0.prodMap d1 ▷ D0.obj E) ≫ (f T1 ⊗ f E) =
        ((f A ⊗ f B) ⊗ f E) ≫ (W.toFModuleData.prodMap d1 ▷ W.obj E) := by
      rw [← tensorHom_id, ← tensorHom_id, ← tensor_comp, ← tensor_comp,
        prodMap_nat D0 W f hp d1, Category.id_comp, Category.comp_id]
    have e2 : (D0.obj A ◁ D0.prodMap d3) ≫ (f A ⊗ f T2) =
        (f A ⊗ (f B ⊗ f E)) ≫ (W.obj A ◁ W.toFModuleData.prodMap d3) := by
      rw [← id_tensorHom, ← id_tensorHom, ← tensor_comp, ← tensor_comp,
        prodMap_nat D0 W f hp d3, Category.id_comp, Category.comp_id]
    rw [prodMap_nat D0 W f hp d2, prodMap_nat D0 W f hp d4, reassoc_of% e1, reassoc_of% e2,
      W.assoc d1 d2 d3 d4, associator_naturality_assoc]
  face_face := by
    intro T X Y V a b c d h1 h2 h3
    rw [← cancel_mono (f T)]
    simp only [Category.assoc]
    rw [faceMap_nat D0 W f hf a, faceMap_nat D0 W f hf b,
      reassoc_of% (faceMap_nat D0 W f hf c), reassoc_of% (faceMap_nat D0 W f hf d),
      W.face_face a b c d h1 h2 h3]
  prod_face_left := by
    intro T A B A' T' d e d' e' h1 h2
    rw [← cancel_mono (f T)]
    simp only [Category.assoc]
    have e3 : (D0.faceMap e ▷ D0.obj B) ≫ (f A ⊗ f B) =
        (f A' ⊗ f B) ≫ (W.toFModuleData.faceMap e ▷ W.obj B) := by
      rw [← tensorHom_id, ← tensorHom_id, ← tensor_comp, ← tensor_comp,
        faceMap_nat D0 W f hf e, Category.id_comp, Category.comp_id]
    rw [prodMap_nat D0 W f hp d, faceMap_nat D0 W f hf e', reassoc_of% e3,
      reassoc_of% (prodMap_nat D0 W f hp d'), W.prod_face_left d e d' e' h1 h2]
  prod_face_right := by
    intro T A B B' T' d e d' e' h1 h2
    rw [← cancel_mono (f T)]
    simp only [Category.assoc]
    have e3 : (D0.obj A ◁ D0.faceMap e) ≫ (f A ⊗ f B) =
        (f A ⊗ f B') ≫ (W.obj A ◁ W.toFModuleData.faceMap e) := by
      rw [← id_tensorHom, ← id_tensorHom, ← tensor_comp, ← tensor_comp,
        faceMap_nat D0 W f hf e, Category.id_comp, Category.comp_id]
    rw [prodMap_nat D0 W f hp d, faceMap_nat D0 W f hf e', reassoc_of% e3,
      reassoc_of% (prodMap_nat D0 W f hp d'), W.prod_face_right d e d' e' h1 h2]

/-- The componentwise inclusion of a tensor word. -/
def tfm {t : FlowTriple P} (a : FlowFactors t) :
    (subFModule D0 W f hp hf).tensorFactors a ⟶ W.tensorFactors a :=
  tensorFamMap a.m (X := fun i => D0.obj (a.factor i)) (Y := fun i => W.obj (a.factor i))
    (fun i => f (a.factor i))

theorem productComponent_nat {t : FlowTriple P} {a b : FlowFactors t} {c : Coarsens a b}
    {h : c.IsProd} (p : c.ProductPosition h) (i : Fin b.m) :
    (subFModule D0 W f hp hf).productComponent p i ≫ f (b.factor i) =
      pairMap (X := fun j : Fin (b.m + 1) => D0.obj (a.factor (j.cast h.1)))
        (Y := fun j : Fin (b.m + 1) => W.obj (a.factor (j.cast h.1)))
        (fun j => f (a.factor (j.cast h.1))) p.slot i ≫ W.productComponent p i := by
  rcases lt_trichotomy i p.slot with hi | hi | hi
  · rw [prodComp_lt (subFModule D0 W f hp hf) p hi, prodComp_lt W p hi, pairMap_lt _ hi]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← eqToHom_f D0 W f (p.before i hi).symm]
    exact (eqToHom_trans_assoc _ _ _).symm
  · subst hi
    rw [prodComp_slot (subFModule D0 W f hp hf) p, prodComp_slot W p, pairMap_eq]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    congr 1
    exact prodMap_nat D0 W f hp p.datum
  · rw [prodComp_gt (subFModule D0 W f hp hf) p hi, prodComp_gt W p hi, pairMap_gt _ hi]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← eqToHom_f D0 W f (p.after i hi).symm]
    exact (eqToHom_trans_assoc _ _ _).symm

theorem faceComponent_nat {t : FlowTriple P} {a b : FlowFactors t} {c : Coarsens a b}
    {h : c.IsFace} (p : c.FacePosition h) (i : Fin b.m) :
    (subFModule D0 W f hp hf).faceComponent p i ≫ f (b.factor i) =
      f (a.factor (i.cast h.1)) ≫ W.faceComponent p i := by
  by_cases hi : i = p.slot
  · subst hi
    rw [faceComp_slot (subFModule D0 W f hp hf) p, faceComp_slot W p]
    exact faceMap_nat D0 W f hf p.datum
  · rw [faceComp_off (subFModule D0 W f hp hf) p hi, faceComp_off W p hi]
    exact eqToHom_f D0 W f (p.other i hi).symm

theorem elemStep_nat {t : FlowTriple P} {a b : FlowFactors t} (c : Coarsens a b)
    (hc : c.IsProd ∨ c.IsFace) :
    (subFModule D0 W f hp hf).elemStep c hc ≫ tfm D0 W f hp hf b =
      tfm D0 W f hp hf a ≫ W.elemStep c hc := by
  by_cases hP : c.IsProd
  · set p := c.productPosition hP
    rw [(subFModule D0 W f hp hf).elemStep_prod hc p, W.elemStep_prod hc p]
    have key := diamond_pair p.slot
      (X := fun j : Fin (b.m + 1) => D0.obj (a.factor (j.cast hP.1)))
      (Y := fun j : Fin (b.m + 1) => W.obj (a.factor (j.cast hP.1)))
      (Z := fun i => D0.obj (b.factor i)) (V := fun i => W.obj (b.factor i))
      ((subFModule D0 W f hp hf).productComponent p) (fun i => f (b.factor i))
      (fun j => f (a.factor (j.cast hP.1))) (W.productComponent p)
      (productComponent_nat D0 W f hp hf p)
    have hcast := tensorFam_cast_natural hP.1 (X := fun j => D0.obj (a.factor j))
      (Y := fun j => W.obj (a.factor j)) (fun j => f (a.factor j))
    unfold FModule.productStep tfm
    dsimp only
    simp only [Category.assoc] at key ⊢
    rw [reassoc_of% hcast]
    exact congrArg _ key
  · have hF : c.IsFace := hc.resolve_left hP
    set p := c.facePosition hF
    rw [(subFModule D0 W f hp hf).elemStep_face hc p, W.elemStep_face hc p]
    have hcast := tensorFam_cast_natural hF.1 (X := fun j => D0.obj (a.factor j))
      (Y := fun j => W.obj (a.factor j)) (fun j => f (a.factor j))
    have key : tensorFamMap b.m (X := fun j => D0.obj (a.factor (j.cast hF.1)))
          (Y := fun i => D0.obj (b.factor i)) ((subFModule D0 W f hp hf).faceComponent p) ≫
          tensorFamMap b.m (X := fun i => D0.obj (b.factor i))
            (Y := fun i => W.obj (b.factor i)) (fun i => f (b.factor i)) =
        tensorFamMap b.m (X := fun j => D0.obj (a.factor (j.cast hF.1)))
          (Y := fun j => W.obj (a.factor (j.cast hF.1))) (fun j => f (a.factor (j.cast hF.1))) ≫
          tensorFamMap b.m (X := fun j => W.obj (a.factor (j.cast hF.1)))
            (Y := fun i => W.obj (b.factor i)) (W.faceComponent p) := by
      rw [tensorFamMap_comp, tensorFamMap_comp]
      exact congrArg _ (funext (faceComponent_nat D0 W f hp hf p))
    unfold FModule.faceStep tfm
    simp only [Category.assoc]
    rw [reassoc_of% hcast]
    exact congrArg _ key

theorem compose_nat {t : FlowTriple P} (a : FlowFactors t) :
    (subFModule D0 W f hp hf).compose a ≫ f t = tfm D0 W f hp hf a ≫ W.compose a := by
  by_cases h0 : a.codim = 0
  · have e := (FlowFactors.codim_eq_zero_iff a).1 h0
    subst e
    rw [(subFModule D0 W f hp hf).compose_top, W.compose_top]
    have e1 : tfm D0 W f hp hf (FlowFactors.top t) =
        (𝟙_ TopCat.{0}) ◁ f ((FlowFactors.top t).factor (Fin.last 0)) := by
      rw [← id_tensorHom]
      rfl
    rw [e1, Category.assoc, eqToHom_f D0 W f (FlowFactors.top_factor t (Fin.last 0))]
    exact (leftUnitor_naturality_assoc (f ((FlowFactors.top t).factor (Fin.last 0))) _).symm
  · obtain ⟨b, c, hc⟩ := a.exists_elementary h0
    have := c.codim_elementary hc
    rw [← (subFModule D0 W f hp hf).elemStep_compose c hc, ← W.elemStep_compose c hc,
      Category.assoc, compose_nat b, ← Category.assoc, elemStep_nat D0 W f hp hf c hc,
      Category.assoc]
termination_by a.codim
decreasing_by omega

/-! ### The product and face maps reflect the subobjects -/

variable
  (hrp : ∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q),
    Reflects (f (t.left k q hl) ⊗ f (t.right k q hr)) (f t) (W.prod t k q hl hr))
  (hrf : ∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n),
    Reflects (f (t.omit k h0 hn)) (f t) (W.face t k h0 hn))

omit [∀ t, Mono (f t)] in
include hrp in
theorem prodMap_reflects {T A B : FlowTriple P} (d : ProdDatum T A B) :
    Reflects (f A ⊗ f B) (f T) (W.toFModuleData.prodMap d) := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  simp only [FModuleData.prodMap, eqToHom_refl, tensor_id, Category.id_comp]
  exact hrp T k q hl hr

omit [∀ t, Mono (f t)] in
include hrf in
theorem faceMap_reflects {T X : FlowTriple P} (d : FaceDatum T X) :
    Reflects (f X) (f T) (W.toFModuleData.faceMap d) := by
  obtain ⟨k, h0, hn, rfl⟩ := d
  simp only [FModuleData.faceMap, eqToHom_refl, Category.id_comp]
  exact hrf T k h0 hn

omit [∀ t, Mono (f t)] in
theorem eqToHom_f_reflects {s s' : FlowTriple P} (h : s = s') :
    Reflects (f s) (f s') (eqToHom (congrArg W.obj h)) :=
  Reflects.of_isIso (eqToHom (congrArg D0.obj h)) (eqToHom_f D0 W f h)

include hp hf hrp in
theorem productComponent_reflects {t : FlowTriple P} {a b : FlowFactors t} {c : Coarsens a b}
    {h : c.IsProd} (p : c.ProductPosition h) (i : Fin b.m) :
    Reflects (pairMap (X := fun j : Fin (b.m + 1) => D0.obj (a.factor (j.cast h.1)))
        (Y := fun j : Fin (b.m + 1) => W.obj (a.factor (j.cast h.1)))
        (fun j => f (a.factor (j.cast h.1))) p.slot i) (f (b.factor i))
      (W.productComponent p i) := by
  rcases lt_trichotomy i p.slot with hi | hi | hi
  · haveI : IsIso ((subFModule D0 W f hp hf).productComponent p i) := by
      rw [prodComp_lt (subFModule D0 W f hp hf) p hi]; infer_instance
    haveI : IsIso (W.productComponent p i) := by
      rw [prodComp_lt W p hi]; infer_instance
    exact Reflects.of_isIso ((subFModule D0 W f hp hf).productComponent p i)
      (productComponent_nat D0 W f hp hf p i)
  · subst hi
    rw [prodComp_slot W p]
    refine Reflects.comp (β := f (a.factor (p.slot.castSucc.cast h.1)) ⊗
      f (a.factor (p.slot.succ.cast h.1))) ?_ (prodMap_reflects D0 W f hrp p.datum)
    exact Reflects.of_isIso (eqToHom (pairFam_eq
      (fun j : Fin (b.m + 1) => D0.obj (a.factor (j.cast h.1))) p.slot)) (by
        rw [pairMap_eq]; simp)
  · haveI : IsIso ((subFModule D0 W f hp hf).productComponent p i) := by
      rw [prodComp_gt (subFModule D0 W f hp hf) p hi]; infer_instance
    haveI : IsIso (W.productComponent p i) := by
      rw [prodComp_gt W p hi]; infer_instance
    exact Reflects.of_isIso ((subFModule D0 W f hp hf).productComponent p i)
      (productComponent_nat D0 W f hp hf p i)

include hp hf hrp hrf in
theorem elemStep_reflects {t : FlowTriple P} {a b : FlowFactors t} (c : Coarsens a b)
    (hc : c.IsProd ∨ c.IsFace) :
    Reflects (tfm D0 W f hp hf a) (tfm D0 W f hp hf b) (W.elemStep c hc) := by
  by_cases hP : c.IsProd
  · set p := c.productPosition hP
    rw [W.elemStep_prod hc p]
    unfold FModule.productStep
    dsimp only
    have h1 : Reflects (tfm D0 W f hp hf a)
        (tensorFamMap (b.m + 1) (X := fun j => D0.obj (a.factor (j.cast hP.1)))
          (Y := fun j => W.obj (a.factor (j.cast hP.1))) (fun j => f (a.factor (j.cast hP.1))))
        (eqToHom (tensorFam_cast hP.1 (fun j => W.obj (a.factor j)))) :=
      Reflects.of_isIso (eqToHom (tensorFam_cast hP.1 (fun j => D0.obj (a.factor j))))
        (tensorFam_cast_natural hP.1 (X := fun j => D0.obj (a.factor j))
          (Y := fun j => W.obj (a.factor j)) (fun j => f (a.factor j))).symm
    have h2 : Reflects
        (tensorFamMap (b.m + 1) (X := fun j => D0.obj (a.factor (j.cast hP.1)))
          (Y := fun j => W.obj (a.factor (j.cast hP.1))) (fun j => f (a.factor (j.cast hP.1))))
        (tensorFamMap b.m (pairMap (X := fun j => D0.obj (a.factor (j.cast hP.1)))
          (Y := fun j => W.obj (a.factor (j.cast hP.1)))
          (fun j => f (a.factor (j.cast hP.1))) p.slot))
        (tensorPair b.m (fun j => W.obj (a.factor (j.cast hP.1))) p.slot) := by
      haveI := isIso_tensorPair b.m (fun j => D0.obj (a.factor (j.cast hP.1))) p.slot
      haveI := isIso_tensorPair b.m (fun j => W.obj (a.factor (j.cast hP.1))) p.slot
      exact Reflects.of_isIso (tensorPair b.m (fun j => D0.obj (a.factor (j.cast hP.1))) p.slot)
        (tensorPair_natural b.m (fun j => f (a.factor (j.cast hP.1))) p.slot).symm
    have h3 := Reflects.fam b.m
      (pairMap (X := fun j => D0.obj (a.factor (j.cast hP.1)))
        (Y := fun j => W.obj (a.factor (j.cast hP.1)))
        (fun j => f (a.factor (j.cast hP.1))) p.slot)
      (fun i => f (b.factor i)) (W.productComponent p)
      (productComponent_reflects D0 W f hp hf hrp p)
    exact Reflects.comp h1 (Reflects.comp h2 h3)
  · have hF : c.IsFace := hc.resolve_left hP
    set p := c.facePosition hF
    rw [W.elemStep_face hc p]
    unfold FModule.faceStep
    have h1 : Reflects (tfm D0 W f hp hf a)
        (tensorFamMap b.m (X := fun j => D0.obj (a.factor (j.cast hF.1)))
          (Y := fun j => W.obj (a.factor (j.cast hF.1))) (fun j => f (a.factor (j.cast hF.1))))
        (eqToHom (tensorFam_cast hF.1 (fun j => W.obj (a.factor j)))) :=
      Reflects.of_isIso (eqToHom (tensorFam_cast hF.1 (fun j => D0.obj (a.factor j))))
        (tensorFam_cast_natural hF.1 (X := fun j => D0.obj (a.factor j))
          (Y := fun j => W.obj (a.factor j)) (fun j => f (a.factor j))).symm
    have h3 := Reflects.fam b.m (fun j => f (a.factor (j.cast hF.1))) (fun i => f (b.factor i))
      (W.faceComponent p) (fun i => by
        by_cases hi : i = p.slot
        · subst hi
          rw [faceComp_slot W p]
          exact faceMap_reflects D0 W f hrf p.datum
        · rw [faceComp_off W p hi]
          exact eqToHom_f_reflects D0 W f (p.other i hi).symm)
    exact Reflects.comp h1 h3

include hp hf hrp hrf in
/-- The composition map (7.1.6) of `W` reflects the subobjects. -/
theorem compose_reflects {t : FlowTriple P} (a : FlowFactors t) :
    Reflects (tfm D0 W f hp hf a) (f t) (W.compose a) := by
  by_cases h0 : a.codim = 0
  · have e := (FlowFactors.codim_eq_zero_iff a).1 h0
    subst e
    haveI : IsIso (W.compose (FlowFactors.top t)) := by
      rw [W.compose_top]; exact IsIso.comp_isIso
    haveI : IsIso ((subFModule D0 W f hp hf).compose (FlowFactors.top t)) := by
      rw [(subFModule D0 W f hp hf).compose_top]; exact IsIso.comp_isIso
    exact Reflects.of_isIso ((subFModule D0 W f hp hf).compose (FlowFactors.top t))
      (compose_nat D0 W f hp hf (FlowFactors.top t))
  · obtain ⟨b, c, hc⟩ := a.exists_elementary h0
    have := c.codim_elementary hc
    rw [← W.elemStep_compose c hc]
    exact Reflects.comp (elemStep_reflects D0 W f hp hf hrp hrf c hc) (compose_reflects b)
termination_by a.codim
decreasing_by omega

/-- The spaces of a supported triple are nonempty. -/
theorem nonempty_of_supp {t : FlowTriple P} (h : W.Supp t) : Nonempty ↥(W.obj t) := by
  induction h with
  | nonzero t h =>
    rw [FA.TopCat.isInitialObj_iff, not_isEmpty_iff] at h
    exact h
  | prod t k q hl hr _ _ ih1 ih2 =>
    obtain ⟨x⟩ := ih1
    obtain ⟨y⟩ := ih2
    exact ⟨W.prod t k q hl hr ((FA.TopCat.tensorHomeo _ _).symm (x, y))⟩
  | face t k h0 hn _ ih =>
    obtain ⟨x⟩ := ih
    exact ⟨W.face t k h0 hn x⟩

end Sub

/-! ### The diagram of first pieces -/

section Diagram

variable {Z : FA.SimpBase.{0}} {P : FA.Generators.{0, 0} Z.toSemiBase} {H : Type} [Group H]
  {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H} {A : FA.EquivariantCornerAtlas E}
  {C : CircleFlowStructure E A} (B : ClosedFlowPartition C)

/-- `E₀(σ,p,q) = X₀(σ,p,q)`. -/
abbrev obj0 (t : FlowTriple P) : TopCat.{0} := TopCat.of ↥((B.pieces t).pieceZero)

def val0 {t : FlowTriple P} (x : ↥(obj0 B t)) : ↥(E.X.obj t) := Subtype.val x

theorem val0_mem {t : FlowTriple P} (x : ↥(obj0 B t)) : (B.pieces t).side (val0 B x) = false :=
  x.2

def inc (t : FlowTriple P) : obj0 B t ⟶ E.X.obj t :=
  (⟨fun x => val0 B x, continuous_subtype_val⟩ : C(↥(obj0 B t), ↥(E.X.obj t)))

theorem inc_mono (t : FlowTriple P) : Mono (inc B t) :=
  (TopCat.mono_iff_injective _).2 Subtype.val_injective

def liftZ {Y : TopCat.{0}} {t : FlowTriple P} (g : Y ⟶ E.X.obj t)
    (hg : ∀ y, g y ∈ (B.pieces t).pieceZero) : Y ⟶ obj0 B t :=
  (⟨fun y => ⟨g y, hg y⟩, Continuous.subtype_mk (map_continuous g) hg⟩ : C(↥Y, ↥(obj0 B t)))

theorem inc_tensor (A' B' : FlowTriple P) (z : ↥(obj0 B A' ⊗ obj0 B B')) :
    (inc B A' ⊗ inc B B') z = (FA.TopCat.tensorHomeo (E.X.obj A') (E.X.obj B')).symm
      (val0 B (FA.TopCat.tensorHomeo (obj0 B A') (obj0 B B') z).1,
        val0 B (FA.TopCat.tensorHomeo (obj0 B A') (obj0 B B') z).2) := by
  apply (FA.TopCat.tensorHomeo (E.X.obj A') (E.X.obj B')).injective
  rw [Homeomorph.apply_symm_apply, tensorHomeo_map]
  rfl

theorem inc_tensor_symm (A' B' : FlowTriple P) (x : ↥(obj0 B A')) (y : ↥(obj0 B B')) :
    (inc B A' ⊗ inc B B') ((FA.TopCat.tensorHomeo (obj0 B A') (obj0 B B')).symm (x, y)) =
      (FA.TopCat.tensorHomeo (E.X.obj A') (E.X.obj B')).symm (val0 B x, val0 B y) := by
  rw [inc_tensor, Homeomorph.apply_symm_apply]

/-- The product and face maps of `E₀`, (8.7.37) and (8.7.41). -/
def data0 : FModuleData TopCat.{0} P where
  obj t := obj0 B t
  prod t k q hl hr :=
    liftZ B ((inc B (t.left k q hl) ⊗ inc B (t.right k q hr)) ≫ E.X.prod t k q hl hr)
      (fun z => by
        change E.X.prod t k q hl hr ((inc B (t.left k q hl) ⊗ inc B (t.right k q hr)) z) ∈
          (B.pieces t).pieceZero
        rw [inc_tensor]
        exact B.prod_mem_pieceZero t k q hl hr (val0_mem B _) (val0_mem B _))
  face t k h0 hn :=
    liftZ B (inc B (t.omit k h0 hn) ≫ E.X.face t k h0 hn)
      (fun y => (B.face_mem_pieceZero_iff t k h0 hn (val0 B y)).2 (val0_mem B y))

theorem data0_hp (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.toSemiBase.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q) :
    (data0 B).prod t k q hl hr ≫ inc B t =
      (inc B (t.left k q hl) ⊗ inc B (t.right k q hr)) ≫ E.X.prod t k q hl hr := rfl

theorem data0_hf (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n) :
    (data0 B).face t k h0 hn ≫ inc B t = inc B (t.omit k h0 hn) ≫ E.X.face t k h0 hn := rfl

instance mono0 (t : FlowTriple P) :
    @Mono TopCat.{0} _ ((data0 B).obj t) (E.X.obj t) (inc B t) := inc_mono B t

theorem data0_hrp (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.toSemiBase.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q) :
    Reflects (inc B (t.left k q hl) ⊗ inc B (t.right k q hr)) (inc B t)
      (E.X.prod t k q hl hr) := by
  rintro z ⟨y, hy⟩
  have h : (B.pieces t).side (E.X.prod t k q hl hr z) = false := by
    rw [← hy]; exact val0_mem B y
  let w := FA.TopCat.tensorHomeo (E.X.obj (t.left k q hl)) (E.X.obj (t.right k q hr)) z
  have hz : (FA.TopCat.tensorHomeo (E.X.obj (t.left k q hl)) (E.X.obj (t.right k q hr))).symm
      (w.1, w.2) = z := Homeomorph.symm_apply_apply _ z
  have h' : ((B.pieces (t.left k q hl)).side w.1 || (B.pieces (t.right k q hr)).side w.2) =
      false := by
    refine (B.productRules t k q hl hr w.1 w.2).symm.trans ?_
    change (B.pieces t).side (E.X.prod t k q hl hr
      ((FA.TopCat.tensorHomeo (E.X.obj (t.left k q hl)) (E.X.obj (t.right k q hr))).symm
        (w.1, w.2))) = false
    rw [hz]
    exact h
  obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.1 h'
  refine ⟨(FA.TopCat.tensorHomeo (obj0 B (t.left k q hl)) (obj0 B (t.right k q hr))).symm
    (⟨w.1, h1⟩, ⟨w.2, h2⟩), ?_⟩
  rw [inc_tensor_symm]
  exact hz

theorem data0_hrf (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n) :
    Reflects (inc B (t.omit k h0 hn)) (inc B t) (E.X.face t k h0 hn) := by
  rintro z ⟨y, hy⟩
  have h : E.X.face t k h0 hn z ∈ (B.pieces t).pieceZero := by
    rw [← hy]; exact val0_mem B y
  exact ⟨⟨z, (B.face_mem_pieceZero_iff t k h0 hn z).1 h⟩, rfl⟩

/-- The F-module of first pieces. -/
def X0 : FModule TopCat.{0} P :=
  subFModule (data0 B) E.X (inc B) (data0_hp B) (data0_hf B)

theorem supp_of_supp0 {t : FlowTriple P} (h : (X0 B).Supp t) : E.X.Supp t := by
  induction h with
  | nonzero t h =>
    refine .nonzero t fun hi => h ?_
    rw [FA.TopCat.isInitialObj_iff] at hi ⊢
    exact ⟨fun x => hi.false (val0 B x)⟩
  | prod t k q hl hr _ _ ih1 ih2 => exact .prod t k q hl hr ih1 ih2
  | face t k h0 hn _ ih => exact .face t k h0 hn ih

/-- `S_{E₀} → S_E`. -/
def up {t : FlowTriple P} (s : (X0 B).Strata t) : E.X.Strata t :=
  ⟨s.1, fun i => supp_of_supp0 B (s.2 i)⟩

theorem up_injective {t : FlowTriple P} : Function.Injective (up B (t := t)) := by
  intro s s' h
  exact Subtype.ext (congrArg (fun u : E.X.Strata t => u.1) h)

theorem compose0_val {t : FlowTriple P} (a : FlowFactors t) (z : ↥((X0 B).tensorFactors a)) :
    val0 B ((X0 B).compose a z) =
      E.X.compose a (tfm (data0 B) E.X (inc B) (data0_hp B) (data0_hf B) a z) :=
  ConcreteCategory.congr_hom
    (compose_nat (data0 B) E.X (inc B) (data0_hp B) (data0_hf B) a) z

theorem reflect0 {t : FlowTriple P} (a : FlowFactors t) :
    Reflects (tfm (data0 B) E.X (inc B) (data0_hp B) (data0_hf B) a) (inc B t)
      (E.X.compose a) :=
  compose_reflects (data0 B) E.X (inc B) (data0_hp B) (data0_hf B) (data0_hrp B)
    (data0_hrf B) a

/-- If a point of `X₀` lies in the closed stratum of `w`, then `w` is a stratum of `E₀`. -/
theorem supp_of_mem {t : FlowTriple P} (x : ↥(obj0 B t)) (w : E.X.Strata t)
    (h : (E.stratification t).level (val0 B x) ≤ w) :
    ∀ i : Fin w.1.m, (X0 B).Supp (w.1.factor i) := by
  obtain ⟨e, he⟩ := E.stratumHomeo t w
  let y := e.symm ⟨val0 B x, h⟩
  have hy : E.X.compose w.1 y = val0 B x := by
    have h1 : (e y).1 = E.X.compose w.1 y := he y
    rw [← h1]
    simp [y]
  obtain ⟨z, _⟩ := reflect0 B w.1 y ⟨x, hy.symm⟩
  intro i
  refine .nonzero _ ?_
  rw [FA.TopCat.isInitialObj_iff, not_isEmpty_iff]
  exact nonempty_factors w.1.m _ z i

def level0 {t : FlowTriple P} (x : ↥(obj0 B t)) : (X0 B).Strata t :=
  ⟨((E.stratification t).level (val0 B x)).1, supp_of_mem B x _ le_rfl⟩

theorem exists_point {t : FlowTriple P} (s : (X0 B).Strata t) :
    ∃ x : ↥(obj0 B t), (E.stratification t).level (val0 B x) ≤ up B s := by
  obtain ⟨z⟩ := nonempty_tensorFam s.1.m (fun i => (X0 B).obj (s.1.factor i))
    (fun i => nonempty_of_supp (X0 B) (s.2 i))
  refine ⟨(X0 B).compose s.1 z, ?_⟩
  obtain ⟨e, he⟩ := E.stratumHomeo t (up B s)
  let w := tfm (data0 B) E.X (inc B) (data0_hp B) (data0_hf B) s.1 z
  have h2 : (E.stratification t).level (e w).1 ≤ up B s := (e w).2
  have h3 : (e w).1 = E.X.compose s.1 w := he w
  rw [h3] at h2
  rw [compose0_val]
  exact h2

def stratification0 (t : FlowTriple P) :
    VA.Stratification ↥((X0 B).obj t) ((X0 B).Strata t) where
  level x := level0 B x
  upper_open s := ((E.stratification t).upper_open (up B s)).preimage continuous_subtype_val
  boundary := {s | 0 < s.codim}
  boundary_downward := fun _ _ h ht => lt_of_lt_of_le ht (FA.FModule.Strata.codim_antitone h)
  dim s := P.grade (Z.toSemiBase.lastVertex t.σ) t.q - P.grade (Z.toSemiBase.vertex t.σ) t.p
    + (t.n : ℤ) - 1 - (s.codim : ℤ)

theorem stratumHomeo0 (t : FlowTriple P) (s : (X0 B).Strata t) :
    ∃ e : Homeomorph ↥((X0 B).tensorFactors s.1) ↥(VA.closedStratum (stratification0 B t) s),
      ∀ x, (e x : ↥((X0 B).obj t)) = (X0 B).compose s.1 x := by
  obtain ⟨e, he⟩ := E.stratumHomeo t (up B s)
  let T := tfm (data0 B) E.X (inc B) (data0_hp B) (data0_hf B) s.1
  have he' : ∀ w, (e w).1 = E.X.compose s.1 w := fun w => he w
  have hT : IsEmbedding T :=
    isEmbedding_tensorFamMap s.1.m (X := fun i => (data0 B).obj (s.1.factor i))
      (Y := fun i => E.X.obj (s.1.factor i)) (fun i => inc B (s.1.factor i))
      (fun _ => IsEmbedding.subtypeVal)
  have hmem : ∀ z, level0 B ((X0 B).compose s.1 z) ≤ s := by
    intro z
    have h2 : (E.stratification t).level (e (T z)).1 ≤ up B s := (e (T z)).2
    rw [he', ← compose0_val] at h2
    exact h2
  let g : ↥((X0 B).tensorFactors s.1) → ↥(VA.closedStratum (stratification0 B t) s) :=
    fun z => ⟨(X0 B).compose s.1 z, hmem z⟩
  have hg : Continuous g := Continuous.subtype_mk (map_continuous ((X0 B).compose s.1)) hmem
  have hv : Continuous (fun y : ↥(VA.closedStratum (stratification0 B t) s) => val0 B y.1) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hcomp : (fun y : ↥(VA.closedStratum (stratification0 B t) s) => val0 B y.1) ∘ g =
      (fun y => y.1) ∘ e ∘ T := by
    funext z
    exact (compose0_val B s.1 z).trans (he' (T z)).symm
  have hind : IsInducing g := by
    refine IsInducing.of_comp hg hv ?_
    rw [hcomp]
    exact (IsEmbedding.subtypeVal.comp (e.isEmbedding.comp hT)).isInducing
  have hinj : Function.Injective g := by
    intro z z' h
    have h1 := congrFun hcomp z
    have h2 := congrFun hcomp z'
    have h3 : val0 B (g z).1 = val0 B (g z').1 := by rw [h]
    exact hT.injective (e.injective (Subtype.ext (h1.symm.trans (h3.trans h2))))
  have hsurj : Function.Surjective g := by
    rintro ⟨y, hy⟩
    have hy' : (E.stratification t).level (val0 B y) ≤ up B s := hy
    let w := e.symm ⟨val0 B y, hy'⟩
    have hw : E.X.compose s.1 w = val0 B y := by
      rw [← he']
      simp [w]
    obtain ⟨z, hz⟩ := reflect0 B s.1 w ⟨y, hw.symm⟩
    refine ⟨z, Subtype.ext (Subtype.ext ?_)⟩
    change val0 B ((X0 B).compose s.1 z) = val0 B y
    rw [compose0_val]
    change E.X.compose s.1 (T z) = val0 B y
    change T z = w at hz
    rw [hz]
    exact hw
  exact ⟨Equiv.toHomeomorphOfIsInducing (Equiv.ofBijective g ⟨hinj, hsurj⟩) hind, fun _ => rfl⟩

theorem space0_nonempty (n : ℕ) (σ : Z.toSemiBase.cell n) (p : P.gen (Z.toSemiBase.vertex σ))
    (q : P.gen (Z.toSemiBase.lastVertex σ)) (h : Nonempty ((X0 B).space σ p q)) :
    Nonempty (E.X.space σ p q) := by
  unfold FA.FModule.space at h ⊢
  split_ifs at h ⊢ with hc
  · exact h.map (val0 B)
  · exact h

def flow0 : FA.FlowCategoryDiagram Z.toSemiBase P where
  X := X0 B
  compactSpace t := by
    haveI := E.compactSpace t
    exact isCompact_iff_compactSpace.1 (B.pieces t).closed_zero.isCompact
  t2Space t := by
    haveI := E.t2Space t
    change T2Space ↥((B.pieces t).pieceZero)
    infer_instance
  strataFinite t := by
    haveI := E.strataFinite t
    exact Finite.of_injective (up B (t := t)) (up_injective B)
  stratification := stratification0 B
  stratification_boundary _ := rfl
  stratification_dim _ _ := rfl
  stratumHomeo := stratumHomeo0 B
  level_face t k h0 hn x :=
    Subtype.ext (congrArg (fun u : E.X.Strata t => u.1) (E.level_face t k h0 hn (val0 B x)))
  level_prod t k q hl hr x y :=
    Subtype.ext
      ((congrArg (fun z => ((E.stratification t).level (E.X.prod t k q hl hr z)).1)
        (inc_tensor_symm B _ _ x y)).trans
      (congrArg (fun u : E.X.Strata t => u.1)
        (E.level_prod t k q hl hr (val0 B x) (val0 B y))))
  finiteness n σ := by
    refine ⟨fun p M => ((E.finiteness n σ).1 p M).subset
      (fun q hq => ⟨space0_nonempty B n σ p q hq.1, hq.2⟩), ?_⟩
    obtain ⟨L, hL⟩ := (E.finiteness n σ).2
    exact ⟨L, fun p q h => hL p q (space0_nonempty B n σ p q h)⟩

/-! ### The action of `H` -/

def act0 (g : H) (t : FlowTriple P) (x : ↥(obj0 B t)) : ↥(obj0 B (E.gen.triple g t)) :=
  ⟨E.act g t (val0 B x), (B.HInvariant g t (val0 B x)).trans (val0_mem B x)⟩

theorem val0_cast {s t : FlowTriple P} (h : s = t) (x : ↥(obj0 B s)) :
    val0 B (cast (congrArg (fun t : FlowTriple P => ↥(obj0 B t)) h) x) =
      cast (congrArg (fun t : FlowTriple P => ↥(E.X.obj t)) h) (val0 B x) := by
  subst h
  rfl

theorem face0_val {T X' : FlowTriple P} (d : FaceDatum T X') (x : ↥(obj0 B X')) :
    val0 B ((data0 B).faceMap d x) = E.X.toFModuleData.faceMap d (val0 B x) :=
  ConcreteCategory.congr_hom
    (faceMap_nat (data0 B) E.X (inc B) (data0_hf B) d) x

theorem prod0_val {T A' B' : FlowTriple P} (d : ProdDatum T A' B') (x : ↥(obj0 B A'))
    (y : ↥(obj0 B B')) :
    val0 B ((data0 B).prodMap d ((FA.TopCat.tensorHomeo (obj0 B A') (obj0 B B')).symm (x, y))) =
      E.X.toFModuleData.prodMap d
        ((FA.TopCat.tensorHomeo (E.X.obj A') (E.X.obj B')).symm (val0 B x, val0 B y)) := by
  have h : val0 B ((data0 B).prodMap d
        ((FA.TopCat.tensorHomeo (obj0 B A') (obj0 B B')).symm (x, y))) =
      E.X.toFModuleData.prodMap d ((inc B A' ⊗ inc B B')
        ((FA.TopCat.tensorHomeo (obj0 B A') (obj0 B B')).symm (x, y))) :=
    ConcreteCategory.congr_hom
      (prodMap_nat (data0 B) E.X (inc B) (data0_hp B) d)
      ((FA.TopCat.tensorHomeo (obj0 B A') (obj0 B B')).symm (x, y))
  rw [h, inc_tensor_symm]

theorem exists_act (g : H) {t : FlowTriple P} (s : (X0 B).Strata t) :
    ∀ i : Fin (E.strataAct g (up B s)).1.m,
      (X0 B).Supp ((E.strataAct g (up B s)).1.factor i) := by
  obtain ⟨x, hx⟩ := exists_point B s
  refine supp_of_mem B (act0 B g t x) (E.strataAct g (up B s)) ?_
  have h : (E.stratification (E.gen.triple g t)).level (val0 B (act0 B g t x)) =
      E.strataAct g ((E.stratification t).level (val0 B x)) := E.strataAct_level g t (val0 B x)
  rw [h]
  exact E.strataAct_mono g hx

def strataAct0 (g : H) {t : FlowTriple P} (s : (X0 B).Strata t) :
    (X0 B).Strata (E.gen.triple g t) :=
  ⟨(E.strataAct g (up B s)).1, exists_act B g s⟩

theorem up_strataAct0 (g : H) {t : FlowTriple P} (s : (X0 B).Strata t) :
    up B (strataAct0 B g s) = E.strataAct g (up B s) := Subtype.ext rfl

theorem up_cast {s t : FlowTriple P} (h : s = t) (x : (X0 B).Strata s) :
    up B (cast (congrArg (fun t : FlowTriple P => (X0 B).Strata t) h) x) =
      cast (congrArg (fun t : FlowTriple P => E.X.Strata t) h) (up B x) := by
  subst h
  rfl

/-- The localized diagram `E₀`. -/
def E0 : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H :=
  { flow0 B with
    gen := E.gen
    act := act0 B
    act_one := fun t x => Subtype.ext
      ((E.act_one t (val0 B x)).trans (val0_cast B (E.gen.triple_one t).symm x).symm)
    act_mul := fun g h t x => Subtype.ext
      ((E.act_mul g h t (val0 B x)).trans
        (val0_cast B (E.gen.triple_mul g h t).symm (act0 B g _ (act0 B h t x))).symm)
    act_face := fun g T X' d x => by
      obtain ⟨d', hk, h⟩ := E.act_face g T X' d (val0 B x)
      refine ⟨d', hk, Subtype.ext ?_⟩
      change E.act g T (val0 B ((data0 B).faceMap d x)) =
        val0 B ((data0 B).faceMap d' (act0 B g X' x))
      rw [face0_val, face0_val]
      exact h
    act_prod := fun g T A' B' d x y => by
      obtain ⟨d', hk, hq, h⟩ := E.act_prod g T A' B' d (val0 B x) (val0 B y)
      refine ⟨d', hk, hq, Subtype.ext ?_⟩
      change E.act g T (val0 B ((data0 B).prodMap d
          ((FA.TopCat.tensorHomeo (obj0 B A') (obj0 B B')).symm (x, y)))) =
        val0 B ((data0 B).prodMap d'
          ((FA.TopCat.tensorHomeo (obj0 B (E.gen.triple g A')) (obj0 B (E.gen.triple g B'))).symm
            (act0 B g A' x, act0 B g B' y)))
      rw [prod0_val, prod0_val]
      exact h
    strataAct := fun g _ s => strataAct0 B g s
    strataAct_one := fun {t} s => up_injective B
      ((E.strataAct_one (up B s)).trans (up_cast B (E.gen.triple_one t).symm s).symm)
    strataAct_mul := fun g h {t} s => up_injective B
      ((E.strataAct_mul g h (up B s)).trans
        (up_cast B (E.gen.triple_mul g h t).symm (strataAct0 B g (strataAct0 B h s))).symm)
    strataAct_level := fun g t x => up_injective B (E.strataAct_level g t (val0 B x))
    strataAct_mono := fun g {t} {s s'} h => E.strataAct_mono g (s := up B s) (s' := up B s') h }

/-- The closed inclusion `i : E₀ → E`. -/
def inclusion : ClosedFlowInclusion B (E0 B) where
  gen_eq := rfl
  incl _ := Homeomorph.refl _
  face _ _ _ _ _ := rfl
  prod t k q hl hr x y :=
    congrArg (fun z => E.X.prod t k q hl hr z) (inc_tensor_symm B _ _ x y)
  Hcomm _ _ _ := HEq.rfl
  stratum t := { toFun := up B (t := t), inj' := up_injective B, map_rel_iff' := Iff.rfl }
  stratum_factors _ _ := rfl
  stratum_level _ _ := Subtype.ext rfl
  codim _ _ := rfl

end Diagram

theorem proved : ∀ (Z : FA.SimpBase.{0}) (P : FA.Generators.{0, 0} Z.toSemiBase) (H : Type)
    [Group H] (E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H)
    (A : FA.EquivariantCornerAtlas E) (C : CircleFlowStructure E A) (B : ClosedFlowPartition C),
    ∃ E0 : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H,
      Nonempty (ClosedFlowInclusion B E0) :=
  fun _ _ _ _ _ _ _ B => ⟨E0 B, ⟨inclusion B⟩⟩

end ImplicitAtlas.Full.EQ.CircleClosedInclusion
end
