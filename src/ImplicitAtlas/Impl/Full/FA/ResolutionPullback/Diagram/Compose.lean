import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Diagram.Factors
import ImplicitAtlas.Specs.Full.FA.FModuleCompose
import ImplicitAtlas.Impl.Full.FA.FModuleDiamond.ProdFace.Components

/-!
Pardon (7.1.6) commutes with the pullback of F-modules (Definition 7.1.4): for every choice
(7.1.3)–(7.1.5) over `Y`, the composite of products and faces in `f*W` is the composite in `W`
of the image choice, after the identification of the factors.
-/

noncomputable section

namespace ImplicitAtlas.Full.FA.ResolutionPullback.Diagram

open CategoryTheory MonoidalCategory FlowFactors

universe v u

section Tensor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Transport of one product step across an identification of all objects involved. -/
theorem productWord_transport {n m : ℕ} (e : n + 1 = m) {X Y : Fin m → C} (hXY : X = Y)
    (i : Fin n) {B B' : Fin n → C}
    (φ : ∀ k, pairFam (fun j : Fin (n + 1) => X (j.cast e)) i k ⟶ B k)
    (ψ : ∀ k, pairFam (fun j : Fin (n + 1) => Y (j.cast e)) i k ⟶ B' k)
    (g : ∀ k, B k ⟶ B' k)
    (h : ∀ k, φ k ≫ g k = eqToHom (by rw [hXY]) ≫ ψ k) :
    (eqToHom (tensorFam_cast e X) ≫ tensorPair n (fun j => X (j.cast e)) i ≫ tensorFamMap n φ) ≫
        tensorFamMap n g =
      eqToHom (congrArg (tensorFam m) hXY) ≫
        (eqToHom (tensorFam_cast e Y) ≫ tensorPair n (fun j => Y (j.cast e)) i ≫
          tensorFamMap n ψ) := by
  subst hXY
  have hg : (fun k => φ k ≫ g k) = ψ := funext fun k => by
    rw [h k, eqToHom_refl, Category.id_comp]
  simp only [Category.assoc, tensorFamMap_comp, hg, eqToHom_refl, Category.id_comp]

/-- Transport of one face step across an identification of all objects involved. -/
theorem faceWord_transport {n m : ℕ} (e : n = m) {X Y : Fin m → C} (hXY : X = Y)
    {B B' : Fin n → C} (φ : ∀ k, X (k.cast e) ⟶ B k) (ψ : ∀ k, Y (k.cast e) ⟶ B' k)
    (g : ∀ k, B k ⟶ B' k)
    (h : ∀ k, φ k ≫ g k = eqToHom (by rw [hXY]) ≫ ψ k) :
    (eqToHom (tensorFam_cast e X) ≫ tensorFamMap n (X := fun j => X (j.cast e)) φ) ≫
        tensorFamMap n g =
      eqToHom (congrArg (tensorFam m) hXY) ≫
        (eqToHom (tensorFam_cast e Y) ≫ tensorFamMap n (X := fun j => Y (j.cast e)) ψ) := by
  subst hXY
  have hg : (fun k => φ k ≫ g k) = ψ := funext fun k => by
    rw [h k, eqToHom_refl, Category.id_comp]
  simp only [Category.assoc, tensorFamMap_comp, hg, eqToHom_refl, Category.id_comp]

theorem eqToHom_tensor_trans {A B A' B' X Y : C} (h₁ : X = A ⊗ B) (h₂ : A = A') (h₃ : B = B')
    (h₄ : X = Y) (h₅ : Y = A' ⊗ B') :
    eqToHom h₁ ≫ (eqToHom h₂ ⊗ eqToHom h₃) = eqToHom h₄ ≫ eqToHom h₅ := by
  subst h₂ h₃ h₅
  simp

theorem leftUnitor_transport {X X' Y : C} (hX : X = X') (p : X = Y) (p' : X' = Y)
    (e : 𝟙_ C ⊗ X = 𝟙_ C ⊗ X') :
    (λ_ X).hom ≫ eqToHom p = eqToHom e ≫ (λ_ X').hom ≫ eqToHom p' := by
  subst hX
  simp

end Tensor

/-! ### Transport of decomposition data along equalities of triples -/

section Data

variable {Z : SemiBase} {P : Generators Z}

/-- A product decomposition, renamed along equalities of its three triples. -/
def prodCongr {T A B T' A' B' : FlowTriple P} (hT : T = T') (hA : A = A') (hB : B = B')
    (d : ProdDatum T A B) : ProdDatum T' A' B' :=
  hT ▸ hA ▸ hB ▸ d

theorem prodCongr_k {T A B T' A' B' : FlowTriple P} (hT : T = T') (hA : A = A') (hB : B = B')
    (d : ProdDatum T A B) : (prodCongr hT hA hB d).k.val = d.k.val := by
  subst hT hA hB
  rfl

theorem prodCongr_q {T A B T' A' B' : FlowTriple P} (hT : T = T') (hA : A = A') (hB : B = B')
    (d : ProdDatum T A B) :
    (⟨_, (prodCongr hT hA hB d).q⟩ : P.total) = ⟨_, d.q⟩ := by
  subst hT hA hB
  rfl

/-- A face decomposition, renamed along equalities of its two triples. -/
def faceCongr {T X T' X' : FlowTriple P} (hT : T = T') (hX : X = X') (d : FaceDatum T X) :
    FaceDatum T' X' :=
  hT ▸ hX ▸ d

theorem faceCongr_k {T X T' X' : FlowTriple P} (hT : T = T') (hX : X = X') (d : FaceDatum T X) :
    (faceCongr hT hX d).k.val = d.k.val := by
  subst hT hX
  rfl

end Data

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z)
variable {t : FlowTriple (Generators.pullback f P)}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (W : FModule C P)

/-- The factors of `f*W` at a choice are the factors of `W` at the image choice. -/
theorem factorObj_along (u : FlowFactors t) :
    (fun i => (W.pullback f).obj (u.factor i)) =
      (fun i => W.obj ((alongF f u).factor i) : Fin u.m → C) :=
  funext fun i => congrArg W.obj (factor_along f u i).symm

/-- The identification of the two tensor words (7.1.6). -/
def wordEq (u : FlowFactors t) :
    (W.pullback f).tensorFactors u = W.tensorFactors (alongF f u) :=
  congrArg (tensorFam u.m) (factorObj_along f W u)

section Steps

variable {a b : FlowFactors t} {c : Coarsens a b}

/-- The position of a product step, over `Z`. -/
def alongProd {h : c.IsProd} (p : c.ProductPosition h) :
    (alongC f c).ProductPosition h where
  slot := p.slot
  skip := p.skip
  before i hi := by
    rw [factor_along f b i, factor_along f a]
    exact congrArg (FlowTriple.along f) (p.before i hi)
  after i hi := by
    rw [factor_along f b i, factor_along f a]
    exact congrArg (FlowTriple.along f) (p.after i hi)
  datum := prodCongr (factor_along f b p.slot).symm (factor_along f a _).symm
    (factor_along f a _).symm (p.datum.along f)
  cut := by
    refine (prodCongr_k _ _ _ _).trans ?_
    exact p.cut
  middle := by
    refine (prodCongr_q _ _ _ _).trans ?_
    exact (total_castVertexAt f _ _ _).trans
      ((congrArg (Generators.pullbackTotal f) p.middle).trans (total_castVertexAt f _ _ _).symm)

/-- The position of a face step, over `Z`. -/
def alongFace {h : c.IsFace} (p : c.FacePosition h) : (alongC f c).FacePosition h where
  gap := p.gap
  slot := p.slot
  pos := p.pos
  bound := p.bound
  skip := p.skip
  lo := p.lo
  hi := p.hi
  other j hj := by
    rw [factor_along f b j, factor_along f a]
    exact congrArg (FlowTriple.along f) (p.other j hj)
  datum := faceCongr (factor_along f b p.slot).symm (factor_along f a _).symm (p.datum.along f)
  index := by
    refine (faceCongr_k _ _ _).trans ?_
    exact p.index

theorem productStep_along {h : c.IsProd} (p : c.ProductPosition h) :
    (W.pullback f).productStep p ≫ eqToHom (wordEq f W b) =
      eqToHom (wordEq f W a) ≫ W.productStep (alongProd f p) := by
  have hb : eqToHom (wordEq f W b) =
      tensorFamMap b.m (fun i => eqToHom (congrFun (factorObj_along f W b) i)) :=
    (tensorFamMap_eqToHom _).symm
  rw [hb]
  refine productWord_transport h.1 (factorObj_along f W a) p.slot
    (B := fun i => (W.pullback f).obj (b.factor i))
    (B' := fun i => W.obj ((alongF f b).factor i))
    ((W.pullback f).productComponent p) (W.productComponent (alongProd f p))
    (fun i => eqToHom (congrFun (factorObj_along f W b) i)) (fun i => ?_)
  rcases lt_trichotomy i p.slot with hi | hi | hi
  · rw [ProdFaceDiamond.prodComp_lt (W.pullback f) p hi,
      ProdFaceDiamond.prodComp_lt W (alongProd f p) (i := i) hi]
    simp
  · subst hi
    have e2 : (alongProd f p).slot = p.slot := rfl
    rw [ProdFaceDiamond.prodComp_slot (W.pullback f) p]
    have h2 := ProdFaceDiamond.prodComp_slot W (alongProd f p)
    change W.productComponent (alongProd f p) p.slot = _ at h2
    rw [h2]
    have h3 : (W.pullback f).toFModuleData.prodMap p.datum =
        W.toFModuleData.prodMap (p.datum.along f) :=
      FModuleData.pullback_prodMap f W.toFModuleData p.datum
    rw [h3]
    have key := FModuleData.prodMap_congr W.toFModuleData
      (factor_along f b p.slot).symm (factor_along f a (p.slot.castSucc.cast h.1)).symm
      (factor_along f a (p.slot.succ.cast h.1)).symm (p.datum.along f) (alongProd f p).datum
    rw [Category.assoc]
    refine (congrArg (fun m => eqToHom _ ≫ m) key.symm).trans ?_
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (fun m => m ≫ W.toFModuleData.prodMap (alongProd f p).datum)
      (eqToHom_tensor_trans _ _ _ _ _)
  · rw [ProdFaceDiamond.prodComp_gt (W.pullback f) p hi,
      ProdFaceDiamond.prodComp_gt W (alongProd f p) (i := i) hi]
    simp

theorem faceStep_along {h : c.IsFace} (p : c.FacePosition h) :
    (W.pullback f).faceStep p ≫ eqToHom (wordEq f W b) =
      eqToHom (wordEq f W a) ≫ W.faceStep (alongFace f p) := by
  have hb : eqToHom (wordEq f W b) =
      tensorFamMap b.m (fun i => eqToHom (congrFun (factorObj_along f W b) i)) :=
    (tensorFamMap_eqToHom _).symm
  rw [hb]
  refine faceWord_transport h.1 (factorObj_along f W a)
    (B := fun i => (W.pullback f).obj (b.factor i))
    (B' := fun i => W.obj ((alongF f b).factor i))
    ((W.pullback f).faceComponent p) (W.faceComponent (alongFace f p))
    (fun i => eqToHom (congrFun (factorObj_along f W b) i)) (fun i => ?_)
  by_cases hi : i = p.slot
  · subst hi
    rw [ProdFaceDiamond.faceComp_slot (W.pullback f) p]
    have h2 := ProdFaceDiamond.faceComp_slot W (alongFace f p)
    change W.faceComponent (alongFace f p) p.slot = _ at h2
    rw [h2]
    have h3 : (W.pullback f).toFModuleData.faceMap p.datum =
        W.toFModuleData.faceMap (p.datum.along f) :=
      FModuleData.pullback_faceMap f W.toFModuleData p.datum
    rw [h3]
    exact (FModuleData.faceMap_congr W.toFModuleData
      (factor_along f b p.slot).symm (factor_along f a (p.slot.cast h.1)).symm
      (p.datum.along f) (alongFace f p).datum (faceCongr_k _ _ _).symm).symm
  · rw [ProdFaceDiamond.faceComp_off (W.pullback f) p hi,
      ProdFaceDiamond.faceComp_off W (alongFace f p) (i := i) hi]
    simp

theorem elemStep_along (hc : c.IsProd ∨ c.IsFace) :
    (W.pullback f).elemStep c hc ≫ eqToHom (wordEq f W b) =
      eqToHom (wordEq f W a) ≫ W.elemStep (alongC f c) hc := by
  rcases hc with h | h
  · rw [(W.pullback f).elemStep_prod _ (c.productPosition h),
      W.elemStep_prod _ (alongProd f (c.productPosition h))]
    exact productStep_along f W (c.productPosition h)
  · rw [(W.pullback f).elemStep_face _ (c.facePosition h),
      W.elemStep_face _ (alongFace f (c.facePosition h))]
    exact faceStep_along f W (c.facePosition h)

end Steps

theorem compose_top_along :
    (W.pullback f).compose (FlowFactors.top t) =
      eqToHom (wordEq f W (FlowFactors.top t)) ≫ W.compose (alongF f (FlowFactors.top t)) := by
  have key : ∀ (v : FlowFactors (t.along f)) (_ : v = FlowFactors.top (t.along f))
      (e : (W.pullback f).tensorFactors (FlowFactors.top t) = W.tensorFactors v),
      (W.pullback f).compose (FlowFactors.top t) = eqToHom e ≫ W.compose v := by
    intro v hv e
    subst hv
    rw [(W.pullback f).compose_top, W.compose_top]
    exact leftUnitor_transport
      (congrArg W.obj ((congrArg (FlowTriple.along f) (FlowFactors.top_factor t _)).trans
        (FlowFactors.top_factor (t.along f) _).symm)) _ _ e
  exact key _ (alongF_top f) _

/-- (7.1.6) commutes with pullback. -/
theorem compose_along (u : FlowFactors t) :
    (W.pullback f).compose u = eqToHom (wordEq f W u) ≫ W.compose (alongF f u) := by
  have H : ∀ n : ℕ, ∀ u : FlowFactors t, u.codim = n →
      (W.pullback f).compose u = eqToHom (wordEq f W u) ≫ W.compose (alongF f u) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u hn
      by_cases h0 : u.codim = 0
      · obtain rfl := (FlowFactors.codim_eq_zero_iff u).1 h0
        exact compose_top_along f W
      · obtain ⟨v, c, hc⟩ := u.exists_elementary h0
        have hv : v.codim < n := by
          have := c.codim_elementary hc
          omega
        rw [← (W.pullback f).elemStep_compose c hc, ← W.elemStep_compose (alongC f c) hc,
          ih v.codim hv v rfl, ← Category.assoc, elemStep_along f W hc, Category.assoc]
  exact H _ u rfl

end ImplicitAtlas.Full.FA.ResolutionPullback.Diagram

end
