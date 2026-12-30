import ImplicitAtlas.Specs.Full.FA.ResolutionFundamentalData
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Diagram.Main

/-!
# Pullback of F-modules, cofibrant replacements, and chain systems along `SemiBase.Hom`

Establishes strict composition laws for `FModule.pullback` and `FModule.pullbackHom`,
preservation of `FModule.IsCofibrant` and `FModule.CofibrantReplacement`, and pullback
of `Resolution.ChainSystemData`, together with their strict `HEq` composition laws.
-/

noncomputable section

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Full.FA.ResolutionKan.FaceRestrict

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.ResolutionPullback
open ImplicitAtlas.Full.FA.ResolutionPullback.Diagram
open scoped Classical

section GeneralFModule

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {Z Y X : SemiBase.{0}} {P : Generators.{0, 0} Z}

theorem flowTriple_along_comp (f : SemiBase.Hom Y Z) (g : SemiBase.Hom X Y)
    (t : FlowTriple (Generators.pullback (SemiBase.Hom.comp f g) P)) :
    (FlowTriple.along (P := Generators.pullback f P) g t).along f =
      t.along (SemiBase.Hom.comp f g) := by
  cases t with
  | mk n σ p q hstrict =>
    dsimp only [FlowTriple.along]
    congr 1
    · exact cast_cast _ _ _
    · exact cast_cast _ _ _

theorem fmodule_eq_of_heq {W W' : FModule C P}
    (hobj : W.obj = W'.obj)
    (hprod : ∀ t k q hl hr, HEq (W.prod t k q hl hr) (W'.prod t k q hl hr))
    (hface : ∀ t k h0 hn, HEq (W.face t k h0 hn) (W'.face t k h0 hn)) :
    W = W' := by
  cases W with
  | mk d₁ _ _ _ _ =>
    cases W' with
    | mk d₂ _ _ _ _ =>
      cases d₁
      cases d₂
      dsimp only at hobj hprod hface
      subst hobj
      have hp : _ = _ := funext fun t => funext fun k => funext fun q =>
        funext fun hl => funext fun hr => eq_of_heq (hprod t k q hl hr)
      have hf : _ = _ := funext fun t => funext fun k => funext fun h0 =>
        funext fun hn => eq_of_heq (hface t k h0 hn)
      subst hp hf
      rfl

private theorem prod_eqToHom_heq (W : FModule C P)
    {TL TR T TL' TR' T' TL1 TR1 TL2 TR2 : FlowTriple P}
    (eL : TL = TL') (eR : TR = TR') (eT : T = T')
    (hL1 : TL = TL1) (hR1 : TR = TR1)
    (hL2 : TL' = TL2) (hR2 : TR' = TR2)
    (pL1 : W.obj TL = W.obj TL1) (pR1 : W.obj TR = W.obj TR1)
    (pL2 : W.obj TL' = W.obj TL2) (pR2 : W.obj TR' = W.obj TR2)
    (φ1 : W.obj TL1 ⊗ W.obj TR1 ⟶ W.obj T)
    (φ2 : W.obj TL2 ⊗ W.obj TR2 ⟶ W.obj T')
    (hφ : HEq φ1 φ2) :
    HEq ((eqToHom pL1 ⊗ eqToHom pR1) ≫ φ1)
        ((eqToHom pL2 ⊗ eqToHom pR2) ≫ φ2) := by
  subst eL eR eT hL1 hR1 hL2 hR2
  cases eq_of_heq hφ
  rfl

private theorem face_eqToHom_heq (W : FModule C P)
    {TO T TO' T' TO1 TO2 : FlowTriple P}
    (eO : TO = TO') (eT : T = T')
    (hO1 : TO = TO1) (hO2 : TO' = TO2)
    (pO1 : W.obj TO = W.obj TO1) (pO2 : W.obj TO' = W.obj TO2)
    (φ1 : W.obj TO1 ⟶ W.obj T)
    (φ2 : W.obj TO2 ⟶ W.obj T')
    (hφ : HEq φ1 φ2) :
    HEq (eqToHom pO1 ≫ φ1)
        (eqToHom pO2 ≫ φ2) := by
  subst eO eT hO1 hO2
  cases eq_of_heq hφ
  rfl

private theorem prod_congr_heq (W : FModule C P)
    {T₁ T₂ : FlowTriple P} (eT : T₁ = T₂)
    (k : Fin (T₁.n + 1)) (k' : Fin (T₂.n + 1)) (hk : HEq k k')
    (q₁ : P.gen (Z.vertexAt T₁.σ k)) (q₂ : P.gen (Z.vertexAt T₂.σ k')) (hq : HEq q₁ q₂)
    (hl₁ hr₁ hl₂ hr₂) :
    HEq (W.prod T₁ k q₁ hl₁ hr₁) (W.prod T₂ k' q₂ hl₂ hr₂) := by
  subst eT
  cases eq_of_heq hk
  cases eq_of_heq hq
  rfl

private theorem face_congr_heq (W : FModule C P)
    {T₁ T₂ : FlowTriple P} (eT : T₁ = T₂)
    (k : Fin (T₁.n + 1)) (k' : Fin (T₂.n + 1)) (hk : HEq k k')
    (h0₁ hn₁ h0₂ hn₂) :
    HEq (W.face T₁ k h0₁ hn₁) (W.face T₂ k' h0₂ hn₂) := by
  subst eT
  cases eq_of_heq hk
  rfl

theorem fmodule_pullback_comp (W : FModule C P) (f : SemiBase.Hom Y Z) (g : SemiBase.Hom X Y) :
    (W.pullback f).pullback g = W.pullback (SemiBase.Hom.comp f g) := by
  refine fmodule_eq_of_heq
    (funext fun t => congrArg W.obj (flowTriple_along_comp f g t))
    (fun t k q hl hr => ?_)
    (fun t k h0 hn => ?_)
  · dsimp only [FModule.pullback, FModuleData.pullback]
    rw [← Category.assoc, ← tensor_comp, eqToHom_trans, eqToHom_trans]
    refine prod_eqToHom_heq W
      (flowTriple_along_comp f g (t.left k q hl))
      (flowTriple_along_comp f g (t.right k q hr))
      (flowTriple_along_comp f g t)
      ((congrArg (FlowTriple.along f) (FlowTriple.along_left g t k q hl)).trans
        (FlowTriple.along_left f (t.along g) k _ _))
      ((congrArg (FlowTriple.along f) (FlowTriple.along_right g t k q hr)).trans
        (FlowTriple.along_right f (t.along g) k _ _))
      (FlowTriple.along_left (SemiBase.Hom.comp f g) t k q hl)
      (FlowTriple.along_right (SemiBase.Hom.comp f g) t k q hr)
      _ _ _ _ _ _ ?_
    refine prod_congr_heq W (flowTriple_along_comp f g t) k k HEq.rfl _ _ ?_ _ _ _ _
    exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
  · dsimp only [FModule.pullback, FModuleData.pullback]
    rw [← Category.assoc, eqToHom_trans]
    exact face_eqToHom_heq W
      (flowTriple_along_comp f g (t.omit k h0 hn))
      (flowTriple_along_comp f g t)
      ((congrArg (FlowTriple.along f) (FlowTriple.along_omit g t k h0 hn)).trans
        (FlowTriple.along_omit f (t.along g) k h0 hn))
      (FlowTriple.along_omit (SemiBase.Hom.comp f g) t k h0 hn)
      _ _ _ _
      (face_congr_heq W (flowTriple_along_comp f g t) k k HEq.rfl _ _ _ _)

theorem fmodule_pullbackHom_comp {W W' : FModule C P} (φ : W ⟶ W')
    (f : SemiBase.Hom Y Z) (g : SemiBase.Hom X Y) :
    HEq (FModule.pullbackHom g (FModule.pullbackHom f φ))
      (FModule.pullbackHom (SemiBase.Hom.comp f g) φ) := by
  have hW := fmodule_pullback_comp W f g
  have hW' := fmodule_pullback_comp W' f g
  have key : ∀ {A A' B B' : FModule C (Generators.pullback (SemiBase.Hom.comp f g) P)}
      (hA : A = A') (hB : B = B') (α : A ⟶ B) (β : A' ⟶ B'),
      (∀ t, HEq (α.app t) (β.app t)) → HEq α β := by
    intro A A' B B' hA hB α β h
    subst hA hB
    exact heq_of_eq (FModule.hom_ext fun t => eq_of_heq (h t))
  refine key hW hW' _ _ fun t => ?_
  have hT := flowTriple_along_comp f g t
  exact congr_arg_heq φ.app hT

theorem blockArrow_along (f : SemiBase.Hom Y Z) (W : FModule C P)
    {t : FlowTriple (Generators.pullback f P)} {a b : FlowFactors t}
    (c : FlowFactors.Coarsens a b) :
    (W.pullback f).blockArrow c ≫ eqToHom (wordEq f W b) =
      eqToHom (wordEq f W a) ≫ W.blockArrow (alongC f c) := by
  have hle : a ≤ b := (FlowFactors.le_def a b).mpr ⟨c⟩
  have hrt := (FlowFactors.le_iff_reflTransGen a b).mp hle
  suffices ∀ {x y : FlowFactors t},
      Relation.ReflTransGen
        (fun u v : FlowFactors t => ∃ e : FlowFactors.Coarsens u v, e.IsProd ∨ e.IsFace) x y →
      ∀ (d : FlowFactors.Coarsens x y),
        (W.pullback f).blockArrow d ≫ eqToHom (wordEq f W y) =
          eqToHom (wordEq f W x) ≫ W.blockArrow (alongC f d) from
    this hrt c
  intro x y hr
  induction hr with
  | refl =>
    intro d
    have hd : d = FlowFactors.Coarsens.refl x := d.witness_unique _
    subst hd
    have hca : alongC f (FlowFactors.Coarsens.refl x) = FlowFactors.Coarsens.refl (alongF f x) :=
      (alongC f _).witness_unique _
    rw [hca, FModule.blockArrow_id, FModule.blockArrow_id, Category.id_comp, Category.comp_id]
  | tail hab hbc ih =>
    intro d
    rename_i mid z
    obtain ⟨e, he⟩ := hbc
    have hle1 : x ≤ mid := (FlowFactors.le_iff_reflTransGen x mid).mpr hab
    obtain ⟨c1⟩ := (FlowFactors.le_def x mid).mp hle1
    have hd : d = c1.trans e := d.witness_unique (c1.trans e)
    subst hd
    have hca : alongC f (c1.trans e) = (alongC f c1).trans (alongC f e) :=
      (alongC f _).witness_unique _
    rw [hca, ← ((W.pullback f).blockArrow_laws c1).2 e, ← (W.blockArrow_laws (alongC f c1)).2 (alongC f e),
      FModule.blockArrow_elem (W.pullback f) e he,
      FModule.blockArrow_elem W (alongC f e) he,
      Category.assoc, elemStep_along f W he, ← Category.assoc, ih c1, Category.assoc]

theorem strataMap_along (f : SemiBase.Hom Y Z) (W : FModule C P)
    {t : FlowTriple (Generators.pullback f P)} {s s' : (W.pullback f).Strata t} (h : s ≤ s') :
    FModule.Strata.map h ≫ eqToHom (wordEq f W s'.1) =
      eqToHom (wordEq f W s.1) ≫ FModule.Strata.map ((strataIso f W t).monotone h) := by
  obtain ⟨c⟩ := (FModule.Strata.le_iff (W.pullback f) s s').mp h
  rw [FModule.Strata.map_eq h c,
    FModule.Strata.map_eq ((strataIso f W t).monotone h) (alongC f c)]
  exact blockArrow_along f W c

end GeneralFModule

section CofibrantPullback

variable {R : Type} [CommRing R] {Z Y X : SemiBase.{0}} {P : Generators.{0, 0} Z}

/-- Order isomorphism between boundary strata of `f*W` and `W`. -/
def boundaryOrderIso (f : SemiBase.Hom Y Z) (W : FModule (SuperComplex R) P)
    (t : FlowTriple (Generators.pullback f P)) (h : (W.pullback f).Supp t) :
    FModule.Strata.Boundary (W.pullback f) t h ≃o
      FModule.Strata.Boundary W (t.along f) ((supp_along f W t).1 h) where
  toFun s := ⟨strataIso f W t s.1, fun he => s.2 (by
    apply (strataIso f W t).injective
    exact he.trans (Subtype.ext (alongF_top f).symm))⟩
  invFun s := ⟨(strataIso f W t).symm s.1, fun he => s.2 (by
    have h1 := congrArg (strataIso f W t) he
    rw [OrderIso.apply_symm_apply] at h1
    exact h1.trans (Subtype.ext (alongF_top f)))⟩
  left_inv s := Subtype.ext ((strataIso f W t).symm_apply_apply s.1)
  right_inv s := Subtype.ext ((strataIso f W t).apply_symm_apply s.1)
  map_rel_iff' := (strataIso f W t).le_iff_le

/-- Equivalence between the boundary stratum categories of `f*W` and `W`. -/
def boundaryEquiv (f : SemiBase.Hom Y Z) (W : FModule (SuperComplex R) P)
    (t : FlowTriple (Generators.pullback f P)) (h : (W.pullback f).Supp t) :
    FModule.Strata.Boundary (W.pullback f) t h ≌
      FModule.Strata.Boundary W (t.along f) ((supp_along f W t).1 h) where
  functor := (boundaryOrderIso f W t h).monotone.functor
  inverse := (boundaryOrderIso f W t h).symm.monotone.functor
  unitIso := NatIso.ofComponents
    (fun s => eqToIso ((boundaryOrderIso f W t h).symm_apply_apply s).symm)
    (fun _ => Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents
    (fun s => eqToIso ((boundaryOrderIso f W t h).apply_symm_apply s))
    (fun _ => Subsingleton.elim _ _)
  functor_unitIso_comp _ := Subsingleton.elim _ _

/-- Natural isomorphism identifying `(f*W).boundaryDiagram t h` with the reindexed boundary
diagram of `W` at `t.along f`. -/
def boundaryDiagramIso (f : SemiBase.Hom Y Z) (W : FModule (SuperComplex R) P)
    (t : FlowTriple (Generators.pullback f P)) (h : (W.pullback f).Supp t) :
    (W.pullback f).boundaryDiagram t h ≅
      (boundaryEquiv f W t h).functor ⋙ W.boundaryDiagram (t.along f) ((supp_along f W t).1 h) :=
  NatIso.ofComponents
    (fun s => eqToIso (wordEq f W s.1.1))
    (fun {s s'} g => strataMap_along f W (leOfHom g))

/-- Precomposing a cofibration with an isomorphism yields a cofibration. -/
theorem isCofibration_of_iso_comp {K K' L : SuperComplex R} (e : K' ≅ K) {φ : K ⟶ L}
    (hφ : IsCofibration R φ) : IsCofibration R (e.hom ≫ φ) := by
  intro i
  constructor
  · intro x y hxy
    have h1 := (hφ i).1 (by
      change (φ.f i).hom ((e.hom.f i).hom x) = (φ.f i).hom ((e.hom.f i).hom y)
      exact hxy)
    have h2 := congrArg (fun z => (e.inv.f i).hom z) h1
    have hcancel : ∀ z : K'.X i, (e.inv.f i).hom ((e.hom.f i).hom z) = z := fun z => by
      have hid := congrArg (fun (u : K' ⟶ K') => (u.f i).hom z) e.hom_inv_id
      simpa only [HomologicalComplex.comp_f, ModuleCat.comp_apply,
        HomologicalComplex.id_f, ModuleCat.id_apply] using hid
    dsimp only at h2
    rw [hcancel, hcancel] at h2
    exact h2
  · have hr : LinearMap.range (lmap ((e.hom ≫ φ).f i)) = LinearMap.range (lmap (φ.f i)) := by
      ext z
      simp only [LinearMap.mem_range, lmap, HomologicalComplex.comp_f, ModuleCat.comp_apply]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨(e.hom.f i).hom x, rfl⟩
      · rintro ⟨y, rfl⟩
        refine ⟨(e.inv.f i).hom y, ?_⟩
        have hid := congrArg (fun (u : K ⟶ K) => (u.f i).hom y) e.inv_hom_id
        have hcancel : (e.hom.f i).hom ((e.inv.f i).hom y) = y := by
          simpa only [HomologicalComplex.comp_f, ModuleCat.comp_apply,
            HomologicalComplex.id_f, ModuleCat.id_apply] using hid
        rw [hcancel]
    rw [hr]
    exact (hφ i).2

theorem pullback_isCofibrant (f : SemiBase.Hom Y Z) {W : FModule (SuperComplex R) P}
    (hW : W.IsCofibrant) : (W.pullback f).IsCofibrant where
  obj t := hW.obj (t.along f)
  boundary t h _ := by
    let h' := (supp_along f W t).1 h
    let E := boundaryEquiv f W t h
    let α := boundaryDiagramIso f W t h
    haveI : HasColimit (E.functor ⋙ W.boundaryDiagram (t.along f) h') :=
      hasColimitOfIso α.symm
    haveI : HasColimit (W.boundaryDiagram (t.along f) h') :=
      Functor.Final.hasColimit_of_comp E.functor
    let e1 : colimit ((W.pullback f).boundaryDiagram t h) ≅
        colimit (E.functor ⋙ W.boundaryDiagram (t.along f) h') :=
      HasColimit.isoOfNatIso α
    let e2 : colimit (E.functor ⋙ W.boundaryDiagram (t.along f) h') ≅
        colimit (W.boundaryDiagram (t.along f) h') :=
      Functor.Final.colimitIso E.functor (W.boundaryDiagram (t.along f) h')
    have hfac : (W.pullback f).boundaryMap t h = (e1 ≪≫ e2).hom ≫ W.boundaryMap (t.along f) h' := by
      apply colimit.hom_ext
      intro s
      rw [FModule.ι_boundaryMap]
      simp only [Iso.trans_hom, Category.assoc, e1, e2, HasColimit.isoOfNatIso_ι_hom_assoc,
        Functor.Final.colimitIso_hom]
      erw [colimit.ι_desc_assoc]
      change (W.pullback f).compose s.1.1 =
        eqToHom (wordEq f W s.1.1) ≫
          colimit.ι (W.boundaryDiagram (t.along f) h') (E.functor.obj s) ≫
            W.boundaryMap (t.along f) h'
      rw [FModule.ι_boundaryMap]
      exact compose_along f W s.1.1
    rw [hfac]
    exact isCofibration_of_iso_comp (e1 ≪≫ e2) (hW.boundary (t.along f) h')

/-- Pullback of a cofibrant replacement `Q_W → W` along `f : Y → Z`. -/
def pullbackCofibrantReplacement (f : SemiBase.Hom Y Z) {W : FModule (SuperComplex R) P}
    (r : W.CofibrantReplacement) : (W.pullback f).CofibrantReplacement where
  Q := r.Q.pullback f
  Qcof := pullback_isCofibrant f r.Qcof
  π := FModule.pullbackHom f r.π
  surj t i := r.surj (t.along f) i
  qis t i := r.qis (t.along f) i
  supp t := by
    rw [supp_along f r.Q t, supp_along f W t]
    exact r.supp (t.along f)
  cyl t := r.cyl (t.along f)

theorem pullbackCofibrantReplacement_comp {W : FModule (SuperComplex R) P}
    (r : W.CofibrantReplacement) (f : SemiBase.Hom Y Z) (g : SemiBase.Hom X Y) :
    HEq (pullbackCofibrantReplacement g (pullbackCofibrantReplacement f r))
      (pullbackCofibrantReplacement (SemiBase.Hom.comp f g) r) := by
  have hW := fmodule_pullback_comp W f g
  have hQ := fmodule_pullback_comp r.Q f g
  have hπ := fmodule_pullbackHom_comp r.π f g
  have key : ∀ {A A' : FModule (SuperComplex R) (Generators.pullback (SemiBase.Hom.comp f g) P)}
      (hA : A = A') (r₁ : A.CofibrantReplacement) (r₂ : A'.CofibrantReplacement),
      r₁.Q = r₂.Q → HEq r₁.π r₂.π → HEq r₁ r₂ := by
    intro A A' hA r₁ r₂ hq hp
    subst hA
    cases r₁
    cases r₂
    dsimp only at hq hp
    subst hq
    obtain rfl := eq_of_heq hp
    rfl
  exact key hW _ _ hQ hπ

end CofibrantPullback

section ChainSystemPullback

variable {R : Type} [CommRing R] {Z Y X : SemiBase.{0}} {P : Generators.{0, 0} Z}

/-- Bijection between middle generator indices at `t` and at `t.along f`. -/
def middleIndexEquiv (f : SemiBase.Hom Y Z) (t : FlowTriple (Generators.pullback f P)) (k : ℕ) :
    Resolution.MiddleIndexR t k ≃ Resolution.MiddleIndexR (t.along f) k where
  toFun q := ⟨q.1, castVertexAt f t.σ ⟨k, q.1⟩ q.2⟩
  invFun q := ⟨q.1, cast (congrArg P.gen (f.vertexAt_comm t.σ ⟨k, q.1⟩).symm) q.2⟩
  left_inv q := by
    rcases q with ⟨hk, q⟩
    dsimp only [castVertexAt]
    congr 1
    exact cast_cast _ _ _
  right_inv q := by
    rcases q with ⟨hk, q⟩
    dsimp only [castVertexAt]
    congr 1
    exact cast_cast _ _ _

theorem isMiddleGeneratorR_along (f : SemiBase.Hom Y Z)
    (t : FlowTriple (Generators.pullback f P)) (k : ℕ) (q : Resolution.MiddleIndexR t k) :
    Resolution.IsMiddleGeneratorR (t.along f) k (middleIndexEquiv f t k q) ↔
      Resolution.IsMiddleGeneratorR t k q := by
  have ha : P.action (Z.vertexAt (t.along f).σ ⟨k, q.1⟩) (castVertexAt f t.σ ⟨k, q.1⟩ q.2) =
      (Generators.pullback f P).action (Y.vertexAt t.σ ⟨k, q.1⟩) q.2 := by
    have h := total_castVertexAt f t.σ ⟨k, q.1⟩ q.2
    exact congrArg (fun x : P.total => P.action x.1 x.2) h
  have hp : P.action (Z.vertex (t.along f).σ) (t.along f).p =
      (Generators.pullback f P).action (Y.vertex t.σ) t.p :=
    congrArg (fun x : P.total => P.action x.1 x.2) (FlowTriple.along_p_total f t)
  have hq : P.action (Z.lastVertex (t.along f).σ) (t.along f).q =
      (Generators.pullback f P).action (Y.lastVertex t.σ) t.q :=
    congrArg (fun x : P.total => P.action x.1 x.2) (FlowTriple.along_q_total f t)
  simp only [Resolution.IsMiddleGeneratorR, middleIndexEquiv, Equiv.coe_fn_mk, ha, hp, hq]
  rfl

theorem cochainDegree_along (f : SemiBase.Hom Y Z) (t : FlowTriple (Generators.pullback f P)) :
    FreeResolution.cochainDegree (t.along f) = FreeResolution.cochainDegree t := by
  unfold FreeResolution.cochainDegree FlowTriple.vdim
  have hp : P.grade (Z.vertex (t.along f).σ) (t.along f).p =
      (Generators.pullback f P).grade (Y.vertex t.σ) t.p :=
    congrArg (fun x : P.total => P.grade x.1 x.2) (FlowTriple.along_p_total f t)
  have hq : P.grade (Z.lastVertex (t.along f).σ) (t.along f).q =
      (Generators.pullback f P).grade (Y.lastVertex t.σ) t.q :=
    congrArg (fun x : P.total => P.grade x.1 x.2) (FlowTriple.along_q_total f t)
  rw [hp, hq]
  rfl

private theorem products_transport_aux {W : FModule (SuperComplex R) P}
    {TL TR TL' TR' T : FlowTriple P}
    (eL : TL = TL') (eR : TR = TR')
    {dL dR dT dL' dR' dT' : ℤ}
    (edL : dL = dL') (edR : dR = dR') (edT : dT = dT')
    (hsum : dL + dR = dT + 1) (hsum' : dL' + dR' = dT' + 1)
    (φ : W.obj TL' ⊗ W.obj TR' ⟶ W.obj T)
    (x : (W.obj TL).X dL) (y : (W.obj TR).X dR)
    (x' : (W.obj TL').X dL) (y' : (W.obj TR').X dR)
    (hx : HEq x' x) (hy : HEq y' y) :
    ((W.obj T).XIsoOfEq (congrArg (· + 1) edT)).hom.hom
      ((φ.f (dT + 1)).hom
        (FreeResolution.tensorElem (W.obj TL') (W.obj TR') dL dR (dT + 1) hsum x' y')) =
    ((((eqToHom (congrArg W.obj eL) ⊗ eqToHom (congrArg W.obj eR)) ≫ φ).f (dT' + 1)).hom
      (FreeResolution.tensorElem (W.obj TL) (W.obj TR) dL' dR' (dT' + 1) hsum'
        (((W.obj TL).XIsoOfEq edL).hom.hom x)
        (((W.obj TR).XIsoOfEq edR).hom.hom y))) := by
  subst eL eR edL edR edT
  cases eq_of_heq hx
  cases eq_of_heq hy
  simp only [eqToHom_refl, tensor_id, Category.id_comp, HomologicalComplex.XIsoOfEq,
    eqToIso_refl, Iso.refl_hom, ModuleCat.id_apply]

private theorem faces_transport_aux {W : FModule (SuperComplex R) P}
    {TO TO' T : FlowTriple P} (eO : TO = TO')
    {dO dT dO' dT' : ℤ} (edO : dO = dO') (edT : dT = dT')
    (hf1 : dO = dT + 1) (hf2 : dO' = dT' + 1)
    (φ : W.obj TO' ⟶ W.obj T)
    (x : (W.obj TO).X dO) (x' : (W.obj TO').X dO) (hx : HEq x' x) :
    ((W.obj T).XIsoOfEq (congrArg (· + 1) edT)).hom.hom
      ((φ.f (dT + 1)).hom (((W.obj TO').XIsoOfEq hf1).hom.hom x')) =
    (((eqToHom (congrArg W.obj eO) ≫ φ).f (dT' + 1)).hom
      (((W.obj TO).XIsoOfEq hf2).hom.hom (((W.obj TO).XIsoOfEq edO).hom.hom x))) := by
  subst eO edO edT
  cases eq_of_heq hx
  simp only [eqToHom_refl, Category.id_comp, HomologicalComplex.XIsoOfEq,
    eqToIso_refl, Iso.refl_hom, ModuleCat.id_apply]

private theorem products_transport_step {W : FModule (SuperComplex R) P}
    (c : Resolution.ChainSystemData W FreeResolution.cochainDegree)
    {TL TR TL' TR' T : FlowTriple P}
    (eL : TL = TL') (eR : TR = TR')
    {dL' dR' dT' : ℤ}
    (edL : FreeResolution.cochainDegree TL = dL')
    (edR : FreeResolution.cochainDegree TR = dR')
    (edT : FreeResolution.cochainDegree T = dT')
    (hsum : FreeResolution.cochainDegree TL' + FreeResolution.cochainDegree TR' =
      FreeResolution.cochainDegree T + 1)
    (hsum' : dL' + dR' = dT' + 1)
    (φ : W.obj TL' ⊗ W.obj TR' ⟶ W.obj T) :
    ((W.obj T).XIsoOfEq (congrArg (· + 1) edT)).hom.hom
      ((φ.f (FreeResolution.cochainDegree T + 1)).hom
        (FreeResolution.tensorElem (W.obj TL') (W.obj TR')
          (FreeResolution.cochainDegree TL') (FreeResolution.cochainDegree TR')
          (FreeResolution.cochainDegree T + 1) hsum (c.chain TL') (c.chain TR'))) =
    ((((eqToHom (congrArg W.obj eL) ⊗ eqToHom (congrArg W.obj eR)) ≫ φ).f (dT' + 1)).hom
      (FreeResolution.tensorElem (W.obj TL) (W.obj TR) dL' dR' (dT' + 1) hsum'
        (((W.obj TL).XIsoOfEq edL).hom.hom (c.chain TL))
        (((W.obj TR).XIsoOfEq edR).hom.hom (c.chain TR)))) := by
  subst eL eR
  exact products_transport_aux rfl rfl edL edR edT hsum hsum' φ
    (c.chain TL) (c.chain TR) (c.chain TL) (c.chain TR) HEq.rfl HEq.rfl

private theorem faces_transport_step {W : FModule (SuperComplex R) P}
    (c : Resolution.ChainSystemData W FreeResolution.cochainDegree)
    {TO TO' T : FlowTriple P} (eO : TO = TO')
    {dO' dT' : ℤ}
    (edO : FreeResolution.cochainDegree TO = dO')
    (edT : FreeResolution.cochainDegree T = dT')
    (hf1 : FreeResolution.cochainDegree TO' = FreeResolution.cochainDegree T + 1)
    (hf2 : dO' = dT' + 1)
    (φ : W.obj TO' ⟶ W.obj T) :
    ((W.obj T).XIsoOfEq (congrArg (· + 1) edT)).hom.hom
      ((φ.f (FreeResolution.cochainDegree T + 1)).hom
        (((W.obj TO').XIsoOfEq hf1).hom.hom (c.chain TO'))) =
    (((eqToHom (congrArg W.obj eO) ≫ φ).f (dT' + 1)).hom
      (((W.obj TO).XIsoOfEq hf2).hom.hom
        (((W.obj TO).XIsoOfEq edO).hom.hom (c.chain TO)))) := by
  subst eO
  exact faces_transport_aux rfl edO edT hf1 hf2 φ (c.chain TO) (c.chain TO) HEq.rfl

/-- Pullback of a `ChainSystemData` along `f : Y → Z`. -/
def pullbackChainSystem (f : SemiBase.Hom Y Z) {W : FModule (SuperComplex R) P}
    (c : Resolution.ChainSystemData W FreeResolution.cochainDegree) :
    Resolution.ChainSystemData (W.pullback f) FreeResolution.cochainDegree where
  chain t := ((W.obj (t.along f)).XIsoOfEq (cochainDegree_along f t)).hom.hom (c.chain (t.along f))
  products t k :=
    ((c.products (t.along f) k).equivMapDomain (middleIndexEquiv f t k).symm).mapRange
      ((W.obj (t.along f)).XIsoOfEq (congrArg (· + 1) (cochainDegree_along f t))).hom.hom
      (map_zero _)
  products_mem t k q hq := by
    have hq1 := Finsupp.support_mapRange hq
    rw [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply] at hq1
    have hmem : (middleIndexEquiv f t k) q ∈ (c.products (t.along f) k).support :=
      Finsupp.mem_support_iff.mpr hq1
    exact (isMiddleGeneratorR_along f t k q).mp (c.products_mem (t.along f) k _ hmem)
  faces t k :=
    ((W.obj (t.along f)).XIsoOfEq (congrArg (· + 1) (cochainDegree_along f t))).hom.hom
      (c.faces (t.along f) k)
  faces_mem t k hk := by
    dsimp only
    rw [c.faces_mem (t.along f) k hk, map_zero]
  boundary t := by
    have hdeg := cochainDegree_along f t
    have key : ∀ (d₁ d₂ : ℤ) (hd : d₁ = d₂) (x : (W.obj (t.along f)).X d₁),
        ((W.obj (t.along f)).d d₂ (d₂ + 1)).hom
          (((W.obj (t.along f)).XIsoOfEq hd).hom.hom x) =
        ((W.obj (t.along f)).XIsoOfEq (congrArg (· + 1) hd)).hom.hom
          (((W.obj (t.along f)).d d₁ (d₁ + 1)).hom x) := by
      intro d₁ d₂ hd x; subst hd; simp [HomologicalComplex.XIsoOfEq]
    change ((W.obj (t.along f)).d _ _).hom _ = _
    rw [key _ _ hdeg (c.chain (t.along f)), c.boundary (t.along f)]
    unfold Resolution.systemBoundaryR
    have hgp : P.grade (Z.vertex (t.along f).σ) (t.along f).p =
        (Generators.pullback f P).grade (Y.vertex t.σ) t.p :=
      congrArg (fun x : P.total => P.grade x.1 x.2) (FlowTriple.along_p_total f t)
    rw [hgp]
    simp only [map_sub, map_sum, map_zsmul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have hsum : ∀ (p : Resolution.MiddleIndexR (t.along f) k →₀
        (W.obj (t.along f)).X (FreeResolution.cochainDegree (t.along f) + 1))
        (L : (W.obj (t.along f)).X (FreeResolution.cochainDegree (t.along f) + 1) →ₗ[R]
          (W.obj (t.along f)).X (FreeResolution.cochainDegree t + 1)),
        L (p.sum fun _ x => x) =
          ((p.equivMapDomain (middleIndexEquiv f t k).symm).mapRange L (map_zero L)).sum
            fun _ x => x := by
      intro p L
      rw [Finsupp.sum_mapRange_index (fun _ => rfl), Finsupp.sum_equivMapDomain]
      unfold Finsupp.sum
      rw [map_sum]
    exact hsum (c.products (t.along f) k) _
  products_eq hd t k q hl hr := by
    dsimp only
    rw [Finsupp.mapRange_apply, Finsupp.equivMapDomain_apply]
    have hinv : ((middleIndexEquiv f t k).symm.symm) ⟨k.isLt, q⟩ =
        ⟨k.isLt, castVertexAt f t.σ k q⟩ := rfl
    rw [hinv, c.products_eq FreeResolution.cochainDegree_homogeneous (t.along f) k
      (castVertexAt f t.σ k q) (left_cond_along f t k q hl) (right_cond_along f t k q hr)]
    exact products_transport_step c
      (FlowTriple.along_left f t k q hl) (FlowTriple.along_right f t k q hr)
      (cochainDegree_along f (t.left k q hl)) (cochainDegree_along f (t.right k q hr))
      (cochainDegree_along f t)
      (FreeResolution.cochainDegree_homogeneous.prod (t.along f) k (castVertexAt f t.σ k q)
        (left_cond_along f t k q hl) (right_cond_along f t k q hr))
      (hd.prod t k q hl hr)
      (W.prod (t.along f) k (castVertexAt f t.σ k q) (left_cond_along f t k q hl)
        (right_cond_along f t k q hr))
  faces_eq hd t k h0 hn := by
    dsimp only
    rw [c.faces_eq FreeResolution.cochainDegree_homogeneous (t.along f) k h0 hn]
    exact faces_transport_step c
      (FlowTriple.along_omit f t k h0 hn)
      (cochainDegree_along f (t.omit k h0 hn)) (cochainDegree_along f t)
      (FreeResolution.cochainDegree_homogeneous.face (t.along f) k h0 hn)
      (hd.face t k h0 hn)
      (W.face (t.along f) k h0 hn)

private theorem chain_comp_heq {W : FModule (SuperComplex R) P}
    (c : Resolution.ChainSystemData W FreeResolution.cochainDegree)
    {T₁ T₂ : FlowTriple P} (hT : T₁ = T₂) {b d : ℤ}
    (h1 : FreeResolution.cochainDegree T₁ = b) (h2 : b = d)
    (h3 : FreeResolution.cochainDegree T₂ = d) :
    HEq (((W.obj T₁).XIsoOfEq h2).hom.hom (((W.obj T₁).XIsoOfEq h1).hom.hom (c.chain T₁)))
        (((W.obj T₂).XIsoOfEq h3).hom.hom (c.chain T₂)) := by
  subst hT h1 h2
  simp [HomologicalComplex.XIsoOfEq]

private theorem faces_comp_heq {W : FModule (SuperComplex R) P}
    (c : Resolution.ChainSystemData W FreeResolution.cochainDegree)
    {T₁ T₂ : FlowTriple P} (hT : T₁ = T₂) (k : ℕ) {b d : ℤ}
    (h1 : FreeResolution.cochainDegree T₁ = b) (h2 : b = d)
    (h3 : FreeResolution.cochainDegree T₂ = d) :
    HEq (((W.obj T₁).XIsoOfEq (congrArg (· + 1) h2)).hom.hom
          (((W.obj T₁).XIsoOfEq (congrArg (· + 1) h1)).hom.hom (c.faces T₁ k)))
        (((W.obj T₂).XIsoOfEq (congrArg (· + 1) h3)).hom.hom (c.faces T₂ k)) := by
  subst hT h1 h2
  simp [HomologicalComplex.XIsoOfEq]

private theorem products_comp_heq {W : FModule (SuperComplex R) P}
    (c : Resolution.ChainSystemData W FreeResolution.cochainDegree)
    {T₁ T₂ : FlowTriple P} (hT : T₁ = T₂) {ι : Type} (k : ℕ)
    (e₁ : Resolution.MiddleIndexR T₁ k ≃ ι) (e₂ : Resolution.MiddleIndexR T₂ k ≃ ι)
    (he : HEq e₁ e₂)
    {b d : ℤ} (h1 : FreeResolution.cochainDegree T₁ = b) (h2 : b = d)
    (h3 : FreeResolution.cochainDegree T₂ = d) :
    HEq (((c.products T₁ k).equivMapDomain e₁).mapRange
          (((W.obj T₁).XIsoOfEq (congrArg (· + 1) h2)).hom.hom ∘
            ((W.obj T₁).XIsoOfEq (congrArg (· + 1) h1)).hom.hom) (by simp))
        (((c.products T₂ k).equivMapDomain e₂).mapRange
          ((W.obj T₂).XIsoOfEq (congrArg (· + 1) h3)).hom.hom (map_zero _)) := by
  subst hT h1 h2
  cases eq_of_heq he
  apply heq_of_eq
  ext q
  simp [Finsupp.mapRange_apply, HomologicalComplex.XIsoOfEq]

theorem pullbackChainSystem_comp {W : FModule (SuperComplex R) P}
    (c : Resolution.ChainSystemData W FreeResolution.cochainDegree)
    (f : SemiBase.Hom Y Z) (g : SemiBase.Hom X Y) :
    HEq (pullbackChainSystem g (pullbackChainSystem f c))
      (pullbackChainSystem (SemiBase.Hom.comp f g) c) := by
  have hW := fmodule_pullback_comp W f g
  have key : ∀ {A A' : FModule (SuperComplex R) (Generators.pullback (SemiBase.Hom.comp f g) P)}
      (hA : A = A')
      (c₁ : Resolution.ChainSystemData A FreeResolution.cochainDegree)
      (c₂ : Resolution.ChainSystemData A' FreeResolution.cochainDegree),
      (∀ t, HEq (c₁.chain t) (c₂.chain t)) →
      (∀ t k, HEq (c₁.products t k) (c₂.products t k)) →
      (∀ t k, HEq (c₁.faces t k) (c₂.faces t k)) →
      HEq c₁ c₂ := by
    intro A A' hA c₁ c₂ h1 h2 h3
    subst hA
    cases c₁; cases c₂
    have e1 : _ = _ := funext fun t => eq_of_heq (h1 t)
    have e2 : _ = _ := funext fun t => funext fun k => eq_of_heq (h2 t k)
    have e3 : _ = _ := funext fun t => funext fun k => eq_of_heq (h3 t k)
    dsimp only at e1 e2 e3
    subst e1 e2 e3
    rfl
  refine key hW _ _ (fun t => ?_) (fun t k => ?_) (fun t k => ?_)
  · let t' : FlowTriple (Generators.pullback g (Generators.pullback f P)) := t
    exact chain_comp_heq c (flowTriple_along_comp f g t)
      (cochainDegree_along f (t'.along g)) (cochainDegree_along g t')
      (cochainDegree_along (SemiBase.Hom.comp f g) t)
  · let t' : FlowTriple (Generators.pullback g (Generators.pullback f P)) := t
    dsimp only [pullbackChainSystem]
    have hswap : ∀ {α β M N : Type} [Zero M] [Zero N] (e : α ≃ β) (φ : M → N) (hφ : φ 0 = 0)
        (u : α →₀ M),
        (u.mapRange φ hφ).equivMapDomain e = (u.equivMapDomain e).mapRange φ hφ := by
      intro α β M N _ _ e φ hφ u
      ext b
      simp [Finsupp.equivMapDomain_apply]
    rw [hswap, ← Finsupp.equivMapDomain_trans, ← Finsupp.mapRange_comp]
    have hm : HEq
        ((middleIndexEquiv f (t'.along g) k).symm.trans (middleIndexEquiv g t' k).symm)
        (middleIndexEquiv (SemiBase.Hom.comp f g) t k).symm := by
      have hT := flowTriple_along_comp f g t
      have aux : ∀ {T₁ T₂ : FlowTriple P} (h : T₁ = T₂)
          (e₁ : Resolution.MiddleIndexR T₁ k ≃ Resolution.MiddleIndexR t k)
          (e₂ : Resolution.MiddleIndexR T₂ k ≃ Resolution.MiddleIndexR t k),
          (∀ q : Resolution.MiddleIndexR t k, HEq (e₁.symm q) (e₂.symm q)) → HEq e₁ e₂ := by
        intro T₁ T₂ h e₁ e₂ hq
        subst h
        apply heq_of_eq
        exact Equiv.symm_bijective.injective (Equiv.ext fun q => eq_of_heq (hq q))
      refine aux hT _ _ fun q => ?_
      refine heq_of_eq ?_
      change (⟨q.1, cast _ (cast _ q.2)⟩ : Resolution.MiddleIndexR (t.along (SemiBase.Hom.comp f g)) k) =
        ⟨q.1, cast _ q.2⟩
      congr 1
      exact cast_cast _ _ _
    exact products_comp_heq c (flowTriple_along_comp f g t) k _ _ hm
      (cochainDegree_along f (t'.along g)) (cochainDegree_along g t')
      (cochainDegree_along (SemiBase.Hom.comp f g) t)
  · let t' : FlowTriple (Generators.pullback g (Generators.pullback f P)) := t
    exact faces_comp_heq c (flowTriple_along_comp f g t) k
      (cochainDegree_along f (t'.along g)) (cochainDegree_along g t')
      (cochainDegree_along (SemiBase.Hom.comp f g) t)

end ChainSystemPullback

end ImplicitAtlas.Full.FA.ResolutionKan.FaceRestrict
