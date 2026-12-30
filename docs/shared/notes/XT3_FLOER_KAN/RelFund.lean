import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugFund.Main

/-!
# Relative fundamental map `[[E]] : Q → R` (Pardon, Definition 7.5.3(vi) / Prop. 7.5.5)

Extends a prescribed `H`-invariant map `Φ₀ : Q → constModule R P` given on a downward-closed,
`H`-invariant subset `S` of flow triples (such as proper faces `t.n < n` of `Δⁿ`) to a full
`H`-invariant `FModule.Hom r.Q (constModule R P)` sending the fundamental class to `1`,
and provides the canonical isomorphism between any constant `F`-module `(const, constIso)`
and `constModule R P`.
-/

noncomputable section

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Full.FA.ResolutionKan

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugFund
open ImplicitAtlas.Full.FA.CofibrantExists.Solve
open ImplicitAtlas.Impl.Full.FA.FundamentalToOneRegression
open scoped Classical

section ConstIso

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {R : Type} [CommRing R]

/-- Component isomorphism between an arbitrary constant F-module object and `𝟙_ (SuperComplex R)`. -/
def constObjIso (C : SuperComplex R) (e : R ≃ₗ[R] C.X 0)
    (hv : ∀ i : ℤ, i ≠ 0 → Subsingleton ↥(C.X i)) :
    C ≅ 𝟙_ (SuperComplex R) where
  hom :=
    { f := fun i =>
        if h : i = 0 then
          (C.XIsoOfEq h).hom ≫ ModuleCat.ofHom ((constEquiv R).toLinearMap.comp e.symm.toLinearMap) ≫
            ((𝟙_ (SuperComplex R)).XIsoOfEq h.symm).hom
        else 0
      comm' := by
        rintro i j hij
        by_cases hi : i = 0
        · subst hi
          have hj : j ≠ 0 := by change (0 : ℤ) + 1 = j at hij; omega
          haveI : Subsingleton ↥((𝟙_ (SuperComplex R)).X j) := constModule_vanish j hj
          apply ModuleCat.hom_ext
          exact LinearMap.ext fun _ => Subsingleton.elim _ _
        · haveI : Subsingleton ↥(C.X i) := hv i hi
          apply ModuleCat.hom_ext
          exact LinearMap.ext fun x => by
            have hx : x = 0 := Subsingleton.elim x 0
            subst hx
            simp only [ModuleCat.hom_comp, LinearMap.comp_apply, map_zero] }
  inv :=
    { f := fun i =>
        if h : i = 0 then
          ((𝟙_ (SuperComplex R)).XIsoOfEq h).hom ≫
            ModuleCat.ofHom (e.toLinearMap.comp (constEquiv R).symm.toLinearMap) ≫
            (C.XIsoOfEq h.symm).hom
        else 0
      comm' := by
        rintro i j hij
        by_cases hi : i = 0
        · subst hi
          have hj : j ≠ 0 := by change (0 : ℤ) + 1 = j at hij; omega
          haveI : Subsingleton ↥(C.X j) := hv j hj
          apply ModuleCat.hom_ext
          exact LinearMap.ext fun _ => Subsingleton.elim _ _
        · haveI : Subsingleton ↥((𝟙_ (SuperComplex R)).X i) := constModule_vanish i hi
          apply ModuleCat.hom_ext
          exact LinearMap.ext fun x => by
            have hx : x = 0 := Subsingleton.elim x 0
            subst hx
            simp only [ModuleCat.hom_comp, LinearMap.comp_apply, map_zero] }
  hom_inv_id := by
    ext i : 2
    by_cases hi : i = 0
    · subst hi
      refine LinearMap.ext fun x => ?_
      simp [HomologicalComplex.XIsoOfEq]
    · haveI : Subsingleton ↥(C.X i) := hv i hi
      exact LinearMap.ext fun _ => Subsingleton.elim _ _
  inv_hom_id := by
    ext i : 2
    by_cases hi : i = 0
    · subst hi
      refine LinearMap.ext fun x => ?_
      simp [HomologicalComplex.XIsoOfEq]
    · haveI : Subsingleton ↥((𝟙_ (SuperComplex R)).X i) := constModule_vanish i hi
      exact LinearMap.ext fun _ => Subsingleton.elim _ _

theorem constObjIso_hom_zero (C : SuperComplex R) (e : R ≃ₗ[R] C.X 0)
    (hv : ∀ i : ℤ, i ≠ 0 → Subsingleton ↥(C.X i)) (x : C.X 0) :
    ((constObjIso C e hv).hom.f 0).hom x = constEquiv R (e.symm x) := by
  simp [constObjIso, HomologicalComplex.XIsoOfEq]

theorem constObjIso_inv_zero (C : SuperComplex R) (e : R ≃ₗ[R] C.X 0)
    (hv : ∀ i : ℤ, i ≠ 0 → Subsingleton ↥(C.X i)) (y : (𝟙_ (SuperComplex R)).X 0) :
    ((constObjIso C e hv).inv.f 0).hom y = e ((constEquiv R).symm y) := by
  simp [constObjIso, HomologicalComplex.XIsoOfEq]

/-- Canonical isomorphism from any constant F-module `(K, constIso)` to `constModule R P`. -/
def constFModuleIso (K : FModule (SuperComplex R) P)
    (constIso : ∀ t, R ≃ₗ[R] (K.obj t).X 0)
    (const_vanish : ∀ t (i : ℤ), i ≠ 0 → Subsingleton ↥((K.obj t).X i))
    (const_prod : ∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (SemiBase.vertexAt _ t.σ k))
      (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
      (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q) (a b : R),
      ((K.prod t k q hl hr).f 0).hom
          (FreeResolution.tensorElem _ _ 0 0 0 rfl ((constIso (t.left k q hl)) a)
            ((constIso (t.right k q hr)) b)) =
        (constIso t) (a * b))
    (const_face : ∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
      (a : R),
      ((K.face t k h0 hn).f 0).hom ((constIso (t.omit k h0 hn)) a) = (constIso t) a) :
    K ≅ constModule R P := by
  let φ : K ⟶ constModule R P :=
    { app := fun t => (constObjIso (K.obj t) (constIso t) (const_vanish t)).hom
      comm_prod := fun t k q hl hr => by
        let eL := constObjIso (K.obj (t.left k q hl)) (constIso _) (const_vanish _)
        let eR := constObjIso (K.obj (t.right k q hr)) (constIso _) (const_vanish _)
        let eT := constObjIso (K.obj t) (constIso t) (const_vanish t)
        let iso : K.obj (t.left k q hl) ⊗ K.obj (t.right k q hr) ≅ 𝟙_ (SuperComplex R) :=
          tensorIso eL eR ≪≫ λ_ (𝟙_ (SuperComplex R))
        change (eL.hom ⊗ eR.hom) ≫ (λ_ (𝟙_ (SuperComplex R))).hom = K.prod t k q hl hr ≫ eT.hom
        symm
        rw [← cancel_epi iso.inv]
        have hiso : iso.inv ≫ (eL.hom ⊗ eR.hom) ≫ (λ_ (𝟙_ (SuperComplex R))).hom =
            𝟙 (𝟙_ (SuperComplex R)) := by
          change iso.inv ≫ iso.hom = 𝟙 _
          exact iso.inv_hom_id
        rw [hiso]
        refine unit_hom_ext (C := 𝟙_ (SuperComplex R)) _ _ fun x => ?_
        obtain ⟨a, rfl⟩ := (constEquiv R).surjective x
        have hlam : ((λ_ (𝟙_ (SuperComplex R))).inv.f 0).hom (constEquiv R a) =
            FreeResolution.tensorElem (𝟙_ (SuperComplex R)) (𝟙_ (SuperComplex R)) 0 0 0 rfl
              (constEquiv R 1) (constEquiv R a) := by
          have h1 : ((λ_ (𝟙_ (SuperComplex R))).hom.f 0).hom
              (FreeResolution.tensorElem (𝟙_ (SuperComplex R)) (𝟙_ (SuperComplex R)) 0 0 0 rfl
                (constEquiv R 1) (constEquiv R a)) = constEquiv R a :=
            (constModule_prod (R := R) 1 a).trans (by rw [one_mul])
          have h2 := congrArg (fun z => ((λ_ (𝟙_ (SuperComplex R))).inv.f 0).hom z) h1.symm
          have h3 : ((λ_ (𝟙_ (SuperComplex R))).inv.f 0).hom
              (((λ_ (𝟙_ (SuperComplex R))).hom.f 0).hom
                (FreeResolution.tensorElem (𝟙_ (SuperComplex R)) (𝟙_ (SuperComplex R)) 0 0 0 rfl
                  (constEquiv R 1) (constEquiv R a))) =
              FreeResolution.tensorElem (𝟙_ (SuperComplex R)) (𝟙_ (SuperComplex R)) 0 0 0 rfl
                (constEquiv R 1) (constEquiv R a) :=
            congrArg (fun φ => (φ.f 0).hom
              (FreeResolution.tensorElem (𝟙_ (SuperComplex R)) (𝟙_ (SuperComplex R)) 0 0 0 rfl
                (constEquiv R 1) (constEquiv R a))) (λ_ (𝟙_ (SuperComplex R))).hom_inv_id
          exact h2.trans h3
        have hinv : (iso.inv.f 0).hom (constEquiv R a) =
            FreeResolution.tensorElem (K.obj (t.left k q hl)) (K.obj (t.right k q hr)) 0 0 0 rfl
              (constIso (t.left k q hl) 1) (constIso (t.right k q hr) a) := by
          change ((eL.inv ⊗ eR.inv).f 0).hom (((λ_ (𝟙_ (SuperComplex R))).inv.f 0).hom (constEquiv R a)) = _
          rw [hlam]
          erw [TwistedRelations.tensorElem_map]
          rw [constObjIso_inv_zero, constObjIso_inv_zero, LinearEquiv.symm_apply_apply,
            LinearEquiv.symm_apply_apply]
        change (eT.hom.f 0).hom (((K.prod t k q hl hr).f 0).hom ((iso.inv.f 0).hom (constEquiv R a))) =
          constEquiv R a
        rw [hinv, const_prod t k q hl hr 1 a, constObjIso_hom_zero, LinearEquiv.symm_apply_apply,
          one_mul]
      comm_face := fun t k h0 hn => by
        refine unit_hom_ext (C := K.obj (t.omit k h0 hn)) _ _ fun x => ?_
        obtain ⟨a, rfl⟩ := (constIso (t.omit k h0 hn)).surjective x
        symm
        change ((constObjIso (K.obj t) (constIso t) (const_vanish t)).hom.f 0).hom
            (((K.face t k h0 hn).f 0).hom (constIso (t.omit k h0 hn) a)) =
          (((constModule R P).face t k h0 hn).f 0).hom
            (((constObjIso (K.obj (t.omit k h0 hn)) (constIso (t.omit k h0 hn))
              (const_vanish (t.omit k h0 hn))).hom.f 0).hom (constIso (t.omit k h0 hn) a))
        rw [const_face t k h0 hn a, constObjIso_hom_zero, constObjIso_hom_zero,
          LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
        rfl }
  haveI : ∀ t, IsIso (φ.app t) := fun t => by
    change IsIso (constObjIso (K.obj t) (constIso t) (const_vanish t)).hom
    infer_instance
  exact FModule.isoOfAppIsIso φ

end ConstIso

/-- Relative version of `AugmentedCoherence.fundamental`: extends a given `H`-invariant map `Φ₀`
on a downward-closed, `H`-invariant set `S` of flow triples to an `H`-invariant `FModule.Hom`
`r.Q ⟶ constModule R P` sending the fundamental class to `1`. -/
theorem fundamental_rel :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
      {F : EquivariantFlowCategoryDiagram Z P H} (Atl : EquivariantCornerAtlas F)
      (B : ∀ t : FlowTriple P, Set (Atl.index t))
      (_ : ∀ (g : H) (t : FlowTriple P), Atl.barAct g t '' B t = B (F.gen.triple g t))
      (subB : CornerAtlas F.toFlowCategoryDiagram) [∀ t, Finite (subB.index t)]
      (e : ∀ t, subB.index t ≃ ↥(B t))
      (hc : ∀ (t : FlowTriple P) (s : F.X.Strata t)
        (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s)),
        (subB.atlas t s).atlas.charts.space I ≃ₜ
          (Atl.atlas t s).atlas.charts.space (I.image (Resolution.incIdx e t s)))
      (_ : ∀ (t : FlowTriple P) (s : F.X.Strata t),
        IsRestriction (subB.atlas t s).atlas.toPre (Atl.atlas t s).atlas.toPre
          (Resolution.incIdx e t s) (fun x y => x = y) (hc t s))
      (_ : ∀ (t : FlowTriple P) (s : F.X.Strata t)
        (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s))
        (y : (subB.atlas t s).atlas.charts.space I),
        ((subB.atlas t s).chartLevel I y).1 =
          ((Atl.atlas t s).chartLevel _ (hc t s I y)).1)
      {R : Type} [CommRing R] (data : AugmentedFlow.AugmentationData subB R)
      (_ : ∀ (t : FlowTriple P) (s s' : F.X.Strata t) (h : s ≤ s')
        (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s'))
        (y : (subB.atlas t s').atlas.charts.space I)
        (hy : (subB.atlas t s').chartLevel I y ≤ ⟨s, h⟩)
        (hy' : (Atl.atlas t s').chartLevel _ (hc t s' I y) ≤ ⟨s, h⟩),
        HEq (hc t s _ (data.ident.restr t s s' h I ⟨y, hy⟩))
          (Atl.identification.restr t s s' h _ ⟨hc t s' I y, hy'⟩))
      (_ : ∀ {T U : FlowTriple P} (d : FaceDatum T U) (s : F.X.Strata U)
        (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index U s))
        (y : (subB.atlas U s).atlas.charts.space I),
        HEq (hc T (faceStratum F.X d s) _ (data.ident.face d s I y))
          (Atl.identification.face d s _ (hc U s I y)))
      (_ : ∀ {T U V : FlowTriple P} (d : ProdDatum T U V) (sU : F.X.Strata U)
        (sV : F.X.Strata V)
        (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index U sU))
        (J : Finset (cornerIndex F.toFlowCategoryDiagram subB.index V sV))
        (y : (subB.atlas U sU).atlas.charts.space I × (subB.atlas V sV).atlas.charts.space J),
        HEq (hc T (prodStratum F.X d sU sV) _ (data.ident.prod d sU sV I J y))
          (Atl.identification.prod d sU sV _ _ (hc U sU I y.1, hc V sV J y.2)))
      (_ : ∀ (g : H) (t : FlowTriple P) (a : subB.index t)
        (a' : subB.index (F.gen.triple g t)),
        (e _ a').val = Atl.barAct g t (e t a).val →
        data.baseLabel _ a' = data.baseLabel t a ∧ HEq (data.seed _ a').val (data.seed t a).val)
      (coh : ∀ t, AugmentedFlow.Coherent data t) (oc : ∀ t, AugmentedFlow.ObsCoherent data t)
      (pc : ∀ t, AugmentedFlow.PushCoherent data t)
      (faces : ∀ {T X : FlowTriple P} (d : FaceDatum T X),
        ResolutionPinning.FaceData data coh oc pc d)
      (prods : ∀ {T U V : FlowTriple P} (d : ProdDatum T U V),
        ResolutionPinning.ProdData data coh oc pc d)
      (obsF : FModule (SuperComplex R) P)
      (obsIso : ∀ t, obsF.obj t ≅ AugmentedFlow.augObs (oc t))
      (obsA : ∀ (g : H) (t : FlowTriple P), obsF.obj t ⟶ obsF.obj (F.gen.triple g t))
      (r : obsF.CofibrantReplacement)
      (act : ∀ (g : H) (t : FlowTriple P), r.Q.obj t ⟶ r.Q.obj (F.gen.triple g t)),
      ResolutionPinning.ObstructionPinned data coh oc pc obsF obsIso faces prods →
      (∀ t, obsF.Supp t → F.X.Supp t) →
      (∀ t, Cofibrant R (obsF.obj t)) →
      (∀ g t, ∃ φ : ResolutionPinning.ChartActFamily data g t,
        ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data g t φ ∧
        ∃ nat : ResolutionPinning.ObsActNatural data φ,
          obsA g t ≫ (obsIso (F.gen.triple g t)).hom =
            (obsIso t).hom ≫ ResolutionPinning.obsActOf Atl data oc φ nat) →
      (∀ t, HEq (act 1 t) (𝟙 (r.Q.obj t))) →
      (∀ g h t, HEq (act (g * h) t) (act h t ≫ act g (F.gen.triple h t))) →
      (∀ g t, r.π.app t ≫ obsA g t = act g t ≫ r.π.app (F.gen.triple g t)) →
      (∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
        (d' : FaceDatum (F.gen.triple g T) (F.gen.triple g U)), d'.k.val = d.k.val →
        r.Q.toFModuleData.faceMap d ≫ act g T = act g U ≫ r.Q.toFModuleData.faceMap d') →
      (∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
        (d' : ProdDatum (F.gen.triple g T) (F.gen.triple g U) (F.gen.triple g V)),
        d'.k.val = d.k.val → HEq d'.q (F.gen.act _ g d.q) →
        r.Q.toFModuleData.prodMap d ≫ act g T =
          (act g U ⊗ act g V) ≫ r.Q.toFModuleData.prodMap d') →
      ∀ (S : FlowTriple P → Prop)
        (_ : ∀ g t, S (F.gen.triple g t) ↔ S t)
        (_ : ∀ T A B, ProdDatum T A B → S T → S A ∧ S B)
        (_ : ∀ T X, FaceDatum T X → S T → S X)
        (Φ₀ : ∀ v, r.Q.obj v ⟶ (constModule R P).obj v),
        (∀ T X Y (d : ProdDatum T X Y), S T →
          r.Q.toFModuleData.prodMap d ≫ Φ₀ T =
            (Φ₀ X ⊗ Φ₀ Y) ≫ (constModule R P).toFModuleData.prodMap d) →
        (∀ T X (d : FaceDatum T X), S T →
          r.Q.toFModuleData.faceMap d ≫ Φ₀ T =
            Φ₀ X ≫ (constModule R P).toFModuleData.faceMap d) →
        (∀ v, S v → F.X.Supp v → ∀ w : (r.Q.obj v).X 0,
          ((r.Q.obj v).d 0 1).hom w = 0 → ((r.π.app v).f 0).hom w = AugFund.fc obsIso v →
          ((Φ₀ v).f 0).hom w = constEquiv R 1) →
        (∀ g v, S v → act g v ≫ Φ₀ (F.gen.triple g v) = Φ₀ v) →
      ∃ fm : FModule.Hom r.Q (constModule R P),
        (∀ v, S v → fm.app v = Φ₀ v) ∧
        (∀ (t : FlowTriple P) (_ : F.X.Supp t) (w : ↥((r.Q.obj t).X 0)),
          ((r.Q.obj t).d 0 1).hom w = 0 → ((r.π.app t).f 0).hom w = AugFund.fc obsIso t →
            ((fm.app t).f 0).hom w = constEquiv R 1) ∧
        (∀ (g : H) (t : FlowTriple P) (w : ↥((r.Q.obj t).X 0)),
          (constEquiv R).symm
              (((fm.app (F.gen.triple g t)).f 0).hom (((act g t).f 0).hom w)) =
            (constEquiv R).symm (((fm.app t).f 0).hom w)) := by
  classical
  intro Z P H _ F Atl B _ subB _ e hc _ _ R _ data _ _ _ _ coh oc pc faces prods obsF obsIso
    obsA r act hPin hsupp hcof hact hone hmul hπ hfa hpr S hS_act hS_prod hS_face Φ₀
    hΦ₀_prod hΦ₀_face hΦ₀_cyc hΦ₀_inv
  let W : FModule (SuperComplex R) P := constModule R P
  have hW : W = constModule R P := rfl
  set μ : FlowTriple P → ℕ := fun v => SystemLift.muQ F.gen r.Q v with hμdef
  have hμt : ∀ (g : H) v, μ (F.gen.triple g v) = μ v := fun g v =>
    SystemLift.muQ_triple F.gen g v
  have hFs : ∀ v, r.Q.Supp v → F.X.Supp v := fun v hv => hsupp v ((r.supp v).1 hv)
  have hfin : ∀ v, Finite (FModule.Strata r.Q v) := fun v => by
    haveI : Finite (FModule.Strata F.X v) := F.strataFinite v
    exact Finite.of_injective (β := FModule.Strata F.X v)
      (fun s => ⟨s.1, fun i => hFs _ (s.2 i)⟩)
      (fun a b h => Subtype.ext (congrArg (fun s : FModule.Strata F.X v => s.1) h))
  have hzero : ∀ v, ¬r.Q.Supp v → IsZero (r.Q.obj v) := fun v hv =>
    CofibrantExists.isZero_of_not_supp r.Q v hv
  have hμp : ∀ {T X Y : FlowTriple P} (_ : ProdDatum T X Y), r.Q.Supp X → r.Q.Supp Y →
      μ X < μ T ∧ μ Y < μ T := by
    intro T X Y d hX hY
    have h := SystemLift.muQ_prod F.gen act hmul hfin hone (datum_valid d)
      (by rw [lft_datum]; exact hX) (by rw [rgt_datum]; exact hY)
    rwa [lft_datum, rgt_datum] at h
  have hμf : ∀ {T X : FlowTriple P} (_ : FaceDatum T X), r.Q.Supp X → μ X < μ T := by
    intro T X d hX
    have h := SystemLift.muQ_face F.gen act hmul hfin hone (t := T) (j := d.k.val) ⟨d.h0, d.hn⟩
      (by rw [omt_datum]; exact hX)
    rwa [omt_datum] at h
  let fo : ∀ v, (obsF.obj v).X 0 →ₗ[R] R := fun v =>
    if h : F.X.Supp v then (Classical.choose (retr_obs obsIso v h hcof)).f else 0
  have fo_bd : ∀ v (y : (obsF.obj v).X (-1)), fo v (((obsF.obj v).d (-1) 0).hom y) = 0 := by
    intro v y
    simp only [fo]
    split_ifs with h
    · exact (Classical.choose (retr_obs obsIso v h hcof)).fd y
    · rfl
  have fo_one : ∀ v, F.X.Supp v → fo v (AugFund.fc obsIso v) = 1 := by
    intro v h
    simp only [fo, dif_pos h]
    have h1 := Classical.choose_spec (retr_obs obsIso v h hcof)
    exact (congrArg _ h1.symm).trans (Classical.choose (retr_obs obsIso v h hcof)).fe
  let q : ∀ v, (r.Q.obj v).X 0 →ₗ[R] R := fun v => fo v ∘ₗ ((r.π.app v).f 0).hom
  have q_bd : ∀ v (y : (r.Q.obj v).X (-1)), q v (((r.Q.obj v).d (-1) 0).hom y) = 0 := by
    intro v y
    show fo v (((r.π.app v).f 0).hom (((r.Q.obj v).d (-1) 0).hom y)) = 0
    rw [← hom_d_comm]
    exact fo_bd v _
  have retQ : ∀ v, r.Q.Supp v → ∃ ρ : Retr (r.Q.obj v),
      ((r.π.app v).f 0).hom ρ.e = AugFund.fc obsIso v ∧ ρ.f = q v := by
    intro v hv
    have h := hFs v hv
    obtain ⟨K, -, g, ee, he⟩ := r.cyl v
    obtain ⟨ρQ, hf, he'⟩ := retr_cyl (r.π.app v) g ee he
      (Classical.choose (retr_obs obsIso v h hcof))
    refine ⟨ρQ, ?_, ?_⟩
    · exact he'.trans (Classical.choose_spec (retr_obs obsIso v h hcof))
    · rw [hf]
      simp only [q, fo, dif_pos h]
  have triv : Subsingleton R → ∀ v (Ψ : r.Q.obj v ⟶ W.obj v) (w : (r.Q.obj v).X 0),
      (Ψ.f 0).hom w = constEquiv R 1 := by
    intro hR v Ψ w
    have : Subsingleton ((𝟙_ (SuperComplex R)).X 0) := (constEquiv R).symm.toEquiv.subsingleton
    exact this.elim _ _
  let CYC : ∀ v, (r.Q.obj v ⟶ W.obj v) → Prop := fun v Ψ =>
    ∀ w : (r.Q.obj v).X 0, ((r.Q.obj v).d 0 1).hom w = 0 →
      ((r.π.app v).f 0).hom w = AugFund.fc obsIso v → (Ψ.f 0).hom w = constEquiv R 1
  let E : (∀ v, r.Q.obj v ⟶ W.obj v) → FlowTriple P → Prop := fun Φ t =>
    (∀ (X Y : FlowTriple P) (d : ProdDatum t X Y),
      r.Q.toFModuleData.prodMap d ≫ Φ t = (Φ X ⊗ Φ Y) ≫ W.toFModuleData.prodMap d) ∧
    (∀ (X : FlowTriple P) (d : FaceDatum t X),
      r.Q.toFModuleData.faceMap d ≫ Φ t = Φ X ≫ W.toFModuleData.faceMap d)
  let Good : ℕ → (∀ v, r.Q.obj v ⟶ W.obj v) → Prop := fun n Φ =>
    (∀ v, μ v < n → E Φ v) ∧ (∀ v, μ v < n → F.X.Supp v → CYC v (Φ v)) ∧
      (∀ (g : H) v, μ v < n → act g v ≫ Φ (F.gen.triple g v) = Φ v) ∧
      (∀ v, S v → Φ v = Φ₀ v)
  have cyc' : ∀ v (Ψ : r.Q.obj v ⟶ W.obj v), CYC v Ψ → ∀ w : (r.Q.obj v).X 0,
      ((r.Q.obj v).d 0 1).hom w = 0 → ∀ y : (obsF.obj v).X (-1),
      ((r.π.app v).f 0).hom w - AugFund.fc obsIso v = ((obsF.obj v).d (-1) 0).hom y →
      (Ψ.f 0).hom w = constEquiv R 1 := by
    intro v Ψ hΨ w hw y hy
    obtain ⟨z, hz⟩ := r.surj v (-1) y
    have hz' : ((r.π.app v).f (-1)).hom z = y := hz
    have h1 : ((r.Q.obj v).d 0 1).hom (w - ((r.Q.obj v).d (-1) 0).hom z) = 0 := by
      have hdd : ((r.Q.obj v).d 0 1).hom (((r.Q.obj v).d (-1) 0).hom z) = 0 :=
        congrArg (fun φ => φ.hom z) ((r.Q.obj v).d_comp_d (-1) 0 1)
      rw [map_sub, hw, hdd, sub_zero]
    have h2 : ((r.π.app v).f 0).hom (w - ((r.Q.obj v).d (-1) 0).hom z) =
        AugFund.fc obsIso v := by
      rw [map_sub, ← hom_d_comm, hz', ← hy]
      abel
    have h3 := hΨ _ h1 h2
    have h4 : (Ψ.f 0).hom (((r.Q.obj v).d (-1) 0).hom z) = 0 := d_into_unit Ψ z
    rw [map_sub, h4, sub_zero] at h3
    exact h3
  have qlatch : ∀ u, r.Q.Supp u → CofibrantExists.QLatch r.Q r.Q u := by
    intro u
    induction u using (CofibrantExists.wellFounded_factorPrec r.Q hfin).induction with
    | h u ih =>
      intro hu x n
      haveI := hfin u
      by_cases hx : x = FModule.Strata.top r.Q u hu
      · subst hx
        exact AugFund.latch_top r.Q r.Qcof u hu n
      · exact CofibrantExists.latch_low r.Q r.Q u hu hfin ih x hx n
  have ext : ∀ n (Φ : ∀ v, r.Q.obj v ⟶ W.obj v), Good n Φ → ∀ r₀, μ r₀ = n →
      ∃ Ψ : r.Q.obj r₀ ⟶ W.obj r₀,
        (∀ (X Y : FlowTriple P) (d : ProdDatum r₀ X Y),
          r.Q.toFModuleData.prodMap d ≫ Ψ = (Φ X ⊗ Φ Y) ≫ W.toFModuleData.prodMap d) ∧
        (∀ (X : FlowTriple P) (d : FaceDatum r₀ X),
          r.Q.toFModuleData.faceMap d ≫ Ψ = Φ X ≫ W.toFModuleData.faceMap d) ∧
        (F.X.Supp r₀ → CYC r₀ Ψ) := by
    intro n Φ hG r₀ hr₀
    have zsrc_prod : ∀ {X Y : FlowTriple P}, ¬(r.Q.Supp X ∧ r.Q.Supp Y) →
        IsZero (r.Q.obj X ⊗ r.Q.obj Y) := by
      intro X Y h
      by_cases hX : r.Q.Supp X
      · exact SuperComplex.isZero_tensor_right R _ (hzero Y fun hY => h ⟨hX, hY⟩)
      · exact SuperComplex.isZero_tensor_left R (hzero X hX) _
    by_cases hr : r.Q.Supp r₀
    swap
    · refine ⟨0, fun X Y d => ?_, fun X d => ?_, fun hF w _ hw => ?_⟩
      · exact (zsrc_prod fun h => hr (FModule.Supp.of_prodDatum r.Q d h.1 h.2)).eq_of_src _ _
      · exact (hzero X fun hX => hr (FModule.Supp.of_faceDatum r.Q d hX)).eq_of_src _ _
      · have hw0 : w = 0 :=
          @Subsingleton.elim _ (sub_of_isZero (hzero r₀ hr) 0) w 0
        have hR : Subsingleton R := by
          have h1 := fo_one r₀ hF
          rw [← hw, hw0, map_zero, map_zero] at h1
          exact subsingleton_of_zero_eq_one h1
        exact triv hR r₀ _ w
    haveI := hfin r₀
    let C := CofibrantExists.qFunctor r.Q r.Q r₀
    let T : Set (FModule.Strata r.Q r₀) := {y | y ≠ FModule.Strata.top r.Q r₀ hr}
    have hT : IsLowerSet T := fun a b hab ha hb =>
      ha (le_antisymm (FModule.Strata.le_top r.Q r₀ hr a) (hb ▸ hab))
    let β : ∀ y : FModule.Strata r.Q r₀, (C.obj y).X 0 →ₗ[R] R := fun y =>
      (constEquiv R).symm.toLinearMap ∘ₗ
        ((AugFund.wordMap (B := W) Φ y.1 ≫ W.compose y.1).f 0).hom
    let γ : ∀ y : FModule.Strata r.Q r₀, (C.obj y).X 0 →ₗ[R] R := fun y =>
      β y - (q r₀ ∘ₗ ((r.Q.compose y.1).f 0).hom : (C.obj y).X 0 →ₗ[R] R)
    have hγ : ∀ (y : FModule.Strata r.Q r₀) (x : (C.obj y).X 0),
        γ y x = β y x - q r₀ (((r.Q.compose y.1).f 0).hom x) := fun _ _ => rfl
    have hA : ∀ y ∈ T, Acyc (C.obj y) := fun y _ =>
      (Retr.tensorFam y.1.m (fun i => r.Q.obj (y.1.factor i))
        (fun i => Classical.choose (retQ _ (y.2 i)))).acyc
    have hL : ∀ y ∈ T, ∀ n : ℤ, CofibrantExists.Latch (C ⋙ HomologicalComplex.eval _ _ n) y :=
      fun y hy n => CofibrantExists.latch_low r.Q r.Q r₀ hr hfin
        (fun v _ hv => qlatch v hv) y hy n
    have qcomp : ∀ (y z : FModule.Strata r.Q r₀) (h : y ≤ z) (x : (C.obj y).X 0),
        ((r.Q.compose z.1).f 0).hom (((C.map (homOfLE h)).f 0).hom x) =
          ((r.Q.compose y.1).f 0).hom x := by
      intro y z h x
      obtain ⟨d⟩ := (FModule.Strata.le_iff r.Q y z).mp h
      have e1 : C.map (homOfLE h) ≫ r.Q.compose z.1 = r.Q.compose y.1 := by
        rw [CofibrantExists.qFunctor_map r.Q r.Q r₀ h d]
        exact (r.Q.blockArrow_laws d).1
      exact congrArg (fun φ => (φ.f 0).hom x) e1
    let Low : FModule.Strata r.Q r₀ → Prop := fun c => c ∈ T ∧
      (∀ (y : FModule.Strata r.Q r₀) (h : y ≤ c) (x : (C.obj y).X 0),
        β c (((C.map (homOfLE h)).f 0).hom x) = β y x) ∧
      (∀ x : (C.obj c).X 0, ((C.obj c).d 0 1).hom x = 0 → γ c x = 0)
    have βlow : ∀ (c : FModule.Strata r.Q r₀), (∀ i, μ (c.1.factor i) < n) →
        ∀ (y : FModule.Strata r.Q r₀) (h : y ≤ c) (x : (C.obj y).X 0),
          β c (((C.map (homOfLE h)).f 0).hom x) = β y x := by
      intro c hc' y h x
      obtain ⟨d⟩ := (FModule.Strata.le_iff r.Q y c).mp h
      have hb : ∀ i, r.Q.compose (d.intervalBlock i).word ≫ Φ (c.1.factor i) =
          AugFund.wordMap (B := W) Φ (d.intervalBlock i).word ≫
            W.compose (d.intervalBlock i).word := fun i =>
        AugFund.compAt_all (A := r.Q) (B := W) Φ μ hμp hμf n
          (fun t ht => hG.1 t ht) (c.1.factor i) (hc' i) _
      have e1 : C.map (homOfLE h) ≫ AugFund.wordMap (B := W) Φ c.1 ≫ W.compose c.1 =
          AugFund.wordMap (B := W) Φ y.1 ≫ W.compose y.1 := by
        rw [CofibrantExists.qFunctor_map r.Q r.Q r₀ h d, ← Category.assoc,
          AugFund.blockArrow_wordMap (B := W) Φ d hb, Category.assoc, (W.blockArrow_laws d).1]
      exact congrArg (fun φ => (constEquiv R).symm ((φ.f 0).hom x)) e1
    have γbd : ∀ (c : FModule.Strata r.Q r₀) (y : (C.obj c).X (-1)),
        γ c (((C.obj c).d (-1) 0).hom y) = 0 := by
      intro c y
      have h1 : β c (((C.obj c).d (-1) 0).hom y) = 0 := by
        have h0 : ((AugFund.wordMap (B := W) Φ c.1 ≫ W.compose c.1).f 0).hom
            (((C.obj c).d (-1) 0).hom y) = 0 :=
          d_into_unit (R := R) (C := C.obj c)
            (AugFund.wordMap (B := W) Φ c.1 ≫ W.compose c.1) y
        exact (congrArg (constEquiv R).symm h0).trans (map_zero _)
      have h2 : q r₀ (((r.Q.compose c.1).f 0).hom (((C.obj c).d (-1) 0).hom y)) = 0 := by
        have e2 := hom_d_comm (r.Q.compose c.1) (-1) 0 y
        exact (congrArg (q r₀) e2.symm).trans (q_bd r₀ _)
      rw [hγ, h1, h2]
      exact sub_self _
    have γcyc : ∀ (c : FModule.Strata r.Q r₀) (ρc : Retr (C.obj c)), γ c ρc.e = 0 →
        ∀ x : (C.obj c).X 0, ((C.obj c).d 0 1).hom x = 0 → γ c x = 0 := by
      intro c ρc h0 x hx
      rw [ρc.cycle0 x hx, map_add, map_smul, h0, smul_zero, zero_add]
      exact γbd c _
    have eX : ∀ (X : FlowTriple P) (hX : r.Q.Supp X), μ X < n →
        ((Φ X).f 0).hom (Classical.choose (retQ X hX)).e = constEquiv R 1 := by
      intro X hX hXn
      exact hG.2.1 X hXn (hFs X hX) _ (Classical.choose (retQ X hX)).de
        (Classical.choose_spec (retQ X hX)).1
    have hlow : ∀ z ∈ T, ∃ c : FModule.Strata r.Q r₀, z ≤ c ∧ Low c := by
      intro z hz
      have hne : z.1 ≠ FlowFactors.top r₀ := fun h => hz (Subtype.ext h)
      rcases AugFund.exists_codim_one z.1 hne with ⟨X, Y, d, hd⟩ | ⟨X, d, hd⟩
      · obtain ⟨γ'⟩ := (FlowFactors.le_def _ _).mp hd
        have hfac : ∀ i, r.Q.Supp ((LiftData.Pc d).factor i) := fun i =>
          FModule.Supp.of_factors r.Q _ (γ'.intervalBlock i).word rfl (fun k => by
            rw [(γ'.intervalBlock i).factors k]; exact z.2 _)
        have hX : r.Q.Supp X := LiftData.Pf0 d ▸ hfac _
        have hY : r.Q.Supp Y := LiftData.Pf1 d ▸ hfac _
        have hXn : μ X < n := hr₀ ▸ (hμp d hX hY).1
        have hYn : μ Y < n := hr₀ ▸ (hμp d hX hY).2
        let c : FModule.Strata r.Q r₀ := ⟨LiftData.Pc d, hfac⟩
        have hcT : c ∈ T := by
          intro h
          have h1 : (LiftData.Pc d).m = 1 := congrArg (fun u : FModule.Strata r.Q r₀ => u.1.m) h
          rw [LiftData.Pm] at h1
          omega
        have hlt : ∀ i, μ (c.1.factor i) < n := by
          intro i
          have h2 : i.val < 2 := lt_of_lt_of_eq i.isLt (LiftData.Pm d)
          rcases Nat.lt_or_ge i.val 1 with h1 | h1
          · have e0 : i = ⟨0, by rw [show c.1.m = 2 from LiftData.Pm d]; omega⟩ :=
              Fin.ext (by show i.val = 0; omega)
            rw [e0, show c.1.factor _ = X from LiftData.Pf0 d]
            exact hXn
          · have e1 : i = ⟨1, by rw [show c.1.m = 2 from LiftData.Pm d]; omega⟩ :=
              Fin.ext (by show i.val = 1; omega)
            rw [e1, show c.1.factor _ = Y from LiftData.Pf1 d]
            exact hYn
        refine ⟨c, hd, hcT, βlow c hlt, ?_⟩
        let ρX := Classical.choose (retQ X hX)
        let ρY := Classical.choose (retQ Y hY)
        let κ := kap2 r.Q (LiftData.Pc d) (LiftData.Pm d) (LiftData.Pf0 d) (LiftData.Pf1 d)
        let ρc : Retr (C.obj c) := (ρX.tensor ρY).ofIso κ
        refine γcyc c ρc ?_
        have hκ : (κ.hom.f 0).hom ρc.e = FreeResolution.tensorElem (r.Q.obj X) (r.Q.obj Y)
            0 0 0 (add_zero 0) ρX.e ρY.e :=
          congrArg (fun φ => (φ.f 0).hom (ρX.tensor ρY).e) κ.inv_hom_id
        have hβ : β c ρc.e = 1 := by
          have e1 : AugFund.wordMap (B := W) Φ (LiftData.Pc d) ≫ W.compose (LiftData.Pc d) =
              κ.hom ≫ (Φ X ⊗ Φ Y) ≫ W.toFModuleData.prodMap d := by
            rw [compose_Pc W d, ← Category.assoc,
              AugFund.kap2_wordMap (B := W) Φ (LiftData.Pc d) (LiftData.Pm d) (LiftData.Pf0 d)
                (LiftData.Pf1 d), Category.assoc]
          have e2 : ((AugFund.wordMap (B := W) Φ c.1 ≫ W.compose c.1).f 0).hom ρc.e =
              constEquiv R 1 := by
            refine (congrArg (fun φ => (φ.f 0).hom ρc.e) e1).trans ?_
            show (((Φ X ⊗ Φ Y) ≫ W.toFModuleData.prodMap d).f 0).hom
              ((κ.hom.f 0).hom ρc.e) = constEquiv R 1
            rw [hκ, show W.toFModuleData.prodMap d = (λ_ (𝟙_ (SuperComplex R))).hom from
              constData_prodMap d]
            show ((λ_ (𝟙_ (SuperComplex R))).hom.f 0).hom
              (((Φ X ⊗ Φ Y).f 0).hom (FreeResolution.tensorElem (r.Q.obj X) (r.Q.obj Y)
                0 0 0 (add_zero 0) ρX.e ρY.e)) = constEquiv R 1
            erw [TwistedRelations.tensorElem_map]
            erw [eX X hX hXn, eX Y hY hYn]
            exact (constModule_prod (R := R) 1 1).trans (by rw [mul_one])
          exact (congrArg (constEquiv R).symm e2).trans ((constEquiv R).symm_apply_apply 1)
        have hq : q r₀ (((r.Q.compose c.1).f 0).hom ρc.e) = 1 := by
          have e3 : ((r.Q.compose c.1).f 0).hom ρc.e =
              ((r.Q.toFModuleData.prodMap d).f 0).hom (FreeResolution.tensorElem (r.Q.obj X)
                (r.Q.obj Y) 0 0 0 (add_zero 0) ρX.e ρY.e) := by
            refine (congrArg (fun φ => (φ.f 0).hom ρc.e) (compose_Pc r.Q d)).trans ?_
            exact congrArg ((r.Q.toFModuleData.prodMap d).f 0).hom hκ
          have e4 : ((r.π.app r₀).f 0).hom (((r.Q.toFModuleData.prodMap d).f 0).hom
                (FreeResolution.tensorElem (r.Q.obj X) (r.Q.obj Y) 0 0 0 (add_zero 0) ρX.e ρY.e)) =
              ((obsF.toFModuleData.prodMap d).f 0).hom (FreeResolution.tensorElem _ _ 0 0 0 rfl
                (AugFund.fc obsIso X) (AugFund.fc obsIso Y)) := by
            refine (congrArg (fun φ => (φ.f 0).hom (FreeResolution.tensorElem (r.Q.obj X)
              (r.Q.obj Y) 0 0 0 (add_zero 0) ρX.e ρY.e)) (comm_prodMap r.π d)).trans ?_
            show ((obsF.toFModuleData.prodMap d).f 0).hom
              (((r.π.app X ⊗ r.π.app Y).f 0).hom _) = _
            erw [TwistedRelations.tensorElem_map]
            erw [(Classical.choose_spec (retQ X hX)).1, (Classical.choose_spec (retQ Y hY)).1]
          obtain ⟨y, hy⟩ := AugFund.prod_fc obsIso hPin d (hFs X hX) (hFs Y hY) (hFs r₀ hr)
          rw [e3]
          show fo r₀ _ = 1
          rw [e4, ← sub_add_cancel (((obsF.toFModuleData.prodMap d).f 0).hom _)
            (AugFund.fc obsIso r₀), hy, map_add, fo_bd, zero_add]
          exact fo_one r₀ (hFs r₀ hr)
        rw [hγ, hβ, hq]
        exact sub_self _
      · obtain ⟨γ'⟩ := (FlowFactors.le_def _ _).mp hd
        have hfac : ∀ i, r.Q.Supp ((LiftData.Fc d).factor i) := fun i =>
          FModule.Supp.of_factors r.Q _ (γ'.intervalBlock i).word rfl (fun k => by
            rw [(γ'.intervalBlock i).factors k]; exact z.2 _)
        have hX : r.Q.Supp X := LiftData.Ff d ▸ hfac _
        have hXn : μ X < n := hr₀ ▸ hμf d hX
        let c : FModule.Strata r.Q r₀ := ⟨LiftData.Fc d, hfac⟩
        have hcT : c ∈ T := by
          intro h
          have h1 : (LiftData.Fc d).codim = (FlowFactors.top r₀).codim :=
            congrArg (fun u : FModule.Strata r.Q r₀ => u.1.codim) h
          exact LiftData.Fcodim d (h1.trans (FlowFactors.codim_top r₀))
        have hlt : ∀ i, μ (c.1.factor i) < n := by
          intro i
          have h2 : i.val < 1 := lt_of_lt_of_eq i.isLt (LiftData.Fm d)
          have e0 : i = ⟨0, by rw [show c.1.m = 1 from LiftData.Fm d]; omega⟩ :=
            Fin.ext (by show i.val = 0; omega)
          rw [e0, show c.1.factor _ = X from LiftData.Ff d]
          exact hXn
        refine ⟨c, hd, hcT, βlow c hlt, ?_⟩
        let ρX := Classical.choose (retQ X hX)
        let κ := kap1 r.Q (LiftData.Fc d) (LiftData.Fm d) (LiftData.Ff d)
        let ρc : Retr (C.obj c) := ρX.ofIso κ
        refine γcyc c ρc ?_
        have hκ : (κ.hom.f 0).hom ρc.e = ρX.e :=
          congrArg (fun φ => (φ.f 0).hom ρX.e) κ.inv_hom_id
        have hβ : β c ρc.e = 1 := by
          have e1 : AugFund.wordMap (B := W) Φ (LiftData.Fc d) ≫ W.compose (LiftData.Fc d) =
              κ.hom ≫ Φ X ≫ W.toFModuleData.faceMap d := by
            rw [compose_Fc W d, ← Category.assoc,
              AugFund.kap1_wordMap (B := W) Φ (LiftData.Fc d) (LiftData.Fm d) (LiftData.Ff d),
              Category.assoc]
          have e2 : ((AugFund.wordMap (B := W) Φ c.1 ≫ W.compose c.1).f 0).hom ρc.e =
              constEquiv R 1 := by
            refine (congrArg (fun φ => (φ.f 0).hom ρc.e) e1).trans ?_
            show ((Φ X ≫ W.toFModuleData.faceMap d).f 0).hom
              ((κ.hom.f 0).hom ρc.e) = constEquiv R 1
            rw [hκ, show W.toFModuleData.faceMap d = 𝟙 (𝟙_ (SuperComplex R)) from
              constData_faceMap d]
            exact eX X hX hXn
          exact (congrArg (constEquiv R).symm e2).trans ((constEquiv R).symm_apply_apply 1)
        have hq : q r₀ (((r.Q.compose c.1).f 0).hom ρc.e) = 1 := by
          have e3 : ((r.Q.compose c.1).f 0).hom ρc.e =
              ((r.Q.toFModuleData.faceMap d).f 0).hom ρX.e := by
            refine (congrArg (fun φ => (φ.f 0).hom ρc.e) (compose_Fc r.Q d)).trans ?_
            exact congrArg ((r.Q.toFModuleData.faceMap d).f 0).hom hκ
          have e4 : ((r.π.app r₀).f 0).hom (((r.Q.toFModuleData.faceMap d).f 0).hom ρX.e) =
              ((obsF.toFModuleData.faceMap d).f 0).hom (AugFund.fc obsIso X) := by
            refine (congrArg (fun φ => (φ.f 0).hom ρX.e) (comm_faceMap r.π d)).trans ?_
            exact congrArg ((obsF.toFModuleData.faceMap d).f 0).hom
              (Classical.choose_spec (retQ X hX)).1
          obtain ⟨y, hy⟩ := AugFund.face_fc obsIso hPin d (hFs X hX) (hFs r₀ hr)
          rw [e3]
          show fo r₀ _ = 1
          rw [e4, ← sub_add_cancel (((obsF.toFModuleData.faceMap d).f 0).hom _)
            (AugFund.fc obsIso r₀), hy, map_add, fo_bd, zero_add]
          exact fo_one r₀ (hFs r₀ hr)
        rw [hγ, hβ, hq]
        exact sub_self _
    have γcomp : ∀ (y z : FModule.Strata r.Q r₀) (h : y ≤ z), z ∈ T → ∀ x : (C.obj y).X 0,
        γ z (((C.map (homOfLE h)).f 0).hom x) = γ y x := by
      intro y z h hz x
      obtain ⟨c, hzc, -, hβ, -⟩ := hlow z hz
      have h1 : β z (((C.map (homOfLE h)).f 0).hom x) = β y x := by
        rw [← hβ z hzc, map_apply_trans, hβ y (h.trans hzc)]
      rw [hγ, hγ, h1, qcomp y z h x]
    have γ0 : ∀ y ∈ T, ∀ x : (C.obj y).X 0, ((C.obj y).d 0 1).hom x = 0 → γ y x = 0 := by
      intro y hy x hx
      obtain ⟨c, hyc, -, hβ, hcyc⟩ := hlow y hy
      have h1 : γ c (((C.map (homOfLE hyc)).f 0).hom x) = γ y x := by
        rw [hγ, hγ, hβ y hyc, qcomp y c hyc x]
      rw [← h1]
      refine hcyc _ ?_
      rw [hom_d_comm, hx, map_zero]
    obtain ⟨g, hg1, hg2⟩ := extend_null C T hT hA hL 0 1 le_rfl (by norm_num) γ γcomp γ0
    obtain ⟨k, hk, -⟩ := AugFund.latch_top r.Q r.Qcof r₀ hr 1 (ModuleCat.of R R)
      (ModuleCat.of R PUnit) 0 (fun x => ⟨0, Subsingleton.elim _ _⟩)
      (fun y => ModuleCat.ofHom (g y)) 0
      (fun y z h hz => by
        apply ModuleCat.hom_ext
        exact LinearMap.ext fun x => hg1 y z h (ne_of_lt hz) x)
      (fun y hy => by rw [comp_zero, comp_zero])
    set τ := CofibrantExists.topIso r.Q r₀ with hτ
    let kk : (r.Q.obj r₀).X 1 →ₗ[R] R := k.hom ∘ₗ (τ.inv.f 1).hom
    let Ψ0 : (r.Q.obj r₀).X 0 →ₗ[R] R := q r₀ + kk ∘ₗ ((r.Q.obj r₀).d 0 1).hom
    have Ψ0bd : ∀ y : (r.Q.obj r₀).X (-1), Ψ0 (((r.Q.obj r₀).d (-1) 0).hom y) = 0 := by
      intro y
      have hdd : ((r.Q.obj r₀).d 0 1).hom (((r.Q.obj r₀).d (-1) 0).hom y) = 0 :=
        congrArg (fun φ => φ.hom y) ((r.Q.obj r₀).d_comp_d (-1) 0 1)
      show q r₀ _ + kk (((r.Q.obj r₀).d 0 1).hom _) = 0
      rw [hdd, map_zero, add_zero]
      exact q_bd r₀ y
    let Ψ : r.Q.obj r₀ ⟶ W.obj r₀ := toUnit (r.Q.obj r₀) Ψ0 Ψ0bd
    have Ψapp : ∀ w : (r.Q.obj r₀).X 0, (Ψ.f 0).hom w = constEquiv R (Ψ0 w) := fun w =>
      toUnit_zero _ _ _ w
    have Ψcomp : ∀ y ∈ T, r.Q.compose y.1 ≫ Ψ =
        AugFund.wordMap (B := W) Φ y.1 ≫ W.compose y.1 := by
      intro y hy
      refine unit_hom_ext (C := C.obj y) _ _ fun x => ?_
      have hyt : y < FModule.Strata.top r.Q r₀ hr :=
        lt_of_le_of_ne (FModule.Strata.le_top r.Q r₀ hr y) hy
      have hcy : C.map (homOfLE hyt.le) ≫ τ.hom = r.Q.compose y.1 := by
        obtain ⟨d⟩ := (FlowFactors.le_def _ _).mp (FlowFactors.le_top y.1)
        rw [CofibrantExists.qFunctor_map r.Q r.Q r₀ hyt.le d, hτ, CofibrantExists.topIso_hom]
        exact (r.Q.blockArrow_laws d).1
      have hcy' : C.map (homOfLE hyt.le) = r.Q.compose y.1 ≫ τ.inv := by
        rw [← hcy, Category.assoc, τ.hom_inv_id]
        exact (Category.comp_id _).symm
      have h1 : kk (((r.Q.obj r₀).d 0 1).hom (((r.Q.compose y.1).f 0).hom x)) = γ y x := by
        have e1 : (τ.inv.f 1).hom (((r.Q.obj r₀).d 0 1).hom (((r.Q.compose y.1).f 0).hom x)) =
            ((C.map (homOfLE hyt.le)).f 1).hom (((C.obj y).d 0 1).hom x) := by
          rw [← hom_d_comm τ.inv 0 1, ← hom_d_comm (C.map (homOfLE hyt.le)) 0 1]
          exact congrArg _ (congrArg (fun φ => (φ.f 0).hom x) hcy').symm
        have e2 : k.hom (((C.map (homOfLE hyt.le)).f 1).hom (((C.obj y).d 0 1).hom x)) =
            g y (((C.obj y).d 0 1).hom x) :=
          congrArg (fun φ => φ.hom (((C.obj y).d 0 1).hom x)) (hk y hyt)
        show k.hom ((τ.inv.f 1).hom _) = γ y x
        rw [e1, e2]
        exact hg2 y hy x
      show (Ψ.f 0).hom (((r.Q.compose y.1).f 0).hom x) = _
      rw [Ψapp]
      show constEquiv R (q r₀ (((r.Q.compose y.1).f 0).hom x) +
        kk (((r.Q.obj r₀).d 0 1).hom (((r.Q.compose y.1).f 0).hom x))) = _
      rw [h1, hγ, add_sub_cancel]
      exact (constEquiv R).apply_symm_apply _
    refine ⟨Ψ, fun X Y d => ?_, fun X d => ?_, fun _ w hw hπw => ?_⟩
    · by_cases h : r.Q.Supp X ∧ r.Q.Supp Y
      swap
      · exact (zsrc_prod h).eq_of_src _ _
      have hfac : ∀ i, r.Q.Supp ((LiftData.Pc d).factor i) := by
        intro i
        have h2 : i.val < 2 := lt_of_lt_of_eq i.isLt (LiftData.Pm d)
        rcases Nat.lt_or_ge i.val 1 with h1 | h1
        · have e0 : i = ⟨0, by rw [LiftData.Pm]; omega⟩ := Fin.ext (by show i.val = 0; omega)
          rw [e0, LiftData.Pf0 d]
          exact h.1
        · have e1 : i = ⟨1, by rw [LiftData.Pm]; omega⟩ := Fin.ext (by show i.val = 1; omega)
          rw [e1, LiftData.Pf1 d]
          exact h.2
      let c : FModule.Strata r.Q r₀ := ⟨LiftData.Pc d, hfac⟩
      have hcT : c ∈ T := by
        intro h'
        have h1 : (LiftData.Pc d).m = 1 := congrArg (fun u : FModule.Strata r.Q r₀ => u.1.m) h'
        rw [LiftData.Pm] at h1
        omega
      let κ := kap2 r.Q (LiftData.Pc d) (LiftData.Pm d) (LiftData.Pf0 d) (LiftData.Pf1 d)
      have h1 : r.Q.compose (LiftData.Pc d) ≫ Ψ =
          AugFund.wordMap (B := W) Φ (LiftData.Pc d) ≫ W.compose (LiftData.Pc d) := Ψcomp c hcT
      rw [compose_Pc r.Q d, compose_Pc W d, Category.assoc, ← Category.assoc
        (AugFund.wordMap (B := W) Φ _), AugFund.kap2_wordMap (B := W) Φ (LiftData.Pc d)
          (LiftData.Pm d) (LiftData.Pf0 d) (LiftData.Pf1 d), Category.assoc] at h1
      exact (cancel_epi _).1 h1
    · by_cases hX : r.Q.Supp X
      swap
      · exact (hzero X hX).eq_of_src _ _
      have hfac : ∀ i, r.Q.Supp ((LiftData.Fc d).factor i) := by
        intro i
        have h2 : i.val < 1 := lt_of_lt_of_eq i.isLt (LiftData.Fm d)
        have e0 : i = ⟨0, by rw [LiftData.Fm]; omega⟩ := Fin.ext (by show i.val = 0; omega)
        rw [e0, LiftData.Ff d]
        exact hX
      let c : FModule.Strata r.Q r₀ := ⟨LiftData.Fc d, hfac⟩
      have hcT : c ∈ T := by
        intro h'
        have h1 : (LiftData.Fc d).codim = (FlowFactors.top r₀).codim :=
          congrArg (fun u : FModule.Strata r.Q r₀ => u.1.codim) h'
        exact LiftData.Fcodim d (h1.trans (FlowFactors.codim_top r₀))
      have h1 : r.Q.compose (LiftData.Fc d) ≫ Ψ =
          AugFund.wordMap (B := W) Φ (LiftData.Fc d) ≫ W.compose (LiftData.Fc d) := Ψcomp c hcT
      rw [compose_Fc r.Q d, compose_Fc W d, Category.assoc, ← Category.assoc
        (AugFund.wordMap (B := W) Φ _), AugFund.kap1_wordMap (B := W) Φ (LiftData.Fc d)
          (LiftData.Fm d) (LiftData.Ff d), Category.assoc] at h1
      exact (cancel_epi _).1 h1
    · rw [Ψapp]
      show constEquiv R (q r₀ w + kk (((r.Q.obj r₀).d 0 1).hom w)) = _
      rw [hw, map_zero, add_zero]
      show constEquiv R (fo r₀ (((r.π.app r₀).f 0).hom w)) = _
      rw [hπw, fo_one r₀ (hFs r₀ hr)]
  have step : ∀ n (Φ : ∀ v, r.Q.obj v ⟶ W.obj v), Good n Φ →
      ∃ Φ' : ∀ v, r.Q.obj v ⟶ W.obj v, Good (n + 1) Φ' ∧ ∀ v, μ v < n → Φ' v = Φ v := by
    intro n Φ hG
    let Ψ : ∀ v, r.Q.obj v ⟶ W.obj v := fun v =>
      if h : μ v = n then Classical.choose (ext n Φ hG v h) else Φ v
    have Ψs : ∀ v, μ v = n →
        (∀ (X Y : FlowTriple P) (d : ProdDatum v X Y),
          r.Q.toFModuleData.prodMap d ≫ Ψ v = (Φ X ⊗ Φ Y) ≫ W.toFModuleData.prodMap d) ∧
        (∀ (X : FlowTriple P) (d : FaceDatum v X),
          r.Q.toFModuleData.faceMap d ≫ Ψ v = Φ X ≫ W.toFModuleData.faceMap d) ∧
        (F.X.Supp v → CYC v (Ψ v)) := by
      intro v h
      simp only [Ψ, dif_pos h]
      exact Classical.choose_spec (ext n Φ hG v h)
    let γv : FlowTriple P → H := fun v => (SystemLift.gel F.gen v)⁻¹
    let Φ' : ∀ v, r.Q.obj v ⟶ W.obj v := fun v =>
      if S v then Φ₀ v
      else if μ v = n then act (γv v) v ≫ Ψ (F.gen.triple (γv v) v) else Φ v
    have hS' : ∀ v, S v → Φ' v = Φ₀ v := fun v hv => if_pos hv
    have oldlt : ∀ v, μ v < n → Φ' v = Φ v := by
      intro v h
      by_cases hv : S v
      · rw [hS' v hv, hG.2.2.2 v hv]
      · simp only [Φ', if_neg hv, if_neg (ne_of_lt h)]
    have new : ∀ v, ¬ S v → μ v = n → Φ' v = act (γv v) v ≫ Ψ (F.gen.triple (γv v) v) := by
      intro v hns h
      simp only [Φ', if_neg hns, if_pos h]
    have inv : ∀ (g : H) v, μ v < n + 1 → act g v ≫ Φ' (F.gen.triple g v) = Φ' v := by
      intro g v hv
      by_cases hvS : S v
      · rw [hS' v hvS, hS' _ ((hS_act g v).mpr hvS)]
        exact hΦ₀_inv g v hvS
      rcases Nat.lt_succ_iff_lt_or_eq.1 hv with h | h
      · rw [oldlt v h, oldlt _ (by rw [hμt]; exact h)]
        exact hG.2.2.1 g v h
      have hgvS : ¬ S (F.gen.triple g v) := fun hc => hvS ((hS_act g v).mp hc)
      rw [new v hvS h, new _ hgvS (by rw [hμt]; exact h)]
      have key : ∀ γ' : H, γ' = (g * SystemLift.gel F.gen v)⁻¹ →
          act g v ≫ act γ' (F.gen.triple g v) ≫
              Ψ (F.gen.triple γ' (F.gen.triple g v)) =
            act (γv v) v ≫ Ψ (F.gen.triple (γv v) v) := by
        intro γ' hγ'
        have hmg : γ' * g = γv v := by
          rw [hγ']
          show (g * SystemLift.gel F.gen v)⁻¹ * g = (SystemLift.gel F.gen v)⁻¹
          rw [mul_inv_rev, inv_mul_cancel_right]
        have h1 : HEq (act (γv v) v) (act g v ≫ act γ' (F.gen.triple g v)) := by
          have h2 := hmul γ' g v
          rwa [hmg] at h2
        have e1 : F.gen.triple (γv v) v = F.gen.triple γ' (F.gen.triple g v) := by
          rw [← F.gen.triple_mul, hmg]
        rw [← Category.assoc]
        exact (conj_act (ρ := F.gen) act (W := 𝟙_ (SuperComplex R)) Ψ (γv v)
          (act g v ≫ act γ' (F.gen.triple g v)) h1 e1).symm
      exact key _ (congrArg (·⁻¹) (SystemLift.gel_triple F.gen g v))
    have cyc : ∀ v, μ v < n + 1 → F.X.Supp v → CYC v (Φ' v) := by
      intro v hv hF
      by_cases hvS : S v
      · rw [hS' v hvS]
        exact hΦ₀_cyc v hvS hF
      rcases Nat.lt_succ_iff_lt_or_eq.1 hv with h | h
      · rw [oldlt v h]
        exact hG.2.1 v h hF
      intro w hw hπw
      rw [new v hvS h]
      have ha : μ (F.gen.triple (γv v) v) = n := by rw [hμt]; exact h
      have hFa : F.X.Supp (F.gen.triple (γv v) v) := F.suppAct _ _ hF
      show ((Ψ (F.gen.triple (γv v) v)).f 0).hom (((act (γv v) v).f 0).hom w) = constEquiv R 1
      obtain ⟨φ, -, nat, heq⟩ := hact (γv v) v
      obtain ⟨y, hy⟩ := AugFund.act_fc obsIso (obsA := obsA) (γv v) v hF hFa φ nat heq
      refine cyc' _ _ ((Ψs _ ha).2.2 hFa) _ ?_ y ?_
      · rw [hom_d_comm, hw, map_zero]
      · have h1 : ((r.π.app (F.gen.triple (γv v) v)).f 0).hom (((act (γv v) v).f 0).hom w) =
            ((obsA (γv v) v).f 0).hom (AugFund.fc obsIso v) := by
          rw [← hπw]
          exact congrArg (fun φ => (φ.f 0).hom w) (hπ (γv v) v).symm
        rw [h1]
        exact hy
    have elem : ∀ v, μ v < n + 1 → E Φ' v := by
      intro v hv
      by_cases hvS : S v
      · refine ⟨fun X Y d => ?_, fun X d => ?_⟩
        · have hXY := hS_prod v X Y d hvS
          rw [hS' v hvS, hS' X hXY.1, hS' Y hXY.2]
          exact hΦ₀_prod v X Y d hvS
        · have hX := hS_face v X d hvS
          rw [hS' v hvS, hS' X hX]
          exact hΦ₀_face v X d hvS
      rcases Nat.lt_succ_iff_lt_or_eq.1 hv with h | h
      · refine ⟨fun X Y d => ?_, fun X d => ?_⟩
        · by_cases hs : r.Q.Supp X ∧ r.Q.Supp Y
          swap
          · have hz : IsZero (r.Q.obj X ⊗ r.Q.obj Y) := by
              by_cases hX : r.Q.Supp X
              · exact SuperComplex.isZero_tensor_right R _ (hzero Y fun hY => hs ⟨hX, hY⟩)
              · exact SuperComplex.isZero_tensor_left R (hzero X hX) _
            exact hz.eq_of_src _ _
          have hXY := hμp d hs.1 hs.2
          rw [oldlt v h, oldlt X (hXY.1.trans h), oldlt Y (hXY.2.trans h)]
          exact (hG.1 v h).1 X Y d
        · by_cases hs : r.Q.Supp X
          swap
          · exact (hzero X hs).eq_of_src _ _
          rw [oldlt v h, oldlt X ((hμf d hs).trans h)]
          exact (hG.1 v h).2 X d
      have ha : μ (F.gen.triple (γv v) v) = n := by rw [hμt]; exact h
      refine ⟨fun X Y d => ?_, fun X d => ?_⟩
      · by_cases hs : r.Q.Supp X ∧ r.Q.Supp Y
        swap
        · have hz : IsZero (r.Q.obj X ⊗ r.Q.obj Y) := by
            by_cases hX : r.Q.Supp X
            · exact SuperComplex.isZero_tensor_right R _ (hzero Y fun hY => hs ⟨hX, hY⟩)
            · exact SuperComplex.isZero_tensor_left R (hzero X hX) _
          exact hz.eq_of_src _ _
        have hXY := hμp d hs.1 hs.2
        have hX : μ X < n := h ▸ hXY.1
        have hY : μ Y < n := h ▸ hXY.2
        obtain ⟨d', hk, hq'⟩ := trans_prod F.gen (γv v) d
        have c1 := hpr (γv v) v X Y d d' hk hq'
        have c2 := (Ψs _ ha).1 _ _ d'
        have c3 : (act (γv v) X ⊗ act (γv v) Y) ≫
            (Φ (F.gen.triple (γv v) X) ⊗ Φ (F.gen.triple (γv v) Y)) = Φ X ⊗ Φ Y := by
          rw [← tensor_comp]
          erw [hG.2.2.1 (γv v) X hX, hG.2.2.1 (γv v) Y hY]
        have c4 : W.toFModuleData.prodMap d' = W.toFModuleData.prodMap d :=
          (constData_prodMap d').trans (constData_prodMap d).symm
        rw [new v hvS h, oldlt X hX, oldlt Y hY, ← Category.assoc, c1, Category.assoc]
        erw [c2, ← Category.assoc, c3]
        rw [c4]
      · by_cases hs : r.Q.Supp X
        swap
        · exact (hzero X hs).eq_of_src _ _
        have hX : μ X < n := h ▸ hμf d hs
        obtain ⟨d', hk⟩ := trans_face F.gen (γv v) d
        have c1 := hfa (γv v) v X d d' hk
        have c2 := (Ψs _ ha).2.1 _ d'
        have c4 : W.toFModuleData.faceMap d' = W.toFModuleData.faceMap d :=
          (constData_faceMap d').trans (constData_faceMap d).symm
        rw [new v hvS h, oldlt X hX, ← Category.assoc, c1, Category.assoc]
        erw [c2, ← Category.assoc, hG.2.2.1 (γv v) X hX]
        exact ((congrArg (Φ X ≫ ·) (constData_faceMap d)).trans (Category.comp_id _)).symm
    exact ⟨Φ', ⟨elem, cyc, inv, hS'⟩, oldlt⟩
  have base : Good 0 (fun v => if S v then Φ₀ v else 0) :=
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ hv => if_pos hv⟩
  let seq : ∀ n, {Φ : ∀ v, r.Q.obj v ⟶ W.obj v // Good n Φ} := fun n =>
    Nat.rec (motive := fun n => {Φ : ∀ v, r.Q.obj v ⟶ W.obj v // Good n Φ})
      ⟨fun v => if S v then Φ₀ v else 0, base⟩
      (fun n p => ⟨Classical.choose (step n p.1 p.2),
        (Classical.choose_spec (step n p.1 p.2)).1⟩) n
  have hseq : ∀ n v, μ v < n → (seq (n + 1)).1 v = (seq n).1 v := fun n v h =>
    (Classical.choose_spec (step n (seq n).1 (seq n).2)).2 v h
  have cons : ∀ n m, n ≤ m → ∀ v, μ v < n → (seq m).1 v = (seq n).1 v := by
    intro n m h
    induction h with
    | refl => intro _ _; rfl
    | step h ih =>
      intro v hv
      rw [hseq _ v (lt_of_lt_of_le hv h), ih v hv]
  let Φ : ∀ v, r.Q.obj v ⟶ W.obj v := fun v => (seq (μ v + 1)).1 v
  have hΦ : ∀ n v, μ v < n → Φ v = (seq n).1 v := fun n v h =>
    (cons (μ v + 1) n h v (Nat.lt_succ_self _)).symm
  have hΦS : ∀ v, S v → Φ v = Φ₀ v := fun v hv => (seq (μ v + 1)).2.2.2.2 v hv
  have hE : ∀ t, E Φ t := by
    intro t
    have hG := (seq (μ t + 1)).2
    have hΦt : Φ t = (seq (μ t + 1)).1 t := rfl
    refine ⟨fun X Y d => ?_, fun X d => ?_⟩
    · by_cases hs : r.Q.Supp X ∧ r.Q.Supp Y
      swap
      · have hz : IsZero (r.Q.obj X ⊗ r.Q.obj Y) := by
          by_cases hX : r.Q.Supp X
          · exact SuperComplex.isZero_tensor_right R _ (hzero Y fun hY => hs ⟨hX, hY⟩)
          · exact SuperComplex.isZero_tensor_left R (hzero X hX) _
        exact hz.eq_of_src _ _
      have hXY := hμp d hs.1 hs.2
      rw [hΦt, hΦ _ X (Nat.lt_succ_of_lt hXY.1), hΦ _ Y (Nat.lt_succ_of_lt hXY.2)]
      exact (hG.1 t (Nat.lt_succ_self _)).1 X Y d
    · by_cases hs : r.Q.Supp X
      swap
      · exact (hzero X hs).eq_of_src _ _
      rw [hΦt, hΦ _ X (Nat.lt_succ_of_lt (hμf d hs))]
      exact (hG.1 t (Nat.lt_succ_self _)).2 X d
  have hinv : ∀ (g : H) t, act g t ≫ Φ (F.gen.triple g t) = Φ t := by
    intro g t
    rw [hΦ (μ t + 1) (F.gen.triple g t) (by rw [hμt]; omega)]
    exact (seq (μ t + 1)).2.2.2.1 g t (Nat.lt_succ_self _)
  let fm : FModule.Hom r.Q W :=
    { app := Φ
      comm_prod := fun t k q' hl hr => by
        have h := (hE t).1 _ _
          (⟨k, q', hl, hr, rfl, rfl⟩ : ProdDatum t (t.left k q' hl) (t.right k q' hr))
        rw [prodMap_mk, prodMap_mk] at h
        exact h.symm
      comm_face := fun t k h0 hn => by
        have h := (hE t).2 _ (⟨k, h0, hn, rfl⟩ : FaceDatum t (t.omit k h0 hn))
        rw [faceMap_mk, faceMap_mk] at h
        exact h.symm }
  refine ⟨fm, hΦS, fun t ht w hw hπw => ?_, fun g t w => ?_⟩
  · exact (seq (μ t + 1)).2.2.1 t (Nat.lt_succ_self _) ht w hw hπw
  · exact congrArg (constEquiv R).symm (congrArg (fun φ => (φ.f 0).hom w) (hinv g t))

end ImplicitAtlas.Full.FA.ResolutionKan
end
