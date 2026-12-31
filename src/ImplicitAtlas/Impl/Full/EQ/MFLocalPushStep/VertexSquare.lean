import ImplicitAtlas.Impl.Full.EQ.MFLocalPushStep.PairSquare

/-!
# Vertex fixed-chain square for `EQ_MF_LOCAL_PUSH_STEP`

Proves `vertex_fixed_square`: at each vertex `U` and cochain degree `q`, the local obstruction
pushforward `VA.Offset.map` intertwines `(F.termRel U U le_rfl).comp` with
`G.comp ≫ (shiftCxZeroIso O'.cx).hom`.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped Classical DirectSum TensorProduct

namespace ImplicitAtlas.Full.EQ.MFLocalPushStep

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Full.FA.AugmentedFlow

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

lemma castX_trans {R : Type} [CommRing R] (C : HA.ComplexOf R) {a b c : ℤ}
    (h1 : a = b) (h2 : b = c) (x : C.X a) :
    HA.castX C h2 (HA.castX C h1 x) = HA.castX C (h1.trans h2) x := by subst h1; subst h2; rfl

lemma castX_natural {R : Type} [CommRing R] {C D : HA.ComplexOf R} (f : C ⟶ D)
    {a b : ℤ} (h : a = b) (x : C.X a) :
    (f.f b).hom (HA.castX C h x) = HA.castX D h ((f.f a).hom x) := by subst h; rfl

lemma XIsoOfEq_hom_eq {R : Type} [CommRing R] (C : HA.ComplexOf R) {a b : ℤ}
    (h : a = b) (x : C.X a) : (C.XIsoOfEq h).hom.hom x = HA.castX C h x := by subst h; rfl

lemma shiftCx_eqToHom_f {R : Type} [CommRing R] (C : HA.ComplexOf R) {a b : ℤ}
    (h : a = b) (q : ℤ) (x : C.X (q - a)) :
    ((eqToHom (congrArg (fun k => shiftCx k C) h)).f q).hom x =
      HA.castX C (by omega : q - a = q - b) x := by subst h; rfl

private lemma extendXIso_hom_eq {R : Type} [CommRing R]
    (K : ChainComplex (ModuleCat.{0} R) ℕ) (m q : ℤ) (n : ℕ)
    (hq : (chainIndex m).f n = q) (x : ((HA.regradeFunctor R m).obj K).X q) :
    (K.extendXIso (chainIndex m) hq).hom.hom x =
      (HA.regradeIso R m K n).hom.hom (HA.castX ((HA.regradeFunctor R m).obj K) hq.symm x) := by subst hq; rfl

private lemma extendXIso_inv_eq {R : Type} [CommRing R]
    (K : ChainComplex (ModuleCat.{0} R) ℕ) (m q : ℤ) (n : ℕ)
    (hq : (chainIndex m).f n = q) (x : K.X n) :
    (K.extendXIso (chainIndex m) hq).inv.hom x =
      HA.castX ((HA.regradeFunctor R m).obj K) hq ((HA.regradeIso R m K n).inv.hom x) := by subst hq; rfl

private lemma isZero_eq {R : Type} [CommRing R] {M : ModuleCat.{0} R} (h0 : IsZero M)
    (a b : M) : a = b := by
  have h : ModuleCat.ofHom (LinearMap.toSpanSingleton R M a) =
      ModuleCat.ofHom (LinearMap.toSpanSingleton R M b) := h0.eq_of_tgt _ _
  simpa [LinearMap.toSpanSingleton_apply] using congrArg (fun f : ModuleCat.of R R ⟶ M => f.hom (1 : R)) h

private lemma castX_zero {R : Type} [CommRing R] (C : HA.ComplexOf R) {a b : ℤ} (h : a = b) :
    HA.castX C h 0 = 0 := by subst h; rfl

private lemma offsetMap_apply {R : Type} [CommRing R] {K L : ChainComplex (ModuleCat.{0} R) ℕ}
    (d dimE : ℤ) (f : K ⟶ L) {q : ℤ} (hq : q ≤ dimE)
    (x : ((HA.regradeFunctor R (d + dimE)).obj K).X (d + q)) :
    ((VA.Offset.map d dimE f).f q).hom x =
      (L.extendXIso (chainIndex dimE) (VA.Offset.targetEq dimE hq)).inv.hom
        ((f.f (dimE - q).toNat).hom
          ((K.extendXIso (chainIndex (d + dimE)) (VA.Offset.sourceEq d dimE hq)).hom.hom x)) := by
  change (VA.Offset.component d dimE f q).hom x = _
  unfold VA.Offset.component
  rw [dif_pos hq]
  rfl

private lemma tmul_map_comp_apply {R : Type} [CommRing R]
    {M₁ M₂ M₃ N : Type} [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃]
    [AddCommMonoid N] [Module R M₁] [Module R M₂] [Module R M₃] [Module R N]
    (f : M₂ →ₗ[R] M₃) (g : M₁ →ₗ[R] M₂) (x : M₁ ⊗[R] N) :
    TensorProduct.map f LinearMap.id (TensorProduct.map g LinearMap.id x) =
      TensorProduct.map (f ∘ₗ g) LinearMap.id x := by
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp]

private lemma shiftZero_regrade_cast {R : Type} [CommRing R]
    {K L : ChainComplex (ModuleCat.{0} R) ℕ} (m m' : ℤ) (n n' : ℕ) (q : ℤ)
    (hq : (chainIndex m).f n = q) (hq' : (chainIndex m').f n' = q)
    (f : (HA.regradeFunctor R m).obj K ⟶
      FA.AugmentedFlow.shiftCx 0 ((HA.regradeFunctor R m').obj L))
    (x : K.X n) :
    (L.extendXIso (chainIndex m') hq').hom.hom
      (((shiftCxZeroIso ((HA.regradeFunctor R m').obj L)).hom.f q).hom
        ((f.f q).hom ((K.extendXIso (chainIndex m) hq).inv.hom x))) =
    (HA.regradeIso R m' L n').hom.hom
      (HA.castX ((HA.regradeFunctor R m').obj L)
        (by
          have h1 : m - (n : ℤ) = q := hq
          have h2 : m' - (n' : ℤ) = q := hq'
          omega : m - (n : ℤ) - 0 = m' - (n' : ℤ))
        ((f.f (m - (n : ℤ))).hom ((HA.regradeIso R m K n).inv.hom x))) := by
  have h1 : m - (n : ℤ) = q := hq
  have h2 : m' - (n' : ℤ) = q := hq'
  subst hq
  change (L.extendXIso (chainIndex m') hq').hom.hom
    (HA.castX ((HA.regradeFunctor R m').obj L) (by omega)
      ((f.f (m - (n : ℤ))).hom ((K.extendXIso (chainIndex m) rfl).inv.hom x))) = _
  rw [extendXIso_inv_eq, extendXIso_hom_eq, castX_trans]
  rfl

private lemma extendXIso_cancel {R : Type} [CommRing R]
    {K L : ChainComplex (ModuleCat.{0} R) ℕ} (m q : ℤ) {k0 k1 k2 : ℕ}
    (h1 : k0 = k1) (h2 : k1 = k2)
    (hq0 : (chainIndex m).f k0 = q) (hq2 : (chainIndex m).f k2 = q)
    (f : K ⟶ L) (w : K.X k0) :
    (L.extendXIso (chainIndex m) hq2).hom.hom
      ((L.extendXIso (chainIndex m) hq0).inv.hom ((f.f k0).hom w)) =
    (eqToHom (congrArg L.X h2)).hom
      ((f.f k1).hom ((eqToHom (congrArg K.X h1)).hom w)) := by
  subst h1; subst h2
  simp only [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply]
  exact (L.extendXIso (chainIndex m) hq2).toLinearEquiv.apply_symm_apply ((f.f k0).hom w)

private lemma regrade_step_cast {R : Type} [CommRing R]
    {K L : ChainComplex (ModuleCat.{0} R) ℕ} (c c' δ q q' : ℤ) {m n n' : ℕ}
    (hm : m = n') (hq' : q - -δ = q')
    (hsrcK : (chainIndex c).f n = q) (hsrcL : (chainIndex c').f m = q')
    (f : (HA.regradeFunctor R c).obj K ⟶
      FA.AugmentedFlow.shiftCx (-δ) ((HA.regradeFunctor R c').obj L))
    (z : ((HA.regradeFunctor R c).obj K).X q) :
    (eqToHom (congrArg L.X hm)).hom
      ((L.extendXIso (chainIndex c') hsrcL).hom.hom
        (HA.castX ((HA.regradeFunctor R c').obj L) hq' ((f.f q).hom z))) =
    (HA.regradeIso R c' L n').hom.hom
      (HA.castX ((HA.regradeFunctor R c').obj L)
        (by
          have h1 : c - (n : ℤ) = q := hsrcK
          have h2 : c' - (m : ℤ) = q' := hsrcL
          omega : c - (n : ℤ) - -δ = c' - (n' : ℤ))
        ((f.f (c - (n : ℤ))).hom
          ((HA.regradeIso R c K n).inv.hom
            ((K.extendXIso (chainIndex c) hsrcK).hom.hom z)))) := by
  subst hm; subst hq'; subst hsrcK
  have hz : z = (HA.regradeIso R c K n).inv.hom
      ((K.extendXIso (chainIndex c) rfl).hom.hom z) :=
    ((K.extendXIso (chainIndex c) rfl).toLinearEquiv.symm_apply_apply z).symm.trans
      (extendXIso_inv_eq K c _ n rfl _)
  rw [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply, extendXIso_hom_eq, castX_trans]
  exact congrArg (fun u => (HA.regradeIso R c' L m).hom.hom
    (HA.castX ((HA.regradeFunctor R c').obj L) _ ((f.f ((chainIndex c).f n)).hom u))) hz

private lemma readFixed_eqToHom {R : Type} [CommRing R] {I A : Type} {Y : MFSet I}
    {X : Type} [TopologicalSpace X] {T : Set X} {ι : Type} [DecidableEq ι] [Fintype ι]
    (L : GA.Labels.{0,0} ι) (rel : MFPairModel Y A T R)
    (act : GA.Gamma L Finset.univ → (rel.C ⟶ rel.C))
    {m m' : ℕ} (hm : m = m')
    (x : (VA.fixedChains R L Finset.univ rel.C act).X m) :
    readFixed L rel act m'
        ((eqToHom (congrArg (VA.fixedChains R L Finset.univ rel.C act).X hm)).hom x) =
      TensorProduct.map (pairCast R hm).toLinearMap LinearMap.id (readFixed L rel act m x) := by
  subst hm
  rw [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply, pairCast_rfl_toLinearMap,
    TensorProduct.map_id, LinearMap.id_apply]

/-- Vertex fixed-chain naturality square at vertex `U` and cochain degree `q`. -/
theorem vertex_fixed_square
    {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {D : FA.FlowCategoryDiagram Z P}
    {Ab : FA.CornerAtlas D} [∀ t, Finite (Ab.index t)] {R : Type} [CommRing R]
    (geom : FA.AugmentedFlow.AugmentationData Ab R)
    {I : Type} (Y : MFSet I) {t : FA.FlowTriple P} {s u s' u' : D.X.Strata t}
    (h : s ≤ u) (i : s' ≤ u') (l : s ≤ s') (r : u' ≤ u)
    (M : MFAtlasAssembly (closedA geom t h) Y
      (implicitAtlasIndex D Ab.index t) R (geom.units t u))
    (N : MFAtlasAssembly (closedA geom t i) Y
      (implicitAtlasIndex D Ab.index t) R (geom.units t u'))
    (O : MFObstructionModel Y (implicitAtlasIndex D Ab.index t) R
      (Ab.atlas t u).atlas.lab Finset.univ)
    (O' : MFObstructionModel Y (implicitAtlasIndex D Ab.index t) R
      (Ab.atlas t u').atlas.lab Finset.univ)
    (p : MFLocalPush M O) (p' : MFLocalPush N O')
    (j : FA.cornerIndex D Ab.index t u → FA.cornerIndex D Ab.index t u')
    (hj : Function.Injective j) (hjr : ∀ a, j a = FA.restrIdx Ab.index r a)
    (F : MFAtlasStep (A := closedA geom t h) (A' := closedA geom t i)
      (units := geom.units t u) (units' := geom.units t u')
      (src := M) (tgt := N) (j := j) (hj := hj)
      ((s.codim : ℤ) - (s'.codim : ℤ))
      (step := fun U V hUV => CellSteps.transStep geom h i l r Y U V hUV j hj hjr))
    (G : FixedStepFormula (δ := 0)
      (L := (Ab.atlas t u).atlas.lab) (L' := (Ab.atlas t u').atlas.lab)
      (step := CellSteps.transObsStep geom h i l r Y)
      (M := O.raw) (N := O'.raw) (act := O.act) (act' := O'.act)
      (GA.dimE (Ab.atlas t u).atlas.lab Finset.univ : ℤ)
      (GA.dimE (Ab.atlas t u').atlas.lab Finset.univ : ℤ))
    (U : Finset (FA.cornerIndex D Ab.index t u)) (q : ℤ)
    (hd : t.vdim - (s.codim : ℤ) = (Ab.atlas t u).baseStrata.dim ⟨s, h⟩)
    (hd' : t.vdim - (s'.codim : ℤ) = (Ab.atlas t u').baseStrata.dim ⟨s', i⟩)
    (z : ((HA.regradeFunctor R
        ((Ab.atlas t u).baseStrata.dim ⟨s, h⟩ +
          (GA.dimE (Ab.atlas t u).atlas.lab Finset.univ : ℤ))).obj
        (VA.fixedChains R (Ab.atlas t u).atlas.lab Finset.univ
          (M.term U U).rel.C (M.term U U).act)).X
        ((Ab.atlas t u).baseStrata.dim ⟨s, h⟩ + q)) :
    let d := (Ab.atlas t u).baseStrata.dim ⟨s, h⟩
    let d' := (Ab.atlas t u').baseStrata.dim ⟨s', i⟩
    let dimE : ℤ := (GA.dimE (Ab.atlas t u).atlas.lab Finset.univ : ℤ)
    let dimE' : ℤ := (GA.dimE (Ab.atlas t u').atlas.lab Finset.univ : ℤ)
    let U' := U.map (⟨j, hj⟩ : _ ↪ _)
    let fM := VA.fixedMap R (Ab.atlas t u).atlas.lab Finset.univ
      (M.term U U).rel.C (M.term U U).act O.raw.C O.act (p.raw U) (p.equiv U)
    let fN := VA.fixedMap R (Ab.atlas t u').atlas.lab Finset.univ
      (N.term U' U').rel.C (N.term U' U').act O'.raw.C O'.act (p'.raw U') (p'.equiv U')
    ((VA.Offset.map d' dimE' fN).f q).hom
        (HA.castX
          ((HA.regradeFunctor R (d' + dimE')).obj
            (VA.fixedChains R (Ab.atlas t u').atlas.lab Finset.univ
              (N.term U' U').rel.C (N.term U' U').act))
          (by omega : d + q - -((s.codim : ℤ) - (s'.codim : ℤ)) = d' + q)
          (((F.termRel U U le_rfl).comp.f (d + q)).hom z)) =
      ((shiftCxZeroIso O'.cx).hom.f q).hom
        ((G.comp.f q).hom (((VA.Offset.map d dimE fM).f q).hom z)) := by
  intro d d' dimE dimE' U' fM fN
  by_cases hq' : q ≤ dimE'
  · by_cases hq : q ≤ dimE
    · let FM := VA.fixedChains R (Ab.atlas t u).atlas.lab Finset.univ
        (M.term U U).rel.C (M.term U U).act
      let FN := VA.fixedChains R (Ab.atlas t u').atlas.lab Finset.univ
        (N.term U' U').rel.C (N.term U' U').act
      let FO := VA.fixedChains R (Ab.atlas t u).atlas.lab Finset.univ O.raw.C O.act
      let FO' := VA.fixedChains R (Ab.atlas t u').atlas.lab Finset.univ O'.raw.C O'.act
      let n : ℕ := (dimE - q).toNat
      let κ := CellSteps.transStep geom h i l r Y U U (Finset.Subset.refl U) j hj hjr
      let κ' := CellSteps.transObsStep geom h i l r Y
      have hdeg_eq : κ.degree = κ'.degree :=
        transStep_degree_eq geom Y h i l r U j hj hjr
      have hdeg : n + κ.degree = n + κ'.degree := congrArg (n + ·) hdeg_eq
      have hdim : dimE' = dimE + (κ'.degree : ℤ) := by
        have hg := G.deg_eq
        dsimp only [dimE, dimE', κ'] at hg ⊢
        omega
      have hn' : (dimE' - q).toNat = n + κ.degree := by omega
      have hn'' : (dimE' - q).toNat = n + κ'.degree := by omega
      have hsrcM : (chainIndex (d + dimE)).f n = d + q := VA.Offset.sourceEq d dimE hq
      have htgtO : (chainIndex dimE).f n = q := VA.Offset.targetEq dimE hq
      have hsrcN : (chainIndex (d' + dimE')).f (dimE' - q).toNat = d' + q :=
        VA.Offset.sourceEq d' dimE' hq'
      have htgtO' : (chainIndex dimE').f (dimE' - q).toNat = q :=
        VA.Offset.targetEq dimE' hq'
      have htgtO'' : (chainIndex dimE').f (n + κ'.degree) = q := by
        rw [← hn'']; exact htgtO'
      apply (FO'.extendXIso (chainIndex dimE') htgtO'').toLinearEquiv.injective
      apply readFixed_injective (Ab.atlas t u').atlas.lab O'.raw O'.act (n + κ'.degree)
      let x₀ : FM.X n := (FM.extendXIso (chainIndex (d + dimE)) hsrcM).hom.hom z
      let en := (Fintype.equivFin (CellSteps.NewIdx (Set.range (FA.restrIdx Ab.index r)))).symm
      have hL : readFixed (Ab.atlas t u').atlas.lab O'.raw O'.act (n + κ'.degree)
          ((FO'.extendXIso (chainIndex dimE') htgtO'').hom.hom
            (((VA.Offset.map d' dimE' fN).f q).hom
              (HA.castX ((HA.regradeFunctor R (d' + dimE')).obj FN)
                (by omega : d + q - -((s.codim : ℤ) - (s'.codim : ℤ)) = d' + q)
                (((F.termRel U U le_rfl).comp.f (d + q)).hom z)))) =
          TensorProduct.map
            ((pairCast R hdeg).toLinearMap ∘ₗ
              pushSpace R (VA.obstructionProj (closedA geom t i) U' U')
                (VA.obstructionProj_mapsTo (closedA geom t i) U' U') (n + κ.degree))
            LinearMap.id
            (stepCanonical κ (M.term U U).rel.horiz.indexOrder
              (N.term U' U').rel.horiz.indexOrder en n
              (readFixed (Ab.atlas t u).atlas.lab (M.term U U).rel (M.term U U).act n x₀)) := by
        let w₀ : FN.X (dimE' - q).toNat :=
          (FN.extendXIso (chainIndex (d' + dimE')) hsrcN).hom.hom
            (HA.castX ((HA.regradeFunctor R (d' + dimE')).obj FN)
              (by omega : d + q - -((s.codim : ℤ) - (s'.codim : ℤ)) = d' + q)
              (((F.termRel U U le_rfl).comp.f (d + q)).hom z))
        have hcastN := regrade_step_cast (d + dimE) (d' + dimE')
          ((s.codim : ℤ) - (s'.codim : ℤ)) (d + q) (d' + q) hn'
          (by omega : d + q - -((s.codim : ℤ) - (s'.codim : ℤ)) = d' + q)
          hsrcM hsrcN (F.termRel U U le_rfl).comp z
        let v₁ : FN.X (n + κ.degree) :=
          (HA.regradeIso R (d' + dimE') FN (n + κ.degree)).hom.hom
            (HA.castX ((HA.regradeFunctor R (d' + dimE')).obj FN)
              (by omega : (d + dimE) - (n : ℤ) - -((s.codim : ℤ) - (s'.codim : ℤ)) =
                (d' + dimE') - ((n + κ.degree : ℕ) : ℤ))
              (((F.termRel U U le_rfl).comp.f ((d + dimE) - (n : ℤ))).hom
                ((HA.regradeIso R (d + dimE) FM n).inv.hom x₀)))
        have hL_arg : (FO'.extendXIso (chainIndex dimE') htgtO'').hom.hom
            (((VA.Offset.map d' dimE' fN).f q).hom
              (HA.castX ((HA.regradeFunctor R (d' + dimE')).obj FN)
                (by omega : d + q - -((s.codim : ℤ) - (s'.codim : ℤ)) = d' + q)
                (((F.termRel U U le_rfl).comp.f (d + q)).hom z))) =
            (eqToHom (congrArg FO'.X hdeg)).hom ((fN.f (n + κ.degree)).hom v₁) :=
          (congrArg (FO'.extendXIso (chainIndex dimE') htgtO'').hom.hom
            (offsetMap_apply d' dimE' fN hq' _)).trans
            ((extendXIso_cancel dimE' q hn' hdeg htgtO' htgtO'' fN w₀).trans
              (congrArg (eqToHom (congrArg FO'.X hdeg)).hom
                (congrArg (fN.f (n + κ.degree)).hom hcastN)))
        have hL1 := congrArg (readFixed (Ab.atlas t u').atlas.lab O'.raw O'.act (n + κ'.degree)) hL_arg
        have hL2 := readFixed_eqToHom (Ab.atlas t u').atlas.lab O'.raw O'.act hdeg ((fN.f (n + κ.degree)).hom v₁)
        have hL3 := congrArg (TensorProduct.map (pairCast R hdeg).toLinearMap LinearMap.id)
          (readFixed_induced (Ab.atlas t u').atlas.lab (N.term U' U').rel O'.raw (N.term U' U').act O'.act
            (VA.obstructionProj (closedA geom t i) U' U') (VA.obstructionProj_mapsTo (closedA geom t i) U' U')
            (p'.raw U') (p'.raw_eq U') (p'.equiv U') (n + κ.degree) v₁)
        have hL4 := tmul_map_comp_apply (pairCast R hdeg).toLinearMap
          (pushSpace R (VA.obstructionProj (closedA geom t i) U' U')
            (VA.obstructionProj_mapsTo (closedA geom t i) U' U') (n + κ.degree))
          (readFixed (Ab.atlas t u').atlas.lab (N.term U' U').rel (N.term U' U').act (n + κ.degree) v₁)
        have hL5 := congrArg
          (TensorProduct.map ((pairCast R hdeg).toLinearMap ∘ₗ
            pushSpace R (VA.obstructionProj (closedA geom t i) U' U')
              (VA.obstructionProj_mapsTo (closedA geom t i) U' U') (n + κ.degree)) LinearMap.id)
          ((F.termRel U U le_rfl).pinned en n x₀)
        exact hL1.trans (hL2.trans (hL3.trans (hL4.trans hL5)))
      have hR : readFixed (Ab.atlas t u').atlas.lab O'.raw O'.act (n + κ'.degree)
          ((FO'.extendXIso (chainIndex dimE') htgtO'').hom.hom (((shiftCxZeroIso O'.cx).hom.f q).hom
            ((G.comp.f q).hom (((VA.Offset.map d dimE fM).f q).hom z)))) =
          stepCanonical κ' O.raw.horiz.indexOrder O'.raw.horiz.indexOrder en n
            (TensorProduct.map (pushSpace R (VA.obstructionProj (closedA geom t h) U U)
              (VA.obstructionProj_mapsTo (closedA geom t h) U U) n) LinearMap.id
              (readFixed (Ab.atlas t u).atlas.lab (M.term U U).rel (M.term U U).act n x₀)) := by
        have hR_arg1 := congrArg
          (fun w => (FO'.extendXIso (chainIndex dimE') htgtO'').hom.hom
            (((shiftCxZeroIso O'.cx).hom.f q).hom ((G.comp.f q).hom w)))
          (offsetMap_apply d dimE fM hq z)
        have hR_arg2 := shiftZero_regrade_cast dimE dimE' n (n + κ'.degree) q htgtO htgtO'' G.comp ((fM.f n).hom x₀)
        have hR1 := congrArg (readFixed (Ab.atlas t u').atlas.lab O'.raw O'.act (n + κ'.degree)) (hR_arg1.trans hR_arg2)
        have hR2 := G.pinned en n ((fM.f n).hom x₀)
        have hR3 := congrArg (stepCanonical κ' O.raw.horiz.indexOrder O'.raw.horiz.indexOrder en n)
          (readFixed_induced (Ab.atlas t u).atlas.lab (M.term U U).rel O.raw (M.term U U).act O.act
            (VA.obstructionProj (closedA geom t h) U U) (VA.obstructionProj_mapsTo (closedA geom t h) U U)
            (p.raw U) (p.raw_eq U) (p.equiv U) n x₀)
        exact hR1.trans (hR2.trans hR3)
      exact (hL.trans (canonical_square geom Y h i l r M N O O' p p' U j hj hjr en n
        (readFixed (Ab.atlas t u).atlas.lab (M.term U U).rel (M.term U U).act n x₀))).trans hR.symm
    · let CN := (HA.regradeFunctor R (d' + dimE')).obj
        (VA.fixedChains R (Ab.atlas t u').atlas.lab Finset.univ (N.term U' U').rel.C (N.term U' U').act)
      have hcast : d + q - -((s.codim : ℤ) - (s'.codim : ℤ)) = d' + q := by omega
      have hz0 : z = 0 := isZero_eq (HA.regrade_isZero_of_lt R (d + dimE) (d + q)
        (VA.fixedChains R (Ab.atlas t u).atlas.lab Finset.univ (M.term U U).rel.C (M.term U U).act) (by omega)) z 0
      have hL0 := (congrArg (fun w => ((VA.Offset.map d' dimE' fN).f q).hom
        (HA.castX CN hcast (((F.termRel U U le_rfl).comp.f (d + q)).hom w))) hz0).trans
        ((congrArg (fun w => ((VA.Offset.map d' dimE' fN).f q).hom (HA.castX CN hcast w))
          (map_zero ((F.termRel U U le_rfl).comp.f (d + q)).hom)).trans
        ((congrArg ((VA.Offset.map d' dimE' fN).f q).hom (castX_zero CN hcast)).trans
          (map_zero ((VA.Offset.map d' dimE' fN).f q).hom)))
      have hR0 := (congrArg (fun w => ((shiftCxZeroIso O'.cx).hom.f q).hom
        ((G.comp.f q).hom (((VA.Offset.map d dimE fM).f q).hom w))) hz0).trans
        ((congrArg (fun w => ((shiftCxZeroIso O'.cx).hom.f q).hom ((G.comp.f q).hom w))
          (map_zero ((VA.Offset.map d dimE fM).f q).hom)).trans
        ((congrArg ((shiftCxZeroIso O'.cx).hom.f q).hom (map_zero (G.comp.f q).hom)).trans
          (map_zero ((shiftCxZeroIso O'.cx).hom.f q).hom)))
      exact hL0.trans hR0.symm
  · exact isZero_eq (HA.regrade_isZero_of_lt R dimE' q
      (VA.fixedChains R (Ab.atlas t u').atlas.lab Finset.univ O'.raw.C O'.act) (by omega)) _ _

end ImplicitAtlas.Full.EQ.MFLocalPushStep
end
