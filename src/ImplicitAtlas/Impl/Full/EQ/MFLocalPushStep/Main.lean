import ImplicitAtlas.Impl.Full.EQ.MFLocalPushStep.VertexSquare

/-!
# Main theorem `local_push_step` for `EQ_MF_LOCAL_PUSH_STEP`

Proves that the local obstruction pushforwards `p : MFLocalPush M O` and `p' : MFLocalPush N O'`
intertwine the shifted total map `totalAt F` with the obstruction step `G.comp ≫ shiftCxZeroIso`.
- On positive bar-resolution columns `k' + 1`, both sides vanish by `positive_zero`.
- On column `0` (vertex flags `vertexFlag U`), both sides reduce via `vertex_eq`, `weight_eq`,
  and `F.objRel_eq` to `vertex_fixed_square`.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped Classical DirectSum TensorProduct

namespace ImplicitAtlas.Full.EQ.MFLocalPushStep

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Full.FA.AugmentedFlow

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000

private lemma castX_flagSumIn {R S : Type} [CommRing R] [PartialOrder S] [Fintype S]
    (D : HA.Diagram R S) (p : ℕ) {a b : ℤ} (h : a = b) (y : HA.flagColumn D p (a + (p : ℤ))) :
    ∃ y' : HA.flagColumn D p (b + (p : ℤ)),
      HA.castX (HA.totalDiagram D) h (HA.flagSumIn D p a y) = HA.flagSumIn D p b y' := by
  subst h; exact ⟨y, rfl⟩

private lemma castX_flagSumIn_zero {R S : Type} [CommRing R] [PartialOrder S] [Fintype S]
    (D : HA.Diagram R S) {a b : ℤ} (h : a = b) (U : S)
    (x : (D.obj U U le_rfl).X (a + ((0 : ℕ) : ℤ))) :
    HA.castX (HA.totalDiagram D) h
      (HA.flagSumIn D 0 a (HA.flagIn D 0 (a + ((0 : ℕ) : ℤ)) (HA.vertexFlag U) x)) =
    HA.flagSumIn D 0 b (HA.flagIn D 0 (b + ((0 : ℕ) : ℤ)) (HA.vertexFlag U)
      (HA.castX (D.obj U U le_rfl) (by omega) x)) := by
  subst h; rfl

private lemma pushFlag_vertexFlag {S T : Type} [PartialOrder S] [PartialOrder T]
    (φ : S → T) (hφ : StrictMono φ) (U : S) :
    pushFlag φ hφ (HA.vertexFlag U) = HA.vertexFlag (φ U) := by
  ext k; rw [Fin.eq_zero k]; rfl

private lemma barFlag_zero_eq {S : Type} [PartialOrder S] (σ : HA.BarFlag S 0) :
    σ = HA.vertexFlag (σ 0) := by
  ext k; rw [Fin.eq_zero k]; rfl

private lemma translateShift_apply {R : Type} [CommRing R] (C : HA.ComplexOf R)
    (vdim c d : ℤ) (hd : d = vdim - c) (q : ℤ) (z : C.X (q - -vdim - c)) :
    ((translateShift C vdim c d hd).f q).hom z =
    HA.castX C (by omega : q - -vdim - c = d + q) z := by
  change (HomologicalComplex.XIsoOfEq C (by omega : q - -vdim - c = d + q)).hom.hom z = _
  exact XIsoOfEq_hom_eq C _ z

private lemma translate_shift_eqToHom_add {R : Type} [CommRing R] (C : HA.ComplexOf R)
    (vdim c1 c2 δ d' : ℤ) (hd' : d' = vdim - c2) (hδ : c1 + -δ = c2) (q : ℤ)
    (z : C.X (q - -vdim - c1 - -δ)) :
    ((translateShift C vdim c2 d' hd').f q).hom
      (((eqToHom (congrArg (fun k => shiftCx k C) hδ)).f (q - -vdim)).hom
        (((shiftCxAddHom c1 (-δ) C).f (q - -vdim)).hom z)) =
    HA.castX C (by omega : q - -vdim - c1 - -δ = d' + q) z := by
  subst hδ
  change (HomologicalComplex.XIsoOfEq C (by omega : q - -vdim - (c1 + -δ) = d' + q)).hom.hom
    (((𝟙 (shiftCx (c1 + -δ) C)).f (q - -vdim)).hom
      (HA.castX C (by omega : q - -vdim - c1 - -δ = q - -vdim - (c1 + -δ)) z)) = _
  rw [HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply, XIsoOfEq_hom_eq, castX_trans]

private lemma flagIn_eq_of_eq {R S : Type} [CommRing R] [PartialOrder S] [Fintype S]
    (D : HA.Diagram R S) (p : ℕ) (m : ℤ) {σ τ : HA.BarFlag S p} (h : σ = τ)
    (x : (HA.flagValue D σ).X m) (y : (HA.flagValue D τ).X m) (hxy : HEq x y) :
    HA.flagIn D p m σ x = HA.flagIn D p m τ y := by
  subst h; cases hxy; rfl

private lemma castX_shiftCx {R : Type} [CommRing R] (C : HA.ComplexOf R) (k : ℤ)
    {a b : ℤ} (h : a = b) (z : C.X (a - k)) :
    HA.castX (shiftCx k C) h z = HA.castX C (by omega : a - k = b - k) z := by
  subst h; rfl

private lemma shiftMap_f_apply {R : Type} [CommRing R] {C D : HA.ComplexOf R}
    (f : C ⟶ D) (k q : ℤ) (z : C.X (q - k)) :
    ((shiftMap f k).f q).hom z = (f.f (q - k)).hom z := rfl

private lemma totalRel_flagSumIn {R S T : Type} [CommRing R] [PartialOrder S] [Fintype S]
    [PartialOrder T] [Fintype T] (D1 : HA.Diagram R S) (D2 : HA.Diagram R T) (φ : S → T)
    (hφ : StrictMono φ) (k : ℤ) (h : HA.DiagramHom D1 (comapDiagram φ hφ (shiftDiagram k D2)))
    (q : ℤ) (p : ℕ) (y : HA.flagColumn D1 p (q + (p : ℤ))) :
    ∃ w : HA.flagColumn D2 p (q - k + (p : ℤ)),
      (((HA.totalMap h ≫ reindexTotal φ hφ (shiftDiagram k D2) ≫ totalShift k D2).f q).hom)
        (HA.flagSumIn D1 p q y) = HA.flagSumIn D2 p (q - k) w := by
  have h1 : (((HA.totalMap h ≫ reindexTotal φ hφ (shiftDiagram k D2) ≫ totalShift k D2).f q).hom)
      (HA.flagSumIn D1 p q y) =
      (VA.StratumTotal.flagShift (shiftDiagram k D2) D2 (-k)
        (fun a b hab m m' _ => HA.castX (D2.obj a b hab) (by omega)) q (q - k) (by omega))
        (reindexSum φ hφ (shiftDiagram k D2) q (HA.flagSumMap h q (HA.flagSumIn D1 p q y))) := rfl
  rw [h1, HA.flagSumMap_in, reindexSum_in]
  simp only [VA.StratumTotal.flagShift, HA.flagSumIn, DirectSum.toModule_lof, LinearMap.comp_apply]
  exact ⟨_, rfl⟩

private lemma totalRel_vertex {R S T : Type} [CommRing R] [PartialOrder S] [Fintype S]
    [PartialOrder T] [Fintype T] (D1 : HA.Diagram R S) (D2 : HA.Diagram R T) (φ : S → T)
    (hφ : StrictMono φ) (k : ℤ) (h : HA.DiagramHom D1 (comapDiagram φ hφ (shiftDiagram k D2)))
    (q : ℤ) (U : S) (x : (D1.obj U U le_rfl).X (q + ((0 : ℕ) : ℤ))) :
    (((HA.totalMap h ≫ reindexTotal φ hφ (shiftDiagram k D2) ≫ totalShift k D2).f q).hom)
      (HA.flagSumIn D1 0 q (HA.flagIn D1 0 (q + ((0 : ℕ) : ℤ)) (HA.vertexFlag U) x)) =
    HA.flagSumIn D2 0 (q - k)
      (HA.flagIn D2 0 (q - k + ((0 : ℕ) : ℤ)) (HA.vertexFlag (φ U))
        (HA.castX (D2.obj (φ U) (φ U) le_rfl)
          (by omega : q + ((0 : ℕ) : ℤ) - k = q - k + ((0 : ℕ) : ℤ))
          (((h.app U U le_rfl).f (q + ((0 : ℕ) : ℤ))).hom x))) := by
  have h1 : (((HA.totalMap h ≫ reindexTotal φ hφ (shiftDiagram k D2) ≫ totalShift k D2).f q).hom)
      (HA.flagSumIn D1 0 q (HA.flagIn D1 0 (q + ((0 : ℕ) : ℤ)) (HA.vertexFlag U) x)) =
      (VA.StratumTotal.flagShift (shiftDiagram k D2) D2 (-k)
        (fun a b hab m m' _ => HA.castX (D2.obj a b hab) (by omega)) q (q - k) (by omega))
        (reindexSum φ hφ (shiftDiagram k D2) q (HA.flagSumMap h q
          (HA.flagSumIn D1 0 q (HA.flagIn D1 0 (q + ((0 : ℕ) : ℤ)) (HA.vertexFlag U) x)))) := rfl
  rw [h1, HA.flagSumMap_in, HA.flagColumnMap_in, reindexSum_in, reindexColumn_in,
    VA.StratumTotal.flagShift_in]
  apply congrArg (HA.flagSumIn D2 0 (q - k))
  exact flagIn_eq_of_eq D2 0 (q - k + ((0 : ℕ) : ℤ)) (pushFlag_vertexFlag φ hφ U) _ _ HEq.rfl

/-- The local obstruction pushforwards intertwine the shifted total map `totalAt F` with the
obstruction step `G.comp ≫ (shiftCxZeroIso O'.cx).hom`. -/
theorem local_push_step
    {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {D : FA.FlowCategoryDiagram Z P}
    {Ab : FA.CornerAtlas D} [∀ t, Finite (Ab.index t)] {R : Type} [CommRing R]
    (geom : FA.AugmentedFlow.AugmentationData Ab R)
    {I : Type} (Y : MFSet I) {t : FA.FlowTriple P} {s u s' u' : D.X.Strata t}
    (h : s ≤ u) (i : s' ≤ u') (l : s ≤ s') (r : u' ≤ u)
    (M : MFAtlasAssembly (FA.AugmentedFlow.closedA geom t h) Y
      (implicitAtlasIndex D Ab.index t) R (geom.units t u))
    (N : MFAtlasAssembly (FA.AugmentedFlow.closedA geom t i) Y
      (implicitAtlasIndex D Ab.index t) R (geom.units t u'))
    (O : MFObstructionModel Y (implicitAtlasIndex D Ab.index t) R
      (Ab.atlas t u).atlas.lab Finset.univ)
    (O' : MFObstructionModel Y (implicitAtlasIndex D Ab.index t) R
      (Ab.atlas t u').atlas.lab Finset.univ)
    (p : MFLocalPush M O) (p' : MFLocalPush N O') :
    let j := fun a => FA.restrIdx (D := D) (Abar := Ab.index) (t := t)
      (s := u') (s' := u) r a
    let hj := restrIdx_injective (D := D) (Abar := Ab.index) (t := t)
      (s := u') (s' := u) r
    ∀ (F : MFAtlasStep (A := FA.AugmentedFlow.closedA geom t h)
        (A' := FA.AugmentedFlow.closedA geom t i)
        (units := geom.units t u) (units' := geom.units t u')
        (src := M) (tgt := N) (j := j) (hj := hj)
        ((s.codim : ℤ) - (s'.codim : ℤ))
        (step := fun U V hUV => CellSteps.transStep geom h i l r Y U V hUV j hj
          (fun _ => rfl)))
      (G : FixedStepFormula (δ := 0)
        (L := (Ab.atlas t u).atlas.lab) (L' := (Ab.atlas t u').atlas.lab)
        (step := CellSteps.transObsStep geom h i l r Y)
        (M := O.raw) (N := O'.raw) (act := O.act) (act' := O'.act)
        (GA.dimE (Ab.atlas t u).atlas.lab Finset.univ : ℤ)
        (GA.dimE (Ab.atlas t u').atlas.lab Finset.univ : ℤ)),
      FA.AugmentedFlow.shiftMap
        (totalAt (A := FA.AugmentedFlow.closedA geom t h)
          (A' := FA.AugmentedFlow.closedA geom t i)
          (units := geom.units t u) (units' := geom.units t u')
          (src := M) (tgt := N) (j := j) (hj := hj)
          (δ := (s.codim : ℤ) - (s'.codim : ℤ))
          F (s.codim : ℤ) (s'.codim : ℤ) (by ring)) (-t.vdim) ≫
        FA.AugmentedFlow.translateShift N.virtualRel t.vdim (s'.codim : ℤ)
          ((Ab.atlas t u').baseStrata.dim ⟨s',i⟩)
          (by rw [Ab.baseStrata_eq]; exact D.stratification_dim t s') ≫
        p'.push =
      FA.AugmentedFlow.translateShift M.virtualRel t.vdim (s.codim : ℤ)
          ((Ab.atlas t u).baseStrata.dim ⟨s,h⟩)
          (by rw [Ab.baseStrata_eq]; exact D.stratification_dim t s) ≫
        p.push ≫ G.comp ≫ (shiftCxZeroIso O'.cx).hom := by
  intro j hj F G
  let d := (Ab.atlas t u).baseStrata.dim ⟨s, h⟩
  let d' := (Ab.atlas t u').baseStrata.dim ⟨s', i⟩
  have hd_eq : d = t.vdim - (s.codim : ℤ) := by dsimp only [d]; rw [Ab.baseStrata_eq]; exact D.stratification_dim t s
  have hd'_eq : d' = t.vdim - (s'.codim : ℤ) := by dsimp only [d']; rw [Ab.baseStrata_eq]; exact D.stratification_dim t s'
  have hd : t.vdim - (s.codim : ℤ) = d := hd_eq.symm
  have hd' : t.vdim - (s'.codim : ℤ) = d' := hd'_eq.symm
  let δ : ℤ := (s.codim : ℤ) - (s'.codim : ℤ)
  let eShift := eqToHom (congrArg (fun k => shiftCx k N.virtualRel) (by ring : (s.codim : ℤ) + -δ = (s'.codim : ℤ)))
  let φ : Finset (FA.cornerIndex D Ab.index t u) → Finset (FA.cornerIndex D Ab.index t u') := fun U => U.map (⟨j, hj⟩ : _ ↪ _)
  apply HomologicalComplex.Hom.ext; funext q; apply ModuleCat.hom_ext
  let q0 : ℤ := q - -t.vdim - (s.codim : ℤ)
  apply DirectSum.linearMap_ext R; intro k; apply LinearMap.ext; intro y
  change (p'.push.f q).hom
      (((translateShift N.virtualRel t.vdim (s'.codim : ℤ) d' hd'_eq).f q).hom
        ((eShift.f (q - -t.vdim)).hom
          (((shiftCxAddHom (s.codim : ℤ) (-δ) N.virtualRel).f (q - -t.vdim)).hom
            (((F.totalRel j hj δ).f q0).hom (HA.flagSumIn M.relDiag k q0 y))))) =
    ((shiftCxZeroIso O'.cx).hom.f q).hom
      ((G.comp.f q).hom
        ((p.push.f q).hom
          (((translateShift M.virtualRel t.vdim (s.codim : ℤ) d hd_eq).f q).hom
            (HA.flagSumIn M.relDiag k q0 y))))
  cases k with
  | succ k' =>
    have hR0 : (p.push.f q).hom
        (((translateShift M.virtualRel t.vdim (s.codim : ℤ) d hd_eq).f q).hom
          (HA.flagSumIn M.relDiag (k' + 1) q0 y)) = 0 := by
      rw [translateShift_apply M.virtualRel t.vdim (s.codim : ℤ) d hd_eq q]
      obtain ⟨y', hy'⟩ := castX_flagSumIn M.relDiag (k' + 1) (by omega : q0 = d + q) y
      exact (congrArg (p.push.f q).hom hy').trans (p.positive_zero k' q y')
    have hL0 : (p'.push.f q).hom
        (((translateShift N.virtualRel t.vdim (s'.codim : ℤ) d' hd'_eq).f q).hom
          ((eShift.f (q - -t.vdim)).hom
            (((shiftCxAddHom (s.codim : ℤ) (-δ) N.virtualRel).f (q - -t.vdim)).hom
              (((F.totalRel j hj δ).f q0).hom (HA.flagSumIn M.relDiag (k' + 1) q0 y))))) = 0 := by
      dsimp only [eShift]
      rw [translate_shift_eqToHom_add N.virtualRel t.vdim (s.codim : ℤ)
        (s'.codim : ℤ) δ d' hd'_eq (by ring : (s.codim : ℤ) + -δ = (s'.codim : ℤ)) q,
        MFAtlasStep.totalRel]
      obtain ⟨w, hw⟩ :=
        totalRel_flagSumIn M.relDiag N.relDiag φ F.hmono (-δ) (F.homRel j hj δ) q0 (k' + 1) y
      obtain ⟨z', hz'⟩ := castX_flagSumIn N.relDiag (k' + 1) (by omega : q0 - -δ = d' + q) w
      exact (congrArg (fun u => (p'.push.f q).hom (HA.castX N.virtualRel _ u)) hw).trans
        ((congrArg (p'.push.f q).hom hz').trans (p'.positive_zero k' q z'))
    rw [hL0, hR0, map_zero, map_zero]
  | zero =>
    refine DirectSum.induction_on y (by simp only [map_zero]) ?_
      (fun _ _ ih1 ih2 => by simp only [map_add, ih1, ih2])
    intro σ x
    obtain ⟨U, rfl⟩ : ∃ U, σ = HA.vertexFlag U := ⟨σ 0, barFlag_zero_eq σ⟩
    have hof : DirectSum.of (fun σ : HA.BarFlag (Finset (FA.cornerIndex D Ab.index t u)) 0 =>
        (HA.flagValue M.relDiag σ).X (q - -t.vdim - (s.codim : ℤ) + ((0 : ℕ) : ℤ)))
        (HA.vertexFlag U) x =
      HA.flagIn M.relDiag 0 (q0 + ((0 : ℕ) : ℤ)) (HA.vertexFlag U) x := by
      simp only [HA.flagIn, DirectSum.lof_eq_of]; convert rfl
    rw [hof]
    let x' : (M.relDiag.obj U U le_rfl).X (d + q) :=
      HA.castX (M.relDiag.obj U U le_rfl) (by omega : q0 + ((0 : ℕ) : ℤ) = d + q) x
    have hR : ((shiftCxZeroIso O'.cx).hom.f q).hom
        ((G.comp.f q).hom
          ((p.push.f q).hom
            (((translateShift M.virtualRel t.vdim (s.codim : ℤ) d hd_eq).f q).hom
              (HA.flagSumIn M.relDiag 0 q0
                (HA.flagIn M.relDiag 0 (q0 + ((0 : ℕ) : ℤ)) (HA.vertexFlag U) x))))) =
        VA.transitionWeight (closedA geom t h).lab R (geom.units t u) U ∅ •
          ((shiftCxZeroIso O'.cx).hom.f q).hom
            ((G.comp.f q).hom
              (((VA.Offset.map d (GA.dimE (Ab.atlas t u).atlas.lab Finset.univ : ℤ)
                (VA.fixedMap R (Ab.atlas t u).atlas.lab Finset.univ
                  (M.term U U).rel.C (M.term U U).act O.raw.C O.act (p.raw U) (p.equiv U))).f q).hom
                (((M.relIso U U le_rfl).hom.f (d + q)).hom x'))) := by
      have harg : ((translateShift M.virtualRel t.vdim (s.codim : ℤ) d hd_eq).f q).hom
          (HA.flagSumIn M.relDiag 0 q0
            (HA.flagIn M.relDiag 0 (q0 + ((0 : ℕ) : ℤ)) (HA.vertexFlag U) x)) =
          ((VA.Offset.translateMap d (HA.vertexIncl M.relDiag U)).f q).hom x' := by
        rw [translateShift_apply M.virtualRel t.vdim (s.codim : ℤ) d hd_eq q]
        refine (castX_flagSumIn_zero M.relDiag (by omega : q0 = d + q) U x).trans ?_
        change HA.flagSumIn M.relDiag 0 (d + q)
            (HA.flagIn M.relDiag 0 (d + q + ((0 : ℕ) : ℤ)) (HA.vertexFlag U) _) =
          HA.flagSumIn M.relDiag 0 (d + q)
            (HA.flagIn M.relDiag 0 (d + q + ((0 : ℕ) : ℤ)) (HA.vertexFlag U)
              (HA.castX (M.relDiag.obj U U le_rfl) (by simp) x'))
        dsimp only [x']
        rw [castX_trans]
      rw [harg]
      have hv := congrArg (fun φ : _ ⟶ _ => (φ.f q).hom x') (p.vertex_eq U)
      change (p.push.f q).hom (((VA.Offset.translateMap d (HA.vertexIncl M.relDiag U)).f q).hom x') =
        VA.transitionWeight (closedA geom t h).lab R (geom.units t u) U ∅ •
          (((VA.Offset.map d (GA.dimE (Ab.atlas t u).atlas.lab Finset.univ : ℤ)
            (VA.fixedMap R (Ab.atlas t u).atlas.lab Finset.univ
              (M.term U U).rel.C (M.term U U).act O.raw.C O.act (p.raw U) (p.equiv U))).f q).hom
            (((M.relIso U U le_rfl).hom.f (d + q)).hom x')) at hv
      rw [hv, map_smul, map_smul]
    let CN := (HA.regradeFunctor R (d' + (GA.dimE (Ab.atlas t u').atlas.lab Finset.univ : ℤ))).obj
      (VA.fixedChains R (Ab.atlas t u').atlas.lab Finset.univ
        (N.term (φ U) (φ U)).rel.C (N.term (φ U) (φ U)).act)
    have hL : (p'.push.f q).hom
        (((translateShift N.virtualRel t.vdim (s'.codim : ℤ) d' hd'_eq).f q).hom
          ((eShift.f (q - -t.vdim)).hom
            (((shiftCxAddHom (s.codim : ℤ) (-δ) N.virtualRel).f (q - -t.vdim)).hom
              (((F.totalRel j hj δ).f q0).hom
                (HA.flagSumIn M.relDiag 0 q0
                  (HA.flagIn M.relDiag 0 (q0 + ((0 : ℕ) : ℤ)) (HA.vertexFlag U) x)))))) =
        VA.transitionWeight (closedA geom t i).lab R (geom.units t u') (φ U) ∅ •
          ((VA.Offset.map d' (GA.dimE (Ab.atlas t u').atlas.lab Finset.univ : ℤ)
            (VA.fixedMap R (Ab.atlas t u').atlas.lab Finset.univ
              (N.term (φ U) (φ U)).rel.C (N.term (φ U) (φ U)).act O'.raw.C O'.act
              (p'.raw (φ U)) (p'.equiv (φ U)))).f q).hom
            (HA.castX CN (by omega : d + q - -δ = d' + q)
              (((F.termRel U U le_rfl).comp.f (d + q)).hom
                (((M.relIso U U le_rfl).hom.f (d + q)).hom x'))) := by
      let y' : (N.relDiag.obj (φ U) (φ U) le_rfl).X (d' + q) :=
        HA.castX (N.relDiag.obj (φ U) (φ U) le_rfl)
          (by omega : d + q - -δ = d' + q)
          (((F.objRel U U le_rfl).f (d + q)).hom x')
      have harg : ((translateShift N.virtualRel t.vdim (s'.codim : ℤ) d' hd'_eq).f q).hom
          ((eShift.f (q - -t.vdim)).hom
            (((shiftCxAddHom (s.codim : ℤ) (-δ) N.virtualRel).f (q - -t.vdim)).hom
              (((F.totalRel j hj δ).f q0).hom
                (HA.flagSumIn M.relDiag 0 q0
                  (HA.flagIn M.relDiag 0 (q0 + ((0 : ℕ) : ℤ)) (HA.vertexFlag U) x))))) =
          ((VA.Offset.translateMap d' (HA.vertexIncl N.relDiag (φ U))).f q).hom y' := by
        dsimp only [eShift]
        rw [translate_shift_eqToHom_add N.virtualRel t.vdim (s.codim : ℤ)
          (s'.codim : ℤ) δ d' hd'_eq (by ring : (s.codim : ℤ) + -δ = (s'.codim : ℤ)) q,
          MFAtlasStep.totalRel]
        have htot := totalRel_vertex M.relDiag N.relDiag φ F.hmono (-δ) (F.homRel j hj δ) q0 U x
        refine (congrArg (HA.castX N.virtualRel (by omega : q0 - -δ = d' + q)) htot).trans ?_
        refine (castX_flagSumIn_zero N.relDiag (by omega : q0 - -δ = d' + q) (φ U) _).trans ?_
        change HA.flagSumIn N.relDiag 0 (d' + q)
            (HA.flagIn N.relDiag 0 (d' + q + ((0 : ℕ) : ℤ)) (HA.vertexFlag (φ U)) _) =
          HA.flagSumIn N.relDiag 0 (d' + q)
            (HA.flagIn N.relDiag 0 (d' + q + ((0 : ℕ) : ℤ)) (HA.vertexFlag (φ U))
              (HA.castX (N.relDiag.obj (φ U) (φ U) le_rfl) (by simp) y'))
        congr 2
        dsimp only [y', x']
        rw [castX_natural (F.objRel U U le_rfl), castX_shiftCx]
        dsimp only [φ]
        simp only [castX_trans]; erw [castX_trans]; rfl
      rw [harg]
      have hv' := congrArg (fun ψ : _ ⟶ _ => (ψ.f q).hom y') (p'.vertex_eq (φ U))
      change (p'.push.f q).hom (((VA.Offset.translateMap d' (HA.vertexIncl N.relDiag (φ U))).f q).hom y') =
        VA.transitionWeight (closedA geom t i).lab R (geom.units t u') (φ U) ∅ •
          (((VA.Offset.map d' (GA.dimE (Ab.atlas t u').atlas.lab Finset.univ : ℤ)
            (VA.fixedMap R (Ab.atlas t u').atlas.lab Finset.univ
              (N.term (φ U) (φ U)).rel.C (N.term (φ U) (φ U)).act O'.raw.C O'.act
              (p'.raw (φ U)) (p'.equiv (φ U)))).f q).hom
            (((N.relIso (φ U) (φ U) le_rfl).hom.f (d' + q)).hom y')) at hv'
      rw [hv']
      congr 2
      change (((N.relIso (φ U) (φ U) le_rfl).hom.f (d' + q)).hom y') = _
      dsimp only [y']
      rw [castX_natural (N.relIso (φ U) (φ U) le_rfl).hom]
      have hobj := congrArg (fun ψ : _ ⟶ _ => (ψ.f (d + q)).hom x') (F.objRel_eq U U le_rfl)
      simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at hobj
      rw [hobj]
      change HA.castX _ _
          (((N.relIso (φ U) (φ U) le_rfl).hom.f (d + q - -δ)).hom
            (((N.relIso (φ U) (φ U) le_rfl).inv.f (d + q - -δ)).hom
              (((F.termRel U U le_rfl).comp.f (d + q)).hom
                (((M.relIso U U le_rfl).hom.f (d + q)).hom x')))) = _
      have hinv := congrArg (fun ψ : _ ⟶ _ => (ψ.f (d + q - -δ)).hom
          (((F.termRel U U le_rfl).comp.f (d + q)).hom
            (((M.relIso U U le_rfl).hom.f (d + q)).hom x')))
        (N.relIso (φ U) (φ U) le_rfl).inv_hom_id
      simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
        HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply] at hinv
      rw [hinv]
      rfl
    rw [hL, hR, weight_eq geom h i l r U j hj (fun _ => rfl)]
    congr 1
    exact vertex_fixed_square geom Y h i l r M N O O' p p' j hj (fun _ => rfl) F G U q hd hd'
      (((M.relIso U U le_rfl).hom.f (d + q)).hom x')

end ImplicitAtlas.Full.EQ.MFLocalPushStep
end
