/-
XT3_FLOER_AUG_SIGNED_BDRY_CLASS (Pardon arXiv:1309.2370v6, Def. 7.5.1 and proof of Prop. 7.5.5): the assembly from
the three geometric statements C, D and E of `AugBoundaryInputs.lean`.
-/
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugBoundaryClass.Strata
import ImplicitAtlas.Impl.Full.VA.StratumTotal.Basic

open CategoryTheory
open scoped DirectSum Classical TensorProduct

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

/-! ## Degree bookkeeping for the pinned product and face maps -/

section Push

variable {R : Type} [CommRing R]

theorem push_cast {A B E : HA.ComplexOf R} (μ : A ⟶ shiftCx (-1) B) (α : B ⟶ E) (m n' : ℤ)
    (h0 : m = 0) (h' : m - -1 = n') (h1 : n' = 1) (h01 : (0 : ℤ) - -1 = 1) (w : A.X m) :
    SystemLift.cst E h1 (SystemLift.cst E h' ((α.f (m - -1)).hom ((μ.f m).hom w))) =
      (α.f 1).hom (SystemLift.cst B h01 ((μ.f 0).hom (SystemLift.cst A h0 w))) := by
  subst h0 h'
  rfl

theorem prod_aux {CA CB B E : HA.ComplexOf R} (μ : HA.tensorCx CA CB ⟶ shiftCx (-1) B)
    (α : B ⟶ E) (u v m n' : ℤ) (huv : u + v = m) (hu : u = 0) (hv : v = 0) (hm : m = 0)
    (h' : m - -1 = n') (h1 : n' = 1) (h01 : (0 : ℤ) - -1 = 1) (x : CA.X u) (y : CB.X v) :
    SystemLift.cst E h1 (SystemLift.cst E h' ((α.f (m - -1)).hom ((μ.f m).hom
        (HA.tensorIn CA CB m u v huv (x ⊗ₜ[R] y))))) =
      (α.f 1).hom (SystemLift.cst B h01 ((μ.f 0).hom (HA.tensorIn CA CB 0 0 0 (add_zero 0)
        (SystemLift.cst CA hu x ⊗ₜ[R] SystemLift.cst CB hv y)))) := by
  subst hu hv hm h'
  rfl

theorem push_prod {CA CB B E : HA.ComplexOf R} (a b k n i j : ℤ) (h : i + j = n)
    (hk : k = a + b + -1) (μ : HA.tensorCx CA CB ⟶ shiftCx (-1) B) (α : B ⟶ E)
    (x : CA.X (i - a)) (y : CB.X (j - b)) (hi : i - a = 0) (hj : j - b = 0) (h1 : n - k = 1)
    (h01 : (0 : ℤ) - -1 = 1) :
    SystemLift.cst E h1 (((ResolutionPinning.shiftedProd a b k hk
          (μ ≫ AugmentedFlow.shiftMap α (-1))).f n).hom
        (HA.tensorIn (shiftCx a CA) (shiftCx b CB) n i j h (x ⊗ₜ[R] y))) =
      (α.f 1).hom (SystemLift.cst B h01 ((μ.f 0).hom (HA.tensorIn CA CB 0 0 0 (add_zero 0)
        (SystemLift.cst CA hi x ⊗ₜ[R] SystemLift.cst CB hj y)))) := by
  have e1 : ((ResolutionPinning.shiftedProd a b k hk
        (μ ≫ AugmentedFlow.shiftMap α (-1))).f n).hom
        (HA.tensorIn (shiftCx a CA) (shiftCx b CB) n i j h (x ⊗ₜ[R] y)) =
      SystemLift.cst E (show n - (a + b) - -1 = n - k by omega)
        ((α.f (n - (a + b) - -1)).hom ((μ.f (n - (a + b))).hom
          (shiftTensorAux a b CA CB n
            (HA.tensorIn (shiftCx a CA) (shiftCx b CB) n i j h (x ⊗ₜ[R] y))))) := rfl
  rw [e1, shiftTensorAux_in]
  have hs : HA.shiftSign R (a * (j - b)) = 1 := by
    rw [hj, mul_zero]
    unfold HA.shiftSign
    exact if_pos (by simp [HA.parityOf])
  rw [hs, one_smul]
  exact prod_aux μ α (i - a) (j - b) (n - (a + b)) (n - k) (by omega) hi hj (by omega) _ h1 h01 x y

theorem hat_apply {K C : HA.ComplexOf R} {k : ℤ} (φ : K ≅ shiftCx k C) (n m : ℤ)
    (h : n - k = m) (x : K.X n) :
    hat φ n m h x = SystemLift.cst C h ((φ.hom.f n).hom x) := rfl

theorem hat_cst {K C : HA.ComplexOf R} {k : ℤ} (φ : K ≅ shiftCx k C) (n n' m : ℤ) (e : n = n')
    (h : n' - k = m) (x : K.X n) :
    hat φ n' m h (SystemLift.cst K e x) = hat φ n m (by omega) x := by
  subst e
  rw [SystemLift.cst_rfl]

theorem supp_cst {S : Type} [PartialOrder S] [Fintype S] (G : HA.Diagram R S) (U : S → Prop)
    {q q' : ℤ} (h : q = q') (x : (HA.totalDiagram G).X q) (hx : x ∈ Supp G U q) :
    SystemLift.cst (HA.totalDiagram G) h x ∈ Supp G U q' := by
  subst h
  rwa [SystemLift.cst_rfl]

theorem supp_image {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T]
    (φ : T → S) (hφ : StrictMono φ) (G : HA.Diagram R S) (a : S) (ha : ∀ x, φ x ≤ a) (q : ℤ)
    (y : HA.flagSum (comapDiagram φ hφ (shiftDiagram (-1) G)) q) :
    ((totalShift (-1) G).f q).hom (((reindexTotal φ hφ (shiftDiagram (-1) G)).f q).hom y) ∈
      Supp G (fun x => x ≤ a) (q - -1) := by
  refine flagSum_induction (comapDiagram φ hφ (shiftDiagram (-1) G))
    (motive := fun y => ((totalShift (-1) G).f q).hom
      (((reindexTotal φ hφ (shiftDiagram (-1) G)).f q).hom y) ∈ Supp G (fun x => x ≤ a) (q - -1))
    ?_ ?_ ?_ y
  · simp only [map_zero]
    exact zero_mem _
  · intro u v hu hv
    simp only [map_add] at hu hv ⊢
    exact add_mem hu hv
  · intro p σ x
    have e1 : ((reindexTotal φ hφ (shiftDiagram (-1) G)).f q).hom
          (HA.flagSumIn (comapDiagram φ hφ (shiftDiagram (-1) G)) p q
            (HA.flagIn (comapDiagram φ hφ (shiftDiagram (-1) G)) p (q + (p : ℤ)) σ x)) =
        HA.flagSumIn (shiftDiagram (-1) G) p q
          (HA.flagIn (shiftDiagram (-1) G) p (q + (p : ℤ)) (pushFlag φ hφ σ) x) := by
      change reindexSum φ hφ (shiftDiagram (-1) G) q _ = _
      rw [reindexSum_in, reindexColumn_in]
    rw [e1]
    simp only [totalShift, ModuleCat.hom_ofHom]
    erw [VA.StratumTotal.flagShift_in]
    exact mem_supp G (fun x => x ≤ a) _ p (pushFlag φ hφ σ) (fun i => ha (σ i)) _

theorem hat_F1_gen {CX B E K L : HA.ComplexOf R} (kX kT : ℤ) (hk : kT = kX + -1)
    (μ : CX ⟶ shiftCx (-1) B) (α : B ⟶ E) (φ : K ≅ shiftCx kX CX) (ψ : L ≅ shiftCx kT E)
    (G : K ⟶ L)
    (hG : G ≫ ψ.hom = φ.hom ≫ ResolutionPinning.shiftedFace kX kT hk
      (μ ≫ AugmentedFlow.shiftMap α (-1)))
    (n : ℤ) (h0 : n - kX = 0) (h1 : n - kT = 1) (h01 : (0 : ℤ) - -1 = 1) (v : K.X n) :
    hat ψ n 1 h1 ((G.f n).hom v) =
      (α.f 1).hom (SystemLift.cst B h01 ((μ.f 0).hom (hat φ n 0 h0 v))) := by
  have e : (ψ.hom.f n).hom ((G.f n).hom v) =
      SystemLift.cst E (show n - kX - -1 = n - kT by omega)
        ((α.f (n - kX - -1)).hom ((μ.f (n - kX)).hom ((φ.hom.f n).hom v))) :=
    congrArg (fun f => (f.f n).hom v) hG
  change SystemLift.cst E h1 ((ψ.hom.f n).hom ((G.f n).hom v)) = _
  rw [e]
  exact push_cast μ α (n - kX) (n - kT) h0 (by omega) h1 h01 ((φ.hom.f n).hom v)

/-- A degree one element of a total complex, as a flag sum of the degree used by `Supp`. -/
noncomputable def toFlag {S : Type} [PartialOrder S] [Fintype S] (G : HA.Diagram R S) :
    (HA.totalDiagram G).X 1 →ₗ[R] HA.flagSum G (0 + 1) where
  toFun y := y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem supp_toFlag {S : Type} [PartialOrder S] [Fintype S] (G : HA.Diagram R S) (U : S → Prop)
    (y : (HA.totalDiagram G).X 1) (hy : y ∈ Supp G U 1) : toFlag G y ∈ Supp G U (0 + 1) := hy

theorem flagD_toFlag {S : Type} [PartialOrder S] [Fintype S] (G : HA.Diagram R S)
    (y : (HA.totalDiagram G).X 1) :
    HA.flagD G (0 + 1) (toFlag G y) = ((HA.totalDiagram G).d 1 2).hom y :=
  (congrArg (fun f => f.hom y) (HA.totalDiagram_d G 1)).symm

theorem toFlag_cst {S : Type} [PartialOrder S] [Fintype S] (G : HA.Diagram R S)
    (h01 : (0 : ℤ) - -1 = 1) (y : (HA.totalDiagram G).X (0 - -1)) :
    toFlag G (SystemLift.cst (HA.totalDiagram G) h01 y) = y := rfl

theorem homology_eq_of_lift {A B : HA.ComplexOf R} (a : A ⟶ B) (k j : ℤ) (hj : j + 1 = k)
    (μ : A.X (k + 1)) (x : B.X k) (b : A.X k) (r : B.X j) (p : A.X (k + 1)) (q : B.X k)
    (hp : p = -μ - (A.d k (k + 1)).hom b)
    (hq : q = x + (a.f k).hom b + (B.d j k).hom r)
    (z z' : (CochainComplex.mappingCone a).cycles k)
    (hz : ((CochainComplex.mappingCone a).iCycles k).hom z =
      ((CochainComplex.mappingCone.inl a).v (k + 1) k (by omega)).hom (-μ) +
        ((CochainComplex.mappingCone.inr a).f k).hom x)
    (hz' : ((CochainComplex.mappingCone a).iCycles k).hom z' =
      ((CochainComplex.mappingCone.inl a).v (k + 1) k (by omega)).hom p +
        ((CochainComplex.mappingCone.inr a).f k).hom q) :
    ((CochainComplex.mappingCone a).homologyπ k).hom z' =
      ((CochainComplex.mappingCone a).homologyπ k).hom z := by
  have hdiff : ((CochainComplex.mappingCone a).iCycles k).hom z' -
        ((CochainComplex.mappingCone a).iCycles k).hom z =
      ((CochainComplex.mappingCone a).d j k).hom
        (((CochainComplex.mappingCone.inl a).v k j (by omega)).hom b +
          ((CochainComplex.mappingCone.inr a).f j).hom r) := by
    rw [hz', hz, cone_d_inl_inr a k j hj b r, hp, hq]
    simp only [map_sub, map_neg, map_add]
    abel
  have hb0 : z' - z = ((CochainComplex.mappingCone a).toCycles j k).hom
      (((CochainComplex.mappingCone.inl a).v k j (by omega)).hom b +
        ((CochainComplex.mappingCone.inr a).f j).hom r) := by
    apply (ModuleCat.mono_iff_injective
      ((CochainComplex.mappingCone a).iCycles k)).1 inferInstance
    rw [map_sub, hdiff]
    have e1 := congrArg ModuleCat.Hom.hom ((CochainComplex.mappingCone a).toCycles_i j k)
    exact (LinearMap.congr_fun e1 _).symm
  rw [← sub_eq_zero, ← map_sub, hb0]
  have e2 := congrArg ModuleCat.Hom.hom ((CochainComplex.mappingCone a).toCycles_comp_homologyπ j k)
  exact LinearMap.congr_fun e2 _

end Push

/-! ## The face and product terms of `μ(λ)` -/

section Terms

variable (c : GeomContext) (relF bdF : FModule (SuperComplex c.R) c.P)
  (relIso : ∀ t, relF.obj t ≅ AugmentedFlow.shiftCx (-t.vdim) (AugmentedFlow.augRel (c.coh t)))
  (bdIso : ∀ t, bdF.obj t ≅ AugmentedFlow.shiftCx (-t.vdim) (AugmentedFlow.augBd (c.coh t)))
  (bdArrow : bdF ⟶ relF)
  (lam : ∀ s : FlowTriple c.P, (relF.obj s).X (FreeResolution.cochainDegree s))

theorem cd_sub (t : FlowTriple c.P) : FreeResolution.cochainDegree t - -t.vdim = 0 := by
  change -t.vdim - -t.vdim = 0
  omega

theorem cd_succ_sub (t : FlowTriple c.P) : FreeResolution.cochainDegree t + 1 - -t.vdim = 1 := by
  change -t.vdim + 1 - -t.vdim = 1
  omega

theorem zero_sub_neg_one : (0 : ℤ) - -1 = 1 := rfl

/-- The face term, as an element of `C_vir(∂T)⁺`. -/
noncomputable def facePiece (t X : FlowTriple c.P) (d : FaceDatum t X) : (augBd (c.coh t)).X 1 :=
  SystemLift.cst (augBd (c.coh t)) zero_sub_neg_one
    (((faceMap (c.faces d).face (c.coh X) (c.coh t)).f 0).hom
      (hat (relIso X) (FreeResolution.cochainDegree X) 0 (cd_sub c X) (lam X)))

/-- The product term, as an element of `C_vir(∂T)⁺`. -/
noncomputable def prodPiece (t A B : FlowTriple c.P) (d : ProdDatum t A B) : (augBd (c.coh t)).X 1 :=
  SystemLift.cst (augBd (c.coh t)) zero_sub_neg_one
    (((prodMap (c.prods d).prod (c.coh A) (c.coh B) (c.coh t) (c.prods d).ez).f 0).hom
      (HA.tensorIn (augRel (c.coh A)) (augRel (c.coh B)) 0 0 0 (add_zero 0)
        (hat (relIso A) (FreeResolution.cochainDegree A) 0 (cd_sub c A) (lam A) ⊗ₜ[c.R]
          hat (relIso B) (FreeResolution.cochainDegree B) 0 (cd_sub c B) (lam B))))

noncomputable def term (t : FlowTriple c.P) :
    ℕ ⊕ (ℕ × c.P.total) → (relF.obj t).X (FreeResolution.cochainDegree t + 1)
  | .inl j => SystemLift.fTerm relF lam t j
  | .inr p => SystemLift.pTerm relF lam t p.1 p.2

noncomputable def coef (t : FlowTriple c.P) : ℕ ⊕ (ℕ × c.P.total) → ℤ
  | .inl j => -SystemLift.eps t j
  | .inr p => SystemLift.eps t p.1

noncomputable def pieceX (t : FlowTriple c.P) : {i // Good c t i} → (augBd (c.coh t)).X 1
  | ⟨.inl j, h⟩ => facePiece c relF relIso lam t (SystemLift.omt t j) (SystemLift.faceData h.1)
  | ⟨.inr p, h⟩ => prodPiece c relF relIso lam t (SystemLift.lft t p.1 p.2)
      (SystemLift.rgt t p.1 p.2) (SystemLift.prodData h.1)

noncomputable def piece (t : FlowTriple c.P) (i : {i // Good c t i}) :
    HA.flagSum (bdDiag (c.coh t)) (0 + 1) :=
  toFlag (bdDiag (c.coh t)) (pieceX c relF relIso lam t i)

theorem prodPush_eq {t A B : FlowTriple c.P} (d : ProdDatum t A B) :
    AugmentedFlow.prodPush (c.prods d).prod (c.coh A) (c.coh B) (c.coh t) (c.prods d).ez =
      prodMap (c.prods d).prod (c.coh A) (c.coh B) (c.coh t) (c.prods d).ez ≫
        AugmentedFlow.shiftMap (augArrow (c.coh t)) (-1) := rfl

variable (hV : ResolutionPinning.VirtualPinned c.data c.coh c.oc c.pc relF relIso bdF bdIso
  c.faces c.prods)

include hV

theorem hat_F1 {t X : FlowTriple c.P} (d : FaceDatum t X)
    (v : (relF.obj X).X (FreeResolution.cochainDegree t + 1))
    (h0 : FreeResolution.cochainDegree t + 1 - -X.vdim = 0) :
    hat (relIso t) (FreeResolution.cochainDegree t + 1) 1 (cd_succ_sub c t)
        (SystemLift.F1 relF d (FreeResolution.cochainDegree t + 1) v) =
      ((augArrow (c.coh t)).f 1).hom (SystemLift.cst (augBd (c.coh t)) zero_sub_neg_one
        (((faceMap (c.faces d).face (c.coh X) (c.coh t)).f 0).hom
          (hat (relIso X) (FreeResolution.cochainDegree t + 1) 0 h0 v))) := by
  have hdim : -t.vdim = -X.vdim + -1 := by
    rw [AugmentedFlow.vdim_face d]
    ring
  exact hat_F1_gen (-X.vdim) (-t.vdim) hdim (faceMap (c.faces d).face (c.coh X) (c.coh t))
    (augArrow (c.coh t)) (relIso X) (relIso t) (relF.toFModuleData.faceMap d) (hV.rel_face d) _ h0
    (cd_succ_sub c t) zero_sub_neg_one v

theorem hat_P2 {t A B : FlowTriple c.P} (d : ProdDatum t A B) (i j : ℤ)
    (h : i + j = FreeResolution.cochainDegree t + 1) (x : (relF.obj A).X i)
    (y : (relF.obj B).X j) (hi : i - -A.vdim = 0) (hj : j - -B.vdim = 0) :
    hat (relIso t) (FreeResolution.cochainDegree t + 1) 1 (cd_succ_sub c t)
        (SystemLift.P2 relF d i j (FreeResolution.cochainDegree t + 1) h x y) =
      ((augArrow (c.coh t)).f 1).hom (SystemLift.cst (augBd (c.coh t)) zero_sub_neg_one
        (((prodMap (c.prods d).prod (c.coh A) (c.coh B) (c.coh t) (c.prods d).ez).f 0).hom
          (HA.tensorIn (augRel (c.coh A)) (augRel (c.coh B)) 0 0 0 (add_zero 0)
            (hat (relIso A) i 0 hi x ⊗ₜ[c.R] hat (relIso B) j 0 hj y)))) := by
  have hdim : -t.vdim = -A.vdim + -B.vdim + -1 := by
    rw [AugmentedFlow.vdim_prod d]
    ring
  have e := hV.rel_prod d i j (FreeResolution.cochainDegree t + 1) h x y
  rw [prodPush_eq c d] at e
  dsimp only at e
  have e2 : ((relIso t).hom.f (FreeResolution.cochainDegree t + 1)).hom
        (((relF.toFModuleData.prodMap d).f (FreeResolution.cochainDegree t + 1)).hom
          (FreeResolution.tensorElem (relF.obj A) (relF.obj B) i j
            (FreeResolution.cochainDegree t + 1) h x y)) =
      ((ResolutionPinning.shiftedProd (-A.vdim) (-B.vdim) (-t.vdim) hdim
        (prodMap (c.prods d).prod (c.coh A) (c.coh B) (c.coh t) (c.prods d).ez ≫
          AugmentedFlow.shiftMap (augArrow (c.coh t)) (-1))).f
          (FreeResolution.cochainDegree t + 1)).hom
        (HA.tensorIn (shiftCx (-A.vdim) (augRel (c.coh A)))
          (shiftCx (-B.vdim) (augRel (c.coh B))) (FreeResolution.cochainDegree t + 1) i j h
          (((relIso A).hom.f i).hom x ⊗ₜ[c.R] ((relIso B).hom.f j).hom y)) := by
    refine Eq.trans ?_ (e.trans ?_)
    · with_reducible rfl
    · with_reducible rfl
  change SystemLift.cst (augRel (c.coh t)) (cd_succ_sub c t)
    (((relIso t).hom.f (FreeResolution.cochainDegree t + 1)).hom
      (((relF.toFModuleData.prodMap d).f (FreeResolution.cochainDegree t + 1)).hom
        (FreeResolution.tensorElem (relF.obj A) (relF.obj B) i j
          (FreeResolution.cochainDegree t + 1) h x y))) = _
  rw [e2]
  refine (push_prod (-A.vdim) (-B.vdim) (-t.vdim) (FreeResolution.cochainDegree t + 1) i j h hdim
    (prodMap (c.prods d).prod (c.coh A) (c.coh B) (c.coh t) (c.prods d).ez) (augArrow (c.coh t))
    (((relIso A).hom.f i).hom x) (((relIso B).hom.f j).hom y) hi hj (cd_succ_sub c t)
    zero_sub_neg_one).trans ?_
  rw [hat_apply, hat_apply]

theorem hat_term (t : FlowTriple c.P) (i : {i // Good c t i}) :
    hat (relIso t) (FreeResolution.cochainDegree t + 1) 1 (cd_succ_sub c t)
        (term c relF lam t i.1) =
      ((augArrow (c.coh t)).f 1).hom (pieceX c relF relIso lam t i) := by
  rcases i with ⟨(j | p), h⟩
  · have hdeg := SystemLift.degFace (SystemLift.faceData h.1)
    have h0 : FreeResolution.cochainDegree t + 1 - -(SystemLift.omt t j).vdim = 0 := by
      change -t.vdim + 1 - -(SystemLift.omt t j).vdim = 0
      change -(SystemLift.omt t j).vdim = -t.vdim + 1 at hdeg
      omega
    have e : term c relF lam t (.inl j) =
        SystemLift.F1 relF (SystemLift.faceData h.1) (FreeResolution.cochainDegree t + 1)
          (SystemLift.cst _ (SystemLift.degFace (SystemLift.faceData h.1))
            (lam (SystemLift.omt t j))) := dif_pos h.1
    change hat (relIso t) _ 1 _ (term c relF lam t (.inl j)) = _
    rw [e]
    refine (hat_F1 c relF bdF relIso bdIso hV (SystemLift.faceData h.1) _ h0).trans ?_
    change _ = ((augArrow (c.coh t)).f 1).hom (facePiece c relF relIso lam t (SystemLift.omt t j)
      (SystemLift.faceData h.1))
    unfold facePiece
    rw [hat_cst]
  · have e : term c relF lam t (.inr p) =
        SystemLift.P2 relF (SystemLift.prodData h.1)
          (FreeResolution.cochainDegree (SystemLift.lft t p.1 p.2))
          (FreeResolution.cochainDegree (SystemLift.rgt t p.1 p.2))
          (FreeResolution.cochainDegree t + 1) (SystemLift.degProd (SystemLift.prodData h.1))
          (lam (SystemLift.lft t p.1 p.2)) (lam (SystemLift.rgt t p.1 p.2)) := dif_pos h.1
    change hat (relIso t) _ 1 _ (term c relF lam t (.inr p)) = _
    rw [e]
    refine (hat_P2 c relF bdF relIso bdIso hV (SystemLift.prodData h.1)
      (FreeResolution.cochainDegree (SystemLift.lft t p.1 p.2))
      (FreeResolution.cochainDegree (SystemLift.rgt t p.1 p.2))
      (SystemLift.degProd (SystemLift.prodData h.1))
      (lam (SystemLift.lft t p.1 p.2)) (lam (SystemLift.rgt t p.1 p.2))
      (cd_sub c _) (cd_sub c _)).trans ?_
    change _ = ((augArrow (c.coh t)).f 1).hom (prodPiece c relF relIso lam t
      (SystemLift.lft t p.1 p.2) (SystemLift.rgt t p.1 p.2) (SystemLift.prodData h.1))
    rw [prodPiece]

omit hV

theorem bdry_eq (hsupp : ∀ t, relF.Supp t → c.F.X.Supp t) (s : FlowTriple c.P)
    [Fintype {i // Good c s i}] :
    SystemLift.bdry relF lam s =
      ∑ i : {i // Good c s i}, coef c s i.1 • term c relF lam s i.1 := by
  set S : Finset (ℕ ⊕ (ℕ × c.P.total)) :=
    (Finset.univ : Finset {i // Good c s i}).image Subtype.val with hS
  have mem_S : ∀ x, x ∈ S ↔ Good c s x := by
    intro x
    rw [hS, Finset.mem_image]
    constructor
    · rintro ⟨a, _, rfl⟩
      exact a.2
    · intro h
      exact ⟨⟨x, h⟩, Finset.mem_univ _, rfl⟩
  have himg : ∑ i : {i // Good c s i}, coef c s i.1 • term c relF lam s i.1 =
      ∑ x ∈ S, coef c s x • term c relF lam s x := by
    rw [hS]
    exact (Finset.sum_image (f := fun x => coef c s x • term c relF lam s x)
      (fun a _ b _ h => Subtype.ext h)).symm
  rw [himg, ← Finset.toLeft_disjSum_toRight (u := S), Finset.sum_disj_sum]
  have hf : ∀ j, SystemLift.fTerm relF lam s j ≠ 0 → Good c s (.inl j) := by
    intro j hj
    obtain ⟨h1, h2⟩ := SystemLift.fTerm_ne relF lam hj
    exact ⟨h1, hsupp _ (SystemLift.supp_of_ne relF h2)⟩
  have hp : ∀ k x, SystemLift.pTerm relF lam s k x ≠ 0 → Good c s (.inr (k, x)) := by
    intro k x hx
    obtain ⟨h1, h2, h3⟩ := SystemLift.pTerm_ne relF lam hx
    exact ⟨h1, hsupp _ (SystemLift.supp_of_ne relF h2), hsupp _ (SystemLift.supp_of_ne relF h3)⟩
  have face : ∑ j ∈ Finset.range (s.n + 1),
        SystemLift.eps s j • SystemLift.fTerm relF lam s j =
      ∑ j ∈ S.toLeft, SystemLift.eps s j • SystemLift.fTerm relF lam s j := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro j hj
      rw [Finset.mem_toLeft, mem_S] at hj
      have := hj.1.2
      exact Finset.mem_range.2 (by omega)
    · intro j _ hj
      have : SystemLift.fTerm relF lam s j = 0 := by
        by_contra h
        exact hj (Finset.mem_toLeft.2 ((mem_S _).2 (hf j h)))
      rw [this, smul_zero]
  have prod : ∑ k ∈ Finset.range (s.n + 1),
        SystemLift.eps s k • ∑ᶠ x : c.P.total, SystemLift.pTerm relF lam s k x =
      ∑ q ∈ S.toRight, SystemLift.eps s q.1 • SystemLift.pTerm relF lam s q.1 q.2 := by
    set T := S.toRight.image Prod.snd with hT
    have h1 : ∀ k, ∑ᶠ x : c.P.total, SystemLift.pTerm relF lam s k x =
        ∑ x ∈ T, SystemLift.pTerm relF lam s k x := by
      intro k
      refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
      rw [Finset.mem_coe, hT, Finset.mem_image]
      exact ⟨(k, x), Finset.mem_toRight.2 ((mem_S _).2 (hp k x hx)), rfl⟩
    simp only [h1, Finset.smul_sum]
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_subset ?_ ?_
    · rintro ⟨k, x⟩ hq
      have hq' := hq
      rw [Finset.mem_toRight, mem_S] at hq'
      refine Finset.mem_product.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hq'.1.le), ?_⟩
      rw [hT, Finset.mem_image]
      exact ⟨(k, x), hq, rfl⟩
    · rintro ⟨k, x⟩ _ hq
      have : SystemLift.pTerm relF lam s k x = 0 := by
        by_contra h
        exact hq (Finset.mem_toRight.2 ((mem_S _).2 (hp k x h)))
      rw [this, smul_zero]
  unfold SystemLift.bdry
  rw [prod, face]
  change _ = (∑ j ∈ S.toLeft, (-SystemLift.eps s j) • SystemLift.fTerm relF lam s j) +
    ∑ q ∈ S.toRight, SystemLift.eps s q.1 • SystemLift.pTerm relF lam s q.1 q.2
  simp only [neg_smul, Finset.sum_neg_distrib]
  abel

/-! ## The boundary part as a sum of the face and product terms -/

theorem augArrow_injective (s : FlowTriple c.P) (n : ℤ) :
    Function.Injective ((augArrow (c.coh s)).f n).hom := by
  have inj_iso : ∀ {K L : HA.ComplexOf c.R} (f : K ⟶ L) [IsIso f] (m : ℤ),
      Function.Injective (f.f m).hom := by
    intro K L f _ m
    have : IsIso (f.f m) :=
      inferInstanceAs (IsIso ((HomologicalComplex.eval _ _ m).map f))
    exact (ModuleCat.mono_iff_injective _).1 inferInstance
  refine flagSumMap_injective (bdArrow (c.coh s)) n fun a b hab m => ?_
  change Function.Injective ((bdArrowApp c.data s hab).f m).hom
  unfold bdArrowApp
  split_ifs with h
  · have h1 := inj_iso (eqToHom (bdTerm_top c.data s hab h)) m
    have h2 : Function.Injective (((VA.virtualBoundaryArrow (closedA c.data s hab) c.R
        (c.data.units s b)).app (VA.fullSupport _)).f m).hom := by
      refine flagSumMap_injective
        (VA.bdDiagramArrow (closedA c.data s hab) c.R (c.data.units s b) (VA.fullSupport _)) m
        fun I J _ q => ?_
      exact ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Boundary.boundaryArrow_injective
        _ _ I J _ q
    have h3 : Function.Injective ((toShift (R := c.R) (a.codim : ℤ)
        (by have := h.1; omega) (relV c.data s hab)).f m).hom := by
      change Function.Injective (((relV c.data s hab).XIsoOfEq
        (show m = m - (a.codim : ℤ) by have := h.1; omega)).hom).hom
      exact (ModuleCat.mono_iff_injective _).1 inferInstance
    intro x y hxy
    exact h1 (h2 (h3 hxy))
  · exact inj_iso _ m

include hV

theorem hat_boundary (hsupp : ∀ t, relF.Supp t → c.F.X.Supp t)
    (hsq : ∀ t, (bdIso t).inv ≫ bdArrow.app t ≫ (relIso t).hom =
      AugmentedFlow.shiftMap (augArrow (c.coh t)) (-t.vdim))
    (s : FlowTriple c.P) (μ : (bdF.obj s).X (FreeResolution.cochainDegree s + 1))
    (hμ : ((bdArrow.app s).f (FreeResolution.cochainDegree s + 1)).hom μ =
      SystemLift.bdry relF lam s) [Fintype {i // Good c s i}] :
    hat (bdIso s) (FreeResolution.cochainDegree s + 1) 1 (cd_succ_sub c s) μ =
      ∑ i : {i // Good c s i}, coef c s i.1 • pieceX c relF relIso lam s i := by
  refine augArrow_injective c s 1 ?_
  rw [← hat_arrow (bdIso s) (relIso s) (bdArrow.app s) (augArrow (c.coh s)) (hsq s), hμ,
    bdry_eq c relF lam hsupp s, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul, hat_term c relF bdF relIso bdIso lam hV s i]

omit hV

/-! ## Supports of the terms -/

theorem facePiece_supp (t X : FlowTriple c.P) (d : FaceDatum t X) (hX : c.F.X.Supp X) :
    facePiece c relF relIso lam t X d ∈
      Supp (bdDiag (c.coh t)) (fun a => a ≤ faceStratum c.F.X d (c.top X hX)) 1 := by
  refine supp_cst (bdDiag (c.coh t)) _ _ _ ?_
  exact supp_image (faceStratum c.F.X d) (faceStratum_strictMono d) (bdDiag (c.coh t)) _
    (fun x => faceStratum_mono c.F.X d (FModule.Strata.le_top c.F.X X hX x)) 0 _

theorem prodPiece_supp (t A B : FlowTriple c.P) (d : ProdDatum t A B) (hA : c.F.X.Supp A)
    (hB : c.F.X.Supp B) :
    prodPiece c relF relIso lam t A B d ∈
      Supp (bdDiag (c.coh t)) (fun a => a ≤ prodStratum c.F.X d (c.top A hA) (c.top B hB)) 1 := by
  refine supp_cst (bdDiag (c.coh t)) _ _ _ ?_
  exact supp_image (fun p : c.F.X.Strata A × c.F.X.Strata B => prodStratum c.F.X d p.1 p.2)
    (prodStratum_strictMono d) (bdDiag (c.coh t)) _
    (fun p => prodStratum_mono c.F.X d (FModule.Strata.le_top c.F.X A hA p.1)
      (FModule.Strata.le_top c.F.X B hB p.2)) 0 _

theorem piece_supp (t : FlowTriple c.P) (i : {i // Good c t i}) :
    piece c relF relIso lam t i ∈ Supp (bdDiag (c.coh t)) (fun a => a ≤ strat c t i) (0 + 1) := by
  refine supp_toFlag _ _ _ ?_
  rcases i with ⟨(j | p), h⟩
  · exact facePiece_supp c relF relIso lam t _ (SystemLift.faceData h.1) h.2
  · exact prodPiece_supp c relF relIso lam t _ _ (SystemLift.prodData h.1) h.2.1 h.2.2

theorem strat_ne_top (t : FlowTriple c.P) (h : c.F.X.Supp t) (i : {i // Good c t i}) :
    strat c t i ≠ c.top t h := by
  intro e
  have := codim_strat c t i
  rw [e, c.codim_top] at this
  exact absurd this (by omega)

theorem piece_lift (t : FlowTriple c.P) (h : c.F.X.Supp t) (i : {i // Good c t i}) :
    ∃ g : HA.flagSum (c.below t h) (0 + 1),
      g ∈ Supp (c.below t h) (fun a => a.1 ≤ strat c t i) (0 + 1) ∧
        c.incl t h (0 + 1) g = piece c relF relIso lam t i := by
  have hne : ∀ a, a ≤ strat c t i → a ≠ c.top t h := by
    intro a ha e
    have h1 := FModule.Strata.codim_antitone ha
    rw [codim_strat, e, c.codim_top] at h1
    omega
  obtain ⟨g, hg, e⟩ := Submodule.mem_map.1 (supp_le_map_incl (bdDiag (c.coh t))
    (belowTop (c.top t h)) (fun a => a ≤ strat c t i)
    (fun a : {a // a ≠ c.top t h} => a.1 ≤ strat c t i)
    (fun a ha => ⟨⟨a, hne a ha⟩, rfl, ha⟩) (0 + 1) (piece_supp c relF relIso lam t i))
  exact ⟨g, hg, e⟩

theorem incl_injective (t : FlowTriple c.P) (h : c.F.X.Supp t) (q : ℤ) :
    Function.Injective (c.incl t h q) := by
  have down : ∀ ⦃a b : c.F.X.Strata t⦄, a ≤ b → b ≠ c.top t h → a ≠ c.top t h := by
    intro a b hab hb e
    exact hb (le_antisymm (FModule.Strata.le_top c.F.X t h b) (e ▸ hab))
  exact inclSum_inP_injective (bdDiag (c.coh t)) (fun a => a ≠ c.top t h) down q

/-! ## The class of the fundamental section -/

theorem toFlag_cst_augBd (c : GeomContext) (t : FlowTriple c.P)
    (y : (augBd (c.coh t)).X (0 - -1)) :
    toFlag (bdDiag (c.coh t)) (SystemLift.cst (augBd (c.coh t)) zero_sub_neg_one y) = y :=
  toFlag_cst _ _ _

theorem toFlag_facePiece (t X : FlowTriple c.P) (d : FaceDatum t X) :
    toFlag (bdDiag (c.coh t)) (facePiece c relF relIso lam t X d) =
      ((faceMap (c.faces d).face (c.coh X) (c.coh t)).f 0).hom
        (hat (relIso X) (FreeResolution.cochainDegree X) 0 (cd_sub c X) (lam X)) := by
  rw [facePiece]
  refine (toFlag_cst_augBd c t _).trans ?_
  with_reducible rfl

theorem toFlag_prodPiece (t A B : FlowTriple c.P) (d : ProdDatum t A B) :
    toFlag (bdDiag (c.coh t)) (prodPiece c relF relIso lam t A B d) =
      ((prodMap (c.prods d).prod (c.coh A) (c.coh B) (c.coh t) (c.prods d).ez).f 0).hom
        (HA.tensorIn (augRel (c.coh A)) (augRel (c.coh B)) 0 0 0 (add_zero 0)
          (hat (relIso A) (FreeResolution.cochainDegree A) 0 (cd_sub c A) (lam A) ⊗ₜ[c.R]
            hat (relIso B) (FreeResolution.cochainDegree B) 0 (cd_sub c B) (lam B))) := by
  rw [prodPiece]
  refine (toFlag_cst_augBd c t _).trans ?_
  with_reducible rfl

theorem piece_inl (t : FlowTriple c.P) (j : ℕ) (hg : Good c t (.inl j)) :
    piece c relF relIso lam t ⟨.inl j, hg⟩ =
      ((faceMap (c.faces (SystemLift.faceData hg.1)).face (c.coh (SystemLift.omt t j))
        (c.coh t)).f 0).hom
        (hat (relIso (SystemLift.omt t j)) (FreeResolution.cochainDegree (SystemLift.omt t j)) 0
          (cd_sub c _) (lam (SystemLift.omt t j))) := by
  rw [piece, pieceX, toFlag_facePiece]

theorem piece_inr (t : FlowTriple c.P) (p : ℕ × c.P.total) (hg : Good c t (.inr p)) :
    piece c relF relIso lam t ⟨.inr p, hg⟩ =
      ((prodMap (c.prods (SystemLift.prodData hg.1)).prod (c.coh (SystemLift.lft t p.1 p.2))
        (c.coh (SystemLift.rgt t p.1 p.2)) (c.coh t)
        (c.prods (SystemLift.prodData hg.1)).ez).f 0).hom
        (HA.tensorIn (augRel (c.coh (SystemLift.lft t p.1 p.2)))
          (augRel (c.coh (SystemLift.rgt t p.1 p.2))) 0 0 0 (add_zero 0)
          (hat (relIso (SystemLift.lft t p.1 p.2))
              (FreeResolution.cochainDegree (SystemLift.lft t p.1 p.2)) 0 (cd_sub c _)
              (lam (SystemLift.lft t p.1 p.2)) ⊗ₜ[c.R]
            hat (relIso (SystemLift.rgt t p.1 p.2))
              (FreeResolution.cochainDegree (SystemLift.rgt t p.1 p.2)) 0 (cd_sub c _)
              (lam (SystemLift.rgt t p.1 p.2)))) := by
  rw [piece, pieceX, toFlag_prodPiece]

theorem basicClass_of
    (hsq : ∀ t, (bdIso t).inv ≫ bdArrow.app t ≫ (relIso t).hom =
      AugmentedFlow.shiftMap (augArrow (c.coh t)) (-t.vdim))
    (val : ∀ (t : FlowTriple c.P) (h : c.F.X.Supp t),
      (CochainComplex.mappingCone (bdArrow.app t)).homology (FreeResolution.cochainDegree t)
        →ₗ[c.R] ↥(GA.coeffSections (c.ω.O t (c.top t h)) c.R))
    (hpin : ∀ (t : FlowTriple c.P) (h : c.F.X.Supp t), Function.Bijective (val t h) ∧
      ResolutionPinning.ConePinned c.data (c.top t h) (c.Atl.atlas t (c.top t h)).atlas
        (c.ω.O t (c.top t h)) (c.ω.isOrientation t (c.top t h))
        (Resolution.incIdx c.e t (c.top t h))
        (fun I => ⟨fun y => c.hc t (c.top t h) I y.val,
          (c.hc t (c.top t h) I).continuous.comp continuous_subtype_val⟩)
        (bdArrow.app t) (FreeResolution.cochainDegree t)
        (ResolutionPinning.augBdEmbed (c.coh t) (c.top t h) (c.codim_top t h) (bdIso t)
          (FreeResolution.cochainDegree t) rfl)
        (ResolutionPinning.augRelEmbed (c.coh t) (c.top t h) (c.codim_top t h) (relIso t)
          (FreeResolution.cochainDegree t) rfl)
        (val t h))
    (s : FlowTriple c.P) (hs : c.F.X.Supp s)
    (x : (relF.obj s).X (FreeResolution.cochainDegree s))
    (μ : (bdF.obj s).X (FreeResolution.cochainDegree s + 1))
    (hμ : SystemLift.dd1 (bdF.obj s) (FreeResolution.cochainDegree s + 1) μ = 0)
    (hx : SystemLift.dd1 (relF.obj s) (FreeResolution.cochainDegree s) x =
      ((bdArrow.app s).f (FreeResolution.cochainDegree s + 1)).hom μ)
    (z : (CochainComplex.mappingCone (bdArrow.app s)).cycles (FreeResolution.cochainDegree s))
    (hz : ((CochainComplex.mappingCone (bdArrow.app s)).iCycles
        (FreeResolution.cochainDegree s)).hom z =
      ((CochainComplex.mappingCone.inl (bdArrow.app s)).v (FreeResolution.cochainDegree s + 1)
          (FreeResolution.cochainDegree s) (by omega)).hom (-μ) +
        ((CochainComplex.mappingCone.inr (bdArrow.app s)).f
          (FreeResolution.cochainDegree s)).hom x)
    (hv : val s hs (((CochainComplex.mappingCone (bdArrow.app s)).homologyπ
        (FreeResolution.cochainDegree s)).hom z) = c.sigma s hs) :
    c.IsBasicClass s hs
      (hat (bdIso s) (FreeResolution.cochainDegree s + 1) 1 (cd_succ_sub c s) μ)
      (hat (relIso s) (FreeResolution.cochainDegree s) 0 (cd_sub c s) x) := by
  have dμ : ((augBd (c.coh s)).d 1 2).hom
      (hat (bdIso s) (FreeResolution.cochainDegree s + 1) 1 (cd_succ_sub c s) μ) = 0 := by
    have h2 : FreeResolution.cochainDegree s + 1 + 1 - -s.vdim = 2 := by
      have := cd_succ_sub c s
      omega
    rw [← hat_d (bdIso s) _ 1 (cd_succ_sub c s) (FreeResolution.cochainDegree s + 1 + 1) 2 h2 μ]
    change hat (bdIso s) _ 2 h2
      (SystemLift.dd1 (bdF.obj s) (FreeResolution.cochainDegree s + 1) μ) = 0
    rw [hμ, map_zero]
  have dx : ((augRel (c.coh s)).d 0 1).hom
        (hat (relIso s) (FreeResolution.cochainDegree s) 0 (cd_sub c s) x) =
      ((augArrow (c.coh s)).f 1).hom
        (hat (bdIso s) (FreeResolution.cochainDegree s + 1) 1 (cd_succ_sub c s) μ) := by
    rw [← hat_d (relIso s) _ 0 (cd_sub c s) (FreeResolution.cochainDegree s + 1) 1
      (cd_succ_sub c s) x]
    change hat (relIso s) _ 1 (cd_succ_sub c s)
      (SystemLift.dd1 (relF.obj s) (FreeResolution.cochainDegree s) x) = _
    rw [hx]
    exact hat_arrow (bdIso s) (relIso s) (bdArrow.app s) (augArrow (c.coh s)) (hsq s) _ 1
      (cd_succ_sub c s) μ
  refine ⟨dμ, dx, ?_⟩
  obtain ⟨u, hu⟩ := (hpin s hs).2
  have hqi := (ImplicitAtlas.Full.FA.AugmentedCoherence.quasiIso c.data s (c.coh s) (c.oc s)).1
    (c.top s hs) (c.codim_top s hs)
  obtain ⟨W, b, r, hb, hr⟩ := cone_lift (c.vArrow s hs) (augArrow (c.coh s))
    (bdTop (c.coh s) (c.top s hs) (c.codim_top s hs))
    (relTop (c.coh s) (c.top s hs) (c.codim_top s hs))
    (augmented_square (c.coh s) (c.top s hs) (c.codim_top s hs)) hqi.2 hqi.1 _ _ dμ dx
  obtain ⟨z', hz', hcone⟩ := hu W
  refine ⟨u, W, ?_, b, r, hb, hr⟩
  have h0 : FreeResolution.cochainDegree s - -s.vdim = 0 := cd_sub c s
  have h1 : FreeResolution.cochainDegree s + 1 - -s.vdim = 1 := cd_succ_sub c s
  have hm : FreeResolution.cochainDegree s - 1 - -s.vdim = -1 := by omega
  have eb : ResolutionPinning.augBdEmbed (c.coh s) (c.top s hs) (c.codim_top s hs) (bdIso s)
        (FreeResolution.cochainDegree s) rfl (((HA.cone (c.vArrow s hs)).iCycles 0).hom W).1 =
      -μ - ((bdF.obj s).d (FreeResolution.cochainDegree s)
        (FreeResolution.cochainDegree s + 1)).hom
          (unhat (bdIso s) (FreeResolution.cochainDegree s) 0 h0 b) := by
    refine (congrArg (unhat (bdIso s) (FreeResolution.cochainDegree s + 1) 1 h1) hb).trans ?_
    rw [map_sub, map_neg, unhat_hat, unhat_d (bdIso s) (FreeResolution.cochainDegree s) 0 h0
      (FreeResolution.cochainDegree s + 1) 1 h1 b]
  have er : ResolutionPinning.augRelEmbed (c.coh s) (c.top s hs) (c.codim_top s hs) (relIso s)
        (FreeResolution.cochainDegree s) rfl (((HA.cone (c.vArrow s hs)).iCycles 0).hom W).2 =
      x + ((bdArrow.app s).f (FreeResolution.cochainDegree s)).hom
          (unhat (bdIso s) (FreeResolution.cochainDegree s) 0 h0 b) +
        ((relF.obj s).d (FreeResolution.cochainDegree s - 1) (FreeResolution.cochainDegree s)).hom
          (unhat (relIso s) (FreeResolution.cochainDegree s - 1) (-1) hm r) := by
    refine (congrArg (unhat (relIso s) (FreeResolution.cochainDegree s) 0 h0) hr).trans ?_
    rw [map_add, map_add, unhat_hat,
      ← unhat_arrow (bdIso s) (relIso s) (bdArrow.app s) (augArrow (c.coh s)) (hsq s)
        (FreeResolution.cochainDegree s) 0 h0 b,
      unhat_d (relIso s) (FreeResolution.cochainDegree s - 1) (-1) hm
        (FreeResolution.cochainDegree s) 0 h0 r]
  have hzz := homology_eq_of_lift (bdArrow.app s) (FreeResolution.cochainDegree s)
    (FreeResolution.cochainDegree s - 1) (by omega) μ x _ _ _ _ eb er z z' hz hz'
  have hv' : val s hs (((CochainComplex.mappingCone (bdArrow.app s)).homologyπ
        (FreeResolution.cochainDegree s)).hom z') =
      c.sigma s hs := by
    rw [hzz]
    exact hv
  intro w
  have := hcone w
  rw [hv'] at this
  exact this

end Terms

/-! ## The assembly -/

set_option maxHeartbeats 3200000 in
theorem assembly (hC : StratumClassStatement) (hD : FaceResidueStatement)
    (hE : ProdResidueStatement) (c : GeomContext) (relF bdF : FModule (SuperComplex c.R) c.P)
    (relIso : ∀ t, relF.obj t ≅ AugmentedFlow.shiftCx (-t.vdim) (AugmentedFlow.augRel (c.coh t)))
    (bdIso : ∀ t, bdF.obj t ≅ AugmentedFlow.shiftCx (-t.vdim) (AugmentedFlow.augBd (c.coh t)))
    (bdArrow : bdF ⟶ relF)
    (hV : ResolutionPinning.VirtualPinned c.data c.coh c.oc c.pc relF relIso bdF bdIso
      c.faces c.prods)
    (hsq : ∀ t, (bdIso t).inv ≫ bdArrow.app t ≫ (relIso t).hom =
      AugmentedFlow.shiftMap (augArrow (c.coh t)) (-t.vdim))
    (hsupp : ∀ t, relF.Supp t → c.F.X.Supp t)
    (val : ∀ (t : FlowTriple c.P) (h : c.F.X.Supp t),
      (CochainComplex.mappingCone (bdArrow.app t)).homology (FreeResolution.cochainDegree t)
        →ₗ[c.R] ↥(GA.coeffSections (c.ω.O t (c.top t h)) c.R))
    (hpin : ∀ (t : FlowTriple c.P) (h : c.F.X.Supp t), Function.Bijective (val t h) ∧
      ResolutionPinning.ConePinned c.data (c.top t h) (c.Atl.atlas t (c.top t h)).atlas
        (c.ω.O t (c.top t h)) (c.ω.isOrientation t (c.top t h))
        (Resolution.incIdx c.e t (c.top t h))
        (fun I => ⟨fun y => c.hc t (c.top t h) I y.val,
          (c.hc t (c.top t h) I).continuous.comp continuous_subtype_val⟩)
        (bdArrow.app t) (FreeResolution.cochainDegree t)
        (ResolutionPinning.augBdEmbed (c.coh t) (c.top t h) (c.codim_top t h) (bdIso t)
          (FreeResolution.cochainDegree t) rfl)
        (ResolutionPinning.augRelEmbed (c.coh t) (c.top t h) (c.codim_top t h) (relIso t)
          (FreeResolution.cochainDegree t) rfl)
        (val t h))
    (t : FlowTriple c.P) (h : c.F.X.Supp t)
    (lam : ∀ s : FlowTriple c.P, (relF.obj s).X (FreeResolution.cochainDegree s))
    (hrec : ∀ s : FlowTriple c.P, Relation.TransGen
        (fun s u : FlowTriple c.P => c.F.X.Supp s ∧
          ((∃ v : FlowTriple c.P, c.F.X.Supp v ∧ Nonempty (ProdDatum u s v)) ∨
           (∃ v : FlowTriple c.P, c.F.X.Supp v ∧ Nonempty (ProdDatum u v s)) ∨
           Nonempty (FaceDatum u s))) s t →
      ∀ hs : c.F.X.Supp s,
        SystemLift.dd1 (relF.obj s) (FreeResolution.cochainDegree s) (lam s) =
          SystemLift.bdry relF lam s ∧
        ∃ μ : (bdF.obj s).X (FreeResolution.cochainDegree s + 1),
          SystemLift.dd1 (bdF.obj s) (FreeResolution.cochainDegree s + 1) μ = 0 ∧
          ((bdArrow.app s).f (FreeResolution.cochainDegree s + 1)).hom μ =
            SystemLift.bdry relF lam s ∧
          (∃ z : (CochainComplex.mappingCone (bdArrow.app s)).cycles
              (FreeResolution.cochainDegree s),
            ((CochainComplex.mappingCone (bdArrow.app s)).iCycles
                (FreeResolution.cochainDegree s)).hom z =
              ((CochainComplex.mappingCone.inl (bdArrow.app s)).v
                  (FreeResolution.cochainDegree s + 1) (FreeResolution.cochainDegree s)
                  (by omega)).hom (-μ) +
                ((CochainComplex.mappingCone.inr (bdArrow.app s)).f
                  (FreeResolution.cochainDegree s)).hom (lam s) ∧
            val s hs (((CochainComplex.mappingCone (bdArrow.app s)).homologyπ
                (FreeResolution.cochainDegree s)).hom z) = c.sigma s hs))
    (μ : (bdF.obj t).X (FreeResolution.cochainDegree t + 1))
    (hμ : SystemLift.dd1 (bdF.obj t) (FreeResolution.cochainDegree t + 1) μ = 0)
    (hbd : ((bdArrow.app t).f (FreeResolution.cochainDegree t + 1)).hom μ =
      SystemLift.bdry relF lam t)
    (z : (CochainComplex.mappingCone (bdArrow.app t)).cycles (FreeResolution.cochainDegree t))
    (μ₀ : (bdF.obj t).X (FreeResolution.cochainDegree t + 1))
    (x₀ : (relF.obj t).X (FreeResolution.cochainDegree t))
    (hz : ((CochainComplex.mappingCone (bdArrow.app t)).iCycles
        (FreeResolution.cochainDegree t)).hom z =
      ((CochainComplex.mappingCone.inl (bdArrow.app t)).v (FreeResolution.cochainDegree t + 1)
          (FreeResolution.cochainDegree t) (by omega)).hom (-μ₀) +
        ((CochainComplex.mappingCone.inr (bdArrow.app t)).f
          (FreeResolution.cochainDegree t)).hom x₀)
    (hvz : val t h (((CochainComplex.mappingCone (bdArrow.app t)).homologyπ
        (FreeResolution.cochainDegree t)).hom z) = c.sigma t h) :
    ∃ w : (bdF.obj t).X (FreeResolution.cochainDegree t),
      μ = μ₀ + SystemLift.dd1 (bdF.obj t) (FreeResolution.cochainDegree t) w := by
  letI : ∀ s, Fintype {i // Good c s i} := fun s => Fintype.ofFinite _
  have dec : ∀ (s : FlowTriple c.P) (hs : c.F.X.Supp s)
      (μs : (bdF.obj s).X (FreeResolution.cochainDegree s + 1)),
      ((bdArrow.app s).f (FreeResolution.cochainDegree s + 1)).hom μs =
        SystemLift.bdry relF lam s →
      ∃ g : {i // Good c s i} → HA.flagSum (c.below s hs) (0 + 1),
        (∀ i, g i ∈ Supp (c.below s hs) (fun a => a.1 ≤ strat c s i) (0 + 1)) ∧
        (∀ i, c.incl s hs (0 + 1) (g i) = piece c relF relIso lam s i) ∧
        c.incl s hs (0 + 1) (∑ i, coef c s i.1 • g i) =
          toFlag (bdDiag (c.coh s))
            (hat (bdIso s) (FreeResolution.cochainDegree s + 1) 1 (cd_succ_sub c s) μs) := by
    intro s hs μs hμs
    choose g hg1 hg2 using piece_lift c relF relIso lam s hs
    refine ⟨g, hg1, hg2, ?_⟩
    rw [hat_boundary c relF bdF relIso bdIso bdArrow lam hV hsupp hsq s μs hμs, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_zsmul, hg2]
    rfl
  have hd : ((CochainComplex.mappingCone (bdArrow.app t)).d (FreeResolution.cochainDegree t)
      (FreeResolution.cochainDegree t + 1)).hom
      (((CochainComplex.mappingCone (bdArrow.app t)).iCycles
        (FreeResolution.cochainDegree t)).hom z) = 0 :=
    congrArg (fun f => f.hom z)
      ((CochainComplex.mappingCone (bdArrow.app t)).iCycles_d (FreeResolution.cochainDegree t)
        (FreeResolution.cochainDegree t + 1))
  rw [hz] at hd
  obtain ⟨hμ0, hx0⟩ := cone_cycle (bdArrow.app t) (FreeResolution.cochainDegree t) μ₀ x₀ hd
  have basic0 := basicClass_of c relF bdF relIso bdIso bdArrow hsq val hpin t h x₀ μ₀ hμ0 hx0 z
    hz hvz
  have basic : ∀ (s : FlowTriple c.P) (hs : c.F.X.Supp s), Relation.TransGen
        (fun s u : FlowTriple c.P => c.F.X.Supp s ∧
          ((∃ v : FlowTriple c.P, c.F.X.Supp v ∧ Nonempty (ProdDatum u s v)) ∨
           (∃ v : FlowTriple c.P, c.F.X.Supp v ∧ Nonempty (ProdDatum u v s)) ∨
           Nonempty (FaceDatum u s))) s t →
      ∃ μs : (bdF.obj s).X (FreeResolution.cochainDegree s + 1),
        ((bdArrow.app s).f (FreeResolution.cochainDegree s + 1)).hom μs =
          SystemLift.bdry relF lam s ∧
        c.IsBasicClass s hs
          (hat (bdIso s) (FreeResolution.cochainDegree s + 1) 1 (cd_succ_sub c s) μs)
          (hat (relIso s) (FreeResolution.cochainDegree s) 0 (cd_sub c s) (lam s)) := by
    intro s hs hr
    obtain ⟨hdx, μs, hdμ, harr, zs, hzs, hvs⟩ := hrec s hr hs
    exact ⟨μs, harr, basicClass_of c relF bdF relIso bdIso bdArrow hsq val hpin s hs (lam s) μs
      hdμ (by rw [harr]; exact hdx) zs hzs hvs⟩
  obtain ⟨κ₀, w₀, hκ₀, hμ₀⟩ := (hC c t h).1
    (hat (bdIso t) (FreeResolution.cochainDegree t + 1) 1 (cd_succ_sub c t) μ₀) basic0.1
  obtain ⟨g, hg1, hg2, hμg⟩ := dec t h μ hbd
  have hne := strat_ne_top c t h
  have hres0 : ∀ i : {i // Good c t i},
      ResidueZero (c.below t h) ⟨strat c t i, hne i⟩ (κ₀ - coef c t i.1 • g i) := by
    rintro ⟨(j | p), hg⟩
    · have hX : c.F.X.Supp (SystemLift.omt t j) := hg.2
      have d : FaceDatum t (SystemLift.omt t j) := SystemLift.faceData hg.1
      obtain ⟨μX, harr, basicX⟩ := basic _ hX
        (Relation.TransGen.single ⟨hX, Or.inr (Or.inr ⟨d⟩)⟩)
      obtain ⟨gX, _, _, hμX⟩ := dec _ hX μX harr
      have key0 := hD c (SystemLift.faceData hg.1) h hX _ _ basic0 _ _ basicX _ hμX κ₀ hκ₀ w₀ hμ₀
        (g ⟨.inl j, hg⟩)
      have key := key0 (by rw [hg2 ⟨.inl j, hg⟩, piece_inl c relF relIso lam t j hg])
        (hne ⟨.inl j, hg⟩)
      have e : κ₀ - coef c t (.inl j) • g ⟨.inl j, hg⟩ =
          κ₀ + SystemLift.eps t j • g ⟨.inl j, hg⟩ := by
        change κ₀ - (-SystemLift.eps t j) • g ⟨.inl j, hg⟩ = _
        rw [neg_smul, sub_neg_eq_add]
      change ResidueZero (c.below t h) _ (κ₀ - coef c t (.inl j) • g ⟨.inl j, hg⟩)
      rw [e]
      exact key
    · have hA : c.F.X.Supp (SystemLift.lft t p.1 p.2) := hg.2.1
      have hB : c.F.X.Supp (SystemLift.rgt t p.1 p.2) := hg.2.2
      have d : ProdDatum t (SystemLift.lft t p.1 p.2) (SystemLift.rgt t p.1 p.2) :=
        SystemLift.prodData hg.1
      obtain ⟨μA, harrA, basicA⟩ := basic _ hA
        (Relation.TransGen.single ⟨hA, Or.inl ⟨_, hB, ⟨d⟩⟩⟩)
      obtain ⟨μB, harrB, basicB⟩ := basic _ hB
        (Relation.TransGen.single ⟨hB, Or.inr (Or.inl ⟨_, hA, ⟨d⟩⟩)⟩)
      obtain ⟨gA, _, _, hμA⟩ := dec _ hA μA harrA
      obtain ⟨gB, _, _, hμB⟩ := dec _ hB μB harrB
      have key := hE c (SystemLift.prodData hg.1) h hA hB _ _ basic0 _ _ basicA _ _ basicB _ hμA _
        hμB κ₀ hκ₀ w₀ hμ₀ (g ⟨.inr p, hg⟩)
      refine key ?_ (hne ⟨.inr p, hg⟩)
      rw [hg2 ⟨.inr p, hg⟩, piece_inr c relF relIso lam t p hg]
  have hκ : HA.flagD (c.below t h) (0 + 1) (∑ i, coef c t i.1 • g i) = 0 := by
    apply incl_injective c t h (0 + 1 + 1)
    rw [map_zero, inclSum_flagD, hμg]
    have d0 : ((augBd (c.coh t)).d 1 2).hom
        (hat (bdIso t) (FreeResolution.cochainDegree t + 1) 1 (cd_succ_sub c t) μ) = 0 := by
      have h2 : FreeResolution.cochainDegree t + 1 + 1 - -t.vdim = 2 := by
        have := cd_succ_sub c t
        omega
      rw [← hat_d (bdIso t) _ 1 (cd_succ_sub c t) (FreeResolution.cochainDegree t + 1 + 1) 2 h2 μ]
      change hat (bdIso t) _ 2 h2
        (SystemLift.dd1 (bdF.obj t) (FreeResolution.cochainDegree t + 1) μ) = 0
      rw [hμ, map_zero]
    exact (flagD_toFlag (bdDiag (c.coh t)) _).trans d0
  have hres : ∀ s : {a : c.F.X.Strata t // a ≠ c.top t h}, s.1.codim = 1 →
      ResidueZero (c.below t h) s ((∑ i, coef c t i.1 • g i) - κ₀) := by
    intro s hs
    obtain ⟨i₀, hi₀⟩ := strat_surj c t s.1 hs
    have hs₀ : (⟨strat c t i₀, hne i₀⟩ : {a : c.F.X.Strata t // a ≠ c.top t h}) = s :=
      Subtype.ext hi₀
    have hresi : ResidueZero (c.below t h) s (κ₀ - coef c t i₀.1 • g i₀) := by
      rw [← hs₀]
      exact hres0 i₀
    have hinj : Function.Injective (fun i : {i // Good c t i} =>
        (⟨strat c t i, hne i⟩ : {a : c.F.X.Strata t // a ≠ c.top t h})) :=
      fun a b e => strat_injective c t (congrArg Subtype.val e)
    refine residue_sum (c.below t h) (ι := {i // Good c t i}) (fun i => coef c t i.1) g
      (fun i => ⟨strat c t i, hne i⟩) hg1 hinj s ?_ κ₀ i₀ hs₀ hresi
    intro i hi a ha has
    have hns : ¬ (⟨strat c t i, hne i⟩ : {a : c.F.X.Strata t // a ≠ c.top t h}) ≤ s := by
      intro hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · have := FModule.Strata.codim_strictAnti (show strat c t i < s.1 from hlt)
        rw [codim_strat, hs] at this
        omega
      · exact hi heq
    exact ⟨has, _, hns, lt_of_le_of_ne ha (fun e => hns (e ▸ has))⟩
  obtain ⟨w', hw'⟩ := (hC c t h).2 ((∑ i, coef c t i.1 • g i) - κ₀)
    (by rw [map_sub, hκ, hκ₀, sub_zero]) hres
  refine ⟨unhat (bdIso t) (FreeResolution.cochainDegree t) 0 (cd_sub c t)
    (c.incl t h 0 w' - w₀), ?_⟩
  have hfinal : hat (bdIso t) (FreeResolution.cochainDegree t + 1) 1 (cd_succ_sub c t) μ =
      hat (bdIso t) (FreeResolution.cochainDegree t + 1) 1 (cd_succ_sub c t) μ₀ +
        ((augBd (c.coh t)).d 0 1).hom (c.incl t h 0 w' - w₀) := by
    have eD : ∀ y : HA.flagSum (bdDiag (c.coh t)) 0,
        ((augBd (c.coh t)).d 0 1).hom y = HA.flagD (bdDiag (c.coh t)) 0 y := fun y =>
      congrArg (fun f => f.hom y) (HA.totalDiagram_d (bdDiag (c.coh t)) 0)
    have eκ : (∑ i, coef c t i.1 • g i) = κ₀ + HA.flagD (c.below t h) 0 w' := by
      rw [← hw']
      abel
    have e1 : c.incl t h (0 + 1) (∑ i, coef c t i.1 • g i) =
        c.incl t h (0 + 1) κ₀ + HA.flagD (bdDiag (c.coh t)) 0 (c.incl t h 0 w') := by
      rw [eκ, map_add]
      exact congrArg _ (inclSum_flagD (bdDiag (c.coh t)) (belowTop (c.top t h)) 0 w')
    refine hμg.symm.trans (e1.trans ?_)
    refine Eq.trans ?_ (congrArg₂ (· + ·) hμ₀.symm (eD (c.incl t h 0 w' - w₀)).symm)
    rw [map_sub]
    abel
  have h2 := congrArg (unhat (bdIso t) (FreeResolution.cochainDegree t + 1) 1 (cd_succ_sub c t))
    hfinal
  rw [unhat_hat, map_add, unhat_hat, unhat_d (bdIso t) _ 0 (cd_sub c t)
    (FreeResolution.cochainDegree t + 1) 1 (cd_succ_sub c t)] at h2
  exact h2

/-- **XT3_FLOER_AUG_SIGNED_BDRY_CLASS**, from the statements C, D and E. -/
theorem augBoundaryClass_of (hC : StratumClassStatement) (hD : FaceResidueStatement)
    (hE : ProdResidueStatement) :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
      {F : EquivariantFlowCategoryDiagram Z P H} (Atl : EquivariantCornerAtlas F)
      (B : ∀ t : FlowTriple P, Set (Atl.index t))
      (_ : ∀ (g : H) (t : FlowTriple P), Atl.barAct g t '' B t = B (F.gen.triple g t))
      (ω : CornerAtlas.EquivariantCoherentOrientation F Atl)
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
      (relF : FModule (SuperComplex R) P)
      (relIso : ∀ t, relF.obj t ≅ AugmentedFlow.shiftCx (-t.vdim) (AugmentedFlow.augRel (coh t)))
      (bdF : FModule (SuperComplex R) P)
      (bdIso : ∀ t, bdF.obj t ≅ AugmentedFlow.shiftCx (-t.vdim) (AugmentedFlow.augBd (coh t)))
      (bdArrow : bdF ⟶ relF),
      ResolutionPinning.VirtualPinned data coh oc pc relF relIso bdF bdIso faces prods →
      (∀ t, (bdIso t).inv ≫ bdArrow.app t ≫ (relIso t).hom =
        AugmentedFlow.shiftMap (AugmentedFlow.augArrow (coh t)) (-t.vdim)) →
      (∀ t, relF.Supp t → F.X.Supp t) →
      ∀ (val : ∀ (t : FlowTriple P) (h : F.X.Supp t),
        (CochainComplex.mappingCone (bdArrow.app t)).homology (FreeResolution.cochainDegree t)
          →ₗ[R] ↥(GA.coeffSections (ω.O t (FModule.Strata.top F.X t h)) R)),
      (∀ (t : FlowTriple P) (h : F.X.Supp t), Function.Bijective (val t h) ∧
        ResolutionPinning.ConePinned data
            (FModule.Strata.top F.X t h)
            (Atl.atlas t (FModule.Strata.top F.X t h)).atlas
            (ω.O t (FModule.Strata.top F.X t h))
            (ω.isOrientation t (FModule.Strata.top F.X t h))
            (Resolution.incIdx e t (FModule.Strata.top F.X t h))
            (fun I => ⟨fun y => hc t (FModule.Strata.top F.X t h) I y.val,
              (hc t (FModule.Strata.top F.X t h) I).continuous.comp continuous_subtype_val⟩)
            (bdArrow.app t) (FreeResolution.cochainDegree t)
            (ResolutionPinning.augBdEmbed (coh t) (FModule.Strata.top F.X t h)
              ((FModule.Strata.codim_eq_zero_iff _ t h _).mpr rfl) (bdIso t)
              (FreeResolution.cochainDegree t) rfl)
            (ResolutionPinning.augRelEmbed (coh t) (FModule.Strata.top F.X t h)
              ((FModule.Strata.codim_eq_zero_iff _ t h _).mpr rfl) (relIso t)
              (FreeResolution.cochainDegree t) rfl)
            (val t h)) →
      ∀ (t : FlowTriple P) (h : F.X.Supp t)
        (lam : ∀ s : FlowTriple P, (relF.obj s).X (FreeResolution.cochainDegree s)),
      (∀ s : FlowTriple P, Relation.TransGen
          (fun s u : FlowTriple P => F.X.Supp s ∧
            ((∃ v : FlowTriple P, F.X.Supp v ∧ Nonempty (ProdDatum u s v)) ∨
             (∃ v : FlowTriple P, F.X.Supp v ∧ Nonempty (ProdDatum u v s)) ∨
             Nonempty (FaceDatum u s))) s t →
        ∀ hs : F.X.Supp s,
          SystemLift.dd1 (relF.obj s) (FreeResolution.cochainDegree s) (lam s) =
            SystemLift.bdry relF lam s ∧
          ∃ μ : (bdF.obj s).X (FreeResolution.cochainDegree s + 1),
            SystemLift.dd1 (bdF.obj s) (FreeResolution.cochainDegree s + 1) μ = 0 ∧
            ((bdArrow.app s).f (FreeResolution.cochainDegree s + 1)).hom μ =
              SystemLift.bdry relF lam s ∧
            (∃ z : (CochainComplex.mappingCone (bdArrow.app s)).cycles
                (FreeResolution.cochainDegree s),
              ((CochainComplex.mappingCone (bdArrow.app s)).iCycles
                  (FreeResolution.cochainDegree s)).hom z =
                ((CochainComplex.mappingCone.inl (bdArrow.app s)).v
                    (FreeResolution.cochainDegree s + 1)
                    (FreeResolution.cochainDegree s) (by omega)).hom (-(μ)) +
                  ((CochainComplex.mappingCone.inr (bdArrow.app s)).f
                    (FreeResolution.cochainDegree s)).hom (lam s) ∧
              val s hs (((CochainComplex.mappingCone (bdArrow.app s)).homologyπ
                  (FreeResolution.cochainDegree s)).hom z) =
                (((s).vdim.negOnePow : ℤˣ) : ℤ) •
                  GA.oneSection (ω.O s (FModule.Strata.top F.X s hs)) R (ω.ω s hs)
                    (ω.ω_section s hs))) →
      ∀ (μ : (bdF.obj t).X (FreeResolution.cochainDegree t + 1)),
        SystemLift.dd1 (bdF.obj t) (FreeResolution.cochainDegree t + 1) μ = 0 →
        ((bdArrow.app t).f (FreeResolution.cochainDegree t + 1)).hom μ =
          SystemLift.bdry relF lam t →
      ∀ (z : (CochainComplex.mappingCone (bdArrow.app t)).cycles (FreeResolution.cochainDegree t))
        (μ₀ : (bdF.obj t).X (FreeResolution.cochainDegree t + 1))
        (x₀ : (relF.obj t).X (FreeResolution.cochainDegree t)),
        ((CochainComplex.mappingCone (bdArrow.app t)).iCycles
            (FreeResolution.cochainDegree t)).hom z =
          ((CochainComplex.mappingCone.inl (bdArrow.app t)).v
              (FreeResolution.cochainDegree t + 1)
              (FreeResolution.cochainDegree t) (by omega)).hom (-(μ₀)) +
            ((CochainComplex.mappingCone.inr (bdArrow.app t)).f
              (FreeResolution.cochainDegree t)).hom x₀ →
        val t h (((CochainComplex.mappingCone (bdArrow.app t)).homologyπ
            (FreeResolution.cochainDegree t)).hom z) =
          (((t).vdim.negOnePow : ℤˣ) : ℤ) •
            GA.oneSection (ω.O t (FModule.Strata.top F.X t h)) R (ω.ω t h)
              (ω.ω_section t h) →
        ∃ w : (bdF.obj t).X (FreeResolution.cochainDegree t),
          μ = μ₀ + SystemLift.dd1 (bdF.obj t) (FreeResolution.cochainDegree t) w := by
  intro Z P H _ F Atl B _ ω subB _ e hc hrestr hlevel R _ data hc_restr hc_face hc_prod _ coh oc pc
    faces prods relF relIso bdF bdIso bdArrow hV hsq hsupp val hpin t h lam hrec μ hμ hbd z μ₀ x₀
    hz hvz
  let c : GeomContext :=
    { Z := Z, P := P, H := H, F := F, Atl := Atl, B := B, ω := ω, subB := subB, e := e, hc := hc,
      restriction := hrestr, level := hlevel, R := R, data := data, hc_restr := hc_restr,
      hc_face := hc_face, hc_prod := hc_prod, coh := coh, oc := oc, pc := pc, faces := faces,
      prods := prods }
  exact assembly hC hD hE c relF bdF relIso bdIso bdArrow hV hsq hsupp val hpin t h lam hrec μ hμ
    hbd z μ₀ x₀ hz hvz

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
end
