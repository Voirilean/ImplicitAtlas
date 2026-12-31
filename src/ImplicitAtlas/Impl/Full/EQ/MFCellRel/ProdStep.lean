import ImplicitAtlas.Impl.Full.EQ.MFCellRel.CompStep

/-! Pardon, arXiv:1309.2370v6, §7.3: the Leibniz rule of a face step on one factor of a
product step, as an identity of chain maps between the regraded fixed chain complexes. -/
noncomputable section
open CategoryTheory MonoidalCategory
open scoped TensorProduct DirectSum Classical
namespace ImplicitAtlas.Impl.Full.EQ.MFCellRel

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.EQ.MFChainOps ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace
  (Matching timesRight timesLeft faceProdLeftLaw faceProdRightLaw)

set_option linter.all false
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

variable {R : Type} [CommRing R]

theorem pairCast_pair {I : Type} {Y : MFSet I} {A X : Type} [TopologicalSpace X] {T : Set X}
    {a b c : ℕ} (h : a = b) (h' : b = c) (h'' : a = c) {F : ObsSpace}
    (z : PairChain R Y A X T a ⊗[R] Line R F) :
    TensorProduct.map (pairCast R h').toLinearMap LinearMap.id
        (TensorProduct.map (pairCast R h).toLinearMap LinearMap.id z) =
      TensorProduct.map (pairCast R h'').toLinearMap LinearMap.id z := by
  subst h; subst h'
  rw [pairCast_rfl]
  exact LinearMap.congr_fun TensorProduct.map_id _

theorem pairCast_self {I : Type} {Y : MFSet I} {A X : Type} [TopologicalSpace X] {T : Set X}
    {a : ℕ} (h : a = a) {F : ObsSpace} (z : PairChain R Y A X T a ⊗[R] Line R F) :
    TensorProduct.map (pairCast R h).toLinearMap LinearMap.id z = z := by
  rw [pairCast_rfl]
  exact LinearMap.congr_fun TensorProduct.map_id _

section Prod
variable {I1 I1' I2 I2' K K' : Type} {Y1 : MFSet I1} {Y1' : MFSet I1'} {Y2 : MFSet I2}
  {Y2' : MFSet I2'} {Z : MFSet K} {Z' : MFSet K'}
  {A1 A1' A2 A2' B B' X1 X1' X2 X2' V V' : Type} [TopologicalSpace X1] [TopologicalSpace X1']
  [TopologicalSpace X2] [TopologicalSpace X2'] [TopologicalSpace V] [TopologicalSpace V']
  {T1 : Set X1} {T1' : Set X1'} {T2 : Set X2} {T2' : Set X2'} {U : Set V} {U' : Set V'}
  {ι1 ι1' ι2 ι2' ι ι' : Type} [DecidableEq ι1] [Fintype ι1] [DecidableEq ι1'] [Fintype ι1']
  [DecidableEq ι2] [Fintype ι2] [DecidableEq ι2'] [Fintype ι2'] [DecidableEq ι] [Fintype ι]
  [DecidableEq ι'] [Fintype ι']
  {L1 : GA.Labels.{0,0} ι1} {L1' : GA.Labels.{0,0} ι1'} {L2 : GA.Labels.{0,0} ι2}
  {L2' : GA.Labels.{0,0} ι2'} {LB : GA.Labels.{0,0} ι} {LB' : GA.Labels.{0,0} ι'}
  {Nf Nf' P P' : Type} [Fintype Nf] [Fintype Nf'] [Fintype P] [Fintype P']
  {M1 : MFPairModel Y1 A1 T1 R} {M1' : MFPairModel Y1' A1' T1' R}
  {M2 : MFPairModel Y2 A2 T2 R} {M2' : MFPairModel Y2' A2' T2' R}
  {N3 : MFPairModel Z B U R} {N4 : MFPairModel Z' B' U' R}
  {act1 : GA.Gamma L1 Finset.univ → (M1.C ⟶ M1.C)}
  {act1' : GA.Gamma L1' Finset.univ → (M1'.C ⟶ M1'.C)}
  {act2 : GA.Gamma L2 Finset.univ → (M2.C ⟶ M2.C)}
  {act2' : GA.Gamma L2' Finset.univ → (M2'.C ⟶ M2'.C)}
  {act3 : GA.Gamma LB Finset.univ → (N3.C ⟶ N3.C)}
  {act4 : GA.Gamma LB' Finset.univ → (N4.C ⟶ N4.C)}
  {col1 col1' col2 col2' col3 col4 : ℤ} {ε1 ε2 : ℕ → R}
  {μ : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z.toFaceIndex} {hμ : μ.Valid}

/-- A face step on the first factor commutes with the product step up to the sign `s`. -/
theorem prodL_chain
    {μ' : (Y1'.toFaceIndex.prod Y2.toFaceIndex).Hom Z'.toFaceIndex} {hμ' : μ'.Valid}
    {ψ : Z.toFaceIndex.Hom Z'.toFaceIndex} (hψ : ψ.Valid)
    {κf : StepData R Y1 Y1' A1 A1' X1 X1' T1 T1' (CellSteps.obsSpace L1)
      (CellSteps.obsSpace L1') Nf}
    {κp : StepData R Z Z (A1 ⊕ₗ A2) B (X1 × X2) V (prodSub T1 T2) U
      ((CellSteps.obsSpace L1).prod (CellSteps.obsSpace L2)) (CellSteps.obsSpace LB) P}
    {κp' : StepData R Z' Z' (A1' ⊕ₗ A2) B' (X1' × X2) V' (prodSub T1' T2) U'
      ((CellSteps.obsSpace L1').prod (CellSteps.obsSpace L2)) (CellSteps.obsSpace LB') P'}
    {κf' : StepData R Z Z' B B' V V' U U' (CellSteps.obsSpace LB) (CellSteps.obsSpace LB') Nf'}
    (F1 : ProdStepFormula μ hμ L1 L2 LB κp M1 M2 N3 act1 act2 act3 col1 col2 col3 ε1)
    (F2 : FixedStepFormula 0 LB LB' κf' N3 N4 act3 act4 col3 col4)
    (G : FixedStepFormula 0 L1 L1' κf M1 M1' act1 act1' col1 col1')
    (H : ProdStepFormula μ' hμ' L1' L2 LB' κp' M1' M2 N4 act1' act2 act4 col1' col2 col4 ε2)
    (hc : ψ.comp μ = μ'.comp (prodHom κf.φ (FaceIndex.Hom.id Y2.toFaceIndex)))
    (σ : Nf ⊕ P' ≃ P ⊕ Nf')
    (hm : Matching R ((timesRight (A2 := A2) κf T2 (CellSteps.obsSpace L2) Z Z' ψ hψ).comp κp')
      (κp.comp κf') σ)
    (s : R)
    (hε : ∀ q, ε2 q * (-1 : R) ^ (κf.degree * (q + (CellSteps.obsSpace L2).dim)) = s * ε1 q) :
    HA.tensorMap (G.comp ≫ (shiftCxZeroIso _).hom) (𝟙 _) ≫ H.comp =
      s • (F1.comp ≫ F2.comp ≫ (shiftCxZeroIso _).hom) := by
  apply HomologicalComplex.Hom.ext
  funext m
  apply ModuleCat.hom_ext
  refine DirectSum.linearMap_ext R fun ij => TensorProduct.ext' fun u v => ?_
  obtain ⟨⟨i, j⟩, hij⟩ := ij
  change (H.comp.f m).hom (HA.tensorMapAux (G.comp ≫ (shiftCxZeroIso _).hom) (𝟙 _) m
      (HA.tensorIn _ _ m i j hij (u ⊗ₜ[R] v))) =
    s • ((shiftCxZeroIso _).hom.f m).hom ((F2.comp.f m).hom ((F1.comp.f m).hom
      (HA.tensorIn _ _ m i j hij (u ⊗ₜ[R] v))))
  by_cases hi : i ≤ col1
  swap
  · have hu : u = 0 := by
      simpa using congrArg (fun f => ModuleCat.Hom.hom f u)
        ((HA.regrade_isZero_of_lt R col1 i
          (VA.fixedChains R L1 Finset.univ M1.C act1) (by omega)).eq_of_src (𝟙 _) 0)
    simp only [hu, TensorProduct.zero_tmul, map_zero, smul_zero]
  by_cases hj : j ≤ col2
  swap
  · have hv : v = 0 := by
      simpa using congrArg (fun f => ModuleCat.Hom.hom f v)
        ((HA.regrade_isZero_of_lt R col2 j
          (VA.fixedChains R L2 Finset.univ M2.C act2) (by omega)).eq_of_src (𝟙 _) 0)
    simp only [hv, TensorProduct.tmul_zero, map_zero, smul_zero]
  obtain ⟨n1, rfl⟩ : ∃ n1 : ℕ, i = col1 - (n1 : ℤ) := ⟨(col1 - i).toNat, by omega⟩
  obtain ⟨n2, rfl⟩ : ∃ n2 : ℕ, j = col2 - (n2 : ℤ) := ⟨(col2 - j).toNat, by omega⟩
  subst hij
  obtain ⟨x, rfl⟩ : ∃ x, u = (HA.regradeIso R col1
      (VA.fixedChains R L1 Finset.univ M1.C act1) n1).inv.hom x :=
    ⟨(HA.regradeIso R col1 (VA.fixedChains R L1 Finset.univ M1.C act1) n1).hom.hom u,
      ((HA.regradeIso R col1 (VA.fixedChains R L1 Finset.univ M1.C act1)
        n1).toLinearEquiv.symm_apply_apply u).symm⟩
  obtain ⟨y, rfl⟩ : ∃ y, v = (HA.regradeIso R col2
      (VA.fixedChains R L2 Finset.univ M2.C act2) n2).inv.hom y :=
    ⟨(HA.regradeIso R col2 (VA.fixedChains R L2 Finset.univ M2.C act2) n2).hom.hom v,
      ((HA.regradeIso R col2 (VA.fixedChains R L2 Finset.univ M2.C act2)
        n2).toLinearEquiv.symm_apply_apply v).symm⟩
  letI := M1.horiz.indexOrder
  letI := M1'.horiz.indexOrder
  letI := M2.horiz.indexOrder
  letI := N3.horiz.indexOrder
  letI := N4.horiz.indexOrder
  have h1deg := F1.deg_eq
  have h2deg := F2.deg_eq
  have h3deg := G.deg_eq
  have h4deg := H.deg_eq
  have hlaw : n1 + n2 + κp.degree + κf'.degree = n1 + κf.degree + n2 + κp'.degree := by omega
  set u := (HA.regradeIso R col1 (VA.fixedChains R L1 Finset.univ M1.C act1) n1).inv.hom x
    with hu
  set v := (HA.regradeIso R col2 (VA.fixedChains R L2 Finset.univ M2.C act2) n2).inv.hom y
    with hv
  set zG := (G.comp.f (col1 - (n1 : ℤ))).hom u with hzG
  have hG1 : col1 - (n1 : ℤ) - -0 = col1' - ((n1 + κf.degree : ℕ) : ℤ) := by push_cast; omega
  set x5 := (HA.regradeIso R col1' (VA.fixedChains R L1' Finset.univ M1'.C act1')
    (n1 + κf.degree)).hom.hom (HA.castX _ hG1 zG) with hx5
  have pG : readFixed L1' M1' act1' (n1 + κf.degree) x5 =
      κf.canonical (Fintype.equivFin Nf).symm n1 (readFixed L1 M1 act1 n1 x) :=
    G.pinned (Fintype.equivFin Nf).symm n1 x
  have hx5inv : (HA.regradeIso R col1' (VA.fixedChains R L1' Finset.univ M1'.C act1')
      (n1 + κf.degree)).inv.hom x5 = HA.castX _ hG1 zG :=
    (HA.regradeIso R col1' (VA.fixedChains R L1' Finset.univ M1'.C act1')
      (n1 + κf.degree)).toLinearEquiv.symm_apply_apply _
  set z1 := (F1.comp.f (col1 - (n1 : ℤ) + (col2 - (n2 : ℤ)))).hom
    (HA.tensorIn _ _ _ (col1 - (n1 : ℤ)) (col2 - (n2 : ℤ)) rfl (u ⊗ₜ[R] v)) with hz1
  have h13 : col1 - (n1 : ℤ) + (col2 - (n2 : ℤ)) = col3 - ((n1 + n2 + κp.degree : ℕ) : ℤ) := by
    push_cast; omega
  set w := (HA.regradeIso R col3 (VA.fixedChains R LB Finset.univ N3.C act3)
    (n1 + n2 + κp.degree)).hom.hom (HA.castX _ h13 z1) with hw
  have pF1 : readFixed LB N3 act3 (n1 + n2 + κp.degree) w =
      ε1 n2 • canonicalProd R μ hμ κp (Fintype.equivFin P).symm n1 n2
        (readFixed L1 M1 act1 n1 x ⊗ₜ[R] readFixed L2 M2 act2 n2 y) :=
    F1.pinned (Fintype.equivFin P).symm n1 n2 x y
  have hwinv : (HA.regradeIso R col3 (VA.fixedChains R LB Finset.univ N3.C act3)
      (n1 + n2 + κp.degree)).inv.hom w = HA.castX _ h13 z1 :=
    (HA.regradeIso R col3 (VA.fixedChains R LB Finset.univ N3.C act3)
      (n1 + n2 + κp.degree)).toLinearEquiv.symm_apply_apply _
  set t := n1 + n2 + κp.degree + κf'.degree with ht
  have hm4 : col1 - (n1 : ℤ) + (col2 - (n2 : ℤ)) = col4 - (t : ℤ) := by push_cast [ht]; omega
  -- the second face step, read on the common total degree
  set y2 := (F2.comp.f (col1 - (n1 : ℤ) + (col2 - (n2 : ℤ)))).hom z1 with hy2
  have hF2 : col3 - ((n1 + n2 + κp.degree : ℕ) : ℤ) - -0 = col4 - (t : ℤ) := by
    push_cast [ht]; omega
  have pF2 : readFixed LB' N4 act4 t
      ((HA.regradeIso R col4 (VA.fixedChains R LB' Finset.univ N4.C act4) t).hom.hom
        (HA.castX _ hF2 ((F2.comp.f (col3 - ((n1 + n2 + κp.degree : ℕ) : ℤ))).hom
          ((HA.regradeIso R col3 (VA.fixedChains R LB Finset.univ N3.C act3)
            (n1 + n2 + κp.degree)).inv.hom w)))) =
      κf'.canonical (Fintype.equivFin Nf').symm (n1 + n2 + κp.degree)
        (readFixed LB N3 act3 (n1 + n2 + κp.degree) w) :=
    F2.pinned (Fintype.equivFin Nf').symm (n1 + n2 + κp.degree) w
  rw [hwinv, ← castX_f F2.comp h13 z1, castX_shiftCx, castX_castX] at pF2
  -- the product step after the first face step
  set z3 := (H.comp.f (col1' - ((n1 + κf.degree : ℕ) : ℤ) + (col2 - (n2 : ℤ)))).hom
    (HA.tensorIn _ _ _ (col1' - ((n1 + κf.degree : ℕ) : ℤ)) (col2 - (n2 : ℤ)) rfl
      ((HA.regradeIso R col1' (VA.fixedChains R L1' Finset.univ M1'.C act1')
        (n1 + κf.degree)).inv.hom x5 ⊗ₜ[R] v)) with hz3
  have h24 : col1' - ((n1 + κf.degree : ℕ) : ℤ) + (col2 - (n2 : ℤ)) =
      col4 - ((n1 + κf.degree + n2 + κp'.degree : ℕ) : ℤ) := by push_cast; omega
  have pH : readFixed LB' N4 act4 (n1 + κf.degree + n2 + κp'.degree)
      ((HA.regradeIso R col4 (VA.fixedChains R LB' Finset.univ N4.C act4)
        (n1 + κf.degree + n2 + κp'.degree)).hom.hom (HA.castX _ h24 z3)) =
      ε2 n2 • canonicalProd R μ' hμ' κp' (Fintype.equivFin P').symm (n1 + κf.degree) n2
        (readFixed L1' M1' act1' (n1 + κf.degree) x5 ⊗ₜ[R] readFixed L2 M2 act2 n2 y) :=
    H.pinned (Fintype.equivFin P').symm (n1 + κf.degree) n2 x5 y
  have hmm : col1' - ((n1 + κf.degree : ℕ) : ℤ) + (col2 - (n2 : ℤ)) =
      col1 - (n1 : ℤ) + (col2 - (n2 : ℤ)) := by push_cast; omega
  have hLHS : (H.comp.f (col1 - (n1 : ℤ) + (col2 - (n2 : ℤ)))).hom
      (HA.tensorMapAux (G.comp ≫ (shiftCxZeroIso _).hom)
        (𝟙 ((HA.regradeFunctor R col2).obj (VA.fixedChains R L2 Finset.univ M2.C act2)))
        (col1 - (n1 : ℤ) + (col2 - (n2 : ℤ)))
        (HA.tensorIn _ _ _ (col1 - (n1 : ℤ)) (col2 - (n2 : ℤ)) rfl (u ⊗ₜ[R] v))) =
      HA.castX _ hmm z3 := by
    rw [HA.tensorMapAux_in]
    have e1 : ((G.comp ≫ (shiftCxZeroIso _).hom).f (col1 - (n1 : ℤ))).hom u =
        HA.castX ((HA.regradeFunctor R col1').obj
          (VA.fixedChains R L1' Finset.univ M1'.C act1'))
          (show col1 - (n1 : ℤ) - 0 = col1 - (n1 : ℤ) by omega) zG := rfl
    rw [e1]
    have hp : col1' - ((n1 + κf.degree : ℕ) : ℤ) = col1 - (n1 : ℤ) := by push_cast; omega
    have e2 : HA.castX ((HA.regradeFunctor R col1').obj
          (VA.fixedChains R L1' Finset.univ M1'.C act1'))
          (show col1 - (n1 : ℤ) - 0 = col1 - (n1 : ℤ) by omega) zG =
        HA.castX _ hp ((HA.regradeIso R col1'
          (VA.fixedChains R L1' Finset.univ M1'.C act1')
          (n1 + κf.degree)).inv.hom x5) := by
      rw [hx5inv]
      exact (castX_castX (R := R) ((HA.regradeFunctor R col1').obj
        (VA.fixedChains R L1' Finset.univ M1'.C act1')) hG1 hp zG).symm
    rw [e2]
    exact map_in_cast H.comp hmm hp rfl rfl rfl _ v
  rw [hLHS]
  have hRHS : ((shiftCxZeroIso _).hom.f (col1 - (n1 : ℤ) + (col2 - (n2 : ℤ)))).hom y2 =
      HA.castX ((HA.regradeFunctor R col4).obj
        (VA.fixedChains R LB' Finset.univ N4.C act4))
        (show col1 - (n1 : ℤ) + (col2 - (n2 : ℤ)) - 0 = col1 - (n1 : ℤ) + (col2 - (n2 : ℤ))
          by omega) y2 := rfl
  rw [hRHS]
  -- compare both sides through `readFixed` in degree `t`
  apply castX_injective ((HA.regradeFunctor R col4).obj
    (VA.fixedChains R LB' Finset.univ N4.C act4)) hm4
  apply (HA.regradeIso R col4 (VA.fixedChains R LB' Finset.univ N4.C act4)
    t).toLinearEquiv.injective
  apply readFixed_injective LB' N4 act4 t
  show readFixed LB' N4 act4 t ((HA.regradeIso R col4 _ t).hom.hom
      (HA.castX _ hm4 (HA.castX _ hmm z3))) =
    readFixed LB' N4 act4 t ((HA.regradeIso R col4 _ t).hom.hom
      (HA.castX _ hm4 (s • HA.castX ((HA.regradeFunctor R col4).obj
        (VA.fixedChains R LB' Finset.univ N4.C act4))
        (show col1 - (n1 : ℤ) + (col2 - (n2 : ℤ)) - 0 = col1 - (n1 : ℤ) + (col2 - (n2 : ℤ))
          by omega) y2)))
  have hdeg : n1 + κf.degree + n2 + κp'.degree = t := by omega
  rw [castX_castX, map_smul, map_smul, map_smul, castX_castX,
    ← readFixed_pairCast hdeg h24 (hmm.trans hm4), pH, pG]
  have law := LinearMap.congr_fun (faceProdLeftLaw R T2 (CellSteps.obsSpace L2) κf μ hμ μ' hμ'
    ψ hψ κp κp' κf' σ hc hm (Fintype.equivFin Nf).symm (Fintype.equivFin P').symm
    (Fintype.equivFin P).symm (Fintype.equivFin Nf').symm n1 n2 hlaw)
    (readFixed L1 M1 act1 n1 x ⊗ₜ[R] readFixed L2 M2 act2 n2 y)
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearMap.smul_apply, LinearEquiv.coe_coe] at law
  rw [law, map_smul, map_smul]
  refine Eq.trans ?_ (congrArg (fun z => s • z) pF2.symm)
  rw [pF1, map_smul, smul_smul]
  beta_reduce
  rw [smul_smul, hε]
  congr 1
  exact (pairCast_pair hlaw hdeg rfl _).trans (pairCast_self rfl _)

/-- A face step on the second factor commutes with the product step up to the sign `s`. -/
theorem prodR_chain
    {μ' : (Y1.toFaceIndex.prod Y2'.toFaceIndex).Hom Z'.toFaceIndex} {hμ' : μ'.Valid}
    {ψ : Z.toFaceIndex.Hom Z'.toFaceIndex} (hψ : ψ.Valid)
    {κf : StepData R Y2 Y2' A2 A2' X2 X2' T2 T2' (CellSteps.obsSpace L2)
      (CellSteps.obsSpace L2') Nf}
    {κp : StepData R Z Z (A1 ⊕ₗ A2) B (X1 × X2) V (prodSub T1 T2) U
      ((CellSteps.obsSpace L1).prod (CellSteps.obsSpace L2)) (CellSteps.obsSpace LB) P}
    {κp' : StepData R Z' Z' (A1 ⊕ₗ A2') B' (X1 × X2') V' (prodSub T1 T2') U'
      ((CellSteps.obsSpace L1).prod (CellSteps.obsSpace L2')) (CellSteps.obsSpace LB') P'}
    {κf' : StepData R Z Z' B B' V V' U U' (CellSteps.obsSpace LB) (CellSteps.obsSpace LB') Nf'}
    (F1 : ProdStepFormula μ hμ L1 L2 LB κp M1 M2 N3 act1 act2 act3 col1 col2 col3 ε1)
    (F2 : FixedStepFormula 0 LB LB' κf' N3 N4 act3 act4 col3 col4)
    (G : FixedStepFormula 0 L2 L2' κf M2 M2' act2 act2' col2 col2')
    (H : ProdStepFormula μ' hμ' L1 L2' LB' κp' M1 M2' N4 act1 act2' act4 col1 col2' col4 ε2)
    (hc : ψ.comp μ = μ'.comp (prodHom (FaceIndex.Hom.id Y1.toFaceIndex) κf.φ))
    (σ : Nf ⊕ P' ≃ P ⊕ Nf')
    (hm : Matching R ((timesLeft (A1 := A1) κf T1 (CellSteps.obsSpace L1) Z Z' ψ hψ).comp κp')
      (κp.comp κf') σ)
    (s : R)
    (hε : ∀ q, ε2 (q + κf.degree) = s * ε1 q) :
    HA.tensorMap (𝟙 _) (G.comp ≫ (shiftCxZeroIso _).hom) ≫ H.comp =
      s • (F1.comp ≫ F2.comp ≫ (shiftCxZeroIso _).hom) := by
  apply HomologicalComplex.Hom.ext
  funext m
  apply ModuleCat.hom_ext
  refine DirectSum.linearMap_ext R fun ij => TensorProduct.ext' fun u v => ?_
  obtain ⟨⟨i, j⟩, hij⟩ := ij
  change (H.comp.f m).hom (HA.tensorMapAux (𝟙 _) (G.comp ≫ (shiftCxZeroIso _).hom) m
      (HA.tensorIn _ _ m i j hij (u ⊗ₜ[R] v))) =
    s • ((shiftCxZeroIso _).hom.f m).hom ((F2.comp.f m).hom ((F1.comp.f m).hom
      (HA.tensorIn _ _ m i j hij (u ⊗ₜ[R] v))))
  by_cases hi : i ≤ col1
  swap
  · have hu : u = 0 := by
      simpa using congrArg (fun f => ModuleCat.Hom.hom f u)
        ((HA.regrade_isZero_of_lt R col1 i
          (VA.fixedChains R L1 Finset.univ M1.C act1) (by omega)).eq_of_src (𝟙 _) 0)
    simp only [hu, TensorProduct.zero_tmul, map_zero, smul_zero]
  by_cases hj : j ≤ col2
  swap
  · have hv : v = 0 := by
      simpa using congrArg (fun f => ModuleCat.Hom.hom f v)
        ((HA.regrade_isZero_of_lt R col2 j
          (VA.fixedChains R L2 Finset.univ M2.C act2) (by omega)).eq_of_src (𝟙 _) 0)
    simp only [hv, TensorProduct.tmul_zero, map_zero, smul_zero]
  obtain ⟨n1, rfl⟩ : ∃ n1 : ℕ, i = col1 - (n1 : ℤ) := ⟨(col1 - i).toNat, by omega⟩
  obtain ⟨n2, rfl⟩ : ∃ n2 : ℕ, j = col2 - (n2 : ℤ) := ⟨(col2 - j).toNat, by omega⟩
  subst hij
  obtain ⟨x, rfl⟩ : ∃ x, u = (HA.regradeIso R col1
      (VA.fixedChains R L1 Finset.univ M1.C act1) n1).inv.hom x :=
    ⟨(HA.regradeIso R col1 (VA.fixedChains R L1 Finset.univ M1.C act1) n1).hom.hom u,
      ((HA.regradeIso R col1 (VA.fixedChains R L1 Finset.univ M1.C act1)
        n1).toLinearEquiv.symm_apply_apply u).symm⟩
  obtain ⟨y, rfl⟩ : ∃ y, v = (HA.regradeIso R col2
      (VA.fixedChains R L2 Finset.univ M2.C act2) n2).inv.hom y :=
    ⟨(HA.regradeIso R col2 (VA.fixedChains R L2 Finset.univ M2.C act2) n2).hom.hom v,
      ((HA.regradeIso R col2 (VA.fixedChains R L2 Finset.univ M2.C act2)
        n2).toLinearEquiv.symm_apply_apply v).symm⟩
  letI := M1.horiz.indexOrder
  letI := M2.horiz.indexOrder
  letI := M2'.horiz.indexOrder
  letI := N3.horiz.indexOrder
  letI := N4.horiz.indexOrder
  have h1deg := F1.deg_eq
  have h2deg := F2.deg_eq
  have h3deg := G.deg_eq
  have h4deg := H.deg_eq
  have hlaw : n1 + n2 + κp.degree + κf'.degree = n1 + (n2 + κf.degree) + κp'.degree := by omega
  set u := (HA.regradeIso R col1 (VA.fixedChains R L1 Finset.univ M1.C act1) n1).inv.hom x
    with hu
  set v := (HA.regradeIso R col2 (VA.fixedChains R L2 Finset.univ M2.C act2) n2).inv.hom y
    with hv
  set zG := (G.comp.f (col2 - (n2 : ℤ))).hom v with hzG
  have hG1 : col2 - (n2 : ℤ) - -0 = col2' - ((n2 + κf.degree : ℕ) : ℤ) := by push_cast; omega
  set y5 := (HA.regradeIso R col2' (VA.fixedChains R L2' Finset.univ M2'.C act2')
    (n2 + κf.degree)).hom.hom (HA.castX _ hG1 zG) with hy5
  have pG : readFixed L2' M2' act2' (n2 + κf.degree) y5 =
      κf.canonical (Fintype.equivFin Nf).symm n2 (readFixed L2 M2 act2 n2 y) :=
    G.pinned (Fintype.equivFin Nf).symm n2 y
  have hy5inv : (HA.regradeIso R col2' (VA.fixedChains R L2' Finset.univ M2'.C act2')
      (n2 + κf.degree)).inv.hom y5 = HA.castX _ hG1 zG :=
    (HA.regradeIso R col2' (VA.fixedChains R L2' Finset.univ M2'.C act2')
      (n2 + κf.degree)).toLinearEquiv.symm_apply_apply _
  set z1 := (F1.comp.f (col1 - (n1 : ℤ) + (col2 - (n2 : ℤ)))).hom
    (HA.tensorIn _ _ _ (col1 - (n1 : ℤ)) (col2 - (n2 : ℤ)) rfl (u ⊗ₜ[R] v)) with hz1
  have h13 : col1 - (n1 : ℤ) + (col2 - (n2 : ℤ)) = col3 - ((n1 + n2 + κp.degree : ℕ) : ℤ) := by
    push_cast; omega
  set w := (HA.regradeIso R col3 (VA.fixedChains R LB Finset.univ N3.C act3)
    (n1 + n2 + κp.degree)).hom.hom (HA.castX _ h13 z1) with hw
  have pF1 : readFixed LB N3 act3 (n1 + n2 + κp.degree) w =
      ε1 n2 • canonicalProd R μ hμ κp (Fintype.equivFin P).symm n1 n2
        (readFixed L1 M1 act1 n1 x ⊗ₜ[R] readFixed L2 M2 act2 n2 y) :=
    F1.pinned (Fintype.equivFin P).symm n1 n2 x y
  have hwinv : (HA.regradeIso R col3 (VA.fixedChains R LB Finset.univ N3.C act3)
      (n1 + n2 + κp.degree)).inv.hom w = HA.castX _ h13 z1 :=
    (HA.regradeIso R col3 (VA.fixedChains R LB Finset.univ N3.C act3)
      (n1 + n2 + κp.degree)).toLinearEquiv.symm_apply_apply _
  set t := n1 + n2 + κp.degree + κf'.degree with ht
  have hm4 : col1 - (n1 : ℤ) + (col2 - (n2 : ℤ)) = col4 - (t : ℤ) := by push_cast [ht]; omega
  set y2 := (F2.comp.f (col1 - (n1 : ℤ) + (col2 - (n2 : ℤ)))).hom z1 with hy2
  have hF2 : col3 - ((n1 + n2 + κp.degree : ℕ) : ℤ) - -0 = col4 - (t : ℤ) := by
    push_cast [ht]; omega
  have pF2 : readFixed LB' N4 act4 t
      ((HA.regradeIso R col4 (VA.fixedChains R LB' Finset.univ N4.C act4) t).hom.hom
        (HA.castX _ hF2 ((F2.comp.f (col3 - ((n1 + n2 + κp.degree : ℕ) : ℤ))).hom
          ((HA.regradeIso R col3 (VA.fixedChains R LB Finset.univ N3.C act3)
            (n1 + n2 + κp.degree)).inv.hom w)))) =
      κf'.canonical (Fintype.equivFin Nf').symm (n1 + n2 + κp.degree)
        (readFixed LB N3 act3 (n1 + n2 + κp.degree) w) :=
    F2.pinned (Fintype.equivFin Nf').symm (n1 + n2 + κp.degree) w
  rw [hwinv, ← castX_f F2.comp h13 z1, castX_shiftCx, castX_castX] at pF2
  set z3 := (H.comp.f (col1 - (n1 : ℤ) + (col2' - ((n2 + κf.degree : ℕ) : ℤ)))).hom
    (HA.tensorIn _ _ _ (col1 - (n1 : ℤ)) (col2' - ((n2 + κf.degree : ℕ) : ℤ)) rfl
      (u ⊗ₜ[R] (HA.regradeIso R col2' (VA.fixedChains R L2' Finset.univ M2'.C act2')
        (n2 + κf.degree)).inv.hom y5)) with hz3
  have h24 : col1 - (n1 : ℤ) + (col2' - ((n2 + κf.degree : ℕ) : ℤ)) =
      col4 - ((n1 + (n2 + κf.degree) + κp'.degree : ℕ) : ℤ) := by push_cast; omega
  have pH : readFixed LB' N4 act4 (n1 + (n2 + κf.degree) + κp'.degree)
      ((HA.regradeIso R col4 (VA.fixedChains R LB' Finset.univ N4.C act4)
        (n1 + (n2 + κf.degree) + κp'.degree)).hom.hom (HA.castX _ h24 z3)) =
      ε2 (n2 + κf.degree) • canonicalProd R μ' hμ' κp' (Fintype.equivFin P').symm n1
        (n2 + κf.degree)
        (readFixed L1 M1 act1 n1 x ⊗ₜ[R] readFixed L2' M2' act2' (n2 + κf.degree) y5) :=
    H.pinned (Fintype.equivFin P').symm n1 (n2 + κf.degree) x y5
  have hmm : col1 - (n1 : ℤ) + (col2' - ((n2 + κf.degree : ℕ) : ℤ)) =
      col1 - (n1 : ℤ) + (col2 - (n2 : ℤ)) := by push_cast; omega
  have hLHS : (H.comp.f (col1 - (n1 : ℤ) + (col2 - (n2 : ℤ)))).hom
      (HA.tensorMapAux
        (𝟙 ((HA.regradeFunctor R col1).obj (VA.fixedChains R L1 Finset.univ M1.C act1)))
        (G.comp ≫ (shiftCxZeroIso _).hom)
        (col1 - (n1 : ℤ) + (col2 - (n2 : ℤ)))
        (HA.tensorIn _ _ _ (col1 - (n1 : ℤ)) (col2 - (n2 : ℤ)) rfl (u ⊗ₜ[R] v))) =
      HA.castX _ hmm z3 := by
    rw [HA.tensorMapAux_in]
    have e1 : ((G.comp ≫ (shiftCxZeroIso _).hom).f (col2 - (n2 : ℤ))).hom v =
        HA.castX ((HA.regradeFunctor R col2').obj
          (VA.fixedChains R L2' Finset.univ M2'.C act2'))
          (show col2 - (n2 : ℤ) - 0 = col2 - (n2 : ℤ) by omega) zG := rfl
    rw [e1]
    have hp : col2' - ((n2 + κf.degree : ℕ) : ℤ) = col2 - (n2 : ℤ) := by push_cast; omega
    have e2 : HA.castX ((HA.regradeFunctor R col2').obj
          (VA.fixedChains R L2' Finset.univ M2'.C act2'))
          (show col2 - (n2 : ℤ) - 0 = col2 - (n2 : ℤ) by omega) zG =
        HA.castX _ hp ((HA.regradeIso R col2'
          (VA.fixedChains R L2' Finset.univ M2'.C act2')
          (n2 + κf.degree)).inv.hom y5) := by
      rw [hy5inv]
      exact (castX_castX (R := R) ((HA.regradeFunctor R col2').obj
        (VA.fixedChains R L2' Finset.univ M2'.C act2')) hG1 hp zG).symm
    rw [e2]
    exact map_in_cast H.comp hmm rfl hp rfl rfl u _
  rw [hLHS]
  have hRHS : ((shiftCxZeroIso _).hom.f (col1 - (n1 : ℤ) + (col2 - (n2 : ℤ)))).hom y2 =
      HA.castX ((HA.regradeFunctor R col4).obj
        (VA.fixedChains R LB' Finset.univ N4.C act4))
        (show col1 - (n1 : ℤ) + (col2 - (n2 : ℤ)) - 0 = col1 - (n1 : ℤ) + (col2 - (n2 : ℤ))
          by omega) y2 := rfl
  rw [hRHS]
  apply castX_injective ((HA.regradeFunctor R col4).obj
    (VA.fixedChains R LB' Finset.univ N4.C act4)) hm4
  apply (HA.regradeIso R col4 (VA.fixedChains R LB' Finset.univ N4.C act4)
    t).toLinearEquiv.injective
  apply readFixed_injective LB' N4 act4 t
  show readFixed LB' N4 act4 t ((HA.regradeIso R col4 _ t).hom.hom
      (HA.castX _ hm4 (HA.castX _ hmm z3))) =
    readFixed LB' N4 act4 t ((HA.regradeIso R col4 _ t).hom.hom
      (HA.castX _ hm4 (s • HA.castX ((HA.regradeFunctor R col4).obj
        (VA.fixedChains R LB' Finset.univ N4.C act4))
        (show col1 - (n1 : ℤ) + (col2 - (n2 : ℤ)) - 0 = col1 - (n1 : ℤ) + (col2 - (n2 : ℤ))
          by omega) y2)))
  have hdeg : n1 + (n2 + κf.degree) + κp'.degree = t := by omega
  rw [castX_castX, map_smul, map_smul, map_smul, castX_castX,
    ← readFixed_pairCast hdeg h24 (hmm.trans hm4), pH, pG]
  have law := LinearMap.congr_fun (faceProdRightLaw R T1 (CellSteps.obsSpace L1) κf μ hμ μ' hμ'
    ψ hψ κp κp' κf' σ hc hm (Fintype.equivFin Nf).symm (Fintype.equivFin P').symm
    (Fintype.equivFin P).symm (Fintype.equivFin Nf').symm n1 n2 hlaw)
    (readFixed L1 M1 act1 n1 x ⊗ₜ[R] readFixed L2 M2 act2 n2 y)
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_coe] at law
  rw [law, map_smul]
  refine Eq.trans ?_ (congrArg (fun z => s • z) pF2.symm)
  rw [pF1, map_smul]
  beta_reduce
  rw [smul_smul, hε]
  congr 1
  exact (pairCast_pair hlaw hdeg rfl _).trans (pairCast_self rfl _)

end Prod

end ImplicitAtlas.Impl.Full.EQ.MFCellRel
end
