import ImplicitAtlas.Impl.Full.HF.MFNovikovCalculation.Fixed
import ImplicitAtlas.Impl.Full.HF.MFNovikovCalculation.Orbit
import ImplicitAtlas.Impl.Full.HF.MFNovikovCalculation.Morse

/-!
# Semilinear Novikov coordinates for ordinary and fixed-branch MF modules

Constructs:
1. `hf08OrbitCoordinates_of_model`: `HF08OrbitCoordinates` from an `HF08MFModel` with actual
   Novikov carriers (`IsMFNovikovCarrier`), generator bijection, and recapping compatibility.
2. `hf08MorseVertexCoordinates_of_fixed`: `HF08MorseVertexCoordinates` on a fixed-branch vertex
   from `IsMFNovikovCarrier`, `IsMFResolutionDiagram`, regular 0-cell matrix formula, and
   rigid Morse trajectory identification.
-/

noncomputable section
open scoped Classical Manifold Topology ContDiff TensorProduct
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.ConnectedCalculation

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.HF ImplicitAtlas.Full.MC.Comparison

section GenericCoords

variable {H K : Type} [CommGroup H] [CommGroup K] (eHK : H ≃* K)
  (ΓK : GradedActionGroup K)
  {P I : Type} [Fintype I]
  (grP : P → ℤ) (aP : P → ℝ)
  (act : H → P → P)
  (act_one : ∀ p, act 1 p = p)
  (act_mul : ∀ g h p, act (g * h) p = act g (act h p))
  (lab : P ≃ I × K)

private def genericMulAction : MulAction H P where
  smul := act
  one_smul := act_one
  mul_smul := act_mul

omit [Fintype I] in
private lemma lab_symm_smul (hact : ∀ h p, lab (act h p) = ((lab p).1, eHK h * (lab p).2))
    (h : H) (i : I) (k : K) :
    act h (lab.symm (i, k)) = lab.symm (i, eHK h * k) := by
  apply lab.injective
  rw [hact, lab.apply_symm_apply, lab.apply_symm_apply]

omit [Fintype I] in
private lemma novikovSlice_mem
    (hgr : ∀ p, grP p = grP (lab.symm ((lab p).1, 1)) + ΓK.gr (lab p).2)
    (ha : ∀ p, aP p = aP (lab.symm ((lab p).1, 1)) + ΓK.a (lab p).2)
    (x : novikovSubmodule ℚ grP aP) (i : I) :
    (fun k : K => x.val (lab.symm (i, k))) ∈ novikovSeries (R := ℚ) ΓK.gr ΓK.a := by
  set base := lab.symm (i, (1 : K))
  have hgr' : ∀ k : K, grP (lab.symm (i, k)) = grP base + ΓK.gr k := fun k => by
    have h := hgr (lab.symm (i, k))
    simpa only [lab.apply_symm_apply, base] using h
  have ha' : ∀ k : K, aP (lab.symm (i, k)) = aP base + ΓK.a k := fun k => by
    have h := ha (lab.symm (i, k))
    simpa only [lab.apply_symm_apply, base] using h
  refine ⟨?_, ?_⟩
  · refine (x.property.1.image (fun d => d - grP base)).subset ?_
    rintro d ⟨k, hk, rfl⟩
    refine ⟨grP (lab.symm (i, k)), ⟨lab.symm (i, k), hk, rfl⟩, ?_⟩
    rw [hgr' k]
    dsimp only
    omega
  · intro M
    have hfin := x.property.2 (aP base + M)
    have hinj : Function.Injective (fun k : K => lab.symm (i, k)) := fun k₁ k₂ h =>
      congrArg Prod.snd (lab.symm.injective h)
    refine (hfin.preimage hinj.injOn).subset ?_
    intro k hk
    refine ⟨hk.1, ?_⟩
    rw [ha' k]
    linarith [hk.2]

private lemma novikovAssemble_mem
    (hgr : ∀ p, grP p = grP (lab.symm ((lab p).1, 1)) + ΓK.gr (lab p).2)
    (ha : ∀ p, aP p = aP (lab.symm ((lab p).1, 1)) + ΓK.a (lab p).2)
    (y : I → NovikovRing ℚ ΓK) :
    (fun p : P => (y (lab p).1).val (lab p).2) ∈ novikovSeries (R := ℚ) grP aP := by
  refine ⟨?_, ?_⟩
  · have hU : (⋃ i : I, (fun d => grP (lab.symm (i, 1)) + d) ''
        (ΓK.gr '' Function.support (y i).val)).Finite :=
      Set.finite_iUnion fun i => (y i).property.1.image _
    refine hU.subset ?_
    rintro d ⟨p, hp, rfl⟩
    refine Set.mem_iUnion.mpr ⟨(lab p).1, ΓK.gr (lab p).2, ⟨(lab p).2, hp, rfl⟩, ?_⟩
    exact (hgr p).symm
  · intro M
    have hU : (⋃ i : I, (fun k : K => lab.symm (i, k)) ''
        {k : K | (y i).val k ≠ 0 ∧ ΓK.a k < M - aP (lab.symm (i, 1))}).Finite :=
      Set.finite_iUnion fun i => ((y i).property.2 (M - aP (lab.symm (i, 1)))).image _
    refine hU.subset ?_
    rintro p ⟨hp, haM⟩
    refine Set.mem_iUnion.mpr ⟨(lab p).1, (lab p).2, ⟨hp, ?_⟩, lab.symm_apply_apply p⟩
    have := ha p
    linarith

/-- Generic semilinear equivalence between a graded module carrying `IsMFNovikovCarrier`-style
data and `I → NovikovRing ℚ ΓK`, semilinear over `(hfPullNovikov eHK ΓK).symm`. -/
def genericNovikovCoordEquiv
    (hgr : ∀ p, grP p = grP (lab.symm ((lab p).1, 1)) + ΓK.gr (lab p).2)
    (ha : ∀ p, aP p = aP (lab.symm ((lab p).1, 1)) + ΓK.a (lab p).2)
    (hact : ∀ h p, lab (act h p) = ((lab p).1, eHK h * (lab p).2))
    {G : GradedRingStr (NovikovRing ℚ (hfPullGrading eHK ΓK))}
    (M : GradedModule.{0, 0} (NovikovRing ℚ (hfPullGrading eHK ΓK)) G)
    (eM : M.carrier ≃ novikovSubmodule ℚ grP aP)
    (hadd : ∀ x y, eM (x + y) = eM x + eM y)
    (hsmul : ∀ (c : NovikovRing ℚ (hfPullGrading eHK ΓK)) (x : M.carrier),
      letI : MulAction H P := genericMulAction act act_one act_mul
      (eM (c • x)).val = novikovAct c.val (eM x).val) :
    letI : RingHomInvPair (hfPullNovikov eHK ΓK).symm.toRingHom (hfPullNovikov eHK ΓK).toRingHom :=
      RingHomInvPair.of_ringEquiv (hfPullNovikov eHK ΓK).symm
    letI : RingHomInvPair (hfPullNovikov eHK ΓK).toRingHom (hfPullNovikov eHK ΓK).symm.toRingHom :=
      RingHomInvPair.of_ringEquiv (hfPullNovikov eHK ΓK)
    M.carrier ≃ₛₗ[(hfPullNovikov eHK ΓK).symm.toRingHom] (I → NovikovRing ℚ ΓK) := by
  letI : RingHomInvPair (hfPullNovikov eHK ΓK).symm.toRingHom (hfPullNovikov eHK ΓK).toRingHom :=
    RingHomInvPair.of_ringEquiv (hfPullNovikov eHK ΓK).symm
  letI : RingHomInvPair (hfPullNovikov eHK ΓK).toRingHom (hfPullNovikov eHK ΓK).symm.toRingHom :=
    RingHomInvPair.of_ringEquiv (hfPullNovikov eHK ΓK)
  letI : MulAction H P := genericMulAction act act_one act_mul
  refine
    { toFun := fun x i => ⟨fun k => (eM x).val (lab.symm (i, k)),
        novikovSlice_mem ΓK grP aP lab hgr ha (eM x) i⟩
      invFun := fun y => eM.symm ⟨fun p => (y (lab p).1).val (lab p).2,
        novikovAssemble_mem ΓK grP aP lab hgr ha y⟩
      left_inv := fun x => by
        apply eM.injective
        rw [eM.apply_symm_apply]
        apply Subtype.ext
        funext p
        simp only [lab.symm_apply_apply]
      right_inv := fun y => by
        funext i
        apply Subtype.ext
        funext k
        simp only [eM.apply_symm_apply, lab.apply_symm_apply]
      map_add' := fun x y => by
        funext i
        apply Subtype.ext
        funext k
        change (eM (x + y)).val (lab.symm (i, k)) =
          (eM x).val (lab.symm (i, k)) + (eM y).val (lab.symm (i, k))
        rw [hadd]
        rfl
      map_smul' := fun c x => by
        funext i
        apply Subtype.ext
        funext k
        change (eM (c • x)).val (lab.symm (i, k)) =
          ∑ᶠ k' : K, ((hfPullNovikov eHK ΓK).symm c).val k' *
            (eM x).val (lab.symm (i, k'⁻¹ * k))
        rw [hsmul c x]
        change (∑ᶠ h : H, c.val h * (eM x).val (act h⁻¹ (lab.symm (i, k)))) = _
        rw [← finsum_comp_equiv eHK.toEquiv
          (f := fun k' : K => ((hfPullNovikov eHK ΓK).symm c).val k' *
            (eM x).val (lab.symm (i, k'⁻¹ * k)))]
        refine finsum_congr fun h => ?_
        have hc : ((hfPullNovikov eHK ΓK).symm c).val (eHK h) = c.val h := by
          change c.val (eHK.symm (eHK h)) = c.val h
          rw [eHK.symm_apply_apply]
        simp only [Function.comp_apply, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
          hc, lab_symm_smul eHK act lab hact, map_inv] }

end GenericCoords

section OrbitCoords

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
  (x : X) (B : Ordinary.Parameter M) {D : B.Diagram}
  {A : EquivariantCornerAtlas D} {o : CornerAtlas.EquivariantCoherentOrientation D A}
  (c : sphereGroup B.disk x →+ ℤ) (a : sphereGroup B.disk x →+ ℝ)
  (capIso : capChangeGroup X ≃+ sphereGroup B.disk x)
  (V : HF08MFModel (hfCapGrading B.disk x c a capIso) (hfCapGraded B.disk x c a capIso) D A o)
  (gen : ∀ z, B.P.gen z ≃ P_H B.disk (B.H z) x)

/-- Constructs `HF08OrbitCoordinates` algebraically from an `HF08MFModel`, generator bijection,
recapping compatibility, and `CappedGeometry` inputs. -/
def hf08OrbitCoordinates_of_model
    (hcover : CoverStatement M) (hflow : FlowStatement M) (hrecap : RecappingStatement M)
    (hc : ChernPeriod B.disk M c) (ha : AreaPeriod B.disk M a)
    (hgen_actual : ∀ z p,
      conleyZehnder B.disk (B.F z) (gen z p) (B.P.grade z p) ∧
      actionValue B.disk (gen z p) (B.P.action z p))
    (hrecaps : ∀ g z p, Recaps B.disk (capIso g.toAdd) (gen z p).val (gen z (D.gen.act z g p)).val) :
    HF08OrbitCoordinates x B c a capIso V gen := by
  letI : RingHomInvPair (hfCapRingIso B.disk x c a capIso).symm.toRingHom
      (hfCapRingIso B.disk x c a capIso).toRingHom :=
    RingHomInvPair.of_ringEquiv (hfCapRingIso B.disk x c a capIso).symm
  letI : RingHomInvPair (hfCapRingIso B.disk x c a capIso).toRingHom
      (hfCapRingIso B.disk x c a capIso).symm.toRingHom :=
    RingHomInvPair.of_ringEquiv (hfCapRingIso B.disk x c a capIso)
  let eMul := hfCapIsoMul B.disk x capIso
  let ΓK := HF08SphereGrading B.disk x c a
  let localCappedEquiv : ∀ z, P_H B.disk (B.H z) x ≃ Periodic (B.H z) x × sphereGroup B.disk x :=
    fun z =>
      let T := ((hcover B.disk x).2.2).choose
      let hspec := ((hcover B.disk x).2.2).choose_spec
      { toFun := fun q => (hfOrbit B.disk x (B.H z) q, hfShift B.disk x (B.H z) hcover q)
        invFun := fun y => ⟨T y.2 (hfLift B.disk x (B.H z) y.1).val,
          (hspec.2.2.2.2.2.2 (B.H z) y.2 _).mpr y.1.property⟩
        left_inv := fun q => by
          apply Subtype.ext
          exact (hspec.1 _ _ _).mpr (hfShift_recaps B.disk x (B.H z) hcover q)
        right_inv := fun y => by
          have hrec : Recaps B.disk y.2 (hfLift B.disk x (B.H z) y.1).val
              (T y.2 (hfLift B.disk x (B.H z) y.1).val) := (hspec.1 _ _ _).mp rfl
          have horb : hfOrbit B.disk x (B.H z) ⟨T y.2 (hfLift B.disk x (B.H z) y.1).val,
              (hspec.2.2.2.2.2.2 (B.H z) y.2 _).mpr y.1.property⟩ = y.1 := by
            apply Subtype.ext
            obtain ⟨l, u, v', hp, hq, _⟩ := hrec
            exact (congrArg CappedLoop.base hq).trans (congrArg CappedLoop.base hp).symm
          apply Prod.ext
          · exact horb
          · apply (hfUniqueShift B.disk x (B.H z) _ hcover).unique
              (hfShift_recaps B.disk x (B.H z) hcover _)
            rw [horb]
            exact hrec }
  let labOf : ∀ z, B.P.gen z ≃ Periodic (B.H z) x × Multiplicative (sphereGroup B.disk x) :=
    fun z => ((gen z).trans (localCappedEquiv z)).trans
      (Equiv.prodCongr (Equiv.refl _) Multiplicative.ofAdd)
  have hlab_apply : ∀ z p,
      labOf z p = (hfOrbit B.disk x (B.H z) (gen z p),
        Multiplicative.ofAdd (hfShift B.disk x (B.H z) hcover (gen z p))) :=
    fun _ _ => rfl
  let coordOf : ∀ v : (EQ.mfResolutionSemiBase V.F).cell 0,
      (V.Ht.obj v).carrier ≃ₛₗ[(hfCapRingIso B.disk x c a capIso).symm.toRingHom]
        HF08GeneratorModule B.disk x c a (B.H (v.toSemiMap.app 0 (topStdSimplex 0))) := by
    intro v
    set z := v.toSemiMap.app 0 (topStdSimplex 0)
    letI : Finite (Periodic (B.H z) x) := hfPeriodicFinite x (B.H z) (B.F z) (B.regular z) hflow
    letI : Fintype (Periodic (B.H z) x) := Fintype.ofFinite _
    let lab := labOf z
    have hlab_recap : ∀ p : B.P.gen z,
        Recaps B.disk (lab p).2.toAdd (gen z (lab.symm ((lab p).1, 1))).val (gen z p).val := by
      intro p
      have hlp : lab p = (hfOrbit B.disk x (B.H z) (gen z p),
          Multiplicative.ofAdd (hfShift B.disk x (B.H z) hcover (gen z p))) := hlab_apply z p
      have hl : gen z (lab.symm ((lab p).1, 1)) =
          hfLift B.disk x (B.H z) (hfOrbit B.disk x (B.H z) (gen z p)) := by
        have h1 : lab.symm ((lab p).1, 1) = (gen z).symm
            ((localCappedEquiv z).symm
              (hfOrbit B.disk x (B.H z) (gen z p), 0)) := by
          rw [hlp]
          rfl
        rw [h1, Equiv.apply_symm_apply]
        apply Subtype.ext
        exact ((hcover B.disk x).2.2).choose_spec.2.2.1 _
      rw [hl, hlp]
      exact hfShift_recaps B.disk x (B.H z) hcover (gen z p)
    have hshift : ∀ p : B.P.gen z,
        (B.P.grade z p - B.P.grade z (lab.symm ((lab p).1, 1)),
          B.P.action z p - B.P.action z (lab.symm ((lab p).1, 1))) =
        (ΓK.gr (lab p).2, ΓK.a (lab p).2) := fun p =>
      hfPeriodShift B.disk x c a (B.H z) hrecap hc ha (B.F z) (B.regular z)
        (lab p).2.toAdd _ _ (hlab_recap p) _ _ _ _
        (hgen_actual z _).1 (hgen_actual z p).1 (hgen_actual z _).2 (hgen_actual z p).2
    have hgr : ∀ p, B.P.grade z p = B.P.grade z (lab.symm ((lab p).1, 1)) + ΓK.gr (lab p).2 := by
      intro p
      have h := congrArg Prod.fst (hshift p)
      dsimp only at h
      omega
    have ha_eq : ∀ p, B.P.action z p = B.P.action z (lab.symm ((lab p).1, 1)) + ΓK.a (lab p).2 := by
      intro p
      have h := congrArg Prod.snd (hshift p)
      dsimp only at h
      linarith
    have hact : ∀ h p, lab (D.gen.act z h p) = ((lab p).1, eMul h * (lab p).2) := by
      intro h p
      have hr := hrecaps h z p
      have horb : hfOrbit B.disk x (B.H z) (gen z (D.gen.act z h p)) =
          hfOrbit B.disk x (B.H z) (gen z p) := by
        apply Subtype.ext
        obtain ⟨l, u, v', hp, hq, _⟩ := hr
        change (gen z (D.gen.act z h p)).val.base = (gen z p).val.base
        exact (congrArg CappedLoop.base hq).trans (congrArg CappedLoop.base hp).symm
      have hsh : hfShift B.disk x (B.H z) hcover (gen z (D.gen.act z h p)) =
          capIso h.toAdd + hfShift B.disk x (B.H z) hcover (gen z p) := by
        obtain ⟨T, ht, _, _, hadd, _⟩ := (hcover B.disk x).2.2
        apply (hfUniqueShift B.disk x (B.H z) _ hcover).unique
          (hfShift_recaps B.disk x (B.H z) hcover _)
        rw [← ht, hadd, horb, (ht _ _ _).mpr (hfShift_recaps B.disk x (B.H z) hcover _)]
        exact (ht _ _ _).mpr hr
      change labOf z (D.gen.act z h p) = ((labOf z p).1, eMul h * (labOf z p).2)
      rw [hlab_apply z (D.gen.act z h p), hlab_apply z p]
      apply Prod.ext
      · exact horb
      · change Multiplicative.ofAdd (hfShift B.disk x (B.H z) hcover (gen z (D.gen.act z h p))) =
          Multiplicative.ofAdd (capIso h.toAdd) *
            Multiplicative.ofAdd (hfShift B.disk x (B.H z) hcover (gen z p))
        rw [hsh]
        rfl
    have hca := V.carrier_actual v
    let e1 := genericNovikovCoordEquiv eMul ΓK (B.P.grade z) (B.P.action z)
      (D.gen.act z) (D.gen.act_one z) (D.gen.act_mul z) lab hgr ha_eq hact
      (V.Ht.obj v) (V.carrier v) hca.1 hca.2.2
    exact e1.trans (Finsupp.linearEquivFunOnFinite (HF08Novikov B.disk x c a)
      (HF08Novikov B.disk x c a) (Periodic (B.H z) x)).symm
  refine ⟨hcover, hflow, coordOf, ?_⟩
  intro v u p
  dsimp only
  let z := v.toSemiMap.app 0 (topStdSimplex 0)
  have hcoord : ((coordOf v u) (hfOrbit B.disk x (B.H z) (gen z p))).val
      (Multiplicative.ofAdd (hfShift B.disk x (B.H z) hcover (gen z p))) =
      (V.carrier v u).val ((labOf z).symm
        (hfOrbit B.disk x (B.H z) (gen z p),
          Multiplicative.ofAdd (hfShift B.disk x (B.H z) hcover (gen z p)))) := rfl
  exact hcoord.trans (by rw [← hlab_apply z p, (labOf z).symm_apply_apply p])

end OrbitCoords

section MorseCoords

private lemma labels_cast {Z : SimpBase.{0}} {P : Generators.{0, 0} Z.toSemiBase} {α : Type}
    (labels : ∀ w, P.gen w ≃ α) {w₁ w₂ : Z.toSemiBase.cell 0} (h : w₁ = w₂)
    (h' : P.gen w₁ = P.gen w₂) (p : P.gen w₁) :
    labels w₂ (cast h' p) = labels w₁ p := by
  subst h; rfl

private lemma supp_of_nonempty {Z : SemiBase.{0}} {P : Generators.{0, 0} Z}
    (X : FModule TopCat.{0} P) (t : FlowTriple P) (h : Nonempty ↥(X.obj t)) :
    X.Supp t := by
  obtain ⟨y⟩ := h
  apply FModule.Supp.nonzero
  intro hInit
  obtain ⟨hInit⟩ := hInit
  let fFalse : Quiver.Hom (X.obj t) (TopCat.of Bool) := ContinuousMap.const _ false
  let fTrue : Quiver.Hom (X.obj t) (TopCat.of Bool) := ContinuousMap.const _ true
  have heq : fFalse = fTrue := hInit.hom_ext fFalse fTrue
  exact Bool.false_ne_true (congrArg (fun f => f y) heq)

private lemma grade_cast {Z : SemiBase.{0}} {P : Generators.{0, 0} Z}
    {w₁ w₂ : Z.cell 0} (h : w₁ = w₂) (p : P.gen w₁) :
    P.grade w₂ (cast (congrArg P.gen h) p) = P.grade w₁ p := by
  subst h; rfl

private lemma action_cast {Z : SemiBase.{0}} {P : Generators.{0, 0} Z}
    {w₁ w₂ : Z.cell 0} (h : w₁ = w₂) (p : P.gen w₁) :
    P.action w₂ (cast (congrArg P.gen h) p) = P.action w₁ p := by
  subst h; rfl

private lemma carrier_castHom {Z : SimpBase.{0}} {P : Generators.{0, 0} Z.toSemiBase}
    {H : Type} [Group H] {E₀ : EquivariantFlowCategoryDiagram Z.toSemiBase P H}
    {A₀ : EquivariantCornerAtlas E₀} {orient : CornerAtlas.EquivariantCoherentOrientation E₀ A₀}
    {Γ : GradedActionGroup H} {G : GradedRingStr (NovikovRing ℚ Γ)}
    (V : HF08MFModel Γ G E₀ A₀ orient)
    {u₁ u₂ : (EQ.mfResolutionSemiBase V.F).cell 0} (h : u₁ = u₂)
    (y : (V.Ht.obj u₁).carrier)
    (q : P.gen (u₂.toSemiMap.app 0 (topStdSimplex 0))) :
    (V.carrier u₂ ((GradedModule.castHom (congrArg V.Ht.obj h)).toLinearMap y)).val q =
      (V.carrier u₁ y).val (cast (congrArg (fun u => P.gen (u.toSemiMap.app 0 (topStdSimplex 0))) h.symm) q) := by
  subst h; rfl

private lemma finsum_cast_gen {α β : Type} (h : α = β) (f : α → ℚ) :
    (∑ᶠ a : α, f a) = ∑ᶠ b : β, f (cast h.symm b) := by
  subst h; rfl

private lemma mf_vertexDiff_carrier
    {Z : SimpBase.{0}} {P : Generators.{0, 0} Z.toSemiBase}
    {H : Type} [Group H] {E₀ : EquivariantFlowCategoryDiagram Z.toSemiBase P H}
    {A₀ : EquivariantCornerAtlas E₀} {orient : CornerAtlas.EquivariantCoherentOrientation E₀ A₀}
    {Γ : GradedActionGroup H} {G : GradedRingStr (NovikovRing ℚ Γ)}
    (V : HF08MFModel Γ G E₀ A₀ orient)
    (v : (EQ.mfResolutionSemiBase V.F).cell 0)
    (z : (V.Ht.obj v).carrier)
    (q : P.gen (v.toSemiMap.app 0 (topStdSimplex 0))) :
    (V.carrier v ((V.Ht.vertexDg v).d.toLinearMap z)).val q =
      ∑ᶠ p : P.gen (v.toSemiMap.app 0 (topStdSimplex 0)),
        (V.carrier v z).val p *
          HF08MFMatrixEntry v (topStdSimplex 0)
            (cast (congrArg P.gen (congrArg (v.toSemiMap.app 0)
              (SemiBase.vertex_zero (SemiBase.stdSimplex 0) (topStdSimplex 0)).symm)) p)
            (cast (congrArg P.gen (congrArg (v.toSemiMap.app 0)
              (SemiBase.lastVertex_zero_eq (SemiBase.stdSimplex 0) (topStdSimplex 0)).symm)) q) := by
  let Z' := EQ.mfResolutionSemiBase V.F
  have hv : Z'.vertex v = v := Z'.vertex_zero v
  have hl : Z'.lastVertex v = v := Z'.lastVertex_zero_eq v
  let x' : (V.Ht.obj (Z'.vertex v)).carrier :=
    (GradedModule.castHom (congrArg V.Ht.obj hv.symm)).toLinearMap z
  let y : (V.Ht.obj (Z'.lastVertex v)).carrier := (V.Ht.map v).toLinearMap x'
  change (V.carrier v ((GradedModule.castHom (congrArg V.Ht.obj hl)).toLinearMap y)).val q = _
  rw [carrier_castHom V hl y q]
  rw [V.matrix (n := 0) v x' _]
  rw [finsum_cast_gen (congrArg (fun u => P.gen (u.toSemiMap.app 0 (topStdSimplex 0))) hv)]
  refine finsum_congr fun p => ?_
  rw [carrier_castHom V hv.symm z _]
  have hp_cast : cast (congrArg (fun u => P.gen (u.toSemiMap.app 0 (topStdSimplex 0))) hv.symm.symm)
      (cast (congrArg (fun u => P.gen (u.toSemiMap.app 0 (topStdSimplex 0))) hv.symm) p) = p := by
    rw [cast_cast, cast_eq]
  rw [hp_cast]
  congr 1
  rw [cast_cast, cast_cast]
  unfold HF08MFMatrixEntry EQ.mfCoefficientAt
  simp only [lt_irrefl, ↓reduceDIte, false_or]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
  (D : DiskChain) (x : X) (c : sphereGroup D x →+ ℤ) (a : sphereGroup D x →+ ℝ)
  (capIso : capChangeGroup X ≃+ sphereGroup D x)
  {Z : SimpBase.{0}} {P : Generators.{0, 0} Z.toSemiBase}
  {E₀ : EquivariantFlowCategoryDiagram Z.toSemiBase P (Multiplicative (capChangeGroup X))}
  {A₀ : EquivariantCornerAtlas E₀}
  {orient : CornerAtlas.EquivariantCoherentOrientation E₀ A₀}
  (V : HF08MFModel (hfCapGrading D x c a capIso) (hfCapGraded D x c a capIso) E₀ A₀ orient)
  {I : Type} [Fintype I] {J : MC.CompatibleJ M} {f : X → ℝ}
  (obj : I → X × capChangeGroup X) (T : Descents J f obj)

/-- Constructs `HF08MorseVertexCoordinates` on a fixed-branch vertex from `HF08MFModel`,
regular 0-cell matrix formula, rigid trajectory bijection, and action monotonicity along
Morse descents. -/
def hf08MorseVertexCoordinates_of_fixed
    (labels : ∀ w, P.gen w ≃ I × sphereGroup D x)
    (hgrade : ∀ w p, P.grade w p = MC.vertexIndex E f obj (labels w p).1 + 2 * c (labels w p).2)
    (hrecap : ∀ w g p, labels w (E₀.gen.act w g p) = ((labels w p).1, capIso g.toAdd + (labels w p).2))
    (hE_a : E₀.gen.a = (hfCapGrading D x c a capIso).a)
    (finiteZero : ∀ t : FlowTriple P, t.vdim = 0 → Finite ↥(E₀.X.obj t))
    (eval : ∀ t (h : E₀.X.Supp t)
      (y : CornerSpace E₀.toFlowCategoryDiagram t (FModule.Strata.top E₀.X t h)),
      ↥((orient.O t (FModule.Strata.top E₀.X t h)).fiber y) ≃ₗ[ℤ] ℤ)
    (hrigid : ∀ (t : FlowTriple P) (_ : t.n = 0) (_ : t.vdim = 0)
      (_ : (labels _ t.p).2 = (labels _ t.q).2),
      ∃ h : MC.vertexIndex E f obj (labels _ t.q).1 - MC.vertexIndex E f obj (labels _ t.p).1 = 1,
        ∃ b : ↥(E₀.X.obj t) ≃ T.data.space (labels _ t.p).1 (labels _ t.q).1 h,
        ∀ ξ hSupp, orientWeight E₀ orient (fun t h y => (eval t h y).toLinearMap) t hSupp ξ =
          T.data.sign _ _ h (b ξ))
    (hdiff : ∀ (t : FlowTriple P) (_ : t.n = 0)
      (_ : (labels _ t.p).2 ≠ (labels _ t.q).2), IsEmpty ↥(E₀.X.obj t))
    (hmatrix : ∀ (ρ : (EQ.mfResolutionSemiBase V.F).cell 0)
      (p : (Generators.pullback ρ.toSemiMap.toHom P).gen
        ((SemiBase.stdSimplex 0).vertex (topStdSimplex 0)))
      (q : (Generators.pullback ρ.toSemiMap.toHom P).gen
        ((SemiBase.stdSimplex 0).lastVertex (topStdSimplex 0))),
      HF08MFMatrixEntry ρ (topStdSimplex 0) p q =
        if h : (Generators.pullback ρ.toSemiMap.toHom P).action _ p <
            (Generators.pullback ρ.toSemiMap.toHom P).action _ q then
          (hfZeroRegularCount orient eval finiteZero
            (FlowTriple.along ρ.toSemiMap.toHom ⟨0, topStdSimplex 0, p, q, Or.inr h⟩) : ℚ)
        else 0)
    (haction_lt : ∀ w (i j : I) (g : sphereGroup D x)
      (h : MC.vertexIndex E f obj j - MC.vertexIndex E f obj i = 1),
      Nonempty (T.data.space i j h) →
        P.action w ((labels w).symm (i, g)) < P.action w ((labels w).symm (j, g)))
    (v : (EQ.mfResolutionSemiBase V.F).cell 0) :
    HF08MorseVertexCoordinates D x c a capIso T.data (V.Ht.vertexDg v) := by
  letI : RingHomInvPair (hfCapRingIso D x c a capIso).symm.toRingHom
      (hfCapRingIso D x c a capIso).toRingHom :=
    RingHomInvPair.of_ringEquiv (hfCapRingIso D x c a capIso).symm
  letI : RingHomInvPair (hfCapRingIso D x c a capIso).toRingHom
      (hfCapRingIso D x c a capIso).symm.toRingHom :=
    RingHomInvPair.of_ringEquiv (hfCapRingIso D x c a capIso)
  set w := v.toSemiMap.app 0 (topStdSimplex 0)
  let eMul := hfCapIsoMul D x capIso
  let ΓK := HF08SphereGrading D x c a
  let lab : P.gen w ≃ I × Multiplicative (sphereGroup D x) :=
    (labels w).trans (Equiv.prodCongr (Equiv.refl _) Multiplicative.ofAdd)
  have hgr_eq : ∀ p, P.grade w p = P.grade w (lab.symm ((lab p).1, 1)) + ΓK.gr (lab p).2 := by
    intro p
    rw [hgrade w p, hgrade w (lab.symm ((lab p).1, 1))]
    have h1 : labels w (lab.symm ((lab p).1, 1)) = ((labels w p).1, 0) := by
      change labels w ((labels w).symm ((labels w p).1, 0)) = _
      rw [Equiv.apply_symm_apply]
    rw [h1]
    simp only [map_zero, mul_zero, add_zero]
    rfl
  have ha_eq : ∀ p, P.action w p = P.action w (lab.symm ((lab p).1, 1)) + ΓK.a (lab p).2 := by
    intro p
    let g : Multiplicative (capChangeGroup X) := eMul.symm (lab p).2
    have hg_cap : capIso g.toAdd = (labels w p).2 := by
      change capIso (capIso.symm (labels w p).2) = (labels w p).2
      exact capIso.apply_symm_apply _
    have hact_p : E₀.gen.act w g (lab.symm ((lab p).1, 1)) = p := by
      apply (labels w).injective
      rw [hrecap w g]
      have h1 : labels w (lab.symm ((lab p).1, 1)) = ((labels w p).1, 0) := by
        change labels w ((labels w).symm ((labels w p).1, 0)) = _
        rw [Equiv.apply_symm_apply]
      rw [h1, add_zero, hg_cap]
    have hact_a := E₀.gen.action_act w g (lab.symm ((lab p).1, 1))
    rw [hact_p, hE_a] at hact_a
    have hga : (hfCapGrading D x c a capIso).a g = ΓK.a (lab p).2 := by
      change a (capIso g.toAdd) = a (labels w p).2
      rw [hg_cap]
    linarith
  have hact_eq : ∀ g p, lab (E₀.gen.act w g p) = ((lab p).1, eMul g * (lab p).2) := by
    intro g p
    apply Prod.ext
    · exact congrArg Prod.fst (hrecap w g p)
    · change Multiplicative.ofAdd (labels w (E₀.gen.act w g p)).2 = _
      rw [hrecap w g p]
      rfl
  have hca := V.carrier_actual v
  let coord := genericNovikovCoordEquiv eMul ΓK (P.grade w) (P.action w)
    (E₀.gen.act w) (E₀.gen.act_one w) (E₀.gen.act_mul w) lab hgr_eq ha_eq hact_eq
    (V.Ht.obj v) (V.carrier v) hca.1 hca.2.2
  refine ⟨coord, ?_, ?_⟩
  · intro n z
    change z ∈ (V.Ht.obj v).piece n ↔ Homogeneous ΓK (MC.vertexIndex E f obj) n (coord z)
    rw [hca.2.1 n z]
    constructor
    · intro hz i g hg
      exact hz.2 (lab.symm (i, g)) (by
        rw [hgrade w (lab.symm (i, g))]
        have h1 : labels w (lab.symm (i, g)) = (i, g.toAdd) := by
          change labels w ((labels w).symm (i, g.toAdd)) = _
          rw [Equiv.apply_symm_apply]
        rw [h1]
        exact hg)
    · intro hz
      refine ⟨(V.carrier v z).property, fun p hp => ?_⟩
      have h1 := hz (lab p).1 (lab p).2 (by
        rw [hgrade w p] at hp
        exact hp)
      simpa only [coord, genericNovikovCoordEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, lab.symm_apply_apply] using h1
  · intro z
    funext j
    apply Subtype.ext
    funext g
    set q : P.gen w := lab.symm (j, g)
    have hq_lab : labels w q = (j, g.toAdd) := by
      change labels w ((labels w).symm (j, g.toAdd)) = _
      rw [Equiv.apply_symm_apply]
    let htv : w = v.toSemiMap.app 0 ((SemiBase.stdSimplex 0).vertex (topStdSimplex 0)) :=
      congrArg (v.toSemiMap.app 0) (SemiBase.vertex_zero (SemiBase.stdSimplex 0) (topStdSimplex 0)).symm
    let htl : w = v.toSemiMap.app 0 ((SemiBase.stdSimplex 0).lastVertex (topStdSimplex 0)) :=
      congrArg (v.toSemiMap.app 0) (SemiBase.lastVertex_zero_eq (SemiBase.stdSimplex 0) (topStdSimplex 0)).symm
    let cp : P.gen w → (Generators.pullback v.toSemiMap.toHom P).gen
        ((SemiBase.stdSimplex 0).vertex (topStdSimplex 0)) := fun p => cast (congrArg P.gen htv) p
    let cq : P.gen w → (Generators.pullback v.toSemiMap.toHom P).gen
        ((SemiBase.stdSimplex 0).lastVertex (topStdSimplex 0)) := fun q => cast (congrArg P.gen htl) q
    have hlhs : (coord ((V.Ht.vertexDg v).d.toLinearMap z) j).val g =
        ∑ᶠ p : P.gen w, (V.carrier v z).val p *
          HF08MFMatrixEntry v (topStdSimplex 0) (cp p) (cq q) :=
      mf_vertexDiff_carrier V v z q
    have hact_cp : ∀ p : P.gen w,
        (Generators.pullback v.toSemiMap.toHom P).action
          ((SemiBase.stdSimplex 0).vertex (topStdSimplex 0)) (cp p) = P.action w p := fun p =>
      action_cast htv p
    have hact_cq : ∀ q' : P.gen w,
        (Generators.pullback v.toSemiMap.toHom P).action
          ((SemiBase.stdSimplex 0).lastVertex (topStdSimplex 0)) (cq q') = P.action w q' := fun q' =>
      action_cast htl q'
    have hsum_eq : (∑ᶠ p : P.gen w, (V.carrier v z).val p *
          HF08MFMatrixEntry v (topStdSimplex 0) (cp p) (cq q)) =
        ∑ i : I, (V.carrier v z).val (lab.symm (i, g)) *
          (MC.morseEntry (MC.vertexIndex E f obj) (MC.morseCoefficient T.data) i j : ℚ) := by
      have hsupp : Function.support (fun p : P.gen w =>
          (V.carrier v z).val p * HF08MFMatrixEntry v (topStdSimplex 0) (cp p) (cq q)) ⊆
          (Finset.univ.image (fun i : I => lab.symm (i, g)) : Set (P.gen w)) := by
        intro p hp
        simp only [Function.mem_support, ne_eq] at hp
        have hne : HF08MFMatrixEntry v (topStdSimplex 0) (cp p) (cq q) ≠ 0 := fun h0 =>
          hp (by rw [h0, mul_zero])
        rw [hmatrix v (cp p) (cq q)] at hne
        split_ifs at hne with hact
        · let t : FlowTriple P :=
            FlowTriple.along v.toSemiMap.toHom ⟨0, topStdSimplex 0, cp p, cq q, Or.inr hact⟩
          have htp : labels (Z.toSemiBase.vertex t.σ) t.p = labels w p := by
            change labels _ (cast _ (cast _ p)) = labels w p
            rw [cast_cast]
            exact labels_cast labels (Z.toSemiBase.vertex_zero w).symm _ p
          have htq : labels (Z.toSemiBase.lastVertex t.σ) t.q = labels w q := by
            change labels _ (cast _ (cast _ q)) = labels w q
            rw [cast_cast]
            exact labels_cast labels (Z.toSemiBase.lastVertex_zero_eq w).symm _ q
          have hsame : (labels w p).2 = (labels w q).2 := by
            by_contra hdiff_cap
            have hzero : hfZeroRegularCount orient eval finiteZero t = 0 := by
              by_cases hv0 : t.vdim = 0
              · by_cases hs : E₀.X.Supp t
                · rw [hfZeroRegularCount, dif_pos hv0, dif_pos hs]
                  have hempty : IsEmpty ↥(E₀.X.obj t) := hdiff t rfl (by rw [htp, htq]; exact hdiff_cap)
                  exact Finset.sum_eq_zero fun y _ => isEmptyElim y
                · rw [hfZeroRegularCount, dif_pos hv0, dif_neg hs]
              · exact hfZeroRegularCount_nonzero_dim orient eval finiteZero t hv0
            exact hne (by rw [hzero, Int.cast_zero])
          rw [hq_lab] at hsame
          dsimp only at hsame
          simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
          refine ⟨(labels w p).1, ?_⟩
          apply (labels w).injective
          change labels w ((labels w).symm ((labels w p).1, g.toAdd)) = labels w p
          rw [Equiv.apply_symm_apply, ← hsame]
        · exact absurd rfl hne
      rw [finsum_eq_sum_of_support_subset _ hsupp]
      rw [Finset.sum_image (fun i₁ _ i₂ _ h => congrArg Prod.fst (lab.symm.injective h))]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      set p : P.gen w := lab.symm (i, g)
      have hp_lab : labels w p = (i, g.toAdd) := by
        change labels w ((labels w).symm (i, g.toAdd)) = _
        rw [Equiv.apply_symm_apply]
      rw [hmatrix v (cp p) (cq q)]
      unfold MC.morseEntry MC.morseCoefficient
      by_cases hidx : MC.vertexIndex E f obj j - MC.vertexIndex E f obj i = 1
      · simp only [dif_pos hidx, if_pos hidx]
        by_cases hact : (Generators.pullback v.toSemiMap.toHom P).action
            ((SemiBase.stdSimplex 0).vertex (topStdSimplex 0)) (cp p) <
            (Generators.pullback v.toSemiMap.toHom P).action
            ((SemiBase.stdSimplex 0).lastVertex (topStdSimplex 0)) (cq q)
        · simp only [dif_pos hact]
          let t : FlowTriple P :=
            FlowTriple.along v.toSemiMap.toHom ⟨0, topStdSimplex 0, cp p, cq q, Or.inr hact⟩
          have htp : labels (Z.toSemiBase.vertex t.σ) t.p = (i, g.toAdd) := by
            change labels _ (cast _ (cast _ p)) = (i, g.toAdd)
            rw [cast_cast]
            exact (labels_cast labels (Z.toSemiBase.vertex_zero w).symm _ p).trans hp_lab
          have htq : labels (Z.toSemiBase.lastVertex t.σ) t.q = (j, g.toAdd) := by
            change labels _ (cast _ (cast _ q)) = (j, g.toAdd)
            rw [cast_cast]
            exact (labels_cast labels (Z.toSemiBase.lastVertex_zero_eq w).symm _ q).trans hq_lab
          have hvdim : t.vdim = 0 := by
            change P.grade (Z.toSemiBase.lastVertex t.σ) t.q -
              P.grade (Z.toSemiBase.vertex t.σ) t.p + (0 : ℕ) - 1 = 0
            rw [hgrade _ t.q, hgrade _ t.p, htq, htp]
            simp only [Nat.cast_zero]
            linarith only [hidx]
          have hrig := hrigid t rfl hvdim (by rw [htp, htq])
          rw [htp, htq] at hrig
          dsimp only at hrig
          obtain ⟨_, b, hb⟩ := hrig
          by_cases hsupp_t : E₀.X.Supp t
          · letI : Finite ↥(E₀.X.obj t) := finiteZero t hvdim
            letI : Fintype ↥(E₀.X.obj t) := Fintype.ofFinite _
            have hcnt : hfZeroRegularCount orient eval finiteZero t =
                MC.signedCount T.data i j hidx := by
              rw [hfZeroRegularCount, dif_pos hvdim, dif_pos hsupp_t]
              unfold MC.signedCount
              exact Fintype.sum_equiv b _ _ fun ξ => hb ξ hsupp_t
            exact_mod_cast hcnt
          · have hempty_t : IsEmpty ↥(E₀.X.obj t) := by
              by_contra hne_t
              rw [not_isEmpty_iff] at hne_t
              exact hsupp_t (supp_of_nonempty E₀.X t hne_t)
            have hempty_m : IsEmpty (T.data.space i j hidx) := b.symm.isEmpty
            rw [hfZeroRegularCount, dif_pos hvdim, dif_neg hsupp_t]
            unfold MC.signedCount
            have : (∑ u : T.data.space i j hidx, T.data.sign i j hidx u) = 0 :=
              Finset.sum_eq_zero fun u _ => isEmptyElim u
            simp only [this, Int.cast_zero]
        · simp only [dif_neg hact]
          have hact' : ¬ P.action w p < P.action w q := by
            rwa [hact_cp p, hact_cq q] at hact
          have hempty_m : IsEmpty (T.data.space i j hidx) := by
            by_contra hne_m
            rw [not_isEmpty_iff] at hne_m
            exact hact' (haction_lt w i j g.toAdd hidx hne_m)
          unfold MC.signedCount
          have : (∑ u : T.data.space i j hidx, T.data.sign i j hidx u) = 0 :=
            Finset.sum_eq_zero fun u _ => isEmptyElim u
          simp only [this, Int.cast_zero]
      · simp only [dif_neg hidx, if_neg hidx, Int.cast_zero]
        split_ifs with hact
        · let t : FlowTriple P :=
            FlowTriple.along v.toSemiMap.toHom ⟨0, topStdSimplex 0, cp p, cq q, Or.inr hact⟩
          have htp : labels (Z.toSemiBase.vertex t.σ) t.p = (i, g.toAdd) := by
            change labels _ (cast _ (cast _ p)) = (i, g.toAdd)
            rw [cast_cast]
            exact (labels_cast labels (Z.toSemiBase.vertex_zero w).symm _ p).trans hp_lab
          have htq : labels (Z.toSemiBase.lastVertex t.σ) t.q = (j, g.toAdd) := by
            change labels _ (cast _ (cast _ q)) = (j, g.toAdd)
            rw [cast_cast]
            exact (labels_cast labels (Z.toSemiBase.lastVertex_zero_eq w).symm _ q).trans hq_lab
          have hvdim : t.vdim ≠ 0 := by
            change P.grade (Z.toSemiBase.lastVertex t.σ) t.q -
              P.grade (Z.toSemiBase.vertex t.σ) t.p + (0 : ℕ) - 1 ≠ 0
            rw [hgrade _ t.q, hgrade _ t.p, htq, htp]
            simp only [Nat.cast_zero]
            intro hv
            apply hidx
            linarith only [hv]
          rw [hfZeroRegularCount_nonzero_dim orient eval finiteZero t hvdim, Int.cast_zero]
        · rfl
    refine hlhs.trans (hsum_eq.trans ?_)
    let ev : HF08Novikov D x c a →ₗ[ℚ] ℚ :=
      (LinearMap.proj g).comp (novikovSubmodule ℚ ΓK.gr ΓK.a).subtype
    change _ = ev (∑ i : I,
      MC.morseEntry (MC.vertexIndex E f obj) (MC.morseCoefficient T.data) i j • coord z i)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
    rfl

end MorseCoords

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.ConnectedCalculation
end
