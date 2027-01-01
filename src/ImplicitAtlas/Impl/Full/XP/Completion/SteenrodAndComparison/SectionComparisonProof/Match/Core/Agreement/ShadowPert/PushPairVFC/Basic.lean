import Mathlib
import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchNervePairingParts
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.ReindexVFC
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Identification
import ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.Subatlas.Restrict

/-!
# Virtual Fundamental Class Functional on Compact Čech Classes (`PushPairVFC`)

Proves `VirtualFunctionalOnCechStatement` (Pardon, arXiv:1309.2370v6, Def. 5.1.1 (5.1.1)–(5.1.4)
and (A.5.1)): for a finite implicit atlas `A` with `GA.LocallyOrientable A`, a `VirtualInput I`,
and `v` satisfying `VA.IsVFCWith A ℚ h O I.e v`, if `w` lifts `z` across the comparison square
of `virtualRel A ℚ h`, then `v (coefficient I.j d w) = I.τ (virtualPushClass A ℚ h z)`.

## Route
1. `UniversalFunctional.atlas_identification` yields the comparison equivalence `c` for `(A, I.j)`,
   and purity (`AbsoluteRelative.proved`) makes `coefficient (zeroArrow (virtualRel A ℚ h)) d`
   bijective, forcing `coefficient I.j d w = c z`.
2. Reindexing `A` along the canonical atlas isomorphism `univFwd : AtlasMap (A.restrict univ) A`
   transports `(I.u, I.j, c, I.τ)` to a `VA.finiteFormula` witness for
   `v' := VA.evaluateCycle c (VA.virtualPushClass A ℚ h) I.τ` on `S = Finset.univ`.
3. `Functional.formula_unique` on `S = Finset.univ` gives `v = v'`, whence `v (c z) = I.τ (push z)`.
-/

open CategoryTheory TopologicalSpace Topology Opposite
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.GA.UniversalIdent
open ImplicitAtlas.Impl.Full.XP.Completion
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.NervePairingParts

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairVFC

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

section UnivReindex

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)

private theorem univCovers : GA.CoversBy A (↑(Finset.univ : Finset ι) : Set ι) := by
  rw [Finset.coe_univ]
  exact GA.isSubatlas_univ A

private theorem univValid : GA.RestrictionValid A (↑(Finset.univ : Finset ι) : Set ι) :=
  GA.restrictionValid_of_isSubatlas A (univCovers A)

private abbrev atlasU := A.restrict (↑(Finset.univ : Finset ι) : Set ι) (univValid A)

private def univIdx : ↥(↑(Finset.univ : Finset ι) : Set ι) ≃ ι where
  toFun a := a.1
  invFun b := ⟨b, Finset.mem_coe.2 (Finset.mem_univ b)⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq ι] in
private theorem upEq_univ (I : Finset ↥(↑(Finset.univ : Finset ι) : Set ι)) (K : Finset ι)
    (h : ∀ a, a ∈ I ↔ univIdx a ∈ K) :
    GA.upSet (↑(Finset.univ : Finset ι) : Set ι) I = K := by
  ext b
  simp only [GA.mem_upSet]
  exact ⟨fun ⟨_, hI⟩ => (h _).1 hI, fun hK => ⟨by simp, (h (univIdx.symm b)).2 hK⟩⟩

omit [DecidableEq ι] in
private theorem upEq_univ' (K : Finset ι) (I : Finset ↥(↑(Finset.univ : Finset ι) : Set ι))
    (h : ∀ a, a ∈ K ↔ univIdx.symm a ∈ I) :
    K = GA.upSet (↑(Finset.univ : Finset ι) : Set ι) I :=
  (upEq_univ I K (fun a => (h (univIdx a)).symm)).symm

private theorem foot_univ_iff
    (I J : Finset ↥(↑(Finset.univ : Finset ι) : Set ι)) (K M : Finset ι)
    (hI : ∀ a, a ∈ I ↔ univIdx a ∈ K) (hJ : ∀ a, a ∈ J ↔ univIdx a ∈ M)
    (y : (atlasU A).charts.space J) (x : (atlasU A).charts.space I) :
    GA.Foot A.transitions K M
        (castSpace A.charts (upEq_univ J M hJ) y)
        (castSpace A.charts (upEq_univ I K hI) x) ↔
      GA.Foot (atlasU A).transitions I J y x :=
  (castSpace_foot A.charts A.transitions _ _ y x).trans
    (GA.foot_restrict_iff A.transitions I J y x).symm

/-- Canonical atlas isomorphism `A|_{univ} → A`. -/
private def univFwd : AtlasMap (atlasU A) A where
  idx := univIdx
  gam _ := MulEquiv.refl _
  obs _ := ContinuousLinearEquiv.refl ℝ _
  obs_act _ _ _ := rfl
  dim_eq := rfl
  chart I K h := castSpace A.charts (upEq_univ I K h)
  chart_act I K h g x := by
    refine (castSpace_act A.charts (upEq_univ I K h) (GA.gammaUp g) x).trans ?_
    refine congrArg (fun u => A.charts.act K u (castSpace A.charts (upEq_univ I K h) x))
      (funext fun b => ?_)
    have ha : univIdx.symm b.val ∈ I := (h _).2 b.property
    exact (gamEq_apply
      ({ idx := memEquiv univIdx I K h
         gam := fun _ => MulEquiv.refl _
         obs := fun _ => ContinuousLinearEquiv.refl ℝ _
         obs_act := fun _ _ _ => rfl } :
        FinIso (atlasU A).lab I A.lab K) g ⟨_, ha⟩).symm
  chart_coord I K h a x := castSpace_coord A.charts (upEq_univ I K h) a.val _ x
  chart_reg I K h x hx := (castSpace_reg A.charts (upEq_univ I K h) x).2 hx
  chart_foot I K h J L h' y x hf := (foot_univ_iff A I J K L h h' y x).2 hf

/-- Inverse atlas isomorphism `A → A|_{univ}`. -/
private def univBwd : AtlasMap A (atlasU A) where
  idx := univIdx.symm
  gam _ := MulEquiv.refl _
  obs _ := ContinuousLinearEquiv.refl ℝ _
  obs_act _ _ _ := rfl
  dim_eq := rfl
  chart K I h := castSpace A.charts (upEq_univ' K I h)
  chart_act K I h g x := by
    refine (castSpace_act A.charts (upEq_univ' K I h) g x).trans ?_
    refine congrArg (fun u => A.charts.act (GA.upSet (↑(Finset.univ : Finset ι) : Set ι) I) u
      (castSpace A.charts (upEq_univ' K I h) x)) (funext fun b => ?_)
    obtain ⟨_, hI⟩ := GA.mem_upSet.1 b.property
    have ha : b.val ∈ K := (h _).2 hI
    exact (gamEq_apply
      ({ idx := memEquiv univIdx.symm K I h
         gam := fun _ => MulEquiv.refl _
         obs := fun _ => ContinuousLinearEquiv.refl ℝ _
         obs_act := fun _ _ _ => rfl } :
        FinIso A.lab K (atlasU A).lab I) g ⟨_, ha⟩).symm
  chart_coord K I h a x := castSpace_coord A.charts (upEq_univ' K I h) a.val _ x
  chart_reg K I h x hx := (castSpace_reg A.charts (upEq_univ' K I h) x).2 hx
  chart_foot K I h M J h' y x hf := by
    have hI : ∀ a, a ∈ I ↔ univIdx a ∈ K := fun a => (h (univIdx a)).symm
    have hJ : ∀ a, a ∈ J ↔ univIdx a ∈ M := fun a => (h' (univIdx a)).symm
    have key := (foot_univ_iff A I J K M hI hJ
      (castSpace A.charts (upEq_univ' M J h') y)
      (castSpace A.charts (upEq_univ' K I h) x)).1
    rw [castSpace_castSpace, castSpace_castSpace] at key
    exact key hf

private theorem univFwd_supp : SuppIff (univFwd A) := by
  intro I J Z p
  rw [mem_supp, mem_supp, deformTo_vec, deformTo_foot]
  have hE : ∀ a, a ∈ (∅ : Finset ↥(↑(Finset.univ : Finset ι) : Set ι)) ↔
      univIdx a ∈ (∅ : Finset ι) := fun _ => by simp
  have key : ∀ x : X, GA.Foot A.transitions ∅ ((univFwd A).intervalEmb J)
        ((univFwd A).chart J _ ((univFwd A).mem_intervalEmb J) p.val.2.2) (A.base x) ↔
      GA.Foot (atlasU A).transitions ∅ J p.val.2.2 ((atlasU A).base x) := fun x =>
    foot_univ_iff A ∅ J ∅ _ hE ((univFwd A).mem_intervalEmb J) p.val.2.2 ((atlasU A).base x)
  refine and_congr ?_ (exists_congr fun x => and_congr_right fun _ => key x)
  exact (obsEq ((univFwd A).fin _ _ (univFwd A).mem_univ)).map_eq_zero_iff

private def univFwd_inverse : DeformInverse (univFwd A) where
  inv I J :=
    deformTo (univBwd A) ((univFwd A).intervalEmb I) ((univFwd A).intervalEmb J) I J
      (fun _ => Finset.mem_map_equiv (f := univIdx))
      (fun _ => Finset.mem_map_equiv (f := univIdx))
  left I J p := by
    refine Subtype.ext (Prod.ext ?_ (Prod.ext rfl ?_))
    · funext a
      let ψ := (univFwd A).fin _ _ (univFwd A).mem_univ
      let χ := (univBwd A).fin _ _ (univBwd A).mem_univ
      exact (obsEq_apply χ (obsEq ψ p.val.1) (ψ.idx a)).trans (obsEq_apply ψ p.val.1 a)
    · exact castSpace_castSpace A.charts
        (upEq_univ J _ ((univFwd A).mem_intervalEmb J))
        (upEq_univ' _ J (fun _ => Finset.mem_map_equiv (f := univIdx))) p.val.2.2
  right I J q := by
    refine Subtype.ext (Prod.ext ?_ (Prod.ext rfl ?_))
    · funext a
      let ψ := (univFwd A).fin _ _ (univFwd A).mem_univ
      let χ := (univBwd A).fin _ _ (univBwd A).mem_univ
      exact (obsEq_apply ψ (obsEq χ q.val.1) (χ.idx a)).trans (obsEq_apply χ q.val.1 a)
    · exact castSpace_castSpace A.charts
        (upEq_univ' _ J (fun _ => Finset.mem_map_equiv (f := univIdx)))
        (upEq_univ J _ ((univFwd A).mem_intervalEmb J)) q.val.2.2

private def univRegHomeo (I : Finset ↥(↑(Finset.univ : Finset ι) : Set ι)) :
    (atlasU A).Regular I ≃ₜ A.Regular ((univFwd A).intervalEmb I) where
  toFun := regMap (univFwd A) I
  invFun y :=
    ⟨castSpace A.charts (upEq_univ I _ ((univFwd A).mem_intervalEmb I)).symm y.val,
      (castSpace_reg A.charts _ _).2 y.property⟩
  left_inv y := Subtype.ext (castSpace_castSpace A.charts
    (upEq_univ I _ ((univFwd A).mem_intervalEmb I))
    (upEq_univ I _ ((univFwd A).mem_intervalEmb I)).symm y.val)
  right_inv y := Subtype.ext (castSpace_castSpace A.charts
    (upEq_univ I _ ((univFwd A).mem_intervalEmb I)).symm
    (upEq_univ I _ ((univFwd A).mem_intervalEmb I)) y.val)
  continuous_toFun := (regMap (univFwd A) I).continuous
  continuous_invFun :=
    Continuous.subtype_mk ((castSpace A.charts _).continuous.comp continuous_subtype_val) _

private theorem univFwd_frames (R : Type) [CommRing R] (O : GA.OrientationSystem X R)
    (e : GA.OrientationIdentification A R O)
    (I : Finset ↥(↑(Finset.univ : Finset ι) : Set ι)) (x : X) (y : (atlasU A).Regular I)
    (p : GA.Foot (atlasU A).transitions ∅ I y.val ((atlasU A).base x))
    (p₂ : GA.Foot A.transitions ∅ ((univFwd A).intervalEmb I)
      (regMap (univFwd A) I y).val (A.base x))
    (hy : y.val ∉ (atlasU A).charts.bd I)
    (hy₂ : (regMap (univFwd A) I y).val ∉ A.charts.bd ((univFwd A).intervalEmb I))
    (s : O.fiber x) (w : GA.ObsLine (atlasU A).lab I R)
    (hm : Set.MapsTo (regMap (univFwd A) I) {y}ᶜ {regMap (univFwd A) I y}ᶜ) :
    HEq ((eqToHom (GA.chartLine_of_not_bd A ((univFwd A).intervalEmb I)
          (regMap (univFwd A) I y) hy₂ R)).hom
        (e ((univFwd A).intervalEmb I) x (regMap (univFwd A) I y) p₂ s
          ((obsLineIso (finI (univFwd A) I) R).hom w)))
      (HA.pointMap R y (regMap (univFwd A) I y) (GA.regDim (atlasU A) I) (regMap (univFwd A) I) hm
        ((eqToHom (GA.chartLine_of_not_bd (atlasU A) I y hy R)).hom
          (restrictFrames A (↑(Finset.univ : Finset ι) : Set ι) (univValid A) R O e I x y p s w))) := by
  set φ := univFwd A with hφ
  let J : Finset ι := GA.upSet (↑(Finset.univ : Finset ι) : Set ι) I
  let J₂ : Finset ι := φ.intervalEmb I
  have hJ : J = J₂ := upEq_univ I _ (φ.mem_intervalEmb I)
  let y0 : A.Regular J := ⟨y.val, y.property⟩
  let g : C(A.Regular J, A.Regular J₂) :=
    ⟨fun z => ⟨castSpace A.charts hJ z.val, (castSpace_reg A.charts hJ z.val).2 z.property⟩,
      Continuous.subtype_mk ((castSpace A.charts hJ).continuous.comp continuous_subtype_val) _⟩
  have p0 : GA.Foot A.transitions ∅ J y0.val (A.base x) :=
    restrict_foot A (↑(Finset.univ : Finset ι) : Set ι) (univValid A) p
  let w1 : GA.ObsLine A.lab J R :=
    obsReindex A.lab (↑(Finset.univ : Finset ι) : Set ι) I R w
  let w2 : GA.ObsLine A.lab J₂ R := (obsLineIso (finI φ I) R).hom w
  have hw : HEq w2 w1 := by
    let n0 := GA.dimE (atlasU A).lab I
    let rU := ImplicitAtlas.Full.VA.reindexMap A.lab (↑(Finset.univ : Finset ι) : Set ι) I
    let rφ := obsMapC (finI φ I)
    have hU := ImplicitAtlas.Full.VA.reindexMap_mapsTo A.lab (↑(Finset.univ : Finset ι) : Set ι) I
    have hf := obsMapC_mapsTo (finI φ I)
    have e1 : HEq w1 (HA.pointMap R _ _ n0 rU hU w) :=
      rho_heq (A := A) (S := (↑(Finset.univ : Finset ι) : Set ι)) I w
    have e2 : HEq w2 (HA.pointMap R _ _ n0 rφ hf w) := obsLineIso_heq (finI φ I) R w
    have hFG : ∀ (v : GA.E (atlasU A).lab I) (b : ι) (hb : b ∈ J),
        rφ v ⟨b, cast (congrArg (b ∈ ·) hJ) hb⟩ = rU v ⟨b, hb⟩ := by
      intro v b hb
      obtain ⟨hbU, hI⟩ := GA.mem_upSet.1 hb
      exact obsEq_apply (finI φ I) v ⟨⟨b, hbU⟩, hI⟩
    exact e2.trans ((obs_cast A R hJ rU rφ hFG 0 n0 hU hf w).trans e1.symm)
  have key := frames_cast A R O e hJ x y0 g (fun _ => rfl) p0 p₂ hy hy₂ s w1 w2 hw hm
  have right : HEq ((eqToHom (GA.chartLine_of_not_bd (atlasU A) I y hy R)).hom
        (restrictFrames A (↑(Finset.univ : Finset ι) : Set ι) (univValid A) R O e I x y p s w))
      ((eqToHom (GA.chartLine_of_not_bd A J y0 hy R)).hom (e J x y0 p0 s w1)) := by
    refine (heq_eqToHom _ _).trans (HEq.trans ?_ (heq_eqToHom _ _).symm)
    exact kap_symm_heq (univValid A) I y _
  have hdeg : GA.regDim (atlasU A) I = GA.regDim A J := regDim_r (A := A) (univValid A) I
  refine key.trans ?_
  exact (heq_pointMap (R := R) (X := A.Regular J) (Y := A.Regular J₂) rfl rfl g hm hm hdeg
    right).symm

end UnivReindex

/-- Main theorem: for a functional `v` satisfying `IsVFCWith A ℚ h O I.e v`, its value on the
compact Čech class `I.j w` lifting `z` equals `I.τ (virtualPushClass A ℚ h z)`. -/
theorem proved : VirtualFunctionalOnCechStatement := by
  intro X _ _ _ ι _ _ d A h O _ I hlo v hvfc z w hw
  -- Step 1: obtain the comparison equivalence `c` for `(A, I.j)` and identify `coefficient I.j d w = c z`.
  obtain ⟨c, hc, -⟩ :=
    (UniversalFunctional.atlas_identification A ℚ h O hlo I.u I.e I.compatible).2 I.j I.identifies
  have h3 : Function.Bijective
      (HA.CompactCech.coefficient (HA.CompactCech.zeroArrow (VA.virtualRel A ℚ h)) d) :=
    ((AbsoluteRelative.proved X ι d A ℚ h hlo).2.2.2 d).2.2
  obtain ⟨w', hw'1, hw'2⟩ := hc z
  have hww' : w = w' := h3.1 (hw.trans hw'1.symm)
  have hjw : HA.CompactCech.coefficient I.j d w = c z := by
    rw [hww']
    exact hw'2
  -- Step 2: transport `(I.u, I.j, c, I.τ)` to `A|_{univ}` to witness `finiteFormula` for `evaluateCycle`.
  let φ := univFwd A
  have hs : SuppIff φ := univFwd_supp A
  let hinv : DeformInverse φ := univFwd_inverse A
  have hP : GA.UnitsAt (atlasU A).lab ℚ :=
    VA.unitsAt_restrict A (↑(Finset.univ : Finset ι) : Set ι) (univValid A) ℚ h
  have uP : GA.NormalProductLaws (atlasU A) ℚ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws
      _ X d (atlasU A) ℚ
  haveI := phi_isIso φ hs ℚ hP h hinv (VA.fullSupport X)
  haveI : IsIso (HomologicalComplex.homologyMap
      ((phi φ hs ℚ hP h).app (VA.fullSupport X)) d) :=
    inferInstanceAs (IsIso ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ)
      (ComplexShape.up ℤ) d).map ((phi φ hs ℚ hP h).app (VA.fullSupport X))))
  let jP : HA.KArrow (HA.degreeZero (VA.virtualRel (atlasU A) ℚ hP))
      (VA.orientationComplex O A.boundary) :=
    HA.KArrow.comp (HA.CompactCech.zeroKMap (phi φ hs ℚ hP h)) I.j
  let Iiso := (asIso (HomologicalComplex.homologyMap
    ((phi φ hs ℚ hP h).app (VA.fullSupport X)) d)).toLinearEquiv
  let cP := Iiso.trans c
  let τP := I.τ ∘ₗ (HomologicalComplex.homologyMap (vectorTransport (finU φ) ℚ) 0).hom
  let v' := VA.evaluateCycle c (VA.virtualPushClass A ℚ h) I.τ
  have hfin' : VA.finiteFormula A ℚ h O I.e Finset.univ (univCovers A) v' := by
    refine ⟨univValid A, uP, jP, cP, τP, ?_, ?_, ?_, ?_⟩
    · refine formula_of_atlasMap φ hs hinv ℚ hP h O rfl
        (fun J => by
          change IsOpenEmbedding (univRegHomeo A J)
          exact (univRegHomeo A J).isOpenEmbedding)
        (fun J x y hy => by
          have hE : ∀ a, a ∈ (∅ : Finset ↥(↑(Finset.univ : Finset ι) : Set ι)) ↔
              univIdx a ∈ (∅ : Finset ι) := fun _ => by simp
          exact (foot_univ_iff A ∅ J ∅ _ hE (φ.mem_intervalEmb J) y.val ((atlasU A).base x)).2 hy)
        (fun J y hy => by
          intro hbd
          exact hy ((castSpace_bd' A (upEq_univ J _ (φ.mem_intervalEmb J)) y.val).1 hbd))
        (VA.restrictFrames A (↑(Finset.univ : Finset ι) : Set ι) (univValid A) ℚ O I.e)
        I.e (univFwd_frames A ℚ O I.e) I.u uP I.j I.identifies jP (fun K => heq_of_eq ?_)
      unfold jP VA.zerothMap HA.KArrow.comp HA.CompactCech.zeroKMap
      dsimp only
      rw [HomologicalComplex.comp_f, Category.assoc]
      have h1 : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            (((VA.virtualRel (atlasU A) ℚ hP).obj K).homology 0)).inv ≫
          ((CochainComplex.singleFunctor (ModuleCat.{0} ℚ) 0).map
            (HomologicalComplex.homologyMap ((phi φ hs ℚ hP h).app K) 0)).f 0 =
          HomologicalComplex.homologyMap ((phi φ hs ℚ hP h).app K) 0 ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
              (((VA.virtualRel A ℚ h).obj K).homology 0)).inv := by
        have h' := HomologicalComplex.single_map_f_self (ComplexShape.up ℤ) 0
          (HomologicalComplex.homologyMap ((phi φ hs ℚ hP h).app K) 0)
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        exact h'
      rw [← Category.assoc, ← Category.assoc, h1]
      simp only [Category.assoc]
      rfl
    · exact comparisonSquare_transport (phi φ hs ℚ hP h) (phiInv φ hs ℚ hP h hinv)
        (phi_phiInv φ hs ℚ hP h hinv) (phiInv_phi φ hs ℚ hP h hinv) I.j d c hc cP (fun _ => rfl)
    · exact obstructionTrace_natural φ ℚ I.τ I.trace
    · apply LinearMap.ext
      intro α
      have hsymm : cP.symm α = Iiso.symm (c.symm α) := by
        apply cP.injective
        rw [cP.apply_symm_apply]
        change α = c (Iiso (Iiso.symm (c.symm α)))
        rw [Iiso.apply_symm_apply, c.apply_symm_apply]
      change I.τ (VA.virtualPushClass A ℚ h (c.symm α)) =
        τP (VA.virtualPushClass (atlasU A) ℚ hP (cP.symm α))
      rw [hsymm]
      have hnat := virtualPushClass_natural φ hs ℚ hP h (Iiso.symm (c.symm α))
      exact congrArg I.τ
        ((congrArg (VA.virtualPushClass A ℚ h) (Iiso.apply_symm_apply (c.symm α)).symm).trans hnat)
  -- Step 3: conclude `v = v'` by `formula_unique` and evaluate at `c z`.
  have hveq : v = v' :=
    formula_unique A ℚ h O hlo I.e I.compatible Finset.univ (univCovers A) v v'
      (hvfc.2.2 Finset.univ (univCovers A)) hfin'
  rw [hjw, hveq]
  change I.τ (VA.virtualPushClass A ℚ h (c.symm (c z))) = I.τ (VA.virtualPushClass A ℚ h z)
  rw [c.symm_apply_apply]

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairVFC

end
