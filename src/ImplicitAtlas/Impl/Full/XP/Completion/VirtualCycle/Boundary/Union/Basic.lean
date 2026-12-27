import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union.Additivity
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union.Frames
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.Subatlas.Restrict
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.IdentificationChange.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkAssembly.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.Lifting

/-!
# The virtual fundamental functional of a disjoint union (Pardon, arXiv:1309.2370v6, Lemma 5.2.3)

All three functionals are computed by one finite set of indices which covers the two parts and
their union. For this set the atlases of the parts are two open and closed pieces of the atlas of
the union, so the identification, the comparison and the pushforward all split.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.Naturality
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

/-- Maps of chart lines of two subatlases agree with those of the ambient atlases, also when the
two atlases live on different spaces. -/
theorem chartPush_restrict_heq {X Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] {ι : Type} [DecidableEq ι] {d : ℤ}
    (R : Type) [CommRing R] (A' : GA.Atlas X ι d) (A : GA.Atlas Z ι d) (S : Set ι)
    (hv' : GA.RestrictionValid A' S) (hv : GA.RestrictionValid A S) (I : Finset ↥S)
    (g : C((A'.restrict S hv').Regular I, (A.restrict S hv).Regular I))
    (inj : Function.Injective g)
    (hbd : ∀ y, y.val ∈ (A'.restrict S hv').charts.bd I ↔ (g y).val ∈ (A.restrict S hv).charts.bd I)
    (hn : GA.regDim (A'.restrict S hv') I = GA.regDim (A.restrict S hv) I)
    (hn' : GA.regDim A' (GA.upSet S I) = GA.regDim A (GA.upSet S I))
    (y : (A'.restrict S hv').Regular I)
    (a : GA.chartLine (A'.restrict S hv') I y R) (b : GA.chartLine A' (GA.upSet S I) y R)
    (hab : HEq a b) :
    HEq (chartPush (A'.restrict S hv') (A.restrict S hv) R I g inj hbd hn y a)
      (chartPush A' A R (GA.upSet S I) g inj hbd hn' y b) := by
  have e1 : GA.regDim (A'.restrict S hv') I = GA.regDim A' (GA.upSet S I) :=
    regDim_restrict A' S hv' I
  by_cases hy : y.val ∈ A'.charts.bd (GA.upSet S I)
  · have hy0 : y.val ∈ (A'.restrict S hv').charts.bd I := hy
    unfold chartPush
    rw [dif_pos hy0, dif_pos hy]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    refine (shrinkAssembly_eqToHom_heq _ _).trans ((shrinkAssembly_eqToHom_heq _ _).trans
      (HEq.trans ?_ ((shrinkAssembly_eqToHom_heq _ _).trans
        (shrinkAssembly_eqToHom_heq _ _)).symm))
    refine shrinkAssembly_homologyMap_heq _ (congrArg (· - 1) e1) _ _ ?_
    exact (shrinkAssembly_eqToHom_heq _ _).trans
      (hab.trans (shrinkAssembly_eqToHom_heq _ _).symm)
  · have hy0 : ¬ y.val ∈ (A'.restrict S hv').charts.bd I := hy
    unfold chartPush
    rw [dif_neg hy0, dif_neg hy]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    refine (shrinkAssembly_eqToHom_heq _ _).trans ((shrinkAssembly_eqToHom_heq _ _).trans
      (HEq.trans ?_ ((shrinkAssembly_eqToHom_heq _ _).trans
        (shrinkAssembly_eqToHom_heq _ _)).symm))
    refine shrinkAssembly_homologyMap_heq _ e1 _ _ ?_
    exact (shrinkAssembly_eqToHom_heq _ _).trans
      (hab.trans (shrinkAssembly_eqToHom_heq _ _).symm)

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {ι : Type} [DecidableEq ι]
  {d : ℤ} {lab : GA.Labels.{0,0} ι} {P : GA.PreAtlas X lab} {Q : GA.PreAtlas Y lab}
  (hP : P.Valid d) (hQ : Q.Valid d) (hU : (P.union Q).Valid d) (T : Set ι)

/-- The first part of the restricted union. -/
def pieceFst : Piece ((SA hP).restrictPre T) ((CU hU).restrictPre T) where
  E :=
    { f := fun _ => Sum.inl
      emb := fun _ => IsEmbedding.inl
      opn := fun _ => isOpen_range_inl
      reg := fun _ _ => Iff.rfl
      coord := fun _ _ _ => rfl
      act := fun _ _ _ => rfl
      foot := fun I J z y' => by
        constructor
        · rintro ⟨h, hz, e⟩
          exact ⟨(((SA hP).restrictPre T).transitions.psi I J h ⟨z, hz⟩).val, e.symm,
            h, hz, rfl⟩
        · rintro ⟨y, rfl, h, hz, e⟩
          exact ⟨h, hz, congrArg Sum.inl e⟩ }
  j := ⟨Sum.inl, continuous_inl⟩
  hj := IsOpenEmbedding.inl
  base _ := rfl
  bd _ _ := Iff.rfl

/-- The second part of the restricted union. -/
def pieceSnd : Piece ((SA hQ).restrictPre T) ((CU hU).restrictPre T) where
  E :=
    { f := fun _ => Sum.inr
      emb := fun _ => IsEmbedding.inr
      opn := fun _ => isOpen_range_inr
      reg := fun _ _ => Iff.rfl
      coord := fun _ _ _ => rfl
      act := fun _ _ _ => rfl
      foot := fun I J z y' => by
        constructor
        · rintro ⟨h, hz, e⟩
          exact ⟨(((SA hQ).restrictPre T).transitions.psi I J h ⟨z, hz⟩).val, e.symm,
            h, hz, rfl⟩
        · rintro ⟨y, rfl, h, hz, e⟩
          exact ⟨h, hz, congrArg Sum.inr e⟩ }
  j := ⟨Sum.inr, continuous_inr⟩
  hj := IsOpenEmbedding.inr
  base _ := rfl
  bd _ _ := Iff.rfl

theorem splits_parts : Splits (pieceFst hP hU T) (pieceSnd hQ hU T) where
  disj _ := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact Sum.inr_ne_inl hb
  cover _ := Set.range_inl_union_range_inr

section Frames
variable (R : Type) [CommRing R] (O : GA.OrientationSystem X R)
  (O' : GA.OrientationSystem Y R) (e : GA.ChartIdentification (SA hP) R O)
  (e' : GA.ChartIdentification (SA hQ) R O')
  (hvC : GA.RestrictionValid (CU hU) T)

theorem framesPiece_fst (hvA : GA.RestrictionValid (SA hP) T) :
    (pieceFst hP hU T).FramesPiece hvA hvC O (unionSystem O O')
      (fun x => (fiberFst O O' x).toLinearMap)
      (restrictFrames (SA hP) T hvA R O e)
      (restrictFrames (CU hU) T hvC R (unionSystem O O') (unionFrames hU e e')) := by
  intro I x y p p' s w
  let b := e (GA.upSet T I) x y (restrict_foot (SA hP) T hvA p) (fiberFst O O' x s)
    (obsReindex lab T I R w)
  let a := (eqToIso (chartLine_restrict (SA hP) T hvA R I y)).toLinearEquiv.symm b
  have hab : HEq a b := shrinkAssembly_symm_heq _ _
  have key := chartPush_restrict_heq R (SA hP) (CU hU) T hvA hvC I
    ((pieceFst hP hU T).reg hvA hvC I) ((pieceFst hP hU T).reg_injective hvA hvC I)
    ((pieceFst hP hU T).reg_bd hvA hvC I) rfl rfl y a b hab
  change (eqToIso (chartLine_restrict (CU hU) T hvC R I
      ((pieceFst hP hU T).reg hvA hvC I y))).toLinearEquiv.symm
    (unionFrames hU e e' (GA.upSet T I) (Sum.inl x) ((pieceFst hP hU T).reg hvA hvC I y)
      (restrict_foot (CU hU) T hvC p') s (obsReindex lab T I R w)) =
    chartPush ((SA hP).restrict T hvA) ((CU hU).restrict T hvC) R I
      ((pieceFst hP hU T).reg hvA hvC I) ((pieceFst hP hU T).reg_injective hvA hvC I)
      ((pieceFst hP hU T).reg_bd hvA hvC I) rfl y a
  refine eq_of_heq ((shrinkAssembly_symm_heq _ _).trans (HEq.trans ?_ key.symm))
  exact heq_of_eq (unionFrames_fst hU e e' (GA.upSet T I) x y _ _ s _)

theorem framesPiece_snd (hvB : GA.RestrictionValid (SA hQ) T) :
    (pieceSnd hQ hU T).FramesPiece hvB hvC O' (unionSystem O O')
      (fun x => (fiberSnd O O' x).toLinearMap)
      (restrictFrames (SA hQ) T hvB R O' e')
      (restrictFrames (CU hU) T hvC R (unionSystem O O') (unionFrames hU e e')) := by
  intro I x y p p' s w
  let b := e' (GA.upSet T I) x y (restrict_foot (SA hQ) T hvB p) (fiberSnd O O' x s)
    (obsReindex lab T I R w)
  let a := (eqToIso (chartLine_restrict (SA hQ) T hvB R I y)).toLinearEquiv.symm b
  have hab : HEq a b := shrinkAssembly_symm_heq _ _
  have key := chartPush_restrict_heq R (SA hQ) (CU hU) T hvB hvC I
    ((pieceSnd hQ hU T).reg hvB hvC I) ((pieceSnd hQ hU T).reg_injective hvB hvC I)
    ((pieceSnd hQ hU T).reg_bd hvB hvC I) rfl rfl y a b hab
  change (eqToIso (chartLine_restrict (CU hU) T hvC R I
      ((pieceSnd hQ hU T).reg hvB hvC I y))).toLinearEquiv.symm
    (unionFrames hU e e' (GA.upSet T I) (Sum.inr x) ((pieceSnd hQ hU T).reg hvB hvC I y)
      (restrict_foot (CU hU) T hvC p') s (obsReindex lab T I R w)) =
    chartPush ((SA hQ).restrict T hvB) ((CU hU).restrict T hvC) R I
      ((pieceSnd hQ hU T).reg hvB hvC I) ((pieceSnd hQ hU T).reg_injective hvB hvC I)
      ((pieceSnd hQ hU T).reg_bd hvB hvC I) rfl y a
  refine eq_of_heq ((shrinkAssembly_symm_heq _ _).trans (HEq.trans ?_ key.symm))
  exact heq_of_eq (unionFrames_snd hU e e' (GA.upSet T I) x y _ _ s _)

end Frames

/-- **Lemma 5.2.3**: `[X ⊔ Y]^vir = [X]^vir ⊕ [Y]^vir`. -/
theorem proved (R : Type) [CommRing R] : DisjointUnionStatement (R := R) := by
  intro ι _ d lab X Y _ _ _ _ _ _ P Q hP hQ hU h O O' e e' hlo hlo' hc hc'
  refine ⟨unionSystem O O', unionFrames hU e e', thetaFst O O', thetaSnd O O',
    thetaRelFst O O' (CU hU).boundary (SA hP).boundary (SA hQ).boundary (fun _ => Iff.rfl)
      (fun _ => Iff.rfl),
    thetaRelSnd O O' (CU hU).boundary (SA hP).boundary (SA hQ).boundary (fun _ => Iff.rfl)
      (fun _ => Iff.rfl),
    compatible_union hU e e' hc hc', rfl, rfl, framesAlong_fst hU e e',
    framesAlong_snd hU e e', ?_⟩
  intro v w u hv hw hu a'' a b ha hb
  obtain ⟨-, ⟨S1, h1⟩, hvf⟩ := hv
  obtain ⟨-, ⟨S2, h2⟩, hwf⟩ := hw
  obtain ⟨-, ⟨S3, h3⟩, huf⟩ := hu
  let T : Finset ι := S1 ∪ S2 ∪ S3
  have s1 : (↑S1 : Set ι) ⊆ ↑T := Finset.coe_subset.mpr fun i hi =>
    Finset.mem_union_left _ (Finset.mem_union_left _ hi)
  have s2 : (↑S2 : Set ι) ⊆ ↑T := Finset.coe_subset.mpr fun i hi =>
    Finset.mem_union_left _ (Finset.mem_union_right _ hi)
  have s3 : (↑S3 : Set ι) ⊆ ↑T := Finset.coe_subset.mpr fun i hi =>
    Finset.mem_union_right _ hi
  have tA : GA.CoversBy (SA hP) (↑T : Set ι) := fun x => by
    obtain ⟨I, hI, hx⟩ := h1 x
    exact ⟨I, hI.trans s1, hx⟩
  have tB : GA.CoversBy (SA hQ) (↑T : Set ι) := fun x => by
    obtain ⟨I, hI, hx⟩ := h2 x
    exact ⟨I, hI.trans s2, hx⟩
  have tC : GA.CoversBy (CU hU) (↑T : Set ι) := fun x => by
    obtain ⟨I, hI, hx⟩ := h3 x
    exact ⟨I, hI.trans s3, hx⟩
  obtain ⟨hvA, uA, jA, cA, τA, hjA, sqA, hτA, rfl⟩ := hvf T tA
  obtain ⟨hvB, uB, jB, cB, τB, hjB, sqB, hτB, rfl⟩ := hwf T tB
  obtain ⟨hvC, uC, jC, cC, τC, hjC, sqC, hτC, rfl⟩ := huf T tC
  have h' := unitsAt_restrict (CU hU) (↑T : Set ι) hvC R h
  have W := splits_parts hP hQ hU (↑T : Set ι)
  have hloA := GA.UniversalIdent.locallyOrientable_restrict hvA hlo
  have hloB := GA.UniversalIdent.locallyOrientable_restrict hvB hlo'
  have heA := GA.UniversalIdent.compatible_restrict hvA O e hc
  have heB := GA.UniversalIdent.compatible_restrict hvB O' e' hc'
  have pureA : HA.comparison (VA.virtualRel ((SA hP).restrict (↑T : Set ι) hvA) R h') :=
    ImplicitAtlas.Full.XP.cech_purity_proved.2.2 R X _
      (VirtualClass.virtualRel_pure ((SA hP).restrict (↑T : Set ι) hvA) R h' O hloA uA _ heA)
  have pureB : HA.comparison (VA.virtualRel ((SA hQ).restrict (↑T : Set ι) hvB) R h') :=
    ImplicitAtlas.Full.XP.cech_purity_proved.2.2 R Y _
      (VirtualClass.virtualRel_pure ((SA hQ).restrict (↑T : Set ι) hvB) R h' O' hloB uB _ heB)
  have starA := (pieceFst hP hU (↑T : Set ι)).zerothMap_rho hvA hvC O (unionSystem O O')
    (thetaRelFst O O' (CU hU).boundary (SA hP).boundary (SA hQ).boundary (fun _ => Iff.rfl)
      (fun _ => Iff.rfl))
    (fun x => (fiberFst O O' x).toLinearMap)
    (fun U x hx a => fiberFst_openGerm O O' x U hx a.1)
    h' jC uA uC _ _ (pieceSnd hQ hU (↑T : Set ι)) hvB W hloA heA jA hjA hjC
    (framesPiece_fst hP hQ hU (↑T : Set ι) R O O' e e' hvC hvA)
  have starB := (pieceSnd hQ hU (↑T : Set ι)).zerothMap_rho hvB hvC O' (unionSystem O O')
    (thetaRelSnd O O' (CU hU).boundary (SA hP).boundary (SA hQ).boundary (fun _ => Iff.rfl)
      (fun _ => Iff.rfl))
    (fun x => (fiberSnd O O' x).toLinearMap)
    (fun U x hx a => fiberSnd_openGerm O O' x U hx a.1)
    h' jC uB uC _ _ (pieceFst hP hU (↑T : Set ι)) hvA W.symm hloB heB jB hjB hjC
    (framesPiece_snd hP hQ hU (↑T : Set ι) R O O' e e' hvC hvB)
  have trA := (pieceFst hP hU (↑T : Set ι)).transfer hvA hvC (pieceSnd hQ hU (↑T : Set ι)) hvB h'
    O (unionSystem O O') _ jA jC W starA cA cC sqA sqC pureA a'' a ha
  have trB := (pieceSnd hQ hU (↑T : Set ι)).transfer hvB hvC (pieceFst hP hU (↑T : Set ι)) hvA h'
    O' (unionSystem O O') _ jB jC W.symm starB cB cC sqB sqC pureB a'' b hb
  have sum := (pieceFst hP hU (↑T : Set ι)).pushClass_add hvA hvC
    (pieceSnd hQ hU (↑T : Set ι)) hvB h' W (cC.symm a'')
  have eA : cA.symm a = _ := cA.symm_apply_eq.mpr trA.symm
  have eB : cB.symm b = _ := cB.symm_apply_eq.mpr trB.symm
  have tA' : τA = τC := trace_unique _ h' hτA hτC
  have tB' : τB = τC := trace_unique _ h' hτB hτC
  change τC (VA.virtualPushClass ((CU hU).restrict (↑T : Set ι) hvC) R h' (cC.symm a'')) =
    τA (VA.virtualPushClass ((SA hP).restrict (↑T : Set ι) hvA) R h' (cA.symm a)) +
      τB (VA.virtualPushClass ((SA hQ).restrict (↑T : Set ι) hvB) R h' (cB.symm b))
  rw [eA, eB, tA', tB']
  exact (congrArg τC sum).trans (map_add τC _ _)

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union
end
