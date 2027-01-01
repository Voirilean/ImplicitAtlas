import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchNervePairingParts
import ImplicitAtlas.Impl.Full.DR.DerivedHom.Evaluation
import ImplicitAtlas.Impl.Full.HA.CompactCechComparison.Functoriality

/-!
# Frame-constant partition refinements and empty-boundary helpers

Provides `exists_constantOnPieces` (normal-space separation of locally constant frame fibers),
`subsingleton_complex917` (vanishing of `(A.9.17)` over an empty space), and small compatibility
lemmas used in `NervePairing.lean`.
-/

open CategoryTheory TopologicalSpace Opposite
open scoped DirectSum
open ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Model
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.NervePairingParts

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch

section ConstantPartition

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

private theorem exists_pieceConstantPart {F : HA.CompactModule ℚ X} (S : DualSetup F ℚmod)
    (g : F.obj ⟨Set.univ, isCompact_univ⟩) (v : ↥S.B.base.parts) :
    ∃ Q : Pieces X, ∀ E ∈ Q.parts, ∀ (x y : X), x ∈ closure E → y ∈ closure E →
      ∀ (hx : x ∈ closure v.val) (hy : y ∈ closure v.val),
        (S.frames v).fiber x hx (germAt g x) = (S.frames v).fiber y hy (germAt g y) := by
  classical
  let K : Set X := closure v.val
  have hK : IsClosed K := isClosed_closure
  haveI : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK.isCompact
  let c : LocallyConstant ↥K (Fin (S.frames v).rank → ℚ) :=
    (S.frames v).coord (closureK S v) subset_rfl
      (F.res ⟨Set.univ, isCompact_univ⟩ (closureK S v) (Set.subset_univ _) g)
  let W : Finset (Fin (S.frames v).rank → ℚ) := c.isLocallyConstant.range_finite.toFinset
  let L : (Fin (S.frames v).rank → ℚ) → Set X := fun w => Subtype.val '' (c ⁻¹' {w})
  have hL_cl : ∀ w, IsClosed (L w) := fun w =>
    hK.isClosedMap_subtype_val _ (c.isLocallyConstant.isClopen_fiber w).isClosed
  have hsep : ∀ w ∈ W, ∃ U : Set X, IsOpen U ∧ L w ⊆ U ∧
      Disjoint (closure U) (⋃ w' ∈ W.erase w, L w') := fun w _ => by
    have hM_cl : IsClosed (⋃ w' ∈ W.erase w, L w') :=
      (W.erase w).finite_toSet.isClosed_biUnion fun w' _ => hL_cl w'
    have hdisj : Disjoint (L w) (⋃ w' ∈ W.erase w, L w') :=
      Set.disjoint_left.mpr fun x ⟨y, hy, hyx⟩ hxM => by
        obtain ⟨w', hw', ⟨z, hz, hzy⟩⟩ := Set.mem_iUnion₂.mp hxM
        have hEq : y = z := Subtype.ext (hyx.trans hzy.symm)
        exact (Finset.mem_erase.mp hw').1 (hz.symm.trans (hEq ▸ hy))
    obtain ⟨U, V, hUo, hVo, hLU, hMV, hUV⟩ := normal_separation (hL_cl w) hM_cl hdisj
    refine ⟨U, hUo, hLU, Set.disjoint_left.mpr fun x hxU hxM => ?_⟩
    exact (closure_minimal hUV.subset_compl_right hVo.isClosed_compl) hxU (hMV hxM)
  choose U hUo hLU hUdisj using hsep
  let D : ∀ w ∈ W, Set X := fun w hw =>
    U w hw ∩ ⋂ w' : ↥(W.erase w), (closure (U w'.1 (Finset.mem_of_mem_erase w'.2)))ᶜ
  let D0 : Set X := (⋃ w : ↥W, D w.1 w.2)ᶜ
  have hD_open : ∀ w (hw : w ∈ W), IsOpen (D w hw) := fun w hw => by
    haveI : Finite ↥(W.erase w) := Finset.finite_toSet (W.erase w)
    exact (hUo w hw).inter (isOpen_iInter_of_finite fun _ => isClosed_closure.isOpen_compl)
  let Q : Pieces X :=
    { parts := insert D0 (W.attach.image fun w => D w.1 w.2)
      pairwiseDisjoint := by
        intro E hE G hG hne
        rcases Finset.mem_insert.mp hE with rfl | hE' <;> rcases Finset.mem_insert.mp hG with rfl | hG'
        · exact (hne rfl).elim
        · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hG'
          exact Set.disjoint_left.mpr fun x hx0 hxw => hx0 (Set.mem_iUnion.mpr ⟨w, hxw⟩)
        · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hE'
          exact Set.disjoint_left.mpr fun x hxw hx0 => hx0 (Set.mem_iUnion.mpr ⟨w, hxw⟩)
        · obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp hE'
          obtain ⟨w₂, _, rfl⟩ := Finset.mem_image.mp hG'
          have hw : w₁.1 ≠ w₂.1 := fun h => hne (by cases w₁; cases w₂; dsimp at h; subst h; rfl)
          exact Set.disjoint_left.mpr fun x hx1 hx2 =>
            (Set.mem_iInter.mp hx2.2 ⟨w₁.1, Finset.mem_erase.mpr ⟨hw, w₁.2⟩⟩) (subset_closure hx1.1)
      covers := fun x => by
        by_cases hx : ∃ w : ↥W, x ∈ D w.1 w.2
        · obtain ⟨w, hxw⟩ := hx
          exact ⟨D w.1 w.2, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨w, Finset.mem_attach _ _, rfl⟩), hxw⟩
        · exact ⟨D0, Finset.mem_insert_self _ _, fun h => by
            obtain ⟨w, hxw⟩ := Set.mem_iUnion.mp h; exact hx ⟨w, hxw⟩⟩ }
  refine ⟨Q, fun E hE x y hxE hyE hx hy => ?_⟩
  rw [fiber_germAt, fiber_germAt]
  rcases Finset.mem_insert.mp hE with rfl | hE'
  · exfalso
    have hD0_cl : IsClosed D0 := (isOpen_iUnion fun w : ↥W => hD_open w.1 w.2).isClosed_compl
    rw [hD0_cl.closure_eq] at hxE
    have hmem : c ⟨x, hx⟩ ∈ W := (Set.Finite.mem_toFinset _).mpr ⟨⟨x, hx⟩, rfl⟩
    refine hxE (Set.mem_iUnion.mpr ⟨⟨c ⟨x, hx⟩, hmem⟩, hLU _ hmem ⟨⟨x, hx⟩, rfl, rfl⟩,
      Set.mem_iInter.mpr fun w' hcl =>
        Set.disjoint_left.mp (hUdisj w'.1 (Finset.mem_of_mem_erase w'.2)) hcl
          (Set.mem_iUnion₂.mpr ⟨c ⟨x, hx⟩, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp w'.2).1.symm, hmem⟩,
            ⟨⟨x, hx⟩, rfl, rfl⟩⟩)⟩)
  · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hE'
    have hval : ∀ (z : X) (hz : z ∈ K), z ∈ closure (D w.1 w.2) → c ⟨z, hz⟩ = w.1 := fun z hz hzD => by
      by_contra hne
      have hmem : c ⟨z, hz⟩ ∈ W.erase w.1 :=
        Finset.mem_erase.mpr ⟨hne, (Set.Finite.mem_toFinset _).mpr ⟨⟨z, hz⟩, rfl⟩⟩
      exact Set.disjoint_left.mp (hUdisj w.1 w.2) (closure_mono Set.inter_subset_left hzD)
        (Set.mem_iUnion₂.mpr ⟨c ⟨z, hz⟩, hmem, ⟨⟨z, hz⟩, rfl, rfl⟩⟩)
    exact (hval x hx hxE).trans (hval y hy hyE).symm

/-- Every partition `P` admits a refinement `P'` in `S.B.Refines` on whose closed pieces `g` is
constant in all frames of `S`. -/
theorem exists_constantOnPieces {F : HA.CompactModule ℚ X} (S : DualSetup F ℚmod)
    (g : F.obj ⟨Set.univ, isCompact_univ⟩) (P : Pieces X) :
    ∃ (P' : S.B.Refines), P ≤ P'.val ∧ ConstantOnPieces S g P' := by
  classical
  choose Qv hQv using fun v : ↥S.B.base.parts => exists_pieceConstantPart S g v
  have hfold : ∀ (s : Finset ↥S.B.base.parts), ∃ Q : Pieces X,
      P ≤ Q ∧ S.B.base ≤ Q ∧ ∀ v ∈ s, Qv v ≤ Q := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      exact ⟨P.commonRefinement S.B.base, Pieces.le_commonRefinement_left _ _,
        Pieces.le_commonRefinement_right _ _, fun _ h => (Finset.not_mem_empty _ h).elim⟩
    | @insert a s _ ih =>
      obtain ⟨Q, hPQ, hBQ, hsQ⟩ := ih
      refine ⟨Q.commonRefinement (Qv a),
        hPQ.trans (Pieces.le_commonRefinement_left _ _),
        hBQ.trans (Pieces.le_commonRefinement_left _ _), fun v hv => ?_⟩
      rcases Finset.mem_insert.mp hv with rfl | hvs
      · exact Pieces.le_commonRefinement_right _ _
      · exact (hsQ v hvs).trans (Pieces.le_commonRefinement_left _ _)
  obtain ⟨Q, hPQ, hBQ, hall⟩ := hfold Finset.univ
  refine ⟨⟨Q, hBQ⟩, hPQ, fun u v x y hx hy ux uy => ?_⟩
  obtain ⟨E, hE, hsub⟩ := hall v (Finset.mem_univ v) u.vertex.val u.vertex.2
  have hxv : x ∈ closure E := closure_mono hsub ((mem_pieceFace Q {u} x).mp hx u (Finset.mem_singleton_self _))
  have hyv : y ∈ closure E := closure_mono hsub ((mem_pieceFace Q {u} y).mp hy u (Finset.mem_singleton_self _))
  unfold faceRes
  rw [DR.Frames.sectionValue_res, DR.Frames.sectionValue_res]
  exact hQv v E hE x y hxv hyv ux uy

end ConstantPartition

section EmptyAndCast

/-- On an empty space, `complex917` vanishes in every degree. -/
theorem subsingleton_complex917 {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [IsEmpty Y]
    {F : HA.CompactModule ℚ Y} (B : AdaptedPartition ℚ Y) (a : DR.Frames F B.base) (k : ℤ) :
    Subsingleton ((complex917 B a).X k) := by
  have hcol : ∀ (P : B.Refines) (m : ℤ) (p : ℕ),
      Subsingleton ((partSys (RigidCech.singleK a.Fpre) P.val).Column p (m - (p : ℤ))) :=
    fun P m p => ⟨fun f g => funext fun T => by
      obtain ⟨v, _⟩ := Finset.card_pos.mp (by rw [T.2]; omega)
      exact isEmptyElim v.nonempty.some⟩
  have hpart : ∀ (P : B.Refines) (m : ℤ), Subsingleton ((partCech (RigidCech.singleK a.Fpre) P.val).X m) :=
    fun P m => ⟨fun x y => by
      change (partSys (RigidCech.singleK a.Fpre) P.val).Cochains m at x y
      exact DFinsupp.ext fun p => @Subsingleton.elim _ (hcol P m p) (x p) (y p)⟩
  have hho : ∀ (q : ℕ), Subsingleton (Hocolim.Column (frameSystem B a) q (k + (q : ℤ))) :=
    fun q => ⟨fun x y => DFinsupp.ext fun σ => @Subsingleton.elim _ (hpart (σ 0) _) (x σ) (y σ)⟩
  exact ⟨fun x y => by
    change Hocolim.Cochains (frameSystem B a) k at x y
    exact DFinsupp.ext fun q => @Subsingleton.elim _ (hho q) (x q) (y q)⟩

theorem degreeRead_bChain {P : DR.Cochains ℚ} (d : ℤ)
    (f : DR.HomFamily P (DR.coefficientZero ℚmod) (-d)) (x : P.X (- -d)) :
    DR.degreeRead ℚmod d (f d ((P.XIsoOfEq (neg_neg d)).hom x)) =
      readZero ℚmod (-d) (f (- -d) x) := by
  have gen : ∀ (a : ℤ) (e : a = d) (x : P.X a),
      DR.degreeRead ℚmod d (f d ((P.XIsoOfEq e).hom x)) =
        ((HomologicalComplex.XIsoOfEq (DR.coefficientZero ℚmod) (by omega : a + -d = 0)).hom ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ℚmod).hom).hom (f a x) := by
    rintro _ rfl x; rfl
  exact gen (- -d) (neg_neg d) x

theorem coeffInclusion_comp_eq {X : Type} [TopologicalSpace X]
    {O : GA.OrientationSystem X ℚ} {B₁ B₂ : Set X} (h : B₁ = B₂) :
    HA.KArrow.comp (singleMap (HA.alphaToCompactMap (VA.coeffInclusion O h.symm.subset)))
      (singleMap (HA.alphaToCompactMap (VA.coeffInclusion O h.subset))) =
      HA.KArrow.id (VA.orientationComplex O B₁) := by
  subst h
  have hid : (VA.coeffInclusion O (subset_rfl : B₁ ⊆ B₁) :
      (VA.vanishingOpen O B₁).diagram ⟶ (VA.vanishingOpen O B₁).diagram) = 𝟙 _ := by
    ext U; rfl
  have hid_k : ∀ K : KSet X, (HA.alphaToCompactMap (VA.coeffInclusion O (subset_rfl : B₁ ⊆ B₁))).app (op K) =
      𝟙 ((VA.orientationSections O B₁).obj K) := fun K => by
    change HA.aroundStalkMap (VA.coeffInclusion O (subset_rfl : B₁ ⊆ B₁)) K.1 = 𝟙 _
    rw [hid, HA.aroundStalkMap_id]
  apply HA.KArrow.ext; intro K
  change (HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).map _ ≫
      (HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).map _ = 𝟙 _
  rw [hid_k K]
  let S := HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0
  have h1 : S.map (𝟙 ((VA.orientationSections O B₁).obj K)) = 𝟙 _ := S.map_id _
  change S.map _ ≫ S.map _ = 𝟙 _
  rw [h1]
  exact Category.comp_id _

theorem coeffInclusion_app_cancel {X : Type} [TopologicalSpace X] [CompactSpace X]
    {O : GA.OrientationSystem X ℚ} {B : Set X} (hbd : B = ∅)
    (gen : (VA.orientationSections O (∅ : Set X)).obj (VA.fullSupport X)) :
    ((HA.alphaToCompactMap (VA.coeffInclusion O (Set.empty_subset B))).app (op ⟨Set.univ, isCompact_univ⟩)).hom
      (((HA.alphaToCompactMap (VA.coeffInclusion O (hbd.subset : B ⊆ ∅))).app (op ⟨Set.univ, isCompact_univ⟩)).hom gen) =
      gen := by
  have hcomp : (VA.coeffInclusion O (hbd.subset : B ⊆ ∅) : _ ⟶ _) ≫
      (VA.coeffInclusion O (Set.empty_subset B) : _ ⟶ _) = 𝟙 _ := by ext U; rfl
  have h2 : (HA.alphaToCompactMap (VA.coeffInclusion O (hbd.subset : B ⊆ ∅))).app (op ⟨Set.univ, isCompact_univ⟩) ≫
      (HA.alphaToCompactMap (VA.coeffInclusion O (Set.empty_subset B))).app (op ⟨Set.univ, isCompact_univ⟩) = 𝟙 _ := by
    change HA.aroundStalkMap (VA.coeffInclusion O (hbd.subset : B ⊆ ∅)) Set.univ ≫
      HA.aroundStalkMap (VA.coeffInclusion O (Set.empty_subset B)) Set.univ = 𝟙 _
    rw [← HA.aroundStalkMap_comp, hcomp, HA.aroundStalkMap_id]
  exact congrArg (fun f => f.hom gen) h2

end EmptyAndCast

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch
