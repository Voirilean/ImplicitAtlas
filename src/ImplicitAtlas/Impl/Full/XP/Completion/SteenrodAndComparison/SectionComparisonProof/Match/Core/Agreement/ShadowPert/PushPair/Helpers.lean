import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPair.Interface

/-!
# Two elementary facts used in the reduction

* over an empty space every term of the complex (A.9.17) vanishes;
* a global section of a coefficient K-presheaf is constant in the frames on every closed piece of
  a suitable refinement.
-/

open CategoryTheory TopologicalSpace Opposite
open scoped DirectSum
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPair

open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.NervePairingParts

theorem subsingleton_directSum {ι : Type} {β : ι → Type} [∀ i, AddCommMonoid (β i)]
    (h : ∀ i, Subsingleton (β i)) : Subsingleton (⨁ i, β i) :=
  ⟨fun x y => by
    classical
    exact DFinsupp.ext fun i => @Subsingleton.elim _ (h i) _ _⟩

theorem subsingleton_partCech {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [IsEmpty X] (F : HA.CompactModule ℚ X) (P : Pieces X) (n : ℤ) :
    Subsingleton (((partFunctor (RigidCech.singleK F)).obj P).X n) := by
  have h : ∀ p : ℕ, Subsingleton
      ((partSys (RigidCech.singleK F) P).Column p (n - (p : ℤ))) := by
    intro p
    have : IsEmpty {T : Finset (PieceLabel P) // T.card = p + 1} := ⟨fun T => by
      obtain ⟨v, _⟩ := Finset.card_pos.mp (show 0 < T.val.card by rw [T.property]; omega)
      obtain ⟨x, _⟩ := v.nonempty
      exact IsEmpty.false x⟩
    exact ⟨fun a b => funext fun T => isEmptyElim T⟩
  exact subsingleton_directSum h

theorem subsingleton_complex917 {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [IsEmpty X] {F : HA.CompactModule ℚ X} (S : DualSetup F ℚmod) (m : ℤ) :
    Subsingleton ((complex917 S.B S.frames).X m) := by
  have h : ∀ q : ℕ, Subsingleton
      (Hocolim.Column (frameSystem S.B S.frames) q (m + (q : ℤ))) := by
    intro q
    refine subsingleton_directSum fun σ => ?_
    exact subsingleton_partCech (X := X) S.frames.Fpre (S.B.forget (σ 0)) _
  exact subsingleton_directSum h

/-- A global section is constant in the frames on every closed piece of a suitable refinement
of both `P` and the adapted partition. -/
theorem exists_constantRefinement {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {F : HA.CompactModule ℚ X} (S : DualSetup F ℚmod)
    (g : F.obj ⟨Set.univ, isCompact_univ⟩) (P : Pieces X) :
    ∃ P' : S.B.Refines, P ≤ P'.val ∧ ConstantOnPieces S g P' := by
  classical
  choose b hbm hbx using fun x : X => S.B.base.covers x
  let bv : X → ↥S.B.base.parts := fun x => ⟨b x, hbm x⟩
  let Kb : ↥S.B.base.parts → KSet X := fun v => ⟨closure v.val, isClosed_closure.isCompact⟩
  let gr : ∀ v : ↥S.B.base.parts, F.obj (Kb v) := fun v =>
    (F.res ⟨Set.univ, isCompact_univ⟩ (Kb v) (show (Kb v).1 ⊆ Set.univ from Set.subset_univ _)).hom g
  let f : ∀ v : ↥S.B.base.parts, LocallyConstant ↥(Kb v).1 (Fin (S.frames v).rank → ℚ) :=
    fun v => (S.frames v).coord (Kb v) (Set.Subset.refl _) (gr v)
  have hx : ∀ x : X, x ∈ (Kb (bv x)).1 := fun x => subset_closure (hbx x)
  let key : X → Σ v : ↥S.B.base.parts, (Fin (S.frames v).rank → ℚ) := fun x =>
    ⟨bv x, f (bv x) ⟨x, hx x⟩⟩
  have hfin : (Set.range key).Finite := by
    have hsub : Set.range key ⊆ ⋃ v : ↥S.B.base.parts, Sigma.mk v '' Set.range (f v) := by
      rintro _ ⟨x, rfl⟩
      exact Set.mem_iUnion.mpr ⟨bv x, f (bv x) ⟨x, hx x⟩, ⟨⟨x, hx x⟩, rfl⟩, rfl⟩
    have : Finite ↥S.B.base.parts := S.B.base.parts.finite_toSet.to_subtype
    refine Set.Finite.subset (Set.finite_iUnion fun v => ?_) hsub
    have : CompactSpace ↥(Kb v).1 := isCompact_iff_compactSpace.mp (Kb v).2
    exact (f v).range_finite.image _
  let Q : Pieces X :=
    { parts := hfin.toFinset.image fun k => key ⁻¹' {k}
      pairwiseDisjoint := by
        intro E hE E' hE' hne
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hE
        obtain ⟨k', _, rfl⟩ := Finset.mem_image.mp hE'
        refine Disjoint.preimage _ (Set.disjoint_singleton.mpr fun h => hne ?_)
        rw [h]
      covers := fun x =>
        ⟨key ⁻¹' {key x}, Finset.mem_image.mpr ⟨key x, hfin.mem_toFinset.mpr ⟨x, rfl⟩, rfl⟩,
          rfl⟩ }
  have hQ : S.B.base ≤ Q := by
    intro E hE
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hE
    refine ⟨k.1.val, k.1.property, fun x hk => ?_⟩
    have h : key x = k := hk
    rw [← h]
    exact hbx x
  refine ⟨⟨P.commonRefinement Q, le_trans hQ (Pieces.le_commonRefinement_right P Q)⟩,
    Pieces.le_commonRefinement_left P Q, fun v => ?_⟩
  obtain ⟨E, hE, hvE⟩ := Pieces.le_commonRefinement_right P Q v.vertex.val v.vertex.property
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hE
  have hkey : ∀ (z : X) (l : Σ v : ↥S.B.base.parts, (Fin (S.frames v).rank → ℚ)),
      key z = l → ∃ hz : z ∈ (Kb l.1).1, f l.1 ⟨z, hz⟩ = l.2 := by
    rintro z l rfl
    exact ⟨hx z, rfl⟩
  obtain ⟨b0, w0⟩ := k
  -- the closed fibre of `f b0` over `w0` contains the closed piece
  let Z : Set X := Subtype.val '' ((f b0) ⁻¹' {w0})
  have hZ : IsClosed Z :=
    (show IsClosed (Kb b0).1 from isClosed_closure).isClosedMap_subtype_val _
      ((f b0).isLocallyConstant.isClopen_fiber w0).isClosed
  have hcl : closure v.vertex.val ⊆ Z := by
    refine closure_minimal (fun z hz => ?_) hZ
    obtain ⟨hz', h⟩ := hkey z ⟨b0, w0⟩ (hvE hz)
    exact ⟨⟨z, hz'⟩, h, rfl⟩
  have hfib : ∀ (z : X) (hz : z ∈ (pieceFace (X := X) (P.commonRefinement Q) {v}).1),
      ∃ hzb : z ∈ closure b0.val,
        (S.frames b0).fiber z hzb (DR.sectionValue F (pieceFace (P.commonRefinement Q) {v}) z hz
          (faceRes S g ⟨P.commonRefinement Q,
            le_trans hQ (Pieces.le_commonRefinement_right P Q)⟩ {v})) = w0 := by
    intro z hz
    have hzv : z ∈ closure v.vertex.val :=
      (mem_pieceFace _ _ _).mp hz v (Finset.mem_singleton_self v)
    obtain ⟨⟨z', hz'⟩, hfz, hzz⟩ := hcl hzv
    have hzz' : z' = z := hzz
    subst hzz'
    refine ⟨hz', ?_⟩
    have e1 : DR.sectionValue F (pieceFace (P.commonRefinement Q) {v}) z' hz
        (faceRes S g ⟨P.commonRefinement Q,
          le_trans hQ (Pieces.le_commonRefinement_right P Q)⟩ {v}) =
        DR.sectionValue F (Kb b0) z' hz' (gr b0) := by
      unfold faceRes
      simp only [gr]
      rw [DR.Frames.sectionValue_res, DR.Frames.sectionValue_res]
    rw [e1]
    have e2 := (S.frames b0).natural (Kb b0) (DR.pointK z') (Set.singleton_subset_iff.mpr hz')
      (Set.Subset.refl _) (gr b0) ⟨z', rfl⟩
    exact e2.trans hfz
  intro v' x y hxK hyK u w
  obtain ⟨hxb, ex⟩ := hfib x hxK
  obtain ⟨hyb, ey⟩ := hfib y hyK
  have hch : ∀ (z : X) (hzb : z ∈ closure b0.val) (hz' : z ∈ closure v'.val)
      (s : HA.compactStalk F z),
      (S.frames v').fiber z hz' s =
        (S.frames b0).change (S.frames v') z hzb hz' ((S.frames b0).fiber z hzb s) := by
    intro z hzb hz' s
    unfold DR.Frame.change
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [hch x hxb u, hch y hyb w, ex, ey]
  exact LinearEquiv.congr_fun (S.descends b0 v' x y hxb hyb u w) w0

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPair
