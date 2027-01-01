import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairCech.Value
import ImplicitAtlas.Impl.Full.DR.CompactDual.Beta
import ImplicitAtlas.Impl.Full.SA.PullOrientationComp

/-!
# The Čech comparison on the chain of a nerve cocycle
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped DirectSum

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairCech

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.DR.CompactDual
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.NervePairingParts
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.HomotopyPushParts

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable (F : HA.CompactModule ℚ X)

/-! ## Signs -/

theorem pullSign_strictMonoOn {I J : Type} [LinearOrder I] [LinearOrder J] (g : I → J)
    (S : Finset I) (h : StrictMonoOn g S) : pullSign g S = 1 := by
  have h0 : inversions g S = 0 := by
    unfold inversions
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro p hp hq
    rw [Finset.mem_product] at hp
    exact hq.2.not_lt (h hp.1 hp.2 hq.1)
  rw [pullSign, h0, pow_zero]

theorem pullSign_map {I I' J J' : Type} [LinearOrder I] [LinearOrder I'] [LinearOrder J]
    [LinearOrder J'] (g : I → J) (g' : I' → J') (i : I → I') (j : J → J') (hi : StrictMono i)
    (hj : StrictMono j) (e : g' ∘ i = j ∘ g) (S : Finset I) (hg : Set.InjOn g S) :
    pullSign g' (S.image i) = pullSign g S := by
  have h2 : Set.InjOn (j ∘ g) (S : Set I) := hj.injective.comp_injOn hg
  have h1 : Set.InjOn (g' ∘ i) (S : Set I) := by rw [e]; exact h2
  have a := pullSign_composite i g' S h1
  have b := pullSign_composite g j S h2
  rw [e, pullSign_strictMonoOn i S (hi.strictMonoOn _), one_mul] at a
  rw [pullSign_strictMonoOn j _ (hj.strictMonoOn _), mul_one] at b
  rw [← a, b]

theorem faceSign_image {I J : Type} [LinearOrder I] [LinearOrder J] (f : I → J)
    (hf : StrictMono f) (S : Finset I) (a : I) (T : Finset J) (hT : T = S.image f) :
    faceSign ℚ T (f a) = (-1 : ℚ) ^ (S.filter (fun b => b < a)).card := by
  subst hT
  unfold faceSign
  congr 1
  rw [Finset.filter_image, Finset.card_image_of_injective _ hf.injective]
  congr 1
  ext b
  simp only [Finset.mem_filter, hf.lt_iff_lt]

/-! ## The nerve cycle condition -/

theorem nerve_cycle (P : Pieces X) (d : ℕ) (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ)
    (hc : c ∘ₗ nerveBoundary ℚ P d = 0) (V : Finset (PieceLabel P)) (hV : V.card = d + 1 + 1)
    (x : X) (hx : x ∈ (pieceFace P V).1) :
    ∑ a : ↥V, ((-1 : ℚ) ^ (V.filter (fun b => b < a.val)).card) *
      c (Finsupp.single (nerveFace P (p := d) ⟨V.erase a.val, by
          rw [Finset.card_erase_of_mem a.2, hV]; omega⟩ x
        (pieceFace_mono P _ _ (Finset.erase_subset _ _) hx)) 1) = 0 := by
  letI := nerveOrder P
  have h := LinearMap.congr_fun hc (Finsupp.single (nerveFace P (p := d + 1) ⟨V, hV⟩ x hx) 1)
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at h
  unfold nerveBoundary at h
  rw [Finsupp.linearCombination_single, one_smul, map_sum] at h
  refine Eq.trans ?_ h
  refine Fintype.sum_bijective (fun a : ↥V => (⟨a.val.vertex, Finset.mem_image_of_mem _ a.2⟩ :
      ↥(nerveFace P (p := d + 1) ⟨V, hV⟩ x hx).val)) ⟨?_, ?_⟩ _ _ (fun a => ?_)
  · intro a b hab
    exact Subtype.ext (PieceLabel.vertex_injective (congrArg Subtype.val hab))
  · rintro ⟨v, hv⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨⟨w, hw⟩, rfl⟩
  · have e1 : nerveDelete (nerveFace P (p := d + 1) ⟨V, hV⟩ x hx)
        ⟨a.val.vertex, Finset.mem_image_of_mem _ a.2⟩ =
        nerveFace P (p := d) ⟨V.erase a.val, by
          rw [Finset.card_erase_of_mem a.2, hV]; omega⟩ x
          (pieceFace_mono P _ _ (Finset.erase_subset _ _) hx) :=
      Subtype.ext (Finset.image_erase PieceLabel.vertex_injective V a.val).symm
    have e2 : faceSign ℚ (nerveFace P (p := d + 1) ⟨V, hV⟩ x hx).val a.val.vertex =
        (-1 : ℚ) ^ (V.filter (fun b => b < a.val)).card :=
      @faceSign_image (PieceLabel P) ↥P.parts _ (nerveOrder P) PieceLabel.vertex
        (fun _ _ h => h) V a.val _ (by
          unfold nerveFace
          convert rfl)
    have e3 : ∀ (G : nerveFaces P d) (s : ℚ),
        c (Finsupp.single G s) = s * c (Finsupp.single G 1) := by
      intro G s
      rw [← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    change _ = c (Finsupp.single (nerveDelete (nerveFace P (p := d + 1) ⟨V, hV⟩ x hx)
      ⟨a.val.vertex, Finset.mem_image_of_mem _ a.2⟩)
      (faceSign ℚ (nerveFace P (p := d + 1) ⟨V, hV⟩ x hx).val a.val.vertex))
    rw [e1, e2]
    exact (e3 _ _).symm

/-! ## Values on the faces of one partition -/

open Classical in
/-- The value of `c` on the nerve simplex of `d + 1` pieces, zero if they do not meet. -/
def nval (P : Pieces X) (d : ℕ) (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ)
    (T : {T : Finset (PieceLabel P) // T.card = d + 1}) : ℚ :=
  if h : ∃ x : X, x ∈ (pieceFace P T.val).1 then
    c (Finsupp.single (nerveFace P T h.choose h.choose_spec) 1) else 0

theorem nval_eq (P : Pieces X) (d : ℕ) (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ)
    (T : {T : Finset (PieceLabel P) // T.card = d + 1}) (y : X) (hy : y ∈ (pieceFace P T.val).1) :
    nval P d c T = c (Finsupp.single (nerveFace P T y hy) 1) := by
  unfold nval
  rw [dif_pos (⟨y, hy⟩ : ∃ x : X, x ∈ (pieceFace P T.val).1)]
  rfl

attribute [local irreducible] nval

theorem cast_zero_of {B : ℤ → Type} [∀ i, Zero (B i)] {i j : ℤ} (e : i = j) :
    cast (congrArg B e) (0 : B i) = 0 := by
  subst e
  rfl

set_option maxHeartbeats 2000000 in
/-- The thickened cochain of a nerve cocycle times a global section is a cocycle. -/
theorem thick_cocycle (hF : DR.finiteLocalSheaf F) (a : SA.Thickening X)
    (hne : ∀ T : Finset (PieceLabel a.base), (thickFace a T).1.Nonempty →
      (pieceFace a.base T).1.Nonempty)
    (g : F.obj ⟨Set.univ, isCompact_univ⟩) (d : ℕ) (c : NerveGroup ℚ a.base d →ₗ[ℚ] ℚ)
    (hc : c ∘ₗ nerveBoundary ℚ a.base d = 0) (m : ℤ) (hm : m - (d : ℤ) = 0) :
    (faceSys (RigidCech.singleK F) (thickFace a) (thickFace_mono a)).total.d m (m + 1)
      (elem F (thickFace a) (thickFace_mono a) d m hm (fun T => nval a.base d c T •
        (F.res ⟨Set.univ, isCompact_univ⟩ (thickFace a T.val) (Set.subset_univ _)).hom g)) = 0 := by
  rw [FaceSystem.total_d]
  change (faceSys (RigidCech.singleK F) (thickFace a) (thickFace_mono a)).cechD m _ = 0
  unfold elem
  rw [LinearMap.comp_apply, FaceSystem.cechD_lof]
  have hv : ∀ x : (faceSys (RigidCech.singleK F) (thickFace a) (thickFace_mono a)).Column d
      (m - d), (faceSys (RigidCech.singleK F) (thickFace a) (thickFace_mono a)).vertical d (m - d)
      (m + 1 - d) x = 0 := by
    intro x
    funext T
    rw [FaceSystem.vertical_apply]
    have h0 : ((faceSys (RigidCech.singleK F) (thickFace a) (thickFace_mono a)).obj T.val).d
        (m - d) (m + 1 - d) = 0 := HomologicalComplex.single_obj_d _ _ _ _ _
    rw [h0, Pi.zero_apply]
    exact smul_zero _
  have hh : ∀ x : (faceSys (RigidCech.singleK F) (thickFace a) (thickFace_mono a)).Column d
      (m - d), (∀ T, x T = ofSec F (thickFace a T.val) (m - d) hm (nval a.base d c T •
        (F.res ⟨Set.univ, isCompact_univ⟩ (thickFace a T.val) (Set.subset_univ _)).hom g)) →
      (faceSys (RigidCech.singleK F) (thickFace a) (thickFace_mono a)).horizontal d (m - d)
        x = 0 := by
    intro x hX
    funext T
    rw [FaceSystem.horizontal_apply, Pi.zero_apply]
    by_cases hT : (thickFace a T.val).1 = ∅
    · exact singleK_empty F hF _ hT _ _
    obtain ⟨y, hy⟩ := hne T.val (Set.nonempty_iff_ne_empty.mpr hT)
    have key : ∀ a' : ↥T.val,
        (((faceSys (RigidCech.singleK F) (thickFace a) (thickFace_mono a)).map
          (T.val.erase a'.val) T.val (Finset.erase_subset _ _)).f (m - d)).hom
          (x ⟨T.val.erase a'.val, by rw [Finset.card_erase_of_mem a'.2, T.property]; omega⟩) =
        nval a.base d c ⟨T.val.erase a'.val, by
            rw [Finset.card_erase_of_mem a'.2, T.property]; omega⟩ •
          ofSec F (thickFace a T.val) (m - d) hm
            ((F.res ⟨Set.univ, isCompact_univ⟩ (thickFace a T.val) (Set.subset_univ _)).hom g) := by
      intro a'
      rw [hX]
      change (((RigidCech.singleK F).res (thickFace a (T.val.erase a'.val)) (thickFace a T.val)
        (thickFace_mono a _ _ (Finset.erase_subset _ _))).f (m - d)).hom
          (ofSec F _ (m - d) hm (nval a.base d c _ •
            (F.res ⟨Set.univ, isCompact_univ⟩ (thickFace a (T.val.erase a'.val))
              (Set.subset_univ _)).hom g)) = _
      rw [ofSec_res, map_smul, secRes_comp, map_smul]
    have hsum : ∑ a' : ↥T.val, ((-1 : ℚ) ^ (T.val.filter (fun b => b < a'.val)).card) *
        nval a.base d c ⟨T.val.erase a'.val, by
          rw [Finset.card_erase_of_mem a'.2, T.property]; omega⟩ = 0 := by
      have h := nerve_cycle a.base d c hc T.val T.property y hy
      refine Eq.trans (Finset.sum_congr rfl (fun a' _ => ?_)) h
      exact congrArg _ (nval_eq a.base d c _ y
        (pieceFace_mono a.base _ _ (Finset.erase_subset _ _) hy))
    refine Eq.trans (Finset.sum_congr rfl (fun a' _ => ?_))
      ((Finset.sum_smul (s := Finset.univ) (f := fun a' : ↥T.val =>
        ((-1 : ℚ) ^ (T.val.filter (fun b => b < a'.val)).card) *
          nval a.base d c ⟨T.val.erase a'.val, by
            rw [Finset.card_erase_of_mem a'.2, T.property]; omega⟩)
        (x := ofSec F (thickFace a T.val) (m - d) hm
          ((F.res ⟨Set.univ, isCompact_univ⟩ (thickFace a T.val) (Set.subset_univ _)).hom g))).symm.trans
        (by rw [hsum, zero_smul]))
    rw [key a', smul_smul]
  refine (congrArg₂ (· + ·) ((congrArg _ ?_).trans (map_zero _))
    ((congrArg _ (hv _)).trans (map_zero _))).trans (add_zero _)
  rw [FaceSystem.hStep_apply]
  refine (congrArg (cast _) (hh _ (fun _ => rfl))).trans (cast_zero_of (B := fun i =>
    (faceSys (RigidCech.singleK F) (thickFace a) (thickFace_mono a)).Column (d + 1) i)
    (show m - (d : ℤ) = m + 1 - ((d + 1 : ℕ) : ℤ) by push_cast; ring))

/-! ## The degenerate case -/

theorem compact_homology_empty (hF : DR.finiteLocalSheaf F) (hX : IsEmpty X) {m : ℕ}
    (C : CompactCover X m) (q : ℤ)
    (h : (HA.CompactCech.compactTotal C (RigidCech.singleK F)).homology q) : h = 0 := by
  obtain ⟨z, rfl⟩ := Gamma.homologyπ_surjective
    (C := HA.CompactCech.compactTotal C (RigidCech.singleK F)) q h
  have hz : z = 0 := by
    apply (ModuleCat.mono_iff_injective
      ((HA.CompactCech.compactTotal C (RigidCech.singleK F)).iCycles q)).1 inferInstance
    rw [map_zero]
    change (show HA.CompactCech.CechGraded C (RigidCech.singleK F) q from
      (HA.CompactCech.compactTotal C (RigidCech.singleK F)).iCycles q z) = 0
    funext p T
    exact singleK_empty F hF _ (Set.eq_empty_of_isEmpty _) _ _
  rw [hz, map_zero]

/-! ## The value -/

theorem hmap_comp {C D E : CochainComplex (ModuleCat.{0} ℚ) ℤ} (f : C ⟶ D) (g : D ⟶ E) (i : ℤ)
    (z : C.homology i) :
    HomologicalComplex.homologyMap (f ≫ g) i z =
      HomologicalComplex.homologyMap g i (HomologicalComplex.homologyMap f i z) := by
  rw [HomologicalComplex.homologyMap_comp]
  rfl

set_option maxHeartbeats 4000000 in
theorem kappa_bChain (hF : DR.finiteLocalSheaf F) (S : DualSetup F ℚmod)
    (lam : complex917 S.B S.frames ⟶ thickColim (RigidCech.singleK F))
    (hlam : IsResolution S lam) (g : F.obj ⟨Set.univ, isCompact_univ⟩) (d : ℕ) (P : Pieces X)
    (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ) (hc : c ∘ₗ nerveBoundary ℚ P d = 0) (P' : S.B.Refines)
    (hP : P ≤ P'.val) (hsec : ConstantOnPieces S g P')
    (x : (HA.CompactCech.compactTotal (nerveCover P)
      (HA.CompactCech.moduleKComplex F)).cycles (d : ℤ))
    (hx : NerveRepresents P F g d c (d : ℤ) rfl
      (((HA.CompactCech.compactTotal (nerveCover P)
        (HA.CompactCech.moduleKComplex F)).iCycles (d : ℤ)).hom x))
    (zb : (complex917 S.B S.frames).cycles (d : ℤ))
    (hz : (complex917 S.B S.frames).iCycles (d : ℤ) zb = bChain S g d P c P' hP hsec) :
    kappa (RigidCech.singleK F) (d : ℤ)
        ((HomologicalComplex.homologyMap (lam ≫ alpha (RigidCech.singleK F)) (d : ℤ)).hom
          (((complex917 S.B S.frames).homologyπ (d : ℤ)).hom zb)) =
      nerveCechClass P (HA.CompactCech.moduleKComplex F) (d : ℤ) x := by
  by_cases hX : IsEmpty X
  · have h2 : nerveCechClass P (HA.CompactCech.moduleKComplex F) (d : ℤ) x = 0 := by
      unfold nerveCechClass
      have h0 : (HA.CompactCech.compactTotal (nerveCover P)
          (HA.CompactCech.moduleKComplex F)).homologyπ (d : ℤ) x = 0 :=
        compact_homology_empty F hF hX (nerveCover P) (d : ℤ) _
      rw [h0, map_zero, map_zero]
    rw [h2]
    obtain ⟨V, z, e⟩ := homology_exists_rep (RigidCech.singleK F) (d : ℤ)
      ((HomologicalComplex.homologyMap (lam ≫ alpha (RigidCech.singleK F)) (d : ℤ)).hom
        (((complex917 S.B S.frames).homologyπ (d : ℤ)).hom zb))
    rw [← e, kappa_rep (RigidCech.singleK F) (d : ℤ) (canonData V) z, repMap_apply]
    have h0 := compact_homology_empty F hF hX (canonData V).C (d : ℤ)
      (HomologicalComplex.homologyMap (pullC (RigidCech.singleK F) (canonData V).C V
        (canonData V).f (canonData V).sub) (d : ℤ) z)
    rw [h0, map_zero, map_zero]
  rw [not_isEmpty_iff] at hX
  obtain ⟨x0⟩ := hX
  obtain ⟨U, hsub, -, hW⟩ := Beta.exists_shrink
    (X := X) ⟨P, fun _ => ⊤, fun v => Set.subset_univ _⟩
    (fun T => open Classical in if (pieceFace P T).1.Nonempty then Set.univ else ∅)
    (fun T => by dsimp only; split_ifs <;> simp)
    (fun T => by
      dsimp only
      split_ifs with h
      · exact Set.subset_univ _
      · exact (Set.not_nonempty_iff_eq_empty.mp h).subset)
  let a : SA.Thickening X := ⟨P, U, hsub⟩
  have hne : ∀ T : Finset (PieceLabel a.base), (thickFace a T).1.Nonempty →
      (pieceFace a.base T).1.Nonempty := by
    rintro T ⟨y, hy⟩
    by_contra h
    have h' := hW T hy
    rw [if_neg (show ¬ (pieceFace P T).1.Nonempty from h)] at h'
    exact h'
  let v' : (T : {T : Finset (PieceLabel P) // T.card = d + 1}) → F.obj (thickFace a T.val) :=
    fun T => nval P d c T •
      (F.res ⟨Set.univ, isCompact_univ⟩ (thickFace a T.val) (Set.subset_univ _)).hom g
  let vP : (T : {T : Finset (PieceLabel P) // T.card = d + 1}) → F.obj (pieceFace P T.val) :=
    fun T => nval P d c T •
      (F.res ⟨Set.univ, isCompact_univ⟩ (pieceFace P T.val) (Set.subset_univ _)).hom g
  let vP' : (T : {T : Finset (PieceLabel P'.val) // T.card = d + 1}) →
      F.obj (pieceFace P'.val T.val) :=
    fun T => faceValue S P P' hP d c T • faceRes S g P' T.val
  let w := elem F (thickFace a) (thickFace_mono a) d (d : ℤ) (sub_self _) v'
  have hdw : (thickCech (RigidCech.singleK F) a).d (d : ℤ) ((d : ℤ) + 1) w = 0 :=
    thick_cocycle F hF a hne g d c hc (d : ℤ) (sub_self _)
  -- `γ` on the chain
  have hL0 : ((gamma S.B S.frames).f (- -(d : ℤ))).hom (bRaw S g d P c P' hP hsec) =
      ((partIn (RigidCech.singleK F) P'.val).f (- -(d : ℤ))).hom
        (elem F (pieceFace P'.val) (pieceFace_mono P'.val) d (- -(d : ℤ)) (by omega) vP') := by
    letI : Fintype (PieceLabel P'.val) := Fintype.ofFinite _
    unfold bRaw
    rw [map_sum]
    refine (Finset.sum_congr rfl (fun T _ => gamma_gen F S.frames d (-(d : ℤ)) (by simp)
      (by omega) (OrderHom.const (Fin 1) P') T _)).trans ?_
    refine Eq.trans ?_ (congrArg (fun y => ((partIn (RigidCech.singleK F) P'.val).f
      (- -(d : ℤ))).hom (elem F (pieceFace P'.val) (pieceFace_mono P'.val) d (- -(d : ℤ))
        (by omega) y)) (Finset.univ_sum_single vP'))
    dsimp only
    rw [map_sum, map_sum]
    rfl
  have hL : ((gamma S.B S.frames).f (d : ℤ)).hom (bChain S g d P c P' hP hsec) =
      ((partIn (RigidCech.singleK F) P'.val).f (d : ℤ)).hom
        (elem F (pieceFace P'.val) (pieceFace_mono P'.val) d (d : ℤ) (sub_self _) vP') := by
    unfold bChain
    refine (chain_xiso (gamma S.B S.frames) (neg_neg (d : ℤ)) _).trans ?_
    rw [hL0]
    refine (chain_xiso (partIn (RigidCech.singleK F) P'.val) (neg_neg (d : ℤ)) _).symm.trans ?_
    exact congrArg ((partIn (RigidCech.singleK F) P'.val).f (d : ℤ)).hom
      (elem_transport F (pieceFace P'.val) (pieceFace_mono P'.val) d (neg_neg (d : ℤ)) _ _ vP')
  -- `β` on the thickened cochain
  have hbeta : ((betaDatum (RigidCech.singleK F) a).pullback.f (d : ℤ)).hom w =
      elem F (pieceFace P) (pieceFace_mono P) d (d : ℤ) (sub_self _) vP := by
    refine elem_pullback F (thickFace a) (thickFace_mono a) (pieceFace a.base)
      (pieceFace_mono a.base) id (piece_thick a) d (d : ℤ) (sub_self _) v' vP (fun T => ?_)
    have e : (T.val.image id).card = d + 1 := by rw [Finset.image_id]; exact T.property
    rw [dif_pos e, pullSign_identity, one_smul]
    have key : ∀ (U' : {U' : Finset (PieceLabel P) // U'.card = d + 1})
        (h' : (pieceFace P T.val).1 ⊆ (thickFace a U'.val).1), U' = T →
        (F.res (thickFace a U'.val) (pieceFace P T.val) h').hom (v' U') = vP T := by
      rintro U' h' rfl
      change (F.res (thickFace a U'.val) (pieceFace P U'.val) h').hom (nval P d c U' •
        (F.res ⟨Set.univ, isCompact_univ⟩ (thickFace a U'.val) (Set.subset_univ _)).hom g) = _
      rw [map_smul, secRes_comp]
    exact (key ⟨_, e⟩ _ (Subtype.ext Finset.image_id)).symm
  have hstep : ((partStep (RigidCech.singleK F) hP).f (d : ℤ)).hom
      (elem F (pieceFace P) (pieceFace_mono P) d (d : ℤ) (sub_self _) vP) =
      elem F (pieceFace P'.val) (pieceFace_mono P'.val) d (d : ℤ) (sub_self _) vP' := by
    refine elem_pullback F (pieceFace P) (pieceFace_mono P) (pieceFace P'.val)
      (pieceFace_mono P'.val) (PieceLabel.coarse hP) (pieceFace_coarse hP) d (d : ℤ) (sub_self _)
      vP vP' (fun T => ?_)
    by_cases hT : (pieceFace P'.val T.val).1 = ∅
    · haveI := obj_empty F hF _ hT
      exact Subsingleton.elim _ _
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hT
    letI := nerveOrder P
    letI := nerveOrder P'.val
    have hfv : faceValue S P P' hP d c T = c (nerveMap ℚ (NerveArrow.refine hP) d
        (Finsupp.single (nerveFace P'.val T y hy) 1)) := by
      unfold faceValue
      rw [dif_pos (⟨y, hy⟩ : ∃ x : X, x ∈ (pieceFace P'.val T.val).1)]
      rfl
    have himg : (T.val.image (PieceLabel.coarse hP)).image PieceLabel.vertex =
        (T.val.image PieceLabel.vertex).image (Pieces.coarseOf hP) := by
      rw [Finset.image_image, Finset.image_image]
      rfl
    have hcard : (T.val.image (PieceLabel.coarse hP)).card =
        ((T.val.image PieceLabel.vertex).image (Pieces.coarseOf hP)).card := by
      rw [← himg, Finset.card_image_of_injective _ PieceLabel.vertex_injective]
    have hTv : (T.val.image PieceLabel.vertex).card = d + 1 := by
      rw [Finset.card_image_of_injective _ PieceLabel.vertex_injective, T.property]
    have hinj : Set.InjOn (NerveArrow.refine hP).vertex (nerveFace P'.val T y hy).val ↔
        (T.val.image (PieceLabel.coarse hP)).card = d + 1 := by
      change Set.InjOn (Pieces.coarseOf hP) (T.val.image PieceLabel.vertex : Finset _) ↔ _
      rw [← Finset.card_image_iff, hcard, hTv]
    change faceValue S P P' hP d c T • faceRes S g P' T.val = _
    rw [hfv]
    unfold SA.nerveMap
    rw [Finsupp.linearCombination_single, one_smul]
    by_cases h1 : Set.InjOn (NerveArrow.refine hP).vertex (nerveFace P'.val T y hy).val
    · have e := hinj.mp h1
      rw [dif_pos h1, dif_pos e]
      have hcoarse : Set.InjOn (PieceLabel.coarse hP) (T.val : Set (PieceLabel P'.val)) :=
        Finset.card_image_iff.mp (e.trans T.property.symm)
      have hs : pullSign (NerveArrow.refine hP).vertex (nerveFace P'.val T y hy).val =
          pullSign (PieceLabel.coarse hP) T.val :=
        pullSign_map (PieceLabel.coarse hP) (Pieces.coarseOf hP) PieceLabel.vertex
          PieceLabel.vertex (fun _ _ h => h) (fun _ _ h => h) rfl T.val hcoarse
      have hy' : y ∈ (pieceFace P (T.val.image (PieceLabel.coarse hP))).1 :=
        pieceFace_coarse hP T.val hy
      have hface : (NerveArrow.refine hP).imageFace (nerveFace P'.val T y hy) h1 =
          nerveFace P (p := d) ⟨T.val.image (PieceLabel.coarse hP), e⟩ y hy' :=
        Subtype.ext himg.symm
      have e3 : ∀ (G : nerveFaces P d) (s : ℚ),
          c (Finsupp.single G s) = s * c (Finsupp.single G 1) := by
        intro G s
        rw [← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hface, e3, ← nval_eq P d c ⟨_, e⟩ y hy', hs]
      change _ = pullSign (PieceLabel.coarse hP) T.val •
        (F.res (pieceFace P (T.val.image (PieceLabel.coarse hP))) (pieceFace P'.val T.val)
          (pieceFace_coarse hP T.val)).hom (nval P d c ⟨_, e⟩ •
          (F.res ⟨Set.univ, isCompact_univ⟩ (pieceFace P (T.val.image (PieceLabel.coarse hP)))
            (Set.subset_univ _)).hom g)
      rw [map_smul, secRes_comp, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
      rfl
    · have e := mt hinj.mpr h1
      rw [dif_neg h1, dif_neg e, map_zero, zero_smul]
  have h4 : ((gamma S.B S.frames).f (d : ℤ)).hom (bChain S g d P c P' hP hsec) =
      ((thickIn (RigidCech.singleK F) a ≫ beta (RigidCech.singleK F)).f (d : ℤ)).hom w := by
    rw [hL, thickIn_beta, HomologicalComplex.comp_f, ModuleCat.comp_apply]
    refine Eq.trans ?_ (congrArg ((partIn (RigidCech.singleK F) P).f (d : ℤ)).hom hbeta).symm
    refine Eq.trans ?_ (congrArg (fun k : partCech (RigidCech.singleK F) P ⟶
        partColim (RigidCech.singleK F) => (k.f (d : ℤ)).hom
          (elem F (pieceFace P) (pieceFace_mono P) d (d : ℤ) (sub_self _) vP))
      (partStep_in (RigidCech.singleK F) hP))
    exact (congrArg ((partIn (RigidCech.singleK F) P'.val).f (d : ℤ)).hom hstep).symm
  -- from the chain level to homology
  obtain ⟨wt, hwt⟩ := Gamma.exists_cycle (C := thickCech (RigidCech.singleK F) a) (d : ℤ) w hdw
  have h5 : HomologicalComplex.cyclesMap (gamma S.B S.frames) (d : ℤ) zb =
      HomologicalComplex.cyclesMap (thickIn (RigidCech.singleK F) a ≫ beta (RigidCech.singleK F))
        (d : ℤ) wt := by
    apply (ModuleCat.mono_iff_injective
      ((partColim (RigidCech.singleK F)).iCycles (d : ℤ))).1 inferInstance
    rw [Gamma.iCycles_map, Gamma.iCycles_map, hz, hwt]
    exact h4
  have h6 : HomologicalComplex.homologyMap (lam ≫ beta (RigidCech.singleK F)) (d : ℤ)
        ((complex917 S.B S.frames).homologyπ (d : ℤ) zb) =
      HomologicalComplex.homologyMap (gamma S.B S.frames) (d : ℤ)
        ((complex917 S.B S.frames).homologyπ (d : ℤ) zb) := by
    obtain ⟨h, hh⟩ := hlam
    rw [Gamma.map_homologyπ, Gamma.map_homologyπ, ← sub_eq_zero, ← map_sub,
      Gamma.homologyπ_eq_zero_iff]
    refine ⟨h (d : ℤ) ((d : ℤ) - 1) ((complex917 S.B S.frames).iCycles (d : ℤ) zb), ?_⟩
    have := hh (d : ℤ) ((complex917 S.B S.frames).iCycles (d : ℤ) zb)
    rw [Gamma.d_iCycles_apply, map_zero, add_zero] at this
    rw [map_sub, Gamma.iCycles_map, Gamma.iCycles_map]
    exact this.symm
  have h7 : HomologicalComplex.homologyMap lam (d : ℤ)
        ((complex917 S.B S.frames).homologyπ (d : ℤ) zb) =
      HomologicalComplex.homologyMap (thickIn (RigidCech.singleK F) a) (d : ℤ)
        ((thickCech (RigidCech.singleK F) a).homologyπ (d : ℤ) wt) := by
    apply (Beta.proved F hF (d : ℤ)).1
    rw [← hmap_comp, ← hmap_comp, h6, Gamma.map_homologyπ, Gamma.map_homologyπ, h5]
  have h8 : HomologicalComplex.homologyMap (lam ≫ alpha (RigidCech.singleK F)) (d : ℤ)
        ((complex917 S.B S.frames).homologyπ (d : ℤ) zb) =
      HomologicalComplex.homologyMap (RigidCech.kCechIn (RigidCech.singleK F) (thickCover a))
        (d : ℤ) (HomologicalComplex.homologyMap
          (alphaDatum (RigidCech.singleK F) a (thickCover a) le_rfl).pullback (d : ℤ)
          ((thickCech (RigidCech.singleK F) a).homologyπ (d : ℤ) wt)) := by
    rw [hmap_comp, h7, ← hmap_comp, thickIn_alpha]
    exact hmap_comp _ _ _ _
  -- the compact cover of the nerve computes the comparison
  let f : Fin P.parts.card → RigidIndex X := fun j =>
    open Classical in if h : (nerveEnum P j).val.Nonempty then h.choose else x0
  have hf : ∀ j, ∀ h : (nerveEnum P j).val.Nonempty,
      (PieceLabel.of P (f j)).vertex = nerveEnum P j := by
    intro j h
    have hm : f j ∈ (nerveEnum P j).val := by
      simp only [f, dif_pos h]
      exact h.choose_spec
    exact congrArg PieceLabel.vertex
      (PieceLabel.eq_of_mem (w := ⟨nerveEnum P j, h⟩) (PieceLabel.mem_of P (f j)) hm)
  have hfsub : ∀ j, ((nerveCover P).piece j).1 ⊆ closure ((thickCover a).U (f j)) := by
    intro j y hy
    change y ∈ closure (nerveEnum P j).val at hy
    have h : (nerveEnum P j).val.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, closure_empty] at hy
      exact hy
    change y ∈ closure (U (PieceLabel.of P (f j)) : Set X)
    have h1 := a.sub (PieceLabel.of P (f j))
    change closure (PieceLabel.of P (f j)).vertex.val ⊆ _ at h1
    rw [hf j h] at h1
    exact subset_closure (h1 hy)
  let pd : PullData (thickCover a) := ⟨P.parts.card, nerveCover P, f, hfsub⟩
  rw [h8, kappa_rep (RigidCech.singleK F) (d : ℤ) pd, repMap_apply]
  unfold nerveCechClass
  refine congrArg (fun z => (HA.CompactCech.refinementRelations (HA.CompactCech.moduleKComplex F)
    (d : ℤ)).mkQ (HA.CompactCech.coverIn (HA.CompactCech.moduleKComplex F) (d : ℤ)
      (nerveCover P) z)) ?_
  change HomologicalComplex.homologyMap (pullC (RigidCech.singleK F) (nerveCover P)
      (thickCover a) f hfsub) (d : ℤ)
    (HomologicalComplex.homologyMap
      (alphaDatum (RigidCech.singleK F) a (thickCover a) le_rfl).pullback (d : ℤ)
      ((thickCech (RigidCech.singleK F) a).homologyπ (d : ℤ) wt)) =
    (HA.CompactCech.compactTotal (nerveCover P) (RigidCech.singleK F)).homologyπ (d : ℤ) x
  refine (hmap_comp _ _ _ _).symm.trans ?_
  refine (Gamma.map_homologyπ _ _ _).trans ?_
  refine congrArg ((HA.CompactCech.compactTotal (nerveCover P)
    (RigidCech.singleK F)).homologyπ (d : ℤ)) ?_
  apply (ModuleCat.mono_iff_injective ((HA.CompactCech.compactTotal (nerveCover P)
    (RigidCech.singleK F)).iCycles (d : ℤ))).1 inferInstance
  rw [Gamma.iCycles_map]
  erw [hwt]
  -- compare the components
  let gc : Fin P.parts.card → PieceLabel P := rigidPiece P ∘ f
  have hgc : ∀ T : Finset (Fin P.parts.card),
      ((nerveCover P).overlap T).1 ⊆ (thickFace a (T.image gc)).1 := by
    intro T y hy
    refine (mem_thickFace a _ y).mpr fun v hv => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have h1 := overlap_sub_rigid (nerveCover P) (thickCover a) f hfsub T hy
    exact h1 (f i) (Finset.mem_image_of_mem f hi)
  have hcomp : (alphaDatum (RigidCech.singleK F) a (thickCover a) le_rfl).pullback ≫
      pull (RigidCech.singleK F) (nerveCover P) (thickCover a) f hfsub =
      (faceDatum (RigidCech.singleK F) (thickFace a) (thickFace_mono a) (nerveCover P).overlap
        (fun _ _ h => (nerveCover P).overlap_antitone h) gc hgc).pullback :=
    faceDatum_comp _ _ _ _ _ _ _ f (rigidPiece a.base) gc rfl _ _ _
  let s : (T : {T : Finset (Fin P.parts.card) // T.card = d + 1}) →
      F.obj ((nerveCover P).overlap T.val) := fun T =>
    if e : (T.val.image gc).card = d + 1 then
      pullSign gc T.val • (F.res (thickFace a (T.val.image gc)) ((nerveCover P).overlap T.val)
        (hgc T.val)).hom (v' ⟨_, e⟩) else 0
  have hs : ((faceDatum (RigidCech.singleK F) (thickFace a) (thickFace_mono a)
        (nerveCover P).overlap (fun _ _ h => (nerveCover P).overlap_antitone h) gc hgc).pullback.f
        (d : ℤ)).hom w =
      elem F (nerveCover P).overlap (fun _ _ h => (nerveCover P).overlap_antitone h) d (d : ℤ)
        (sub_self _) s :=
    elem_pullback F (thickFace a) (thickFace_mono a) (nerveCover P).overlap
      (fun _ _ h => (nerveCover P).overlap_antitone h) gc hgc d (d : ℤ) (sub_self _) v' s
      (fun _ => rfl)
  have hsplit : ((pullC (RigidCech.singleK F) (nerveCover P) (thickCover a) f hfsub).f
        (d : ℤ)).hom (((alphaDatum (RigidCech.singleK F) a (thickCover a) le_rfl).pullback.f
        (d : ℤ)).hom w) =
      ((toC (RigidCech.singleK F) (nerveCover P)).f (d : ℤ)).hom
        (elem F (nerveCover P).overlap (fun _ _ h => (nerveCover P).overlap_antitone h) d (d : ℤ)
          (sub_self _) s) := by
    rw [← hs, ← hcomp]
    rfl
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply]
  refine hsplit.trans ?_
  change toCq (RigidCech.singleK F) (nerveCover P) (d : ℤ)
      (elem F (nerveCover P).overlap (fun _ _ h => (nerveCover P).overlap_antitone h) d (d : ℤ)
        (sub_self _) s) =
    (show HA.CompactCech.CechGraded (nerveCover P) (RigidCech.singleK F) (d : ℤ) from
      (HA.CompactCech.compactTotal (nerveCover P) (RigidCech.singleK F)).iCycles (d : ℤ) x)
  funext p T
  change (elem F (nerveCover P).overlap (fun _ _ h => (nerveCover P).overlap_antitone h) d (d : ℤ)
      (sub_self _) s) p T = _
  by_cases hp : d = p
  swap
  · rw [elem_ne F _ _ d _ _ s hp, Pi.zero_apply]
    have hp' : (d : ℤ) - (p : ℤ) ≠ 0 := by omega
    exact (singleK_ne F _ _ hp' _).symm
  subst hp
  rw [elem_same]
  refine Eq.trans ?_ (hx T).symm
  change ofSec F ((nerveCover P).overlap T.val) ((d : ℤ) - d) (sub_self _) (s T) =
    ofSec F ((nerveCover P).overlap T.val) ((d : ℤ) - d) (by omega)
      (cechValue P d c T.val T.property •
        (F.res ⟨Set.univ, isCompact_univ⟩ ((nerveCover P).overlap T.val)
          (Set.subset_univ _)).hom g)
  refine congrArg (ofSec F ((nerveCover P).overlap T.val) ((d : ℤ) - d) (sub_self _)) ?_
  by_cases hT : ((nerveCover P).overlap T.val).1 = ∅
  · haveI := obj_empty F hF _ hT
    exact Subsingleton.elim _ _
  obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hT
  have hmem : ∀ i ∈ T.val, y ∈ closure (nerveEnum P i).val := fun i hi => hy i hi
  have hnon : ∀ i ∈ T.val, (nerveEnum P i).val.Nonempty := by
    intro i hi
    by_contra h
    have := hmem i hi
    rw [Set.not_nonempty_iff_eq_empty.mp h, closure_empty] at this
    exact this
  have hv : ∀ i ∈ T.val, (gc i).vertex = nerveEnum P i := fun i hi => hf i (hnon i hi)
  letI := nerveOrder P
  have hmono : StrictMonoOn gc T.val := by
    intro i hi j hj hij
    change @LT.lt ↥P.parts (nerveOrder P).toLT (gc i).vertex (gc j).vertex
    rw [hv i hi, hv j hj]
    exact @OrderIso.strictMono (Fin P.parts.card) ↥P.parts _ (nerveOrder P).toPreorder
      (@monoEquivOfFin ↥P.parts _ (nerveOrder P) P.parts.card (Fintype.card_coe P.parts)) _ _ hij
  have e : (T.val.image gc).card = d + 1 :=
    (Finset.card_image_of_injOn hmono.injOn).trans T.property
  have himg : (T.val.image gc).image PieceLabel.vertex =
      T.val.map (nerveEnum P).toEmbedding := by
    rw [Finset.image_image, Finset.map_eq_image]
    exact Finset.image_congr (fun i hi => hv i hi)
  have hy' : y ∈ (pieceFace P (T.val.image gc)).1 := by
    refine (mem_pieceFace P _ y).mpr fun u hu => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    rw [hv i hi]
    exact hmem i hi
  have hval : nval P d c ⟨_, e⟩ = cechValue P d c T.val T.property := by
    have hex : ∃ x : X, ∀ i ∈ T.val, x ∈ closure (nerveEnum P i).val := ⟨y, hmem⟩
    rw [nval_eq P d c ⟨_, e⟩ y hy']
    unfold cechValue
    rw [dif_pos hex]
    exact congrArg (fun G => c (Finsupp.single G 1)) (Subtype.ext himg)
  change s T = _
  simp only [s, dif_pos e]
  rw [pullSign_strictMonoOn gc T.val hmono, one_smul]
  change (F.res (thickFace a (T.val.image gc)) ((nerveCover P).overlap T.val) (hgc T.val)).hom
    (nval P d c ⟨_, e⟩ • (F.res ⟨Set.univ, isCompact_univ⟩ (thickFace a (T.val.image gc))
      (Set.subset_univ _)).hom g) = _
  rw [map_smul, secRes_comp, hval]

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairCech
end
