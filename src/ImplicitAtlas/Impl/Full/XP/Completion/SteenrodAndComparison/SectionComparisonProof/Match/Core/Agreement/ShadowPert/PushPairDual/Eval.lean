import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairDual.RefineCoord

/-!
# Evaluation of a chain duality on `bRaw`

Proves that for a chain duality `Θ`, a Steenrod cycle `z`, and a rational Steenrod cycle `y`
matching `z` under `kappaIso`, pairing `Θ(z)` with `bRaw` gives
`chainSign (-d) • c (evalCoord P d y)`.
-/

open CategoryTheory TopologicalSpace
open scoped DirectSum
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Model
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.HomotopyPushParts
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.NervePairingParts

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairDual

section Eval

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {F : HA.CompactModule ℚ X} (S : DualSetup F ℚmod)

/-- Evaluation of a chain duality `Θ` on a Steenrod cycle `z` and `bRaw`. -/
theorem duality_on_bRaw (a : F.obj (VA.fullSupport X)) (hgen : IsGenerator a) (d : ℕ)
    (P : Pieces X) (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ) (hc : c ∘ₗ nerveBoundary ℚ P d = 0)
    (P' : S.B.Refines) (hP : P ≤ P'.val) (hsec : ConstantOnPieces S a P')
    (Θ : localSteenrod ℚ S.B ⟶ DR.derivedDual (complex917 S.B S.frames) ℚmod)
    (hΘ : IsChainDuality S Θ)
    (z : (localSteenrod ℚ S.B).cycles (-(d : ℤ)))
    (y : (derivedLimit (nerveSystem ℚ X)).cycles (-(d : ℤ)))
    (hyz : ((derivedLimit (nerveSystem ℚ X)).homologyπ (-(d : ℤ))).hom y =
      (kappaIso S a hgen (d : ℤ)).hom.hom
        (((localSteenrod ℚ S.B).homologyπ (-(d : ℤ))).hom z)) :
    readZero ℚmod (-(d : ℤ))
        ((show DR.HomFamily (complex917 S.B S.frames)
            (DR.coefficientZero ℚmod) (-(d : ℤ)) from
          (Θ.f (-(d : ℤ))).hom (((localSteenrod ℚ S.B).iCycles (-(d : ℤ))).hom z))
          (- -(d : ℤ)) (bRaw S a d P c P' hP hsec)) =
      ((chainSign (-(d : ℤ)) : ℤˣ) : ℤ) •
        c (evalCoord P d
          (((derivedLimit (nerveSystem ℚ X)).iCycles (-(d : ℤ))).hom y)) := by
  classical
  let xz := ((localSteenrod ℚ S.B).iCycles (-(d : ℤ))).hom z
  let xy := ((derivedLimit (nerveSystem ℚ X)).iCycles (-(d : ℤ))).hom y
  let P'flat : FlatRefines S a := ⟨P', flat_of_constantOnPieces S hsec⟩
  let z0 : ((localNerveSystem ℚ S.B).obj P').X (-(d : ℤ)) :=
    (((localNerveSystem ℚ S.B).obj P').XIsoOfEq
      (show -(d : ℤ) - ((0 : ℕ) : ℤ) = -(d : ℤ) by simp)).hom
      ((limitCoordinates (localNerveSystem ℚ S.B) (-(d : ℤ)) xz) 0 (OrderHom.const (Fin 1) P'))
  letI : Fintype (PieceLabel P'.val) := Fintype.ofFinite _
  let φ : (complex917 S.B S.frames).X (- -(d : ℤ)) →ₗ[ℚ] ℚ :=
    (readZero ℚmod (-(d : ℤ))).comp
      ((show DR.HomFamily (complex917 S.B S.frames) (DR.coefficientZero ℚmod) (-(d : ℤ)) from
        (Θ.f (-(d : ℤ))).hom xz) (- -(d : ℤ)))
  change φ (bRaw S a d P c P' hP hsec) = _
  unfold bRaw
  rw [map_sum]
  have hterm : ∀ T : {T : Finset (PieceLabel P'.val) // T.card = d + 1},
      φ (gen917 S.B S.frames 0 d (-(d : ℤ)) (by simp) (OrderHom.const (Fin 1) P') T
        (faceValue S P P' hP d c T •
          ⟨faceRes S a P' T.val,
            faceRes_mem S hsec T.val (Finset.card_pos.mp (by rw [T.property]; omega))⟩)) =
      ((chainSign (-(d : ℤ)) : ℤˣ) : ℤ) •
        (if h : ∃ x : X, x ∈ (pieceFace P'.val T.val).1 then
          let U := nerveFace P'.val T h.choose h.choose_spec
          nerveCoordinates ℚ P'.val d (((levelIso S a hgen P'flat).hom.f (-(d : ℤ))).hom z0) U *
            c (nerveMap ℚ (NerveArrow.refine hP) d (Finsupp.single U 1))
        else 0) := by
    intro T
    by_cases hT : ∃ x : X, x ∈ (pieceFace P'.val T.val).1
    · rw [dif_pos hT]
      have hgen_smul : gen917 S.B S.frames 0 d (-(d : ℤ)) (by simp) (OrderHom.const (Fin 1) P') T
            (faceValue S P P' hP d c T •
              ⟨faceRes S a P' T.val,
                faceRes_mem S hsec T.val (Finset.card_pos.mp (by rw [T.property]; omega))⟩) =
          faceValue S P P' hP d c T •
            gen917 S.B S.frames 0 d (-(d : ℤ)) (by simp) (OrderHom.const (Fin 1) P') T
              ⟨faceRes S a P' T.val,
                faceRes_mem S hsec T.val (Finset.card_pos.mp (by rw [T.property]; omega))⟩ := by
        unfold gen917
        simp only [map_smul, Pi.single_smul]
      rw [hgen_smul, map_smul]
      have hdual := hΘ (-(d : ℤ)) xz 0 (OrderHom.const (Fin 1) P') d (by simp) T
        hT.choose hT.choose_spec
        ⟨faceRes S a P' T.val,
          faceRes_mem S hsec T.val (Finset.card_pos.mp (by rw [T.property]; omega))⟩
      change faceValue S P P' hP d c T •
        readZero ℚmod (-(d : ℤ))
          ((show DR.HomFamily (complex917 S.B S.frames) (DR.coefficientZero ℚmod) (-(d : ℤ)) from
            (Θ.f (-(d : ℤ))).hom xz) (- -(d : ℤ)) _) = _
      rw [hdual]
      dsimp only [OrderHom.const_coe_coe, Function.const_apply]
      rw [sectionValue_faceRes S a P' T.val hT.choose hT.choose_spec]
      let U := nerveFace P'.val T hT.choose hT.choose_spec
      have hcoeff : germPair F ℚmod S.B S.θ S.ev (S.B.key P' (transportMin U)) hT.choose
            (S.B.incl P' (transportMin U) (mem_nerveFace_min P'.val T hT.choose hT.choose_spec))
            (transportCoef (S.B.transport P') d z0 U) (germAt a hT.choose) =
          nerveCoordinates ℚ P'.val d (((levelIso S a hgen P'flat).hom.f (-(d : ℤ))).hom z0) U := by
        rw [levelIso_coord_apply S hgen P'flat d z0 U]
        rw [← coeffAt_apply,
          valueCoeff_eq P'flat.property (transportMin U) hT.choose
            (mem_nerveFace_min P'.val T hT.choose hT.choose_spec)]
      rw [hcoeff]
      unfold faceValue
      rw [dif_pos hT, smul_comm, smul_eq_mul, mul_comm]
    · rw [dif_neg hT, smul_zero]
      have hfv : faceValue S P P' hP d c T = 0 := by unfold faceValue; rw [dif_neg hT]
      rw [hfv, zero_smul]
      have hz0 : gen917 S.B S.frames 0 d (-(d : ℤ)) (by simp) (OrderHom.const (Fin 1) P') T 0 = 0 := by
        unfold gen917
        simp only [map_zero, Pi.single_zero]
      rw [hz0, map_zero]
  simp_rw [hterm]
  rw [← Finset.smul_sum]
  congr 1
  -- Reindex the sum over nonempty `T` to a sum over `nerveFaces P'.val d`.
  let g : nerveFaces P'.val d → ℚ := fun U =>
    nerveCoordinates ℚ P'.val d (((levelIso S a hgen P'flat).hom.f (-(d : ℤ))).hom z0) U *
      c (nerveMap ℚ (NerveArrow.refine hP) d (Finsupp.single U 1))
  have hsum_eq : (∑ T : {T : Finset (PieceLabel P'.val) // T.card = d + 1},
        if h : ∃ x : X, x ∈ (pieceFace P'.val T.val).1 then
          g (nerveFace P'.val T h.choose h.choose_spec)
        else 0) =
      ∑ U : nerveFaces P'.val d, g U := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun T : {T : Finset (PieceLabel P'.val) // T.card = d + 1} =>
        ∃ x : X, x ∈ (pieceFace P'.val T.val).1)]
    have hzero :
        ∑ T ∈ Finset.univ.filter (fun T : {T : Finset (PieceLabel P'.val) // T.card = d + 1} =>
            ¬ ∃ x : X, x ∈ (pieceFace P'.val T.val).1),
          (if h : ∃ x : X, x ∈ (pieceFace P'.val T.val).1 then
            g (nerveFace P'.val T h.choose h.choose_spec)
          else 0) = 0 :=
      Finset.sum_eq_zero fun T hT => dif_neg (Finset.mem_filter.mp hT).2
    rw [hzero, add_zero]
    refine Finset.sum_bij
      (fun T hT => nerveFace P'.val T (Finset.mem_filter.mp hT).2.choose
        (Finset.mem_filter.mp hT).2.choose_spec)
      (fun _ _ => Finset.mem_univ _)
      (fun T₁ hT₁ T₂ hT₂ heq => by
        apply Subtype.ext
        have himg : T₁.val.image PieceLabel.vertex = T₂.val.image PieceLabel.vertex := by
          have hval := congrArg Subtype.val heq
          ext v
          have hmem : v ∈ (nerveFace P'.val T₁ (Finset.mem_filter.mp hT₁).2.choose
              (Finset.mem_filter.mp hT₁).2.choose_spec).val ↔
              v ∈ (nerveFace P'.val T₂ (Finset.mem_filter.mp hT₂).2.choose
              (Finset.mem_filter.mp hT₂).2.choose_spec).val := by rw [hval]
          simpa [nerveFace] using hmem
        ext v
        constructor
        · intro hv
          have hv' : v.vertex ∈ T₂.val.image PieceLabel.vertex :=
            himg ▸ Finset.mem_image_of_mem _ hv
          obtain ⟨w, hw, hvw⟩ := Finset.mem_image.mp hv'
          rwa [← PieceLabel.vertex_injective hvw]
        · intro hv
          have hv' : v.vertex ∈ T₁.val.image PieceLabel.vertex :=
            himg.symm ▸ Finset.mem_image_of_mem _ hv
          obtain ⟨w, hw, hvw⟩ := Finset.mem_image.mp hv'
          rwa [← PieceLabel.vertex_injective hvw])
      (fun U _ => by
        let Tset : Finset (PieceLabel P'.val) :=
          U.val.attach.image fun v => ⟨v.val, NerveArrow.actual_vertex U v.val v.property⟩
        have hTimg : Tset.image PieceLabel.vertex = U.val := by
          ext v
          simp only [Tset, Finset.mem_image, Finset.mem_attach, true_and]
          constructor
          · rintro ⟨_, ⟨⟨w, hw⟩, rfl⟩, rfl⟩
            exact hw
          · intro hv
            exact ⟨⟨v, NerveArrow.actual_vertex U v hv⟩, ⟨⟨v, hv⟩, rfl⟩, rfl⟩
        have hTcard : Tset.card = d + 1 := by
          have := Finset.card_image_of_injective Tset PieceLabel.vertex_injective
          rw [hTimg, U.property.1] at this
          exact this.symm
        have hTne : ∃ x : X, x ∈ (pieceFace P'.val Tset).1 := by
          obtain ⟨x, hx⟩ := U.property.2
          refine ⟨x, (mem_pieceFace P'.val Tset x).mpr fun v hv => ?_⟩
          have hvU : v.vertex ∈ U.val := hTimg ▸ Finset.mem_image_of_mem _ hv
          exact hx v.vertex hvU
        refine ⟨⟨Tset, hTcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTne⟩, ?_⟩
        apply Subtype.ext
        ext v
        simpa [nerveFace, ← hTimg])
      (fun T hT => dif_pos (Finset.mem_filter.mp hT).2)
  change (∑ T : {T : Finset (PieceLabel P'.val) // T.card = d + 1},
      if h : ∃ x : X, x ∈ (pieceFace P'.val T.val).1 then
        g (nerveFace P'.val T h.choose h.choose_spec)
      else 0) = _
  rw [hsum_eq]
  have hfinsupp : ∑ U : nerveFaces P'.val d, g U =
      c (nerveMap ℚ (NerveArrow.refine hP) d
        (nerveCoordinates ℚ P'.val d (((levelIso S a hgen P'flat).hom.f (-(d : ℤ))).hom z0))) := by
    let α := nerveCoordinates ℚ P'.val d (((levelIso S a hgen P'flat).hom.f (-(d : ℤ))).hom z0)
    have hα : α = ∑ U : nerveFaces P'.val d, α U • Finsupp.single U 1 := by
      ext U
      rw [Finset.sum_apply']
      simp [Finsupp.single_apply]
    conv_rhs => rw [show nerveCoordinates ℚ P'.val d
      (((levelIso S a hgen P'flat).hom.f (-(d : ℤ))).hom z0) = α from rfl, hα]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [map_smul, map_smul, smul_eq_mul]
  rw [hfinsupp, eval_localToFlat_eq_constToFlat S hgen d P c hc P'flat hP z y hyz,
    evalCoord_refine_eq d hP c hc y]

end Eval

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushPairDual
end
