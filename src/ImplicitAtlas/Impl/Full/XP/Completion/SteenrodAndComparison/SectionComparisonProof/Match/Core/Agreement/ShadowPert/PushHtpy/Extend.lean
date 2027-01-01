import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushHtpy.ExtendCover

/-!
# Neighbourhood extension of a nerve cocycle and `IsRestriction`

Given a compact subset `L ⊆ B`, a partition `P` of `L`, and a nerve `d`-cocycle `c`, we thicken
the closures of the pieces of `P` inside `B` via `exists_thickening_cover` to an open cover `Pa`
of an open neighbourhood `U ⊇ L` with the same empty `(d+2)`-fold intersections, define the
relative Čech cocycle `α` on `(U, ∅)` with coefficients in `o_B ⊗ o_E^∨`, and prove that for any
section `s` with `s⁻¹(0) ⊆ L`, every Čech class on `nerveCover (Pieces.comap incl P)` representing
`(pull c) · boundaryGen D` satisfies `IsRestriction` with respect to `α`.
-/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.HomotopyPushParts
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushHtpy

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

section Extend

variable {B : Type} [TopologicalSpace B] [T2Space B] [MetrizableSpace B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]

/-- Construct the open neighbourhood `U ⊇ L` and the global Čech class `α` on `(U, ∅)` extending
a nerve cocycle `c` of `P`, together with `IsRestriction` for any section `s` with `s⁻¹(0) ⊆ L`. -/
theorem exists_nerve_extension
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r))
    (hor : VFC.orientedPair oB oE)
    {L : Set B} (hL : IsCompact L) (P : Pieces ↥L) (d : ℕ)
    (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ) (hc : c ∘ₗ nerveBoundary ℚ P d = 0) :
    ∃ (U : Opens B) (_ : ∀ x ∈ L, x ∈ U)
      (α : RelCechH (homOrientation ℚ n r (E := E) (openIncl U)) ⊥ d),
      ∀ {ι : Type} [DecidableEq ι] [Fintype ι]
        (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]
        (A : SectionDataAtlas s ι) [CompactSpace ↥A.toGA.boundary]
        (D : SectionMatchChoice oB oE s A)
        (hiL : VFC.zeros s ⊆ L) (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U)
        (ψ : (homOrientation ℚ n r (E := E) (openIncl U)).Hom
          (HA.directOpen (zerosInto s U hU) D.O.openModule))
        (Φ : HA.openCechH D.O.openModule d →ₗ[ℚ]
          HA.CompactCech.compactCechH
            (HA.CompactCech.moduleKComplex (HA.alphaToCompact D.O.openModule)) (d : ℤ)),
        IsComparisonHom ℚ s D.O D.θ U hU ψ →
        HA.CompactCech.IsOpenCompactComparison D.O.openModule d Φ →
        ∀ (q : ℤ) (hq : q = (d : ℤ))
          (x : (HA.CompactCech.compactTotal (nerveCover (Pieces.comap (VFC.incl hiL) P))
            (VA.orientationComplex D.O A.toGA.boundary)).cycles q),
          NerveRepresents (Pieces.comap (VFC.incl hiL) P)
            (VA.orientationSections D.O A.toGA.boundary) (boundaryGen D) d
            (c ∘ₗ nerveMap ℚ (NerveArrow.pull (VFC.incl hiL) P) d) q hq
            (((HA.CompactCech.compactTotal (nerveCover (Pieces.comap (VFC.incl hiL) P))
              (VA.orientationComplex D.O A.toGA.boundary)).iCycles q).hom x) →
          IsRestriction ℚ s A D.O U hU d ψ Φ α
            (castCompactCechH D.O rfl hq
              (nerveCechClass (Pieces.comap (VFC.incl hiL) P)
                (VA.orientationComplex D.O A.toGA.boundary) q x)) := by
  obtain ⟨G, hGo, hCG, hGmeet⟩ := exists_thickening_cover hL P d
  let U : Opens B := ⟨⋃ j, G j, isOpen_iUnion hGo⟩
  have hLU : ∀ x ∈ L, x ∈ U := by
    intro x hx
    obtain ⟨F, hF, hxF⟩ := P.covers ⟨x, hx⟩
    let j := (nerveEnum P).symm ⟨F, hF⟩
    refine Set.mem_iUnion.mpr ⟨j, hCG j ⟨⟨x, hx⟩, ?_, rfl⟩⟩
    change ⟨x, hx⟩ ∈ closure (nerveEnum P j).val
    rw [Equiv.apply_symm_apply]
    exact subset_closure hxF
  let Pa : PairCover U ⊥ :=
    { cover :=
        { ι := Fin P.parts.card
          set := fun j => ⟨Subtype.val ⁻¹' G j, (hGo j).preimage continuous_subtype_val⟩
          covers := fun u => by
            obtain ⟨j, hj⟩ := Set.mem_iUnion.mp u.2
            exact ⟨j, hj⟩ }
      sub := ∅
      sub_le := fun _ h => False.elim h
      sub_covers := fun _ h => False.elim h }
  let F := homOrientation ℚ n r (E := E) (openIncl U)
  let σ₀ : F.obj ⊤ := globalSec oB oE hor U
  let αc : HA.CechCochains F Pa.cover d :=
    fun t => scalarVal P d c t • (F.res ⊤ (HA.cechPatch Pa.cover t) le_top).hom σ₀
  have hα : αc ∈ relCocycles F Pa d := by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro t hni
      show scalarVal P d c t • _ = 0
      rw [scalarVal_noninj P d c t hni, zero_smul]
    · intro σ t
      show (F.res (HA.cechPatch Pa.cover (t ∘ σ)) (HA.cechPatch Pa.cover t)
          (HA.cechPatch_le_comp Pa.cover t σ)).hom
          (scalarVal P d c (t ∘ σ) • (F.res ⊤ (HA.cechPatch Pa.cover (t ∘ σ)) le_top).hom σ₀) =
        ((Equiv.Perm.sign σ : ℤˣ) : ℤ) •
          (scalarVal P d c t • (F.res ⊤ (HA.cechPatch Pa.cover t) le_top).hom σ₀)
      have hres : (F.res (HA.cechPatch Pa.cover (t ∘ σ)) (HA.cechPatch Pa.cover t)
          (HA.cechPatch_le_comp Pa.cover t σ)).hom
          ((F.res ⊤ (HA.cechPatch Pa.cover (t ∘ σ)) le_top).hom σ₀) =
        (F.res ⊤ (HA.cechPatch Pa.cover t) le_top).hom σ₀ :=
        (ConcreteCategory.congr_hom
          (F.res_comp ⊤ (HA.cechPatch Pa.cover (t ∘ σ)) (HA.cechPatch Pa.cover t) le_top
            (HA.cechPatch_le_comp Pa.cover t σ)) σ₀).symm
      rw [map_smul, hres, scalarVal_perm, smul_assoc]
    · change αc ∈ LinearMap.ker (HA.cechD F Pa.cover d)
      rw [LinearMap.mem_ker]
      funext t
      show ∑ i : Fin (d + 2), ((-1 : ℤ) ^ (i : ℕ)) •
          (F.res (HA.cechPatch Pa.cover (t ∘ i.succAbove)) (HA.cechPatch Pa.cover t)
            (HA.cechPatch_le_comp Pa.cover t i.succAbove)).hom
            (scalarVal P d c (t ∘ i.succAbove) •
              (F.res ⊤ (HA.cechPatch Pa.cover (t ∘ i.succAbove)) le_top).hom σ₀) = 0
      have hsum : (∑ i : Fin (d + 2), ((-1 : ℤ) ^ (i : ℕ)) •
          (F.res (HA.cechPatch Pa.cover (t ∘ i.succAbove)) (HA.cechPatch Pa.cover t)
            (HA.cechPatch_le_comp Pa.cover t i.succAbove)).hom
            (scalarVal P d c (t ∘ i.succAbove) •
              (F.res ⊤ (HA.cechPatch Pa.cover (t ∘ i.succAbove)) le_top).hom σ₀)) =
          (∑ i : Fin (d + 2), ((-1 : ℤ) ^ (i : ℕ)) • scalarVal P d c (t ∘ i.succAbove)) •
            (F.res ⊤ (HA.cechPatch Pa.cover t) le_top).hom σ₀ := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hres : (F.res (HA.cechPatch Pa.cover (t ∘ i.succAbove)) (HA.cechPatch Pa.cover t)
            (HA.cechPatch_le_comp Pa.cover t i.succAbove)).hom
            ((F.res ⊤ (HA.cechPatch Pa.cover (t ∘ i.succAbove)) le_top).hom σ₀) =
          (F.res ⊤ (HA.cechPatch Pa.cover t) le_top).hom σ₀ :=
          (ConcreteCategory.congr_hom
            (F.res_comp ⊤ (HA.cechPatch Pa.cover (t ∘ i.succAbove)) (HA.cechPatch Pa.cover t) le_top
              (HA.cechPatch_le_comp Pa.cover t i.succAbove)) σ₀).symm
        rw [map_smul, hres, smul_assoc]
      rw [hsum]
      by_cases hne : (HA.cechPatch Pa.cover t : Set U).Nonempty
      · obtain ⟨u, hu⟩ := hne
        have huG : ∀ a, u.val ∈ G (t a) := fun a => hu a
        rw [scalarVal_cocycle P d c hc t (fun ht => hGmeet t ht ⟨u.val, huG⟩), zero_smul]
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        apply Subtype.ext
        funext z
        exact False.elim (by
          have hz : z.1 ∈ (∅ : Set U) := hne ▸ z.2
          exact hz)
    · intro t ht
      exact False.elim (ht ⟨0, Nat.succ_pos d⟩)
  refine ⟨U, hLU, relClass F ⊥ d Pa αc hα, ?_⟩
  intro ι _ _ s _ A _ D hiL hU ψ Φ hψ hΦ q hq x hx
  subst hq
  change HA.coefficient (HA.CompactCech.moduleKArrow
      (HA.alphaToCompactMap (VA.vanishingIncl D.O A.toGA.boundary))) (d : ℤ)
      (nerveCechClass (Pieces.comap (VFC.incl hiL) P)
        (VA.orientationComplex D.O A.toGA.boundary) (d : ℤ) x) =
    Φ (toOpenCechH D.O.openModule ⊥ d
      (relPull (zerosInto s U hU) (A := ⊥) (A' := ⊥) (fun _ h => h) ψ d
        (relClass F ⊥ d Pa αc hα)))
  let Q := Pieces.comap (VFC.incl hiL) P
  let u := HA.CompactCech.moduleKArrow
    (HA.alphaToCompactMap (VA.vanishingIncl D.O A.toGA.boundary))
  dsimp only [nerveCechClass, VA.orientationComplex, VA.orientationSections]
  rw [HA.CompactCech.cechHMap_in u (nerveCover Q) (d : ℤ)]
  rw [relPull_relClass, toOpenCechH_relClass]
  let W := PairCover.comap (zerosInto s U hU) (A := ⊥) (A' := ⊥) (fun _ h => h) Pa
  let z := (PairCover.comapMap (zerosInto s U hU) (A := ⊥) (A' := ⊥) (fun _ h => h) Pa).pull ψ d αc
  let hz := ((PairCover.comapMap (zerosInto s U hU) (A := ⊥) (A' := ⊥) (fun _ h => h) Pa).pull_cocycles
    ψ d αc hα).1
  let g₀ : Fin Q.parts.card → Fin P.parts.card :=
    fun j => (nerveEnum P).symm ((NerveArrow.pull (VFC.incl hiL) P).vertex (nerveEnum Q j))
  let g : Fin Q.parts.card → W.cover.ι := fun j => Sum.inl (g₀ j)
  have hg : ∀ j, ((nerveCover Q).piece j).1 ⊆ (W.cover.set (g j) : Set ↥(VFC.zeros s)) := by
    intro j y hy
    have hy' : VFC.incl hiL y ∈ closure (nerveEnum P (g₀ j)).val := by
      have hsub : (nerveEnum Q j).val ⊆
          (VFC.incl hiL) ⁻¹' ((NerveArrow.pull (VFC.incl hiL) P).vertex (nerveEnum Q j)).val :=
        (Pieces.preimage_comapVertex (VFC.incl hiL) P (nerveEnum Q j)).symm.subset
      have hcl := closure_mono hsub hy
      have hcont := (VFC.incl hiL).continuous.closure_preimage_subset _ hcl
      change VFC.incl hiL y ∈ closure (nerveEnum P (g₀ j)).val
      dsimp [g₀]
      rwa [Equiv.apply_symm_apply]
    exact hCG (g₀ j) ⟨VFC.incl hiL y, hy', rfl⟩
  have hc_germ := ImplicitAtlas.Full.XP.CechAlpha.germCocycle (R := ℚ)
    (X := ↥(VFC.zeros s)) D.O.openModule W.cover d z hz (nerveCover Q) g hg
  rw [hΦ W.cover z hz (nerveCover Q) g hg hc_germ]
  congr 2
  refine nerve_homology_eq_germ P d c s A D hiL W.cover z g hg hc_germ x hx ?_
  intro T
  dsimp [HA.CompactCech.germFamily, z, PairCoverMap.pull, HA.cechMap]
  have hsub1 : HA.cechPatch W.cover (g ∘ T.val.orderEmbOfFin T.property) ≤
      preOpen (zerosInto s U hU)
        (HA.cechPatch Pa.cover (g₀ ∘ T.val.orderEmbOfFin T.property)) :=
    fun _ hy a => hy a
  have hsub2 : ((nerveCover Q).overlap T.val).1 ⊆
      (HA.cechPatch W.cover (g ∘ T.val.orderEmbOfFin T.property)).1 :=
    fun y hy a => hg (T.val.orderEmbOfFin T.property a)
      (hy (T.val.orderEmbOfFin T.property a) (Finset.orderEmbOfFin_mem T.val T.property a))
  have hres := ConcreteCategory.congr_hom
    (HA.res_aroundι D.O.openModule
      (preOpen (zerosInto s U hU) (HA.cechPatch Pa.cover (g₀ ∘ T.val.orderEmbOfFin T.property)))
      (HA.cechPatch W.cover (g ∘ T.val.orderEmbOfFin T.property)) hsub1
      ((nerveCover Q).overlap T.val) hsub2)
    ((ψ.app (op (HA.cechPatch Pa.cover (g₀ ∘ T.val.orderEmbOfFin T.property)))).hom
      (αc (g₀ ∘ T.val.orderEmbOfFin T.property)))
  change (HA.aroundι D.O.openModule (HA.cechPatch W.cover (g ∘ T.val.orderEmbOfFin T.property))
      ((nerveCover Q).overlap T.val) hsub2).hom
      ((D.O.openModule.res _ _ hsub1).hom
        ((ψ.app _).hom (αc (g₀ ∘ T.val.orderEmbOfFin T.property)))) = _
  refine hres.trans ?_
  dsimp [αc]
  change (HA.aroundι D.O.openModule
      (preOpen (zerosInto s U hU) (HA.cechPatch Pa.cover (g₀ ∘ T.val.orderEmbOfFin T.property)))
      ((nerveCover Q).overlap T.val) (fun y hy => hsub1 (hsub2 hy))).hom
      ((ψ.app (op (HA.cechPatch Pa.cover (g₀ ∘ T.val.orderEmbOfFin T.property)))).hom
        (scalarVal P d c (g₀ ∘ T.val.orderEmbOfFin T.property) •
          (F.res ⊤ (HA.cechPatch Pa.cover (g₀ ∘ T.val.orderEmbOfFin T.property)) le_top).hom σ₀)) = _
  rw [map_smul, map_smul, aroundι_psi_res_globalSec D U hU ψ hψ]

end Extend

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushHtpy
end
