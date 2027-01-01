import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushHtpy.Sign
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushHtpy.GlobalSec
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.CompareEnds

/-!
# Thickening cover and Čech coordinate comparison helpers

Splits out the topological thickening cover (`exists_thickening_cover`), the `singleFunctor`
commutation lemma (`single_map_inv_comm`), and the coordinatewise compact Čech homology
comparison (`nerve_homology_eq_germ`) to keep each proof modular and within heartbeat budgets.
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

section ExtendCover

variable {B : Type} [TopologicalSpace B] [T2Space B] [MetrizableSpace B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]

omit [T2Space B] in
/-- Open neighbourhood `U` of `L` with an open cover `G` thickening the closures of `P` and
preserving empty `(d+2)`-fold intersections. -/
theorem exists_thickening_cover {L : Set B} (hL : IsCompact L) (P : Pieces ↥L) (d : ℕ) :
    ∃ (G : Fin P.parts.card → Set B),
      (∀ j, IsOpen (G j)) ∧
      (∀ j, Subtype.val '' closure (nerveEnum P j).val ⊆ G j) ∧
      (∀ (t : Fin (d + 2) → Fin P.parts.card), Function.Injective t →
        (∃ b : B, ∀ a, b ∈ G (t a)) →
        ∃ x : ↥L, ∀ a, x ∈ closure (nerveEnum P (t a)).val) := by
  haveI : CompactSpace ↥L := isCompact_iff_compactSpace.mp hL
  let C : Fin P.parts.card → Set B := fun j => Subtype.val '' closure (nerveEnum P j).val
  have hC : ∀ j, IsCompact (C j) := fun j =>
    isClosed_closure.isCompact.image continuous_subtype_val
  let T := {S : Finset (Fin P.parts.card) //
    S.card = d + 2 ∧ ¬ ∃ x : ↥L, ∀ j ∈ S, x ∈ closure (nerveEnum P j).val}
  have hS : ∀ τ : T, τ.val.Nonempty := fun τ =>
    Finset.card_pos.mp (by rw [τ.property.1]; omega)
  have hdisj : ∀ (τ : T) (b : B), (∀ j ∈ τ.val, b ∈ C j) → b ∈ (∅ : Set B) := by
    intro τ b hb
    obtain ⟨j₀, hj₀⟩ := hS τ
    obtain ⟨y₀, _, rfl⟩ := hb j₀ hj₀
    apply τ.property.2
    refine ⟨y₀, fun j hj => ?_⟩
    obtain ⟨y, hy, hyval⟩ := hb j hj
    have hy0 : y = y₀ := Subtype.ext hyval
    rwa [← hy0]
  obtain ⟨G, hGo, hCG, hGN⟩ :=
    exists_shrink C hC (fun τ : T => τ.val) hS (fun _ => ∅) (fun _ => isOpen_empty) hdisj
  refine ⟨G, hGo, hCG, fun t ht ⟨b, hb⟩ => ?_⟩
  by_contra hno
  let S₀ : Finset (Fin P.parts.card) := Finset.univ.image t
  have hcard : S₀.card = d + 2 := by
    rw [Finset.card_image_of_injective _ ht, Finset.card_univ, Fintype.card_fin]
  have hnoS : ¬ ∃ x : ↥L, ∀ j ∈ S₀, x ∈ closure (nerveEnum P j).val := by
    rintro ⟨x, hx⟩
    exact hno ⟨x, fun a => hx (t a) (Finset.mem_image_of_mem t (Finset.mem_univ a))⟩
  have hmem := hGN ⟨S₀, hcard, hnoS⟩ b (fun j hj => by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
    exact hb a)
  exact hmem

theorem single_map_inv_comm {A B : ModuleCat.{0} ℚ} (φ : A ⟶ B) (q : ℤ) (hq : q = 0) :
    (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 A q hq).inv ≫
      ((CochainComplex.singleFunctor (ModuleCat.{0} ℚ) 0).map φ).f q =
    φ ≫ (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 B q hq).inv := by
  subst hq
  change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).inv ≫
      ((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).map φ).f 0 =
    φ ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 B).inv
  rw [HomologicalComplex.single_map_f_self (ComplexShape.up ℤ) 0 φ,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

theorem single_map_inv_apply {A B : ModuleCat.{0} ℚ} (φ : A ⟶ B) (q : ℤ) (hq : q = 0) (x : A) :
    (((CochainComplex.singleFunctor (ModuleCat.{0} ℚ) 0).map φ).f q).hom
      ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 A q hq).inv.hom x) =
    (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 B q hq).inv.hom (φ.hom x) :=
  ConcreteCategory.congr_hom (single_map_inv_comm φ q hq) x

omit [MetrizableSpace B] in
private theorem alphaToCompactMap_res_boundaryGen
    {oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n)}
    {oE : ∀ x : B, Orientation ℝ (E x) (Fin r)}
    {ι : Type} [DecidableEq ι] [Fintype ι]
    {s : VFC.Sec n r E} [CompactSpace ↥(VFC.zeros s)]
    {A : SectionDataAtlas s ι} [CompactSpace ↥A.toGA.boundary]
    (D : SectionMatchChoice oB oE s A) (K : KSet ↥(VFC.zeros s)) :
    ((HA.alphaToCompactMap (VA.vanishingIncl D.O A.toGA.boundary)).app (op K)).hom
      (((VA.orientationSections D.O A.toGA.boundary).res ⟨Set.univ, isCompact_univ⟩ K
        (Set.subset_univ _)).hom (boundaryGen D)) =
    ((HA.alphaToCompact D.O.openModule).res ⟨Set.univ, isCompact_univ⟩ K
      (Set.subset_univ _)).hom (globalCompactGen D) :=
  ConcreteCategory.congr_hom
    ((HA.alphaToCompactMap (VA.vanishingIncl D.O A.toGA.boundary)).naturality
      (homOfLE (show K ≤ ⟨Set.univ, isCompact_univ⟩ from Set.subset_univ _)).op) (boundaryGen D)

omit [MetrizableSpace B] in
private theorem smul_res_eq_of_eq_or_empty
    {oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n)}
    {oE : ∀ x : B, Orientation ℝ (E x) (Fin r)}
    {ι : Type} [DecidableEq ι] [Fintype ι]
    {s : VFC.Sec n r E} [CompactSpace ↥(VFC.zeros s)]
    {A : SectionDataAtlas s ι} [CompactSpace ↥A.toGA.boundary]
    (D : SectionMatchChoice oB oE s A) (K : KSet ↥(VFC.zeros s)) (a b : ℚ)
    (h : K.1.Nonempty → a = b) :
    a • ((HA.alphaToCompact D.O.openModule).res ⟨Set.univ, isCompact_univ⟩ K
          (Set.subset_univ _)).hom (globalCompactGen D) =
    b • ((HA.alphaToCompact D.O.openModule).res ⟨Set.univ, isCompact_univ⟩ K
          (Set.subset_univ _)).hom (globalCompactGen D) := by
  by_cases hne : K.1.Nonempty
  · rw [h hne]
  · rw [compact_res_empty_eq_zero D.O K (Set.not_nonempty_iff_eq_empty.mp hne) (globalCompactGen D),
      smul_zero, smul_zero]

omit [MetrizableSpace B] in
/-- Single-coordinate equality on `overlap T` between the pushed nerve term and the `scalarVal`
term with `globalCompactGen D`. -/
private theorem nerve_coord_eq
    {oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n)}
    {oE : ∀ x : B, Orientation ℝ (E x) (Fin r)}
    {L : Set B} (P : Pieces ↥L) (p : ℕ)
    (c : NerveGroup ℚ P p →ₗ[ℚ] ℚ)
    {ι : Type} [DecidableEq ι] [Fintype ι]
    (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]
    (A : SectionDataAtlas s ι) [CompactSpace ↥A.toGA.boundary]
    (D : SectionMatchChoice oB oE s A)
    (hiL : VFC.zeros s ⊆ L)
    (T : {T : Finset (Fin (Pieces.comap (VFC.incl hiL) P).parts.card) // T.card = p + 1}) :
    (((HA.CompactCech.moduleKArrow
        (HA.alphaToCompactMap (VA.vanishingIncl D.O A.toGA.boundary))).app
      ((nerveCover (Pieces.comap (VFC.incl hiL) P)).overlap T.val)).f ((p : ℤ) - p)).hom
      ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
          ((VA.orientationSections D.O A.toGA.boundary).obj
            ((nerveCover (Pieces.comap (VFC.incl hiL) P)).overlap T.val))
          ((p : ℤ) - p) (by omega)).inv.hom
        (cechValue (Pieces.comap (VFC.incl hiL) P) p
          (c ∘ₗ nerveMap ℚ (NerveArrow.pull (VFC.incl hiL) P) p) T.val T.property •
          ((VA.orientationSections D.O A.toGA.boundary).res ⟨Set.univ, isCompact_univ⟩
            ((nerveCover (Pieces.comap (VFC.incl hiL) P)).overlap T.val)
            (Set.subset_univ _)).hom (boundaryGen D))) =
    (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
        ((HA.alphaToCompact D.O.openModule).obj
          ((nerveCover (Pieces.comap (VFC.incl hiL) P)).overlap T.val))
        ((p : ℤ) - p) (by omega)).inv.hom
      (scalarVal P p c
        ((fun j => (nerveEnum P).symm
          ((NerveArrow.pull (VFC.incl hiL) P).vertex
            (nerveEnum (Pieces.comap (VFC.incl hiL) P) j))) ∘
          T.val.orderEmbOfFin T.property) •
        ((HA.alphaToCompact D.O.openModule).res ⟨Set.univ, isCompact_univ⟩
          ((nerveCover (Pieces.comap (VFC.incl hiL) P)).overlap T.val)
          (Set.subset_univ _)).hom (globalCompactGen D)) := by
  refine (single_map_inv_apply
    ((HA.alphaToCompactMap (VA.vanishingIncl D.O A.toGA.boundary)).app
      (op ((nerveCover (Pieces.comap (VFC.incl hiL) P)).overlap T.val)))
    ((p : ℤ) - p) (by omega) _).trans ?_
  apply congrArg
  rw [map_smul, alphaToCompactMap_res_boundaryGen]
  exact smul_res_eq_of_eq_or_empty D _ _ _ fun ⟨y, hy⟩ =>
    (scalarVal_pull (VFC.incl hiL) P p c T.val T.property ⟨y, hy⟩).symm

omit [MetrizableSpace B] in
/-- Coordinatewise equality between the pushed nerve cycle and the germ cocycle class on
`nerveCover (Pieces.comap (VFC.incl hiL) P)`. -/
theorem nerve_homology_eq_germ
    {oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n)}
    {oE : ∀ x : B, Orientation ℝ (E x) (Fin r)}
    {L : Set B} (P : Pieces ↥L) (d : ℕ)
    (c : NerveGroup ℚ P d →ₗ[ℚ] ℚ)
    {ι : Type} [DecidableEq ι] [Fintype ι]
    (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]
    (A : SectionDataAtlas s ι) [CompactSpace ↥A.toGA.boundary]
    (D : SectionMatchChoice oB oE s A)
    (hiL : VFC.zeros s ⊆ L)
    (W : HA.OpenCechCover ↥(VFC.zeros s))
    (z : HA.CechCochains D.O.openModule W d)
    (g : Fin (Pieces.comap (VFC.incl hiL) P).parts.card → W.ι)
    (hg : ∀ j, ((nerveCover (Pieces.comap (VFC.incl hiL) P)).piece j).1 ⊆
      (W.set (g j) : Set ↥(VFC.zeros s)))
    (hc_germ :
      ((HA.CompactCech.compactTotal (nerveCover (Pieces.comap (VFC.incl hiL) P))
          (HA.CompactCech.moduleKComplex (HA.alphaToCompact D.O.openModule))).d
        (d : ℤ) ((d : ℤ) + 1)).hom
        (HA.CompactCech.topChain (HA.alphaToCompact D.O.openModule)
          (nerveCover (Pieces.comap (VFC.incl hiL) P)) d
          (HA.CompactCech.germFamily D.O.openModule W
            (nerveCover (Pieces.comap (VFC.incl hiL) P)) g hg d z)) = 0)
    (x : (HA.CompactCech.compactTotal (nerveCover (Pieces.comap (VFC.incl hiL) P))
      (HA.CompactCech.moduleKComplex
        (HA.alphaToCompact (VA.vanishingOpen D.O A.toGA.boundary)))).cycles (d : ℤ))
    (hx : NerveRepresents (Pieces.comap (VFC.incl hiL) P)
      (VA.orientationSections D.O A.toGA.boundary) (boundaryGen D) d
      (c ∘ₗ nerveMap ℚ (NerveArrow.pull (VFC.incl hiL) P) d) (d : ℤ) rfl
      (((HA.CompactCech.compactTotal (nerveCover (Pieces.comap (VFC.incl hiL) P))
        (HA.CompactCech.moduleKComplex
          (HA.alphaToCompact (VA.vanishingOpen D.O A.toGA.boundary)))).iCycles (d : ℤ)).hom x))
    (hgerm_val : ∀ T : {T : Finset (Fin (Pieces.comap (VFC.incl hiL) P).parts.card) //
        T.card = d + 1},
      HA.CompactCech.germFamily D.O.openModule W
        (nerveCover (Pieces.comap (VFC.incl hiL) P)) g hg d z T =
      scalarVal P d c
        ((fun j => (nerveEnum P).symm
          ((NerveArrow.pull (VFC.incl hiL) P).vertex
            (nerveEnum (Pieces.comap (VFC.incl hiL) P) j))) ∘
          T.val.orderEmbOfFin T.property) •
        ((HA.alphaToCompact D.O.openModule).res ⟨Set.univ, isCompact_univ⟩
          ((nerveCover (Pieces.comap (VFC.incl hiL) P)).overlap T.val)
          (Set.subset_univ _)).hom (globalCompactGen D)) :
    (HomologicalComplex.homologyMap
      (HA.CompactCech.cechCoeffMap (nerveCover (Pieces.comap (VFC.incl hiL) P))
        (HA.CompactCech.moduleKArrow
          (HA.alphaToCompactMap (VA.vanishingIncl D.O A.toGA.boundary)))) (d : ℤ)).hom
      (((HA.CompactCech.compactTotal (nerveCover (Pieces.comap (VFC.incl hiL) P))
          (HA.CompactCech.moduleKComplex
            (HA.alphaToCompact (VA.vanishingOpen D.O A.toGA.boundary)))).homologyπ
        (d : ℤ)).hom x) =
    HA.CompactCech.cocycleClass
      (HA.CompactCech.compactTotal (nerveCover (Pieces.comap (VFC.incl hiL) P))
        (HA.CompactCech.moduleKComplex (HA.alphaToCompact D.O.openModule)))
      (d : ℤ)
      (HA.CompactCech.topChain (HA.alphaToCompact D.O.openModule)
        (nerveCover (Pieces.comap (VFC.incl hiL) P)) d
        (HA.CompactCech.germFamily D.O.openModule W
          (nerveCover (Pieces.comap (VFC.incl hiL) P)) g hg d z))
      hc_germ := by
  let Q := Pieces.comap (VFC.incl hiL) P
  let u := HA.CompactCech.moduleKArrow
    (HA.alphaToCompactMap (VA.vanishingIncl D.O A.toGA.boundary))
  let K₁ := HA.CompactCech.compactTotal (nerveCover Q)
    (HA.CompactCech.moduleKComplex (HA.alphaToCompact (VA.vanishingOpen D.O A.toGA.boundary)))
  let K₂ := HA.CompactCech.compactTotal (nerveCover Q)
    (HA.CompactCech.moduleKComplex (HA.alphaToCompact D.O.openModule))
  let f := HA.CompactCech.cechCoeffMap (nerveCover Q) u
  have hπ : (HomologicalComplex.homologyMap f (d : ℤ)).hom ((K₁.homologyπ (d : ℤ)).hom x) =
      (K₂.homologyπ (d : ℤ)).hom ((HomologicalComplex.cyclesMap f (d : ℤ)).hom x) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality f (d : ℤ)) x
  change (HomologicalComplex.homologyMap f (d : ℤ)).hom ((K₁.homologyπ (d : ℤ)).hom x) = _
  rw [hπ, HA.CompactCech.cocycleClass]
  congr 1
  apply (ModuleCat.mono_iff_injective (K₂.iCycles (d : ℤ))).mp inferInstance
  have hiL_eq : (K₂.iCycles (d : ℤ)).hom ((HomologicalComplex.cyclesMap f (d : ℤ)).hom x) =
      (f.f (d : ℤ)).hom ((K₁.iCycles (d : ℤ)).hom x) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i f (d : ℤ)) x
  have hk_germ : ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ ↥(K₂.X (d : ℤ))
      (HA.CompactCech.topChain (HA.alphaToCompact D.O.openModule) (nerveCover Q) d
        (HA.CompactCech.germFamily D.O.openModule W (nerveCover Q) g hg d z))) ≫
      K₂.d (d : ℤ) ((d : ℤ) + 1) = 0 := by
    ext
    change (K₂.d (d : ℤ) ((d : ℤ) + 1)).hom
      ((1 : ℚ) • HA.CompactCech.topChain (HA.alphaToCompact D.O.openModule) (nerveCover Q) d
        (HA.CompactCech.germFamily D.O.openModule W (nerveCover Q) g hg d z)) = 0
    rw [one_smul]
    exact hc_germ
  have hiR_eq : (K₂.iCycles (d : ℤ)).hom
      ((K₂.liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ ↥(K₂.X (d : ℤ))
        (HA.CompactCech.topChain (HA.alphaToCompact D.O.openModule) (nerveCover Q) d
          (HA.CompactCech.germFamily D.O.openModule W (nerveCover Q) g hg d z))))
        ((d : ℤ) + 1) (CochainComplex.next ℤ (d : ℤ)) hk_germ).hom (1 : ℚ)) =
      HA.CompactCech.topChain (HA.alphaToCompact D.O.openModule) (nerveCover Q) d
        (HA.CompactCech.germFamily D.O.openModule W (nerveCover Q) g hg d z) := by
    have h := ConcreteCategory.congr_hom
      (K₂.liftCycles_i (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ ↥(K₂.X (d : ℤ))
        (HA.CompactCech.topChain (HA.alphaToCompact D.O.openModule) (nerveCover Q) d
          (HA.CompactCech.germFamily D.O.openModule W (nerveCover Q) g hg d z))))
        ((d : ℤ) + 1) (CochainComplex.next ℤ (d : ℤ)) hk_germ) (1 : ℚ)
    exact h.trans (one_smul ℚ _)
  change (K₂.iCycles (d : ℤ)).hom _ = (K₂.iCycles (d : ℤ)).hom _
  rw [hiL_eq, hiR_eq]
  funext p T
  by_cases hp : p = d
  · subst hp
    have hLHS : ((f.f (p : ℤ)).hom ((K₁.iCycles (p : ℤ)).hom x)) p T =
        ((u.app ((nerveCover Q).overlap T.val)).f ((p : ℤ) - p)).hom
          (((K₁.iCycles (p : ℤ)).hom x) p T) := rfl
    have hxT := hx T
    change (((K₁.iCycles (p : ℤ)).hom x) p T) = _ at hxT
    rw [hLHS, hxT]
    have hRHS : HA.CompactCech.topChain (HA.alphaToCompact D.O.openModule) (nerveCover Q) p
        (HA.CompactCech.germFamily D.O.openModule W (nerveCover Q) g hg p z) p T =
        (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
          ((HA.alphaToCompact D.O.openModule).obj ((nerveCover Q).overlap T.val))
          ((p : ℤ) - p) (by omega)).inv.hom
          (HA.CompactCech.germFamily D.O.openModule W (nerveCover Q) g hg p z T) := by
      unfold HA.CompactCech.topChain
      rw [dif_pos rfl]
    rw [hRHS, hgerm_val T]
    exact nerve_coord_eq P p c s A D hiL T
  · have hneq : (d : ℤ) - (p : ℤ) ≠ 0 := by omega
    have hzero : Limits.IsZero
        (((HA.CompactCech.moduleKComplex (HA.alphaToCompact D.O.openModule)).obj
          ((nerveCover Q).overlap T.val)).X ((d : ℤ) - (p : ℤ))) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ _ hneq
    have hid : 𝟙 (((HA.CompactCech.moduleKComplex (HA.alphaToCompact D.O.openModule)).obj
        ((nerveCover Q).overlap T.val)).X ((d : ℤ) - (p : ℤ))) = 0 :=
      hzero.eq_of_src _ _
    trans (0 : ((HA.CompactCech.moduleKComplex (HA.alphaToCompact D.O.openModule)).obj
      ((nerveCover Q).overlap T.val)).X ((d : ℤ) - (p : ℤ)))
    · exact ConcreteCategory.congr_hom hid _
    · exact (ConcreteCategory.congr_hom hid _).symm

end ExtendCover

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushHtpy
end
