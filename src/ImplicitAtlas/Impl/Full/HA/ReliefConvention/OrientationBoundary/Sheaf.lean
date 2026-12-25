import ImplicitAtlas.Impl.Full.HA.ReliefConvention.KSheaf
import ImplicitAtlas.Impl.Full.HA.ReliefConvention.OrientationInterior
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.Purity.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.SheafEquivalence

/-!
# `H^0 F•` is a sheaf on compacta (Pardon A.6.5, case `X = M`, `N = ∂M`)
-/

noncomputable section
set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.XP.ReliefStalks ImplicitAtlas.Full.XP.SheafImages
open ImplicitAtlas.Impl.Full.HA.ReliefConvention.KSheafAux
open scoped Topology

namespace ImplicitAtlas.Impl.Full.HA.ReliefConvention.OB

variable (R : Type) [CommRing R]

/-! ### Class comparison over compact neighbourhoods gives (ShK3) -/

theorem shKThree_of_comparison {X : Type} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] (G : CompactModule R X)
    (hs : ∀ (K : KSet X) (a : G.obj K), ∃ L : KSet X, K.1 ⊆ interior L.1 ∧
      ∃ (h : K.1 ⊆ L.1) (b : G.obj L), (G.res L K h).hom b = a)
    (hi : ∀ (K L : KSet X), K.1 ⊆ interior L.1 → ∀ (h : K.1 ⊆ L.1) (b : G.obj L),
      (G.res L K h).hom b = 0 →
        ∃ M : KSet X, K.1 ⊆ interior M.1 ∧ ∃ g : M.1 ⊆ L.1, (G.res L M g).hom b = 0) :
    shKThree G := by
  intro K
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · have key : ∀ z : aroundSections (alphaToOpen G) K.1,
        ((alphaCounit G).app (op K)).hom z = 0 → z = 0 := by
      intro z hz
      obtain ⟨U, h, s, rfl⟩ := germ_rep (alphaToOpen G) K z
      have hsK : (insideπ G U K h).hom s = 0 :=
        (congrArg (fun f => f.hom s) (aroundι_alphaCounit G U K h)).symm.trans hz
      obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between K.2 U.2 h
      let L' : KSet X := ⟨L, hL⟩
      have hKL' : K.1 ⊆ L := hKL.trans interior_subset
      have hsL : (G.res L' K hKL').hom ((insideπ G U L' hLU).hom s) = 0 := by
        rw [inside_proj_res]
        exact hsK
      obtain ⟨M, hM, g, hg⟩ := hi K L' hKL hKL' _ hsL
      let W : Opens X := U ⊓ ⟨interior M.1, isOpen_interior⟩
      have hKW : K.1 ⊆ W.1 := fun p hp => ⟨h hp, hM hp⟩
      have hWU : W ≤ U := inf_le_left
      have hs0 : (insideRes G hWU).hom s = 0 := by
        refine inside_elem_ext G W _ _ fun M' hM' => ?_
        rw [inside_res_apply, map_zero]
        have hM'M : M'.1 ⊆ M.1 := fun p hp => interior_subset (hM' hp).2
        have e := inside_proj_res G U L' M' hLU (hM'M.trans g) s
        rw [← e]
        have e2 := diagram_res_res G (U := L') (V := M) (W := M') g hM'M
          ((insideπ G U L' hLU).hom s)
        rw [hg, map_zero] at e2
        exact e2.symm
      have e := germ_res (alphaToOpen G) U W hWU K hKW s
      change (aroundι (alphaToOpen G) W K hKW).hom ((insideRes G hWU).hom s) = _ at e
      rw [hs0, map_zero] at e
      exact e.symm
    intro a b hab
    have h0 := key (a - b : aroundSections (alphaToOpen G) K.1) (by
      erw [map_sub]
      exact sub_eq_zero.2 hab)
    exact sub_eq_zero.1 h0
  · intro a
    obtain ⟨L, hKL, h, b, hb⟩ := hs K a
    let U : Opens X := ⟨interior L.1, isOpen_interior⟩
    obtain ⟨s, hsπ⟩ := inside_mk G U
      (fun M => (G.res L M.1 (M.2.trans interior_subset)).hom b)
      (fun K' L' h' => diagram_res_res G _ _ b)
    refine ⟨(aroundι (alphaToOpen G) U K hKL).hom s, ?_⟩
    have e := congrArg (fun f => f.hom s) (aroundι_alphaCounit G U K hKL)
    exact e.trans ((hsπ K hKL).trans hb)

theorem compactSheaf_H0 {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (F : KComplex R X) (hF : pureK F) : CompactSheafCondition (homologyModuleK F 0) := by
  obtain ⟨-, h1, h2, h3⟩ := (ImplicitAtlas.Full.XP.purity_proved (R := R) (X := X)).1 F hF
  refine ⟨h1, ?_, shKThree_of_comparison R _ ?_ ?_⟩
  · intro A B U D hU hD ha hb da db a b hab
    exact h2 A B U D hU hD ha hb da db a b hab
  · intro K a
    obtain ⟨L, hL, h, b, hb⟩ := (h3 K).1 a
    exact ⟨L, hL, h, b, hb⟩
  · intro K L hL h b hb
    obtain ⟨M, hM, g, hg⟩ := (h3 K).2 L hL h b hb
    exact ⟨M, hM, g, hg⟩

/-! ### The two support families -/

theorem inter_compact_nbhds {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (K : KSet X) : K.1 = ⋂₀ ((fun L : KSet X => L.1) '' {L | K.1 ⊆ interior L.1}) := by
  apply Set.Subset.antisymm
  · rintro y hy _ ⟨L, hL, rfl⟩
    exact interior_subset (hL hy)
  · intro y hy
    by_contra h
    obtain ⟨L, hL, hKL, hLy⟩ := exists_compact_between K.2 (isOpen_compl_singleton (x := y))
      (fun z hz (e : z = y) => h (e ▸ hz))
    exact hLy (hy _ ⟨⟨L, hL⟩, hKL, rfl⟩) rfl

theorem regrade_sub (C : ChainComplex (ModuleCat.{0} R) ℕ) (m q : ℤ)
    (h : ∀ k : ℕ, (k : ℤ) = m - q → Subsingleton ↥(C.homology k)) :
    Subsingleton ↥(((regradeFunctor R m).obj C).homology q) := by
  by_cases hq : m < q
  · exact subsingleton_regrade_homology_of_lt C m q hq
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = m - q := ⟨(m - q).toNat, by omega⟩
    have e : q = m - (k : ℤ) := by omega
    rw [e, regrade_subsingleton_iff]
    exact h k hk

variable (n : ℕ) [NeZero n] (M : Type) [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

instance boundary_locallyCompact : LocallyCompactSpace ↥(boundaryPoints n M) :=
  (isClosed_boundaryPoints n M).isClosedEmbedding_subtypeVal.locallyCompactSpace

theorem tame_boundary : IsTameBoundarySubmanifold n M (boundaryPoints n M) := by
  refine ⟨subset_rfl, isClosed_boundaryPoints n M, fun x => ?_⟩
  refine ⟨chartAt (EuclideanHalfSpace n) x, chart_mem_atlas _ x, mem_chart_source _ x,
    (chartAt (EuclideanHalfSpace n) x).source,
    (chartAt (EuclideanHalfSpace n) x).open_source,
    mem_chart_source _ x, subset_rfl, {y | y.1 0 = 0}, Or.inr (Or.inl rfl), fun z hz => ?_⟩
  have h := interiorPoints_iff_chart (chartAt (EuclideanHalfSpace n) x) (chart_mem_atlas _ x) hz
  show z ∉ interiorPoints n M ↔ (chartAt (EuclideanHalfSpace n) x z).1 0 = 0
  rw [h]
  have h0 : 0 ≤ (chartAt (EuclideanHalfSpace n) x z).1 0 := (chartAt (EuclideanHalfSpace n) x z).2
  constructor
  · intro hn
    exact le_antisymm (not_lt.mp hn) h0
  · intro he
    rw [he]
    exact lt_irrefl _

theorem ambient_homK (m : ℤ) : homK (supportPairK R m (ambientFamily M)) :=
  supportPair_homK R m (ambientFamily M) rfl (fun K => K.2.isClosed)
    (fun _ _ _ h => h) (fun _ _ _ h => h) (fun K => inter_compact_nbhds K)

theorem subspace_homK (m : ℤ) (N : Set M) : homK (supportPairK R m (subspaceFamily N)) := by
  refine supportPair_homK R m (subspaceFamily N) rfl
    (fun K => K.2.isClosed.preimage continuous_subtype_val)
    (fun A B U h => ?_) (fun A B I h => ?_) (fun K => ?_)
  · show (Subtype.val : N → M) ⁻¹' U.1 = _
    rw [h, Set.preimage_union]
    rfl
  · show (Subtype.val : N → M) ⁻¹' I.1 = _
    rw [h, Set.preimage_inter]
    rfl
  · show (Subtype.val : N → M) ⁻¹' K.1 = _
    conv_lhs => rw [inter_compact_nbhds K]
    ext y
    simp only [Set.mem_preimage, Set.mem_sInter, Set.forall_mem_image]
    rfl

theorem relief_homK : homK (boundaryReliefComplex R n M) := by
  have hcone : homK (kCone (subspacePairArrow R n (boundaryPoints n M))) :=
    (ImplicitAtlas.Full.XP.descent_proved (R := R) (X := M)).2.1
      (subspacePairArrow R n (boundaryPoints n M)) (subspace_homK R M _ _) (ambient_homK R M _)
  exact ImplicitAtlas.Impl.Full.HA.HocolimSupport.homK_shift_general R M _ (-1) hcone

theorem relief_weakLower : weakLower (boundaryReliefComplex R n M) := by
  have hsrcL := supportPair_lower R ((n:ℤ)-1) (subspaceFamily (boundaryPoints n M)) n
    (charted_tame n M _ (tame_boundary n M))
    (fun K => K.2.isClosed.preimage continuous_subtype_val)
  have htgtL := supportPair_lower R ((n:ℤ)-1) (ambientFamily M) n (charted_manifold n M)
    (fun K => K.2.isClosed)
  obtain ⟨N0, h0⟩ := ImplicitAtlas.Full.XP.ConePres.lowerVanishing_kCone
    (subspacePairArrow R n (boundaryPoints n M)) hsrcL htgtL
  intro x
  refine ⟨Set.univ, N0 - 1, isOpen_univ, trivial, fun K _ i hi => ?_⟩
  show Subsingleton ↥((shiftComplex
    ((kCone (subspacePairArrow R n (boundaryPoints n M))).obj K) (-1)).homology i)
  rw [subsingleton_shift_neg_one_iff]
  exact h0 K (i-1) (by omega)

/-- At an interior point the subspace column is acyclic. -/
theorem sub_acyclic (m : ℤ) (K : KSet M) (hK : K.1 ⊆ interiorPoints n M) :
    AcyclicCB ((supportPairK R m (subspaceFamily (boundaryPoints n M))).obj K) := by
  have e : (Subtype.val : boundaryPoints n M → M) ⁻¹' K.1 = ∅ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    exact fun h => y.2 (hK h)
  show AcyclicCB ((regradeFunctor R m).obj (singularPair R
    ((Subtype.val : boundaryPoints n M → M) ⁻¹' K.1)ᶜ))
  rw [e, Set.compl_empty]
  exact acyclicCB_regrade_of_subsingleton _ _ fun k =>
    ImplicitAtlas.Full.HA.Impl.ReliefConvention.subsingleton_univ (R := R) k

/-- At a boundary point the ambient column is acyclic. -/
theorem amb_acyclic (m : ℤ) {x : M} (hx : x ∈ boundaryPoints n M) :
    AcyclicCB ((supportPairK R m (ambientFamily M)).obj ⟨{x}, isCompact_singleton⟩) :=
  acyclicCB_regrade_of_subsingleton _ _ fun k => boundary_pointH_vanish (R := R) hx k

theorem relief_stalk (x : M) (i : ℤ) (hi : i ≠ 0) :
    Subsingleton ↥((pointValue (boundaryReliefComplex R n M) x).homology i) := by
  show Subsingleton ↥((shiftComplex (cone ((subspacePairArrow R n (boundaryPoints n M)).app
    ⟨{x}, isCompact_singleton⟩)) (-1)).homology i)
  rw [subsingleton_shift_neg_one_iff]
  by_cases hx : x ∈ boundaryPoints n M
  · rw [subsingleton_congr_iso (coneProjHomologyIso _ (amb_acyclic R n M ((n:ℤ)-1) hx) (i-1))]
    have e : (Subtype.val : boundaryPoints n M → M) ⁻¹' {x} = {⟨x, hx⟩} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
    show Subsingleton ↥(((regradeFunctor R ((n:ℤ)-1)).obj (singularPair R
      ((Subtype.val : boundaryPoints n M → M) ⁻¹' {x})ᶜ)).homology (i-1+1))
    rw [e]
    refine regrade_sub R _ _ _ fun k hk => ?_
    exact ((N_local_models (R := R) (tame_boundary n M) hx).1
      ⟨hx, Set.univ, isOpen_univ, trivial, fun y hy => hy.2⟩).2 k (by
        have := NeZero.ne n
        omega)
  · have hx' : x ∈ interiorPoints n M := by
      by_contra h
      exact hx h
    have hA := sub_acyclic R n M ((n:ℤ)-1) ⟨{x}, isCompact_singleton⟩
      (Set.singleton_subset_iff.mpr hx')
    rw [← subsingleton_congr_iso (coneInclHomologyIso _ hA (i-1))]
    refine regrade_sub R _ _ _ fun k hk => ?_
    exact interior_pointH_vanish (R := R) hx' k (by omega)

theorem relief_pureK : pureK (boundaryReliefComplex R n M) :=
  ⟨relief_homK R n M, relief_stalk R n M, relief_weakLower R n M⟩

theorem cone_sheaf : CompactSheafCondition (orientationConeK R n M) :=
  compactSheaf_H0 R _ (relief_pureK R n M)

end ImplicitAtlas.Impl.Full.HA.ReliefConvention.OB
end
