import ImplicitAtlas.Specs.Full.FA.AugCornerStepCornerParts
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Basic
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceFace.Main

/-!
Machine-checked sign obstruction for `XT3_FLOER_AUG_BDRY_CORNER_VALUE_STEP_CORNER_ORIENT`:

1. `baseCornerRel_relief_two_torsion`: For any stratified atlas `SA`, codimension-one face `t < s`
   (saturated: no `r` with `t < r < s`), and relief cycles `(a0, b0)` on `closedAtlas SA hv t`
   and `a1` on `∂(closedAtlas SA hv s)` matching `GermBoundary` (`faceIncl_* [b0] = [a1]` on
   interior points near `y0`), if `BaseCornerRel SA hv R t s hts I y0 [a1] [a0]` holds, then
   `[a0] + [a0] = 0`.
2. `concrete_2d_corner_neg_holds` and `concrete_2d_corner_pos_false`:
   On the concrete 2D corner `Y = {(x, y) ∈ [0, ∞)^2 | x = 0 ∨ y = 0}`,
   `M0 = {0} × [0, ∞)`, `G = [0, ∞) × {0}`, `A = {(0, 0)}` over `ℤ`, with the standard relief-cycle
   boundary classes `c1 = [[(0,0),(0,1)] - [(0,0),(1,0)]]` and `c0 = [[(0,0)]]`:
   - `CornerSplitRel ℤ ... 1 0 c1 (-c0)` holds, while
   - `¬ CornerSplitRel ℤ ... 1 0 c1 c0`.
-/

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepCornerParts
open ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.GA.Impl.ReliefStalk hiding Rel
open ImplicitAtlas.Full.GA.Impl.ReliefStalk renaming Rel → RelC
open scoped Classical

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000

namespace SignContradiction

/-! ### Part 1: General obstruction on `BaseCornerRel` vs `ReliefCycle` (`Data`) -/

section AbstractObstruction

variable {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S]
  [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : VA.StratifiedAtlas X S ι d)
  (hv : ClosedStratumValid SA) (R : Type) [CommRing R]

private theorem abel_four {G : Type} [AddCommGroup G] (x y z w : G) :
    (x - y) - w - (x - z) = (z - y) - w := by abel

private theorem dd_succ_eq_bd {X : Type} [TopologicalSpace X] (R : Type) [CommRing R] (n : ℕ)
    (c : singularChain R X (n + 1)) : dd (n + 1) c = bd R n c := rfl

private theorem cornerSplitRel_cast_n1 {Y M0 A : Type} [TopologicalSpace Y] [TopologicalSpace M0]
    [TopologicalSpace A] (y1 : Y) (y0 : M0) (a0 : A)
    (f0 : C(M0, Y)) (hf0 : Set.MapsTo f0 ({y0}ᶜ : Set M0) ({y1}ᶜ : Set Y))
    (i0 : C(A, M0)) (hi0 : Set.MapsTo i0 ({a0}ᶜ : Set A) ({y0}ᶜ : Set M0))
    (G : Set Y) {n1 n1' n0 : ℕ} (hn : n1 = n1')
    (c1 : (HA.singularPair R ({y1}ᶜ : Set Y)).homology n1)
    (c0 : (HA.singularPair R ({a0}ᶜ : Set A)).homology n0)
    (h : CornerSplitRel R y1 y0 a0 f0 hf0 i0 hi0 G n1' n0
      ((eqToHom (congrArg (fun k => (HA.singularPair R ({y1}ᶜ : Set Y)).homology k) hn)).hom c1) c0) :
    CornerSplitRel R y1 y0 a0 f0 hf0 i0 hi0 G n1 n0 c1 c0 := by
  subst hn
  exact h

private theorem baseCornerRel_relief_aux (t s : S) (hts : t < s)
    (hsat : ∀ r : S, t < r → r < s → False)
    (I : Finset ι)
    (y0 : GA.BoundaryRegular (closedAtlas SA hv t) I)
    (n1 : ℕ) (hn1_t : GA.regDim (closedAtlas SA hv t) I = n1)
    (U : Opens ((closedAtlas SA hv t).Regular I)) (hy0U : y0.val ∈ U)
    (a0 : singularChain R ↥(bdSet (closedAtlas SA hv t) I) (n1 - 1))
    (b0 : singularChain R ((closedAtlas SA hv t).Regular I) n1)
    (hdata0 : Data (R := R) (B := bdSet (closedAtlas SA hv t) I) n1 (U : Set _) a0 b0)
    (a1 : singularChain R (GA.BoundaryRegular (closedAtlas SA hv s) I) n1)
    (ha1_y1 : RelC R ({inclBd SA hv t s hts I y0}ᶜ : Set _) n1 a1)
    (hgerm : ∀ (y' : (closedAtlas SA hv t).Regular I),
      y' ∈ U → y' ∉ bdSet (closedAtlas SA hv t) I →
      RelC R ({faceIncl SA hv t s hts I y'}ᶜ : Set _) n1 a1 ∧
      ∀ (hm : Set.MapsTo (faceIncl SA hv t s hts I) ({y'}ᶜ : Set _)
          ({faceIncl SA hv t s hts I y'}ᶜ : Set _)),
        pm (R := R) ({y'}ᶜ : Set _) ({faceIncl SA hv t s hts I y'}ᶜ : Set _)
          (faceIncl SA hv t s hts I) hm n1 (cl R ({y'}ᶜ : Set _) n1 b0) =
        cl R ({faceIncl SA hv t s hts I y'}ᶜ : Set _) n1 a1)
    (hrel : CornerSplitRel R
      (inclBd SA hv t s hts I y0) y0.val y0
      (faceIncl SA hv t s hts I)
      (fun _ hz h =>
        hz (kappaReg_injective SA hv t s hts.le I (congrArg Subtype.val (Set.mem_singleton_iff.mp h))))
      ⟨Subtype.val, continuous_subtype_val⟩
      (fun _ hz h => hz (Subtype.ext (Set.mem_singleton_iff.mp h)))
      (otherFaces SA hv t s hts I)
      n1 (n1 - 1)
      (cl R ({inclBd SA hv t s hts I y0}ᶜ : Set _) n1 a1)
      (cl R ({y0}ᶜ : Set _) (n1 - 1) a0)) :
    cl R ({y0}ᶜ : Set _) (n1 - 1) a0 + cl R ({y0}ᶜ : Set _) (n1 - 1) a0 = 0 := by
  let y1 : GA.BoundaryRegular (closedAtlas SA hv s) I := inclBd SA hv t s hts I y0
  let f0 : C((closedAtlas SA hv t).Regular I, GA.BoundaryRegular (closedAtlas SA hv s) I) :=
    faceIncl SA hv t s hts I
  let G : Set (GA.BoundaryRegular (closedAtlas SA hv s) I) := otherFaces SA hv t s hts I
  let i0 : C(↥(bdSet (closedAtlas SA hv t) I), (closedAtlas SA hv t).Regular I) :=
    jB (bdSet (closedAtlas SA hv t) I)
  let c1 := cl R ({y1}ᶜ : Set (GA.BoundaryRegular (closedAtlas SA hv s) I)) n1 a1
  let c0 := cl R ({y0}ᶜ : Set ↥(bdSet (closedAtlas SA hv t) I)) (n1 - 1) a0
  have hf0_inj : Function.Injective f0 := fun x y h =>
    kappaReg_injective SA hv t s hts.le I (congrArg Subtype.val h)
  have hf0_m : Set.MapsTo f0 ({y0.val}ᶜ : Set ((closedAtlas SA hv t).Regular I))
      ({y1}ᶜ : Set (GA.BoundaryRegular (closedAtlas SA hv s) I)) :=
    fun _ hz h => hz (hf0_inj (Set.mem_singleton_iff.mp h))
  have hi0_m : Set.MapsTo i0 ({y0}ᶜ : Set ↥(bdSet (closedAtlas SA hv t) I))
      ({y0.val}ᶜ : Set ((closedAtlas SA hv t).Regular I)) :=
    fun _ hz h => hz (Subtype.ext (Set.mem_singleton_iff.mp h))
  obtain ⟨z1, a, b, z0, hz1, hz0, hsum, hda⟩ := hrel
  obtain ⟨a_abs, ha_abs⟩ := pr_surj (R := R) ({y0.val}ᶜ : Set ((closedAtlas SA hv t).Regular I)) n1 a
  obtain ⟨b_abs, hb_abs⟩ := pr_surj (R := R)
    (Subtype.val ⁻¹' ({y1}ᶜ : Set (GA.BoundaryRegular (closedAtlas SA hv s) I)) : Set ↥G) n1 b
  obtain ⟨z0_abs, hz0_abs⟩ := pr_surj (R := R) ({y0}ᶜ : Set ↥(bdSet (closedAtlas SA hv t) I)) (n1 - 1)
    (((HA.singularPair R ({y0}ᶜ : Set ↥(bdSet (closedAtlas SA hv t) I))).iCycles (n1 - 1)).hom z0)
  obtain ⟨z1_abs, hz1_abs⟩ := pr_surj (R := R)
    ({y1}ᶜ : Set (GA.BoundaryRegular (closedAtlas SA hv s) I)) n1
    (((HA.singularPair R ({y1}ᶜ : Set (GA.BoundaryRegular (closedAtlas SA hv s) I))).iCycles n1).hom z1)
  have hz0_rel : RelC R ({y0}ᶜ : Set ↥(bdSet (closedAtlas SA hv t) I)) (n1 - 1) z0_abs := by
    unfold RelC
    rw [hz0_abs]
    exact ConcreteCategory.congr_hom
      ((HA.singularPair R ({y0}ᶜ : Set ↥(bdSet (closedAtlas SA hv t) I))).iCycles_d (n1 - 1) _) z0
  have hz1_rel : RelC R ({y1}ᶜ : Set (GA.BoundaryRegular (closedAtlas SA hv s) I)) n1 z1_abs := by
    unfold RelC
    rw [hz1_abs]
    exact ConcreteCategory.congr_hom
      ((HA.singularPair R ({y1}ᶜ : Set (GA.BoundaryRegular (closedAtlas SA hv s) I))).iCycles_d n1 _) z1
  have hz0_cl : cl R ({y0}ᶜ : Set ↥(bdSet (closedAtlas SA hv t) I)) (n1 - 1) z0_abs = c0 := by
    rw [cl_of hz0_rel, chainClass_eq _ _ _ hz0_rel z0 hz0_abs.symm]
    exact hz0
  have hz1_cl : cl R ({y1}ᶜ : Set (GA.BoundaryRegular (closedAtlas SA hv s) I)) n1 z1_abs = c1 := by
    rw [cl_of hz1_rel, chainClass_eq _ _ _ hz1_rel z1 hz1_abs.symm]
    exact hz1
  have hsum_supp : z1_abs - push R n1 f0 a_abs -
      push R n1 ⟨Subtype.val, continuous_subtype_val⟩ b_abs ∈
      supp R ({y1}ᶜ : Set (GA.BoundaryRegular (closedAtlas SA hv s) I)) n1 := by
    rw [← pr_eq_zero, map_sub, map_sub, sub_eq_zero, sub_eq_iff_eq_add, hz1_abs]
    have e1 := pairMap_pr R ({y0.val}ᶜ : Set ((closedAtlas SA hv t).Regular I))
      ({y1}ᶜ : Set (GA.BoundaryRegular (closedAtlas SA hv s) I)) f0 hf0_m n1 a_abs
    have e2 := pairMap_pr R
      (Subtype.val ⁻¹' ({y1}ᶜ : Set (GA.BoundaryRegular (closedAtlas SA hv s) I)) : Set ↥G)
      ({y1}ᶜ : Set (GA.BoundaryRegular (closedAtlas SA hv s) I))
      ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) n1 b_abs
    rw [ha_abs] at e1
    rw [hb_abs] at e2
    rw [← e1, ← e2, add_comm]
    exact hsum
  have hdiff_rel : RelC R ({y1}ᶜ : Set (GA.BoundaryRegular (closedAtlas SA hv s) I)) n1
      (z1_abs - a1) := by
    have := rel_add hz1_rel (by simpa using rel_smul (-1 : R) ha1_y1)
    simpa [sub_eq_add_neg] using this
  have hdiff_cl : cl R ({y1}ᶜ : Set (GA.BoundaryRegular (closedAtlas SA hv s) I)) n1
      (z1_abs - a1) = 0 := by
    have hneg : RelC R ({y1}ᶜ : Set (GA.BoundaryRegular (closedAtlas SA hv s) I)) n1 (-a1) := by
      simpa using rel_smul (-1 : R) ha1_y1
    rw [sub_eq_add_neg, cl_add hz1_rel hneg]
    have hclneg : cl R ({y1}ᶜ : Set (GA.BoundaryRegular (closedAtlas SA hv s) I)) n1 (-a1) = -c1 := by
      have := cl_smul (-1 : R) ha1_y1
      simpa [c1] using this
    rw [hz1_cl, hclneg, add_neg_cancel]
  obtain ⟨w_abs, hw_supp⟩ := (cl_eq_zero_iff hdiff_rel).mp hdiff_cl
  have hda_supp : dd n1 a_abs - push R (n1 - 1) i0 z0_abs ∈
      supp R ({y0.val}ᶜ : Set ((closedAtlas SA hv t).Regular I)) (n1 - 1) := by
    have h1 : (HA.singularPair R ({y0.val}ᶜ : Set ((closedAtlas SA hv t).Regular I))).d n1 (n1 - 1)
        (pr R ({y0.val}ᶜ : Set ((closedAtlas SA hv t).Regular I)) n1 a_abs) =
        pr R ({y0.val}ᶜ : Set ((closedAtlas SA hv t).Regular I)) (n1 - 1) (dd n1 a_abs) :=
      ConcreteCategory.congr_hom
        ((HA.singularPairProj R ({y0.val}ᶜ : Set ((closedAtlas SA hv t).Regular I))).comm n1 (n1 - 1))
        a_abs
    have h2 := pairMap_pr R ({y0}ᶜ : Set ↥(bdSet (closedAtlas SA hv t) I))
      ({y0.val}ᶜ : Set ((closedAtlas SA hv t).Regular I)) i0 hi0_m (n1 - 1) z0_abs
    rw [← pr_eq_zero, map_sub, sub_eq_zero, ← h1, ha_abs, hda, ← hz0_abs]
    exact h2
  obtain ⟨C1, hC1, hC1c, hsumC1⟩ := compact_supp hsum_supp
  obtain ⟨C2, hC2, hC2c, hwC2⟩ := compact_supp hw_supp
  obtain ⟨C3, hC3, hC3c, hdaC3⟩ := compact_supp hda_supp
  obtain ⟨C4, hC4, hC4c, hz0C4⟩ := compact_rel hz0_rel
  have hB0 : IsClosed (bdSet (closedAtlas SA hv t) I) :=
    ((closedAtlas SA hv t).charts.bd_closed I).preimage continuous_subtype_val
  let Nset : Set ((closedAtlas SA hv t).Regular I) :=
    (U : Set _) ∩ f0 ⁻¹' (C1 ∪ C2)ᶜ ∩ C3ᶜ ∩ (Subtype.val '' C4)ᶜ
  have hNopen : IsOpen Nset := by
    refine ((U.2.inter ?_).inter hC3c.isClosed.isOpen_compl).inter
      (hC4c.image continuous_subtype_val).isClosed.isOpen_compl
    exact (hC1c.union hC2c).isClosed.isOpen_compl.preimage f0.continuous
  let N : Opens ((closedAtlas SA hv t).Regular I) := ⟨Nset, hNopen⟩
  have hy0N : y0.val ∈ N := by
    refine ⟨⟨⟨hy0U, ?_⟩, ?_⟩, ?_⟩
    · intro hmem
      rcases hmem with h1 | h2
      · exact hC1 h1 rfl
      · exact hC2 h2 rfl
    · exact fun h3 => hC3 h3 rfl
    · rintro ⟨w, hw, heq⟩
      exact hC4 hw (Subtype.ext heq)
  have hdata_a : Data (R := R) (B := bdSet (closedAtlas SA hv t) I) n1 (N : Set _) (-z0_abs) a_abs := by
    constructor
    · have hneg : RelC R C4 (n1 - 1) (-z0_abs) := by
        simpa using rel_smul (-1 : R) hz0C4
      refine rel_mono (fun w hw => ?_) hneg
      intro hmem
      exact hmem.2 ⟨w, hw, rfl⟩
    · have e : dd n1 a_abs + push R (n1 - 1) (jB (bdSet (closedAtlas SA hv t) I)) (-z0_abs) =
          dd n1 a_abs - push R (n1 - 1) i0 z0_abs := by
        rw [map_neg, sub_eq_add_neg]
      rw [e]
      exact supp_mono (A := C3) (B := (N : Set _)ᶜ) (fun x hx hmem => hmem.1.2 hx) (n1 - 1) hdaC3
  have hG_closed : IsClosed G := by
    have hGeq : G = ⋃ (r : S) (_ : r < s ∧ r ≠ t),
        {z : GA.BoundaryRegular (closedAtlas SA hv s) I | SA.chartLevel I z.val.val.val ≤ r} := by
      ext z
      simp only [G, otherFaces, Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨r, h1, h2, h3⟩; exact ⟨r, ⟨h1, h2⟩, h3⟩
      · rintro ⟨r, ⟨h1, h2⟩, h3⟩; exact ⟨r, h1, h2, h3⟩
    rw [hGeq]
    refine isClosed_iUnion_of_finite fun r => isClosed_iUnion_of_finite fun _ => ?_
    have hc : IsClosed {x : SA.atlas.charts.space I | SA.chartLevel I x ≤ r} :=
      VA.isClosed_closedStratum (SA.chartStratification I) r
    exact hc.preimage (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))
  have hf0_not_G : ∀ y' : (closedAtlas SA hv t).Regular I,
      y' ∉ bdSet (closedAtlas SA hv t) I → f0 y' ∉ G := by
    intro y' hy' ⟨r, hrs, hrt, hle⟩
    have hlt_y' : ¬ SA.chartLevel I y'.val.val < t := hy'
    have heq_t : SA.chartLevel I y'.val.val = t :=
      lt_or_eq_of_le y'.val.property |>.resolve_left hlt_y'
    change SA.chartLevel I y'.val.val ≤ r at hle
    rw [heq_t] at hle
    exact hsat r (lt_of_le_of_ne hle hrt.symm) hrs
  have hf0_open_img : f0 '' ((bdSet (closedAtlas SA hv t) I)ᶜ : Set _) = Gᶜ := by
    ext z
    constructor
    · rintro ⟨y', hy', rfl⟩
      exact hf0_not_G y' hy'
    · intro hz
      have hzs : SA.chartLevel I z.val.val.val < s := z.property
      have heq_t : SA.chartLevel I z.val.val.val = t := by
        by_contra hne
        exact hz ⟨SA.chartLevel I z.val.val.val, hzs, hne, le_rfl⟩
      let y' : (closedAtlas SA hv t).Regular I := ⟨⟨z.val.val.val, le_of_eq heq_t⟩, z.val.property⟩
      refine ⟨y', ?_, ?_⟩
      · intro hlt
        change SA.chartLevel I z.val.val.val < t at hlt
        rw [heq_t] at hlt
        exact lt_irrefl t hlt
      · exact Subtype.ext (Subtype.ext (Subtype.ext rfl))
  have hf0_bij : ∀ (y' : (closedAtlas SA hv t).Regular I)
      (hy' : y' ∉ bdSet (closedAtlas SA hv t) I)
      (hm : Set.MapsTo f0 ({y'}ᶜ : Set _) ({f0 y'}ᶜ : Set _)),
      Function.Bijective (pm (R := R) ({y'}ᶜ : Set _) ({f0 y'}ᶜ : Set _) f0 hm n1) := by
    intro y' hy' hm
    let V : Set ((closedAtlas SA hv t).Regular I) := (bdSet (closedAtlas SA hv t) I)ᶜ
    let inclV : C(↥V, (closedAtlas SA hv t).Regular I) := ⟨Subtype.val, continuous_subtype_val⟩
    let fV : C(↥V, GA.BoundaryRegular (closedAtlas SA hv s) I) := f0.comp inclV
    have hV_open : IsOpen V := hB0.isOpen_compl
    have hfV_emb : IsOpenEmbedding fV := by
      have h1 : Topology.IsInducing (fun z : (closedAtlas SA hv t).Regular I => z.val.val) :=
        Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
      have h_ind : Topology.IsInducing f0 :=
        Topology.IsInducing.of_comp f0.continuous
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)) h1
      have h_emb : Topology.IsEmbedding fV :=
        (Topology.IsEmbedding.mk h_ind hf0_inj).comp Topology.IsEmbedding.subtypeVal
      refine Topology.IsOpenEmbedding.mk h_emb ?_
      have hr : Set.range fV = f0 '' V := Set.range_comp f0 Subtype.val ▸ by
        rw [Subtype.range_coe]
      rw [hr, hf0_open_img]
      exact hG_closed.isOpen_compl
    let A' : Set ↥V := Subtype.val ⁻¹' ({y'}ᶜ : Set _)
    have h1 : Set.MapsTo inclV A' ({y'}ᶜ : Set _) := fun _ h => h
    have h2 : Set.MapsTo fV A' ({f0 y'}ᶜ : Set _) := fun x hx => hm hx
    have b1 := emb_bij (R := R) inclV hV_open.isOpenEmbedding_subtypeVal {y'} isClosed_singleton
      (Set.singleton_subset_iff.mpr ⟨⟨y', hy'⟩, rfl⟩) A' rfl h1 n1
    have b2 := emb_bij (R := R) fV hfV_emb {f0 y'} isClosed_singleton
      (Set.singleton_subset_iff.mpr ⟨⟨y', hy'⟩, rfl⟩) A' (by
        ext x
        simp only [A', Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, fV, inclV,
          ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        exact ⟨fun h e => h (hf0_inj e), fun h e => h (congrArg f0 e)⟩) h2 n1
    have hcomp : (pm (R := R) ({y'}ᶜ : Set _) ({f0 y'}ᶜ : Set _) f0 hm n1 : _ → _) ∘
        pm A' ({y'}ᶜ : Set _) inclV h1 n1 =
        pm A' ({f0 y'}ᶜ : Set _) fV h2 n1 := by
      funext x
      exact pm_comp (R := R) inclV h1 f0 hm n1 x
    rw [← Function.Bijective.of_comp_iff _ b1, hcomp]
    exact b2
  have hcl_eq : ∀ (y' : {y' : (closedAtlas SA hv t).Regular I // y' ∉ bdSet (closedAtlas SA hv t) I})
      (hy'N : y'.1 ∈ N),
      cl R ({y'.1}ᶜ : Set _) n1 a_abs = cl R ({y'.1}ᶜ : Set _) n1 b0 := by
    intro y' hy'N
    have hm : Set.MapsTo f0 ({y'.1}ᶜ : Set _) ({f0 y'.1}ᶜ : Set _) :=
      fun _ hz h => hz (hf0_inj (Set.mem_singleton_iff.mp h))
    apply (hf0_bij y'.1 y'.2 hm).injective
    obtain ⟨ha1', hgm⟩ := hgerm y'.1 hy'N.1.1.1 y'.2
    rw [hgm hm]
    have ha_rel : RelC R ({y'.1}ᶜ : Set _) n1 a_abs := data_relI hdata_a y'.1 hy'N y'.2
    rw [(pm_cl (R := R) f0 hm ha_rel).2]
    have hC1_sub : C1 ⊆ ({f0 y'.1}ᶜ : Set _) := fun z hz h =>
      hy'N.1.1.2 (Or.inl (Set.mem_singleton_iff.mp h ▸ hz))
    have hC2_sub : C2 ⊆ ({f0 y'.1}ᶜ : Set _) := fun z hz h =>
      hy'N.1.1.2 (Or.inr (Set.mem_singleton_iff.mp h ▸ hz))
    have hG_sub : G ⊆ ({f0 y'.1}ᶜ : Set _) := fun z hz h =>
      hf0_not_G y'.1 y'.2 (Set.mem_singleton_iff.mp h ▸ hz)
    have hpush_rel : RelC R ({f0 y'.1}ᶜ : Set _) n1 (push R n1 f0 a_abs) :=
      (pm_cl (R := R) f0 hm ha_rel).1
    have hb_supp' : push R n1 ⟨Subtype.val, continuous_subtype_val⟩ b_abs ∈
        supp R ({f0 y'.1}ᶜ : Set _) n1 :=
      supp_mono hG_sub n1 (push_mem_supp R G n1 b_abs)
    have hsum' : z1_abs - push R n1 f0 a_abs ∈ supp R ({f0 y'.1}ᶜ : Set _) n1 := by
      have h1 := supp_mono hC1_sub n1 hsumC1
      have h2 := Submodule.add_mem _ h1 hb_supp'
      simpa [sub_add_cancel] using h2
    have hw' : (z1_abs - a1) - bd R n1 w_abs ∈ supp R ({f0 y'.1}ᶜ : Set _) n1 :=
      supp_mono hC2_sub n1 hwC2
    have hdiff_supp : (push R n1 f0 a_abs - a1) - bd R n1 w_abs ∈
        supp R ({f0 y'.1}ᶜ : Set _) n1 := by
      have h := Submodule.sub_mem _ hw' hsum'
      rwa [abel_four] at h
    have hrel_sub : RelC R ({f0 y'.1}ᶜ : Set _) n1 (push R n1 f0 a_abs - a1) := by
      have := rel_add hpush_rel (by simpa using rel_smul (-1 : R) ha1')
      simpa [sub_eq_add_neg] using this
    have hzero : cl R ({f0 y'.1}ᶜ : Set _) n1 (push R n1 f0 a_abs - a1) = 0 :=
      (cl_eq_zero_iff hrel_sub).mpr ⟨w_abs, hdiff_supp⟩
    have hneg_cl : cl R ({f0 y'.1}ᶜ : Set _) n1 (-a1) = -cl R ({f0 y'.1}ᶜ : Set _) n1 a1 := by
      have := cl_smul (-1 : R) ha1'
      simpa using this
    rw [sub_eq_add_neg, cl_add hpush_rel (by simpa using rel_smul (-1 : R) ha1'),
      hneg_cl, add_neg_eq_zero] at hzero
    exact hzero
  have datum : ∀ (N₀ : Opens ((closedAtlas SA hv t).Regular I)), y0.val ∈ N₀ →
      Nonempty (Datum R (bdSet (closedAtlas SA hv t) I) n1 N₀ y0) := by
    intro N₀ hN₀
    obtain ⟨m, hm, χ, hy0χ, hχ⟩ := half_chart (closedAtlas SA hv t) I y0.val y0.property
    have hm' : n1 = m + 1 := hn1_t.symm.trans hm
    rw [hm']
    exact exists_datum R hB0 m χ hχ y0 hy0χ N₀ hN₀
  obtain ⟨Φ, hΦ⟩ := exists_bdStalk (R := R) (B := bdSet (closedAtlas SA hv t) I) (n := n1)
    hB0 y0 datum
  have hdata0N : Data (R := R) (B := bdSet (closedAtlas SA hv t) I) n1 (N : Set _) a0 b0 :=
    data_mono (fun x hx => hx.1.1.1) hdata0
  obtain ⟨s0, hs0⟩ := exists_data_sec hB0 N hdata0N
  have hs_a : ∀ (y' : {y' : (closedAtlas SA hv t).Regular I // y' ∉ bdSet (closedAtlas SA hv t) I})
      (hy'N : y'.1 ∈ N),
      ev n1 N y' hy'N s0 = cl R ({y'.1}ᶜ : Set _) n1 a_abs := fun y' hy'N =>
    (hs0 y' hy'N).trans (hcl_eq y' hy'N).symm
  have h1 := hΦ N hy0N a0 b0 hdata0N s0 hs0
  have h2 := hΦ N hy0N (-z0_abs) a_abs hdata_a s0 hs_a
  have hneg_eq : cl R ({y0}ᶜ : Set ↥(bdSet (closedAtlas SA hv t) I)) (n1 - 1) (-z0_abs) = -c0 := by
    have := cl_smul (-1 : R) hz0_rel
    rw [hz0_cl] at this
    simpa using this
  have heq : c0 = -c0 := h1.symm.trans (h2.trans hneg_eq)
  have : c0 + c0 = c0 + -c0 := congrArg (c0 + ·) heq
  simpa using this

theorem baseCornerRel_relief_two_torsion (t s : S) (hts : t < s)
    (hsat : ∀ r : S, t < r → r < s → False)
    (I : Finset ι)
    (y0 : GA.BoundaryRegular (closedAtlas SA hv t) I)
    (hdim : GA.regDim (closedAtlas SA hv t) I = GA.regDim (closedAtlas SA hv s) I - 1)
    (U : Opens ((closedAtlas SA hv t).Regular I)) (hy0U : y0.val ∈ U)
    (a0 : singularChain R ↥(bdSet (closedAtlas SA hv t) I)
      (GA.regDim (closedAtlas SA hv t) I - 1))
    (b0 : singularChain R ((closedAtlas SA hv t).Regular I)
      (GA.regDim (closedAtlas SA hv t) I))
    (hdata0 : Data (R := R) (B := bdSet (closedAtlas SA hv t) I)
      (GA.regDim (closedAtlas SA hv t) I) (U : Set _) a0 b0)
    (a1 : singularChain R (GA.BoundaryRegular (closedAtlas SA hv s) I)
      (GA.regDim (closedAtlas SA hv t) I))
    (ha1_y1 : RelC R ({inclBd SA hv t s hts I y0}ᶜ : Set _)
      (GA.regDim (closedAtlas SA hv t) I) a1)
    (hgerm : ∀ (y' : (closedAtlas SA hv t).Regular I),
      y' ∈ U → y' ∉ bdSet (closedAtlas SA hv t) I →
      RelC R ({faceIncl SA hv t s hts I y'}ᶜ : Set _) (GA.regDim (closedAtlas SA hv t) I) a1 ∧
      ∀ (hm : Set.MapsTo (faceIncl SA hv t s hts I) ({y'}ᶜ : Set _)
          ({faceIncl SA hv t s hts I y'}ᶜ : Set _)),
        pm (R := R) ({y'}ᶜ : Set _) ({faceIncl SA hv t s hts I y'}ᶜ : Set _)
          (faceIncl SA hv t s hts I) hm (GA.regDim (closedAtlas SA hv t) I)
          (cl R ({y'}ᶜ : Set _) (GA.regDim (closedAtlas SA hv t) I) b0) =
        cl R ({faceIncl SA hv t s hts I y'}ᶜ : Set _) (GA.regDim (closedAtlas SA hv t) I) a1) :
    let c1 : GA.boundaryLine (closedAtlas SA hv s) I
        (inclBd SA hv t s hts I y0).val (inclBd SA hv t s hts I y0).property R :=
      (eqToHom (congrArg (fun k => (HA.singularPair R ({inclBd SA hv t s hts I y0}ᶜ : Set _)).homology k) hdim)).hom
        (cl R ({inclBd SA hv t s hts I y0}ᶜ : Set _) (GA.regDim (closedAtlas SA hv t) I) a1)
    let c0 : GA.boundaryLine (closedAtlas SA hv t) I y0.val y0.property R :=
      cl R ({y0}ᶜ : Set _) (GA.regDim (closedAtlas SA hv t) I - 1) a0
    BaseCornerRel SA hv R t s hts I y0 c1 c0 → c0 + c0 = 0 := by
  intro c1 c0 hrel
  exact baseCornerRel_relief_aux SA hv R t s hts hsat I y0
    (GA.regDim (closedAtlas SA hv t) I) rfl U hy0U a0 b0 hdata0 a1 ha1_y1 hgerm
    (cornerSplitRel_cast_n1 R _ _ _ _ _ _ _ _ hdim _ _ hrel)

end AbstractObstruction

/-! ### Part 2: Concrete 2D corner `[0, ∞)^2` counterexample over `ℤ` -/

section Concrete2D

/-- The boundary of the first quadrant `Y = {(x, y) ∈ [0, ∞)^2 | x = 0 ∨ y = 0}`. -/
def CornerY : Type := {p : ℝ × ℝ // 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ (p.1 = 0 ∨ p.2 = 0)}

instance : TopologicalSpace CornerY := inferInstanceAs (TopologicalSpace (Subtype _))
instance : T2Space CornerY := inferInstanceAs (T2Space (Subtype _))

/-- The face `M0 = [0, ∞)` (representing `{0} × [0, ∞)`). -/
def FaceM0 : Type := Set.Ici (0 : ℝ)

instance : TopologicalSpace FaceM0 := inferInstanceAs (TopologicalSpace (Set.Ici (0 : ℝ)))
instance : T2Space FaceM0 := inferInstanceAs (T2Space (Set.Ici (0 : ℝ)))

def y1Pt : CornerY := ⟨(0, 0), le_rfl, le_rfl, Or.inl rfl⟩
def y0Pt : FaceM0 := ⟨0, Set.left_mem_Ici⟩
def y1M0Pt : FaceM0 := ⟨1, show (0 : ℝ) ≤ 1 from zero_le_one⟩

/-- The boundary `B0 = {(0, 0)} ⊆ M0` and corner point `A = ↥B0`. -/
def faceB0 : Set FaceM0 := {y0Pt}

abbrev CornerA : Type := ↥faceB0

def a0Pt : CornerA := ⟨y0Pt, rfl⟩

def f0Map : C(FaceM0, CornerY) where
  toFun t := ⟨(0, t.1), le_rfl, t.2, Or.inl rfl⟩
  continuous_toFun :=
    (continuous_const.prod_mk continuous_subtype_val).subtype_mk _

def i0Map : C(CornerA, FaceM0) := jB faceB0

def otherG : Set CornerY := {p | p.1.2 = 0}

theorem f0Map_mapsTo : Set.MapsTo f0Map ({y0Pt}ᶜ : Set FaceM0) ({y1Pt}ᶜ : Set CornerY) := by
  intro t ht h
  apply ht
  have h2 : t.1 = 0 := congrArg (fun p : CornerY => p.1.2) (Set.mem_singleton_iff.mp h)
  exact Subtype.ext h2

theorem i0Map_mapsTo : Set.MapsTo i0Map ({a0Pt}ᶜ : Set CornerA) ({y0Pt}ᶜ : Set FaceM0) :=
  fun _ hu h => hu (Subtype.ext (Set.mem_singleton_iff.mp h))

/-- Simplex `[0, 1]` in `FaceM0`: `u ↦ u.1 1`. -/
def segM0 : C(Pt 1, FaceM0) where
  toFun u := ⟨((u.1 (1 : Fin 2) : NNReal) : ℝ), NNReal.coe_nonneg _⟩
  continuous_toFun :=
    (NNReal.continuous_coe.comp ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val)).subtype_mk _

/-- Simplex `[(0,0), (1,0)]` in `otherG`. -/
def segG : C(Pt 1, ↥otherG) where
  toFun u := ⟨⟨(((u.1 (1 : Fin 2) : NNReal) : ℝ), 0), NNReal.coe_nonneg _, le_rfl, Or.inr rfl⟩, rfl⟩
  continuous_toFun :=
    (((NNReal.continuous_coe.comp ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val)).prod_mk
      continuous_const).subtype_mk _).subtype_mk _

/-- The 0-simplex at the corner point `a0Pt`. -/
def ptA : C(Pt 0, CornerA) := ContinuousMap.const (Pt 0) a0Pt

theorem pt0_val (u : Pt 0) : u.val (0 : Fin 1) = 1 := by
  have h : ∑ i : Fin 1, u.val i = 1 := u.property
  rw [Fin.sum_univ_one] at h
  exact h

theorem segM0_coface0 : segM0.comp (coface 0 0) = ContinuousMap.const (Pt 0) y1M0Pt := by
  apply ContinuousMap.ext
  intro u
  apply Subtype.ext
  show ((coface 0 0 u).val (1 : Fin 2) : ℝ) = 1
  rw [coface_val, Fin.sum_univ_one]
  simp [pt0_val u]

theorem segM0_coface1 : segM0.comp (coface 0 1) = i0Map.comp ptA := by
  apply ContinuousMap.ext
  intro u
  apply Subtype.ext
  show ((coface 0 1 u).val (1 : Fin 2) : ℝ) = 0
  rw [coface_val, Fin.sum_univ_one]
  simp

theorem segG_coface0 : (⟨Subtype.val, continuous_subtype_val⟩ : C(↥otherG, CornerY)).comp
    (segG.comp (coface 0 0)) =
    ContinuousMap.const (Pt 0) ⟨(1, 0), zero_le_one, le_rfl, Or.inr rfl⟩ := by
  apply ContinuousMap.ext
  intro u
  apply Subtype.ext
  apply Prod.ext
  · show ((coface 0 0 u).val (1 : Fin 2) : ℝ) = 1
    rw [coface_val, Fin.sum_univ_one]
    simp [pt0_val u]
  · rfl

theorem segG_coface1 : (⟨Subtype.val, continuous_subtype_val⟩ : C(↥otherG, CornerY)).comp
    (segG.comp (coface 0 1)) = ContinuousMap.const (Pt 0) y1Pt := by
  apply ContinuousMap.ext
  intro u
  apply Subtype.ext
  apply Prod.ext
  · show ((coface 0 1 u).val (1 : Fin 2) : ℝ) = 0
    rw [coface_val, Fin.sum_univ_one]
    simp
  · rfl

/-- The standard boundary cycle `a1 = [v0, v2] - [v0, v1]` of a relief cycle on `[0, ∞)^2`. -/
def a1Chain : singularChain ℤ CornerY 1 :=
  push ℤ 1 f0Map (single ℤ segM0 1) -
    push ℤ 1 ⟨Subtype.val, continuous_subtype_val⟩ (single ℤ segG 1)

/-- The matching corner cycle `a0 = +[v0]` of the relief cycle on `M0` with `d(segM0) = -i0(a0)`. -/
def a0Chain : singularChain ℤ CornerA 0 := single ℤ ptA 1

theorem a1Chain_rel : RelC ℤ ({y1Pt}ᶜ : Set CornerY) 1 a1Chain := by
  rw [rel_succ]
  unfold a1Chain
  rw [map_sub, push_bd, push_bd, bd_single, bd_single, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
    map_add, map_neg, push_single]
  have h1 : f0Map.comp (segM0.comp (coface 0 1)) = ContinuousMap.const (Pt 0) y1Pt := by
    rw [segM0_coface1]; ext u; rfl
  have h2 : (⟨Subtype.val, continuous_subtype_val⟩ : C(↥otherG, CornerY)).comp
      (segG.comp (coface 0 1)) = ContinuousMap.const (Pt 0) y1Pt := segG_coface1
  rw [h1, h2]
  have hsub : (single ℤ (f0Map.comp (segM0.comp (coface 0 0))) 1 +
      -(single ℤ (ContinuousMap.const (Pt 0) y1Pt) 1)) -
      (single ℤ ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥otherG, CornerY)).comp
        (segG.comp (coface 0 0))) 1 +
      -(single ℤ (ContinuousMap.const (Pt 0) y1Pt) 1)) =
      single ℤ (f0Map.comp (segM0.comp (coface 0 0))) 1 -
      single ℤ ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥otherG, CornerY)).comp
        (segG.comp (coface 0 0))) 1 := by abel
  rw [hsub]
  refine Submodule.sub_mem _ (single_mem_supp ℤ ?_ 1) (single_mem_supp ℤ ?_ 1)
  · rintro _ ⟨u, rfl⟩ h
    have := congrArg (fun p : CornerY => p.1.2) (Set.mem_singleton_iff.mp h)
    rw [ContinuousMap.comp_apply, segM0_coface0] at this
    norm_num [y1Pt, f0Map, y1M0Pt] at this
  · rintro _ ⟨u, rfl⟩ h
    have := congrArg (fun p : CornerY => p.1.1) (Set.mem_singleton_iff.mp h)
    rw [segG_coface0] at this
    norm_num [y1Pt] at this

def c1Class : (HA.singularPair ℤ ({y1Pt}ᶜ : Set CornerY)).homology 1 :=
  cl ℤ ({y1Pt}ᶜ : Set CornerY) 1 a1Chain

def c0Class : (HA.singularPair ℤ ({a0Pt}ᶜ : Set CornerA)).homology 0 :=
  cl ℤ ({a0Pt}ᶜ : Set CornerA) 0 a0Chain

/-- With the CORRECT sign (`-c0Class`), `CornerSplitRel` holds! -/
theorem concrete_2d_corner_neg_holds :
    CornerSplitRel ℤ y1Pt y0Pt a0Pt f0Map f0Map_mapsTo i0Map i0Map_mapsTo otherG 1 0
      c1Class (-c0Class) := by
  obtain ⟨z1, hz1⟩ := lift_cycle (HA.singularPair ℤ ({y1Pt}ᶜ : Set CornerY)) 1
    (pr ℤ ({y1Pt}ᶜ : Set CornerY) 1 a1Chain) a1Chain_rel
  have hneg_rel : RelC ℤ ({a0Pt}ᶜ : Set CornerA) 0 (-a0Chain) := rel_zero _ _
  obtain ⟨z0, hz0⟩ := lift_cycle (HA.singularPair ℤ ({a0Pt}ᶜ : Set CornerA)) 0
    (pr ℤ ({a0Pt}ᶜ : Set CornerA) 0 (-a0Chain)) hneg_rel
  refine ⟨z1, pr ℤ ({y0Pt}ᶜ : Set FaceM0) 1 (single ℤ segM0 1),
    pr ℤ (Subtype.val ⁻¹' ({y1Pt}ᶜ : Set CornerY) : Set ↥otherG) 1 (-single ℤ segG 1),
    z0, ?_, ?_, ?_, ?_⟩
  · rw [← chainClass_eq _ _ _ a1Chain_rel z1 hz1, ← cl_of a1Chain_rel]; rfl
  · rw [← chainClass_eq _ _ _ hneg_rel z0 hz0, ← cl_of hneg_rel]
    have := cl_smul (-1 : ℤ) (rel_zero (R := ℤ) ({a0Pt}ᶜ : Set CornerA) a0Chain)
    simpa [c0Class] using this
  · rw [hz1, pairMap_pr, pairMap_pr]
    rw [map_neg, ← map_add]
    congr 1
    unfold a1Chain
    rw [sub_eq_add_neg]
  · rw [hz0, pairMap_pr]
    have hd1 : ((HA.singularPair ℤ ({y0Pt}ᶜ : Set FaceM0)).d 1 0).hom
        (pr ℤ ({y0Pt}ᶜ : Set FaceM0) 1 (single ℤ segM0 1)) =
        pr ℤ ({y0Pt}ᶜ : Set FaceM0) 0 (bd ℤ 0 (single ℤ segM0 1)) :=
      proj_d ℤ ({y0Pt}ᶜ : Set FaceM0) 0 (single ℤ segM0 1)
    rw [hd1, bd_single, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul]
    rw [segM0_coface0, segM0_coface1, map_add, map_neg, map_neg]
    have h0 : pr ℤ ({y0Pt}ᶜ : Set FaceM0) 0 (single ℤ (ContinuousMap.const (Pt 0) y1M0Pt) 1) = 0 := by
      rw [pr_eq_zero]
      refine single_mem_supp ℤ ?_ 1
      rintro _ ⟨u, rfl⟩ h
      have := congrArg Subtype.val (Set.mem_singleton_iff.mp h)
      norm_num [y0Pt, y1M0Pt] at this
    rw [h0, zero_add]
    unfold a0Chain
    rw [push_single, map_neg]

/-- `c0Class + c0Class ≠ 0` in `H_0(Unit, ∅; ℤ) ≅ ℤ`. -/
theorem two_c0Class_ne_zero : c0Class + c0Class ≠ 0 := by
  intro h
  have h2 : cl ℤ ({a0Pt}ᶜ : Set CornerA) 0 (a0Chain + a0Chain) = 0 := by
    rw [cl_add (rel_zero _ _) (rel_zero _ _)]
    exact h
  obtain ⟨q, hq⟩ := (cl_eq_zero_iff (rel_zero _ _)).mp h2
  let ε : singularChain ℤ CornerA 0 →+ ℤ := Finsupp.liftAddHom (fun _ => AddMonoidHom.id ℤ)
  have hε_single : ∀ (σ : C(Pt 0, CornerA)) (r : ℤ), ε (single ℤ σ r) = r := fun σ r => by
    change Finsupp.liftAddHom (fun _ => AddMonoidHom.id ℤ) (Finsupp.single σ r) = r
    exact Finsupp.liftAddHom_apply_single _ σ r
  have hε_supp : ∀ x ∈ supp ℤ ({a0Pt}ᶜ : Set CornerA) 0, ε x = 0 := by
    intro x hx
    have hsub : ({a0Pt}ᶜ : Set CornerA) = ∅ := by
      ext u
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
        not_not]
      exact Subtype.ext u.2
    rw [hsub] at hx
    have h0 : (x : C(Pt 0, CornerA) →₀ ℤ) = 0 := by
      refine Finsupp.ext fun σ => ?_
      by_contra hne
      have hmem : σ ∈ (x : C(Pt 0, CornerA) →₀ ℤ).support := Finsupp.mem_support_iff.mpr hne
      have hrg := (Finsupp.mem_supported ℤ (x : C(Pt 0, CornerA) →₀ ℤ)).mp hx hmem
      exact hrg ⟨⟨fun _ => 1, (Fin.sum_univ_one _).trans rfl⟩, rfl⟩
    change ε (x : C(Pt 0, CornerA) →₀ ℤ) = 0
    rw [h0, map_zero]
  have hε_bd : ∀ z : singularChain ℤ CornerA 1, ε (bd ℤ 0 z) = 0 := fun z => by
    refine chain_induction ℤ 1 (P := fun z => ε (bd ℤ 0 z) = 0) ?_ ?_ ?_ z
    · show ε (bd ℤ 0 0) = 0; rw [map_zero, map_zero]
    · intro x y hx hy
      show ε (bd ℤ 0 (x + y)) = 0
      rw [map_add, map_add, hx, hy, add_zero]
    · intro σ a
      show ε (bd ℤ 0 (single ℤ σ a)) = 0
      have h1 : bd ℤ 0 (single ℤ σ a) = a • bd ℤ 0 (single ℤ σ 1) := by
        have : single ℤ σ a = a • single ℤ σ 1 := by
          change Finsupp.single σ a = a • Finsupp.single σ (1 : ℤ)
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [this, map_smul]
      rw [h1, bd_single, Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
        smul_add, smul_neg, map_add, map_neg]
      have hs : ∀ τ : C(Pt 0, CornerA), a • single ℤ τ 1 = single ℤ τ a := fun τ => by
        change a • Finsupp.single τ (1 : ℤ) = Finsupp.single τ a
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hs, hs, hε_single, hε_single, add_neg_cancel]
  have hε0 := hε_supp _ hq
  rw [map_sub, hε_bd q, sub_zero, map_add] at hε0
  have hεa0 : ε a0Chain = 1 := hε_single ptA 1
  rw [hεa0] at hε0
  omega

private theorem f0Map_bij (y' : FaceM0) (hy' : y' ∉ ({y0Pt} : Set FaceM0))
    (hm : Set.MapsTo f0Map ({y'}ᶜ : Set FaceM0) ({f0Map y'}ᶜ : Set CornerY)) :
    Function.Bijective (pm (R := ℤ) ({y'}ᶜ : Set FaceM0) ({f0Map y'}ᶜ : Set CornerY) f0Map hm 1) := by
  have hB0 : IsClosed ({y0Pt} : Set FaceM0) := isClosed_singleton
  have hf0_inj : Function.Injective f0Map := fun x y h =>
    Subtype.ext (congrArg (fun p : CornerY => p.1.2) h)
  have hG_closed : IsClosed otherG :=
    isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  have hf0_not_G : ∀ z : FaceM0, z ∉ ({y0Pt} : Set FaceM0) → f0Map z ∉ otherG := fun z hz hG =>
    hz (Subtype.ext hG)
  have hf0_open_img : f0Map '' (({y0Pt} : Set FaceM0)ᶜ : Set FaceM0) = otherGᶜ := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hf0_not_G w hw
    · intro hz
      have hz1 : z.1.1 = 0 := z.2.2.2.resolve_right hz
      refine ⟨⟨z.1.2, z.2.2.1⟩, fun h => hz (congrArg Subtype.val h), ?_⟩
      exact Subtype.ext (Prod.ext hz1.symm rfl)
  let V : Set FaceM0 := ({y0Pt} : Set FaceM0)ᶜ
  let inclV : C(↥V, FaceM0) := ⟨Subtype.val, continuous_subtype_val⟩
  let fV : C(↥V, CornerY) := f0Map.comp inclV
  have hfV_emb : IsOpenEmbedding fV := by
    have h1 : Topology.IsInducing (fun t : FaceM0 => ((0 : ℝ), t.1)) :=
      (Topology.IsInducing.of_comp (continuous_const.prod_mk continuous_id) continuous_snd
        Topology.IsInducing.id).comp Topology.IsInducing.subtypeVal
    have h_ind : Topology.IsInducing f0Map :=
      Topology.IsInducing.of_comp f0Map.continuous continuous_subtype_val h1
    have h_emb : Topology.IsEmbedding fV :=
      (Topology.IsEmbedding.mk h_ind hf0_inj).comp Topology.IsEmbedding.subtypeVal
    refine Topology.IsOpenEmbedding.mk h_emb ?_
    have hr : Set.range fV = f0Map '' V := Set.range_comp f0Map Subtype.val ▸ by
      rw [Subtype.range_coe]
    rw [hr, hf0_open_img]
    exact hG_closed.isOpen_compl
  let A' : Set ↥V := Subtype.val ⁻¹' ({y'}ᶜ : Set FaceM0)
  have h1 : Set.MapsTo inclV A' ({y'}ᶜ : Set FaceM0) := fun _ h => h
  have h2 : Set.MapsTo fV A' ({f0Map y'}ᶜ : Set CornerY) := fun x hx => hm hx
  have b1 := emb_bij (R := ℤ) inclV hB0.isOpen_compl.isOpenEmbedding_subtypeVal {y'}
    isClosed_singleton (Set.singleton_subset_iff.mpr ⟨⟨y', hy'⟩, rfl⟩) A' rfl h1 1
  have b2 := emb_bij (R := ℤ) fV hfV_emb {f0Map y'} isClosed_singleton
    (Set.singleton_subset_iff.mpr ⟨⟨y', hy'⟩, rfl⟩) A' (by
      ext x
      simp only [A', Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, fV, inclV,
        ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      exact ⟨fun h e => h (hf0_inj e), fun h e => h (congrArg f0Map e)⟩) h2 1
  have hcomp : (pm (R := ℤ) ({y'}ᶜ : Set FaceM0) ({f0Map y'}ᶜ : Set CornerY) f0Map hm 1 : _ → _) ∘
      pm A' ({y'}ᶜ : Set FaceM0) inclV h1 1 =
      pm A' ({f0Map y'}ᶜ : Set CornerY) fV h2 1 := by
    funext x; exact pm_comp (R := ℤ) inclV h1 f0Map hm 1 x
  rw [← Function.Bijective.of_comp_iff _ b1, hcomp]
  exact b2

private theorem faceB0_closed : IsClosed faceB0 := isClosed_singleton

private def faceHalf0 : FaceM0 ≃ₜ Half 0 where
  toFun t := (t, (0 : VFC.Rn 0))
  invFun p := p.1
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (Subsingleton.elim _ _)
  continuous_toFun := continuous_id.prod_mk continuous_const
  continuous_invFun := continuous_fst

private theorem faceM0_bd_unique (N : Opens FaceM0) (hy0N : y0Pt ∈ N)
    (a1 a2 : singularChain ℤ ↥faceB0 0) (b1 b2 : singularChain ℤ FaceM0 1)
    (h1 : Data (R := ℤ) (B := faceB0) 1 (N : Set FaceM0) a1 b1)
    (h2 : Data (R := ℤ) (B := faceB0) 1 (N : Set FaceM0) a2 b2)
    (heq : ∀ (y' : {y' : FaceM0 // y' ∉ faceB0}), y'.1 ∈ N →
      cl ℤ ({y'.1}ᶜ : Set FaceM0) 1 b1 = cl ℤ ({y'.1}ᶜ : Set FaceM0) 1 b2) :
    cl ℤ ({a0Pt}ᶜ : Set ↥faceB0) 0 a1 = cl ℤ ({a0Pt}ᶜ : Set ↥faceB0) 0 a2 := by
  let χ : PartialHomeomorph FaceM0 (Half 0) := faceHalf0.toPartialHomeomorph
  have hχ : ∀ w ∈ χ.source, (w ∈ faceB0 ↔ (χ w).1.1 = 0) := by
    intro w _
    change w = y0Pt ↔ w.1 = 0
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have datum : ∀ (N₀ : Opens FaceM0), y0Pt ∈ N₀ →
      Nonempty (Datum ℤ faceB0 1 N₀ a0Pt) := fun N₀ hN₀ =>
    exists_datum ℤ faceB0_closed 0 χ hχ a0Pt (Set.mem_univ _) N₀ hN₀
  obtain ⟨Φ, hΦ⟩ := exists_bdStalk (R := ℤ) (B := faceB0) (n := 1) faceB0_closed a0Pt datum
  obtain ⟨s0, hs0⟩ := exists_data_sec faceB0_closed N h1
  have hs2 : ∀ (y' : {y' : FaceM0 // y' ∉ faceB0}) (hy'N : y'.1 ∈ N),
      ev 1 N y' hy'N s0 = cl ℤ ({y'.1}ᶜ : Set FaceM0) 1 b2 := fun y' hy'N =>
    (hs0 y' hy'N).trans (heq y' hy'N)
  exact (hΦ N hy0N a1 b1 h1 s0 hs0).symm.trans (hΦ N hy0N a2 b2 h2 s0 hs2)

private theorem rel_of_iCycles (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]
    (A : Set X) (n : ℕ) (z : (HA.singularPair R A).cycles n)
    (z_abs : singularChain R X n)
    (hz : pr R A n z_abs = ((HA.singularPair R A).iCycles n).hom z) :
    RelC R A n z_abs := by
  unfold RelC
  rw [hz]
  exact ConcreteCategory.congr_hom ((HA.singularPair R A).iCycles_d n _) z

private theorem cornerSplitRel_relief_step1 (R : Type) [CommRing R]
    {Y M0 : Type} [TopologicalSpace Y] [TopologicalSpace M0]
    (B0 : Set M0) (y1 : Y) (y0 : ↥B0)
    (f0 : C(M0, Y)) (hf0 : Set.MapsTo f0 ({y0.val}ᶜ : Set M0) ({y1}ᶜ : Set Y))
    (hjB : Set.MapsTo (jB B0) ({y0}ᶜ : Set ↥B0) ({y0.val}ᶜ : Set M0))
    (G : Set Y) (n1 : ℕ)
    (a1 : singularChain R Y n1) (ha1 : RelC R ({y1}ᶜ : Set Y) n1 a1)
    (a0 : singularChain R ↥B0 (n1 - 1))
    (hrel : CornerSplitRel R y1 y0.val y0 f0 hf0 (jB B0) hjB G n1 (n1 - 1)
      (cl R ({y1}ᶜ : Set Y) n1 a1) (cl R ({y0}ᶜ : Set ↥B0) (n1 - 1) a0)) :
    ∃ (a_abs : singularChain R M0 n1) (b_abs : singularChain R ↥G n1)
      (z0_abs : singularChain R ↥B0 (n1 - 1)) (z1_abs : singularChain R Y n1)
      (w_abs : singularChain R Y (n1 + 1)),
      RelC R ({y0}ᶜ : Set ↥B0) (n1 - 1) z0_abs ∧
      cl R ({y0}ᶜ : Set ↥B0) (n1 - 1) z0_abs = cl R ({y0}ᶜ : Set ↥B0) (n1 - 1) a0 ∧
      z1_abs - push R n1 f0 a_abs -
        push R n1 ⟨Subtype.val, continuous_subtype_val⟩ b_abs ∈ supp R ({y1}ᶜ : Set Y) n1 ∧
      (z1_abs - a1) - bd R n1 w_abs ∈ supp R ({y1}ᶜ : Set Y) n1 ∧
      dd n1 a_abs - push R (n1 - 1) (jB B0) z0_abs ∈ supp R ({y0.val}ᶜ : Set M0) (n1 - 1) := by
  obtain ⟨z1, a, b, z0, hz1, hz0, hsum, hda⟩ := hrel
  obtain ⟨a_abs, ha_abs⟩ := pr_surj (R := R) ({y0.val}ᶜ : Set M0) n1 a
  obtain ⟨b_abs, hb_abs⟩ := pr_surj (R := R) (Subtype.val ⁻¹' ({y1}ᶜ : Set Y) : Set ↥G) n1 b
  obtain ⟨z0_abs, hz0_abs⟩ := pr_surj (R := R) ({y0}ᶜ : Set ↥B0) (n1 - 1)
    (((HA.singularPair R ({y0}ᶜ : Set ↥B0)).iCycles (n1 - 1)).hom z0)
  obtain ⟨z1_abs, hz1_abs⟩ := pr_surj (R := R) ({y1}ᶜ : Set Y) n1
    (((HA.singularPair R ({y1}ᶜ : Set Y)).iCycles n1).hom z1)
  have hz0_rel := rel_of_iCycles R ({y0}ᶜ : Set ↥B0) (n1 - 1) z0 z0_abs hz0_abs
  have hz1_rel := rel_of_iCycles R ({y1}ᶜ : Set Y) n1 z1 z1_abs hz1_abs
  have hz0_cl : cl R ({y0}ᶜ : Set ↥B0) (n1 - 1) z0_abs = cl R ({y0}ᶜ : Set ↥B0) (n1 - 1) a0 := by
    rw [cl_of hz0_rel, chainClass_eq _ _ _ hz0_rel z0 hz0_abs.symm]; exact hz0
  have hz1_cl : cl R ({y1}ᶜ : Set Y) n1 z1_abs = cl R ({y1}ᶜ : Set Y) n1 a1 := by
    rw [cl_of hz1_rel, chainClass_eq _ _ _ hz1_rel z1 hz1_abs.symm]; exact hz1
  have hsum_supp : z1_abs - push R n1 f0 a_abs -
      push R n1 ⟨Subtype.val, continuous_subtype_val⟩ b_abs ∈ supp R ({y1}ᶜ : Set Y) n1 := by
    rw [← pr_eq_zero, map_sub, map_sub, sub_eq_zero, sub_eq_iff_eq_add, hz1_abs]
    have e1 := pairMap_pr R ({y0.val}ᶜ : Set M0) ({y1}ᶜ : Set Y) f0 hf0 n1 a_abs
    have e2 := pairMap_pr R (Subtype.val ⁻¹' ({y1}ᶜ : Set Y) : Set ↥G) ({y1}ᶜ : Set Y)
      ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) n1 b_abs
    rw [ha_abs] at e1; rw [hb_abs] at e2; rw [← e1, ← e2, add_comm]; exact hsum
  have hneg_a1 : RelC R ({y1}ᶜ : Set Y) n1 (-a1) := by
    rw [← neg_one_smul R a1]; exact rel_smul (-1 : R) ha1
  have hdiff_rel : RelC R ({y1}ᶜ : Set Y) n1 (z1_abs - a1) := by
    rw [sub_eq_add_neg]; exact rel_add hz1_rel hneg_a1
  have hdiff_cl : cl R ({y1}ᶜ : Set Y) n1 (z1_abs - a1) = 0 := by
    rw [sub_eq_add_neg, cl_add hz1_rel hneg_a1]
    have hclneg : cl R ({y1}ᶜ : Set Y) n1 (-a1) = -cl R ({y1}ᶜ : Set Y) n1 a1 := by
      rw [← neg_one_smul R a1, cl_smul (-1 : R) ha1, neg_one_smul]
    rw [hz1_cl, hclneg, add_neg_cancel]
  obtain ⟨w_abs, hw_supp⟩ := (cl_eq_zero_iff hdiff_rel).mp hdiff_cl
  have hda_supp : dd n1 a_abs - push R (n1 - 1) (jB B0) z0_abs ∈
      supp R ({y0.val}ᶜ : Set M0) (n1 - 1) := by
    have h1 : (HA.singularPair R ({y0.val}ᶜ : Set M0)).d n1 (n1 - 1)
        (pr R ({y0.val}ᶜ : Set M0) n1 a_abs) =
        pr R ({y0.val}ᶜ : Set M0) (n1 - 1) (dd n1 a_abs) :=
      ConcreteCategory.congr_hom
        ((HA.singularPairProj R ({y0.val}ᶜ : Set M0)).comm n1 (n1 - 1)) a_abs
    have h2 := pairMap_pr R ({y0}ᶜ : Set ↥B0) ({y0.val}ᶜ : Set M0) (jB B0) hjB (n1 - 1) z0_abs
    rw [← pr_eq_zero, map_sub, sub_eq_zero, ← h1, ha_abs, hda, ← hz0_abs]
    exact h2
  exact ⟨a_abs, b_abs, z0_abs, z1_abs, w_abs, hz0_rel, hz0_cl, hsum_supp, hw_supp, hda_supp⟩

private theorem cornerSplitRel_relief_hcl_eq (R : Type) [CommRing R]
    {Y M0 : Type} [TopologicalSpace Y] [TopologicalSpace M0]
    (f0 : C(M0, Y)) (G C1 C2 : Set Y) (n1 : ℕ) (y' : M0)
    (hm : Set.MapsTo f0 ({y'}ᶜ : Set M0) ({f0 y'}ᶜ : Set Y))
    (hbij : Function.Bijective (pm (R := R) ({y'}ᶜ : Set M0) ({f0 y'}ᶜ : Set Y) f0 hm n1))
    (a_abs b0 : singularChain R M0 n1) (b_abs : singularChain R ↥G n1)
    (z1_abs a1 : singularChain R Y n1) (w_abs : singularChain R Y (n1 + 1))
    (ha_rel : RelC R ({y'}ᶜ : Set M0) n1 a_abs)
    (ha1' : RelC R ({f0 y'}ᶜ : Set Y) n1 a1)
    (hgm : pm (R := R) ({y'}ᶜ : Set M0) ({f0 y'}ᶜ : Set Y) f0 hm n1
      (cl R ({y'}ᶜ : Set M0) n1 b0) = cl R ({f0 y'}ᶜ : Set Y) n1 a1)
    (hC1_sub : C1 ⊆ ({f0 y'}ᶜ : Set Y)) (hC2_sub : C2 ⊆ ({f0 y'}ᶜ : Set Y))
    (hG_sub : G ⊆ ({f0 y'}ᶜ : Set Y))
    (hsumC1 : z1_abs - push R n1 f0 a_abs -
      push R n1 ⟨Subtype.val, continuous_subtype_val⟩ b_abs ∈ supp R C1 n1)
    (hwC2 : (z1_abs - a1) - bd R n1 w_abs ∈ supp R C2 n1) :
    cl R ({y'}ᶜ : Set M0) n1 b0 = cl R ({y'}ᶜ : Set M0) n1 a_abs := by
  symm
  apply hbij.injective
  rw [hgm, (pm_cl (R := R) f0 hm ha_rel).2]
  have hpush_rel : RelC R ({f0 y'}ᶜ : Set Y) n1 (push R n1 f0 a_abs) :=
    (pm_cl (R := R) f0 hm ha_rel).1
  have hb_supp' : push R n1 ⟨Subtype.val, continuous_subtype_val⟩ b_abs ∈
      supp R ({f0 y'}ᶜ : Set Y) n1 :=
    supp_mono hG_sub n1 (push_mem_supp R G n1 b_abs)
  have hsum' : z1_abs - push R n1 f0 a_abs ∈ supp R ({f0 y'}ᶜ : Set Y) n1 := by
    have h1 := supp_mono hC1_sub n1 hsumC1
    have h2 := Submodule.add_mem _ h1 hb_supp'
    rwa [sub_add_cancel] at h2
  have hw' : (z1_abs - a1) - bd R n1 w_abs ∈ supp R ({f0 y'}ᶜ : Set Y) n1 :=
    supp_mono hC2_sub n1 hwC2
  have hdiff_supp : (push R n1 f0 a_abs - a1) - bd R n1 w_abs ∈
      supp R ({f0 y'}ᶜ : Set Y) n1 := by
    have h := Submodule.sub_mem _ hw' hsum'
    rwa [abel_four] at h
  have hneg_a1 : RelC R ({f0 y'}ᶜ : Set Y) n1 (-a1) := by
    rw [← neg_one_smul R a1]; exact rel_smul (-1 : R) ha1'
  have hrel_sub : RelC R ({f0 y'}ᶜ : Set Y) n1 (push R n1 f0 a_abs - a1) := by
    rw [sub_eq_add_neg]; exact rel_add hpush_rel hneg_a1
  have hzero : cl R ({f0 y'}ᶜ : Set Y) n1 (push R n1 f0 a_abs - a1) = 0 :=
    (cl_eq_zero_iff hrel_sub).mpr ⟨w_abs, hdiff_supp⟩
  have hneg_cl : cl R ({f0 y'}ᶜ : Set Y) n1 (-a1) = -cl R ({f0 y'}ᶜ : Set Y) n1 a1 := by
    rw [← neg_one_smul R a1, cl_smul (-1 : R) ha1', neg_one_smul]
  rw [sub_eq_add_neg, cl_add hpush_rel hneg_a1, hneg_cl, add_neg_eq_zero] at hzero
  exact hzero

private theorem cornerSplitRel_general_two_torsion (R : Type) [CommRing R]
    {Y M0 : Type} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace M0] [T2Space M0]
    (B0 : Set M0) (y1 : Y) (y0 : ↥B0)
    (f0 : C(M0, Y)) (hf0 : Set.MapsTo f0 ({y0.val}ᶜ : Set M0) ({y1}ᶜ : Set Y))
    (hf0_inj : Function.Injective f0) (hf0_y0 : f0 y0.val = y1)
    (hjB : Set.MapsTo (jB B0) ({y0}ᶜ : Set ↥B0) ({y0.val}ᶜ : Set M0))
    (G : Set Y) (n1 : ℕ)
    (hf0_not_G : ∀ y' : M0, y' ∉ B0 → f0 y' ∉ G)
    (hf0_bij : ∀ (y' : M0), y' ∉ B0 →
      ∀ (hm : Set.MapsTo f0 ({y'}ᶜ : Set M0) ({f0 y'}ᶜ : Set Y)),
      Function.Bijective (pm (R := R) ({y'}ᶜ : Set M0) ({f0 y'}ᶜ : Set Y) f0 hm n1))
    (huniq : ∀ (N : Opens M0), y0.val ∈ N →
      ∀ (x1 x2 : singularChain R ↥B0 (n1 - 1)) (y1' y2' : singularChain R M0 n1),
        Data (R := R) (B := B0) n1 (N : Set M0) x1 y1' →
        Data (R := R) (B := B0) n1 (N : Set M0) x2 y2' →
        (∀ (y' : {y' : M0 // y' ∉ B0}), y'.1 ∈ N →
          cl R ({y'.1}ᶜ : Set M0) n1 y1' = cl R ({y'.1}ᶜ : Set M0) n1 y2') →
        cl R ({y0}ᶜ : Set ↥B0) (n1 - 1) x1 = cl R ({y0}ᶜ : Set ↥B0) (n1 - 1) x2)
    (U : Opens M0) (hy0U : y0.val ∈ U)
    (a0 : singularChain R ↥B0 (n1 - 1)) (b0 : singularChain R M0 n1)
    (hdata0 : Data (R := R) (B := B0) n1 (U : Set M0) a0 b0)
    (a1 : singularChain R Y n1) (ha1 : RelC R ({y1}ᶜ : Set Y) n1 a1)
    (hgerm : ∀ (y' : M0), y' ∈ U → y' ∉ B0 →
      RelC R ({f0 y'}ᶜ : Set Y) n1 a1 ∧
      ∀ (hm : Set.MapsTo f0 ({y'}ᶜ : Set M0) ({f0 y'}ᶜ : Set Y)),
        pm (R := R) ({y'}ᶜ : Set M0) ({f0 y'}ᶜ : Set Y) f0 hm n1
          (cl R ({y'}ᶜ : Set M0) n1 b0) =
        cl R ({f0 y'}ᶜ : Set Y) n1 a1)
    (hpos : CornerSplitRel R y1 y0.val y0 f0 hf0 (jB B0) hjB G n1 (n1 - 1)
      (cl R ({y1}ᶜ : Set Y) n1 a1) (cl R ({y0}ᶜ : Set ↥B0) (n1 - 1) a0)) :
    cl R ({y0}ᶜ : Set ↥B0) (n1 - 1) a0 + cl R ({y0}ᶜ : Set ↥B0) (n1 - 1) a0 = 0 := by
  obtain ⟨a_abs, b_abs, z0_abs, z1_abs, w_abs, hz0_rel, hz0_cl, hsum_supp, hw_supp, hda_supp⟩ :=
    cornerSplitRel_relief_step1 R B0 y1 y0 f0 hf0 hjB G n1 a1 ha1 a0 hpos
  obtain ⟨C1, hC1, hC1c, hsumC1⟩ := compact_supp hsum_supp
  obtain ⟨C2, hC2, hC2c, hwC2⟩ := compact_supp hw_supp
  obtain ⟨C3, hC3, hC3c, hdaC3⟩ := compact_supp hda_supp
  obtain ⟨C4, hC4, hC4c, hz0C4⟩ := compact_rel hz0_rel
  let Nset : Set M0 := (U : Set M0) ∩ f0 ⁻¹' (C1 ∪ C2)ᶜ ∩ C3ᶜ ∩ (Subtype.val '' C4)ᶜ
  have hNopen : IsOpen Nset :=
    ((U.2.inter ((hC1c.union hC2c).isClosed.isOpen_compl.preimage f0.continuous)).inter
      hC3c.isClosed.isOpen_compl).inter (hC4c.image continuous_subtype_val).isClosed.isOpen_compl
  let N : Opens M0 := ⟨Nset, hNopen⟩
  have hy0N : y0.val ∈ N := by
    refine ⟨⟨⟨hy0U, ?_⟩, fun h3 => hC3 h3 rfl⟩, ?_⟩
    · rintro (h1 | h2)
      · exact hC1 h1 (Set.mem_singleton_iff.mpr hf0_y0)
      · exact hC2 h2 (Set.mem_singleton_iff.mpr hf0_y0)
    · rintro ⟨w, hw, heq⟩; exact hC4 hw (Subtype.ext heq)
  have hdata0N : Data (R := R) (B := B0) n1 (N : Set M0) a0 b0 :=
    data_mono (fun _ hx => hx.1.1.1) hdata0
  have hdata_a : Data (R := R) (B := B0) n1 (N : Set M0) (-z0_abs) a_abs := by
    refine ⟨?_, ?_⟩
    · have hneg : RelC R C4 (n1 - 1) (-z0_abs) := by
        rw [← neg_one_smul R z0_abs]; exact rel_smul (-1 : R) hz0C4
      refine rel_mono (fun w hw => ?_) hneg
      intro hmem
      exact hmem.2 ⟨w, hw, rfl⟩
    · have h1 : dd n1 a_abs + push R (n1 - 1) (jB B0) (-z0_abs) =
          dd n1 a_abs - push R (n1 - 1) (jB B0) z0_abs := by
        rw [map_neg, sub_eq_add_neg]
      rw [h1]
      exact supp_mono (A := C3) (B := (N : Set M0)ᶜ) (fun _ hx hmem => hmem.1.2 hx) (n1 - 1) hdaC3
  have hcl_eq : ∀ (y' : {y' : M0 // y' ∉ B0}), y'.1 ∈ N →
      cl R ({y'.1}ᶜ : Set M0) n1 b0 = cl R ({y'.1}ᶜ : Set M0) n1 a_abs := by
    intro y' hy'N
    have hm : Set.MapsTo f0 ({y'.1}ᶜ : Set M0) ({f0 y'.1}ᶜ : Set Y) :=
      fun _ hz h => hz (hf0_inj (Set.mem_singleton_iff.mp h))
    obtain ⟨ha1', hgm⟩ := hgerm y'.1 hy'N.1.1.1 y'.2
    exact cornerSplitRel_relief_hcl_eq R f0 G C1 C2 n1 y'.1 hm (hf0_bij y'.1 y'.2 hm)
      a_abs b0 b_abs z1_abs a1 w_abs (data_relI hdata_a y'.1 hy'N y'.2) ha1' (hgm hm)
      (fun _ hz h => hy'N.1.1.2 (Or.inl (Set.mem_singleton_iff.mp h ▸ hz)))
      (fun _ hz h => hy'N.1.1.2 (Or.inr (Set.mem_singleton_iff.mp h ▸ hz)))
      (fun _ hz h => hf0_not_G y'.1 y'.2 (Set.mem_singleton_iff.mp h ▸ hz))
      hsumC1 hwC2
  have heqB := huniq N hy0N a0 (-z0_abs) b0 a_abs hdata0N hdata_a hcl_eq
  have hneg_cl : cl R ({y0}ᶜ : Set ↥B0) (n1 - 1) (-z0_abs) =
      -cl R ({y0}ᶜ : Set ↥B0) (n1 - 1) a0 := by
    rw [← neg_one_smul R z0_abs, cl_smul (-1 : R) hz0_rel, neg_one_smul, hz0_cl]
  rw [hneg_cl] at heqB
  exact (congrArg (cl R ({y0}ᶜ : Set ↥B0) (n1 - 1) a0 + ·) heqB).trans (add_neg_cancel _)

private def faceU : Opens FaceM0 :=
  ⟨{t | t.1 < 1}, isOpen_lt continuous_subtype_val continuous_const⟩

private theorem concrete_hdata0 :
    Data (R := ℤ) (B := faceB0) 1 (faceU : Set FaceM0) a0Chain (single ℤ segM0 1) := by
  refine ⟨rel_zero _ _, ?_⟩
  have hi0_pt : (jB faceB0).comp ptA = ContinuousMap.const (Pt 0) y0Pt := by ext _; rfl
  have h1 : dd 1 (single ℤ segM0 1) + push ℤ 0 (jB faceB0) a0Chain =
      single ℤ (ContinuousMap.const (Pt 0) y1M0Pt) 1 := by
    rw [dd_succ_eq_bd ℤ 0 (single ℤ segM0 1), bd_single, Fin.sum_univ_two,
      segM0_coface0, segM0_coface1]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul, a0Chain,
      i0Map, push_single, hi0_pt]
    rw [add_assoc, neg_add_cancel, add_zero]
  rw [h1]
  refine single_mem_supp ℤ ?_ 1
  rintro _ ⟨_, rfl⟩ hmem
  exact (lt_irrefl (1 : ℝ)) hmem

private theorem concrete_hgerm (y' : FaceM0) (hy'U : y' ∈ faceU) (hy'B : y' ∉ faceB0) :
    RelC ℤ ({f0Map y'}ᶜ : Set CornerY) 1 a1Chain ∧
    ∀ (hm : Set.MapsTo f0Map ({y'}ᶜ : Set FaceM0) ({f0Map y'}ᶜ : Set CornerY)),
      pm (R := ℤ) ({y'}ᶜ : Set FaceM0) ({f0Map y'}ᶜ : Set CornerY) f0Map hm 1
        (cl ℤ ({y'}ᶜ : Set FaceM0) 1 (single ℤ segM0 1)) =
      cl ℤ ({f0Map y'}ᶜ : Set CornerY) 1 a1Chain := by
  have h0_rel : RelC ℤ ({y'}ᶜ : Set FaceM0) 1 (single ℤ segM0 1) :=
    data_relI concrete_hdata0 y' hy'U hy'B
  have hG_sub : otherG ⊆ ({f0Map y'}ᶜ : Set CornerY) := fun z hz h => by
    rw [Set.mem_singleton_iff.mp h] at hz
    exact hy'B (Subtype.ext hz)
  have hsegG_supp : push ℤ 1 ⟨Subtype.val, continuous_subtype_val⟩ (single ℤ segG 1) ∈
      supp ℤ ({f0Map y'}ᶜ : Set CornerY) 1 :=
    supp_mono hG_sub 1 (push_mem_supp ℤ otherG 1 _)
  have hm0 : Set.MapsTo f0Map ({y'}ᶜ : Set FaceM0) ({f0Map y'}ᶜ : Set CornerY) :=
    fun _ hz h => hz (Subtype.ext (congrArg (fun p : CornerY => p.1.2) (Set.mem_singleton_iff.mp h)))
  refine ⟨?_, fun hm => ?_⟩
  · unfold a1Chain
    rw [sub_eq_add_neg]
    exact rel_add (pm_cl (R := ℤ) f0Map hm0 h0_rel).1 (rel_of_supp (Submodule.neg_mem _ hsegG_supp))
  · rw [(pm_cl (R := ℤ) f0Map hm h0_rel).2]
    have hzero : cl ℤ ({f0Map y'}ᶜ : Set CornerY) 1
        (-push ℤ 1 ⟨Subtype.val, continuous_subtype_val⟩ (single ℤ segG 1)) = 0 := by
      refine (cl_eq_zero_iff (rel_of_supp (Submodule.neg_mem _ hsegG_supp))).mpr ⟨0, ?_⟩
      rw [map_zero, sub_zero]
      exact Submodule.neg_mem _ hsegG_supp
    unfold a1Chain
    rw [sub_eq_add_neg, cl_add (pm_cl (R := ℤ) f0Map hm h0_rel).1
      (rel_of_supp (Submodule.neg_mem _ hsegG_supp)), hzero, add_zero]

/-- With the WRONG sign (`+c0Class`), `CornerSplitRel` FAILS! -/
theorem concrete_2d_corner_pos_false :
    ¬ CornerSplitRel ℤ y1Pt y0Pt a0Pt f0Map f0Map_mapsTo i0Map i0Map_mapsTo otherG 1 0
      c1Class c0Class := by
  intro hpos
  have hy0U : y0Pt ∈ faceU := show (0 : ℝ) < 1 by norm_num
  have h2 : c0Class + c0Class = 0 :=
    cornerSplitRel_general_two_torsion ℤ faceB0 y1Pt a0Pt f0Map f0Map_mapsTo
      (fun _ _ h => Subtype.ext (congrArg (fun p : CornerY => p.1.2) h)) rfl i0Map_mapsTo otherG 1
      (fun _ hy hG => hy (Subtype.ext hG)) f0Map_bij
      (fun N hy x1 x2 y1' y2' h1 h2 heq => faceM0_bd_unique N hy x1 x2 y1' y2' h1 h2 heq)
      faceU hy0U a0Chain (single ℤ segM0 1) concrete_hdata0 a1Chain a1Chain_rel
      concrete_hgerm hpos
  exact two_c0Class_ne_zero h2

end Concrete2D

end SignContradiction

#print axioms SignContradiction.baseCornerRel_relief_two_torsion
#print axioms SignContradiction.concrete_2d_corner_neg_holds
#print axioms SignContradiction.concrete_2d_corner_pos_false
