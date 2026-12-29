import Mathlib
import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union.Orientation
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union.Identify
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkFrames.Normal
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkFrames.Sheaf
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafSection.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.ChartTransport
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.PullbackOrient
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.PullbackNormal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.VA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.GA.Impl.ReliefStalk hiding Rel
open ImplicitAtlas.Full.GA.Impl.ReliefStalk renaming Rel → RelC
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Frame
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafCross
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafSection
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Union
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false

section PullbackFrames

variable {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] {lab : GA.Labels.{0,0} ι}
  {X Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  {P : GA.PreAtlas X lab} {S : GA.PreAtlas Z lab} (A : Union.Piece P S) {d : ℤ}
  (hP : P.Valid d) (hS : S.Valid d)

private abbrev AP (hP : P.Valid d) := GA.Atlas.ofPre P hP
private abbrev AS (hS : S.Valid d) := GA.Atlas.ofPre S hS

/-- Sheaf identification for pulled-back frames on a boundaryless open-closed `Piece`. -/
theorem pullback_sheafIdentification (hbdP : ∀ I, P.charts.bd I = ∅)
    (hbdS : ∀ I, S.charts.bd I = ∅)
    (OC : GA.OrientationSystem Z R)
    (eC : GA.OrientationIdentification (GA.Atlas.ofPre S hS) R OC)
    (heC : GA.SheafIdentification (GA.Atlas.ofPre S hS) R OC eC) :
    GA.SheafIdentification (GA.Atlas.ofPre P hP) R
      (pullbackOrientationSystem A.j A.hj OC) (pullbackFrames A hP hS hbdP OC eC) := by
  intro I U hU
  let OA := pullbackOrientationSystem A.j A.hj OC
  let gI := A.reg hP hS I
  have hgOpen : IsOpenEmbedding gI := A.reg_openEmbedding hP hS I
  have hgInj : Function.Injective gI := hgOpen.injective
  have hEmptyP : IsEmpty ↥(GA.bdSet (GA.Atlas.ofPre P hP) I) :=
    ⟨fun x => by have := x.2; change x.1.val ∈ P.charts.bd I at this; rw [hbdP I] at this; exact this⟩
  have hEmptyS : IsEmpty ↥(GA.bdSet (GA.Atlas.ofPre S hS) I) :=
    ⟨fun x => by have := x.2; change x.1.val ∈ S.charts.bd I at this; rw [hbdS I] at this; exact this⟩
  -- Map between RegularZero graphs
  let zmap : GA.RegularZero (GA.Atlas.ofPre P hP) I → GA.RegularZero (GA.Atlas.ofPre S hS) I :=
    fun z => ⟨A.j z.base, gI z.chart, A.reg_foot hP hS I z.base z.chart z.foot⟩
  have hzmap_inj : Function.Injective zmap := fun z w h => by
    have h1 : z.base = w.base := A.hj.injective (congrArg GA.RegularZero.base h)
    have h2 : z.chart = w.chart := hgInj (congrArg GA.RegularZero.chart h)
    cases z; cases w; cases h1; cases h2; rfl
  have hzmap_cont : Continuous zmap := by
    apply continuous_induced_rng.2
    have h := GA.RegularZero.continuous_toProd (GA.Atlas.ofPre P hP) I
    exact (A.j.continuous.comp (continuous_fst.comp h)).prod_mk
      (gI.continuous.comp (continuous_snd.comp h))
  let S1 : Set (GA.RegularZero (GA.Atlas.ofPre S hS) I) := zmap '' U
  let embJ := embHomeo _ A.hj.toIsEmbedding
  let embG := embHomeo _ hgOpen.toIsEmbedding
  have hS1_open : IsOpen S1 := by
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
    have hm : IsOpenMap (Prod.map A.j gI) := A.hj.isOpenMap.prodMap hgOpen.isOpenMap
    have hkey : zmap '' ((fun z : GA.RegularZero (GA.Atlas.ofPre P hP) I => (z.base, z.chart)) ⁻¹' V) =
        (fun z : GA.RegularZero (GA.Atlas.ofPre S hS) I => (z.base, z.chart)) ⁻¹'
          (Prod.map A.j gI '' V) := by
      ext z
      constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨_, hu, rfl⟩
      · rintro ⟨⟨x, c⟩, hxc, e⟩
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        have hf : GA.Foot (GA.Atlas.ofPre P hP).transitions ∅ I c.val ((GA.Atlas.ofPre P hP).base x) := by
          have hzfoot : GA.Foot (GA.Atlas.ofPre S hS).transitions ∅ I (gI c).val
              ((GA.Atlas.ofPre S hS).base (A.j x)) := by
            show GA.Foot S.transitions ∅ I (gI c).val (S.base (A.j x))
            rw [e1, e2]; exact z.foot
          obtain ⟨y, hy, hfy⟩ := (A.E.foot ∅ I c.val (S.base (A.j x))).mp hzfoot
          have hyeq : y = P.base x := (A.E.emb ∅).injective (hy.symm.trans (A.base x))
          exact hyeq ▸ hfy
        refine ⟨⟨x, c, hf⟩, hxc, ?_⟩
        cases z with | mk b ch ft =>
        dsimp only at e1 e2
        subst e1; subst e2; rfl
    show IsOpen (zmap '' ((fun z : GA.RegularZero (GA.Atlas.ofPre P hP) I => (z.base, z.chart)) ⁻¹' V))
    rw [hkey]
    exact (hm V hV).preimage (GA.RegularZero.continuous_toProd (GA.Atlas.ofPre S hS) I)
  have hS1_rng : ∀ z : S1, z.1.base ∈ Set.range A.j ∧ z.1.chart ∈ Set.range gI := by
    rintro ⟨_, u, _, rfl⟩; exact ⟨⟨u.base, rfl⟩, ⟨u.chart, rfl⟩⟩
  let zinv : S1 → U := fun z =>
    let x := embJ.symm ⟨z.1.base, (hS1_rng z).1⟩
    let c := embG.symm ⟨z.1.chart, (hS1_rng z).2⟩
    have hx : A.j x = z.1.base := congrArg Subtype.val (embJ.apply_symm_apply _)
    have hc : gI c = z.1.chart := congrArg Subtype.val (embG.apply_symm_apply _)
    have hf : GA.Foot (GA.Atlas.ofPre P hP).transitions ∅ I c.val ((GA.Atlas.ofPre P hP).base x) := by
      have hzfoot : GA.Foot S.transitions ∅ I (gI c).val (S.base (A.j x)) := by
        rw [hx, hc]; exact z.1.foot
      obtain ⟨y, hy, hfy⟩ := (A.E.foot ∅ I c.val (S.base (A.j x))).mp hzfoot
      have hyeq : y = P.base x := (A.E.emb ∅).injective (hy.symm.trans (A.base x))
      exact hyeq ▸ hfy
    have hmem : (⟨x, c, hf⟩ : GA.RegularZero (GA.Atlas.ofPre P hP) I) ∈ U := by
      obtain ⟨u, hu, hue⟩ := z.2
      have hreg_ext : ∀ {a b : GA.RegularZero (GA.Atlas.ofPre S hS) I},
          a.base = b.base → a.chart = b.chart → a = b := by
        rintro ⟨b₁, c₁, f₁⟩ ⟨b₂, c₂, f₂⟩ rfl rfl; rfl
      have hu' : (⟨x, c, hf⟩ : GA.RegularZero (GA.Atlas.ofPre P hP) I) = u :=
        hzmap_inj ((hreg_ext hx hc).trans hue.symm)
      rw [hu']; exact hu
    ⟨⟨x, c, hf⟩, hmem⟩
  have hzinv_cont : Continuous zinv := by
    apply Continuous.subtype_mk
    apply continuous_induced_rng.2
    have h := (GA.RegularZero.continuous_toProd (GA.Atlas.ofPre S hS) I).comp
      (continuous_subtype_val (p := (· ∈ S1)))
    exact (embJ.symm.continuous.comp (Continuous.subtype_mk (continuous_fst.comp h) _)).prod_mk
      (embG.symm.continuous.comp (Continuous.subtype_mk (continuous_snd.comp h) _))
  let ψ : C(S1, U) := ⟨zinv, hzinv_cont⟩
  let φ : C(U, S1) := ⟨fun z => ⟨zmap z.1, ⟨z.1, z.2, rfl⟩⟩,
    (hzmap_cont.comp continuous_subtype_val).subtype_mk _⟩
  have hzinv_base : ∀ z : S1, A.j (ψ z).1.base = z.1.base := fun z =>
    congrArg Subtype.val (embJ.apply_symm_apply _)
  have hzinv_chart : ∀ z : S1, gI (ψ z).1.chart = z.1.chart := fun z =>
    congrArg Subtype.val (embG.apply_symm_apply _)
  have hψφ : ∀ z : U, ψ (φ z) = z := fun z => Subtype.ext (hzmap_inj (by
    have hb : A.j (ψ (φ z)).1.base = A.j z.1.base := hzinv_base (φ z)
    have hc : gI (ψ (φ z)).1.chart = gI z.1.chart := hzinv_chart (φ z)
    cases h1 : zmap (ψ (φ z)).1 with | mk b1 c1 f1 =>
    cases h2 : zmap z.1 with | mk b2 c2 f2 =>
    have hb' : b1 = b2 := (congrArg GA.RegularZero.base h1).symm.trans (hb.trans (congrArg GA.RegularZero.base h2))
    have hc' : c1 = c2 := (congrArg GA.RegularZero.chart h1).symm.trans (hc.trans (congrArg GA.RegularZero.chart h2))
    subst hb'; subst hc'; rfl))
  -- Cycle pushforward & excision for boundaryless open embedding `gI`
  have hbdChain_zero : ∀ {W : Set ↥(GA.bdSet (GA.Atlas.ofPre P hP) I)} {m : ℕ}
      (a : (HA.singularPair R W).X m), a = 0 := fun {W} {m} a => by
    obtain ⟨c, hc⟩ := pr_surj (R := R) W m a
    have hpt0 : SimplexCategory.toTopObj (SimplexCategory.mk m) :=
      ⟨fun i : Fin (m + 1) => if i = 0 then (1 : NNReal) else 0, by
        change ∑ i : Fin (m + 1), (if i = 0 then (1 : NNReal) else 0) = 1
        simp⟩
    have hc0 : c = 0 := Finsupp.ext fun σ =>
      hEmptyP.elim ((show C(SimplexCategory.toTopObj (SimplexCategory.mk m),
          ↥(GA.bdSet (GA.Atlas.ofPre P hP) I)) from σ) hpt0)
    rw [← hc, hc0, map_zero]
  have hbdChain_zeroS : ∀ {W : Set ↥(GA.bdSet (GA.Atlas.ofPre S hS) I)} {m : ℕ}
      (a : (HA.singularPair R W).X m), a = 0 := fun {W} {m} a => by
    obtain ⟨c, hc⟩ := pr_surj (R := R) W m a
    have hpt0 : SimplexCategory.toTopObj (SimplexCategory.mk m) :=
      ⟨fun i : Fin (m + 1) => if i = 0 then (1 : NNReal) else 0, by
        change ∑ i : Fin (m + 1), (if i = 0 then (1 : NNReal) else 0) = 1
        simp⟩
    have hc0 : c = 0 := Finsupp.ext fun σ =>
      hEmptyS.elim ((show C(SimplexCategory.toTopObj (SimplexCategory.mk m),
          ↥(GA.bdSet (GA.Atlas.ofPre S hS) I)) from σ) hpt0)
    rw [← hc, hc0, map_zero]
  obtain ⟨he1, he2⟩ := heC I S1 hS1_open
  refine ⟨?_, ?_⟩
  · -- Forward direction: pulled-back section of OA ↦ regular section on P
    intro s hs
    let sS : ∀ z : S1, OC.fiber z.1.base := fun z =>
      (eqToHom (congrArg OC.fiber (hzinv_base z))).hom
        ((pullbackStalkEquiv A.j A.hj OC.openModule (ψ z).1.base).symm (s (ψ z)))
    have hsS : GA.IsPulledBackSection OC (fun z : S1 => z.1.base) sS := by
      intro z0
      obtain ⟨W, hz0W, V, hV, a, ha⟩ := hs (ψ z0)
      refine ⟨Opens.comap ψ W, hz0W, imgOpen A.j A.hj V, fun u => ?_, a, fun u => ?_⟩
      · show u.val.1.base ∈ imgOpen A.j A.hj V
        rw [← hzinv_base u.val]
        exact ⟨(ψ u.val).1.base, hV ⟨ψ u.val, u.property⟩, rfl⟩
      · dsimp only [sS]
        have h1 := ha ⟨ψ u.val, u.property⟩
        rw [h1]
        have hinv := pullbackStalkInv_openGerm A.j A.hj OC.openModule (ψ u.val).1.base V
          (hV ⟨ψ u.val, u.property⟩) a
        change (eqToHom (congrArg OC.fiber (hzinv_base u.val))).hom
          ((pullbackStalkInv A.j A.hj OC.openModule (ψ u.val).1.base).hom
            (HA.openGerm (pullbackOpenModule A.j A.hj OC.openModule) V (ψ u.val).1.base
              (hV ⟨ψ u.val, u.property⟩) a)) = _
        rw [hinv]
        have htr : ∀ (b₁ b₂ : Z) (hb : b₁ = b₂) (h1 : b₁ ∈ imgOpen A.j A.hj V)
            (h2 : b₂ ∈ imgOpen A.j A.hj V),
            (eqToHom (congrArg OC.fiber hb)).hom (HA.openGerm OC.openModule (imgOpen A.j A.hj V) b₁ h1 a) =
              HA.openGerm OC.openModule (imgOpen A.j A.hj V) b₂ h2 a := by
          rintro b₁ _ rfl _ _; rfl
        exact htr _ _ (hzinv_base u.val) _ _
    have hreg := he1 sS hsS
    intro z0
    obtain ⟨K, hK, H⟩ := hreg (φ z0)
    obtain ⟨K', hK'c, hK'y, hK'V⟩ := exists_compact_nhd_in (GA.Atlas.ofPre P hP) I z0.1.chart
      (gI ⁻¹' interior K.1) (isOpen_interior.preimage gI.continuous) hK
    refine ⟨⟨K', hK'c⟩, hK'y, fun w => ?_⟩
    obtain ⟨c, hc⟩ := H w
    have hKK : gI '' K' ⊆ K.1 := by
      rintro _ ⟨x, hx, rfl⟩; exact interior_subset (s := K.1) (hK'V hx)
    -- Excise `c.chain` into `K'` using `excision_lift`
    obtain ⟨b, hb⟩ := pr_surj (R := R) K.1ᶜ (GA.regDim (GA.Atlas.ofPre S hS) I) c.chain
    have hcb : c.bdChain = 0 := hbdChain_zeroS c.bdChain
    have hrelK : RelC R K.1ᶜ (GA.regDim (GA.Atlas.ofPre S hS) I) b := by
      show (HA.singularPair R K.1ᶜ).d (GA.regDim (GA.Atlas.ofPre S hS) I)
          ((ComplexShape.down ℕ).next (GA.regDim (GA.Atlas.ofPre S hS) I))
          (pr R K.1ᶜ (GA.regDim (GA.Atlas.ofPre S hS) I) b) = 0
      rw [ImplicitAtlas.Full.GA.Impl.ReliefStalk.next_eq, hb, c.boundary_eq, hcb, map_zero, neg_zero]
    have hrel : RelC R (gI '' K')ᶜ (GA.regDim (GA.Atlas.ofPre P hP) I) b :=
      rel_mono (R := R) (Set.compl_subset_compl.2 hKK) hrelK
    obtain ⟨bT, hbT, hpt⟩ := excision_lift (R := R) (Set.range gI) hgOpen.isOpen_range
      (gI '' K') (hK'c.image gI.continuous) (Set.image_subset_range _ _)
      (GA.regDim (GA.Atlas.ofPre P hP) I) b hrel
    let φG : C(↥(Set.range gI), (GA.Atlas.ofPre P hP).Regular I) := ⟨embG.symm, embG.symm.continuous⟩
    have hgφG : ∀ t, gI (φG t) = t.1 := fun t => congrArg Subtype.val (embG.apply_symm_apply t)
    have hmφ : Set.MapsTo φG (incl (Set.range gI) ⁻¹' (gI '' K')ᶜ) K'ᶜ :=
      fun t ht hk => ht ⟨φG t, hk, hgφG t⟩
    let b' := push R (GA.regDim (GA.Atlas.ofPre P hP) I) φG bT
    have hb'_rel : RelC R K'ᶜ (GA.regDim (GA.Atlas.ofPre P hP) I) b' :=
      (pm_cl (R := R) φG hmφ hbT).1
    let c' : GA.ReliefCycle (GA.Atlas.ofPre P hP) I R ⟨K', hK'c⟩ :=
      { bdChain := 0
        chain := pr R K'ᶜ (GA.regDim (GA.Atlas.ofPre P hP) I) b'
        bd_closed := map_zero _
        boundary_eq := by
          rw [map_zero, neg_zero, ← ImplicitAtlas.Full.GA.Impl.ReliefStalk.next_eq]
          exact hb'_rel }
    refine ⟨c', fun z hz => ?_⟩
    have hnz : z.1.chart.val ∉ (GA.Atlas.ofPre P hP).charts.bd I := by
      show z.1.chart.val ∉ P.charts.bd I; rw [hbdP I]; exact Set.not_mem_empty _
    have hnzS : (gI z.1.chart).val ∉ (GA.Atlas.ofPre S hS).charts.bd I := by
      show (gI z.1.chart).val ∉ S.charts.bd I; rw [hbdS I]; exact Set.not_mem_empty _
    unfold GA.ReliefCycle.Represents
    rw [dif_neg hnz]
    have hcz := hc (φ z) (hKK ⟨z.1.chart, hz, rfl⟩)
    change c.Represents (gI z.1.chart) (hKK ⟨z.1.chart, hz, rfl⟩)
      (eC I (A.j z.1.base) (gI z.1.chart) (A.reg_foot hP hS I z.1.base z.1.chart z.1.foot)
        (sS (φ z)) w) at hcz
    unfold GA.ReliefCycle.Represents at hcz
    rw [dif_neg hnzS] at hcz
    have hs_eq : sS (φ z) = (pullbackStalkEquiv A.j A.hj OC.openModule z.1.base).symm (s z) := by
      dsimp only [sS]
      have h1 : ψ (φ z) = z := hψφ z
      have htr : ∀ (u : U) (hu : u = z) (he : A.j u.1.base = A.j z.1.base),
          (eqToHom (congrArg OC.fiber he)).hom
            ((pullbackStalkEquiv A.j A.hj OC.openModule u.1.base).symm (s u)) =
            (pullbackStalkEquiv A.j A.hj OC.openModule z.1.base).symm (s z) := by
        rintro u rfl _; rfl
      exact htr (ψ (φ z)) h1 (congrArg (fun u : U => A.j u.1.base) h1)
    rw [hs_eq] at hcz
    obtain ⟨p1, _, p3⟩ := hpt (gI z.1.chart) ⟨z.1.chart, hz, rfl⟩
    have hpush_eq : cl R ({gI z.1.chart}ᶜ : Set ((GA.Atlas.ofPre S hS).Regular I))
        (GA.regDim (GA.Atlas.ofPre P hP) I) (push R _ gI b') =
        cl R ({gI z.1.chart}ᶜ : Set ((GA.Atlas.ofPre S hS).Regular I))
        (GA.regDim (GA.Atlas.ofPre P hP) I) b := by
      dsimp only [b']
      rw [← push_comp, show gI.comp φG = incl (Set.range gI) from ContinuousMap.ext hgφG]
      exact p3
    have hrel_z : RelC R ({z.1.chart}ᶜ : Set ((GA.Atlas.ofPre P hP).Regular I))
        (GA.regDim (GA.Atlas.ofPre P hP) I) b' :=
      rel_mono (R := R) (GA.mapsTo_compl_singleton z.1.chart hz) hb'_rel
    have hmgI : Set.MapsTo gI ({z.1.chart}ᶜ : Set ((GA.Atlas.ofPre P hP).Regular I))
        ({gI z.1.chart}ᶜ : Set ((GA.Atlas.ofPre S hS).Regular I)) :=
      fun _ hx h0 => hx (Set.mem_singleton_iff.mpr (hgInj (Set.mem_singleton_iff.mp h0)))
    have hpm_cl := (pm_cl (R := R) gI hmgI hrel_z).2
    have hc_cl : (eqToHom (GA.chartLine_of_not_bd (GA.Atlas.ofPre S hS) I (gI z.1.chart) hnzS R)).hom
        (eC I (A.j z.1.base) (gI z.1.chart) (A.reg_foot hP hS I z.1.base z.1.chart z.1.foot)
          ((pullbackStalkEquiv A.j A.hj OC.openModule z.1.base).symm (s z)) w) =
        cl R ({gI z.1.chart}ᶜ : Set ((GA.Atlas.ofPre S hS).Regular I))
          (GA.regDim (GA.Atlas.ofPre P hP) I) b := by
      obtain ⟨hd_z, hv_z⟩ := hcz
      refine hv_z.trans ?_
      have hpc : c.pointChain (gI z.1.chart) (hKK ⟨z.1.chart, hz, rfl⟩) =
          pr R ({gI z.1.chart}ᶜ : Set ((GA.Atlas.ofPre S hS).Regular I)) _ b := by
        unfold GA.ReliefCycle.pointChain
        rw [← hb]
        exact (ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr R _ _ _ _ _ b).trans
          (congrArg _ (push_id (R := R) _ b))
      have hrel_b : RelC R ({gI z.1.chart}ᶜ : Set ((GA.Atlas.ofPre S hS).Regular I))
          (GA.regDim (GA.Atlas.ofPre S hS) I) b := by
        show (HA.singularPair R ({gI z.1.chart}ᶜ : Set ((GA.Atlas.ofPre S hS).Regular I))).d _ _
          (pr R ({gI z.1.chart}ᶜ : Set ((GA.Atlas.ofPre S hS).Regular I)) _ b) = 0
        rw [← hpc]; exact hd_z
      have hcc : ∀ {x y : (HA.singularPair R ({gI z.1.chart}ᶜ : Set ((GA.Atlas.ofPre S hS).Regular I))).X
            (GA.regDim (GA.Atlas.ofPre S hS) I)} (hxy : x = y) (hx) (hy),
          GA.chainClass (HA.singularPair R ({gI z.1.chart}ᶜ : Set ((GA.Atlas.ofPre S hS).Regular I)))
            (GA.regDim (GA.Atlas.ofPre S hS) I) x hx =
          GA.chainClass (HA.singularPair R ({gI z.1.chart}ᶜ : Set ((GA.Atlas.ofPre S hS).Regular I)))
            (GA.regDim (GA.Atlas.ofPre S hS) I) y hy := by
        rintro x _ rfl _ _; rfl
      exact (hcc hpc hd_z hrel_b).trans (cl_of (R := R) hrel_b).symm
    have hkap_eq : HA.pointMap R z.1.chart (gI z.1.chart) (GA.regDim (GA.Atlas.ofPre P hP) I) gI
        (fun _ hx h0 => hx (Set.mem_singleton_iff.mpr (hgInj (Set.mem_singleton_iff.mp h0))))
        ((eqToHom (GA.chartLine_of_not_bd (GA.Atlas.ofPre P hP) I z.1.chart hnz R)).hom
          (pullbackFrames A hP hS hbdP OC eC I z.1.base z.1.chart z.1.foot (s z) w)) =
        HA.pointMap R z.1.chart (gI z.1.chart) (GA.regDim (GA.Atlas.ofPre P hP) I) gI
        (fun _ hx h0 => hx (Set.mem_singleton_iff.mpr (hgInj (Set.mem_singleton_iff.mp h0))))
        (cl R ({z.1.chart}ᶜ : Set ((GA.Atlas.ofPre P hP).Regular I))
          (GA.regDim (GA.Atlas.ofPre P hP) I) b') := by
      rw [← pieceKappa_not_bd (R := R) A hP hS hbdP I z.1.chart hnz hnzS]
      have hfr : pieceKappa (R := R) A hP hS hbdP I z.1.chart
          (pullbackFrames A hP hS hbdP OC eC I z.1.base z.1.chart z.1.foot (s z) w) =
          eC I (A.j z.1.base) (gI z.1.chart) (A.reg_foot hP hS I z.1.base z.1.chart z.1.foot)
            ((pullbackStalkEquiv A.j A.hj OC.openModule z.1.base).symm (s z)) w :=
        (pieceKappa (R := R) A hP hS hbdP I z.1.chart).apply_symm_apply _
      rw [hfr, hc_cl, ← hpush_eq]
      exact hpm_cl.symm
    have hpt_eq := (HA.Impl.LocalCross.pointMap_bijective (R := R) gI hgOpen z.1.chart
      (gI z.1.chart) rfl _ _).1 hkap_eq
    have hpc' : c'.pointChain z.1.chart hz =
        pr R ({z.1.chart}ᶜ : Set ((GA.Atlas.ofPre P hP).Regular I)) _ b' := by
      unfold GA.ReliefCycle.pointChain
      exact (ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr R _ _ _ _ _ b').trans
        (congrArg _ (push_id (R := R) _ b'))
    rw [hpc', hpt_eq]
    exact ⟨hrel_z, cl_of (R := R) hrel_z⟩
  · -- Backward direction: regular section on P ↦ pulled-back section of OA
    intro t ht
    let t1 : ∀ x : S1, GA.ObsLine lab I R →ₗ[R]
        GA.chartLine (GA.Atlas.ofPre S hS) I x.1.chart R := fun x =>
      (eqToHom (congrArg (fun y => GA.chartLine (GA.Atlas.ofPre S hS) I y R) (hzinv_chart x))).hom ∘ₗ
        (pieceKappa (R := R) A hP hS hbdP I (ψ x).1.chart).toLinearMap ∘ₗ t (ψ x)
    have ht1 : GA.IsRegularSection (GA.Atlas.ofPre S hS) I R S1 t1 := by
      intro x0
      obtain ⟨K', hK', H⟩ := ht (ψ x0)
      let imK : KSet ((GA.Atlas.ofPre S hS).Regular I) :=
        ⟨gI '' K'.1, K'.2.image gI.continuous⟩
      have hmemK : x0.1.chart ∈ interior imK.1 := by
        rw [← hzinv_chart x0]
        exact interior_maximal (Set.image_subset _ interior_subset)
          (hgOpen.isOpenMap _ isOpen_interior) ⟨_, hK', rfl⟩
      refine ⟨imK, hmemK, fun w => ?_⟩
      obtain ⟨c', hc'⟩ := H w
      have hmK : Set.MapsTo gI K'.1ᶜ imK.1ᶜ := fun y hy ⟨z, hz, e⟩ => hy (hgInj e ▸ hz)
      let pc : GA.ReliefCycle (GA.Atlas.ofPre S hS) I R imK :=
        { bdChain := 0
          chain := (HA.pairMap R K'.1ᶜ imK.1ᶜ gI hmK).f (GA.regDim (GA.Atlas.ofPre S hS) I) c'.chain
          bd_closed := map_zero _
          boundary_eq := by
            rw [map_zero, neg_zero]
            have h1 := chain_map_d (R := R) (HA.pairMap R K'.1ᶜ imK.1ᶜ gI hmK)
              (GA.regDim (GA.Atlas.ofPre S hS) I) (GA.regDim (GA.Atlas.ofPre S hS) I - 1) c'.chain
            refine h1.trans ?_
            have hcb' : c'.bdChain = 0 := hbdChain_zero c'.bdChain
            have hd0 : (HA.singularPair R K'.1ᶜ).d (GA.regDim (GA.Atlas.ofPre P hP) I)
                (GA.regDim (GA.Atlas.ofPre P hP) I - 1) c'.chain = 0 := by
              rw [c'.boundary_eq, hcb', map_zero, neg_zero]
            exact (congrArg _ hd0).trans (map_zero _) }
      refine ⟨pc, fun x hx => ?_⟩
      have hx' : (ψ x).1.chart ∈ K'.1 := by
        obtain ⟨y, hy, he⟩ := hx
        exact (hgInj (he.trans (hzinv_chart x).symm)) ▸ hy
      have hrep := hc' (ψ x) hx'
      have hnz : (ψ x).1.chart.val ∉ (GA.Atlas.ofPre P hP).charts.bd I := by
        show (ψ x).1.chart.val ∉ P.charts.bd I; rw [hbdP I]; exact Set.not_mem_empty _
      have hnzS : (gI (ψ x).1.chart).val ∉ (GA.Atlas.ofPre S hS).charts.bd I := by
        show (gI (ψ x).1.chart).val ∉ S.charts.bd I; rw [hbdS I]; exact Set.not_mem_empty _
      have hrep_im : pc.Represents (gI (ψ x).1.chart) ⟨_, hx', rfl⟩
          (pieceKappa (R := R) A hP hS hbdP I (ψ x).1.chart (t (ψ x) w)) := by
        unfold GA.ReliefCycle.Represents at hrep ⊢
        rw [dif_neg hnz] at hrep
        rw [dif_neg hnzS]
        have hpc_eq : pc.pointChain (gI (ψ x).1.chart) ⟨_, hx', rfl⟩ =
            (HA.pairMap R ({(ψ x).1.chart}ᶜ : Set ((GA.Atlas.ofPre P hP).Regular I))
              ({gI (ψ x).1.chart}ᶜ : Set ((GA.Atlas.ofPre S hS).Regular I)) gI
              (fun _ hy h0 => hy (Set.mem_singleton_iff.mpr (hgInj (Set.mem_singleton_iff.mp h0))))).f
              (GA.regDim (GA.Atlas.ofPre P hP) I) (c'.pointChain (ψ x).1.chart hx') := by
          have sq : HA.pairMap R K'.1ᶜ imK.1ᶜ gI hmK ≫
              HA.pairMap R imK.1ᶜ ({gI (ψ x).1.chart}ᶜ) (ContinuousMap.id _)
                (GA.mapsTo_compl_singleton _ ⟨_, hx', rfl⟩) =
              HA.pairMap R K'.1ᶜ ({(ψ x).1.chart}ᶜ) (ContinuousMap.id _)
                (GA.mapsTo_compl_singleton _ hx') ≫
              HA.pairMap R ({(ψ x).1.chart}ᶜ) ({gI (ψ x).1.chart}ᶜ) gI
                (fun _ hy h0 => hy (Set.mem_singleton_iff.mpr (hgInj (Set.mem_singleton_iff.mp h0)))) := by
            rw [HA.pairMap_comp, HA.pairMap_comp]; rfl
          exact ConcreteCategory.congr_hom (congrArg (fun f => f.f _) sq) c'.chain
        rw [hpc_eq, pieceKappa_not_bd (R := R) A hP hS hbdP I (ψ x).1.chart hnz hnzS]
        exact isClassOf_map R _ _ hrep
      have hcongr : ∀ {y₁ y₂ : (GA.Atlas.ofPre S hS).Regular I} (hy : y₁ = y₂)
          (hy1 : y₁ ∈ imK.1) (hy2 : y₂ ∈ imK.1) (v : GA.chartLine (GA.Atlas.ofPre S hS) I y₁ R),
          pc.Represents y₁ hy1 v →
            pc.Represents y₂ hy2
              ((eqToHom (congrArg (fun y => GA.chartLine (GA.Atlas.ofPre S hS) I y R) hy)).hom v) := by
        rintro y₁ _ rfl _ _ _ h; exact h
      exact hcongr (hzinv_chart x) ⟨_, hx', rfl⟩ hx _ hrep_im
    have hpb := he2 t1 ht1
    intro z0
    obtain ⟨W1, hz0W1, V1, hV1, a1, ha1⟩ := hpb (φ z0)
    refine ⟨Opens.comap φ W1, hz0W1, Opens.comap A.j V1, fun u => hV1 ⟨φ u.val, u.property⟩,
      ((pullbackOpenHom A.j A.hj OC.openModule).app (op V1)).hom a1, fun u => ?_⟩
    have h1 := ha1 ⟨φ u.val, u.property⟩
    dsimp only at h1
    -- `h1 : (eC I (A.j u.1.base) (gI u.1.chart) ...).symm (t1 (φ u.val)) = openGerm OC V1 (A.j u.1.base) _ a1`
    have heq_t : t1 (φ u.val) =
        (pieceKappa (R := R) A hP hS hbdP I u.val.1.chart).toLinearMap ∘ₗ t u.val := by
      dsimp only [t1]
      have hψu : ψ (φ u.val) = u.val := hψφ u.val
      have aux : ∀ (v : U) (hv : v = u.val) (hc : gI v.1.chart = gI u.val.1.chart),
          (eqToHom (congrArg (fun y => GA.chartLine (GA.Atlas.ofPre S hS) I y R) hc)).hom ∘ₗ
            (pieceKappa (R := R) A hP hS hbdP I v.1.chart).toLinearMap ∘ₗ t v =
            (pieceKappa (R := R) A hP hS hbdP I u.val.1.chart).toLinearMap ∘ₗ t u.val := by
        rintro v rfl _; rfl
      exact aux (ψ (φ u.val)) hψu (congrArg (fun v : U => gI v.1.chart) hψu)
    rw [heq_t] at h1
    apply (pullbackStalkEquiv A.j A.hj OC.openModule u.val.1.base).symm.injective
    have h2 : (pullbackStalkEquiv A.j A.hj OC.openModule u.val.1.base).symm
        ((pullbackFrames A hP hS hbdP OC eC I u.val.1.base u.val.1.chart u.val.1.foot).symm
          (t u.val)) =
        (eC I (A.j u.val.1.base) (gI u.val.1.chart)
          (A.reg_foot hP hS I u.val.1.base u.val.1.chart u.val.1.foot)).symm
          ((pieceKappa (R := R) A hP hS hbdP I u.val.1.chart).toLinearMap ∘ₗ t u.val) := by
      apply (eC I (A.j u.val.1.base) (gI u.val.1.chart)
        (A.reg_foot hP hS I u.val.1.base u.val.1.chart u.val.1.foot)).injective
      rw [LinearEquiv.apply_symm_apply]
      apply LinearMap.ext
      intro w
      have h3 := (pieceKappa (R := R) A hP hS hbdP I u.val.1.chart).apply_symm_apply
        (eC I (A.j u.val.1.base) (gI u.val.1.chart)
          (A.reg_foot hP hS I u.val.1.base u.val.1.chart u.val.1.foot)
          ((pullbackStalkEquiv A.j A.hj OC.openModule u.val.1.base).symm
            ((pullbackFrames A hP hS hbdP OC eC I u.val.1.base u.val.1.chart u.val.1.foot).symm
              (t u.val))) w)
      have h4 : pullbackFrames A hP hS hbdP OC eC I u.val.1.base u.val.1.chart u.val.1.foot
          ((pullbackFrames A hP hS hbdP OC eC I u.val.1.base u.val.1.chart u.val.1.foot).symm
            (t u.val)) w = t u.val w :=
        congrArg (fun f => f w) (LinearEquiv.apply_symm_apply _ (t u.val))
      exact (pieceKappa (R := R) A hP hS hbdP I u.val.1.chart).symm.injective
        (h4.trans ((pieceKappa (R := R) A hP hS hbdP I u.val.1.chart).symm_apply_apply (t u.val w)).symm)
    have h1' : (eC I (A.j u.val.1.base) (gI u.val.1.chart)
          (A.reg_foot hP hS I u.val.1.base u.val.1.chart u.val.1.foot)).symm
        ((pieceKappa (R := R) A hP hS hbdP I u.val.1.chart).toLinearMap ∘ₗ t u.val) =
        HA.openGerm OC.openModule V1 (A.j u.val.1.base) (hV1 ⟨φ u.val, u.property⟩) a1 := h1
    rw [h2, h1', ← pullbackStalkEquiv_openGerm A.j A.hj OC u.val.1.base V1
      (hV1 ⟨φ u.val, u.property⟩) a1, LinearEquiv.symm_apply_apply]


end PullbackFrames

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

end
