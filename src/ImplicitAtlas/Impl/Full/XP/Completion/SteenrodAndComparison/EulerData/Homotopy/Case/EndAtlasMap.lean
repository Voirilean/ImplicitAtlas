import Mathlib
import ImplicitAtlas.Specs.Full.SA.CylinderOrientation
import ImplicitAtlas.Specs.Full.SA.SectionEuler
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.AtlasSetup
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.ReindexVFC
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.EndHomeo
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.EndReg

/-!
# Isomorphism `AtlasMap` between `A_end'|_{T_end}` and `A₀|_{S₀}`

* `endCoversBy`: `T_end := Finset.univ.map emb` is a finite covering subatlas of `A_end'`.
* `endAtlasMap` & `endAtlasMapInv`: mutually inverse `AtlasMap`s between
  `A_end'.restrict T_end` and `A₀.toGA.restrict S₀`.
* `endAtlasMap_suppIff`, `endAtlasMap_deformInverse`, `endAtlasMap_regOpen`, `endAtlasMap_foot`.
-/

open CategoryTheory TopologicalSpace Topology Opposite Bundle
open scoped Manifold ContDiff
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false

section EndMap

variable {B : Type} [TopologicalSpace B] [T2Space B] [MetrizableSpace B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]

local instance (priority := high) : T2Space ↥(Set.Icc (0 : ℝ) 1) :=
  ⟨fun x y hxy => by
    have hne : (x.val : ℝ) ≠ y.val := Subtype.coe_ne_coe.mpr hxy
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨Subtype.val ⁻¹' Set.Iio ((x.val + y.val) / 2),
        Subtype.val ⁻¹' Set.Ioi ((x.val + y.val) / 2),
        isOpen_Iio.preimage continuous_subtype_val,
        isOpen_Ioi.preimage continuous_subtype_val, ?_, ?_, ?_⟩
      · show x.val < (x.val + y.val) / 2; linarith
      · show (x.val + y.val) / 2 < y.val; linarith
      · exact Set.disjoint_left.mpr fun z (hz1 : z.val < _) (hz2 : _ < z.val) => by linarith
    · refine ⟨Subtype.val ⁻¹' Set.Ioi ((x.val + y.val) / 2),
        Subtype.val ⁻¹' Set.Iio ((x.val + y.val) / 2),
        isOpen_Ioi.preimage continuous_subtype_val,
        isOpen_Iio.preimage continuous_subtype_val, ?_, ?_, ?_⟩
      · show (x.val + y.val) / 2 < x.val; linarith
      · show y.val < (x.val + y.val) / 2; linarith
      · exact Set.disjoint_left.mpr fun z (hz1 : _ < z.val) (hz2 : z.val < _) => by linarith⟩

local instance (priority := high) : T2Space (B × Set.Icc (0 : ℝ) 1) := Prod.t2Space

variable {ι₀ κ : Type} [DecidableEq ι₀] [DecidableEq κ] [Fintype κ]
  {s₀ : VFC.Sec n r E} [CompactSpace ↥(VFC.zeros s₀)]
  (A₀ : SectionDataAtlas s₀ ι₀) (S₀ : Finset ι₀)
  (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  (φ : κ → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  [CompactSpace ↥(famZeros S)]
  (hv : (famPre S φ).Valid ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r))
  (hb : GA.BoundaryRestrictionValid (boundaryAtlas S φ hv))
  (t₀ : Set.Icc (0 : ℝ) 1) (ht₀ : t₀ = cylBot ∨ t₀ = cylEndOne)
  (hs₀ : ∀ x : B, S (x, t₀) = s₀ x)
  (emb : ↥(↑S₀ : Set ι₀) ↪ κ)
  (hemb : ∀ a : ↥(↑S₀ : Set ι₀), φ (emb a) = cylinderDatum 𝓘(ℝ, VFC.Rn n) (A₀.datum a.val))

/-- The end atlas `endPre` cast to dimension `(n : ℤ) - r`. -/
theorem endPre_valid' :
    (endPre S φ hv hb t₀ ht₀ s₀ hs₀).Valid ((n : ℤ) - r) :=
  cylDim_sub_one n r ▸ endPre_valid S φ hv hb t₀ ht₀ s₀ hs₀

abbrev endAtlas' : GA.Atlas ↥(VFC.zeros s₀) κ ((n : ℤ) - r) :=
  GA.Atlas.ofPre (endPre S φ hv hb t₀ ht₀ s₀ hs₀) (endPre_valid' S φ hv hb t₀ ht₀ hs₀)

/-- Homeomorphism between the restricted end chart space and the restricted section chart space. -/
def endChartHomeo {I : Finset ↥(↑(endSubFinset S₀ emb) : Set κ)} {K : Finset ↥(↑S₀ : Set ι₀)}
    (hIK : ∀ a, a ∈ I ↔ endIdxEquiv S₀ emb a ∈ K) :
    (endCharts S φ hv hb t₀).space (GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I) ≃ₜ
      A₀.toGA.charts.space (GA.upSet (↑S₀ : Set ι₀) K) :=
  endChartHomeoRaw A₀ S₀ S φ t₀ (ht₀.imp (congrArg Subtype.val) (congrArg Subtype.val)) hs₀ emb hemb hIK

/-- `endChartHomeo` preserves regularity in both directions. -/
theorem endChartHomeo_reg_iff {I : Finset ↥(↑(endSubFinset S₀ emb) : Set κ)}
    {K : Finset ↥(↑S₀ : Set ι₀)} (hIK : ∀ a, a ∈ I ↔ endIdxEquiv S₀ emb a ∈ K)
    (y : (endCharts S φ hv hb t₀).space (GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I)) :
    y ∈ (endCharts S φ hv hb t₀).reg (GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I) ↔
      endChartHomeo A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hIK y ∈
        A₀.toGA.charts.reg (GA.upSet (↑S₀ : Set ι₀) K) :=
  endChartHomeoRaw_reg_iff A₀ S₀ S φ t₀ (ht₀.imp (congrArg Subtype.val) (congrArg Subtype.val)) hs₀ emb hemb hIK y

include hemb in
/-- `endSubFinset S₀ emb` covers `endAtlas'` whenever `S₀` covers `A₀.toGA`. -/
theorem endCoversBy (hS₀ : GA.CoversBy A₀.toGA (↑S₀ : Set ι₀)) :
    GA.CoversBy (endAtlas' S φ hv hb t₀ ht₀ hs₀) (↑(endSubFinset S₀ emb) : Set κ) := by
  intro x
  obtain ⟨K, hKS₀, z, hzreg, hzfoot⟩ := hS₀ x
  let K' : Finset ↥(↑S₀ : Set ι₀) := K.subtype (· ∈ (↑S₀ : Set ι₀))
  let I' : Finset ↥(↑(endSubFinset S₀ emb) : Set κ) := K'.map (endIdxEquiv S₀ emb).symm.toEmbedding
  have hIK : ∀ a, a ∈ I' ↔ endIdxEquiv S₀ emb a ∈ K' := fun a => by
    simp only [I', Finset.mem_map, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨b, hb, e⟩ => by rw [← e, Equiv.apply_symm_apply]; exact hb,
      fun ha => ⟨endIdxEquiv S₀ emb a, ha, (endIdxEquiv S₀ emb).symm_apply_apply a⟩⟩
  have hKeq : GA.upSet (↑S₀ : Set ι₀) K' = K := by
    ext b; simp [K', GA.mem_upSet]; exact fun hb => hKS₀ hb
  let z' : A₀.toGA.charts.space (GA.upSet (↑S₀ : Set ι₀) K') := by
    rw [hKeq]; exact z
  let y := (endChartHomeo A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hIK).symm z'
  refine ⟨GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I',
    fun a ha => (GA.mem_upSet.mp ha).1, y, ?_, ?_⟩
  · refine (endChartHomeo_reg_iff A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hIK y).mpr ?_
    rw [(endChartHomeo A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hIK).apply_symm_apply]
    have hcast : ∀ (L₁ L₂ : Finset ι₀) (hL : L₁ = L₂)
        (u : A₀.toGA.charts.space L₂), u ∈ A₀.toGA.charts.reg L₂ →
        (by rw [hL]; exact u : A₀.toGA.charts.space L₁) ∈ A₀.toGA.charts.reg L₁ := by
      rintro L₁ _ rfl u hu; exact hu
    exact hcast _ K hKeq z hzreg
  · have hf := (sectionFoot_iff s₀ (toThickening A₀.datum) ∅ K (Finset.empty_subset K) z
      (A₀.toGA.base x)).mp hzfoot
    refine (endFoot_iff S φ hv hb t₀ ∅ _ y ((endAtlas' S φ hv hb t₀ ht₀ hs₀).base x)).mpr ?_
    refine ⟨Finset.empty_subset _, fun a _ => ?_, ?_⟩
    · change (obsUpEquiv A₀ S₀ φ emb hemb hIK).symm z'.val.2 a = 0
      rw [obsUpEquiv_symm_apply]
      have h0 : z'.val.2 (upEquiv S₀ emb hIK a) = 0 := by
        have hcast : ∀ (L₁ L₂ : Finset ι₀) (hL : L₁ = L₂)
            (u : A₀.toGA.charts.space L₂) (b : ↥L₁),
            (∀ c : ↥L₂, u.val.2 c = 0) →
            (show ↥(thickSpace s₀ (toThickening A₀.datum) L₁) from (by rw [hL]; exact u)).val.2 b = 0 := by
          rintro L₁ _ rfl u b hu; exact hu b
        exact hcast _ K hKeq z _ (fun c => hf.1 c (Finset.not_mem_empty _))
      rw [h0, map_zero]
    · apply Subtype.ext; apply Subtype.ext
      refine Prod.ext (Prod.ext ?_ rfl) (obs_empty_eq _)
      have hcast : ∀ (L₁ L₂ : Finset ι₀) (hL : L₁ = L₂)
          (u : A₀.toGA.charts.space L₂),
          (show ↥(thickSpace s₀ (toThickening A₀.datum) L₁) from (by rw [hL]; exact u)).val.1 = u.val.1 := by
        rintro L₁ _ rfl u; rfl
      exact (hcast _ K hKeq z).trans hf.2.1.symm

/-- The `AtlasMap` from `endAtlas'|_{T_end}` to `A₀.toGA|_{S₀}`. -/
def endAtlasMap
    (hv_end : GA.RestrictionValid (endAtlas' S φ hv hb t₀ ht₀ hs₀) (↑(endSubFinset S₀ emb) : Set κ))
    (hv₀ : GA.RestrictionValid A₀.toGA (↑S₀ : Set ι₀)) :
    AtlasMap ((endAtlas' S φ hv hb t₀ ht₀ hs₀).restrict (↑(endSubFinset S₀ emb) : Set κ) hv_end)
      (A₀.toGA.restrict (↑S₀ : Set ι₀) hv₀) where
  idx := endIdxEquiv S₀ emb
  gam _ := MulEquiv.refl PUnit
  obs a := endObsCastEquiv (famDim_endIdx A₀ S₀ φ emb hemb a)
  obs_act _ _ _ := rfl
  dim_eq := rfl
  chart I K hIK := (endChartHomeo A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hIK).toContinuousMap
  chart_act _ _ _ _ _ := rfl
  chart_coord I K hIK a y := by
    change obsUpEquiv A₀ S₀ φ emb hemb hIK (show ↥(famSpace S φ _) from y.val.val).val.2
        ⟨(endIdxEquiv S₀ emb a.val).val, GA.mem_upSet.mpr ⟨(endIdxEquiv S₀ emb a.val).property,
          (hIK a.val).mp a.property⟩⟩ =
      endObsCastEquiv (famDim_endIdx A₀ S₀ φ emb hemb a.val)
        ((show ↥(famSpace S φ _) from y.val.val).val.2 ⟨a.val.val, GA.mem_upSet.mpr ⟨a.val.property, a.property⟩⟩)
    exact obsUpEquiv_apply A₀ S₀ φ emb hemb hIK (show ↥(famSpace S φ _) from y.val.val).val.2
      ⟨a.val.val, GA.mem_upSet.mpr ⟨a.val.property, a.property⟩⟩
  chart_reg I K hIK y hy :=
    (endChartHomeo_reg_iff A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hIK y).mp hy
  chart_foot I K hIK J L hJL y x hf := by
    letI : VectorBundle ℝ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) :=
      VectorBundle.pullback ℝ (cylProj 𝓘(ℝ, VFC.Rn n))
    letI : ContMDiffVectorBundle ∞ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))
        (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) :=
      ContMDiffVectorBundle.pullback (VFC.Rn r) E (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
        (cylProj 𝓘(ℝ, VFC.Rn n))
    have hf' := (endFoot_iff S φ hv hb t₀ _ _ y x).mp
      ((GA.foot_restrict_iff (endAtlas' S φ hv hb t₀ ht₀ hs₀).transitions I J y x).mp hf)
    obtain ⟨hIJ, hy0, hxy⟩ := (Atlas.foot_iff S φ _ _ y.val.val x.val.val).mp
      ⟨hf'.1, hf'.2.1, congrArg Subtype.val hf'.2.2⟩
    refine (GA.foot_restrict_iff A₀.toGA.transitions K L _ _).mpr ?_
    refine (sectionFoot_iff s₀ (toThickening A₀.datum) _ _ ?_ _ _).mpr ⟨?_, ?_, ?_⟩
    · intro b hb
      obtain ⟨a, ha⟩ := (upEquiv S₀ emb hIK).surjective ⟨b, hb⟩
      have ha' : a.val ∈ GA.upSet (↑(endSubFinset S₀ emb) : Set κ) J := hIJ a.property
      have heq : (upEquiv S₀ emb hJL ⟨a.val, ha'⟩).val = b := congrArg Subtype.val ha
      rw [← heq]
      exact (upEquiv S₀ emb hJL ⟨a.val, ha'⟩).property
    · intro b hb
      let a : ↥(GA.upSet (↑(endSubFinset S₀ emb) : Set κ) J) := (upEquiv S₀ emb hJL).symm b
      have haI : a.val ∉ GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I := by
        intro hmem
        apply hb
        have heq : (upEquiv S₀ emb hIK ⟨a.val, hmem⟩).val = b.val :=
          congrArg Subtype.val ((upEquiv S₀ emb hJL).apply_symm_apply b)
        rw [← heq]
        exact (upEquiv S₀ emb hIK ⟨a.val, hmem⟩).property
      have hzero : ∀ (b₁ b₂ : ↥(GA.upSet (↑S₀ : Set ι₀) L)), b₁ = b₂ →
          obsUpEquiv A₀ S₀ φ emb hemb hJL (show ↥(famSpace S φ _) from y.val.val).val.2 b₁ = 0 →
          obsUpEquiv A₀ S₀ φ emb hemb hJL (show ↥(famSpace S φ _) from y.val.val).val.2 b₂ = 0 := by
        rintro b₁ _ rfl h; exact h
      refine hzero (upEquiv S₀ emb hJL a) b ((upEquiv S₀ emb hJL).apply_symm_apply b) ?_
      rw [obsUpEquiv_apply A₀ S₀ φ emb hemb hJL, hy0 a haI, map_zero]
    · exact congrArg (fun p => p.1.1) hxy
    · intro b
      let aI : ↥(GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I) := (upEquiv S₀ emb hIK).symm b
      have haJ : aI.val ∈ GA.upSet (↑(endSubFinset S₀ emb) : Set κ) J := hIJ aI.property
      have hcoord := congrFun (congrArg Prod.snd hxy) aI
      have hbI : upEquiv S₀ emb hIK aI = b := (upEquiv S₀ emb hIK).apply_symm_apply b
      have hbJ : (upEquiv S₀ emb hJL ⟨aI.val, haJ⟩).val = b.val := congrArg Subtype.val hbI
      have hbL : b.val ∈ GA.upSet (↑S₀ : Set ι₀) L :=
        hbJ ▸ (upEquiv S₀ emb hJL ⟨aI.val, haJ⟩).property
      have hcast_eq : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (v : VFC.Rn m₁),
          HEq (endObsCastEquiv h v) v := fun h v => by subst h; exact HEq.rfl
      change obsUpEquiv A₀ S₀ φ emb hemb hIK (show ↥(famSpace S φ _) from x.val.val).val.2 b =
        obsUpEquiv A₀ S₀ φ emb hemb hJL (show ↥(famSpace S φ _) from y.val.val).val.2 ⟨b.val, hbL⟩
      have h1 : HEq (obsUpEquiv A₀ S₀ φ emb hemb hIK (show ↥(famSpace S φ _) from x.val.val).val.2 b)
          ((show ↥(famSpace S φ _) from x.val.val).val.2 aI) :=
        (congr_arg_heq (fun t => obsUpEquiv A₀ S₀ φ emb hemb hIK
            (show ↥(famSpace S φ _) from x.val.val).val.2 t) hbI.symm).trans
          ((heq_of_eq (obsUpEquiv_apply A₀ S₀ φ emb hemb hIK
            (show ↥(famSpace S φ _) from x.val.val).val.2 aI)).trans (hcast_eq _ _))
      have h2 : HEq (obsUpEquiv A₀ S₀ φ emb hemb hJL (show ↥(famSpace S φ _) from y.val.val).val.2 ⟨b.val, hbL⟩)
          ((show ↥(famSpace S φ _) from y.val.val).val.2 ⟨aI.val, haJ⟩) :=
        (congr_arg_heq (fun t => obsUpEquiv A₀ S₀ φ emb hemb hJL
            (show ↥(famSpace S φ _) from y.val.val).val.2 t) (Subtype.ext hbJ.symm)).trans
          ((heq_of_eq (obsUpEquiv_apply A₀ S₀ φ emb hemb hJL
            (show ↥(famSpace S φ _) from y.val.val).val.2 ⟨aI.val, haJ⟩)).trans (hcast_eq _ _))
      exact eq_of_heq (h1.trans ((heq_of_eq hcoord).trans h2.symm))

/-- The inverse `AtlasMap` from `A₀.toGA|_{S₀}` to `endAtlas'|_{T_end}`, used for `DeformInverse`
and `SuppIff`. -/
def endAtlasMapInv
    (hv_end : GA.RestrictionValid (endAtlas' S φ hv hb t₀ ht₀ hs₀) (↑(endSubFinset S₀ emb) : Set κ))
    (hv₀ : GA.RestrictionValid A₀.toGA (↑S₀ : Set ι₀)) :
    AtlasMap (A₀.toGA.restrict (↑S₀ : Set ι₀) hv₀)
      ((endAtlas' S φ hv hb t₀ ht₀ hs₀).restrict (↑(endSubFinset S₀ emb) : Set κ) hv_end) where
  idx := (endIdxEquiv S₀ emb).symm
  gam _ := MulEquiv.refl PUnit
  obs b := (endObsCastEquiv (famDim_emb A₀ S₀ φ emb hemb b)).symm
  obs_act _ _ _ := rfl
  dim_eq := rfl
  chart K I hKI :=
    (endChartHomeo A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb
      (fun a => by
        have h := hKI (endIdxEquiv S₀ emb a)
        rw [Equiv.symm_apply_apply] at h
        exact h.symm)).symm.toContinuousMap
  chart_act _ _ _ _ _ := rfl
  chart_coord K I hKI b z := by
    have hIK : ∀ a, a ∈ I ↔ endIdxEquiv S₀ emb a ∈ K := fun a => by
      have h := hKI (endIdxEquiv S₀ emb a)
      rw [Equiv.symm_apply_apply] at h
      exact h.symm
    change (obsUpEquiv A₀ S₀ φ emb hemb hIK).symm z.val.2
        ⟨emb b.val, GA.mem_upSet.mpr ⟨_, (hKI b.val).mp b.property⟩⟩ =
      (endObsCastEquiv (famDim_emb A₀ S₀ φ emb hemb b.val)).symm
        (z.val.2 ⟨b.val.val, GA.mem_upSet.mpr ⟨b.val.property, b.property⟩⟩)
    rw [obsUpEquiv_symm_apply]
    have hup : upEquiv S₀ emb hIK
        ⟨emb b.val, GA.mem_upSet.mpr ⟨Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨b.val, Finset.mem_univ _, rfl⟩),
          (hKI b.val).mp b.property⟩⟩ =
        ⟨b.val.val, GA.mem_upSet.mpr ⟨b.val.property, b.property⟩⟩ :=
      Subtype.ext (congrArg (fun a : ↥(↑S₀ : Set ι₀) => a.val) ((endIdxEquiv S₀ emb).apply_symm_apply b.val))
    have hsymm : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (v : VFC.Rn m₂),
        HEq ((endObsCastEquiv h).symm v) v := fun h v => by subst h; exact HEq.rfl
    exact eq_of_heq ((hsymm _ _).trans ((congr_arg_heq (fun i => z.val.2 i) hup).trans (hsymm _ _).symm))
  chart_reg K I hKI z hz := by
    have hIK : ∀ a, a ∈ I ↔ endIdxEquiv S₀ emb a ∈ K := fun a => by
      have h := hKI (endIdxEquiv S₀ emb a)
      rw [Equiv.symm_apply_apply] at h
      exact h.symm
    refine (endChartHomeo_reg_iff A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hIK _).mpr ?_
    change endChartHomeo A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hIK
      ((endChartHomeo A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hIK).symm z) ∈ _
    rw [(endChartHomeo A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hIK).apply_symm_apply]
    exact hz
  chart_foot K I hKI L J hLJ z x hf := by
    have hIK : ∀ a, a ∈ I ↔ endIdxEquiv S₀ emb a ∈ K := fun a => by
      have h := hKI (endIdxEquiv S₀ emb a)
      rw [Equiv.symm_apply_apply] at h
      exact h.symm
    have hJL : ∀ a, a ∈ J ↔ endIdxEquiv S₀ emb a ∈ L := fun a => by
      have h := hLJ (endIdxEquiv S₀ emb a)
      rw [Equiv.symm_apply_apply] at h
      exact h.symm
    have hf' := (GA.foot_restrict_iff A₀.toGA.transitions K L z x).mp hf
    have hKL := hf'.1
    obtain ⟨hz0, hxz1, hxz2⟩ := (sectionFoot_iff s₀ (toThickening A₀.datum) _ _ hKL z x).mp hf'
    refine (GA.foot_restrict_iff (endAtlas' S φ hv hb t₀ ht₀ hs₀).transitions I J _ _).mpr ?_
    refine (endFoot_iff S φ hv hb t₀ _ _ _ _).mpr ?_
    refine ⟨?_, fun a ha => ?_, ?_⟩
    · intro a ha
      have ha' : (upEquiv S₀ emb hIK ⟨a, ha⟩).val ∈ GA.upSet (↑S₀ : Set ι₀) L :=
        hKL (upEquiv S₀ emb hIK ⟨a, ha⟩).property
      have heq : emb (endIdxEquiv S₀ emb ⟨a, (GA.mem_upSet.mp ha).1⟩) = a :=
        endIdxEquiv_val S₀ emb ⟨a, (GA.mem_upSet.mp ha).1⟩
      rw [← heq]
      exact ((upEquiv S₀ emb hJL).symm ⟨_, ha'⟩).property
    · change (obsUpEquiv A₀ S₀ φ emb hemb hJL).symm z.val.2 a = 0
      rw [obsUpEquiv_symm_apply]
      have hbK : (upEquiv S₀ emb hJL a).val ∉ GA.upSet (↑S₀ : Set ι₀) K := by
        intro hmem
        apply ha
        have heq : emb (endIdxEquiv S₀ emb ⟨a.val, (GA.mem_upSet.mp a.property).1⟩) = a.val :=
          endIdxEquiv_val S₀ emb ⟨a.val, (GA.mem_upSet.mp a.property).1⟩
        rw [← heq]
        exact ((upEquiv S₀ emb hIK).symm ⟨_, hmem⟩).property
      have hz0' : z.val.2 (upEquiv S₀ emb hJL a) = 0 := hz0 (upEquiv S₀ emb hJL a) hbK
      rw [hz0', map_zero]
    · apply Subtype.ext; apply Subtype.ext
      refine Prod.ext (Prod.ext hxz1.symm rfl) ?_
      funext a
      change (obsUpEquiv A₀ S₀ φ emb hemb hJL).symm z.val.2 ⟨a.val, _⟩ =
        (obsUpEquiv A₀ S₀ φ emb hemb hIK).symm x.val.2 a
      rw [obsUpEquiv_symm_apply, obsUpEquiv_symm_apply]
      congr 1
      exact (hxz2 (upEquiv S₀ emb hIK a)).symm

theorem endAtlasMap_suppIff
    (hv_end : GA.RestrictionValid (endAtlas' S φ hv hb t₀ ht₀ hs₀) (↑(endSubFinset S₀ emb) : Set κ))
    (hv₀ : GA.RestrictionValid A₀.toGA (↑S₀ : Set ι₀)) :
    SuppIff (endAtlasMap A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hv_end hv₀) := by
  intro I J Z p
  let φm := endAtlasMap A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hv_end hv₀
  let φinv := endAtlasMapInv A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hv_end hv₀
  have hE : ∀ a, a ∈ (∅ : Finset ↥(↑(endSubFinset S₀ emb) : Set κ)) ↔ φm.idx a ∈ (∅ : Finset ↥(↑S₀ : Set ι₀)) :=
    fun _ => by simp
  have hE' : ∀ b, b ∈ (∅ : Finset ↥(↑S₀ : Set ι₀)) ↔ φinv.idx b ∈ (∅ : Finset ↥(↑(endSubFinset S₀ emb) : Set κ)) :=
    fun _ => by simp
  rw [VA.mem_supp, VA.mem_supp, deformTo_vec, deformTo_foot]
  constructor
  · rintro ⟨h0, x, hxZ, hf⟩
    have hv0 : p.val.1 = 0 := (obsEq (φm.fin _ _ φm.mem_univ)).map_eq_zero_iff.mp h0
    refine ⟨hv0, x, hxZ, ?_⟩
    have hJmem : ∀ b, b ∈ φm.intervalEmb J ↔ φinv.idx b ∈ J := fun b => by
      change b ∈ J.map (endIdxEquiv S₀ emb).toEmbedding ↔ (endIdxEquiv S₀ emb).symm b ∈ J
      rw [Finset.mem_map]
      exact ⟨fun ⟨a, ha, e⟩ => by
          have he : endIdxEquiv S₀ emb a = b := e
          rw [← he, (endIdxEquiv S₀ emb).symm_apply_apply]; exact ha,
        fun hb => ⟨(endIdxEquiv S₀ emb).symm b, hb, (endIdxEquiv S₀ emb).apply_symm_apply b⟩⟩
    have hf2 := φinv.chart_foot ∅ ∅ hE' (φm.intervalEmb J) J hJmem
      (φm.chart J (φm.intervalEmb J) (φm.mem_intervalEmb J) p.val.2.2)
      ((A₀.toGA.restrict (↑S₀ : Set ι₀) hv₀).base x) hf
    have hbase : φinv.chart ∅ ∅ hE' ((A₀.toGA.restrict (↑S₀ : Set ι₀) hv₀).base x) =
        ((endAtlas' S φ hv hb t₀ ht₀ hs₀).restrict (↑(endSubFinset S₀ emb) : Set κ) hv_end).base x := by
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
      exact Prod.ext rfl (obs_empty_eq _)
    have hpt : φinv.chart (φm.intervalEmb J) J hJmem
        (φm.chart J (φm.intervalEmb J) (φm.mem_intervalEmb J) p.val.2.2) = p.val.2.2 :=
      (endChartHomeo A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb (φm.mem_intervalEmb J)).symm_apply_apply _
    rw [hbase, hpt] at hf2
    exact hf2
  · rintro ⟨h0, x, hxZ, hf⟩
    refine ⟨by rw [h0, map_zero], x, hxZ, ?_⟩
    have hf2 := φm.chart_foot ∅ ∅ hE J (φm.intervalEmb J) (φm.mem_intervalEmb J)
      p.val.2.2 (((endAtlas' S φ hv hb t₀ ht₀ hs₀).restrict _ hv_end).base x) hf
    have hbase : φm.chart ∅ ∅ hE (((endAtlas' S φ hv hb t₀ ht₀ hs₀).restrict _ hv_end).base x) =
        (A₀.toGA.restrict (↑S₀ : Set ι₀) hv₀).base x := by
      apply Subtype.ext
      exact Prod.ext rfl (obs_empty_eq _)
    rw [hbase] at hf2
    exact hf2

def endAtlasMap_deformInverse
    (hv_end : GA.RestrictionValid (endAtlas' S φ hv hb t₀ ht₀ hs₀) (↑(endSubFinset S₀ emb) : Set κ))
    (hv₀ : GA.RestrictionValid A₀.toGA (↑S₀ : Set ι₀)) :
    DeformInverse (endAtlasMap A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hv_end hv₀) := by
  let φm := endAtlasMap A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hv_end hv₀
  let φinv := endAtlasMapInv A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hv_end hv₀
  have hmem : ∀ (I : Finset ↥(↑(endSubFinset S₀ emb) : Set κ)) (b : ↥(↑S₀ : Set ι₀)),
      b ∈ φm.intervalEmb I ↔ φinv.idx b ∈ I := fun I b => by
    change b ∈ I.map (endIdxEquiv S₀ emb).toEmbedding ↔ (endIdxEquiv S₀ emb).symm b ∈ I
    rw [Finset.mem_map]
    exact ⟨fun ⟨a, ha, e⟩ => by
        have he : endIdxEquiv S₀ emb a = b := e
        rw [← he, (endIdxEquiv S₀ emb).symm_apply_apply]; exact ha,
      fun hb => ⟨(endIdxEquiv S₀ emb).symm b, hb, (endIdxEquiv S₀ emb).apply_symm_apply b⟩⟩
  refine ⟨fun I J => deformTo φinv (φm.intervalEmb I) (φm.intervalEmb J) I J (hmem I) (hmem J),
    fun I J p => ?_, fun I J q => ?_⟩
  · apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext a
      have ha_eq : (φinv.fin Finset.univ Finset.univ φinv.mem_univ).idx
          ⟨endIdxEquiv S₀ emb a.val, Finset.mem_univ _⟩ = a :=
        Subtype.ext ((endIdxEquiv S₀ emb).symm_apply_apply a.val)
      have hcast_eq : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (v : VFC.Rn m₁),
          HEq (endObsCastEquiv h v) v := fun h v => by subst h; exact HEq.rfl
      have hcast_symm : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (v : VFC.Rn m₂),
          HEq ((endObsCastEquiv h).symm v) v := fun h v => by subst h; exact HEq.rfl
      rw [← ha_eq]
      change obsEq (φinv.fin Finset.univ Finset.univ φinv.mem_univ)
          (obsEq (φm.fin Finset.univ Finset.univ φm.mem_univ) p.val.1)
          ((φinv.fin Finset.univ Finset.univ φinv.mem_univ).idx
            ⟨endIdxEquiv S₀ emb a.val, Finset.mem_univ _⟩) =
        p.val.1 ((φinv.fin Finset.univ Finset.univ φinv.mem_univ).idx
            ⟨endIdxEquiv S₀ emb a.val, Finset.mem_univ _⟩)
      rw [obsEq_apply]
      change (endObsCastEquiv (famDim_emb A₀ S₀ φ emb hemb (endIdxEquiv S₀ emb a.val))).symm
          (obsEq (φm.fin Finset.univ Finset.univ φm.mem_univ) p.val.1
            ((φm.fin Finset.univ Finset.univ φm.mem_univ).idx a)) = _
      rw [obsEq_apply]
      exact eq_of_heq ((hcast_symm _ _).trans ((hcast_eq _ _).trans
        (congr_arg_heq (fun i => p.val.1 i) ha_eq.symm)))
    · funext a
      change p.val.2.1 ((endIdxEquiv S₀ emb).symm (endIdxEquiv S₀ emb a)) = p.val.2.1 a
      rw [(endIdxEquiv S₀ emb).symm_apply_apply]
    · exact (endChartHomeo A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb (φm.mem_intervalEmb J)).symm_apply_apply _
  · apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext b
      have hb_eq : (φm.fin Finset.univ Finset.univ φm.mem_univ).idx
          ⟨(endIdxEquiv S₀ emb).symm b.val, Finset.mem_univ _⟩ = b :=
        Subtype.ext ((endIdxEquiv S₀ emb).apply_symm_apply b.val)
      have hcast_eq : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (v : VFC.Rn m₁),
          HEq (endObsCastEquiv h v) v := fun h v => by subst h; exact HEq.rfl
      have hcast_symm : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (v : VFC.Rn m₂),
          HEq ((endObsCastEquiv h).symm v) v := fun h v => by subst h; exact HEq.rfl
      rw [← hb_eq]
      change obsEq (φm.fin Finset.univ Finset.univ φm.mem_univ)
          (obsEq (φinv.fin Finset.univ Finset.univ φinv.mem_univ) q.val.1)
          ((φm.fin Finset.univ Finset.univ φm.mem_univ).idx
            ⟨(endIdxEquiv S₀ emb).symm b.val, Finset.mem_univ _⟩) =
        q.val.1 ((φm.fin Finset.univ Finset.univ φm.mem_univ).idx
            ⟨(endIdxEquiv S₀ emb).symm b.val, Finset.mem_univ _⟩)
      rw [obsEq_apply]
      change endObsCastEquiv (famDim_endIdx A₀ S₀ φ emb hemb ((endIdxEquiv S₀ emb).symm b.val))
          (obsEq (φinv.fin Finset.univ Finset.univ φinv.mem_univ) q.val.1
            ((φinv.fin Finset.univ Finset.univ φinv.mem_univ).idx b)) = _
      rw [obsEq_apply]
      exact eq_of_heq ((hcast_eq _ _).trans ((hcast_symm _ _).trans
        (congr_arg_heq (fun i => q.val.1 i) hb_eq.symm)))
    · funext b
      change q.val.2.1 (endIdxEquiv S₀ emb ((endIdxEquiv S₀ emb).symm b)) = q.val.2.1 b
      rw [(endIdxEquiv S₀ emb).apply_symm_apply]
    · exact (endChartHomeo A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb (φm.mem_intervalEmb J)).apply_symm_apply _

theorem endAtlasMap_regOpen
    (hv_end : GA.RestrictionValid (endAtlas' S φ hv hb t₀ ht₀ hs₀) (↑(endSubFinset S₀ emb) : Set κ))
    (hv₀ : GA.RestrictionValid A₀.toGA (↑S₀ : Set ι₀))
    (I : Finset ↥(↑(endSubFinset S₀ emb) : Set κ)) :
    IsOpenEmbedding (regMap (endAtlasMap A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hv_end hv₀) I) := by
  let φm := endAtlasMap A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hv_end hv₀
  let h := endChartHomeo A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb (φm.mem_intervalEmb I)
  let hreg : ((endAtlas' S φ hv hb t₀ ht₀ hs₀).restrict (↑(endSubFinset S₀ emb) : Set κ) hv_end).Regular I ≃ₜ
      (A₀.toGA.restrict (↑S₀ : Set ι₀) hv₀).Regular (φm.intervalEmb I) :=
    { toFun := regMap φm I
      invFun := fun z => ⟨h.symm z.val, (endChartHomeo_reg_iff A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb
        (φm.mem_intervalEmb I) (h.symm z.val)).mpr (by rw [h.apply_symm_apply]; exact z.property)⟩
      left_inv := fun y => Subtype.ext (h.symm_apply_apply y.val)
      right_inv := fun z => Subtype.ext (h.apply_symm_apply z.val)
      continuous_toFun := (regMap φm I).continuous
      continuous_invFun := (h.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  exact hreg.isOpenEmbedding

theorem endAtlasMap_foot
    (hv_end : GA.RestrictionValid (endAtlas' S φ hv hb t₀ ht₀ hs₀) (↑(endSubFinset S₀ emb) : Set κ))
    (hv₀ : GA.RestrictionValid A₀.toGA (↑S₀ : Set ι₀))
    (I : Finset ↥(↑(endSubFinset S₀ emb) : Set κ)) (x : ↥(VFC.zeros s₀))
    (y : ((endAtlas' S φ hv hb t₀ ht₀ hs₀).restrict (↑(endSubFinset S₀ emb) : Set κ) hv_end).Regular I)
    (p : GA.Foot ((endAtlas' S φ hv hb t₀ ht₀ hs₀).restrict _ hv_end).transitions ∅ I y.val
      (((endAtlas' S φ hv hb t₀ ht₀ hs₀).restrict _ hv_end).base x)) :
    GA.Foot (A₀.toGA.restrict (↑S₀ : Set ι₀) hv₀).transitions ∅
      ((endAtlasMap A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hv_end hv₀).intervalEmb I)
      ((regMap (endAtlasMap A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hv_end hv₀) I y).val)
      ((A₀.toGA.restrict (↑S₀ : Set ι₀) hv₀).base x) := by
  let φm := endAtlasMap A₀ S₀ S φ hv hb t₀ ht₀ hs₀ emb hemb hv_end hv₀
  have hE : ∀ a, a ∈ (∅ : Finset ↥(↑(endSubFinset S₀ emb) : Set κ)) ↔ φm.idx a ∈ (∅ : Finset ↥(↑S₀ : Set ι₀)) :=
    fun _ => by simp
  have hf := φm.chart_foot ∅ ∅ hE I (φm.intervalEmb I) (φm.mem_intervalEmb I) y.val
    (((endAtlas' S φ hv hb t₀ ht₀ hs₀).restrict _ hv_end).base x) p
  have hbase : φm.chart ∅ ∅ hE (((endAtlas' S φ hv hb t₀ ht₀ hs₀).restrict _ hv_end).base x) =
      (A₀.toGA.restrict (↑S₀ : Set ι₀) hv₀).base x := by
    apply Subtype.ext
    exact Prod.ext rfl (obs_empty_eq _)
  rw [hbase] at hf
  exact hf

end EndMap

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

end
