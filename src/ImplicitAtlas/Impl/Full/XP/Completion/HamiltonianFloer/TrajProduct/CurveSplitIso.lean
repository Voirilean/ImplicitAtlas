import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveSplit

set_option synthInstance.maxHeartbeats 200000

/-!
# Splitting Isomorphism and Stability (`CurveSplitIso`)
Given `D : NodeSplitData W`, constructs `splitLeft D : StableMarked 0 (2 + r_a)`,
`splitRight D : StableMarked 0 (2 + r_b)`, and `splitIso D : MarkedCurve.Iso W.val (clutchCurve ...)`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.DualTree
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.Genus0Rigidity
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutching
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutchingMap
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveSplit

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveSplitIso

variable {r_a r_b : ℕ} {W : StableMarked 0 (2 + (r_a + r_b))} (D : NodeSplitData W)

private theorem qStar_mem_W_nodes : W.val.curve.ν D.aL ∈ W.val.curve.nodes :=
  ⟨D.aL, D.aR, fun h => by
    have := D.haL; rw [h, D.haR] at this; exact Bool.false_ne_true this, rfl, D.hν_eq.symm⟩

/-- Marks on the left split curve: `1` is the separating node `q*`, others come from `W`. -/
def splitLeftMark (k : Fin (2 + r_a)) : (sideNodalCurve D true).C :=
  if hk : k.val = 1 then ⟨W.val.curve.ν D.aL, D.aL, D.haL, rfl⟩
  else ⟨W.val.mark ⟨k.val, by omega⟩, by obtain ⟨x, hx, hν⟩ := D.hmarkL k hk; exact ⟨x, hx, hν⟩⟩

/-- Marks on the right split curve: `0` is the separating node `q*`, others come from `W`. -/
def splitRightMark (k : Fin (2 + r_b)) : (sideNodalCurve D false).C :=
  if hk : k.val = 0 then ⟨W.val.curve.ν D.aR, D.aR, D.haR, rfl⟩
  else ⟨W.val.mark ⟨if k.val = 1 then 1 else k.val + r_a, by split_ifs <;> omega⟩, by
    obtain ⟨y, hy, hν⟩ := D.hmarkR k hk; exact ⟨y, hy, hν⟩⟩

private theorem splitLeftMark_legal :
    legalMarks (sideNodalCurve D true).ν (splitLeftMark D) := by
  constructor
  · intro i j hij; have hval := congrArg Subtype.val hij
    unfold splitLeftMark at hval
    by_cases hi : i.val = 1 <;> by_cases hj : j.val = 1
    · exact Fin.ext (by omega)
    · simp only [dif_pos hi, dif_neg hj] at hval
      exact absurd (hval ▸ qStar_mem_W_nodes D) (W.val.mark_not_mem_nodes _)
    · simp only [dif_neg hi, dif_pos hj] at hval
      exact absurd (hval.symm ▸ qStar_mem_W_nodes D) (W.val.mark_not_mem_nodes _)
    · simp only [dif_neg hi, dif_neg hj] at hval
      have h := congrArg Fin.val (W.val.legal.1 hval); exact Fin.ext h
  · intro i hnode
    have hm : splitLeftMark D i ∈ (sideNodalCurve D true).nodes := hnode
    unfold splitLeftMark at hm; split_ifs at hm with hi
    · exact qStar_not_mem_sideNodes D true hm
    · exact W.val.mark_not_mem_nodes _ (sideNodalCurve_nodes_subset D true ⟨_, hm, rfl⟩)

private theorem splitRightMark_legal :
    legalMarks (sideNodalCurve D false).ν (splitRightMark D) := by
  constructor
  · intro i j hij; have hval := congrArg Subtype.val hij
    unfold splitRightMark at hval
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact Fin.ext (by omega)
    · simp only [dif_pos hi, dif_neg hj] at hval
      exact absurd ((D.hν_eq.trans hval) ▸ qStar_mem_W_nodes D) (W.val.mark_not_mem_nodes _)
    · simp only [dif_neg hi, dif_pos hj] at hval
      exact absurd ((D.hν_eq.trans hval.symm) ▸ qStar_mem_W_nodes D) (W.val.mark_not_mem_nodes _)
    · simp only [dif_neg hi, dif_neg hj] at hval
      have h := congrArg Fin.val (W.val.legal.1 hval)
      dsimp only at h; split_ifs at h <;> exact Fin.ext (by omega)
  · intro i hnode
    have hm : splitRightMark D i ∈ (sideNodalCurve D false).nodes := hnode
    unfold splitRightMark at hm; by_cases hi : i.val = 0
    · simp only [dif_pos hi] at hm
      have h' : (⟨W.val.curve.ν D.aL, ⟨D.aR, D.haR, D.hν_eq.symm⟩⟩ : (sideNodalCurve D false).C) =
          ⟨W.val.curve.ν D.aR, ⟨D.aR, D.haR, rfl⟩⟩ := Subtype.ext D.hν_eq
      rw [← h'] at hm; exact qStar_not_mem_sideNodes D false hm
    · simp only [dif_neg hi] at hm
      exact W.val.mark_not_mem_nodes _ (sideNodalCurve_nodes_subset D false ⟨_, hm, rfl⟩)

def splitLeftCurve : MarkedCurve 0 (2 + r_a) :=
  ⟨sideNodalCurve D true, splitLeftMark D, splitLeftMark_legal D, sideArithmeticGenus_zero D true⟩

def splitRightCurve : MarkedCurve 0 (2 + r_b) :=
  ⟨sideNodalCurve D false, splitRightMark D, splitRightMark_legal D, sideArithmeticGenus_zero D false⟩

private theorem splitLeft_isStable :
    DM.IsStable (DM.markedRelation 0 (2 + r_a)) (splitLeftCurve D) := by
  apply genusZero_isStable_of_noUnstable; intro L hLu
  set K := (sideComp_equiv D true L).1
  have himg : specialOn W.val K ⊆ Subtype.val '' specialOn (splitLeftCurve D) L := by
    intro a ha
    have haL : D.isLeft (ConnectedComponents.mk a) = true := by rw [ha.1]; exact (sideComp_equiv D true L).2
    refine ⟨⟨a, haL⟩, ⟨by apply (sideComp_equiv D true).injective; exact Subtype.ext ha.1, ?_⟩, rfl⟩
    rcases ha.2 with ⟨b, hne, hν⟩ | ⟨j, hj⟩
    · cases hb : D.isLeft (ConnectedComponents.mk b)
      · have hx := (D.hcross a b haL hb hν).1
        exact Or.inr ⟨⟨1, by omega⟩, Subtype.ext (by simp [splitLeftCurve, splitLeftMark, sideNodalCurve, hx])⟩
      · exact Or.inl ⟨⟨b, hb⟩, fun h => hne (congrArg Subtype.val h), Subtype.ext hν⟩
    · by_cases hj1 : j.val = 1
      · obtain ⟨y, hy, hyν⟩ := D.hmarkR ⟨1, by omega⟩ (by simp); simp only [if_pos rfl] at hyν
        have hne : a ≠ y := fun h => by rw [h, hy] at haL; exact Bool.false_ne_true haL
        exact absurd ⟨a, y, hne, hj.symm, by rw [hyν]; congr 1; ext; exact hj1.symm⟩ (W.val.mark_not_mem_nodes j)
      · by_cases hja : j.val < 2 + r_a
        · exact Or.inr ⟨⟨j.val, hja⟩, Subtype.ext (by simp [splitLeftCurve, splitLeftMark, hj1, sideNodalCurve, hj])⟩
        · obtain ⟨y, hy, hyν⟩ := D.hmarkR ⟨j.val - r_a, by omega⟩ (by simp; omega)
          simp only [if_neg (by simp; omega : j.val - r_a ≠ 1)] at hyν
          have hne : a ≠ y := fun h => by rw [h, hy] at haL; exact Bool.false_ne_true haL
          exact absurd ⟨a, y, hne, hj.symm, by rw [hyν]; congr 1; ext; simp; omega⟩ (W.val.mark_not_mem_nodes j)
  exact noUnstableRational_of_isStable 0 (2 + (r_a + r_b)) W.val W.property K
    ⟨genusZero_componentGenus_eq_zero W.val.genus_eq K, (hLu.2.1.image Subtype.val).subset himg,
     (Set.ncard_le_ncard himg (hLu.2.1.image Subtype.val)).trans ((Set.ncard_image_le hLu.2.1).trans hLu.2.2)⟩

private theorem splitRight_isStable :
    DM.IsStable (DM.markedRelation 0 (2 + r_b)) (splitRightCurve D) := by
  apply genusZero_isStable_of_noUnstable; intro L hLu
  set K := (sideComp_equiv D false L).1
  have himg : specialOn W.val K ⊆ Subtype.val '' specialOn (splitRightCurve D) L := by
    intro a ha
    have haR : D.isLeft (ConnectedComponents.mk a) = false := by rw [ha.1]; exact (sideComp_equiv D false L).2
    refine ⟨⟨a, haR⟩, ⟨by apply (sideComp_equiv D false).injective; exact Subtype.ext ha.1, ?_⟩, rfl⟩
    rcases ha.2 with ⟨b, hne, hν⟩ | ⟨j, hj⟩
    · cases hb : D.isLeft (ConnectedComponents.mk b)
      · exact Or.inl ⟨⟨b, hb⟩, fun h => hne (congrArg Subtype.val h), Subtype.ext hν⟩
      · have hx := (D.hcross b a hb haR hν.symm).2
        exact Or.inr ⟨⟨0, by omega⟩, Subtype.ext (by simp [splitRightCurve, splitRightMark, sideNodalCurve, hx])⟩
    · by_cases hj1 : j.val = 1
      · refine Or.inr ⟨⟨1, by omega⟩, Subtype.ext ?_⟩
        simp only [splitRightCurve, splitRightMark, sideNodalCurve, Nat.one_ne_zero, ↓reduceDIte, ↓reduceIte]
        rw [← hj]; congr 1; ext; exact hj1.symm
      · by_cases hja : j.val < 2 + r_a
        · obtain ⟨x, hx, hxν⟩ := D.hmarkL ⟨j.val, hja⟩ hj1
          have hne : x ≠ a := fun h => by rw [h, haR] at hx; exact Bool.false_ne_true hx
          exact absurd ⟨x, a, hne, hxν, hj.symm⟩ (W.val.mark_not_mem_nodes j)
        · refine Or.inr ⟨⟨j.val - r_a, by omega⟩, Subtype.ext ?_⟩
          have hne0 : j.val - r_a ≠ 0 := by omega
          have hne1 : j.val - r_a ≠ 1 := by omega
          simp only [splitRightCurve, splitRightMark, sideNodalCurve, dif_neg hne0, if_neg hne1]
          rw [← hj]; congr 1; ext; simp; omega
  exact noUnstableRational_of_isStable 0 (2 + (r_a + r_b)) W.val W.property K
    ⟨genusZero_componentGenus_eq_zero W.val.genus_eq K, (hLu.2.1.image Subtype.val).subset himg,
     (Set.ncard_le_ncard himg (hLu.2.1.image Subtype.val)).trans ((Set.ncard_image_le hLu.2.1).trans hLu.2.2)⟩

def splitLeft : StableMarked 0 (2 + r_a) := ⟨splitLeftCurve D, splitLeft_isStable D⟩
def splitRight : StableMarked 0 (2 + r_b) := ⟨splitRightCurve D, splitRight_isStable D⟩

private theorem contMDiff_sideVal (b : Bool) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Subtype.val : ↥(sideOpens D b) → W.val.curve.N) := by
  intro x; rw [contMDiffAt_iff]; refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  rw [show Set.range (𝓘(ℂ, ℂ) : ℂ → ℂ) = Set.univ by simp [modelWithCornersSelf], contDiffWithinAt_univ]
  have hev := TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq (H := ℂ) (sideOpens D b) (x := x)
  have hsrc : (chartAt ℂ x.1).target ∈ 𝓝 (chartAt ℂ x.1 x.1) :=
    (chartAt ℂ x.1).open_target.mem_nhds ((chartAt ℂ x.1).map_source (mem_chart_source ℂ x.1))
  have hF : (fun t : ℂ => extChartAt 𝓘(ℂ, ℂ) x.1 (((extChartAt 𝓘(ℂ, ℂ) x).symm t).1))
      =ᶠ[𝓝 (extChartAt 𝓘(ℂ, ℂ) x x)] id := by
    change _ =ᶠ[𝓝 (chartAt ℂ x.1 x.1)] id
    filter_upwards [hev, hsrc] with t ht hts
    change chartAt ℂ x.1 (((chartAt ℂ x).symm t).1) = t
    have hz : (((chartAt ℂ x).symm t : ↥(sideOpens D b)) : W.val.curve.N) = (chartAt ℂ x.1).symm t := by
      simpa [Function.comp_apply] using ht.symm
    rw [hz]; exact (chartAt ℂ x.1).right_inv hts
  exact contDiffAt_id.congr_of_eventuallyEq hF

private theorem contMDiff_into_side (b : Bool) (x₀ : W.val.curve.N)
    (hx₀ : D.isLeft (ConnectedComponents.mk x₀) = b) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun y : W.val.curve.N =>
        if h : D.isLeft (ConnectedComponents.mk y) = b then (⟨y, h⟩ : ↥(sideOpens D b))
        else ⟨x₀, hx₀⟩) x₀ := by
  let f : W.val.curve.N → ↥(sideOpens D b) :=
    fun y => if h : D.isLeft (ConnectedComponents.mk y) = b then ⟨y, h⟩ else ⟨x₀, hx₀⟩
  have hopen : (sideOpens D b : Set W.val.curve.N) ∈ 𝓝 x₀ := (sideOpens D b).isOpen.mem_nhds hx₀
  rw [contMDiffAt_iff]; refine ⟨?_, ?_⟩
  · have hcont : ContinuousAt (fun y : W.val.curve.N => (f y).1) x₀ :=
      continuous_id.continuousAt.congr (Filter.eventually_of_mem hopen fun y hy => by
        have hy' : D.isLeft (ConnectedComponents.mk y) = b := hy; show y = (f y).1; simp [f, hy'])
    exact (Topology.IsInducing.subtypeVal.continuousAt_iff).mpr hcont
  · rw [show Set.range (𝓘(ℂ, ℂ) : ℂ → ℂ) = Set.univ by simp [modelWithCornersSelf], contDiffWithinAt_univ]
    have hF : (fun t : ℂ => extChartAt 𝓘(ℂ, ℂ) (f x₀) (f ((extChartAt 𝓘(ℂ, ℂ) x₀).symm t)))
        =ᶠ[𝓝 (extChartAt 𝓘(ℂ, ℂ) x₀ x₀)] id := by
      have hsrc : (chartAt ℂ x₀).target ∈ 𝓝 (chartAt ℂ x₀ x₀) :=
        (chartAt ℂ x₀).open_target.mem_nhds ((chartAt ℂ x₀).map_source (mem_chart_source ℂ x₀))
      have hpre : (chartAt ℂ x₀).symm ⁻¹' (sideOpens D b : Set W.val.curve.N) ∈ 𝓝 (chartAt ℂ x₀ x₀) :=
        ((chartAt ℂ x₀).continuousOn_symm.continuousAt hsrc).preimage_mem_nhds
          (by simpa [(chartAt ℂ x₀).left_inv (mem_chart_source ℂ x₀)] using hopen)
      change _ =ᶠ[𝓝 (chartAt ℂ x₀ x₀)] id
      filter_upwards [hsrc, hpre] with t ht hmem
      have hmem' : D.isLeft (ConnectedComponents.mk ((chartAt ℂ x₀).symm t)) = b := hmem
      have hfx₀ : f x₀ = ⟨x₀, hx₀⟩ := by simp [f, hx₀]
      have hft : f ((chartAt ℂ x₀).symm t) = ⟨(chartAt ℂ x₀).symm t, hmem'⟩ := by simp [f, hmem']
      change chartAt ℂ (f x₀) (f ((chartAt ℂ x₀).symm t)) = t
      rw [hfx₀, hft]; exact (chartAt ℂ x₀).right_inv ht
    exact contDiffAt_id.congr_of_eventuallyEq hF

private theorem contMDiff_splitToFun :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun x : W.val.curve.N =>
        if h : D.isLeft (ConnectedComponents.mk x) = true then
          (Sum.inl ⟨x, h⟩ : ↥(sideOpens D true) ⊕ ↥(sideOpens D false))
        else Sum.inr ⟨x, Bool.eq_false_iff.mpr h⟩) := by
  intro x
  by_cases hx : D.isLeft (ConnectedComponents.mk x) = true
  · have hopen : (sideOpens D true : Set W.val.curve.N) ∈ 𝓝 x := (sideOpens D true).isOpen.mem_nhds hx
    have hinl : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (Sum.inl : ↥(sideOpens D true) → ↥(sideOpens D true) ⊕ ↥(sideOpens D false)) := contMDiff_inl_complex
    refine ((hinl _).comp x (contMDiff_into_side D true x hx)).congr_of_eventuallyEq
      (Filter.eventually_of_mem hopen fun y hy => by
        have hy' : D.isLeft (ConnectedComponents.mk y) = true := hy; simp only [Function.comp_apply, dif_pos hy'])
  · have hxF : D.isLeft (ConnectedComponents.mk x) = false := Bool.eq_false_iff.mpr hx
    have hopen : (sideOpens D false : Set W.val.curve.N) ∈ 𝓝 x := (sideOpens D false).isOpen.mem_nhds hxF
    have hinr : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (Sum.inr : ↥(sideOpens D false) → ↥(sideOpens D true) ⊕ ↥(sideOpens D false)) := contMDiff_inr_complex
    refine ((hinr _).comp x (contMDiff_into_side D false x hxF)).congr_of_eventuallyEq
      (Filter.eventually_of_mem hopen fun y hy => by
        have hy' : D.isLeft (ConnectedComponents.mk y) = false := hy
        have hnot : ¬ D.isLeft (ConnectedComponents.mk y) = true := by rw [hy']; exact Bool.false_ne_true
        simp only [Function.comp_apply, dif_neg hnot, dif_pos hy'])

private def splitDiffeo :
    W.val.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯
      ((clutchCurve (splitLeftCurve D) (splitRightCurve D)).curve.N) where
  toFun := fun x =>
    if h : D.isLeft (ConnectedComponents.mk x) = true then Sum.inl ⟨x, h⟩
    else Sum.inr ⟨x, Bool.eq_false_iff.mpr h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv := fun x => by by_cases h : D.isLeft (ConnectedComponents.mk x) = true <;> simp [h]
  right_inv := by
    rintro (⟨x, hx⟩ | ⟨x, hx⟩)
    · have hx' : D.isLeft (ConnectedComponents.mk x) = true := hx; simp [hx']
    · have hx' : D.isLeft (ConnectedComponents.mk x) = false := hx
      have : ¬ D.isLeft (ConnectedComponents.mk x) = true := by rw [hx']; exact Bool.false_ne_true
      simp [this]
  contMDiff_toFun := contMDiff_splitToFun D
  contMDiff_invFun := contMDiff_sum_elim_complex (contMDiff_sideVal D true) (contMDiff_sideVal D false)

private theorem splitDiffeo_ν_iff (x y : W.val.curve.N) :
    W.val.curve.ν x = W.val.curve.ν y ↔
      (clutchCurve (splitLeftCurve D) (splitRightCurve D)).curve.ν (splitDiffeo D x) =
        (clutchCurve (splitLeftCurve D) (splitRightCurve D)).curve.ν (splitDiffeo D y) := by
  change W.val.curve.ν x = W.val.curve.ν y ↔
    Quotient.mk (clutchSetoid (splitLeftCurve D) (splitRightCurve D)) (splitDiffeo D x) =
      Quotient.mk (clutchSetoid (splitLeftCurve D) (splitRightCurve D)) (splitDiffeo D y)
  rw [Quotient.eq]
  by_cases hx : D.isLeft (ConnectedComponents.mk x) = true <;>
    by_cases hy : D.isLeft (ConnectedComponents.mk y) = true
  · have hdx : splitDiffeo D x = Sum.inl ⟨x, hx⟩ := dif_pos hx
    have hdy : splitDiffeo D y = Sum.inl ⟨y, hy⟩ := dif_pos hy
    rw [hdx, hdy]; change W.val.curve.ν x = W.val.curve.ν y ↔
      (sideNodalCurve D true).ν ⟨x, hx⟩ = (sideNodalCurve D true).ν ⟨y, hy⟩
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  · have hyF : D.isLeft (ConnectedComponents.mk y) = false := Bool.eq_false_iff.mpr hy
    have hdx : splitDiffeo D x = Sum.inl ⟨x, hx⟩ := dif_pos hx
    have hdy : splitDiffeo D y = Sum.inr ⟨y, hyF⟩ := dif_neg hy
    rw [hdx, hdy]; change W.val.curve.ν x = W.val.curve.ν y ↔
      (sideNodalCurve D true).ν ⟨x, hx⟩ = splitLeftMark D ⟨1, by omega⟩ ∧
        (sideNodalCurve D false).ν ⟨y, hyF⟩ = splitRightMark D ⟨0, by omega⟩
    simp only [splitLeftMark, splitRightMark, sideNodalCurve, ↓reduceDIte, Subtype.mk.injEq]
    exact ⟨fun h => by obtain ⟨rfl, rfl⟩ := D.hcross x y hx hyF h; exact ⟨rfl, rfl⟩,
      fun ⟨h1, h2⟩ => by rw [h1, h2, D.hν_eq]⟩
  · have hxF : D.isLeft (ConnectedComponents.mk x) = false := Bool.eq_false_iff.mpr hx
    have hdx : splitDiffeo D x = Sum.inr ⟨x, hxF⟩ := dif_neg hx
    have hdy : splitDiffeo D y = Sum.inl ⟨y, hy⟩ := dif_pos hy
    rw [hdx, hdy]; change W.val.curve.ν x = W.val.curve.ν y ↔
      (sideNodalCurve D false).ν ⟨x, hxF⟩ = splitRightMark D ⟨0, by omega⟩ ∧
        (sideNodalCurve D true).ν ⟨y, hy⟩ = splitLeftMark D ⟨1, by omega⟩
    simp only [splitLeftMark, splitRightMark, sideNodalCurve, ↓reduceDIte, Subtype.mk.injEq]
    exact ⟨fun h => by obtain ⟨rfl, rfl⟩ := D.hcross y x hy hxF h.symm; exact ⟨rfl, rfl⟩,
      fun ⟨h1, h2⟩ => by rw [h1, h2, D.hν_eq]⟩
  · have hxF : D.isLeft (ConnectedComponents.mk x) = false := Bool.eq_false_iff.mpr hx
    have hyF : D.isLeft (ConnectedComponents.mk y) = false := Bool.eq_false_iff.mpr hy
    have hdx : splitDiffeo D x = Sum.inr ⟨x, hxF⟩ := dif_neg hx
    have hdy : splitDiffeo D y = Sum.inr ⟨y, hyF⟩ := dif_neg hy
    rw [hdx, hdy]; change W.val.curve.ν x = W.val.curve.ν y ↔
      (sideNodalCurve D false).ν ⟨x, hxF⟩ = (sideNodalCurve D false).ν ⟨y, hyF⟩
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

private def splitHom :
    W.val.curve.C ≃ (clutchCurve (splitLeftCurve D) (splitRightCurve D)).curve.C where
  toFun z := (clutchCurve (splitLeftCurve D) (splitRightCurve D)).curve.ν
    (splitDiffeo D (W.val.curve.ν_surjective z).choose)
  invFun w := W.val.curve.ν ((splitDiffeo D).symm
    ((clutchCurve (splitLeftCurve D) (splitRightCurve D)).curve.ν_surjective w).choose)
  left_inv z := by
    dsimp only; set a := (W.val.curve.ν_surjective z).choose
    have ha : W.val.curve.ν a = z := (W.val.curve.ν_surjective z).choose_spec
    set p := ((clutchCurve (splitLeftCurve D) (splitRightCurve D)).curve.ν_surjective
      ((clutchCurve (splitLeftCurve D) (splitRightCurve D)).curve.ν (splitDiffeo D a))).choose
    have hp : (clutchCurve (splitLeftCurve D) (splitRightCurve D)).curve.ν p =
        (clutchCurve (splitLeftCurve D) (splitRightCurve D)).curve.ν (splitDiffeo D a) :=
      ((clutchCurve (splitLeftCurve D) (splitRightCurve D)).curve.ν_surjective _).choose_spec
    exact ((splitDiffeo_ν_iff D ((splitDiffeo D).symm p) a).mpr (by simpa using hp)).trans ha
  right_inv w := by
    dsimp only; set p := ((clutchCurve (splitLeftCurve D) (splitRightCurve D)).curve.ν_surjective w).choose
    have hp : (clutchCurve (splitLeftCurve D) (splitRightCurve D)).curve.ν p = w :=
      ((clutchCurve (splitLeftCurve D) (splitRightCurve D)).curve.ν_surjective w).choose_spec
    set a := (W.val.curve.ν_surjective (W.val.curve.ν ((splitDiffeo D).symm p))).choose
    have ha : W.val.curve.ν a = W.val.curve.ν ((splitDiffeo D).symm p) :=
      (W.val.curve.ν_surjective _).choose_spec
    simpa [hp] using (splitDiffeo_ν_iff D a ((splitDiffeo D).symm p)).mp ha

private theorem splitHom_ν (x : W.val.curve.N) :
    splitHom D (W.val.curve.ν x) =
      (clutchCurve (splitLeftCurve D) (splitRightCurve D)).curve.ν (splitDiffeo D x) :=
  (splitDiffeo_ν_iff D _ x).mp (W.val.curve.ν_surjective _).choose_spec

/-- The canonical marked isomorphism `W ≅ clutchCurve (splitLeft D) (splitRight D)`. -/
def splitIso :
    MarkedCurve.Iso W.val (clutchCurve (splitLeft D).val (splitRight D).val) where
  lift := splitDiffeo D
  hom := splitHom D
  hom_ν := splitHom_ν D
  hom_mark := fun i => by
    unfold clutchCurve clutchMark splitLeft splitRight; dsimp only
    split_ifs with h0 h1 ha
    · obtain ⟨x, hx, hxν⟩ := D.hmarkL ⟨0, by omega⟩ (by simp)
      rw [show W.val.mark i = W.val.curve.ν x by rw [hxν]; congr 1; ext; exact h0]
      refine (splitHom_ν D x).trans ?_
      have hdx : splitDiffeo D x = Sum.inl ⟨x, hx⟩ := dif_pos hx; rw [hdx]
      refine (clutchInl_ν (splitLeftCurve D) (splitRightCurve D) ⟨x, hx⟩).symm.trans ?_
      congr 1; apply Subtype.ext; simp [splitLeftCurve, splitLeftMark, sideNodalCurve, hxν]
    · obtain ⟨y, hy, hyν⟩ := D.hmarkR ⟨1, by omega⟩ (by simp); simp only [if_pos rfl] at hyν
      rw [show W.val.mark i = W.val.curve.ν y by rw [hyν]; congr 1; ext; exact h1]
      refine (splitHom_ν D y).trans ?_
      have hny : ¬ D.isLeft (ConnectedComponents.mk y) = true := by rw [hy]; exact Bool.false_ne_true
      have hdy : splitDiffeo D y = Sum.inr ⟨y, hy⟩ := dif_neg hny; rw [hdy]
      refine (clutchInr_ν (splitLeftCurve D) (splitRightCurve D) ⟨y, hy⟩).symm.trans ?_
      congr 1; apply Subtype.ext
      simp only [splitRightCurve, splitRightMark, sideNodalCurve, Nat.one_ne_zero, ↓reduceDIte, ↓reduceIte, hyν]
    · obtain ⟨x, hx, hxν⟩ := D.hmarkL ⟨i.val, ha⟩ h1
      rw [show W.val.mark i = W.val.curve.ν x by exact hxν.symm]
      refine (splitHom_ν D x).trans ?_
      have hdx : splitDiffeo D x = Sum.inl ⟨x, hx⟩ := dif_pos hx; rw [hdx]
      refine (clutchInl_ν (splitLeftCurve D) (splitRightCurve D) ⟨x, hx⟩).symm.trans ?_
      congr 1; apply Subtype.ext; simp [splitLeftCurve, splitLeftMark, h1, sideNodalCurve, hxν]
    · obtain ⟨y, hy, hyν⟩ := D.hmarkR ⟨i.val - r_a, by omega⟩ (by simp; omega)
      simp only [if_neg (by simp; omega : i.val - r_a ≠ 1)] at hyν
      rw [show W.val.mark i = W.val.curve.ν y by rw [hyν]; congr 1; ext; simp; omega]
      refine (splitHom_ν D y).trans ?_
      have hny : ¬ D.isLeft (ConnectedComponents.mk y) = true := by rw [hy]; exact Bool.false_ne_true
      have hdy : splitDiffeo D y = Sum.inr ⟨y, hy⟩ := dif_neg hny; rw [hdy]
      refine (clutchInr_ν (splitLeftCurve D) (splitRightCurve D) ⟨y, hy⟩).symm.trans ?_
      congr 1; apply Subtype.ext
      simp only [splitRightCurve, splitRightMark, sideNodalCurve,
        dif_neg (by simp; omega : i.val - r_a ≠ 0), if_neg (by simp; omega : i.val - r_a ≠ 1), hyν]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveSplitIso
end
