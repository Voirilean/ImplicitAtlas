import Mathlib
import ImplicitAtlas.Specs.Full.SA.CylinderOrientation
import ImplicitAtlas.Specs.Full.SA.SectionEuler
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.EndHomeo

/-!
# Regularity equivalence under `endChartHomeoRaw` (decoupled from `AtlasSetup`)

Splits regularity preservation into three decoupled steps with minimal local contexts:
1. `reg_step1`: reindexes `famRegular S φ Iκ` onto `Finset.univ : Finset ↥Kι` via `Atlas.proved.2.2.1`.
2. `reg_step2`: compares cylinder regularity at `t₀ ∈ {0, 1}` with base regularity via `Atlas.proved.2.2.2`.
3. `reg_step3`: reindexes `famRegular s₀ _ Finset.univ` to `thickRegular s₀ (toThickening A₀.datum) Kι`.
-/

open TopologicalSpace Topology Bundle
open scoped Manifold ContDiff
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false

section RegSteps

variable {B : Type} [TopologicalSpace B] [T2Space B] [MetrizableSpace B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]

/-- Step 3 (pure base manifold, no cylinder): reindex `Finset.univ : Finset ↥Kι` to `Kι`. -/
private theorem reg_step3 {ι₀ : Type} [DecidableEq ι₀] {s₀ : VFC.Sec n r E}
    (A₀ : SectionDataAtlas s₀ ι₀) (Kι : Finset ι₀)
    (z : ↥(thickSpace s₀ (toThickening A₀.datum) Kι))
    (z' : ↥(famSpace s₀ (fun b : ↥Kι => A₀.datum b.val) Finset.univ))
    (hz1 : z'.val.1 = z.val.1)
    (hz2 : ∀ b : ↥(Finset.univ : Finset ↥Kι), z'.val.2 b = z.val.2 b.val) :
    z' ∈ famRegular s₀ (fun b : ↥Kι => A₀.datum b.val) Finset.univ ↔
      z ∈ thickRegular s₀ (toThickening A₀.datum) Kι := by
  rw [← famRegular_eq_thickRegular s₀ A₀.datum Kι,
    famRegular_eq_thickRegular, thickRegular_iff_surjective,
    famRegular_eq_thickRegular, thickRegular_iff_surjective]
  let eObs : Obs (famDim (fun b : ↥Kι => A₀.datum b.val)) Finset.univ ≃L[ℝ]
      Obs (famDim A₀.datum) Kι :=
    { toFun := fun v b => v ⟨b, Finset.mem_univ b⟩
      invFun := fun w b => w b.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_pi fun _ => continuous_apply _
      continuous_invFun := continuous_pi fun _ => continuous_apply _ }
  let eProd : (VFC.Rn n × Obs (famDim (fun b : ↥Kι => A₀.datum b.val)) Finset.univ) ≃L[ℝ]
      (VFC.Rn n × Obs (famDim A₀.datum) Kι) :=
    { toFun := fun p => (p.1, eObs p.2)
      invFun := fun p => (p.1, eObs.symm p.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_fst.prod_mk (eObs.continuous.comp continuous_snd)
      continuous_invFun := continuous_fst.prod_mk (eObs.symm.continuous.comp continuous_snd) }
  have heProd_z : eProd (extChartAt 𝓘(ℝ, VFC.Rn n) z'.val.1 z'.val.1, z'.val.2) =
      (extChartAt 𝓘(ℝ, VFC.Rn n) z.val.1 z.val.1, z.val.2) := by
    refine Prod.ext ?_ ?_
    · change extChartAt 𝓘(ℝ, VFC.Rn n) z'.val.1 z'.val.1 = extChartAt 𝓘(ℝ, VFC.Rn n) z.val.1 z.val.1
      rw [hz1]
    · funext b
      exact hz2 ⟨b, Finset.mem_univ b⟩
  have hloc : localEquation s₀ (fun b : ↥Kι => A₀.datum b.val) Finset.univ z'.val.1 =
      (localEquation s₀ A₀.datum Kι z.val.1) ∘ eProd := by
    funext u
    simp only [Function.comp_apply, localEquation, famEq]
    rw [hz1]
    congr 3
    congr 1
    exact Finset.sum_equiv (Equiv.subtypeUnivEquiv (fun _ : ↥Kι => Finset.mem_univ _))
      (fun _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩) (fun _ _ => rfl)
  have hlin : jointLinearization s₀ (fun b : ↥Kι => A₀.datum b.val) Finset.univ z'.val =
      (jointLinearization s₀ A₀.datum Kι z.val).comp eProd.toContinuousLinearMap := by
    unfold jointLinearization
    rw [hloc]
    have hr1 : Set.range (𝓘(ℝ, VFC.Rn n)) = Set.univ := Set.range_id
    rw [hr1, Set.univ_prod_univ, Set.univ_prod_univ, fderivWithin_univ, fderivWithin_univ, ← heProd_z]
    by_cases hd : DifferentiableAt ℝ (localEquation s₀ A₀.datum Kι z.val.1)
        (eProd (extChartAt 𝓘(ℝ, VFC.Rn n) z'.val.1 z'.val.1, z'.val.2))
    · exact (hd.hasFDerivAt.comp _ eProd.hasFDerivAt).fderiv
    · have hd' : ¬ DifferentiableAt ℝ (localEquation s₀ A₀.datum Kι z.val.1 ∘ ⇑eProd)
          (extChartAt 𝓘(ℝ, VFC.Rn n) z'.val.1 z'.val.1, z'.val.2) := by
        intro h
        apply hd
        have h2 := h.comp (eProd (extChartAt 𝓘(ℝ, VFC.Rn n) z'.val.1 z'.val.1, z'.val.2))
          eProd.symm.differentiableAt
        have hcomp : (localEquation s₀ A₀.datum Kι z.val.1 ∘ ⇑eProd) ∘ ⇑eProd.symm =
            localEquation s₀ A₀.datum Kι z.val.1 := by
          funext u; simp only [Function.comp_apply, eProd.apply_symm_apply]
        rw [hcomp] at h2
        exact h2
      rw [fderiv_zero_of_not_differentiableAt hd', fderiv_zero_of_not_differentiableAt hd,
        ContinuousLinearMap.zero_comp]
  rw [hlin]
  constructor
  · intro h w
    obtain ⟨u, hu⟩ := h w
    exact ⟨eProd u, hu⟩
  · intro h w
    obtain ⟨u, hu⟩ := h w
    exact ⟨eProd.symm u, by simp only [ContinuousLinearMap.comp_apply, eProd.apply_symm_apply]; exact hu⟩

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

/-- Step 2: cylinder regularity at `t₀ ∈ {0, 1}` equals base regularity (from `Atlas.proved`). -/
private theorem reg_step2 {J : Type} [DecidableEq J] [Fintype J]
    (s₀ : VFC.Sec n r E)
    (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    (t₀ : Set.Icc (0 : ℝ) 1) (ht₀ : t₀.val = 0 ∨ t₀.val = 1)
    (hs₀ : ∀ x : B, S (x, t₀) = s₀ x)
    (ψ : J → ThickeningDatum 𝓘(ℝ, VFC.Rn n) r E)
    (z' : ↥(famSpace s₀ ψ Finset.univ))
    (w' : ↥(famSpace S (fun b => cylinderDatum 𝓘(ℝ, VFC.Rn n) (ψ b)) Finset.univ))
    (hw' : w'.val = ((z'.val.1, t₀), z'.val.2)) :
    w' ∈ famRegular S (fun b => cylinderDatum 𝓘(ℝ, VFC.Rn n) (ψ b)) Finset.univ ↔
      z' ∈ famRegular s₀ ψ Finset.univ := by
  let hat := Atlas.proved B n r E S
  rcases ht₀ with h0 | h1
  · have ht0 : t₀ = ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext h0
    subst ht0
    have h := (hat.2.2.2.1 s₀ hs₀ J ψ Finset.univ z').symm
    have hweq : w' = ⟨((z'.val.1, ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩), z'.val.2), by
        refine ⟨z'.property.1, ?_⟩
        have hz0 := z'.property.2
        simp only [famEq] at hz0 ⊢
        rw [hs₀ z'.val.1]
        exact hz0⟩ := Subtype.ext hw'
    rw [hweq]
    exact h
  · have ht1 : t₀ = ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext h1
    subst ht1
    exact (hat.2.2.2.2.1 s₀ hs₀ J ψ Finset.univ z' w' hw').symm

/-- Step 1: reindex `famRegular S φ Iκ` onto `Finset.univ : Finset J` via `fK : J ↪ κ`. -/
private theorem reg_step1 {J κ : Type} [DecidableEq J] [Fintype J] [DecidableEq κ]
    (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    (φ : κ → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    (ψ : J → ThickeningDatum 𝓘(ℝ, VFC.Rn n) r E)
    (fK : J ↪ κ) (Iκ : Finset κ) (hfK_map : (Finset.univ : Finset J).map fK = Iκ)
    (hfK_phi : ∀ b : J, φ (fK b) = cylinderDatum 𝓘(ℝ, VFC.Rn n) (ψ b))
    (y₀ : ↥(famSpace S φ Iκ))
    (w' : ↥(famSpace S (fun b => cylinderDatum 𝓘(ℝ, VFC.Rn n) (ψ b)) Finset.univ))
    (hy1 : w'.val.1 = y₀.val.1)
    (hy2 : ∀ (b : ↥(Finset.univ : Finset J)) (a' : ↥Iκ), fK b.val = a'.val →
      HEq (w'.val.2 b) (y₀.val.2 a')) :
    y₀ ∈ famRegular S φ Iκ ↔
      w' ∈ famRegular S (fun b => cylinderDatum 𝓘(ℝ, VFC.Rn n) (ψ b)) Finset.univ := by
  let hat := Atlas.proved B n r E S
  let u₀ : ↥(famSpace S (fun b => φ (fK b)) Finset.univ) :=
    ⟨(w'.val.1, fun b => cast (congrArg VFC.Rn (congrArg ThickeningDatum.dim (hfK_phi b.val)).symm) (w'.val.2 b)), by
      refine ⟨fun b _ => ?_, ?_⟩
      · dsimp only; rw [hfK_phi b]; exact w'.property.1 b (Finset.mem_univ b)
      · have h0 := w'.property.2
        simp only [famEq] at h0 ⊢
        rw [← h0]
        congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        have h := hfK_phi b.val
        have aux : ∀ (d₁ : ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
              (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
            (d₂ : ThickeningDatum 𝓘(ℝ, VFC.Rn n) r E)
            (hd : d₁ = cylinderDatum 𝓘(ℝ, VFC.Rn n) d₂)
            (u : VFC.Rn d₂.dim),
            d₁.L w'.val.1 (cast (congrArg VFC.Rn (congrArg ThickeningDatum.dim hd).symm) u) = d₂.L w'.val.1.1 u := by
          rintro _ d₂ rfl u; rfl
        exact aux _ _ h _⟩
  have hre_cyl := hat.2.2.1 J κ fK φ Finset.univ u₀
  have hcomp : ∀ (L : Finset κ) (hL : L = Iκ)
      (u₁ : ↥(famSpace S φ L)) (u₂ : ↥(famSpace S φ Iκ)),
      HEq u₁ u₂ → (u₁ ∈ famRegular S φ L ↔ u₂ ∈ famRegular S φ Iκ) := by
    rintro L rfl u₁ u₂ hu; obtain rfl := eq_of_heq hu; exact Iff.rfl
  have heq_y : HEq (reindexSpace fK Finset.univ S φ u₀) y₀ := by
    have aux : ∀ (L : Finset κ) (hL : L = Iκ)
        (u₁ : ↥(famSpace S φ L)) (u₂ : ↥(famSpace S φ Iκ)),
        u₁.val.1 = u₂.val.1 →
        (∀ (a : ↥L) (a' : ↥Iκ), a.val = a'.val → HEq (u₁.val.2 a) (u₂.val.2 a')) →
        HEq u₁ u₂ := by
      rintro L rfl u₁ u₂ h1 h2
      apply heq_of_eq
      apply Subtype.ext
      refine Prod.ext h1 ?_
      funext a
      exact eq_of_heq (h2 a a rfl)
    refine aux _ hfK_map _ _ hy1 fun a a' ha => ?_
    obtain ⟨b, rfl⟩ := (reindexEquiv fK Finset.univ).surjective a
    have hc := reindexSpace_coord fK Finset.univ S φ u₀ b
    rw [hc]
    exact (cast_heq _ _).trans (hy2 b a' ha)
  rw [← hcomp _ hfK_map _ _ heq_y, ← hre_cyl]
  have hphi_eq : (fun b : J => φ (fK b)) = fun b : J => cylinderDatum 𝓘(ℝ, VFC.Rn n) (ψ b) :=
    funext hfK_phi
  have haux2 : ∀ (φ₁ φ₂ : J → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
        (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))) (h : φ₁ = φ₂)
      (u₁ : ↥(famSpace S φ₁ Finset.univ)) (u₂ : ↥(famSpace S φ₂ Finset.univ)),
      u₁.val.1 = u₂.val.1 → (∀ b, HEq (u₁.val.2 b) (u₂.val.2 b)) →
      (u₁ ∈ famRegular S φ₁ Finset.univ ↔ u₂ ∈ famRegular S φ₂ Finset.univ) := by
    rintro φ₁ _ rfl u₁ u₂ h1 h2
    have : u₁ = u₂ := Subtype.ext (Prod.ext h1 (funext fun b => eq_of_heq (h2 b)))
    rw [this]
  exact haux2 _ _ hphi_eq u₀ w' rfl fun b => cast_heq _ _

/-- `endChartHomeoRaw` preserves regularity in both directions (from `Atlas.proved`). -/
theorem endChartHomeoRaw_reg_iff {ι₀ κ : Type} [DecidableEq ι₀] [DecidableEq κ]
    {s₀ : VFC.Sec n r E}
    (A₀ : SectionDataAtlas s₀ ι₀) (S₀ : Finset ι₀)
    (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    (φ : κ → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    (t₀ : Set.Icc (0 : ℝ) 1) (ht₀ : t₀.val = 0 ∨ t₀.val = 1)
    (hs₀ : ∀ x : B, S (x, t₀) = s₀ x)
    (emb : ↥(↑S₀ : Set ι₀) ↪ κ)
    (hemb : ∀ a : ↥(↑S₀ : Set ι₀), φ (emb a) = cylinderDatum 𝓘(ℝ, VFC.Rn n) (A₀.datum a.val))
    {I : Finset ↥(↑(endSubFinset S₀ emb) : Set κ)}
    {K : Finset ↥(↑S₀ : Set ι₀)} (hIK : ∀ a, a ∈ I ↔ endIdxEquiv S₀ emb a ∈ K)
    (y : EndChartSpace S φ t₀ (GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I)) :
    y.val.val ∈ famRegular S φ (GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I) ↔
      endChartHomeoRaw A₀ S₀ S φ t₀ ht₀ hs₀ emb hemb hIK y ∈
        thickRegular s₀ (toThickening A₀.datum) (GA.upSet (↑S₀ : Set ι₀) K) := by
  let Iκ := GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I
  let Kι := GA.upSet (↑S₀ : Set ι₀) K
  let fK : ↥Kι ↪ κ :=
    ⟨fun b => emb ⟨b.val, (GA.mem_upSet.mp b.property).1⟩,
      fun b₁ b₂ h => Subtype.ext (congrArg (fun a : ↥(↑S₀ : Set ι₀) => a.val) (emb.injective h))⟩
  have hfK_map : (Finset.univ : Finset ↥Kι).map fK = Iκ := by
    ext a
    simp only [Finset.mem_map, Finset.mem_univ, true_and, fK, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨b, rfl⟩
      exact ((upEquiv S₀ emb hIK).symm b).property
    · intro ha
      exact ⟨upEquiv S₀ emb hIK ⟨a, ha⟩,
        endIdxEquiv_val S₀ emb ⟨a, (GA.mem_upSet.mp ha).1⟩⟩
  have hfK_phi : ∀ b : ↥Kι, φ (fK b) = cylinderDatum 𝓘(ℝ, VFC.Rn n) (A₀.datum b.val) :=
    fun b => hemb ⟨b.val, (GA.mem_upSet.mp b.property).1⟩
  let z := endChartHomeoRaw A₀ S₀ S φ t₀ ht₀ hs₀ emb hemb hIK y
  let z' : ↥(famSpace s₀ (fun b : ↥Kι => A₀.datum b.val) Finset.univ) :=
    ⟨(z.val.1, fun b => z.val.2 b.val), by
      refine ⟨fun b _ => z.property.1 b.val b.property, ?_⟩
      have h0 := z.property.2
      simp only [famEq, thickEq] at h0 ⊢
      rw [← h0]
      congr 1
      exact Finset.sum_equiv (Equiv.subtypeUnivEquiv (fun _ : ↥Kι => Finset.mem_univ _))
        (fun _ => by simp) (fun _ _ => rfl)⟩
  let w' : ↥(famSpace S (fun b : ↥Kι => cylinderDatum 𝓘(ℝ, VFC.Rn n) (A₀.datum b.val)) Finset.univ) :=
    ⟨((z.val.1, t₀), fun b => z.val.2 b.val), by
      refine ⟨fun b _ => z.property.1 b.val b.property, ?_⟩
      have h0 := z'.property.2
      simp only [famEq] at h0 ⊢
      rw [hs₀ z.val.1]
      exact h0⟩
  have h1 := reg_step1 S φ (fun b : ↥Kι => A₀.datum b.val) fK Iκ hfK_map hfK_phi
    y.val.val w' (Prod.ext rfl y.property.symm)
    (fun b a' ha => by
      have ha' : upEquiv S₀ emb hIK a' = b.val := by
        apply Subtype.ext
        have h2 : emb ⟨b.val.val, (GA.mem_upSet.mp b.val.property).1⟩ =
            emb (endIdxEquiv S₀ emb ⟨a'.val, (GA.mem_upSet.mp a'.property).1⟩) :=
          ha.trans (endIdxEquiv_val S₀ emb ⟨a'.val, (GA.mem_upSet.mp a'.property).1⟩).symm
        exact (congrArg Subtype.val (emb.injective h2)).symm
      have hz2 : HEq (z.val.2 b.val)
          (obsUpEquiv A₀ S₀ φ emb hemb hIK y.val.val.val.2 (upEquiv S₀ emb hIK a')) := by
        rw [ha']
        exact HEq.rfl
      change HEq (z.val.2 b.val) _
      refine hz2.trans ?_
      rw [obsUpEquiv_apply A₀ S₀ φ emb hemb hIK, endObsCastEquiv_apply]
      exact cast_heq _ _)
  have h2 := reg_step2 s₀ S t₀ ht₀ hs₀ (fun b : ↥Kι => A₀.datum b.val) z' w' rfl
  have h3 := reg_step3 A₀ Kι z z' rfl (fun _ => rfl)
  exact h1.trans (h2.trans h3)

end RegSteps

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

end
