import Mathlib
import ImplicitAtlas.Specs.Full.SA.CylinderOrientation
import ImplicitAtlas.Specs.Full.SA.SectionEuler
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.AtlasSetup

/-!
# Raw end chart homeomorphism (decoupled from `AtlasSetup` and `boundaryAtlas`)

Constructs `endChartHomeoRaw : EndChartSpace S φ t₀ Iκ ≃ₜ ↥(thickSpace s₀ (toThickening A₀.datum) Kι)`
without touching `boundaryAtlas`, `GA.boundaryAtlas`, `hv`, or `hb`.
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

section EndHomeoRaw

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

variable {ι₀ κ : Type} [DecidableEq ι₀] [DecidableEq κ]
  {s₀ : VFC.Sec n r E}
  (A₀ : SectionDataAtlas s₀ ι₀) (S₀ : Finset ι₀)
  (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  (φ : κ → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  (t₀ : Set.Icc (0 : ℝ) 1) (ht₀ : t₀.val = 0 ∨ t₀.val = 1)
  (hs₀ : ∀ x : B, S (x, t₀) = s₀ x)
  (emb : ↥(↑S₀ : Set ι₀) ↪ κ)
  (hemb : ∀ a : ↥(↑S₀ : Set ι₀), φ (emb a) = cylinderDatum 𝓘(ℝ, VFC.Rn n) (A₀.datum a.val))

/-- The raw `t = t₀` boundary slice of `famSpace S φ Iκ`, definitionally equal to
`(endCharts S φ hv hb t₀).space Iκ`. -/
abbrev EndChartSpace (Iκ : Finset κ) : Type :=
  {y : {z : ↥(famSpace S φ Iκ) //
      z.val.1 ∈ baseBoundary (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (B × Set.Icc (0 : ℝ) 1)} //
    y.val.val.1.2 = t₀}

/-- The image of `S₀` inside `κ`. -/
abbrev endSubFinset : Finset κ := Finset.univ.map emb

/-- Bijection between `↥(↑(endSubFinset S₀ emb))` and `↥(↑S₀)`. -/
def endIdxEquiv : ↥(↑(endSubFinset S₀ emb) : Set κ) ≃ ↥(↑S₀ : Set ι₀) :=
  (Equiv.ofBijective
    (fun a : ↥(↑S₀ : Set ι₀) =>
      (⟨emb a, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩)⟩ :
        ↥(↑(endSubFinset S₀ emb) : Set κ)))
    ⟨fun _ _ h => emb.injective (congrArg Subtype.val h),
      fun b => by
        obtain ⟨a, _, ha⟩ := Finset.mem_map.mp (Finset.mem_coe.mp b.property)
        exact ⟨a, Subtype.ext ha⟩⟩).symm

theorem endIdxEquiv_symm_val (a : ↥(↑S₀ : Set ι₀)) :
    ((endIdxEquiv S₀ emb).symm a).val = emb a := rfl

theorem endIdxEquiv_val (b : ↥(↑(endSubFinset S₀ emb) : Set κ)) :
    emb (endIdxEquiv S₀ emb b) = b.val := by
  have h := (endIdxEquiv S₀ emb).symm_apply_apply b
  exact congrArg Subtype.val h

include hemb in
theorem famDim_emb (a : ↥(↑S₀ : Set ι₀)) :
    famDim φ (emb a) = (A₀.datum a.val).dim := by
  unfold famDim
  rw [hemb a]
  rfl

include hemb in
theorem famDim_endIdx (b : ↥(↑(endSubFinset S₀ emb) : Set κ)) :
    famDim φ b.val = (A₀.datum (endIdxEquiv S₀ emb b).val).dim := by
  rw [← endIdxEquiv_val S₀ emb b]
  exact famDim_emb A₀ S₀ φ emb hemb (endIdxEquiv S₀ emb b)

/-- Continuous linear equivalence cast along an equality `m₁ = m₂`. -/
def endObsCastEquiv {m₁ m₂ : ℕ} (h : m₁ = m₂) : VFC.Rn m₁ ≃L[ℝ] VFC.Rn m₂ := by
  subst h
  exact ContinuousLinearEquiv.refl ℝ _

theorem endObsCastEquiv_apply {m₁ m₂ : ℕ} (h : m₁ = m₂) (v : VFC.Rn m₁) :
    endObsCastEquiv h v = cast (congrArg VFC.Rn h) v := by
  subst h; rfl

theorem endObsCastEquiv_symm_apply {m₁ m₂ : ℕ} (h : m₁ = m₂) (v : VFC.Rn m₂) :
    (endObsCastEquiv h).symm v = cast (congrArg VFC.Rn h.symm) v := by
  subst h; rfl

theorem endObsCastEquiv_symm_comp_heq {m₁ m₂ m₃ : ℕ} (h1 : m₁ = m₂) (h2 : m₃ = m₂) (v : VFC.Rn m₁) :
    HEq ((endObsCastEquiv h2).symm (endObsCastEquiv h1 v)) v := by
  subst h1; subst h2; exact HEq.rfl

theorem endObsCastEquiv_comp_symm_heq {m₁ m₂ m₃ : ℕ} (h1 : m₁ = m₂) (h2 : m₁ = m₃) (v : VFC.Rn m₂) :
    HEq (endObsCastEquiv h2 ((endObsCastEquiv h1).symm v)) v := by
  subst h1; subst h2; exact HEq.rfl

/-- Bijection between `GA.upSet (↑(endSubFinset S₀ emb)) I` and `GA.upSet (↑S₀) K`. -/
def upEquiv {I : Finset ↥(↑(endSubFinset S₀ emb) : Set κ)} {K : Finset ↥(↑S₀ : Set ι₀)}
    (hIK : ∀ a, a ∈ I ↔ endIdxEquiv S₀ emb a ∈ K) :
    ↥(GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I) ≃ ↥(GA.upSet (↑S₀ : Set ι₀) K) where
  toFun a :=
    ⟨(endIdxEquiv S₀ emb ⟨a.val, (GA.mem_upSet.mp a.property).1⟩).val,
      GA.mem_upSet.mpr ⟨(endIdxEquiv S₀ emb ⟨a.val, (GA.mem_upSet.mp a.property).1⟩).property,
        (hIK _).mp (GA.mem_upSet.mp a.property).2⟩⟩
  invFun b :=
    ⟨emb ⟨b.val, (GA.mem_upSet.mp b.property).1⟩,
      GA.mem_upSet.mpr
        ⟨Finset.mem_coe.mpr (Finset.mem_map.mpr
            ⟨⟨b.val, (GA.mem_upSet.mp b.property).1⟩, Finset.mem_univ _, rfl⟩),
          (hIK ((endIdxEquiv S₀ emb).symm ⟨b.val, (GA.mem_upSet.mp b.property).1⟩)).mpr
            (by rw [Equiv.apply_symm_apply]; exact (GA.mem_upSet.mp b.property).2)⟩⟩
  left_inv a := Subtype.ext (endIdxEquiv_val S₀ emb ⟨a.val, (GA.mem_upSet.mp a.property).1⟩)
  right_inv b := by
    apply Subtype.ext
    change (endIdxEquiv S₀ emb ((endIdxEquiv S₀ emb).symm ⟨b.val, (GA.mem_upSet.mp b.property).1⟩)).val = b.val
    rw [Equiv.apply_symm_apply]

include hemb in
theorem upEquiv_dim {I : Finset ↥(↑(endSubFinset S₀ emb) : Set κ)} {K : Finset ↥(↑S₀ : Set ι₀)}
    (hIK : ∀ a, a ∈ I ↔ endIdxEquiv S₀ emb a ∈ K)
    (a : ↥(GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I)) :
    famDim φ a.val = (A₀.datum (upEquiv S₀ emb hIK a).val).dim :=
  famDim_endIdx A₀ S₀ φ emb hemb ⟨a.val, (GA.mem_upSet.mp a.property).1⟩

include hemb in
theorem upEquiv_datum {I : Finset ↥(↑(endSubFinset S₀ emb) : Set κ)} {K : Finset ↥(↑S₀ : Set ι₀)}
    (hIK : ∀ a, a ∈ I ↔ endIdxEquiv S₀ emb a ∈ K)
    (a : ↥(GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I)) :
    φ a.val = cylinderDatum 𝓘(ℝ, VFC.Rn n) (A₀.datum (upEquiv S₀ emb hIK a).val) := by
  have h1 := endIdxEquiv_val S₀ emb ⟨a.val, (GA.mem_upSet.mp a.property).1⟩
  have h2 := hemb (endIdxEquiv S₀ emb ⟨a.val, (GA.mem_upSet.mp a.property).1⟩)
  rw [h1] at h2
  exact h2

/-- Obstruction space equivalence `Obs (famDim φ) I_κ ≃L Obs (famDim A₀.datum) K_ι₀`. -/
def obsUpEquiv {I : Finset ↥(↑(endSubFinset S₀ emb) : Set κ)} {K : Finset ↥(↑S₀ : Set ι₀)}
    (hIK : ∀ a, a ∈ I ↔ endIdxEquiv S₀ emb a ∈ K) :
    Obs (famDim φ) (GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I) ≃L[ℝ]
      Obs (fun b => (A₀.datum b).dim) (GA.upSet (↑S₀ : Set ι₀) K) :=
  { toFun := fun v b =>
      endObsCastEquiv
        ((upEquiv_dim A₀ S₀ φ emb hemb hIK ((upEquiv S₀ emb hIK).symm b)).trans
          (congrArg (fun x : ↥(GA.upSet (↑S₀ : Set ι₀) K) => (A₀.datum x.val).dim)
            ((upEquiv S₀ emb hIK).apply_symm_apply b)))
        (v ((upEquiv S₀ emb hIK).symm b))
    invFun := fun w a =>
      (endObsCastEquiv (upEquiv_dim A₀ S₀ φ emb hemb hIK a)).symm (w (upEquiv S₀ emb hIK a))
    map_add' := fun v₁ v₂ => by
      funext b
      exact (endObsCastEquiv _).map_add _ _
    map_smul' := fun c v => by
      funext b
      exact (endObsCastEquiv _).map_smul c _
    left_inv := fun v => by
      funext a
      have heq : (upEquiv S₀ emb hIK).symm (upEquiv S₀ emb hIK a) = a :=
        (upEquiv S₀ emb hIK).symm_apply_apply a
      have aux : ∀ (a₁ a₂ : ↥(GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I)) (h : a₁ = a₂)
          (hd : famDim φ a₁.val = (A₀.datum (upEquiv S₀ emb hIK a₂).val).dim),
          (endObsCastEquiv (upEquiv_dim A₀ S₀ φ emb hemb hIK a₂)).symm
            (endObsCastEquiv hd (v a₁)) = v a₂ := by
        rintro a₁ _ rfl hd
        exact (endObsCastEquiv (upEquiv_dim A₀ S₀ φ emb hemb hIK a₁)).symm_apply_apply (v a₁)
      exact aux _ a heq _
    right_inv := fun w => by
      funext b
      have heq : upEquiv S₀ emb hIK ((upEquiv S₀ emb hIK).symm b) = b :=
        (upEquiv S₀ emb hIK).apply_symm_apply b
      have aux : ∀ (b₁ b₂ : ↥(GA.upSet (↑S₀ : Set ι₀) K)) (h : b₁ = b₂)
          (m : ℕ) (hd₁ : m = (A₀.datum b₁.val).dim) (hd₂ : m = (A₀.datum b₂.val).dim),
          endObsCastEquiv hd₂ ((endObsCastEquiv hd₁).symm (w b₁)) = w b₂ := by
        rintro b₁ _ rfl m hd₁ _
        exact (endObsCastEquiv hd₁).apply_symm_apply (w b₁)
      exact aux _ b heq _ _ _
    continuous_toFun := continuous_pi fun b =>
      (endObsCastEquiv _).continuous.comp (continuous_apply _)
    continuous_invFun := continuous_pi fun a =>
      (endObsCastEquiv _).symm.continuous.comp (continuous_apply _) }

theorem obsUpEquiv_apply {I : Finset ↥(↑(endSubFinset S₀ emb) : Set κ)} {K : Finset ↥(↑S₀ : Set ι₀)}
    (hIK : ∀ a, a ∈ I ↔ endIdxEquiv S₀ emb a ∈ K)
    (v : Obs (famDim φ) (GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I))
    (a : ↥(GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I)) :
    obsUpEquiv A₀ S₀ φ emb hemb hIK v (upEquiv S₀ emb hIK a) =
      endObsCastEquiv (upEquiv_dim A₀ S₀ φ emb hemb hIK a) (v a) := by
  have h := congrFun ((obsUpEquiv A₀ S₀ φ emb hemb hIK).symm_apply_apply v) a
  have h' : (endObsCastEquiv (upEquiv_dim A₀ S₀ φ emb hemb hIK a)).symm
      (obsUpEquiv A₀ S₀ φ emb hemb hIK v (upEquiv S₀ emb hIK a)) = v a := h
  exact (endObsCastEquiv _).symm.injective
    (h'.trans ((endObsCastEquiv _).symm_apply_apply (v a)).symm)

theorem obsUpEquiv_symm_apply {I : Finset ↥(↑(endSubFinset S₀ emb) : Set κ)}
    {K : Finset ↥(↑S₀ : Set ι₀)} (hIK : ∀ a, a ∈ I ↔ endIdxEquiv S₀ emb a ∈ K)
    (w : Obs (fun b => (A₀.datum b).dim) (GA.upSet (↑S₀ : Set ι₀) K))
    (a : ↥(GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I)) :
    (obsUpEquiv A₀ S₀ φ emb hemb hIK).symm w a =
      (endObsCastEquiv (upEquiv_dim A₀ S₀ φ emb hemb hIK a)).symm (w (upEquiv S₀ emb hIK a)) := rfl

include hs₀ in
theorem famEq_eq_thickEq {I : Finset ↥(↑(endSubFinset S₀ emb) : Set κ)}
    {K : Finset ↥(↑S₀ : Set ι₀)} (hIK : ∀ a, a ∈ I ↔ endIdxEquiv S₀ emb a ∈ K)
    (x : B) (v : Obs (famDim φ) (GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I)) :
    famEq S φ (GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I) (x, t₀) v =
      thickEq s₀ (toThickening A₀.datum) (GA.upSet (↑S₀ : Set ι₀) K) x
        (obsUpEquiv A₀ S₀ φ emb hemb hIK v) := by
  unfold famEq thickEq
  rw [hs₀ x]
  congr 1
  refine Finset.sum_equiv (upEquiv S₀ emb hIK) (fun _ => by simp) (fun a _ => ?_)
  have hd := upEquiv_datum A₀ S₀ φ emb hemb hIK a
  rw [obsUpEquiv_apply A₀ S₀ φ emb hemb hIK v a]
  have haux : ∀ (d₁ : ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
        (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
      (d₂ : ThickeningDatum 𝓘(ℝ, VFC.Rn n) r E)
      (h : d₁ = cylinderDatum 𝓘(ℝ, VFC.Rn n) d₂)
      (u : VFC.Rn d₁.dim) (hdim : d₁.dim = d₂.dim),
      d₁.L (x, t₀) u = d₂.L x (endObsCastEquiv hdim u) := by
    rintro _ d₂ rfl u _
    rfl
  exact haux (φ a.val) (A₀.datum (upEquiv S₀ emb hIK a).val) hd (v a) _

include S in
private theorem mem_baseBoundary_end (x : B) (ht : t₀.val = 0 ∨ t₀.val = 1) :
    (x, t₀) ∈ baseBoundary (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (B × Set.Icc (0 : ℝ) 1) := by
  have hbd := (Atlas.proved B n r E S).2.2.2.2.2
  rw [hbd]
  exact ht

/-- Raw homeomorphism between `EndChartSpace S φ t₀ Iκ` and `↥(thickSpace s₀ (toThickening A₀.datum) Kι)`. -/
def endChartHomeoRaw {I : Finset ↥(↑(endSubFinset S₀ emb) : Set κ)} {K : Finset ↥(↑S₀ : Set ι₀)}
    (hIK : ∀ a, a ∈ I ↔ endIdxEquiv S₀ emb a ∈ K) :
    EndChartSpace S φ t₀ (GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I) ≃ₜ
      ↥(thickSpace s₀ (toThickening A₀.datum) (GA.upSet (↑S₀ : Set ι₀) K)) where
  toFun y :=
    let y0 : ↥(famSpace S φ (GA.upSet (↑(endSubFinset S₀ emb) : Set κ) I)) := y.val.val
    ⟨(y0.val.1.1, obsUpEquiv A₀ S₀ φ emb hemb hIK y0.val.2), by
      refine ⟨fun b hbK => ?_, ?_⟩
      · have h1 := y0.property.1 ((upEquiv S₀ emb hIK).symm ⟨b, hbK⟩).val
          ((upEquiv S₀ emb hIK).symm ⟨b, hbK⟩).property
        have hd := upEquiv_datum A₀ S₀ φ emb hemb hIK ((upEquiv S₀ emb hIK).symm ⟨b, hbK⟩)
        have hb' : (upEquiv S₀ emb hIK ((upEquiv S₀ emb hIK).symm ⟨b, hbK⟩)).val = b :=
          congrArg Subtype.val ((upEquiv S₀ emb hIK).apply_symm_apply ⟨b, hbK⟩)
        rw [hb'] at hd
        rw [hd] at h1
        exact h1
      · have h2 := y0.property.2
        have hq : y0.val.1 = (y0.val.1.1, t₀) := Prod.ext rfl y.property
        rw [hq, famEq_eq_thickEq A₀ S₀ S φ t₀ hs₀ emb hemb hIK] at h2
        exact h2⟩
  invFun z :=
    ⟨⟨⟨((z.val.1, t₀), (obsUpEquiv A₀ S₀ φ emb hemb hIK).symm z.val.2), by
        refine ⟨fun a haI => ?_, ?_⟩
        · have h1 := z.property.1 (upEquiv S₀ emb hIK ⟨a, haI⟩).val
            (upEquiv S₀ emb hIK ⟨a, haI⟩).property
          have hd := upEquiv_datum A₀ S₀ φ emb hemb hIK ⟨a, haI⟩
          rw [hd]
          exact h1
        · rw [famEq_eq_thickEq A₀ S₀ S φ t₀ hs₀ emb hemb hIK,
            (obsUpEquiv A₀ S₀ φ emb hemb hIK).apply_symm_apply]
          exact z.property.2⟩,
      mem_baseBoundary_end S t₀ z.val.1 ht₀⟩,
      rfl⟩
  left_inv y := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    refine Prod.ext (Prod.ext rfl y.property.symm) ?_
    exact (obsUpEquiv A₀ S₀ φ emb hemb hIK).symm_apply_apply _
  right_inv z := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    exact (obsUpEquiv A₀ S₀ φ emb hemb hIK).apply_symm_apply _
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_fst.comp (continuous_fst.comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)))).prod_mk
      ((obsUpEquiv A₀ S₀ φ emb hemb hIK).continuous.comp (continuous_snd.comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))))
  continuous_invFun := by
    apply Continuous.subtype_mk; apply Continuous.subtype_mk; apply Continuous.subtype_mk
    exact ((continuous_fst.comp continuous_subtype_val).prod_mk continuous_const).prod_mk
      ((obsUpEquiv A₀ S₀ φ emb hemb hIK).symm.continuous.comp
        (continuous_snd.comp continuous_subtype_val))

end EndHomeoRaw

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

end
