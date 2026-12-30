import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Injectivity
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.Basic
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereGenus.Basic

/-!
# Projective cross-ratios and nodal edge relations on `RiemannSphere`

Elementary holomorphic toolbox on `RiemannSphere = OnePoint ℂ`:
* homogeneous projection `proj : ℂ → ℂ → RiemannSphere`, its `ContMDiffAt` / `ContinuousAt`
  regularity, and local holomorphic lifts `exists_hol_homLift`;
* the projective cross-ratio `sphereCR a b c z` normalized to send `(a, b, c) ↦ (0, 1, ∞)`,
  with exact Möbius invariance, holomorphic/continuous dependence, and `S₄` permutation laws;
* the homogeneous nodal edge relation `EdgeRel a t zu zv` (`(zu - a) / zv = t`),
  closedness in `ℂ × ℂ × RiemannSphere × RiemannSphere`, and affine-map characterizations.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.UniversalProjection
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMGenus0

/-! ### Homogeneous coordinates on `RiemannSphere` -/

/-- Projective line quotient `(u, v) ↦ [u : v] ∈ ℂℙ¹ = OnePoint ℂ`, sending `v = 0` to `∞`. -/
def proj (u v : ℂ) : RiemannSphere :=
  if v = 0 then OnePoint.infty else OnePoint.some (u / v)

/-- Canonical homogeneous representative of a point of `RiemannSphere`. -/
def homRep (z : RiemannSphere) : ℂ × ℂ :=
  OnePoint.rec (C := fun _ => ℂ × ℂ) (1, 0) (fun w => (w, 1)) z

/-- Standard `2 × 2` determinant on `ℂ × ℂ`. -/
def det2 (a b : ℂ × ℂ) : ℂ := a.1 * b.2 - a.2 * b.1

@[simp] theorem homRep_infty : homRep OnePoint.infty = (1, 0) := rfl
@[simp] theorem homRep_coe (w : ℂ) : homRep (OnePoint.some w) = (w, 1) := rfl

theorem homRep_ne_zero (z : RiemannSphere) : (homRep z).1 ≠ 0 ∨ (homRep z).2 ≠ 0 := by
  induction z using OnePoint.rec with
  | infty => exact Or.inl one_ne_zero
  | coe w => exact Or.inr one_ne_zero

theorem proj_homRep (z : RiemannSphere) : proj (homRep z).1 (homRep z).2 = z := by
  induction z using OnePoint.rec with
  | infty => simp [proj]
  | coe w => simp [proj]

theorem proj_zero_right (u : ℂ) : proj u 0 = OnePoint.infty := if_pos rfl

theorem proj_ne_zero_right {u v : ℂ} (hv : v ≠ 0) : proj u v = OnePoint.some (u / v) :=
  if_neg hv

theorem proj_smul {c u v : ℂ} (hc : c ≠ 0) : proj (c * u) (c * v) = proj u v := by
  by_cases hv : v = 0
  · subst hv; simp [proj]
  · rw [proj_ne_zero_right (mul_ne_zero hc hv), proj_ne_zero_right hv, mul_div_mul_left _ _ hc]

theorem proj_eq_iff {u₁ v₁ u₂ v₂ : ℂ} (h₁ : u₁ ≠ 0 ∨ v₁ ≠ 0) (h₂ : u₂ ≠ 0 ∨ v₂ ≠ 0) :
    proj u₁ v₁ = proj u₂ v₂ ↔ u₁ * v₂ - v₁ * u₂ = 0 := by
  by_cases hv₁ : v₁ = 0 <;> by_cases hv₂ : v₂ = 0
  · subst hv₁ hv₂; simp [proj]
  · subst hv₁
    have hu₁ : u₁ ≠ 0 := h₁.resolve_right (not_not.mpr rfl)
    rw [proj_zero_right, proj_ne_zero_right hv₂]
    constructor
    · intro h; exact absurd h.symm (OnePoint.coe_ne_infty _)
    · intro h
      have : u₁ * v₂ = 0 := by simpa using h
      exact absurd this (mul_ne_zero hu₁ hv₂)
  · subst hv₂
    have hu₂ : u₂ ≠ 0 := h₂.resolve_right (not_not.mpr rfl)
    rw [proj_ne_zero_right hv₁, proj_zero_right]
    constructor
    · intro h; exact absurd h (OnePoint.coe_ne_infty _)
    · intro h
      have : v₁ * u₂ = 0 := by
        have : -(v₁ * u₂) = 0 := by simpa using h
        exact neg_eq_zero.mp this
      exact absurd this (mul_ne_zero hv₁ hu₂)
  · rw [proj_ne_zero_right hv₁, proj_ne_zero_right hv₂]
    constructor
    · intro h
      have hd : u₁ / v₁ = u₂ / v₂ := OnePoint.coe_injective h
      have hmul : u₁ * v₂ = u₂ * v₁ := (div_eq_div_iff hv₁ hv₂).mp hd
      linear_combination hmul
    · intro h
      apply congrArg OnePoint.some
      rw [div_eq_div_iff hv₁ hv₂]
      linear_combination h

theorem det2_eq_zero_iff {a b : ℂ × ℂ} (ha : a.1 ≠ 0 ∨ a.2 ≠ 0) (hb : b.1 ≠ 0 ∨ b.2 ≠ 0) :
    det2 a b = 0 ↔ proj a.1 a.2 = proj b.1 b.2 :=
  (proj_eq_iff ha hb).symm

theorem det2_homRep_eq_zero_iff (a b : RiemannSphere) :
    det2 (homRep a) (homRep b) = 0 ↔ a = b := by
  rw [det2_eq_zero_iff (homRep_ne_zero a) (homRep_ne_zero b), proj_homRep, proj_homRep]

theorem det2_self (a : ℂ × ℂ) : det2 a a = 0 := by unfold det2; ring

theorem det2_swap (a b : ℂ × ℂ) : det2 a b = -det2 b a := by unfold det2; ring

theorem det2_smul_left (c : ℂ) (a b : ℂ × ℂ) : det2 (c * a.1, c * a.2) b = c * det2 a b := by
  unfold det2; ring

theorem det2_smul_right (c : ℂ) (a b : ℂ × ℂ) : det2 a (c * b.1, c * b.2) = c * det2 a b := by
  unfold det2; ring

theorem inv_proj {u v : ℂ} (huv : u ≠ 0 ∨ v ≠ 0) : RiemannSphere.inv (proj u v) = proj v u := by
  by_cases hv : v = 0
  · subst hv
    have hu : u ≠ 0 := huv.resolve_right (not_not.mpr rfl)
    rw [proj_zero_right, RiemannSphere.inv_infty, proj_ne_zero_right hu, zero_div]
  · rw [proj_ne_zero_right hv, RiemannSphere.inv_coe]
    by_cases hu : u = 0
    · subst hu; simp [proj]
    · rw [if_neg (div_ne_zero hu hv), proj_ne_zero_right hu, inv_div]

theorem toC_proj {u v : ℂ} (hv : v ≠ 0) : RiemannSphere.toC (proj u v) = u / v := by
  rw [proj_ne_zero_right hv, RiemannSphere.toC_coe]

theorem toC_inv_proj {u v : ℂ} (hu : u ≠ 0) :
    RiemannSphere.toC (RiemannSphere.inv (proj u v)) = v / u := by
  rw [inv_proj (Or.inl hu), proj_ne_zero_right hu, RiemannSphere.toC_coe]

/-! ### Continuity and holomorphicity of `proj` and local lifts -/

theorem continuousAt_proj {X : Type*} [TopologicalSpace X] {u v : X → ℂ} {x : X}
    (hu : ContinuousAt u x) (hv : ContinuousAt v x) (huv : u x ≠ 0 ∨ v x ≠ 0) :
    ContinuousAt (fun y => proj (u y) (v y)) x := by
  by_cases hvx : v x ≠ 0
  · have hev : ∀ᶠ y in 𝓝 x, OnePoint.some (u y / v y) = proj (u y) (v y) := by
      filter_upwards [hv.eventually_ne hvx] with y hy
      exact (proj_ne_zero_right hy).symm
    exact (OnePoint.continuous_coe.continuousAt.comp (hu.div hv hvx)).congr hev
  · push_neg at hvx
    have hux : u x ≠ 0 := huv.resolve_right (not_not.mpr hvx)
    have hinv : ContinuousAt (fun y => OnePoint.some (v y / u y) : X → RiemannSphere) x :=
      OnePoint.continuous_coe.continuousAt.comp (hv.div hu hux)
    have hcomp : ContinuousAt (fun y => RiemannSphere.inv (OnePoint.some (v y / u y))) x :=
      (invDiffeo.continuous.continuousAt).comp hinv
    have hev : ∀ᶠ y in 𝓝 x, RiemannSphere.inv (OnePoint.some (v y / u y)) = proj (u y) (v y) := by
      filter_upwards [hu.eventually_ne hux] with y hy
      rw [← proj_ne_zero_right hy, inv_proj (Or.inr hy)]
    exact hcomp.congr hev

theorem contMDiffAt_proj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {u v : M → ℂ} {x : M}
    (hu : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω u x) (hv : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω v x)
    (huv : u x ≠ 0 ∨ v x ≠ 0) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (fun y => proj (u y) (v y)) x := by
  rw [contMDiffAt_iff]
  refine ⟨continuousAt_proj hu.continuousAt hv.continuousAt huv, ?_⟩
  simp only [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ]
  have hu' : ContDiffAt ℂ ω (u ∘ (chartAt E x).symm) (chartAt E x x) := by
    have h := (contMDiffAt_iff.mp hu).2
    simpa only [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ] using h
  have hv' : ContDiffAt ℂ ω (v ∘ (chartAt E x).symm) (chartAt E x x) := by
    have h := (contMDiffAt_iff.mp hv).2
    simpa only [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ] using h
  by_cases hvx : v x ≠ 0
  · have hpx : proj (u x) (v x) ≠ OnePoint.infty := by
      rw [proj_ne_zero_right hvx]; exact OnePoint.coe_ne_infty _
    rw [Chartwise.extChartAt_apply, Chartwise.chartAt_of_ne hpx]
    have hdiv : ContDiffAt ℂ ω (fun w => u ((chartAt E x).symm w) / v ((chartAt E x).symm w))
        (chartAt E x x) := hu'.div hv' (by simpa [PartialHomeomorph.left_inv] using hvx)
    refine hdiv.congr_of_eventuallyEq ?_
    have hv0 : v ((chartAt E x).symm (chartAt E x x)) ≠ 0 := by
      simpa [PartialHomeomorph.left_inv] using hvx
    filter_upwards [hv'.continuousAt.eventually_ne hv0] with w hw
    exact toC_proj hw
  · push_neg at hvx
    have hux : u x ≠ 0 := huv.resolve_right (not_not.mpr hvx)
    have hpx : proj (u x) (v x) = OnePoint.infty := by rw [hvx, proj_zero_right]
    rw [Chartwise.extChartAt_apply, hpx, Chartwise.chartAt_infty]
    have hdiv : ContDiffAt ℂ ω (fun w => v ((chartAt E x).symm w) / u ((chartAt E x).symm w))
        (chartAt E x x) := hv'.div hu' (by simpa [PartialHomeomorph.left_inv] using hux)
    refine hdiv.congr_of_eventuallyEq ?_
    have hu0 : u ((chartAt E x).symm (chartAt E x x)) ≠ 0 := by
      simpa [PartialHomeomorph.left_inv] using hux
    filter_upwards [hu'.continuousAt.eventually_ne hu0] with w hw
    exact toC_inv_proj hw

/-- Helper: `ContMDiffAt` for ring combinations of `ℂ`-valued functions, avoiding slow
`ContMDiffAt.mul` typeclass search. -/
private lemma contMDiffAt_C_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {f g : M → ℂ} {x : M}
    (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f x) (hg : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω g x) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (fun y => f y * g y) x := by
  rw [contMDiffAt_iff] at hf hg ⊢
  simp only [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ] at hf hg ⊢
  exact ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩

private lemma contMDiffAt_C_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {f g : M → ℂ} {x : M}
    (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f x) (hg : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω g x) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (fun y => f y - g y) x := by
  rw [contMDiffAt_iff] at hf hg ⊢
  simp only [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ] at hf hg ⊢
  exact ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

/-- Local holomorphic homogeneous lift of a point `p : RiemannSphere`. -/
theorem exists_hol_homLift (p : RiemannSphere) :
    ∃ (u v : RiemannSphere → ℂ),
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω u p ∧
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω v p ∧
      (u p ≠ 0 ∨ v p ≠ 0) ∧
      ∀ᶠ y in 𝓝 p, proj (u y) (v y) = y := by
  by_cases hp : p ≠ OnePoint.infty
  · refine ⟨RiemannSphere.toC, fun _ => 1, ?_, contMDiffAt_const, Or.inr one_ne_zero, ?_⟩
    · rw [contMDiffAt_iff]
      have h0 : p ∈ RiemannSphere.chart0.source := by
        rw [← Chartwise.chartAt_of_ne hp]; exact mem_chart_source ℂ p
      refine ⟨RiemannSphere.chart0.continuousOn.continuousAt
        (RiemannSphere.chart0.open_source.mem_nhds h0), ?_⟩
      simp only [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ,
        Chartwise.extChartAt_symm_apply, Chartwise.chartAt_of_ne hp]
      exact contDiffAt_id.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    · filter_upwards [isOpen_compl_singleton.mem_nhds hp] with y hy
      obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hy
      simp [proj]
  · push_neg at hp
    subst hp
    refine ⟨fun _ => 1, fun y => RiemannSphere.toC (RiemannSphere.inv y),
      contMDiffAt_const, ?_, Or.inl one_ne_zero, ?_⟩
    · rw [contMDiffAt_iff]
      have h0 : (OnePoint.infty : RiemannSphere) ∈ RiemannSphere.chartInf.source := by
        rw [← Chartwise.chartAt_infty]; exact mem_chart_source ℂ (OnePoint.infty : RiemannSphere)
      refine ⟨RiemannSphere.chartInf.continuousOn.continuousAt
        (RiemannSphere.chartInf.open_source.mem_nhds h0), ?_⟩
      simp only [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ,
        Chartwise.extChartAt_symm_apply, Chartwise.chartAt_infty]
      refine contDiffAt_id.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      change RiemannSphere.toC (RiemannSphere.inv (RiemannSphere.inv (OnePoint.some w))) = w
      rw [RiemannSphere.inv_inv, RiemannSphere.toC_coe]
    · have h0 : (OnePoint.infty : RiemannSphere) ≠ OnePoint.some (0 : ℂ) :=
        (OnePoint.coe_ne_infty 0).symm
      filter_upwards [isOpen_compl_singleton.mem_nhds h0] with y hy
      induction y using OnePoint.rec with
      | infty => simp [proj]
      | coe w =>
        have hw : w ≠ 0 := fun h => hy (by simp [h])
        rw [RiemannSphere.inv_coe, if_neg hw, RiemannSphere.toC_coe,
          proj_ne_zero_right (inv_ne_zero hw), one_div, inv_inv]

/-! ### Projective cross-ratio `sphereCR` -/

/-- The cross-ratio on `RiemannSphere`, normalized so `a ↦ 0`, `b ↦ 1`, `c ↦ ∞`. -/
def sphereCR (a b c z : RiemannSphere) : RiemannSphere :=
  proj (det2 (homRep z) (homRep a) * det2 (homRep b) (homRep c))
       (det2 (homRep z) (homRep c) * det2 (homRep b) (homRep a))

theorem sphereCR_proj {A B C Z : ℂ × ℂ}
    (hA : A.1 ≠ 0 ∨ A.2 ≠ 0) (hB : B.1 ≠ 0 ∨ B.2 ≠ 0)
    (hC : C.1 ≠ 0 ∨ C.2 ≠ 0) (hZ : Z.1 ≠ 0 ∨ Z.2 ≠ 0) :
    sphereCR (proj A.1 A.2) (proj B.1 B.2) (proj C.1 C.2) (proj Z.1 Z.2) =
      proj (det2 Z A * det2 B C) (det2 Z C * det2 B A) := by
  have scale : ∀ P : ℂ × ℂ, (P.1 ≠ 0 ∨ P.2 ≠ 0) →
      ∃ c : ℂ, c ≠ 0 ∧ homRep (proj P.1 P.2) = (c * P.1, c * P.2) := by
    intro P hP
    by_cases h2 : P.2 = 0
    · have h1 : P.1 ≠ 0 := hP.resolve_right (not_not.mpr h2)
      refine ⟨P.1⁻¹, inv_ne_zero h1, ?_⟩
      rw [h2, proj_zero_right, homRep_infty, inv_mul_cancel₀ h1, mul_zero]
    · refine ⟨P.2⁻¹, inv_ne_zero h2, ?_⟩
      rw [proj_ne_zero_right h2, homRep_coe, div_eq_inv_mul, inv_mul_cancel₀ h2]
  obtain ⟨cA, hcA, eA⟩ := scale A hA
  obtain ⟨cB, hcB, eB⟩ := scale B hB
  obtain ⟨cC, hcC, eC⟩ := scale C hC
  obtain ⟨cZ, hcZ, eZ⟩ := scale Z hZ
  unfold sphereCR
  rw [eA, eB, eC, eZ,
    det2_smul_left, det2_smul_right, det2_smul_left, det2_smul_right,
    det2_smul_left, det2_smul_right, det2_smul_left, det2_smul_right]
  have h1 : (cZ * (cA * det2 Z A)) * (cB * (cC * det2 B C)) =
      (cZ * cA * cB * cC) * (det2 Z A * det2 B C) := by ring
  have h2 : (cZ * (cC * det2 Z C)) * (cB * (cA * det2 B A)) =
      (cZ * cA * cB * cC) * (det2 Z C * det2 B A) := by ring
  rw [h1, h2]
  exact proj_smul (mul_ne_zero (mul_ne_zero (mul_ne_zero hcZ hcA) hcB) hcC)

theorem sphereCR_nondegenerate {A B C Z : ℂ × ℂ}
    (hA : A.1 ≠ 0 ∨ A.2 ≠ 0) (hB : B.1 ≠ 0 ∨ B.2 ≠ 0)
    (hC : C.1 ≠ 0 ∨ C.2 ≠ 0) (hZ : Z.1 ≠ 0 ∨ Z.2 ≠ 0)
    (hab : proj A.1 A.2 ≠ proj B.1 B.2)
    (hbc : proj B.1 B.2 ≠ proj C.1 C.2)
    (hac : proj A.1 A.2 ≠ proj C.1 C.2) :
    det2 Z A * det2 B C ≠ 0 ∨ det2 Z C * det2 B A ≠ 0 := by
  by_contra h
  push_neg at h
  have hBC : det2 B C ≠ 0 := mt (det2_eq_zero_iff hB hC).mp hbc
  have hBA : det2 B A ≠ 0 := mt (det2_eq_zero_iff hB hA).mp hab.symm
  have hZA : det2 Z A = 0 := (mul_eq_zero.mp h.1).resolve_right hBC
  have hZC : det2 Z C = 0 := (mul_eq_zero.mp h.2).resolve_right hBA
  have e1 : proj Z.1 Z.2 = proj A.1 A.2 := (det2_eq_zero_iff hZ hA).mp hZA
  have e2 : proj Z.1 Z.2 = proj C.1 C.2 := (det2_eq_zero_iff hZ hC).mp hZC
  exact hac (e1.symm.trans e2)

theorem sphereCR_self_0 {a b c : RiemannSphere} (hab : a ≠ b) (hac : a ≠ c) :
    sphereCR a b c a = OnePoint.some (0 : ℂ) := by
  unfold sphereCR
  rw [det2_self, zero_mul]
  have h1 : det2 (homRep a) (homRep c) ≠ 0 := mt (det2_homRep_eq_zero_iff a c).mp hac
  have h2 : det2 (homRep b) (homRep a) ≠ 0 := mt (det2_homRep_eq_zero_iff b a).mp hab.symm
  rw [proj_ne_zero_right (mul_ne_zero h1 h2), zero_div]

theorem sphereCR_self_1 {a b c : RiemannSphere} (hab : a ≠ b) (hbc : b ≠ c) :
    sphereCR a b c b = OnePoint.some (1 : ℂ) := by
  unfold sphereCR
  have h1 : det2 (homRep b) (homRep a) ≠ 0 := mt (det2_homRep_eq_zero_iff b a).mp hab.symm
  have h2 : det2 (homRep b) (homRep c) ≠ 0 := mt (det2_homRep_eq_zero_iff b c).mp hbc
  rw [mul_comm (det2 (homRep b) (homRep c)), proj_ne_zero_right (mul_ne_zero h1 h2),
    div_self (mul_ne_zero h1 h2)]

theorem sphereCR_self_infty {a b c : RiemannSphere} :
    sphereCR a b c c = OnePoint.infty := by
  unfold sphereCR
  rw [det2_self, zero_mul, proj_zero_right]

@[simp] theorem sphereCR_0_1_infty (z : RiemannSphere) :
    sphereCR (OnePoint.some (0 : ℂ)) (OnePoint.some (1 : ℂ)) OnePoint.infty z = z := by
  unfold sphereCR
  induction z using OnePoint.rec with
  | infty => simp [det2, proj]
  | coe w => simp [det2, proj]

theorem continuousAt_sphereCR {X : Type*} [TopologicalSpace X]
    {f g h w : X → RiemannSphere} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hh : ContinuousAt h x) (hw : ContinuousAt w x)
    (hfg : f x ≠ g x) (hgh : g x ≠ h x) (hfh : f x ≠ h x) :
    ContinuousAt (fun y => sphereCR (f y) (g y) (h y) (w y)) x := by
  obtain ⟨uA, vA, huA, hvA, hA0, hAev⟩ := exists_hol_homLift (f x)
  obtain ⟨uB, vB, huB, hvB, hB0, hBev⟩ := exists_hol_homLift (g x)
  obtain ⟨uC, vC, huC, hvC, hC0, hCev⟩ := exists_hol_homLift (h x)
  obtain ⟨uZ, vZ, huZ, hvZ, hZ0, hZev⟩ := exists_hol_homLift (w x)
  let A : X → ℂ × ℂ := fun y => (uA (f y), vA (f y))
  let B : X → ℂ × ℂ := fun y => (uB (g y), vB (g y))
  let C : X → ℂ × ℂ := fun y => (uC (h y), vC (h y))
  let Z : X → ℂ × ℂ := fun y => (uZ (w y), vZ (w y))
  have cA1 : ContinuousAt (fun y => (A y).1) x := huA.continuousAt.comp hf
  have cA2 : ContinuousAt (fun y => (A y).2) x := hvA.continuousAt.comp hf
  have cB1 : ContinuousAt (fun y => (B y).1) x := huB.continuousAt.comp hg
  have cB2 : ContinuousAt (fun y => (B y).2) x := hvB.continuousAt.comp hg
  have cC1 : ContinuousAt (fun y => (C y).1) x := huC.continuousAt.comp hh
  have cC2 : ContinuousAt (fun y => (C y).2) x := hvC.continuousAt.comp hh
  have cZ1 : ContinuousAt (fun y => (Z y).1) x := huZ.continuousAt.comp hw
  have cZ2 : ContinuousAt (fun y => (Z y).2) x := hvZ.continuousAt.comp hw
  have cNum : ContinuousAt (fun y => det2 (Z y) (A y) * det2 (B y) (C y)) x :=
    ((cZ1.mul cA2).sub (cZ2.mul cA1)).mul ((cB1.mul cC2).sub (cB2.mul cC1))
  have cDen : ContinuousAt (fun y => det2 (Z y) (C y) * det2 (B y) (A y)) x :=
    ((cZ1.mul cC2).sub (cZ2.mul cC1)).mul ((cB1.mul cA2).sub (cB2.mul cA1))
  have hAx : proj (A x).1 (A x).2 = f x := hAev.self_of_nhds
  have hBx : proj (B x).1 (B x).2 = g x := hBev.self_of_nhds
  have hCx : proj (C x).1 (C x).2 = h x := hCev.self_of_nhds
  have hnd : det2 (Z x) (A x) * det2 (B x) (C x) ≠ 0 ∨
      det2 (Z x) (C x) * det2 (B x) (A x) ≠ 0 := by
    refine sphereCR_nondegenerate hA0 hB0 hC0 hZ0 ?_ ?_ ?_
    · rw [hAx, hBx]; exact hfg
    · rw [hBx, hCx]; exact hgh
    · rw [hAx, hCx]; exact hfh
  have hcont := continuousAt_proj cNum cDen hnd
  refine hcont.congr ?_
  have ne0 : ∀ {P : X → ℂ × ℂ}, ContinuousAt (fun y => (P y).1) x →
      ContinuousAt (fun y => (P y).2) x → ((P x).1 ≠ 0 ∨ (P x).2 ≠ 0) →
      ∀ᶠ y in 𝓝 x, (P y).1 ≠ 0 ∨ (P y).2 ≠ 0 := by
    intro P c1 c2 hP
    rcases hP with h1 | h2
    · exact (c1.eventually_ne h1).mono fun _ => Or.inl
    · exact (c2.eventually_ne h2).mono fun _ => Or.inr
  filter_upwards [hf.eventually hAev, hg.eventually hBev, hh.eventually hCev, hw.eventually hZev,
    ne0 cA1 cA2 hA0, ne0 cB1 cB2 hB0, ne0 cC1 cC2 hC0, ne0 cZ1 cZ2 hZ0]
    with y hyA hyB hyC hyZ hAy hBy hCy hZy
  rw [← hyA, ← hyB, ← hyC, ← hyZ]
  exact (sphereCR_proj hAy hBy hCy hZy).symm

private lemma contMDiffAt_comp_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {g : RiemannSphere → ℂ} {f : M → RiemannSphere} {x : M}
    (hg : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g (f x)) (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f x) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (fun y => g (f y)) x := by
  rw [contMDiffAt_iff] at hg hf ⊢
  simp only [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ,
    extChartAt_self_apply, chartAt_self_eq, PartialHomeomorph.refl_apply] at hg hf ⊢
  refine ⟨hg.1.comp hf.1, ?_⟩
  have hfeq : (chartAt ℂ (f x) ∘ f ∘ (chartAt E x).symm) (chartAt E x x) = chartAt ℂ (f x) (f x) := by
    simp only [Function.comp_apply, (chartAt E x).left_inv (mem_chart_source E x)]
  have hcomp : ContDiffAt ℂ ω
      ((g ∘ (chartAt ℂ (f x)).symm) ∘ (chartAt ℂ (f x) ∘ f ∘ (chartAt E x).symm)) (chartAt E x x) :=
    ContDiffAt.comp (chartAt E x x) (hfeq.symm ▸ hg.2) hf.2
  refine hcomp.congr_of_eventuallyEq ?_
  have hmem : f ((chartAt E x).symm (chartAt E x x)) ∈ (chartAt ℂ (f x)).source := by
    rw [(chartAt E x).left_inv (mem_chart_source E x)]
    exact mem_chart_source ℂ (f x)
  have hcont : ContinuousAt (fun w => f ((chartAt E x).symm w)) (chartAt E x x) := by
    have h1 : ContinuousAt (chartAt E x).symm (chartAt E x x) :=
      (chartAt E x).symm.continuousOn.continuousAt
        ((chartAt E x).open_target.mem_nhds (mem_chart_target E x))
    have h2 : ContinuousAt f ((chartAt E x).symm (chartAt E x x)) := by
      rw [(chartAt E x).left_inv (mem_chart_source E x)]; exact hf.1
    exact h2.comp h1
  filter_upwards [hcont.eventually ((chartAt ℂ (f x)).open_source.mem_nhds hmem)] with w hw
  show g (f ((chartAt E x).symm w)) =
    g ((chartAt ℂ (f x)).symm (chartAt ℂ (f x) (f ((chartAt E x).symm w))))
  rw [(chartAt ℂ (f x)).left_inv hw]

private lemma eventually_or_ne_zero {X : Type*} [TopologicalSpace X] {u v : X → ℂ} {x : X}
    (hu : ContinuousAt u x) (hv : ContinuousAt v x) (h : u x ≠ 0 ∨ v x ≠ 0) :
    ∀ᶠ y in 𝓝 x, u y ≠ 0 ∨ v y ≠ 0 := by
  rcases h with h1 | h2
  · exact (hu.eventually_ne h1).mono fun _ => Or.inl
  · exact (hv.eventually_ne h2).mono fun _ => Or.inr

theorem contMDiffAt_sphereCR {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {f g h w : M → RiemannSphere} {x : M}
    (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f x) (hg : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω g x)
    (hh : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω h x) (hw : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω w x)
    (hfg : f x ≠ g x) (hgh : g x ≠ h x) (hfh : f x ≠ h x) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω (fun y => sphereCR (f y) (g y) (h y) (w y)) x := by
  obtain ⟨uA, vA, huA, hvA, hA0, hAev⟩ := exists_hol_homLift (f x)
  obtain ⟨uB, vB, huB, hvB, hB0, hBev⟩ := exists_hol_homLift (g x)
  obtain ⟨uC, vC, huC, hvC, hC0, hCev⟩ := exists_hol_homLift (h x)
  obtain ⟨uZ, vZ, huZ, hvZ, hZ0, hZev⟩ := exists_hol_homLift (w x)
  have cA1 := contMDiffAt_comp_sphere huA hf
  have cA2 := contMDiffAt_comp_sphere hvA hf
  have cB1 := contMDiffAt_comp_sphere huB hg
  have cB2 := contMDiffAt_comp_sphere hvB hg
  have cC1 := contMDiffAt_comp_sphere huC hh
  have cC2 := contMDiffAt_comp_sphere hvC hh
  have cZ1 := contMDiffAt_comp_sphere huZ hw
  have cZ2 := contMDiffAt_comp_sphere hvZ hw
  have cNum := contMDiffAt_C_mul
    (contMDiffAt_C_sub (contMDiffAt_C_mul cZ1 cA2) (contMDiffAt_C_mul cZ2 cA1))
    (contMDiffAt_C_sub (contMDiffAt_C_mul cB1 cC2) (contMDiffAt_C_mul cB2 cC1))
  have cDen := contMDiffAt_C_mul
    (contMDiffAt_C_sub (contMDiffAt_C_mul cZ1 cC2) (contMDiffAt_C_mul cZ2 cC1))
    (contMDiffAt_C_sub (contMDiffAt_C_mul cB1 cA2) (contMDiffAt_C_mul cB2 cA1))
  have hAx : proj (uA (f x)) (vA (f x)) = f x := hAev.self_of_nhds
  have hBx : proj (uB (g x)) (vB (g x)) = g x := hBev.self_of_nhds
  have hCx : proj (uC (h x)) (vC (h x)) = h x := hCev.self_of_nhds
  have hnd : det2 (uZ (w x), vZ (w x)) (uA (f x), vA (f x)) *
      det2 (uB (g x), vB (g x)) (uC (h x), vC (h x)) ≠ 0 ∨
      det2 (uZ (w x), vZ (w x)) (uC (h x), vC (h x)) *
      det2 (uB (g x), vB (g x)) (uA (f x), vA (f x)) ≠ 0 := by
    refine sphereCR_nondegenerate (A := (uA (f x), vA (f x))) (B := (uB (g x), vB (g x)))
      (C := (uC (h x), vC (h x))) (Z := (uZ (w x), vZ (w x))) hA0 hB0 hC0 hZ0 ?_ ?_ ?_
    · rw [hAx, hBx]; exact hfg
    · rw [hBx, hCx]; exact hgh
    · rw [hAx, hCx]; exact hfh
  have hhol := contMDiffAt_proj cNum cDen hnd
  refine hhol.congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.eventually hAev, hg.continuousAt.eventually hBev,
    hh.continuousAt.eventually hCev, hw.continuousAt.eventually hZev,
    eventually_or_ne_zero cA1.continuousAt cA2.continuousAt hA0,
    eventually_or_ne_zero cB1.continuousAt cB2.continuousAt hB0,
    eventually_or_ne_zero cC1.continuousAt cC2.continuousAt hC0,
    eventually_or_ne_zero cZ1.continuousAt cZ2.continuousAt hZ0]
    with y hyA hyB hyC hyZ hAy hBy hCy hZy
  change sphereCR (f y) (g y) (h y) (w y) =
    proj (det2 (uZ (w y), vZ (w y)) (uA (f y), vA (f y)) *
          det2 (uB (g y), vB (g y)) (uC (h y), vC (h y)))
         (det2 (uZ (w y), vZ (w y)) (uC (h y), vC (h y)) *
          det2 (uB (g y), vB (g y)) (uA (f y), vA (f y)))
  conv_lhs => rw [← hyA, ← hyB, ← hyC, ← hyZ]
  exact sphereCR_proj (A := (uA (f y), vA (f y))) (B := (uB (g y), vB (g y)))
    (C := (uC (h y), vC (h y))) (Z := (uZ (w y), vZ (w y))) hAy hBy hCy hZy

/-! ### Möbius invariance of `sphereCR` -/

/-- Action of an invertible `2 × 2` matrix on `ℂ × ℂ` preserves `sphereCR`. -/
private theorem sphereCR_linear_invariant (p q r s : ℂ) (hdet : p * s - q * r ≠ 0)
    (a b c z : RiemannSphere) :
    let L : ℂ × ℂ → ℂ × ℂ := fun P => (p * P.1 + q * P.2, r * P.1 + s * P.2)
    sphereCR (proj (L (homRep a)).1 (L (homRep a)).2)
             (proj (L (homRep b)).1 (L (homRep b)).2)
             (proj (L (homRep c)).1 (L (homRep c)).2)
             (proj (L (homRep z)).1 (L (homRep z)).2) = sphereCR a b c z := by
  intro L
  have hL : ∀ P : ℂ × ℂ, (P.1 ≠ 0 ∨ P.2 ≠ 0) → (L P).1 ≠ 0 ∨ (L P).2 ≠ 0 := by
    intro P hP
    by_contra h
    push_neg at h
    have h1 : (p * s - q * r) * P.1 = 0 := by linear_combination s * h.1 - q * h.2
    have h2 : (p * s - q * r) * P.2 = 0 := by linear_combination -r * h.1 + p * h.2
    rcases hP with hP1 | hP2
    · exact hP1 ((mul_eq_zero.mp h1).resolve_left hdet)
    · exact hP2 ((mul_eq_zero.mp h2).resolve_left hdet)
  have hdetL : ∀ P Q : ℂ × ℂ, det2 (L P) (L Q) = (p * s - q * r) * det2 P Q := by
    intro P Q; unfold det2 L; ring
  rw [sphereCR_proj (hL _ (homRep_ne_zero a)) (hL _ (homRep_ne_zero b))
    (hL _ (homRep_ne_zero c)) (hL _ (homRep_ne_zero z)),
    hdetL, hdetL, hdetL, hdetL]
  have e1 : ((p * s - q * r) * det2 (homRep z) (homRep a)) *
      ((p * s - q * r) * det2 (homRep b) (homRep c)) =
      ((p * s - q * r) * (p * s - q * r)) *
        (det2 (homRep z) (homRep a) * det2 (homRep b) (homRep c)) := by ring
  have e2 : ((p * s - q * r) * det2 (homRep z) (homRep c)) *
      ((p * s - q * r) * det2 (homRep b) (homRep a)) =
      ((p * s - q * r) * (p * s - q * r)) *
        (det2 (homRep z) (homRep c) * det2 (homRep b) (homRep a)) := by ring
  rw [e1, e2]
  exact proj_smul (mul_ne_zero hdet hdet)

private theorem sphereCR_inv_invariant (a b c z : RiemannSphere) :
    sphereCR (RiemannSphere.inv a) (RiemannSphere.inv b)
      (RiemannSphere.inv c) (RiemannSphere.inv z) = sphereCR a b c z := by
  have h : ∀ x : RiemannSphere,
      RiemannSphere.inv x = proj (0 * (homRep x).1 + 1 * (homRep x).2)
        (1 * (homRep x).1 + 0 * (homRep x).2) := by
    intro x
    simp only [zero_mul, one_mul, zero_add, add_zero]
    rw [← inv_proj (homRep_ne_zero x), proj_homRep]
  rw [h a, h b, h c, h z]
  exact sphereCR_linear_invariant 0 1 1 0 (by norm_num) a b c z

private theorem sphereCR_affine_invariant {α β : ℂ} (hα : α ≠ 0)
    (f : RiemannSphere → RiemannSphere)
    (hinf : f OnePoint.infty = OnePoint.infty)
    (hcoe : ∀ w : ℂ, f (OnePoint.some w) = OnePoint.some (α * w + β))
    (a b c z : RiemannSphere) :
    sphereCR (f a) (f b) (f c) (f z) = sphereCR a b c z := by
  have h : ∀ x : RiemannSphere,
      f x = proj (α * (homRep x).1 + β * (homRep x).2) (0 * (homRep x).1 + 1 * (homRep x).2) := by
    intro x
    induction x using OnePoint.rec with
    | infty => simp [hinf, proj]
    | coe w => simp [hcoe, proj]
  rw [h a, h b, h c, h z]
  exact sphereCR_linear_invariant α β 0 1 (by simpa using hα) a b c z

/-- Every holomorphic automorphism of `RiemannSphere` preserves `sphereCR`. -/
theorem sphereCR_aut_invariant (φ : RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere)
    (a b c z : RiemannSphere) :
    sphereCR (φ a) (φ b) (φ c) (φ z) = sphereCR a b c z := by
  by_cases hinf : φ OnePoint.infty = OnePoint.infty
  · obtain ⟨α, β, hα, hcoe⟩ := sphere_aut_fix_infty_affine φ hinf
    exact sphereCR_affine_invariant hα φ hinf hcoe a b c z
  · obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp hinf
    let ψ : RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere :=
      (translateDiffeo w).trans invDiffeo
    let χ : RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere := φ.trans ψ
    have hχinf : χ OnePoint.infty = OnePoint.infty := by
      show invDiffeo (translateDiffeo w (φ OnePoint.infty)) = OnePoint.infty
      rw [← hw]
      show RiemannSphere.inv (OnePoint.some (w - w)) = OnePoint.infty
      rw [sub_self, RiemannSphere.inv_coe, if_pos rfl]
    obtain ⟨α, β, hα, hcoe⟩ := sphere_aut_fix_infty_affine χ hχinf
    have h1 := sphereCR_affine_invariant hα χ hχinf hcoe a b c z
    have h2 : ∀ p q r s : RiemannSphere,
        sphereCR (ψ p) (ψ q) (ψ r) (ψ s) = sphereCR p q r s := by
      intro p q r s
      show sphereCR (RiemannSphere.inv (translateDiffeo w p))
        (RiemannSphere.inv (translateDiffeo w q))
        (RiemannSphere.inv (translateDiffeo w r))
        (RiemannSphere.inv (translateDiffeo w s)) = _
      rw [sphereCR_inv_invariant]
      exact sphereCR_affine_invariant one_ne_zero (translateDiffeo w) rfl
        (fun u => by show OnePoint.some (u - w) = OnePoint.some (1 * u + (-w)); ring_nf) p q r s
    rw [← h2 (φ a) (φ b) (φ c) (φ z)]
    exact h1

/-- If `φ : RiemannSphere ≃ₘ^ω RiemannSphere` sends `(a, b, c) ↦ (0, 1, ∞)`, then
`sphereCR a b c = φ`. -/
theorem sphereCR_eq_of_aut (φ : RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere)
    {a b c : RiemannSphere}
    (ha : φ a = OnePoint.some (0 : ℂ)) (hb : φ b = OnePoint.some (1 : ℂ))
    (hc : φ c = OnePoint.infty) (z : RiemannSphere) :
    sphereCR a b c z = φ z := by
  rw [← sphereCR_aut_invariant φ a b c z, ha, hb, hc, sphereCR_0_1_infty]

/-- For pairwise distinct `a, b, c`, `z ↦ sphereCR a b c z` is a holomorphic automorphism
of `RiemannSphere`. -/
def sphereCRDiffeo {a b c : RiemannSphere} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere :=
  (three_points (M := RiemannSphere) (M' := RiemannSphere)
    (by simp [SphereGenus.riemannSphere_genus_zero])
    (by simp [SphereGenus.riemannSphere_genus_zero])
    a b c hab hac hbc
    (OnePoint.some (0 : ℂ)) (OnePoint.some (1 : ℂ)) OnePoint.infty
    (fun h => zero_ne_one (OnePoint.coe_injective h))
    (OnePoint.coe_ne_infty (0 : ℂ)) (OnePoint.coe_ne_infty (1 : ℂ))).choose

theorem sphereCRDiffeo_apply {a b c : RiemannSphere} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (z : RiemannSphere) :
    sphereCRDiffeo hab hbc hac z = sphereCR a b c z := by
  have hspec := (three_points (M := RiemannSphere) (M' := RiemannSphere)
    (by simp [SphereGenus.riemannSphere_genus_zero])
    (by simp [SphereGenus.riemannSphere_genus_zero])
    a b c hab hac hbc
    (OnePoint.some (0 : ℂ)) (OnePoint.some (1 : ℂ)) OnePoint.infty
    (fun h => zero_ne_one (OnePoint.coe_injective h))
    (OnePoint.coe_ne_infty (0 : ℂ)) (OnePoint.coe_ne_infty (1 : ℂ))).choose_spec
  exact (sphereCR_eq_of_aut _ hspec.1 hspec.2.1 hspec.2.2 z).symm

theorem sphereCR_injective {a b c : RiemannSphere} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Function.Injective (sphereCR a b c) := by
  intro x y h
  rw [← sphereCRDiffeo_apply hab hbc hac, ← sphereCRDiffeo_apply hab hbc hac] at h
  exact (sphereCRDiffeo hab hbc hac).injective h

/-! ### Permutation symmetries of `sphereCR` -/

theorem sphereCR_swap_ac {a b c : RiemannSphere} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (z : RiemannSphere) :
    sphereCR c b a z = RiemannSphere.inv (sphereCR a b c z) := by
  have hnd : det2 (homRep z) (homRep a) * det2 (homRep b) (homRep c) ≠ 0 ∨
      det2 (homRep z) (homRep c) * det2 (homRep b) (homRep a) ≠ 0 := by
    refine sphereCR_nondegenerate (homRep_ne_zero a) (homRep_ne_zero b) (homRep_ne_zero c)
      (homRep_ne_zero z) ?_ ?_ ?_ <;> rwa [proj_homRep, proj_homRep]
  unfold sphereCR
  rw [inv_proj hnd]

theorem sphereCR_cyclic {a b c : RiemannSphere} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (z : RiemannSphere) :
    sphereCR z a b c = RiemannSphere.inv (sphereCR a b c z) := by
  have hnd : det2 (homRep z) (homRep a) * det2 (homRep b) (homRep c) ≠ 0 ∨
      det2 (homRep z) (homRep c) * det2 (homRep b) (homRep a) ≠ 0 := by
    refine sphereCR_nondegenerate (homRep_ne_zero a) (homRep_ne_zero b) (homRep_ne_zero c)
      (homRep_ne_zero z) ?_ ?_ ?_ <;> rwa [proj_homRep, proj_homRep]
  unfold sphereCR
  rw [inv_proj hnd]
  have e1 : det2 (homRep c) (homRep z) * det2 (homRep a) (homRep b) =
      det2 (homRep z) (homRep c) * det2 (homRep b) (homRep a) := by
    rw [det2_swap (homRep c) (homRep z), det2_swap (homRep a) (homRep b)]; ring
  have e2 : det2 (homRep c) (homRep b) * det2 (homRep a) (homRep z) =
      det2 (homRep z) (homRep a) * det2 (homRep b) (homRep c) := by
    rw [det2_swap (homRep c) (homRep b), det2_swap (homRep a) (homRep z)]; ring
  rw [e1, e2]

theorem sphereCR_swap_ab {a b c : RiemannSphere} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (z : RiemannSphere) :
    sphereCR b a c z = sphereCR (OnePoint.some (1 : ℂ)) (OnePoint.some (0 : ℂ)) OnePoint.infty
      (sphereCR a b c z) := by
  rw [← sphereCR_aut_invariant (sphereCRDiffeo hab hbc hac) b a c z]
  simp only [sphereCRDiffeo_apply, sphereCR_self_0 hab hac, sphereCR_self_1 hab hbc,
    sphereCR_self_infty]

/-! ### Affine sphere map and homogeneous nodal edge relation -/

/-- The affine Möbius map `z ↦ a + t * z` on `RiemannSphere` (fixing `∞`). -/
def affineSphere (a t : ℂ) (z : RiemannSphere) : RiemannSphere :=
  OnePoint.rec (C := fun _ => RiemannSphere) OnePoint.infty (fun w => OnePoint.some (a + t * w)) z

@[simp] theorem affineSphere_infty (a t : ℂ) : affineSphere a t OnePoint.infty = OnePoint.infty := rfl
@[simp] theorem affineSphere_coe (a t w : ℂ) :
    affineSphere a t (OnePoint.some w) = OnePoint.some (a + t * w) := rfl

/-- Homogeneous nodal edge relation `(zu - a) · (1 / zv) = t` on `RiemannSphere × RiemannSphere`. -/
def EdgeRel (a t : ℂ) (zu zv : RiemannSphere) : Prop :=
  ((homRep zu).1 - a * (homRep zu).2) * (homRep zv).2 = t * (homRep zu).2 * (homRep zv).1

theorem edgeRel_proj {a t : ℂ} {U V : ℂ × ℂ}
    (hU : U.1 ≠ 0 ∨ U.2 ≠ 0) (hV : V.1 ≠ 0 ∨ V.2 ≠ 0) :
    EdgeRel a t (proj U.1 U.2) (proj V.1 V.2) ↔ (U.1 - a * U.2) * V.2 = t * U.2 * V.1 := by
  have scale : ∀ P : ℂ × ℂ, (P.1 ≠ 0 ∨ P.2 ≠ 0) →
      ∃ c : ℂ, c ≠ 0 ∧ homRep (proj P.1 P.2) = (c * P.1, c * P.2) := by
    intro P hP
    by_cases h2 : P.2 = 0
    · have h1 : P.1 ≠ 0 := hP.resolve_right (not_not.mpr h2)
      refine ⟨P.1⁻¹, inv_ne_zero h1, ?_⟩
      rw [h2, proj_zero_right, homRep_infty, inv_mul_cancel₀ h1, mul_zero]
    · refine ⟨P.2⁻¹, inv_ne_zero h2, ?_⟩
      rw [proj_ne_zero_right h2, homRep_coe, div_eq_inv_mul, inv_mul_cancel₀ h2]
  obtain ⟨cU, hcU, eU⟩ := scale U hU
  obtain ⟨cV, hcV, eV⟩ := scale V hV
  unfold EdgeRel
  rw [eU, eV]
  have h1 : (cU * U.1 - a * (cU * U.2)) * (cV * V.2) =
      (cU * cV) * ((U.1 - a * U.2) * V.2) := by ring
  have h2 : t * (cU * U.2) * (cV * V.1) = (cU * cV) * (t * U.2 * V.1) := by ring
  rw [h1, h2]
  exact mul_right_inj' (mul_ne_zero hcU hcV)

@[simp] theorem edgeRel_coe_coe (a t u v : ℂ) :
    EdgeRel a t (OnePoint.some u) (OnePoint.some v) ↔ u - a = t * v := by
  simp [EdgeRel]

@[simp] theorem edgeRel_coe_infty (a t u : ℂ) :
    EdgeRel a t (OnePoint.some u) OnePoint.infty ↔ t = 0 := by
  simp [EdgeRel, eq_comm]

@[simp] theorem edgeRel_infty_coe (a t v : ℂ) :
    EdgeRel a t OnePoint.infty (OnePoint.some v) ↔ False := by
  simp [EdgeRel]

@[simp] theorem edgeRel_infty_infty (a t : ℂ) :
    EdgeRel a t OnePoint.infty OnePoint.infty := by
  simp [EdgeRel]

theorem edgeRel_zero_iff (a : ℂ) (zu zv : RiemannSphere) :
    EdgeRel a 0 zu zv ↔ zu = OnePoint.some a ∨ zv = OnePoint.infty := by
  induction zu using OnePoint.rec with
  | infty =>
    induction zv using OnePoint.rec with
    | infty => simp
    | coe v => simp [OnePoint.infty_ne_coe]
  | coe u =>
    induction zv using OnePoint.rec with
    | infty => simp
    | coe v =>
      simp only [edgeRel_coe_coe, zero_mul, sub_eq_zero, OnePoint.coe_ne_infty, or_false]
      exact ⟨fun h => by rw [h], fun h => OnePoint.coe_injective h⟩

theorem edgeRel_ne_zero_iff {a t : ℂ} (ht : t ≠ 0) (zu zv : RiemannSphere) :
    EdgeRel a t zu zv ↔ zu = affineSphere a t zv := by
  induction zu using OnePoint.rec with
  | infty =>
    induction zv using OnePoint.rec with
    | infty => simp
    | coe v => simp [OnePoint.infty_ne_coe]
  | coe u =>
    induction zv using OnePoint.rec with
    | infty => simp [ht, OnePoint.coe_ne_infty]
    | coe v =>
      simp only [edgeRel_coe_coe, affineSphere_coe]
      constructor
      · intro h; apply congrArg OnePoint.some; linear_combination h
      · intro h; have := OnePoint.coe_injective h; linear_combination this

/-- The nodal edge relation is closed in `ℂ × ℂ × RiemannSphere × RiemannSphere`. -/
theorem isClosed_edgeRel :
    IsClosed {p : ℂ × ℂ × RiemannSphere × RiemannSphere | EdgeRel p.1 p.2.1 p.2.2.1 p.2.2.2} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨a, t, zu, zv⟩ := p
  obtain ⟨uU, vU, huU, hvU, hU0, hUev⟩ := exists_hol_homLift zu
  obtain ⟨uV, vV, huV, hvV, hV0, hVev⟩ := exists_hol_homLift zv
  let F : ℂ × ℂ × RiemannSphere × RiemannSphere → ℂ := fun q =>
    (uU q.2.2.1 - q.1 * vU q.2.2.1) * vV q.2.2.2 - q.2.1 * vU q.2.2.1 * uV q.2.2.2
  have c1 : ContinuousAt (fun q : ℂ × ℂ × RiemannSphere × RiemannSphere => q.1) (a, t, zu, zv) :=
    continuous_fst.continuousAt
  have c2 : ContinuousAt (fun q : ℂ × ℂ × RiemannSphere × RiemannSphere => q.2.1) (a, t, zu, zv) :=
    (continuous_fst.comp continuous_snd).continuousAt
  have c3 : ContinuousAt (fun q : ℂ × ℂ × RiemannSphere × RiemannSphere => q.2.2.1) (a, t, zu, zv) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt
  have c4 : ContinuousAt (fun q : ℂ × ℂ × RiemannSphere × RiemannSphere => q.2.2.2) (a, t, zu, zv) :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt
  have hFc : ContinuousAt F (a, t, zu, zv) :=
    (((huU.continuousAt.comp c3).sub (c1.mul (hvU.continuousAt.comp c3))).mul
      (hvV.continuousAt.comp c4)).sub ((c2.mul (hvU.continuousAt.comp c3)).mul
      (huV.continuousAt.comp c4))
  have hFne : F (a, t, zu, zv) ≠ 0 := by
    intro h0
    apply hp
    change EdgeRel a t zu zv
    have h1 : proj (uU zu) (vU zu) = zu := hUev.self_of_nhds
    have h2 : proj (uV zv) (vV zv) = zv := hVev.self_of_nhds
    rw [← h1, ← h2]
    exact (edgeRel_proj (U := (uU zu, vU zu)) (V := (uV zv, vV zv)) hU0 hV0).mpr (sub_eq_zero.mp h0)
  have hU_ev : ∀ᶠ q : ℂ × ℂ × RiemannSphere × RiemannSphere in 𝓝 (a, t, zu, zv),
      proj (uU q.2.2.1) (vU q.2.2.1) = q.2.2.1 := c3.eventually hUev
  have hV_ev : ∀ᶠ q : ℂ × ℂ × RiemannSphere × RiemannSphere in 𝓝 (a, t, zu, zv),
      proj (uV q.2.2.2) (vV q.2.2.2) = q.2.2.2 := c4.eventually hVev
  have hU0_ev : ∀ᶠ q : ℂ × ℂ × RiemannSphere × RiemannSphere in 𝓝 (a, t, zu, zv),
      uU q.2.2.1 ≠ 0 ∨ vU q.2.2.1 ≠ 0 := by
    rcases hU0 with h | h
    · exact ((huU.continuousAt.comp c3).eventually_ne h).mono fun _ => Or.inl
    · exact ((hvU.continuousAt.comp c3).eventually_ne h).mono fun _ => Or.inr
  have hV0_ev : ∀ᶠ q : ℂ × ℂ × RiemannSphere × RiemannSphere in 𝓝 (a, t, zu, zv),
      uV q.2.2.2 ≠ 0 ∨ vV q.2.2.2 ≠ 0 := by
    rcases hV0 with h | h
    · exact ((huV.continuousAt.comp c4).eventually_ne h).mono fun _ => Or.inl
    · exact ((hvV.continuousAt.comp c4).eventually_ne h).mono fun _ => Or.inr
  filter_upwards [hFc.eventually_ne hFne, hU_ev, hV_ev, hU0_ev, hV0_ev]
    with q hFq hUq hVq hU0q hV0q hmem
  change EdgeRel q.1 q.2.1 q.2.2.1 q.2.2.2 at hmem
  rw [← hUq, ← hVq] at hmem
  exact hFq (sub_eq_zero.mpr
    ((edgeRel_proj (U := (uU q.2.2.1, vU q.2.2.1)) (V := (uV q.2.2.2, vV q.2.2.2)) hU0q hV0q).mp hmem))

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMGenus0
