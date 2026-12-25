import Mathlib
import ImplicitAtlas.Specs.Full.DM.CurveFamilyData

noncomputable section
open Set Filter Metric
open scoped Manifold ContDiff Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Setup

def cutSet {X E : Type} [TopologicalSpace X]
    (u : E × Bool → PartialHomeomorph X ℂ) (ρ : ℝ) : Set X :=
  (⋃ k, (u k).symm '' closedBall 0 (ρ / 2))ᶜ

def diskSet {X E : Type} [TopologicalSpace X]
    (u : E × Bool → PartialHomeomorph X ℂ) (ρ : ℝ) (k : E × Bool) : Set X :=
  (u k).symm '' ball 0 ρ

def outerBand (ρ : ℝ) : Set ℂ :=
  {x | ρ / 2 < ‖x‖ ∧ ‖x‖ < ρ}

def innerBand (s : ℂ) (ρ : ℝ) : Set ℂ :=
  {x | ‖s‖ / ρ < ‖x‖ ∧ ‖x‖ < 2 * ‖s‖ / ρ}

def plumbAnn (s : ℂ) (ρ : ℝ) : Set ℂ :=
  {x | ‖s‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ}

private theorem outerBand_open (ρ : ℝ) : IsOpen (outerBand ρ) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private theorem innerBand_open (s : ℂ) (ρ : ℝ) : IsOpen (innerBand s ρ) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private theorem plumbAnn_open (s : ℂ) (ρ : ℝ) : IsOpen (plumbAnn s ρ) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private theorem band_threshold {s : ℂ} {ρ : ℝ} (hr : 0 < ρ) (hs : ‖s‖ < ρ ^ 2 / 4) :
    2 * ‖s‖ / ρ < ρ / 2 := by
  apply (div_lt_iff₀ hr).mpr
  nlinarith

private theorem outer_subset_ann {s : ℂ} {ρ : ℝ} (hr : 0 < ρ) (hs : ‖s‖ < ρ ^ 2 / 4) :
    outerBand ρ ⊆ plumbAnn s ρ := by
  intro x hx
  have ht := band_threshold hr hs
  change ρ / 2 < ‖x‖ ∧ ‖x‖ < ρ at hx
  change ‖s‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ
  have hp : ‖s‖ / ρ ≤ 2 * ‖s‖ / ρ := by
    apply div_le_div_of_nonneg_right _ hr.le
    linarith [norm_nonneg s]
  exact ⟨lt_trans (lt_of_le_of_lt hp ht) hx.1, hx.2⟩

private theorem inner_subset_ann {s : ℂ} {ρ : ℝ} (hr : 0 < ρ) (hs : ‖s‖ < ρ ^ 2 / 4) :
    innerBand s ρ ⊆ plumbAnn s ρ := by
  intro x hx
  exact ⟨hx.1, (hx.2.trans (band_threshold hr hs)).trans (by linarith)⟩

private theorem bands_disjoint {s : ℂ} {ρ : ℝ} (hr : 0 < ρ) (hs : ‖s‖ < ρ ^ 2 / 4) :
    Disjoint (outerBand ρ) (innerBand s ρ) := by
  rw [Set.disjoint_left]
  intro x ho hi
  have h := band_threshold hr hs
  change ρ / 2 < ‖x‖ ∧ ‖x‖ < ρ at ho
  change ‖s‖ / ρ < ‖x‖ ∧ ‖x‖ < 2 * ‖s‖ / ρ at hi
  linarith [ho.1, hi.2]

/-- A positive physical outer band has an explicit point, so the original
same-index disjointness would force a nonempty image to be empty. -/
theorem outerBand_nonempty {ρ : ℝ} (hr : 0 < ρ) : (outerBand ρ).Nonempty := by
  refine ⟨((3 * ρ / 4 : ℝ) : ℂ), ?_⟩
  change ρ / 2 < ‖((3 * ρ / 4 : ℝ) : ℂ)‖ ∧ ‖((3 * ρ / 4 : ℝ) : ℂ)‖ < ρ
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  constructor <;> linarith

theorem innerBand_nonempty {s : ℂ} {ρ : ℝ} (hr : 0 < ρ) (hs : s ≠ 0) :
    (innerBand s ρ).Nonempty := by
  let t : ℝ := (3 / 2) * (‖s‖ / ρ)
  have ht : 0 < ‖s‖ / ρ := div_pos (norm_pos_iff.mpr hs) hr
  refine ⟨(t : ℂ), ?_⟩
  change ‖s‖ / ρ < ‖(t : ℂ)‖ ∧ ‖(t : ℂ)‖ < 2 * ‖s‖ / ρ
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  unfold t
  rw [mul_div_assoc]
  constructor <;> linarith

theorem no_self_disjoint_outer {Y : Type} (h : ℂ → Y) {ρ : ℝ} (hr : 0 < ρ) :
    ¬ Disjoint (h '' outerBand ρ) (h '' outerBand ρ) := by
  intro hd
  obtain ⟨x,hx⟩ := outerBand_nonempty hr
  exact Set.disjoint_left.mp hd ⟨x,hx,rfl⟩ ⟨x,hx,rfl⟩

theorem no_self_disjoint_inner {Y : Type} (h : ℂ → Y) {s : ℂ} {ρ : ℝ}
    (hr : 0 < ρ) (hs : s ≠ 0) :
    ¬ Disjoint (h '' innerBand s ρ) (h '' innerBand s ρ) := by
  intro hd
  obtain ⟨x,hx⟩ := innerBand_nonempty hr hs
  exact Set.disjoint_left.mp hd ⟨x,hx,rfl⟩ ⟨x,hx,rfl⟩

private theorem inner_exchange {s x : ℂ} {ρ : ℝ} (hr : 0 < ρ) (hs : s ≠ 0)
    (hx : x ∈ innerBand s ρ) : s / x ∈ outerBand ρ := by
  change ‖s‖ / ρ < ‖x‖ ∧ ‖x‖ < 2 * ‖s‖ / ρ at hx
  have hxpos : 0 < ‖x‖ := (div_pos (norm_pos_iff.mpr hs) hr).trans hx.1
  change ρ / 2 < ‖s / x‖ ∧ ‖s / x‖ < ρ
  rw [norm_div]
  constructor
  · apply (lt_div_iff₀ hxpos).mpr
    have hh := (lt_div_iff₀ hr).mp hx.2
    nlinarith
  · apply (div_lt_iff₀ hxpos).mpr
    have hh := (div_lt_iff₀ hr).mp hx.1
    nlinarith

private theorem inner_of_exchange {s x : ℂ} {ρ : ℝ} (hr : 0 < ρ) (hs : s ≠ 0)
    (hx : x ∈ plumbAnn s ρ) (h : ρ / 2 < ‖s / x‖) : x ∈ innerBand s ρ := by
  have hxpos : 0 < ‖x‖ := (div_pos (norm_pos_iff.mpr hs) hr).trans hx.1
  refine ⟨hx.1, ?_⟩
  rw [norm_div] at h
  have hh := (lt_div_iff₀ hxpos).mp h
  apply (lt_div_iff₀ hr).mpr
  nlinarith

private theorem homeoImage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (A : Set X) (hA : IsOpen A) (hc : ContinuousOn f A)
    (hi : InjOn f A) (ho : ∀ U ⊆ A, IsOpen U → IsOpen (f '' U)) :
    Nonempty (A ≃ₜ (f '' A : Set Y)) := by
  let F : A → (f '' A : Set Y) := fun x => ⟨f x, ⟨x,x.property,rfl⟩⟩
  have hFi : Function.Injective F := by
    intro x y h
    apply Subtype.ext
    exact hi x.property y.property (congrArg Subtype.val h)
  have hFs : Function.Surjective F := by
    intro y
    obtain ⟨x,hx,he⟩ := y.property
    exact ⟨⟨x,hx⟩, Subtype.ext he⟩
  have hFc : Continuous F := hc.restrict.subtype_mk _
  have hFo : IsOpenMap F := by
    intro U hU
    have hU' : IsOpen (Subtype.val '' U : Set X) := hA.isOpenMap_subtype_val U hU
    have hsub : (Subtype.val '' U : Set X) ⊆ A := by
      rintro _ ⟨x,hx,rfl⟩
      exact x.property
    have hop := ho _ hsub hU'
    have heq : F '' U = Subtype.val ⁻¹' (f '' (Subtype.val '' U : Set X)) := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x,⟨x,hx,rfl⟩,rfl⟩
      · rintro ⟨z,⟨x,hx,rfl⟩,he⟩
        exact ⟨x,hx,Subtype.ext he⟩
    rw [heq]
    exact hop.preimage continuous_subtype_val
  let e := Equiv.ofBijective F ⟨hFi,hFs⟩
  refine ⟨e.toHomeomorph (fun U => ?_)⟩
  constructor
  · intro h
    have hh := hFo (e ⁻¹' U) h
    change IsOpen (e '' (e ⁻¹' U)) at hh
    rwa [Set.image_preimage_eq _ e.surjective] at hh
  · intro h
    exact h.preimage hFc

private theorem chartHomeoImage {X : Type*} [TopologicalSpace X]
    (u : PartialHomeomorph X ℂ) (A : Set ℂ) (hA : IsOpen A)
    (hT : A ⊆ u.target) : Nonempty (A ≃ₜ (u.symm '' A : Set X)) :=
  homeoImage u.symm A hA (u.symm.continuousOn.mono hT) (u.symm.injOn.mono hT)
    (fun U hU hu => u.symm.isOpen_image_of_subset_source hu (hU.trans hT))

set_option maxHeartbeats 2500000 in
theorem plumbing_decomposition :
∀ (X Y : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ω X] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y] (E : Type) [Fintype E]
    (u : E × Bool → PartialHomeomorph X ℂ) (ρ : ℝ) (s : E → ℂ) (f : X → Y) (h : E → ℂ → Y),
    0 < ρ →
    (∀ k, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (u k) (u k).source) →
    (∀ k, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (u k).symm (u k).target) →
    (∀ k, Metric.closedBall 0 ρ ⊆ (u k).target) →
    Pairwise (fun k k' => Disjoint ((u k).symm '' Metric.closedBall 0 ρ)
      ((u k').symm '' Metric.closedBall 0 ρ)) →
    (∀ e, s e ≠ 0) → (∀ e, ‖s e‖ < ρ ^ 2 / 4) →
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f (⋃ k, (u k).symm '' Metric.closedBall 0 (ρ / 2))ᶜ →
    Set.InjOn f (⋃ k, (u k).symm '' Metric.closedBall 0 (ρ / 2))ᶜ →
    (∀ U ⊆ (⋃ k, (u k).symm '' Metric.closedBall 0 (ρ / 2))ᶜ, IsOpen U → IsOpen (f '' U)) →
    (∀ e, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (h e) {x : ℂ | ‖s e‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ}) →
    (∀ e, Set.InjOn (h e) {x : ℂ | ‖s e‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ}) →
    (∀ e, ∀ U ⊆ {x : ℂ | ‖s e‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ}, IsOpen U → IsOpen (h e '' U)) →
    (∀ e x, ρ / 2 < ‖x‖ → ‖x‖ < ρ → h e x = f ((u (e, true)).symm x)) →
    (∀ e x, ρ / 2 < ‖x‖ → ‖x‖ < ρ → h e (s e / x) = f ((u (e, false)).symm x)) →
    f '' (⋃ k, (u k).symm '' Metric.closedBall 0 (ρ / 2))ᶜ ∪
      (⋃ e, h e '' {x : ℂ | ‖s e‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ}) = Set.univ →
    (∀ e x, ‖s e‖ / ρ < ‖x‖ → ‖x‖ ≤ ρ / 2 → ‖s e / x‖ ≤ ρ / 2 →
      h e x ∉ f '' (⋃ k, (u k).symm '' Metric.closedBall 0 (ρ / 2))ᶜ) →
    Pairwise (fun e e' => Disjoint (h e '' {x : ℂ | ‖s e‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ})
      (h e' '' {x : ℂ | ‖s e'‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ})) →
    IsOpen (cutSet u ρ) ∧
    (∀ k, IsOpen (diskSet u ρ k)) ∧
    Pairwise (fun k k' => Disjoint (diskSet u ρ k) (diskSet u ρ k')) ∧
    cutSet u ρ ∪ (⋃ k, diskSet u ρ k) = Set.univ ∧
    (∀ k, cutSet u ρ ∩ diskSet u ρ k = (u k).symm '' outerBand ρ) ∧
    (∀ k, Nonempty (Homeomorph ↥(outerBand ρ) ↥(cutSet u ρ ∩ diskSet u ρ k))) ∧
    (∀ k, Nonempty (Homeomorph ↥(Metric.ball (0 : ℂ) ρ) ↥(diskSet u ρ k))) ∧
    IsOpen (f '' cutSet u ρ) ∧
    Nonempty (Homeomorph ↥(cutSet u ρ) ↥(f '' cutSet u ρ)) ∧
    (∀ e, IsOpen (h e '' plumbAnn (s e) ρ) ∧
      Nonempty (Homeomorph ↥(plumbAnn (s e) ρ) ↥(h e '' plumbAnn (s e) ρ))) ∧
    (∀ e, (f '' cutSet u ρ) ∩ (h e '' plumbAnn (s e) ρ) =
      (h e '' outerBand ρ) ∪ (h e '' innerBand (s e) ρ)) ∧
    (∀ e, IsOpen (h e '' outerBand ρ) ∧ IsOpen (h e '' innerBand (s e) ρ)) ∧
    (∀ e, Nonempty (Homeomorph ↥(outerBand ρ) ↥(h e '' outerBand ρ)) ∧
      Nonempty (Homeomorph ↥(innerBand (s e) ρ) ↥(h e '' innerBand (s e) ρ))) ∧
    (Pairwise (fun e e' => Disjoint (h e '' outerBand ρ) (h e' '' outerBand ρ))) ∧
    (Pairwise (fun e e' => Disjoint (h e '' innerBand (s e) ρ) (h e' '' innerBand (s e') ρ))) ∧
    (∀ e e', Disjoint (h e '' outerBand ρ) (h e' '' innerBand (s e') ρ)) := by
  classical
  intro X Y _ _ _ _ _ _ _ _ _ _ E _ u ρ s f h hρ hu huinv hcap hpair hs hsρ hf hfi hfopen
    hh hhi hhopen houter hinner hcover hmiddle hpairAnn
  let W := cutSet u ρ
  let D := diskSet u ρ
  have hhalf : ρ / 2 < ρ := by linarith
  have hbsub (k : E × Bool) : ball (0 : ℂ) ρ ⊆ (u k).target :=
    Metric.ball_subset_closedBall.trans (hcap k)
  have hsmsub (k : E × Bool) : closedBall (0 : ℂ) (ρ/2) ⊆ (u k).target :=
    (Metric.closedBall_subset_ball hhalf).trans (hbsub k)
  have hW : IsOpen W := by
    have hcompact : IsCompact (⋃ k : E × Bool, (u k).symm '' closedBall 0 (ρ / 2)) :=
      isCompact_iUnion (fun k => (isCompact_closedBall _ _).image_of_continuousOn
        ((u k).symm.continuousOn.mono (hsmsub k)))
    exact hcompact.isClosed.isOpen_compl
  have hD (k : E × Bool) : IsOpen (D k) :=
    (u k).symm.isOpen_image_of_subset_source Metric.isOpen_ball (hbsub k)
  have hDcap (k : E × Bool) : D k ⊆ (u k).symm '' closedBall 0 ρ :=
    Set.image_mono Metric.ball_subset_closedBall
  have hSmallCap (k : E × Bool) : (u k).symm '' closedBall 0 (ρ/2) ⊆ D k :=
    Set.image_mono (Metric.closedBall_subset_ball hhalf)
  have hDp : Pairwise (fun k k' => Disjoint (D k) (D k')) := by
    intro k k' hne
    exact (hpair hne).mono (hDcap k) (hDcap k')
  have hcoverX : W ∪ ⋃ k, D k = univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : x ∈ W
    · exact Or.inl hx
    · refine Or.inr (Set.mem_iUnion.mpr ?_)
      change ¬ ¬ x ∈ ⋃ k, (u k).symm '' closedBall 0 (ρ / 2) at hx
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (not_not.mp hx)
      exact ⟨k,hSmallCap k hk⟩
  have hOuterD (k : E × Bool) : W ∩ D k = (u k).symm '' outerBand ρ := by
    ext x
    constructor
    · rintro ⟨hxW, z,hz,rfl⟩
      refine ⟨z,?_,rfl⟩
      have hzNorm : ‖z‖ < ρ := by
        simpa [Metric.mem_ball, dist_zero_right] using hz
      refine ⟨?_,hzNorm⟩
      by_contra hbad
      apply hxW
      apply Set.mem_iUnion.mpr
      refine ⟨k,z,?_,rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using le_of_not_gt hbad
    · rintro ⟨z,hz,rfl⟩
      have hzBall : z ∈ ball (0 : ℂ) ρ := by
        simpa [Metric.mem_ball, dist_zero_right] using hz.2
      refine ⟨?_,⟨z,hzBall,rfl⟩⟩
      intro hbad
      obtain ⟨k',w,hw,heq⟩ := Set.mem_iUnion.mp hbad
      by_cases hkk : k' = k
      · subst k'
        have hwz := (u k).symm.injOn (hsmsub k hw) (hbsub k hzBall) heq
        have hsmall : ‖w‖ ≤ ρ / 2 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hw
        rw [hwz] at hsmall
        exact (not_le_of_gt hz.1) hsmall
      · have h1 : (u k).symm z ∈ D k := ⟨z,hzBall,rfl⟩
        have h2 : (u k).symm z ∈ D k' := hSmallCap k' ⟨w,hw,heq⟩
        exact Set.disjoint_left.mp (hDp (Ne.symm hkk)) h1 h2
  have hOuterSub (k : E × Bool) : outerBand ρ ⊆ (u k).target := by
    intro z hz
    apply hbsub k
    simpa [Metric.mem_ball, dist_zero_right] using hz.2
  have hOuterHomeo (k : E × Bool) : Nonempty (↥(outerBand ρ) ≃ₜ ↥(W ∩ D k)) := by
    rw [hOuterD k]
    exact chartHomeoImage (u k) _ (outerBand_open ρ) (hOuterSub k)
  have hDHomeo (k : E × Bool) : Nonempty (↥(ball (0 : ℂ) ρ) ≃ₜ ↥(D k)) :=
    chartHomeoImage (u k) _ Metric.isOpen_ball (hbsub k)
  have hfO : IsOpen (f '' W) := hfopen W Subset.rfl hW
  have hfHomeo : Nonempty (W ≃ₜ (f '' W : Set Y)) :=
    homeoImage f W hW hf.continuousOn hfi hfopen
  have hAnnO (e : E) : IsOpen (h e '' plumbAnn (s e) ρ) :=
    hhopen e _ Subset.rfl (plumbAnn_open _ _)
  have hAnnHomeo (e : E) : Nonempty (↥(plumbAnn (s e) ρ) ≃ₜ ↥(h e '' plumbAnn (s e) ρ)) :=
    homeoImage (h e) _ (plumbAnn_open _ _) (hh e).continuousOn (hhi e) (hhopen e)
  have hOuterAnn (e : E) : outerBand ρ ⊆ plumbAnn (s e) ρ :=
    outer_subset_ann hρ (hsρ e)
  have hInnerAnn (e : E) : innerBand (s e) ρ ⊆ plumbAnn (s e) ρ :=
    inner_subset_ann hρ (hsρ e)
  have hOuterInW (k : E × Bool) {z : ℂ} (hz : z ∈ outerBand ρ) :
      (u k).symm z ∈ W := by
    have he : (u k).symm z ∈ (u k).symm '' outerBand ρ := ⟨z,hz,rfl⟩
    rw [← hOuterD k] at he
    exact he.1
  have hIntersect (e : E) : (f '' W) ∩ (h e '' plumbAnn (s e) ρ) =
      (h e '' outerBand ρ) ∪ (h e '' innerBand (s e) ρ) := by
    ext y
    constructor
    · rintro ⟨hyW,x,hx,rfl⟩
      by_cases hout : ρ / 2 < ‖x‖
      · exact Or.inl ⟨x,⟨hout,hx.2⟩,rfl⟩
      · by_cases hin : ρ / 2 < ‖s e / x‖
        · exact Or.inr ⟨x,inner_of_exchange hρ (hs e) hx hin,rfl⟩
        · exact (hmiddle e x hx.1 (le_of_not_gt hout) (le_of_not_gt hin) hyW).elim
    · rintro (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩)
      · refine ⟨?_,⟨x,hOuterAnn e hx,rfl⟩⟩
        exact ⟨(u (e,true)).symm x,hOuterInW (e,true) hx,(houter e x hx.1 hx.2).symm⟩
      · refine ⟨?_,⟨x,hInnerAnn e hx,rfl⟩⟩
        have hex := inner_exchange hρ (hs e) hx
        have hx0 : x ≠ 0 := norm_pos_iff.mp ((div_pos (norm_pos_iff.mpr (hs e)) hρ).trans hx.1)
        have hinv : s e / (s e / x) = x := by
          field_simp [hs e, hx0]
        refine ⟨(u (e,false)).symm (s e / x),hOuterInW (e,false) hex,?_⟩
        have h' := hinner e (s e / x) hex.1 hex.2
        rw [hinv] at h'
        exact h'.symm
  have hOuterO (e : E) : IsOpen (h e '' outerBand ρ) :=
    hhopen e _ (hOuterAnn e) (outerBand_open ρ)
  have hInnerO (e : E) : IsOpen (h e '' innerBand (s e) ρ) :=
    hhopen e _ (hInnerAnn e) (innerBand_open _ _)
  have hOuterImageHomeo (e : E) : Nonempty (↥(outerBand ρ) ≃ₜ ↥(h e '' outerBand ρ)) :=
    homeoImage (h e) _ (outerBand_open ρ) ((hh e).continuousOn.mono (hOuterAnn e))
      ((hhi e).mono (hOuterAnn e))
      (fun U hU hu => hhopen e U (hU.trans (hOuterAnn e)) hu)
  have hInnerImageHomeo (e : E) : Nonempty (↥(innerBand (s e) ρ) ≃ₜ ↥(h e '' innerBand (s e) ρ)) :=
    homeoImage (h e) _ (innerBand_open _ _) ((hh e).continuousOn.mono (hInnerAnn e))
      ((hhi e).mono (hInnerAnn e))
      (fun U hU hu => hhopen e U (hU.trans (hInnerAnn e)) hu)
  have hOutDisj : Pairwise (fun e e' => Disjoint (h e '' outerBand ρ) (h e' '' outerBand ρ)) := by
    intro e e' hne
    exact (hpairAnn hne).mono (Set.image_mono (hOuterAnn e)) (Set.image_mono (hOuterAnn e'))
  have hInDisj : Pairwise (fun e e' => Disjoint (h e '' innerBand (s e) ρ) (h e' '' innerBand (s e') ρ)) := by
    intro e e' hne
    exact (hpairAnn hne).mono (Set.image_mono (hInnerAnn e)) (Set.image_mono (hInnerAnn e'))
  have hCross (e e' : E) : Disjoint (h e '' outerBand ρ) (h e' '' innerBand (s e') ρ) := by
    by_cases he : e = e'
    · subst e'
      rw [Set.disjoint_left]
      rintro y ⟨x,hx,rfl⟩ ⟨z,hz,heq⟩
      have hzx := hhi e (hInnerAnn e hz) (hOuterAnn e hx) heq
      exact Set.disjoint_left.mp (bands_disjoint hρ (hsρ e)) hx (hzx ▸ hz)
    · exact (hpairAnn he).mono (Set.image_mono (hOuterAnn e)) (Set.image_mono (hInnerAnn e'))
  exact ⟨hW,hD,hDp,hcoverX,hOuterD,hOuterHomeo,hDHomeo,hfO,hfHomeo,
    fun e => ⟨hAnnO e,hAnnHomeo e⟩,hIntersect,fun e => ⟨hOuterO e,hInnerO e⟩,
    fun e => ⟨hOuterImageHomeo e,hInnerImageHomeo e⟩,hOutDisj,hInDisj,hCross⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Setup
end
