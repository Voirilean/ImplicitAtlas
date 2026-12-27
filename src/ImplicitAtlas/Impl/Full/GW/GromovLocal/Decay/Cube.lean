import Mathlib

/-! Pull-backs of a closed two-form along smooth maps, and the area of the cone over a loop. -/

noncomputable section
open Set MeasureTheory Metric Filter
open scoped ContDiff Topology Real

namespace ImplicitAtlas.Impl.Full.GW.GromovLocal.Decay

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The pull-back of the two-form `β` along `Φ`, on two constant directions. -/
def pull (β : E → E →L[ℝ] E →L[ℝ] ℝ) (Φ : P → E) (a b p : P) : ℝ :=
  β (Φ p) (fderiv ℝ Φ p a) (fderiv ℝ Φ p b)

/-- A smooth closed two-form on an open set of the model space. -/
structure ClosedTwoForm (β : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E) : Prop where
  isOpen : IsOpen U
  smooth : ContDiffOn ℝ ∞ β U
  skew : ∀ y ∈ U, ∀ v w, β y v w = -β y w v
  closed : ∀ y ∈ U, ∀ u v w,
    fderiv ℝ β y u v w + fderiv ℝ β y v w u + fderiv ℝ β y w u v = 0

variable {β : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {Φ : P → E} {O : Set P}

theorem contDiffOn_pull (hβ : ContDiffOn ℝ ∞ β U) (hO : IsOpen O) (hΦ : ContDiffOn ℝ ∞ Φ O)
    (hU : MapsTo Φ O U) (a b : P) : ContDiffOn ℝ ∞ (pull β Φ a b) O := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ Φ) O := hΦ.fderiv_of_isOpen hO (by norm_cast)
  exact ((hβ.comp hΦ hU).clm_apply (hD.clm_apply contDiffOn_const)).clm_apply
    (hD.clm_apply contDiffOn_const)

theorem pull_swap (hβ : ClosedTwoForm β U) {p : P} (hp : Φ p ∈ U) (a b : P) :
    pull β Φ a b p = -pull β Φ b a p := hβ.skew _ hp _ _

/-- The pull-back of a closed two-form is closed. -/
theorem pull_cyclic (hβ : ClosedTwoForm β U) (hO : IsOpen O) (hΦ : ContDiffOn ℝ ∞ Φ O)
    (hU : MapsTo Φ O U) {p : P} (hp : p ∈ O) (a b c : P) :
    fderiv ℝ (pull β Φ b c) p a + fderiv ℝ (pull β Φ c a) p b +
      fderiv ℝ (pull β Φ a b) p c = 0 := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ Φ) O := hΦ.fderiv_of_isOpen hO (by norm_cast)
  have hDp : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) p) p :=
    ((hD.contDiffAt (hO.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
  have hsym : ∀ v w, fderiv ℝ (fderiv ℝ Φ) p v w = fderiv ℝ (fderiv ℝ Φ) p w v := by
    refine second_derivative_symmetric_of_eventually (f := Φ) ?_ hDp
    filter_upwards [hO.mem_nhds hp] with q hq
    exact ((hΦ.contDiffAt (hO.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt
  have hΦp : HasFDerivAt Φ (fderiv ℝ Φ p) p :=
    ((hΦ.contDiffAt (hO.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
  have hβp : HasFDerivAt β (fderiv ℝ β (Φ p)) (Φ p) :=
    ((hβ.smooth.contDiffAt (hβ.isOpen.mem_nhds (hU hp))).differentiableAt
      (by norm_num)).hasFDerivAt
  have hβΦ : HasFDerivAt (β ∘ Φ) ((fderiv ℝ β (Φ p)).comp (fderiv ℝ Φ p)) p :=
    HasFDerivAt.comp (𝕜 := ℝ) (g := β) (f := Φ) p hβp hΦp
  have hv : ∀ v : P, HasFDerivAt (fun q => fderiv ℝ Φ q v)
      ((ContinuousLinearMap.apply ℝ E v).comp (fderiv ℝ (fderiv ℝ Φ) p)) p := fun v =>
    (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp p hDp
  have key : ∀ a b c : P, fderiv ℝ (pull β Φ b c) p a =
      fderiv ℝ β (Φ p) (fderiv ℝ Φ p a) (fderiv ℝ Φ p b) (fderiv ℝ Φ p c) +
      β (Φ p) (fderiv ℝ (fderiv ℝ Φ) p a b) (fderiv ℝ Φ p c) +
      β (Φ p) (fderiv ℝ Φ p b) (fderiv ℝ (fderiv ℝ Φ) p a c) := by
    intro a b c
    have h := (hβΦ.clm_apply (hv b)).clm_apply (hv c)
    have e : fderiv ℝ (pull β Φ b c) p = _ := h.fderiv
    rw [e]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply, Function.comp_apply]
    abel
  rw [key a b c, key b c a, key c a b]
  have h0 := hβ.closed (Φ p) (hU hp) (fderiv ℝ Φ p a) (fderiv ℝ Φ p b) (fderiv ℝ Φ p c)
  have s := hβ.skew (Φ p) (hU hp)
  rw [hsym b a, hsym c a, hsym c b,
    s (fderiv ℝ Φ p b) (fderiv ℝ (fderiv ℝ Φ) p a c),
    s (fderiv ℝ Φ p c) (fderiv ℝ (fderiv ℝ Φ) p a b),
    s (fderiv ℝ Φ p a) (fderiv ℝ (fderiv ℝ Φ) p b c)]
  linarith

/-- Differentiation of an integral over a compact set. -/
theorem hasDerivAt_setIntegral {K : Set (ℝ × ℝ)} (hK : IsCompact K) {g g' : ℝ → ℝ × ℝ → ℝ}
    {x0 : ℝ} {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W) (hmem : ∀ y ∈ K, (x0, y) ∈ W)
    (hg : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => g p.1 p.2) W)
    (hg' : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => g' p.1 p.2) W)
    (hd : ∀ x y, (x, y) ∈ W → HasDerivAt (fun x => g x y) (g' x y) x) :
    HasDerivAt (fun x => ∫ y in K, g x y) (∫ y in K, g' x0 y) x0 := by
  have hc : IsCompact (({x0} : Set ℝ) ×ˢ K) := isCompact_singleton.prod hK
  obtain ⟨δ, hδ, hsub⟩ := hc.exists_cthickening_subset_open hW
    (fun p hp => by
      obtain ⟨h1, h2⟩ := hp
      have h1' : p.1 = x0 := h1
      have : p = (x0, p.2) := Prod.ext h1' rfl
      rw [this]
      exact hmem _ h2)
  have hbox : ∀ x ∈ closedBall x0 δ, ∀ y ∈ K, (x, y) ∈ W := by
    intro x hx y hy
    apply hsub
    refine mem_cthickening_of_dist_le (x, y) (x0, y) δ _ ⟨rfl, hy⟩ ?_
    rw [Prod.dist_eq, dist_self]
    exact max_le hx hδ.le
  have hsect : ∀ x ∈ closedBall x0 δ, ∀ h : ℝ → ℝ × ℝ → ℝ,
      ContinuousOn (fun p : ℝ × (ℝ × ℝ) => h p.1 p.2) W → ContinuousOn (h x) K := by
    intro x hx h hh
    exact hh.comp (continuous_const.prod_mk continuous_id).continuousOn
      (fun y hy => hbox x hx y hy)
  have hcpt : IsCompact (closedBall x0 δ ×ˢ K) := (isCompact_closedBall x0 δ).prod hK
  obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn
    (hg'.mono fun p hp => hbox p.1 hp.1 p.2 hp.2)
  have hx0 : x0 ∈ closedBall x0 δ := mem_closedBall_self hδ.le
  have hfin : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict K)
    (F := g) (F' := g') (bound := fun _ => M) hδ ?_ ?_ ?_ ?_ (integrable_const M) ?_).2
  · filter_upwards [closedBall_mem_nhds x0 hδ] with x hx
    exact (hsect x hx g hg).aestronglyMeasurable hK.measurableSet
  · exact (hsect x0 hx0 g hg).integrableOn_compact hK
  · exact (hsect x0 hx0 g' hg').aestronglyMeasurable hK.measurableSet
  · refine (ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun y hy x hx => ?_)
    exact hM (x, y) ⟨ball_subset_closedBall hx, hy⟩
  · refine (ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun y hy x hx => ?_)
    exact hd x y (hbox x (ball_subset_closedBall hx) y hy)

/-- The cone over the family of loops `V`, with apex at the base point `t = -π`. -/
def cone (V : ℝ × ℝ → E) (q : ℝ × ℝ × ℝ) : E :=
  V (q.1, -π) + q.2.1 • (V (q.1, q.2.2) - V (q.1, -π))

/-- The parameters `(t, τ)` of the cone. -/
def box : Set (ℝ × ℝ) := Icc (-π) π ×ˢ Icc (0 : ℝ) 1

theorem isCompact_box : IsCompact box := isCompact_Icc.prod isCompact_Icc

/-- The integrand of the area of the cone. -/
def density (β : E → E →L[ℝ] E →L[ℝ] ℝ) (V : ℝ × ℝ → E) (s : ℝ) (y : ℝ × ℝ) : ℝ :=
  pull β (cone V) (0, 1, 0) (0, 0, 1) (s, y.2, y.1)

/-- The area of the cone over the loop `V (s, ·)`. -/
def coneArea (β : E → E →L[ℝ] E →L[ℝ] ℝ) (V : ℝ × ℝ → E) (s : ℝ) : ℝ :=
  ∫ y in box, density β V s y

section Family

variable {V : ℝ × ℝ → E} {J : Set ℝ}

theorem contDiffOn_cone (hV : ContDiffOn ℝ ∞ V (J ×ˢ univ)) :
    ContDiffOn ℝ ∞ (cone V) (J ×ˢ univ) := by
  have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => V (q.1, -π)) (J ×ˢ univ) :=
    hV.comp (contDiff_fst.prod contDiff_const).contDiffOn
      (fun q hq => ⟨hq.1, mem_univ _⟩)
  have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => V (q.1, q.2.2)) (J ×ˢ univ) :=
    hV.comp (contDiff_fst.prod (contDiff_snd.comp contDiff_snd)).contDiffOn
      (fun q hq => ⟨hq.1, mem_univ _⟩)
  exact h1.add ((contDiff_fst.comp contDiff_snd).contDiffOn.smul (h2.sub h1))

/-- The partial derivatives of the cone. -/
theorem fderiv_cone (hJ : IsOpen J) (hV : ContDiffOn ℝ ∞ V (J ×ˢ univ)) {s : ℝ} (hs : s ∈ J)
    (τ t : ℝ) :
    fderiv ℝ (cone V) (s, τ, t) (0, 1, 0) = V (s, t) - V (s, -π) ∧
      fderiv ℝ (cone V) (s, τ, t) (0, 0, 1) = τ • fderiv ℝ V (s, t) (0, 1) ∧
      (τ = 1 → fderiv ℝ (cone V) (s, τ, t) (1, 0, 0) = fderiv ℝ V (s, t) (1, 0)) := by
  have hopen : IsOpen (J ×ˢ (univ : Set (ℝ × ℝ))) := hJ.prod isOpen_univ
  have hc : HasFDerivAt (cone V) (fderiv ℝ (cone V) (s, τ, t)) (s, τ, t) :=
    (((contDiffOn_cone hV).contDiffAt (hopen.mem_nhds ⟨hs, mem_univ _⟩)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hVd : ∀ t' : ℝ, HasFDerivAt V (fderiv ℝ V (s, t')) (s, t') := fun t' =>
    ((hV.contDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨hs, mem_univ _⟩)).differentiableAt
      (by norm_num)).hasFDerivAt
  refine ⟨?_, ?_, ?_⟩
  · have hl : HasDerivAt (fun x : ℝ => ((s, x, t) : ℝ × ℝ × ℝ)) (0, 1, 0) τ :=
      (hasDerivAt_const τ s).prod ((hasDerivAt_id τ).prod (hasDerivAt_const τ t))
    have h1 := hc.comp_hasDerivAt τ hl
    have h2 : HasDerivAt (fun x : ℝ => cone V (s, x, t))
        ((1 : ℝ) • (V (s, t) - V (s, -π))) τ :=
      ((hasDerivAt_id τ).smul_const (V (s, t) - V (s, -π))).const_add (V (s, -π))
    rw [one_smul] at h2
    exact h1.unique h2
  · have hl : HasDerivAt (fun x : ℝ => ((s, τ, x) : ℝ × ℝ × ℝ)) (0, 0, 1) t :=
      (hasDerivAt_const t s).prod ((hasDerivAt_const t τ).prod (hasDerivAt_id t))
    have h1 := hc.comp_hasDerivAt t hl
    have hlt : HasDerivAt (fun x : ℝ => ((s, x) : ℝ × ℝ)) (0, 1) t :=
      (hasDerivAt_const t s).prod (hasDerivAt_id t)
    have h2 : HasDerivAt (fun x : ℝ => cone V (s, τ, x)) (τ • fderiv ℝ V (s, t) (0, 1)) t :=
      ((((hVd t).comp_hasDerivAt t hlt).sub_const (V (s, -π))).const_smul τ).const_add
        (V (s, -π))
    exact h1.unique h2
  · intro hτ
    subst hτ
    have hl : HasDerivAt (fun x : ℝ => ((x, 1, t) : ℝ × ℝ × ℝ)) (1, 0, 0) s :=
      (hasDerivAt_id s).prod ((hasDerivAt_const s (1 : ℝ)).prod (hasDerivAt_const s t))
    have h1 := hc.comp_hasDerivAt s hl
    have hls : HasDerivAt (fun x : ℝ => ((x, t) : ℝ × ℝ)) (1, 0) s :=
      (hasDerivAt_id s).prod (hasDerivAt_const s t)
    have h2 : HasDerivAt (fun x : ℝ => cone V (x, 1, t)) (fderiv ℝ V (s, t) (1, 0)) s := by
      have he : (fun x : ℝ => cone V (x, 1, t)) = fun x => V (x, t) := by
        funext x
        simp [cone]
      rw [he]
      exact (hVd t).comp_hasDerivAt s hls
    exact h1.unique h2

/-- The derivative of the cone area is the flux of the two-form through the loop. -/
theorem hasDerivAt_coneArea (hβ : ClosedTwoForm β U) {B : Set E} (hB : IsOpen B)
    (hBc : Convex ℝ B) (hBU : B ⊆ U) (hJ : IsOpen J) (hV : ContDiffOn ℝ ∞ V (J ×ˢ univ))
    (hper : ∀ s t, V (s, t + 2 * π) = V (s, t)) (hVB : ∀ s ∈ J, ∀ t, V (s, t) ∈ B)
    {s0 : ℝ} (hs : s0 ∈ J) :
    HasDerivAt (coneArea β V)
      (∫ t in Icc (-π) π, pull β V (1, 0) (0, 1) (s0, t)) s0 := by
  have hC : ContDiffOn ℝ ∞ (cone V) (J ×ˢ univ) := contDiffOn_cone hV
  set W : Set (ℝ × ℝ × ℝ) := (J ×ˢ univ) ∩ cone V ⁻¹' B with hWdef
  have hW : IsOpen W := hC.continuousOn.isOpen_inter_preimage (hJ.prod isOpen_univ) hB
  have hCW : ContDiffOn ℝ ∞ (cone V) W := hC.mono inter_subset_left
  have hWU : MapsTo (cone V) W U := fun q hq => hBU hq.2
  have hWmem : ∀ s ∈ J, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t, (s, τ, t) ∈ W := by
    intro s hsJ τ hτ t
    refine ⟨⟨hsJ, mem_univ _⟩, ?_⟩
    have h := hBc (hVB s hsJ (-π)) (hVB s hsJ t) (sub_nonneg.2 hτ.2) hτ.1 (by ring)
    show cone V (s, τ, t) ∈ B
    have e : cone V (s, τ, t) = (1 - τ) • V (s, -π) + τ • V (s, t) := by
      simp only [cone]
      module
    rw [e]
    exact h
  have hg := contDiffOn_pull hβ.smooth hW hCW hWU
  have hdg : ∀ a b : ℝ × ℝ × ℝ, ContinuousOn (fun q => fderiv ℝ (pull β (cone V) a b) q) W :=
    fun a b => ((hg a b).fderiv_of_isOpen (m := ∞) hW (by norm_cast)).continuousOn
  have hdiff : ∀ a b : ℝ × ℝ × ℝ, ∀ q ∈ W,
      HasFDerivAt (pull β (cone V) a b) (fderiv ℝ (pull β (cone V) a b) q) q := fun a b q hq =>
    (((hg a b).contDiffAt (hW.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt
  -- differentiate under the integral sign
  let R : ℝ × (ℝ × ℝ) → ℝ × ℝ × ℝ := fun p => (p.1, p.2.2, p.2.1)
  have hR : Continuous R :=
    continuous_fst.prod_mk ((continuous_snd.comp continuous_snd).prod_mk
      (continuous_fst.comp continuous_snd))
  have hmem : ∀ y ∈ box, (s0, y) ∈ R ⁻¹' W := fun y hy => hWmem s0 hs y.2 hy.2 y.1
  have main := hasDerivAt_setIntegral isCompact_box
    (g := fun s y => pull β (cone V) (0, 1, 0) (0, 0, 1) (s, y.2, y.1))
    (g' := fun s y => fderiv ℝ (pull β (cone V) (0, 1, 0) (0, 0, 1)) (s, y.2, y.1) (1, 0, 0))
    (x0 := s0) (W := R ⁻¹' W) (hW.preimage hR) hmem
    ((hg _ _).continuousOn.comp hR.continuousOn (fun p hp => hp))
    (((hdg _ _).clm_apply continuousOn_const).comp hR.continuousOn (fun p hp => hp))
    (fun x y hxy => by
      have hl : HasDerivAt (fun x : ℝ => ((x, y.2, y.1) : ℝ × ℝ × ℝ)) (1, 0, 0) x :=
        (hasDerivAt_id x).prod ((hasDerivAt_const x y.2).prod (hasDerivAt_const x y.1))
      exact (hdiff _ _ (x, y.2, y.1) hxy).comp_hasDerivAt x hl)
  refine main.congr_deriv ?_
  -- use that the pulled back form is closed
  set es : ℝ × ℝ × ℝ := (1, 0, 0) with hes
  set eτ : ℝ × ℝ × ℝ := (0, 1, 0) with heτ
  set et : ℝ × ℝ × ℝ := (0, 0, 1) with het
  let G : ℝ × ℝ → ℝ := fun y => fderiv ℝ (pull β (cone V) et es) (s0, y.2, y.1) eτ
  let H : ℝ × ℝ → ℝ := fun y => fderiv ℝ (pull β (cone V) es eτ) (s0, y.2, y.1) et
  have hS : Continuous fun y : ℝ × ℝ => ((s0, y.2, y.1) : ℝ × ℝ × ℝ) :=
    continuous_const.prod_mk (continuous_snd.prod_mk continuous_fst)
  have hmaps : MapsTo (fun y : ℝ × ℝ => ((s0, y.2, y.1) : ℝ × ℝ × ℝ)) box W :=
    fun y hy => hWmem s0 hs y.2 hy.2 y.1
  have hGc : ContinuousOn G box :=
    ((hdg _ _).clm_apply continuousOn_const).comp hS.continuousOn hmaps
  have hHc : ContinuousOn H box :=
    ((hdg _ _).clm_apply continuousOn_const).comp hS.continuousOn hmaps
  have hGi : IntegrableOn G box := hGc.integrableOn_compact isCompact_box
  have hHi : IntegrableOn H box := hHc.integrableOn_compact isCompact_box
  have hsum : (∫ y in box, fderiv ℝ (pull β (cone V) eτ et) (s0, y.2, y.1) es) =
      -(∫ y in box, G y) - ∫ y in box, H y := by
    have hs : (∫ y in box, (-G y - H y)) = -(∫ y in box, G y) - ∫ y in box, H y := by
      have h := integral_sub (μ := volume.restrict box) (f := fun y => -G y) (g := H)
        hGi.neg hHi
      rwa [integral_neg] at h
    rw [← hs]
    refine setIntegral_congr_fun isCompact_box.measurableSet fun y hy => ?_
    have h := pull_cyclic hβ hW hCW hWU (hmaps hy) es eτ et
    show _ = -G y - H y
    linarith
  rw [hsum]
  have hprod : volume.restrict box =
      (volume.restrict (Icc (-π) π)).prod (volume.restrict (Icc (0 : ℝ) 1)) := by
    rw [box, Measure.volume_eq_prod, Measure.prod_restrict]
  have hGint : Integrable G
      ((volume.restrict (Icc (-π) π)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [← hprod]
    exact hGi
  have hHint : Integrable H
      ((volume.restrict (Icc (-π) π)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [← hprod]
    exact hHi
  have hftc : ∀ a b : ℝ, a ≤ b → ∀ f f' : ℝ → ℝ, (∀ x ∈ Icc a b, HasDerivAt f (f' x) x) →
      ContinuousOn f' (Icc a b) → ∫ x in Icc a b, f' x = f b - f a := by
    intro a b hab f f' hf hf'
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => ?_) ?_
    · rw [uIcc_of_le hab] at hx
      exact hf x hx
    · exact hf'.intervalIntegrable_of_Icc hab
  -- the `τ` derivative
  have hG : (∫ y in box, G y) =
      ∫ t in Icc (-π) π, pull β (cone V) et es (s0, 1, t) := by
    rw [hprod, integral_prod _ hGint]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    have h := hftc 0 1 zero_le_one (fun τ => pull β (cone V) et es (s0, τ, t))
      (fun τ => G (t, τ)) (fun τ hτ => by
        have hl : HasDerivAt (fun x : ℝ => ((s0, x, t) : ℝ × ℝ × ℝ)) eτ τ :=
          (hasDerivAt_const τ s0).prod ((hasDerivAt_id τ).prod (hasDerivAt_const τ t))
        exact (hdiff _ _ (s0, τ, t) (hWmem s0 hs τ hτ t)).comp_hasDerivAt τ hl)
      (hGc.comp (continuous_const.prod_mk continuous_id).continuousOn
        (fun τ hτ => ⟨ht, hτ⟩))
    have h0 : pull β (cone V) et es (s0, 0, t) = 0 := by
      have h1 := (fderiv_cone hJ hV hs 0 t).2.1
      rw [zero_smul] at h1
      simp only [pull, het, h1, map_zero, ContinuousLinearMap.zero_apply]
    refine h.trans ?_
    simp only [h0, sub_zero]
  -- the `t` derivative integrates to zero by periodicity
  have hH : (∫ y in box, H y) = 0 := by
    rw [hprod, integral_prod_symm _ hHint]
    refine (setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_Icc fun τ hτ => ?_).trans
      (by simp)
    have hπ : -π ≤ π := by linarith [Real.pi_pos]
    have h := hftc (-π) π hπ (fun t => pull β (cone V) es eτ (s0, τ, t))
      (fun t => H (t, τ)) (fun t _ => by
        have hl : HasDerivAt (fun x : ℝ => ((s0, τ, x) : ℝ × ℝ × ℝ)) et t :=
          (hasDerivAt_const t s0).prod ((hasDerivAt_const t τ).prod (hasDerivAt_id t))
        exact (hdiff _ _ (s0, τ, t) (hWmem s0 hs τ hτ t)).comp_hasDerivAt t hl)
      (hHc.comp (continuous_id.prod_mk continuous_const).continuousOn
        (fun t ht => ⟨ht, hτ⟩))
    have hperiod : pull β (cone V) es eτ (s0, τ, π) = pull β (cone V) es eτ (s0, τ, -π) := by
      have hshift : (fun q : ℝ × ℝ × ℝ => cone V (q + (0, 0, 2 * π))) = cone V := by
        funext q
        simp only [cone, Prod.fst_add, Prod.snd_add, add_zero]
        rw [hper]
      have hfd : fderiv ℝ (cone V) (s0, τ, π) = fderiv ℝ (cone V) (s0, τ, -π) := by
        have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := cone V) (x := (s0, τ, -π))
          (0, 0, 2 * π)
        rw [hshift] at h1
        have e : ((s0, τ, -π) : ℝ × ℝ × ℝ) + (0, 0, 2 * π) = (s0, τ, π) := by
          simp only [Prod.mk_add_mk, add_zero]
          congr 2
          ring
        rw [e] at h1
        exact h1.symm
      have hval : cone V (s0, τ, π) = cone V (s0, τ, -π) := by
        have h1 := congrFun hshift (s0, τ, -π)
        have e : ((s0, τ, -π) : ℝ × ℝ × ℝ) + (0, 0, 2 * π) = (s0, τ, π) := by
          simp only [Prod.mk_add_mk, add_zero]
          congr 2
          ring
        rw [e] at h1
        exact h1
      simp only [pull, hfd, hval]
    refine h.trans ?_
    simp only [hperiod, sub_self]
  rw [hG, hH, sub_zero, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  have hw : (s0, (1 : ℝ), t) ∈ W := hWmem s0 hs 1 ⟨zero_le_one, le_rfl⟩ t
  show -pull β (cone V) et es (s0, 1, t) = pull β V (1, 0) (0, 1) (s0, t)
  rw [pull_swap hβ (hWU hw), neg_neg]
  have h := fderiv_cone hJ hV hs 1 t
  have hv : cone V (s0, 1, t) = V (s0, t) := by simp [cone]
  simp only [pull, hes, het, hv, h.2.2 rfl, h.2.1, one_smul]

end Family

end ImplicitAtlas.Impl.Full.GW.GromovLocal.Decay

end
