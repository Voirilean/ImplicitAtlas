import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Gluing.Model.Warp

/-!
# The warped atlases

On a compact Riemann surface `N` with chosen points `p i` we keep the topology of the product
`B × N` and change only the complex structure: inside the disc around `p i` the coordinate is
`W a (t i) (z − z(p i))`.  On the overlap with the outer region this is the root of
`w + t i / w = z − z(p i)`, so both atlases are holomorphic.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model

lemma continuous_kap {a : ℝ} (ha : 0 < a) : Continuous (kap a) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨1 / a ^ 2, by positivity⟩) fun x y => by
    rw [dist_eq_norm, dist_eq_norm]
    refine (kap_sub_le ha x y).trans_eq ?_
    show _ = 1 / a ^ 2 * ‖x - y‖
    ring).continuous

lemma continuous_warp {a : ℝ} (ha : 0 < a) (t : ℂ) : Continuous (fun w => w + t * kap a w) :=
  continuous_id.add (continuous_const.mul (continuous_kap ha))

lemma continuousOn_W_comp {X : Type*} [TopologicalSpace X] {a : ℝ} (ha : 0 < a) {f g : X → ℂ}
    {s : Set X} (hf : ContinuousOn f s) (hg : ContinuousOn g s) (h : ∀ x ∈ s, ‖f x‖ < a ^ 2 / 2) :
    ContinuousOn (fun x => W a (f x) (g x)) s :=
  (continuousOn_W ha).comp (hf.prod hg) h

/-- Points on a compact Riemann surface with disjoint coordinate discs of radius `ρ`. -/
structure Setup (N : Type) [TopologicalSpace N] [ChartedSpace ℂ N] (m : ℕ) where
  p : Fin m → N
  ρ : ℝ
  pos : 0 < ρ
  sub : ∀ i, Metric.closedBall (chartAt ℂ (p i) (p i)) ρ ⊆ (chartAt ℂ (p i)).target
  disj : ∀ i j, i ≠ j → Disjoint
    ((chartAt ℂ (p i)).symm '' Metric.closedBall (chartAt ℂ (p i) (p i)) ρ)
    ((chartAt ℂ (p j)).symm '' Metric.closedBall (chartAt ℂ (p j) (p j)) ρ)

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℂ, ℂ) ω N] {m : ℕ} (S : Setup N m)

lemma contDiffAt_trans (x x' : N) {v : ℂ} (hv : v ∈ (chartAt ℂ x).target)
    (h : (chartAt ℂ x).symm v ∈ (chartAt ℂ x').source) :
    ContDiffAt ℂ ω (fun v => chartAt ℂ x' ((chartAt ℂ x).symm v)) v := by
  have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ x).symm v :=
    (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (x := x)).contMDiffAt
      ((chartAt ℂ x).open_target.mem_nhds hv)
  have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ x') ((chartAt ℂ x).symm v) :=
    (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (x := x')).contMDiffAt
      ((chartAt ℂ x').open_source.mem_nhds h)
  exact contMDiffAt_iff_contDiffAt.1 (h2.comp v h1)

namespace Setup

def a : ℝ := S.ρ / 4

lemma a_pos : 0 < S.a := div_pos S.pos (by norm_num)

/-- The coordinate centred at `p i`. -/
def uc (i : Fin m) : PartialHomeomorph N ℂ :=
  (chartAt ℂ (S.p i)).transHomeomorph (Homeomorph.addRight (-(chartAt ℂ (S.p i) (S.p i))))

lemma uc_apply (i : Fin m) (y : N) :
    S.uc i y = chartAt ℂ (S.p i) y - chartAt ℂ (S.p i) (S.p i) :=
  (sub_eq_add_neg _ _).symm

lemma uc_symm_apply (i : Fin m) (w : ℂ) :
    (S.uc i).symm w = (chartAt ℂ (S.p i)).symm (w + chartAt ℂ (S.p i) (S.p i)) := by
  show (chartAt ℂ (S.p i)).symm (w + -(-(chartAt ℂ (S.p i) (S.p i)))) = _
  rw [neg_neg]

lemma uc_source (i : Fin m) : (S.uc i).source = (chartAt ℂ (S.p i)).source := rfl

def D (i : Fin m) : Set N := {y | y ∈ (chartAt ℂ (S.p i)).source ∧ ‖S.uc i y‖ < S.ρ}

def K (i : Fin m) : Set N :=
  (chartAt ℂ (S.p i)).symm '' Metric.closedBall (chartAt ℂ (S.p i) (S.p i)) (S.ρ / 2)

def O : Set N := (⋃ i, S.K i)ᶜ

lemma K_sub_target (i : Fin m) :
    Metric.closedBall (chartAt ℂ (S.p i) (S.p i)) (S.ρ / 2) ⊆ (chartAt ℂ (S.p i)).target :=
  (Metric.closedBall_subset_closedBall (by linarith [S.pos])).trans (S.sub i)

lemma O_open : IsOpen S.O := by
  refine (IsCompact.isClosed ?_).isOpen_compl
  exact isCompact_iUnion fun i => (isCompact_closedBall _ _).image_of_continuousOn
    ((chartAt ℂ (S.p i)).continuousOn_symm.mono (S.K_sub_target i))

lemma mem_K_iff {i : Fin m} {y : N} :
    y ∈ S.K i ↔ y ∈ (chartAt ℂ (S.p i)).source ∧ ‖S.uc i y‖ ≤ S.ρ / 2 := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    have ht := S.K_sub_target i hv
    refine ⟨(chartAt ℂ (S.p i)).map_target ht, ?_⟩
    rw [uc_apply, (chartAt ℂ (S.p i)).right_inv ht, ← dist_eq_norm]
    exact hv
  · rintro ⟨hs, hn⟩
    refine ⟨chartAt ℂ (S.p i) y, ?_, (chartAt ℂ (S.p i)).left_inv hs⟩
    rw [Metric.mem_closedBall, dist_eq_norm, ← uc_apply]
    exact hn

lemma K_sub_D (i : Fin m) : S.K i ⊆ S.D i := fun y hy => by
  obtain ⟨h1, h2⟩ := S.mem_K_iff.1 hy
  exact ⟨h1, h2.trans_lt (half_lt_self S.pos)⟩

lemma outer_norm {i : Fin m} {y : N} (hO : y ∈ S.O) (hs : y ∈ (chartAt ℂ (S.p i)).source) :
    S.ρ / 2 < ‖S.uc i y‖ := by
  by_contra h
  exact hO (mem_iUnion.2 ⟨i, S.mem_K_iff.2 ⟨hs, not_lt.1 h⟩⟩)

lemma D_disjoint {i j : Fin m} {y : N} (hi : y ∈ S.D i) (hj : y ∈ S.D j) : i = j := by
  have key : ∀ k, y ∈ S.D k → y ∈ (chartAt ℂ (S.p k)).symm ''
      Metric.closedBall (chartAt ℂ (S.p k) (S.p k)) S.ρ := by
    intro k hk
    refine ⟨chartAt ℂ (S.p k) y, ?_, (chartAt ℂ (S.p k)).left_inv hk.1⟩
    rw [Metric.mem_closedBall, dist_eq_norm, ← uc_apply]
    exact hk.2.le
  by_contra h
  exact Set.disjoint_left.1 (S.disj i j h) (key i hi) (key j hj)

/-- The parameter domain. -/
def B : Opens (Fin m → ℂ) :=
  ⟨{t | ∀ i, ‖t i‖ < S.a ^ 2 / 4}, by
    have : {t : Fin m → ℂ | ∀ i, ‖t i‖ < S.a ^ 2 / 4} = ⋂ i, {t | ‖t i‖ < S.a ^ 2 / 4} := by
      ext t
      simp
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).norm continuous_const⟩

lemma zero_mem_B : (0 : Fin m → ℂ) ∈ S.B := fun i => by
  have := S.a_pos
  show ‖(0 : ℂ)‖ < S.a ^ 2 / 4
  rw [norm_zero]
  positivity

instance : Nonempty S.B := ⟨⟨0, S.zero_mem_B⟩⟩

lemma small {t : ℂ} (ht : ‖t‖ < S.a ^ 2 / 4) : ‖t‖ < S.a ^ 2 := by
  have : 0 < S.a ^ 2 := pow_pos S.a_pos 2
  linarith

lemma small' {t : ℂ} (ht : ‖t‖ < S.a ^ 2 / 4) : ‖t‖ < S.a ^ 2 / 2 := by
  have : 0 < S.a ^ 2 := pow_pos S.a_pos 2
  linarith

lemma large {t u : ℂ} (ht : ‖t‖ < S.a ^ 2 / 4) (hu : S.ρ / 2 < ‖u‖) {w : ℂ}
    (hw : w + t * kap S.a w = u) : S.a < ‖w‖ := by
  have ha := S.a_pos
  have h2 : S.ρ / 2 = 2 * S.a := by unfold a; ring
  have h3 : ‖u‖ ≤ ‖w‖ + ‖t‖ / S.a := by
    rw [← hw]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (norm_kap_le ha _) (norm_nonneg _)
  have h4 : ‖t‖ / S.a ≤ S.a / 4 := by
    rw [div_le_iff₀ ha]
    have e : S.a / 4 * S.a = S.a ^ 2 / 4 := by ring
    linarith
  linarith

/-- The one-variable warped disc coordinate. -/
def Psi (t : ℂ) (ht : ‖t‖ < S.a ^ 2 / 4) : PartialHomeomorph ℂ ℂ where
  toFun u := W S.a t u
  invFun w := w + t * kap S.a w
  source := {u | ‖u‖ < S.ρ}
  target := {w | ‖w + t * kap S.a w‖ < S.ρ}
  map_source' u hu := by
    show ‖W S.a t u + t * kap S.a (W S.a t u)‖ < S.ρ
    rw [W_spec S.a_pos (S.small ht)]
    exact hu
  map_target' _ hw := hw
  left_inv' u _ := W_spec S.a_pos (S.small ht) u
  right_inv' w _ := W_warp S.a_pos (S.small ht) w
  open_source := isOpen_lt continuous_norm continuous_const
  open_target := isOpen_lt (continuous_warp S.a_pos t).norm continuous_const
  continuousOn_toFun :=
    continuousOn_W_comp S.a_pos (f := fun _ : ℂ => t) (g := fun u : ℂ => u) continuousOn_const
      continuousOn_id (fun _ _ => S.small' ht)
  continuousOn_invFun := (continuous_warp S.a_pos t).continuousOn

/-- The warped disc coordinate with parameters. -/
def Phi (i : Fin m) : PartialHomeomorph ((Fin m → ℂ) × ℂ) ((Fin m → ℂ) × ℂ) where
  toFun q := (q.1, W S.a (q.1 i) q.2)
  invFun q := (q.1, q.2 + q.1 i * kap S.a q.2)
  source := {q | q.1 ∈ S.B ∧ ‖q.2‖ < S.ρ}
  target := {q | q.1 ∈ S.B ∧ ‖q.2 + q.1 i * kap S.a q.2‖ < S.ρ}
  map_source' q hq := by
    refine ⟨hq.1, ?_⟩
    show ‖W S.a (q.1 i) q.2 + q.1 i * kap S.a (W S.a (q.1 i) q.2)‖ < S.ρ
    rw [W_spec S.a_pos (S.small (hq.1 i))]
    exact hq.2
  map_target' q hq := ⟨hq.1, hq.2⟩
  left_inv' q hq := Prod.ext rfl (W_spec S.a_pos (S.small (hq.1 i)) q.2)
  right_inv' q hq := Prod.ext rfl (W_warp S.a_pos (S.small (hq.1 i)) q.2)
  open_source :=
    (S.B.isOpen.preimage continuous_fst).inter (isOpen_lt continuous_snd.norm continuous_const)
  open_target :=
    (S.B.isOpen.preimage continuous_fst).inter (isOpen_lt
      (continuous_snd.add (((continuous_apply i).comp continuous_fst).mul
        ((continuous_kap S.a_pos).comp continuous_snd))).norm continuous_const)
  continuousOn_toFun := by
    refine continuous_fst.continuousOn.prod ?_
    exact continuousOn_W_comp S.a_pos (f := fun q : (Fin m → ℂ) × ℂ => q.1 i)
      (g := fun q : (Fin m → ℂ) × ℂ => q.2) ((continuous_apply i).comp continuous_fst).continuousOn
      continuous_snd.continuousOn (fun q hq => S.small' (hq.1 i))
  continuousOn_invFun :=
    (continuous_fst.prod_mk (continuous_snd.add (((continuous_apply i).comp continuous_fst).mul
      ((continuous_kap S.a_pos).comp continuous_snd)))).continuousOn

/-- The holomorphic inverse function theorem for the warped coordinate, away from the disc. -/
lemma contDiffAt_Phi (i : Fin m) {t : Fin m → ℂ} {u : ℂ} (ht : t ∈ S.B) (hu : ‖u‖ < S.ρ)
    (hw : S.a < ‖W S.a (t i) u‖) :
    ContDiffAt ℂ ω (fun q : (Fin m → ℂ) × ℂ => (q.1, W S.a (q.1 i) q.2)) (t, u) := by
  set w0 := W S.a (t i) u with hw0
  have ha := S.a_pos
  have hw0ne : w0 ≠ 0 := norm_pos_iff.1 (ha.trans hw)
  set c1 : ℂ := 1 - t i / w0 ^ 2 with hc1
  have hc1ne : c1 ≠ 0 := by
    intro h
    have h1 : t i = w0 ^ 2 := by
      have h2 : t i / w0 ^ 2 = 1 := by rw [hc1, sub_eq_zero] at h; exact h.symm
      exact ((div_eq_iff (pow_ne_zero 2 hw0ne)).1 h2).trans (one_mul _)
    have h3 := congrArg norm h1
    rw [norm_pow] at h3
    have h4 : ‖t i‖ < S.a ^ 2 := S.small (ht i)
    have h5 : S.a ^ 2 ≤ ‖w0‖ ^ 2 := pow_le_pow_left₀ ha.le hw.le 2
    linarith
  let pr : (Fin m → ℂ) × ℂ →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (Fin m → ℂ) ℂ)
  let D1 : (Fin m → ℂ) × ℂ →L[ℂ] (Fin m → ℂ) × ℂ :=
    (ContinuousLinearMap.fst ℂ (Fin m → ℂ) ℂ).prod
      (c1 • ContinuousLinearMap.snd ℂ (Fin m → ℂ) ℂ + w0⁻¹ • pr)
  let D2 : (Fin m → ℂ) × ℂ →L[ℂ] (Fin m → ℂ) × ℂ :=
    (ContinuousLinearMap.fst ℂ (Fin m → ℂ) ℂ).prod
      (c1⁻¹ • (ContinuousLinearMap.snd ℂ (Fin m → ℂ) ℂ - w0⁻¹ • pr))
  have e1 : ∀ q : (Fin m → ℂ) × ℂ, D1 q = (q.1, c1 * q.2 + w0⁻¹ * q.1 i) := fun _ => rfl
  have e2 : ∀ q : (Fin m → ℂ) × ℂ, D2 q = (q.1, c1⁻¹ * (q.2 - w0⁻¹ * q.1 i)) := fun _ => rfl
  let D : ((Fin m → ℂ) × ℂ) ≃L[ℂ] ((Fin m → ℂ) × ℂ) :=
    ContinuousLinearEquiv.equivOfInverse D1 D2
      (fun q => by
        rw [e1, e2]
        refine Prod.ext rfl ?_
        show c1⁻¹ * (c1 * q.2 + w0⁻¹ * q.1 i - w0⁻¹ * q.1 i) = q.2
        rw [add_sub_cancel_right, inv_mul_cancel_left₀ hc1ne])
      (fun q => by
        rw [e2, e1]
        refine Prod.ext rfl ?_
        show c1 * (c1⁻¹ * (q.2 - w0⁻¹ * q.1 i)) + w0⁻¹ * q.1 i = q.2
        rw [mul_inv_cancel_left₀ hc1ne, sub_add_cancel])
  let g : (Fin m → ℂ) × ℂ → (Fin m → ℂ) × ℂ := fun q => (q.1, q.2 + q.1 i * q.2⁻¹)
  have hg : (fun q => (S.Phi i).symm q) =ᶠ[𝓝 (t, w0)] g := by
    have ho : IsOpen {q : (Fin m → ℂ) × ℂ | S.a < ‖q.2‖} :=
      isOpen_lt continuous_const continuous_snd.norm
    filter_upwards [ho.mem_nhds hw] with q hq
    show (q.1, q.2 + q.1 i * kap S.a q.2) = (q.1, q.2 + q.1 i * q.2⁻¹)
    rw [kap_eq_inv hq.le]
  have hd : HasFDerivAt g D1 (t, w0) := by
    have h1 : HasFDerivAt (fun q : (Fin m → ℂ) × ℂ => q.1 i) pr (t, w0) := pr.hasFDerivAt
    have h2 : HasFDerivAt (fun q : (Fin m → ℂ) × ℂ => q.2⁻¹)
        ((-(w0 ^ 2)⁻¹) • ContinuousLinearMap.snd ℂ (Fin m → ℂ) ℂ) (t, w0) := by
      have h3 : HasFDerivAt (fun q : (Fin m → ℂ) × ℂ => q.2)
          (ContinuousLinearMap.snd ℂ (Fin m → ℂ) ℂ) (t, w0) := hasFDerivAt_snd
      exact (hasDerivAt_inv hw0ne).comp_hasFDerivAt (t, w0) h3
    have h4 : HasFDerivAt (fun q : (Fin m → ℂ) × ℂ => q.2 + q.1 i * q.2⁻¹)
        (ContinuousLinearMap.snd ℂ (Fin m → ℂ) ℂ +
          (t i • ((-(w0 ^ 2)⁻¹) • ContinuousLinearMap.snd ℂ (Fin m → ℂ) ℂ) + w0⁻¹ • pr)) (t, w0) :=
      (hasFDerivAt_snd).add (h1.mul h2)
    have e : ContinuousLinearMap.snd ℂ (Fin m → ℂ) ℂ +
          (t i • ((-(w0 ^ 2)⁻¹) • ContinuousLinearMap.snd ℂ (Fin m → ℂ) ℂ) + w0⁻¹ • pr) =
        c1 • ContinuousLinearMap.snd ℂ (Fin m → ℂ) ℂ + w0⁻¹ • pr := by
      refine ContinuousLinearMap.ext fun q => ?_
      show q.2 + (t i * (-(w0 ^ 2)⁻¹ * q.2) + w0⁻¹ * q.1 i) = c1 * q.2 + w0⁻¹ * q.1 i
      rw [hc1]
      ring
    rw [e] at h4
    exact hasFDerivAt_fst.prod h4
  have hc : ContDiffAt ℂ ω g (t, w0) := by
    have h1 : ContDiffAt ℂ ω (fun q : (Fin m → ℂ) × ℂ => q.1 i) (t, w0) := pr.contDiff.contDiffAt
    have h2 : ContDiffAt ℂ ω (fun q : (Fin m → ℂ) × ℂ => q.2⁻¹) (t, w0) :=
      contDiffAt_snd.inv hw0ne
    exact contDiffAt_fst.prod (contDiffAt_snd.add (h1.mul h2))
  have hsymm : (S.Phi i).symm.symm (t, u) = (t, w0) := rfl
  have hmem : (t, u) ∈ (S.Phi i).symm.target := ⟨ht, hu⟩
  have h := (S.Phi i).symm.contDiffAt_symm (n := ω) (f₀' := D) (a := (t, u)) hmem
    (by rw [hsymm]; exact hd.congr_of_eventuallyEq hg)
    (by rw [hsymm]; exact hc.congr_of_eventuallyEq hg)
  exact h

/-- The fibre charts. -/
def psi (s : S.B) : N ⊕ Fin m → PartialHomeomorph N ℂ
  | .inl x => (chartAt ℂ x).restrOpen S.O S.O_open
  | .inr i => (S.uc i).trans (S.Psi (s.1 i) (s.2 i))

lemma psi_inl_source (s : S.B) (x : N) :
    (S.psi s (.inl x)).source = (chartAt ℂ x).source ∩ S.O := rfl

lemma psi_inr_source (s : S.B) (i : Fin m) : (S.psi s (.inr i)).source = S.D i := rfl

lemma mem_K_of_not_mem_O {y : N} (h : y ∉ S.O) : ∃ i, y ∈ S.K i := by
  simpa only [O, mem_compl_iff, not_not, mem_iUnion] using h

open Classical in
/-- The preferred chart index at a point. -/
def idx (y : N) : N ⊕ Fin m :=
  if h : y ∈ S.O then .inl y else .inr (Classical.choose (S.mem_K_of_not_mem_O h))

lemma mem_psi_idx (s : S.B) (y : N) : y ∈ (S.psi s (S.idx y)).source := by
  unfold idx
  split
  · rename_i h
    exact ⟨mem_chart_source ℂ y, h⟩
  · rename_i h
    exact S.K_sub_D _ (Classical.choose_spec (S.mem_K_of_not_mem_O h))

lemma idx_of_mem {y : N} (h : y ∈ S.O) : S.idx y = .inl y := dif_pos h

/-- The linear identification of `(t, w)` with the total model. -/
def L (m : ℕ) : ((Fin m → ℂ) × ℂ) ≃L[ℂ] (Fin (m + 1) → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => Fin.cons q.2 q.1
      map_add' := fun q r => by
        funext k
        refine Fin.cases ?_ (fun j => ?_) k <;> simp
      map_smul' := fun c q => by
        funext k
        refine Fin.cases ?_ (fun j => ?_) k <;> simp
      invFun := fun v => (Fin.tail v, v 0)
      left_inv := fun q => by simp [Fin.tail_cons]
      right_inv := fun v => Fin.cons_self_tail v }

/-- The total space, with the product topology. -/
def Tot (S : Setup N m) : Type := S.B × N

instance : TopologicalSpace (Tot S) := inferInstanceAs (TopologicalSpace (S.B × N))
instance : T2Space (Tot S) := inferInstanceAs (T2Space (S.B × N))

/-- The coordinate on the base. -/
def cB : PartialHomeomorph S.B (Fin m → ℂ) := S.B.partialHomeomorphSubtypeCoe inferInstance

lemma cB_symm {t : Fin m → ℂ} (ht : t ∈ S.B) : (S.cB.symm t).1 = t :=
  S.cB.right_inv (show t ∈ S.cB.target by simpa [cB] using ht)

/-- The total charts before linear identification. -/
def th : N ⊕ Fin m → PartialHomeomorph (S.B × N) ((Fin m → ℂ) × ℂ)
  | .inl x => S.cB.prod ((chartAt ℂ x).restrOpen S.O S.O_open)
  | .inr i => (S.cB.prod (S.uc i)).trans (S.Phi i)

/-- The total charts. -/
def Th (k : N ⊕ Fin m) : PartialHomeomorph (Tot S) (Fin (m + 1) → ℂ) :=
  (S.th k).transHomeomorph (L m).toHomeomorph

lemma Th_apply (k : N ⊕ Fin m) (s : S.B) (y : N) :
    S.Th k (show Tot S from (s, y)) = L m (s.1, S.psi s k y) := by
  cases k <;> rfl

lemma mem_Th_source (k : N ⊕ Fin m) (s : S.B) (y : N) :
    (show Tot S from (s, y)) ∈ (S.Th k).source ↔ y ∈ (S.psi s k).source := by
  have hs : s ∈ S.cB.source := by simp [cB]
  cases k with
  | inl x => exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩
  | inr i =>
    exact ⟨fun h => ⟨h.1.2, h.2.2⟩, fun h => ⟨⟨hs, h.1⟩, s.2, h.2⟩⟩

lemma mem_Th_target (k : N ⊕ Fin m) (s : S.B) (w : ℂ) :
    L m (s.1, w) ∈ (S.Th k).target ↔ w ∈ (S.psi s k).target := by
  have hz : (L m).toHomeomorph.symm (L m (s.1, w)) = (s.1, w) := (L m).symm_apply_apply _
  have hs : s.1 ∈ S.cB.target := by
    simp only [cB, Opens.partialHomeomorphSubtypeCoe_target]
    exact s.2
  have hB : S.cB.symm s.1 = s := Subtype.ext (S.cB_symm s.2)
  show (L m).toHomeomorph.symm (L m (s.1, w)) ∈ (S.th k).target ↔ _
  rw [hz]
  cases k with
  | inl x => exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩
  | inr i =>
    constructor
    · rintro ⟨⟨_, h1⟩, h2⟩
      exact ⟨h1, h2.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨s.2, h1⟩, hs, h2⟩

lemma Th_symm (k : N ⊕ Fin m) {t : Fin m → ℂ} (ht : t ∈ S.B) (w : ℂ) :
    (S.Th k).symm (L m (t, w)) =
      (show Tot S from (S.cB.symm t, (S.psi ⟨t, ht⟩ k).symm w)) := by
  have hz : (L m).toHomeomorph.symm (L m (t, w)) = (t, w) := (L m).symm_apply_apply _
  show (S.th k).symm ((L m).toHomeomorph.symm (L m (t, w))) = _
  rw [hz]
  cases k <;> rfl

lemma Th_symm_inl (x : N) (q : (Fin m → ℂ) × ℂ) :
    (S.Th (.inl x)).symm (L m q) = (show Tot S from (S.cB.symm q.1, (chartAt ℂ x).symm q.2)) := by
  have hz : (L m).toHomeomorph.symm (L m q) = q := (L m).symm_apply_apply _
  show (S.th (.inl x)).symm ((L m).toHomeomorph.symm (L m q)) = _
  rw [hz]
  rfl

lemma Th_symm_inr (i : Fin m) (q : (Fin m → ℂ) × ℂ) :
    (S.Th (.inr i)).symm (L m q) =
      (show Tot S from (S.cB.symm q.1, (S.uc i).symm (q.2 + q.1 i * kap S.a q.2))) := by
  have hz : (L m).toHomeomorph.symm (L m q) = q := (L m).symm_apply_apply _
  show (S.th (.inr i)).symm ((L m).toHomeomorph.symm (L m q)) = _
  rw [hz]
  rfl

instance : ChartedSpace (Fin (m + 1) → ℂ) (Tot S) where
  atlas := range S.Th
  chartAt c := S.Th (S.idx c.2)
  mem_chart_source c := (S.mem_Th_source _ c.1 c.2).2 (S.mem_psi_idx _ _)
  chart_mem_atlas _ := mem_range_self _

/-- Holomorphy of the transition maps of the total atlas. -/
lemma transition (k k' : N ⊕ Fin m) {s : S.B} {w : ℂ} (hw : w ∈ (S.psi s k).target)
    (hy : (S.psi s k).symm w ∈ (S.psi s k').source) :
    ContDiffAt ℂ ω (fun z => S.Th k' ((S.Th k).symm z)) (L m (s.1, w)) := by
  suffices H : ∃ T : (Fin m → ℂ) × ℂ → ℂ, ContDiffAt ℂ ω T (s.1, w) ∧
      ∀ᶠ q in 𝓝 (s.1, w), S.Th k' ((S.Th k).symm (L m q)) = L m (q.1, T q) by
    obtain ⟨T, hT, he⟩ := H
    have hz : (L m).symm (L m (s.1, w)) = (s.1, w) := (L m).symm_apply_apply _
    have h1 : ContDiffAt ℂ ω (fun q : (Fin m → ℂ) × ℂ => L m (q.1, T q)) (s.1, w) :=
      (L m).contDiff.contDiffAt.comp _ (contDiffAt_fst.prod hT)
    have h2 : ContDiffAt ℂ ω (fun z => L m (((L m).symm z).1, T ((L m).symm z)))
        (L m (s.1, w)) := by
      refine ContDiffAt.comp (g := fun q : (Fin m → ℂ) × ℂ => L m (q.1, T q))
        (f := (L m).symm) _ ?_ (L m).symm.contDiff.contDiffAt
      rw [hz]
      exact h1
    refine h2.congr_of_eventuallyEq ?_
    have ht : Tendsto (L m).symm (𝓝 (L m (s.1, w))) (𝓝 (s.1, w)) := by
      have := (L m).symm.continuous.tendsto (L m (s.1, w))
      rwa [hz] at this
    filter_upwards [ht.eventually he] with z hz'
    rwa [(L m).apply_symm_apply] at hz'
  have hBn : ∀ᶠ q in 𝓝 (s.1, w), q.1 ∈ S.B :=
    (S.B.isOpen.preimage continuous_fst).mem_nhds s.2
  have mk : ∀ (q : (Fin m → ℂ) × ℂ), q.1 ∈ S.B → ∀ (y : N),
      S.Th k' (show Tot S from (S.cB.symm q.1, y)) =
        L m (q.1, S.psi (S.cB.symm q.1) k' y) := by
    intro q hq y
    rw [S.Th_apply, S.cB_symm hq]
  have hq1 : ∀ q : (Fin m → ℂ) × ℂ, q.1 ∈ S.B → ∀ i, (S.cB.symm q.1).1 i = q.1 i :=
    fun q hq i => by rw [S.cB_symm hq]
  cases k with
  | inl x =>
    have hwt : w ∈ (chartAt ℂ x).target := hw.1
    have hyO : (chartAt ℂ x).symm w ∈ S.O := hw.2
    cases k' with
    | inl x' =>
      refine ⟨fun q => chartAt ℂ x' ((chartAt ℂ x).symm q.2), ?_, ?_⟩
      · exact ContDiffAt.comp (g := fun v => chartAt ℂ x' ((chartAt ℂ x).symm v))
          (f := Prod.snd) (s.1, w) (contDiffAt_trans x x' hwt hy.1) contDiffAt_snd
      · filter_upwards [hBn] with q hq
        rw [S.Th_symm_inl, mk q hq]
        rfl
    | inr i =>
      set y := (chartAt ℂ x).symm w with hydef
      have hyD : y ∈ S.D i := hy
      have hu : S.ρ / 2 < ‖S.uc i y‖ := S.outer_norm hyO hyD.1
      have hwa : S.a < ‖W S.a (s.1 i) (S.uc i y)‖ :=
        S.large (s.2 i) hu (W_spec S.a_pos (S.small (s.2 i)) _)
      refine ⟨fun q => W S.a (q.1 i) (S.uc i ((chartAt ℂ x).symm q.2)), ?_, ?_⟩
      · have h1 : ContDiffAt ℂ ω (fun q : (Fin m → ℂ) × ℂ =>
            (q.1, S.uc i ((chartAt ℂ x).symm q.2))) (s.1, w) := by
          refine contDiffAt_fst.prod ?_
          have h2 : ContDiffAt ℂ ω (fun v => S.uc i ((chartAt ℂ x).symm v)) w := by
            have h3 := (contDiffAt_trans x (S.p i) hwt hyD.1).sub
              (contDiffAt_const (c := chartAt ℂ (S.p i) (S.p i)))
            refine h3.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
            exact S.uc_apply i _
          exact ContDiffAt.comp (g := fun v => S.uc i ((chartAt ℂ x).symm v))
            (f := Prod.snd) (s.1, w) h2 contDiffAt_snd
        have h4 := S.contDiffAt_Phi i s.2 hyD.2 hwa
        exact (ContDiffAt.comp (g := fun q : (Fin m → ℂ) × ℂ => (q.1, W S.a (q.1 i) q.2))
          (f := fun q : (Fin m → ℂ) × ℂ => (q.1, S.uc i ((chartAt ℂ x).symm q.2)))
          (s.1, w) h4 h1).snd
      · filter_upwards [hBn] with q hq
        rw [S.Th_symm_inl, mk q hq]
        show L m (q.1, W S.a ((S.cB.symm q.1).1 i) (S.uc i ((chartAt ℂ x).symm q.2))) = _
        rw [hq1 q hq]
  | inr i =>
    have hut : w + s.1 i * kap S.a w ∈ (S.uc i).target := hw.2
    have huρ : ‖w + s.1 i * kap S.a w‖ < S.ρ := hw.1
    set y := (S.uc i).symm (w + s.1 i * kap S.a w) with hydef
    have hys : y ∈ (chartAt ℂ (S.p i)).source := (S.uc i).map_target hut
    have huy : S.uc i y = w + s.1 i * kap S.a w := (S.uc i).right_inv hut
    have hcont : ContinuousAt (fun q : (Fin m → ℂ) × ℂ => q.2 + q.1 i * kap S.a q.2) (s.1, w) :=
      (continuous_snd.add (((continuous_apply i).comp continuous_fst).mul
        ((continuous_kap S.a_pos).comp continuous_snd))).continuousAt
    cases k' with
    | inl x =>
      have hyx : y ∈ (chartAt ℂ x).source := hy.1
      have hyO : y ∈ S.O := hy.2
      have hwa : S.a < ‖w‖ := by
        refine S.large (s.2 i) ?_ rfl
        rw [← huy]
        exact S.outer_norm hyO hys
      have hw0 : w ≠ 0 := norm_pos_iff.1 (S.a_pos.trans hwa)
      set c := chartAt ℂ (S.p i) (S.p i) with hc
      refine ⟨fun q => chartAt ℂ x ((chartAt ℂ (S.p i)).symm (q.2 + q.1 i * q.2⁻¹ + c)), ?_, ?_⟩
      · have hv : w + s.1 i * w⁻¹ + c = chartAt ℂ (S.p i) y := by
          rw [← kap_eq_inv hwa.le, ← huy, S.uc_apply, sub_add_cancel]
        have h1 : ContDiffAt ℂ ω (fun q : (Fin m → ℂ) × ℂ => q.2 + q.1 i * q.2⁻¹ + c) (s.1, w) := by
          have h2 : ContDiffAt ℂ ω (fun q : (Fin m → ℂ) × ℂ => q.1 i) (s.1, w) :=
            ((ContinuousLinearMap.proj i).comp
              (ContinuousLinearMap.fst ℂ (Fin m → ℂ) ℂ)).contDiff.contDiffAt
          exact (contDiffAt_snd.add (h2.mul (contDiffAt_snd.inv hw0))).add contDiffAt_const
        refine ContDiffAt.comp
          (g := fun v => chartAt ℂ x ((chartAt ℂ (S.p i)).symm v))
          (f := fun q : (Fin m → ℂ) × ℂ => q.2 + q.1 i * q.2⁻¹ + c) (s.1, w) ?_ h1
        show ContDiffAt ℂ ω _ (w + s.1 i * w⁻¹ + c)
        rw [hv]
        refine contDiffAt_trans (S.p i) x ((chartAt ℂ (S.p i)).map_source hys) ?_
        rw [(chartAt ℂ (S.p i)).left_inv hys]
        exact hyx
      · have ho : IsOpen {q : (Fin m → ℂ) × ℂ | S.a < ‖q.2‖} :=
          isOpen_lt continuous_const continuous_snd.norm
        have hn : ∀ᶠ q in 𝓝 (s.1, w), S.a < ‖q.2‖ := ho.mem_nhds hwa
        filter_upwards [hBn, hn] with q hq hq2
        rw [S.Th_symm_inr, mk q hq, kap_eq_inv hq2.le, S.uc_symm_apply]
        rfl
    | inr j =>
      have hij : i = j := S.D_disjoint ⟨hys, huy ▸ huρ⟩ hy
      subst hij
      refine ⟨Prod.snd, contDiffAt_snd, ?_⟩
      have hn : ∀ᶠ q in 𝓝 (s.1, w), q.2 + q.1 i * kap S.a q.2 ∈ (S.uc i).target :=
        hcont.preimage_mem_nhds ((S.uc i).open_target.mem_nhds hut)
      filter_upwards [hBn, hn] with q hq hq2
      rw [S.Th_symm_inr, mk q hq]
      show L m (q.1, W S.a ((S.cB.symm q.1).1 i)
        (S.uc i ((S.uc i).symm (q.2 + q.1 i * kap S.a q.2)))) = _
      rw [(S.uc i).right_inv hq2, hq1 q hq, W_warp S.a_pos (S.small (hq i))]

end Setup

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
