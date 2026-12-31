import ImplicitAtlas.Specs.Full.GW.AtlasFamilyCoreCalculus
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Buffer.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Compose.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.SmoothCoeff

noncomputable section
open scoped ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff
open Set Topology Filter AN EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert

open ImplicitAtlas.Full.GW.AtlasFamilyCoreCalculus
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Basic
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

variable {I : Context} {g : G I} {w : W g} {p : g.D.P}

theorem source_disk (hs : w.SpacesAt p) (i : Fin g.c.m) (x : (w.f p).X) :
    ∃ a, CompactSq g.D.k (field w p i x) a ∧ a ≤ ‖x‖ ^ 2 := by
  rcases (hs.2.2.1 x).2 with ⟨a,b,ha,hb,he⟩
  have hna : a i ≤ ∑ j, a j :=
    Finset.single_le_sum (fun j _ => compactSq_nonneg (ha j)) (Finset.mem_univ i)
  have hnb : 0 ≤ ∑ j, b j := by
    refine Finset.sum_nonneg fun j _ => ?_
    by_cases h : p.1 j = 0
    · have ht := hb j
      rw [h] at ht
      exact cylSq_zero_nonneg ht
    · have ht := hb j
      unfold CylSq at ht
      rw [if_neg h] at ht
      obtain ⟨c,hc⟩ := ht
      exact (hasPieceNormSq_const_le hc.2.2.2).2
  refine ⟨a i, ha i, ?_⟩
  rw [he]
  exact hna.trans ((le_add_of_nonneg_left (sq_nonneg _)).trans (le_add_of_nonneg_right hnb))

section MeanValue

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {r M : ℝ}
  {F : X → Y} {D : X → X →L[ℝ] Y}

theorem lip_of_second (hD : ∀ x ∈ Metric.ball (0 : X) r,
    ∃ H : X →L[ℝ] X →L[ℝ] Y, HasFDerivAt D H x ∧ ‖H‖ ≤ M)
    {x y : X} (hx : x ∈ Metric.ball (0 : X) r) (hy : y ∈ Metric.ball (0 : X) r) :
    ‖D y - D x‖ ≤ M * ‖y - x‖ := by
  apply (convex_ball (0 : X) r).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := D) _ _ hx hy
  · intro a ha
    exact (hD a ha).choose_spec.1.differentiableAt
  · intro a ha
    obtain ⟨H,h,hb⟩ := hD a ha
    rw [h.fderiv]
    exact hb

theorem taylor_of_second (hr : 0 < r) (hM : 0 < M)
    (hF : ∀ x ∈ Metric.ball (0 : X) r, HasFDerivAt F (D x) x)
    (hD : ∀ x ∈ Metric.ball (0 : X) r,
      ∃ H : X →L[ℝ] X →L[ℝ] Y, HasFDerivAt D H x ∧ ‖H‖ ≤ M)
    {x h : X} (hx : ‖x‖ ≤ r / 3) (hh : ‖h‖ ≤ r / 3) :
    ‖F (x+h) - F x - D x h‖ ≤ M * ‖h‖ ^ 2 := by
  have hs : Metric.closedBall x ‖h‖ ⊆ Metric.ball (0 : X) r := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right]
    have hy' := Metric.mem_closedBall.mp hy
    have := dist_triangle y x (0 : X)
    rw [dist_zero_right, dist_zero_right] at this
    linarith
  have h0 := Metric.mem_closedBall_self (x := x) (norm_nonneg h)
  have h1 : x + h ∈ Metric.closedBall x ‖h‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have hmv : ‖(F (x+h) - D x (x+h)) - (F x - D x x)‖ ≤ M * ‖h‖ * ‖x+h-x‖ := by
    refine (convex_closedBall x ‖h‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (𝕜 := ℝ) (f := fun y => F y - D x y) (f' := fun y => D y - D x) ?_ ?_ h0 h1
    · intro y hy
      exact ((hF y (hs hy)).sub (D x).hasFDerivAt).hasFDerivWithinAt
    · intro y hy
      refine (lip_of_second hD (hs h0) (hs hy)).trans (mul_le_mul_of_nonneg_left ?_ hM.le)
      rwa [← dist_eq_norm, ← Metric.mem_closedBall]
  rw [map_add, add_sub_cancel_left] at hmv
  rw [show F (x+h) - F x - D x h =
    (F (x+h) - (D x x + D x h)) - (F x - D x x) by abel, pow_two, ← mul_assoc]
  exact hmv

end MeanValue


/-- Recover unframed derivatives by applying the inverse frame along one input axis. -/
theorem identify_deriv (i : Fin g.c.m) (x h : (w.f p).X) (z : PlaneCoord)
    {d : Out (Module.finrank ℝ I.V)}
    (hd : HasDerivAt (fun s : ℝ =>
      g.coreForm p (w.form p ((w.f p).F (x + s • h))) i z) d 0) :
    d = g.coreForm p (diffForm w p x h) i z := by
  funext l
  let L : Out (Module.finrank ℝ I.V) →ₗ[ℝ] I.V :=
    (g.frame i z).symm.toLinearMap.comp
      (LinearMap.pi (fun j => LinearMap.proj (l.1,j)))
  let T := LinearMap.toContinuousLinearMap L
  have ht : ∀ a, T a = (g.frame i z).symm (fun j => a (l.1,j)) := fun a => rfl
  have he : ∀ a : g.Form p, T (g.coreForm p a i z) =
      a (g.c.patch p i z) (g.deriv p (g.c.patch p i) z (planeDir l.1)) := by
    intro a
    rw [ht]
    exact (g.frame i z).symm_apply_apply (a (g.c.patch p i z) (g.deriv p (g.c.patch p i) z (planeDir l.1)))
  have hh := T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  simp only [Function.comp_def, he] at hh
  unfold G.coreForm diffForm
  rw [hh.deriv, ht, LinearEquiv.apply_symm_apply]

theorem identify_zero (hg : g.Good) (hp : p ∈ g.D.Ω) (he : w.EquationAt p)
    (h : (w.f p).X) (i : Fin g.c.m) :
    EqOn (g.coreForm p (diffForm w p 0 h) i)
      (g.coreForm p (w.form p ((w.f p).D h)) i) (disk 2) := by
  intro z hz
  have hq := (((hg.2.1.2 p hp).2.2.2.1 i).2 z hz).1
  funext l
  unfold G.coreForm diffForm
  simp only [zero_add, (he.2.2.2 h (g.c.patch p i z) hq _).deriv]

theorem form_sub (a b : g.Form p) (i : Fin g.c.m) :
    g.coreForm p (fun z v => a z v - b z v) i =
      g.coreForm p a i - g.coreForm p b i := by
  funext z l
  simp only [G.coreForm, map_sub, Pi.sub_apply]

theorem lift_estimates {r M : ℝ} (hr : 0 < r) (hM : 0 < M)
    (hg : g.Good) (hp : p ∈ g.D.Ω) (he : w.EquationAt p)
    (i : Fin g.c.m) (f : (w.f p).X → PlaneCoord → Out (Module.finrank ℝ I.V))
    (hl : Lift (g.D.k - 1) r M f)
    (ha : ∀ x ∈ Metric.ball (0 : (w.f p).X) r, EqOn (f x)
      (g.coreForm p (w.form p ((w.f p).F x)) i) (disk 2))
    (x : (w.f p).X) (hx : ‖x‖ ≤ r / 3) :
    (∀ h, ∃ a, CompactSq (g.D.k - 1) (g.coreForm p (diffForm w p x h) i) a) ∧
    (∀ h, ∃ a, CompactSq (g.D.k - 1)
      (g.coreForm p (fun z v => diffForm w p x h z v - w.form p ((w.f p).D h) z v) i) a ∧
      a ≤ M ^ 2 * ‖x‖ ^ 2 * ‖h‖ ^ 2) ∧
    (∀ h : (w.f p).X, ‖h‖ ≤ r / 3 → ∃ a, CompactSq (g.D.k - 1)
      (g.coreForm p (fun z v => w.form p ((w.f p).F (x+h)) z v -
         w.form p ((w.f p).F x) z v - diffForm w p x h z v) i) a ∧ a ≤ M ^ 2 * ‖h‖ ^ 4) := by
  obtain ⟨Y,instY,spaceY,S,F,D,hs,hf⟩ := hl
  have hb : x ∈ Metric.ball (0 : (w.f p).X) r := by
    rw [Metric.mem_ball,dist_zero_right]
    linarith
  have h0 : (0 : (w.f p).X) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  have hd : ∀ y ∈ Metric.ball (0 : (w.f p).X) r, ∀ h, ∃ d, (d,D y h) ∈ S ∧
      EqOn d (g.coreForm p (diffForm w p y h) i) (disk 2) := by
    intro y hy h
    obtain ⟨d,hd,hp'⟩ := (hf y hy).2.2.2 h
    refine ⟨d,hd,?_⟩
    intro z hz
    apply identify_deriv
    apply (hp' z hz).congr_of_eventuallyEq
    have hct : Continuous (fun s : ℝ => y + s • h) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hb' : y + (0 : ℝ) • h ∈ Metric.ball (0 : (w.f p).X) r := by simpa using hy
    filter_upwards [hct.continuousAt (Metric.isOpen_ball.mem_nhds hb')] with s hsb
    exact (ha _ hsb hz).symm
  refine ⟨?_,?_,?_⟩
  · intro h
    obtain ⟨d,hd',heq⟩ := hd x hb h
    obtain ⟨a,ha',_⟩ := hs _ hd'
    exact ⟨a,CompactSq.congr heq ha'⟩
  · intro h
    obtain ⟨d,hd',heq⟩ := hd x hb h
    obtain ⟨d₀,hd₀,heq₀⟩ := hd 0 h0 h
    obtain ⟨a,ha',hb'⟩ := hs _ (S.sub_mem hd' hd₀)
    refine ⟨a,?_,hb'.trans ?_⟩
    · rw [form_sub]
      apply CompactSq.congr _ ha'
      intro z hz
      change d z - d₀ z = _ - _
      rw [heq hz, heq₀ hz, identify_zero hg hp he h i hz]
    · have hL := lip_of_second (D := D) (fun y hy => (hf y hy).2.1) h0 hb
      rw [sub_zero] at hL
      have ht := ((D x - D 0).le_opNorm h).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg h))
      rw [ContinuousLinearMap.sub_apply] at ht
      change ‖D x h - D 0 h‖ ^ 2 ≤ _
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ht 2
  · intro h hh
    have hxh : x + h ∈ Metric.ball (0 : (w.f p).X) r := by
      rw [Metric.mem_ball,dist_zero_right]
      linarith [norm_add_le x h]
    obtain ⟨d,hd',heq⟩ := hd x hb h
    obtain ⟨a,ha',hb'⟩ := hs _ (S.sub_mem
      (S.sub_mem (hf _ hxh).2.2.1 (hf x hb).2.2.1) hd')
    refine ⟨a,?_,hb'.trans ?_⟩
    · rw [form_sub,form_sub]
      apply CompactSq.congr _ ha'
      intro z hz
      change f (x+h) z - f x z - d z = _ - _ - _
      rw [ha _ hxh hz, ha _ hb hz, heq hz]
    · have ht := taylor_of_second (F := F) (D := D) hr hM
        (fun y hy => (hf y hy).1) (fun y hy => (hf y hy).2.1) hx hh
      change ‖F (x+h) - F x - D x h‖ ^ 2 ≤ _
      calc
        _ ≤ (M * ‖h‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
        _ = _ := by ring

theorem sum_bound {m : ℕ} {P : Fin m → ℝ → Prop} {M t : ℝ}
    (ht : 0 ≤ t) (h : ∀ i, ∃ a, P i a ∧ a ≤ M ^ 2 * t) :
    ∃ a : Fin m → ℝ, (∀ i, P i (a i)) ∧ ∑ i, a i ≤ ((m : ℝ) * M ^ 2 + 1) * t := by
  choose a ha hb using h
  refine ⟨a, ha, ?_⟩
  calc
    _ ≤ ∑ _i : Fin m, M ^ 2 * t := Finset.sum_le_sum fun i _ => hb i
    _ = (m : ℝ) * M ^ 2 * t := by simp [mul_assoc]
    _ ≤ _ := by rw [add_mul, one_mul]; exact le_add_of_nonneg_right ht

theorem reduce_core (hreg : BufferRegular) (hgeo : CoordinateExpression)
    (hsup : Superposition) : UniformCoreDiff := by
  intro I g w hg hw hmov
  obtain ⟨R,C,idx,hR,hC,hm⟩ := hmov
  obtain ⟨B,T,hB,hT,hemb⟩ := hw.2.2.2.2.1
  obtain ⟨A,hA,heq⟩ := hgeo I g hg idx
  have hk : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  let ρ := min (2*R) T
  let K := max B C
  have hρ : 0 < ρ := lt_min (by positivity) hT
  have hK : 0 < K := hB.trans_le (le_max_left _ _)
  have hρR : ρ ≤ 2 * R := min_le_left _ _
  have hρT : ρ ≤ T := min_le_right _ _
  have hBK : B ≤ K := le_max_left _ _
  have hCK : C ≤ K := le_max_right _ _
  obtain ⟨r,M,hr,hrρ,hM,hs⟩ :=
    hsup g.D.P g.D.S.E I.r (Module.finrank ℝ I.V) g.c.m g.D.k hk A hA ρ K hρ hK
  refine ⟨r/3,(g.c.m : ℝ) * M ^ 2 + 1,by positivity,by positivity,?_⟩
  filter_upwards [hs,hm,hemb,hw.2.2.2.2.2] with p hsp hmp heb hwp
  obtain ⟨t,ht⟩ := hmp
  have hd : ∀ x ∈ Metric.ball (0 : (w.f p).X) ρ, x ∈ w.dom p := by
    intro x hx
    rw [Metric.mem_ball,dist_zero_right] at hx
    exact (heb x).1 (hx.le.trans hρT)
  have hp := (hd 0 (Metric.mem_ball_self hρ)).1
  have hargs : ∀ x ∈ Metric.ball (0 : (w.f p).X) ρ, ∀ i, ∀ z ∈ disk 2,
      ContDiffAt ℝ ∞ (A i) (arg p (w.coeff p) t (field w p i) x z) ∧
        A i (arg p (w.coeff p) t (field w p i) x z) =
         g.coreForm p (w.form p ((w.f p).F x)) i z := by
    intro x hx i
    refine heq w p hwp.2.1 t x (hd x hx) ?_ i ?_
    · intro j
      have ht' := (ht j).2 x (Metric.ball_subset_ball hρR hx)
      exact ⟨ht'.1, ht'.2.1⟩
    · obtain ⟨a,ha,_⟩ := source_disk hwp.1 i x
      exact (hreg _ _ hk _ a ha 1 (by omega)).differentiableOn (by simp)
  have hl : ∀ i, Lift (g.D.k-1) r M
      (fun x z => A i (arg p (w.coeff p) t (field w p i) x z)) := by
    intro i
    refine hsp i _ (w.coeff p) t (field w p i) ?_ ?_ (source_disk hwp.1 i) ?_ ?_ ?_
    · intro x
      exact (heb x).2.1.trans (mul_le_mul_of_nonneg_right hBK (norm_nonneg x))
    · intro j
      refine ⟨(ht j).1.mono (Metric.ball_subset_ball hρR),?_⟩
      intro x hx
      have ht' := (ht j).2 x (Metric.ball_subset_ball hρR hx)
      exact ⟨ht'.1,ht'.2.2.1.trans hCK,ht'.2.2.2.trans hCK⟩
    · intro x
      obtain ⟨a,ha,_⟩ := source_disk hwp.1 i x
      exact hreg _ _ hk _ a ha
    · intro x z hz l hl
      exact ((heb x).2.2.1 i z hz l hl).trans (mul_le_mul_of_nonneg_right hBK (norm_nonneg x))
    · exact fun x hx z hz => (hargs x hx i z hz).1
  intro x hx
  have hest := fun i => lift_estimates hr hM hg hp hwp.2.1 i _ (hl i)
    (fun y hy z hz => (hargs y (Metric.ball_subset_ball hrρ hy) i z hz).2) x hx
  refine ⟨?_,?_,?_⟩
  · intro h
    choose a ha using fun i => (hest i).1 h
    exact ⟨a,ha⟩
  · intro h
    rw [mul_assoc ((g.c.m : ℝ) * M ^ 2 + 1)]
    refine sum_bound (by positivity) ?_
    intro i
    simpa only [mul_assoc] using (hest i).2.1 h
  · intro h hh
    exact sum_bound (by positivity) (fun i => (hest i).2.2 h hh)

/-- The core contribution to the uniform differential estimate (Pardon B.8.2). -/
theorem proved : UniformCoreDiff :=
  reduce_core
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Buffer.Basic.proved
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula.Basic.proved
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Compose.Basic.proved

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Basic
