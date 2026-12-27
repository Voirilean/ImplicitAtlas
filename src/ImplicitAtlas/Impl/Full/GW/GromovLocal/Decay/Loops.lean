import ImplicitAtlas.Impl.Full.GW.GromovLocal.Decay.Cylinder

/-! Short loops of a holomorphic annulus and their local actions. -/

noncomputable section
open Set Metric Filter MeasureTheory
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.GW
open scoped ContDiff Manifold Topology Real

namespace ImplicitAtlas.Impl.Full.GW.GromovLocal.Decay

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} (J : TameJ M)
  [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E]

/-- The loops of `u` read in the chart at `i`. -/
def loopFam (u : ℂ → X) (i : X) : ℝ × ℝ → E := fun p => chartAt E i (u (cexp p))

/-- The energy flux through the loop at height `s`. -/
def flux (u : ℂ → X) (s : ℝ) : ℝ := ∫ t in Icc (-π) π, cylDensity J u (s, t)

/-- The local action of the loop at height `s`, computed in the chart at `i`. -/
def area (_J : TameJ M) (u : ℂ → X) (i : X) (s : ℝ) : ℝ := coneArea (formCLM M.symp i) (loopFam u i) s

/-- The heights whose loop lies in the chart at `i`. -/
def goodSet (u : ℂ → X) (a b : ℝ) (i : X) : Set ℝ :=
  {s | s ∈ Ioo a b ∧ ∀ t, u (cexp (s, t)) ∈ (chartAt E i).source}

theorem cexp_mem_annulus {a b : ℝ} {p : ℝ × ℝ} :
    cexp p ∈ annulus (Real.exp a) (Real.exp b) ↔ p.1 ∈ Ioo a b := by
  show (Real.exp a < ‖cexp p‖ ∧ ‖cexp p‖ < Real.exp b) ↔ _
  rw [norm_cexp, Real.exp_lt_exp, Real.exp_lt_exp]
  rfl

variable {J} {u : ℂ → X} {a b : ℝ}

theorem continuousAt_cyl (h : HolomorphicOn J u (annulus (Real.exp a) (Real.exp b)))
    {p : ℝ × ℝ} (hp : p.1 ∈ Ioo a b) : ContinuousAt (fun q => u (cexp q)) p :=
  (contMDiffAt_cyl h (isOpen_annulus _ _) (cexp_mem_annulus.2 hp)).continuousAt

theorem isOpen_goodSet (h : HolomorphicOn J u (annulus (Real.exp a) (Real.exp b))) (i : X) :
    IsOpen (goodSet (E := E) u a b i) := by
  have key : ∀ s, (∀ t : ℝ, u (cexp (s, t)) ∈ (chartAt E i).source) ↔
      ∀ t ∈ Icc (-π) π, u (cexp (s, t)) ∈ (chartAt E i).source := by
    intro s
    refine ⟨fun h t _ => h t, fun h t => ?_⟩
    have per : Function.Periodic (fun t => u (cexp (s, t))) (2 * π) := fun t => by
      simp only [cexp_period]
    obtain ⟨y, hy, e⟩ := per.exists_mem_Ico (by positivity) t (-π)
    have e' : u (cexp (s, t)) = u (cexp (s, y)) := e
    rw [e']
    exact h y ⟨hy.1, hy.2.le.trans_eq (by ring)⟩
  refine isOpen_iff_mem_nhds.2 fun s hs => ?_
  have h1 : ∀ᶠ s' in 𝓝 s, ∀ t ∈ Icc (-π) π, u (cexp (s', t)) ∈ (chartAt E i).source := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := s)
      (P := fun s' t => u (cexp (s', t)) ∈ (chartAt E i).source) (fun t _ => ?_)
    have hc := continuousAt_cyl h (p := (s, t)) hs.1
    exact hc.preimage_mem_nhds ((chartAt E i).open_source.mem_nhds (hs.2 t))
  filter_upwards [h1, isOpen_Ioo.mem_nhds hs.1] with s' h' h''
  exact ⟨h'', (key s').2 h'⟩

theorem contDiffOn_loopFam (h : HolomorphicOn J u (annulus (Real.exp a) (Real.exp b))) (i : X) :
    ContDiffOn ℝ ∞ (loopFam (E := E) u i) (goodSet (E := E) u a b i ×ˢ univ) := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  rw [← contMDiffAt_iff_contDiffAt]
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (fun q => u (cexp q)) p :=
    contMDiffAt_cyl h (isOpen_annulus _ _) (cexp_mem_annulus.2 hp.1.1)
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E i) (u (cexp p)) :=
    (contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := ∞) (x := i)).contMDiffAt
      ((chartAt E i).open_source.mem_nhds (hp.1.2 p.2))
  exact h2.comp p h1

theorem loopFam_periodic (i : X) (s t : ℝ) :
    loopFam (E := E) u i (s, t + 2 * π) = loopFam (E := E) u i (s, t) := by
  simp only [loopFam, cexp_period]

theorem fderiv_loopFam (h : HolomorphicOn J u (annulus (Real.exp a) (Real.exp b))) {i : X}
    {p : ℝ × ℝ} (hp : p.1 ∈ Ioo a b) (hs : u (cexp p) ∈ (chartAt E i).source) (c : ℝ × ℝ) :
    fderiv ℝ (loopFam (E := E) u i) p c = dchart i (u (cexp p))
      (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (u ∘ cexp) p c) := by
  have h1 := mdifferentiableAt_chartAt (E := E) hs
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (u ∘ cexp) p :=
    mdifferentiableAt_cyl h (isOpen_annulus _ _) (cexp_mem_annulus.2 hp)
  have e : loopFam (E := E) u i = chartAt E i ∘ (u ∘ cexp) := rfl
  rw [e, ← mfderiv_eq_fderiv, mfderiv_comp p (by exact h1) h2]
  rfl

theorem pull_loopFam (h : HolomorphicOn J u (annulus (Real.exp a) (Real.exp b))) {i : X}
    {p : ℝ × ℝ} (hp : p.1 ∈ Ioo a b) (hs : u (cexp p) ∈ (chartAt E i).source) :
    pull (formCLM M.symp i) (loopFam (E := E) u i) (1, 0) (0, 1) p = cylDensity J u p := by
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (u ∘ cexp) p :=
    mdifferentiableAt_cyl h (isOpen_annulus _ _) (cexp_mem_annulus.2 hp)
  have e : loopFam (E := E) u i = chartAt E i ∘ (u ∘ cexp) := rfl
  rw [e, formCLM_pull M.symp h2 hs]
  exact mpull_cyl h (isOpen_annulus _ _) (cexp_mem_annulus.2 hp)

theorem jCoord_dchart (i : X) {q : X} (hq : q ∈ (chartAt E i).source) (v : E) :
    jCoord J.ac i (chartAt E i q) (dchart i q v) =
      dchart i q (show E from J.ac.endo q v) := by
  unfold jCoord
  rw [dsymm_dchart hq]
  have h := (chartAt E i).left_inv hq
  exact congrArg (fun z => dchart i z (show E from J.ac.endo z v)) h

variable {ρ ρ' B c L : ℝ} {pts : Finset X} {K : X → Set X}

/-- The speed of a loop is controlled by the energy density. -/
theorem speed_bound (hD : ChartData M.symp J.ac ρ ρ' B c L pts K)
    (h : HolomorphicOn J u (annulus (Real.exp a) (Real.exp b))) {i q : X} (hi : i ∈ pts)
    (hq : q ∈ K i) {p : ℝ × ℝ} (hp : p.1 ∈ Ioo a b) (hs : u (cexp p) ∈ (chartAt E i).source)
    (hb : loopFam (E := E) u i p ∈ closedBall (chartAt E i q) ρ) :
    ‖fderiv ℝ (loopFam (E := E) u i) p (0, 1)‖ ^ 2 ≤ L ^ 2 / c * cylDensity J u p := by
  set y := loopFam (E := E) u i p with hy
  set a1 := fderiv ℝ (loopFam (E := E) u i) p (1, 0) with ha1
  set a2 := fderiv ℝ (loopFam (E := E) u i) p (0, 1) with ha2
  have hJ : jCoord J.ac i y a1 = a2 := by
    have e1 := fderiv_loopFam h hp hs (1, 0)
    have e2 := fderiv_loopFam h hp hs (0, 1)
    rw [← ha1] at e1
    rw [← ha2] at e2
    rw [hy, e1, e2, mfderiv_cyl_snd h (isOpen_annulus _ _) (cexp_mem_annulus.2 hp)]
    exact jCoord_dchart i hs _
  have hF : formCLM M.symp i y a1 a2 = cylDensity J u p := pull_loopFam h hp hs
  obtain ⟨-, hv⟩ := hD.bound i hi q hq y hb
  obtain ⟨h1, h2⟩ := hv a1
  rw [hJ] at h1 h2
  rw [hF] at h1
  have h3 : ‖a2‖ ^ 2 ≤ L ^ 2 * ‖a1‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  refine h3.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hD.posc, mul_assoc, mul_comm (‖a1‖ ^ 2)]
  exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)

/-- A loop whose speed is small stays near its base point. -/
theorem small_loop [T2Space X] (hD : ChartData M.symp J.ac ρ ρ' B c L pts K)
    (h : HolomorphicOn J u (annulus (Real.exp a) (Real.exp b))) {i : X} (hi : i ∈ pts) {s η : ℝ}
    (hs : s ∈ Ioo a b) (hK : u (cexp (s, -π)) ∈ K i) (hη : ∀ t, cylDensity J u (s, t) ≤ η)
    (hsmall : L ^ 2 / c * η ≤ (ρ' / (16 * π)) ^ 2) (t : ℝ) :
    u (cexp (s, t)) ∈ (chartAt E i).source ∧
      dist (loopFam (E := E) u i (s, t)) (loopFam (E := E) u i (s, -π)) < ρ' / 2 := by
  set φ := chartAt E i with hφ
  set w : ℝ → X := fun t => u (cexp (s, t)) with hw
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun t =>
    (continuousAt_cyl h (p := (s, t)) hs).comp
      (continuous_const.prod_mk continuous_id).continuousAt
  have hps : w (-π) ∈ φ.source := hD.source i hi hK
  set y0 := φ (w (-π)) with hy0
  have hρ' := hD.posρ'
  have hballρ : closedBall y0 (ρ' / 2) ⊆ closedBall y0 ρ :=
    closedBall_subset_closedBall (by linarith [hD.le])
  have hballt : closedBall y0 (ρ' / 2) ⊆ φ.target := hballρ.trans (hD.ball i hi _ hK)
  have main : ∀ t ∈ Icc (-π) π, w t ∈ φ.source ∧ dist (φ (w t)) y0 < ρ' / 2 := by
    set O : Set X := φ.source ∩ φ ⁻¹' ball y0 (ρ' / 2) with hO
    have hOo : IsOpen O := φ.isOpen_inter_preimage isOpen_ball
    set bad : Set ℝ := Icc (-π) π ∩ w ⁻¹' Oᶜ with hbad
    have hbc : IsClosed bad := isClosed_Icc.inter (hOo.isClosed_compl.preimage hwc)
    have hempty : bad = ∅ := by
      by_contra hne
      have hne' : bad.Nonempty := nonempty_iff_ne_empty.2 hne
      have hbdd : BddBelow bad := ⟨-π, fun x hx => hx.1.1⟩
      set t0 := sInf bad with ht0
      have ht0m : t0 ∈ bad := hbc.csInf_mem hne' hbdd
      have h0O : w (-π) ∈ O := ⟨hps, mem_ball_self (by linarith)⟩
      have ht0π : -π < t0 := by
        rcases ht0m.1.1.lt_or_eq with h | h
        · exact h
        · exact absurd h0O (by rw [h]; exact ht0m.2)
      have hbefore : ∀ x ∈ Ico (-π) t0, w x ∈ O := by
        intro x hx
        by_contra hxO
        have : x ∈ bad := ⟨⟨hx.1, hx.2.le.trans ht0m.1.2⟩, hxO⟩
        exact absurd (csInf_le hbdd this) (not_le.2 hx.2)
      set C : Set X := φ.symm '' closedBall y0 (ρ' / 2) with hC
      have hCc : IsClosed C := by
        have : ProperSpace E := FiniteDimensional.proper ℝ E
        exact ((isCompact_closedBall _ _).image_of_continuousOn
          (φ.continuousOn_symm.mono hballt)).isClosed
      have hCsub : ∀ x ∈ C, x ∈ φ.source ∧ φ x ∈ closedBall y0 (ρ' / 2) := by
        rintro _ ⟨y, hy, rfl⟩
        refine ⟨φ.map_target (hballt hy), ?_⟩
        rw [φ.right_inv (hballt hy)]
        exact hy
      have hin : ∀ x ∈ Icc (-π) t0, w x ∈ C := by
        have h1 : Ico (-π) t0 ⊆ w ⁻¹' C := by
          intro x hx
          have hxO := hbefore x hx
          exact ⟨φ (w x), ball_subset_closedBall hxO.2, φ.left_inv hxO.1⟩
        have h2 := closure_minimal h1 (hCc.preimage hwc)
        rw [closure_Ico ht0π.ne] at h2
        exact fun x hx => h2 hx
      have hspeed : ∀ x ∈ Icc (-π) t0,
          HasDerivAt (fun x => φ (w x)) (fderiv ℝ (loopFam (E := E) u i) (s, x) (0, 1)) x ∧
            ‖fderiv ℝ (loopFam (E := E) u i) (s, x) (0, 1)‖ ≤ ρ' / (16 * π) := by
        intro x hx
        have hxC := hCsub _ (hin x hx)
        have hd : DifferentiableAt ℝ (loopFam (E := E) u i) (s, x) := by
          have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (u ∘ cexp) (s, x) :=
            mdifferentiableAt_cyl h (isOpen_annulus _ _) (cexp_mem_annulus.2 hs)
          have h3 := (mdifferentiableAt_chartAt (E := E) (x := i) (q := u (cexp (s, x)))
            hxC.1).comp (s, x) h2
          exact mdifferentiableAt_iff_differentiableAt.1 h3
        constructor
        · have hl : HasDerivAt (fun x : ℝ => ((s, x) : ℝ × ℝ)) (0, 1) x :=
            (hasDerivAt_const x s).prod (hasDerivAt_id x)
          exact hd.hasFDerivAt.comp_hasDerivAt x hl
        · have hsq := speed_bound hD h hi hK (p := (s, x)) hs hxC.1 (hballρ hxC.2)
          have h4 : L ^ 2 / c * cylDensity J u (s, x) ≤ (ρ' / (16 * π)) ^ 2 :=
            (mul_le_mul_of_nonneg_left (hη x)
              (div_nonneg (sq_nonneg _) hD.posc.le)).trans hsmall
          have h5 : 0 ≤ ρ' / (16 * π) := by positivity
          exact abs_le_of_sq_le_sq' (hsq.trans h4) h5 |>.2
      have hmv := (convex_Icc (-π) t0).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun x => φ (w x))
        (f' := fun x => fderiv ℝ (loopFam (E := E) u i) (s, x) (0, 1))
        (fun x hx => (hspeed x hx).1.hasDerivWithinAt) (fun x hx => (hspeed x hx).2)
        (left_mem_Icc.2 ht0π.le) (right_mem_Icc.2 ht0π.le)
      have hlt : dist (φ (w t0)) y0 < ρ' / 2 := by
        rw [dist_eq_norm]
        refine hmv.trans_lt ?_
        have h1 : ‖t0 - -π‖ ≤ 2 * π := by
          rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
          linarith [ht0m.1.2]
        refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_lt ?_
        have h2 : ρ' / (16 * π) * (2 * π) = ρ' / 8 := by
          field_simp
          ring
        rw [h2]
        linarith
      exact ht0m.2 ⟨(hCsub _ (hin t0 (right_mem_Icc.2 ht0π.le))).1, hlt⟩
    intro t ht
    by_contra hcon
    have : t ∈ bad := ⟨ht, fun hO' => hcon ⟨hO'.1, hO'.2⟩⟩
    rw [hempty] at this
    exact this
  have per : Function.Periodic w (2 * π) := fun t => by simp only [hw, cexp_period]
  obtain ⟨y, hy, e⟩ := per.exists_mem_Ico (by positivity) t (-π)
  have h1 := main y ⟨hy.1, hy.2.le.trans_eq (by ring)⟩
  rw [← e] at h1
  exact h1

/-- The local action is bounded by the energy flux. -/
theorem area_bound (hD : ChartData M.symp J.ac ρ ρ' B c L pts K)
    (h : HolomorphicOn J u (annulus (Real.exp a) (Real.exp b))) {i : X} (hi : i ∈ pts) {s : ℝ}
    (hg : s ∈ goodSet (E := E) u a b i) (hK : u (cexp (s, -π)) ∈ K i)
    (hsm : ∀ t, dist (loopFam (E := E) u i (s, t)) (loopFam (E := E) u i (s, -π)) < ρ' / 2) :
    |area J u i s| ≤ 2 * π * B * (L ^ 2 / c) * flux J u s := by
  set V := loopFam (E := E) u i with hV
  have hJo := isOpen_goodSet (E := E) h i
  have hVs := contDiffOn_loopFam (E := E) h i
  set v : ℝ → E := fun t => fderiv ℝ V (s, t) (0, 1) with hv
  have hvc : Continuous v := by
    have h1 : ContinuousOn (fderiv ℝ V) (goodSet (E := E) u a b i ×ˢ univ) :=
      (hVs.fderiv_of_isOpen (m := ∞) (hJo.prod isOpen_univ) (by norm_cast)).continuousOn
    exact (h1.comp_continuous (continuous_const.prod_mk continuous_id)
      (fun t => ⟨hg, mem_univ _⟩)).clm_apply continuous_const
  have hπ : -π ≤ π := by linarith [Real.pi_pos]
  set D := ∫ t in Icc (-π) π, ‖v t‖ with hDdef
  have hD0 : 0 ≤ D := integral_nonneg fun t => norm_nonneg _
  have hvi : IntegrableOn (fun t => ‖v t‖) (Icc (-π) π) :=
    hvc.norm.continuousOn.integrableOn_compact isCompact_Icc
  have hdiff : ∀ t ∈ Icc (-π) π, ‖V (s, t) - V (s, -π)‖ ≤ D := by
    intro t ht
    have hder : ∀ x : ℝ, HasDerivAt (fun x => V (s, x)) (v x) x := fun x => by
      have hd : DifferentiableAt ℝ V (s, x) :=
        (hVs.contDiffAt ((hJo.prod isOpen_univ).mem_nhds ⟨hg, mem_univ _⟩)).differentiableAt
          (by norm_num)
      have hl : HasDerivAt (fun x : ℝ => ((s, x) : ℝ × ℝ)) (0, 1) x :=
        (hasDerivAt_const x s).prod (hasDerivAt_id x)
      exact hd.hasFDerivAt.comp_hasDerivAt x hl
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -π) (b := t)
      (fun x _ => hder x) (hvc.intervalIntegrable _ _)
    rw [← hftc]
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
    rw [intervalIntegral.integral_of_le ht.1]
    refine setIntegral_mono_set hvi (Eventually.of_forall fun _ => norm_nonneg _)
      (HasSubset.Subset.eventuallyLE ?_)
    exact fun x hx => ⟨hx.1.le, hx.2.trans ht.2⟩
  have hdens : ∀ y ∈ box, ‖density (formCLM M.symp i) V s y‖ ≤ B * D * ‖v y.1‖ := by
    intro y hy
    obtain ⟨ht, hτ⟩ := hy
    have hf := fderiv_cone hJo hVs hg y.2 y.1
    have hcone : cone V (s, y.2, y.1) ∈ closedBall (chartAt E i (u (cexp (s, -π)))) ρ := by
      have hbc := convex_closedBall (chartAt E i (u (cexp (s, -π)))) ρ
      have h0 : V (s, -π) ∈ closedBall (chartAt E i (u (cexp (s, -π)))) ρ :=
        mem_closedBall_self (by linarith [hD.posρ', hD.le])
      have h1 : V (s, y.1) ∈ closedBall (chartAt E i (u (cexp (s, -π)))) ρ := by
        rw [mem_closedBall]
        have h2 : dist (V (s, y.1)) (chartAt E i (u (cexp (s, -π)))) < ρ' / 2 := hsm y.1
        linarith [hD.le, hD.posρ']
      have h2 := hbc h0 h1 (sub_nonneg.2 hτ.2) hτ.1 (by ring)
      have e : cone V (s, y.2, y.1) = (1 - y.2) • V (s, -π) + y.2 • V (s, y.1) := by
        simp only [cone]
        module
      rw [e]
      exact h2
    have hB := (hD.bound i hi _ hK _ hcone).1
    show ‖formCLM M.symp i (cone V (s, y.2, y.1)) (fderiv ℝ (cone V) (s, y.2, y.1) (0, 1, 0))
      (fderiv ℝ (cone V) (s, y.2, y.1) (0, 0, 1))‖ ≤ _
    rw [hf.1, hf.2.1]
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    have h3 : ‖y.2 • v y.1‖ ≤ ‖v y.1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hτ.2
    exact mul_le_mul (mul_le_mul hB (hdiff y.1 ht) (norm_nonneg _) hD.posB.le) h3
      (norm_nonneg _) (mul_nonneg hD.posB.le hD0)
  have hbound : |area J u i s| ≤ B * D * D := by
    have hgi : IntegrableOn (fun y : ℝ × ℝ => B * D * ‖v y.1‖) box :=
      (continuous_const.mul (hvc.norm.comp continuous_fst)).continuousOn.integrableOn_compact
        isCompact_box
    have h1 := norm_integral_le_of_norm_le (μ := volume.restrict box)
      (f := fun y => density (formCLM M.symp i) V s y) hgi
      ((ae_restrict_iff' isCompact_box.measurableSet).2 (Eventually.of_forall hdens))
    rw [Real.norm_eq_abs] at h1
    refine h1.trans_eq ?_
    have hprod : volume.restrict box =
        (volume.restrict (Icc (-π) π)).prod (volume.restrict (Icc (0 : ℝ) 1)) := by
      rw [box, Measure.volume_eq_prod, Measure.prod_restrict]
    rw [hprod, integral_prod _ (by rw [← hprod]; exact hgi)]
    simp only [integral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one, ENNReal.one_toReal, one_smul]
    rw [integral_mul_left]
  have hcs : D ^ 2 ≤ 2 * π * ∫ t in Icc (-π) π, ‖v t‖ ^ 2 := by
    set m := D / (2 * π) with hm
    have hsq : IntegrableOn (fun t => ‖v t‖ ^ 2) (Icc (-π) π) :=
      (hvc.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
    have h0 : 0 ≤ ∫ t in Icc (-π) π, (‖v t‖ - m) ^ 2 := integral_nonneg fun t => sq_nonneg _
    have e : (∫ t in Icc (-π) π, (‖v t‖ - m) ^ 2) =
        (∫ t in Icc (-π) π, ‖v t‖ ^ 2) - 2 * m * D + 2 * π * m ^ 2 := by
      have h1 : (fun t => (‖v t‖ - m) ^ 2) =
          fun t => ‖v t‖ ^ 2 - 2 * m * ‖v t‖ + m ^ 2 := by
        funext t
        ring
      have hc : IntegrableOn (fun _ : ℝ => m ^ 2) (Icc (-π) π) :=
        continuous_const.continuousOn.integrableOn_compact isCompact_Icc
      rw [h1, integral_add (hsq.sub' (hvi.const_mul (2 * m))) hc,
        integral_sub hsq (hvi.const_mul (2 * m)), integral_mul_left, integral_const,
        Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
      ring
    rw [e] at h0
    have hπ0 : (0 : ℝ) < 2 * π := by positivity
    have h2 : 2 * π * ((∫ t in Icc (-π) π, ‖v t‖ ^ 2) - 2 * m * D + 2 * π * m ^ 2) =
        2 * π * (∫ t in Icc (-π) π, ‖v t‖ ^ 2) - D ^ 2 := by
      rw [hm]
      field_simp
      ring
    have h3 := mul_nonneg hπ0.le h0
    rw [h2] at h3
    linarith
  have hflux : (∫ t in Icc (-π) π, ‖v t‖ ^ 2) ≤ L ^ 2 / c * flux J u s := by
    have hsq : IntegrableOn (fun t => ‖v t‖ ^ 2) (Icc (-π) π) :=
      (hvc.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
    have hFc : Continuous fun t => cylDensity J u (s, t) := by
      have h1 : ContinuousOn (pull (formCLM M.symp i) V (1, 0) (0, 1))
          (goodSet (E := E) u a b i ×ˢ univ) := by
        refine (contDiffOn_pull (closedTwoForm_formCLM M.symp i).smooth (hJo.prod isOpen_univ)
          hVs (fun q hq => ?_) _ _).continuousOn
        exact (chartAt E i).map_source (hq.1.2 q.2)
      have h2 := h1.comp_continuous (continuous_const.prod_mk continuous_id)
        (fun t => show (s, t) ∈ _ from ⟨hg, mem_univ _⟩)
      refine h2.congr fun t => ?_
      exact pull_loopFam h hg.1 (hg.2 t)
    rw [flux, ← integral_mul_left]
    refine setIntegral_mono_on hsq
      ((continuous_const.mul hFc).continuousOn.integrableOn_compact isCompact_Icc)
      measurableSet_Icc fun t _ => ?_
    refine speed_bound hD h hi hK hg.1 (hg.2 t) ?_
    rw [mem_closedBall]
    have h2 : dist (V (s, t)) (chartAt E i (u (cexp (s, -π)))) < ρ' / 2 := hsm t
    show dist (V (s, t)) (chartAt E i (u (cexp (s, -π)))) ≤ ρ
    linarith [hD.le, hD.posρ']
  refine hbound.trans ?_
  have h1 : D ^ 2 ≤ 2 * π * (L ^ 2 / c * flux J u s) :=
    hcs.trans (mul_le_mul_of_nonneg_left hflux (by positivity))
  calc B * D * D = B * D ^ 2 := by ring
    _ ≤ B * (2 * π * (L ^ 2 / c * flux J u s)) := mul_le_mul_of_nonneg_left h1 hD.posB.le
    _ = 2 * π * B * (L ^ 2 / c) * flux J u s := by ring

/-- The derivative of the local action is the energy flux. -/
theorem hasDerivAt_area (hD : ChartData M.symp J.ac ρ ρ' B c L pts K)
    (h : HolomorphicOn J u (annulus (Real.exp a) (Real.exp b))) {i : X} (hi : i ∈ pts)
    {I : Set ℝ} (hI : IsOpen I) (hIg : I ⊆ goodSet (E := E) u a b i)
    (hsm : ∀ s ∈ I, ∀ t,
      dist (loopFam (E := E) u i (s, t)) (loopFam (E := E) u i (s, -π)) < ρ' / 2)
    {s0 : ℝ} (hs0 : s0 ∈ I) (hK : u (cexp (s0, -π)) ∈ K i) :
    HasDerivAt (area J u i) (flux J u s0) s0 := by
  set V := loopFam (E := E) u i with hV
  have hρ' := hD.posρ'
  set y0 := V (s0, -π) with hy0
  have hVs : ContDiffOn ℝ ∞ V (I ×ˢ univ) :=
    (contDiffOn_loopFam (E := E) h i).mono (prod_mono hIg subset_rfl)
  have hbase : ContinuousOn (fun s => V (s, -π)) I :=
    hVs.continuousOn.comp (continuous_id.prod_mk continuous_const).continuousOn
      (fun s hs => ⟨hs, mem_univ _⟩)
  set I' : Set ℝ := I ∩ (fun s => V (s, -π)) ⁻¹' ball y0 (ρ' / 2) with hI'
  have hI'o : IsOpen I' := hbase.isOpen_inter_preimage hI isOpen_ball
  have hs0' : s0 ∈ I' := ⟨hs0, mem_ball_self (by linarith)⟩
  have hBU : ball y0 ρ' ⊆ (chartAt E i).target := by
    refine (ball_subset_closedBall.trans (closedBall_subset_closedBall hD.le)).trans ?_
    exact hD.ball i hi _ hK
  have hVB : ∀ s ∈ I', ∀ t, V (s, t) ∈ ball y0 ρ' := by
    intro s hs t
    rw [mem_ball]
    have h1 := hsm s hs.1 t
    have h2 : dist (V (s, -π)) y0 < ρ' / 2 := hs.2
    exact (dist_triangle _ (V (s, -π)) _).trans_lt (by linarith)
  have hder := hasDerivAt_coneArea (closedTwoForm_formCLM M.symp i) isOpen_ball (convex_ball _ _)
    hBU hI'o (hVs.mono (prod_mono inter_subset_left subset_rfl))
    (fun s t => loopFam_periodic i s t) hVB hs0'
  refine hder.congr_deriv ?_
  refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  exact pull_loopFam h (hIg hs0).1 ((hIg hs0).2 t)

/-- The local action does not depend on the chart. -/
theorem area_eq (hD : ChartData M.symp J.ac ρ ρ' B c L pts K)
    (h : HolomorphicOn J u (annulus (Real.exp a) (Real.exp b))) {i j : X} (hi : i ∈ pts)
    (hj : j ∈ pts) {s : ℝ} (hgi : s ∈ goodSet (E := E) u a b i)
    (hgj : s ∈ goodSet (E := E) u a b j) (hKi : u (cexp (s, -π)) ∈ K i)
    (hKj : u (cexp (s, -π)) ∈ K j)
    (hsm : ∀ t, dist (loopFam (E := E) u i (s, t)) (loopFam (E := E) u i (s, -π)) < ρ' / 2) :
    area J u i s = area J u j s := by
  set φ := chartAt E i with hφ
  set ψ := chartAt E j with hψ
  set p := u (cexp (s, -π)) with hp
  set Vi := loopFam (E := E) u i with hVi
  set Vj := loopFam (E := E) u j with hVj
  set c0 := Vi (s, -π) with hc0
  have hρ' := hD.posρ'
  have hc0p : c0 = φ p := rfl
  have hpi : p ∈ φ.source := hD.source i hi hKi
  have hVis := contDiffOn_loopFam (E := E) h i
  have hVjs := contDiffOn_loopFam (E := E) h j
  have hIi := isOpen_goodSet (E := E) h i
  have hIj := isOpen_goodSet (E := E) h j
  set W : ℝ × ℝ → E := fun q => c0 + q.1 • (Vi (s, q.2) - c0) with hW
  set I : Set ℝ := Ioo (-(3 / 2)) (3 / 2) with hI
  have hWd : ∀ q ∈ I ×ˢ (univ : Set ℝ), dist (W q) (φ p) < ρ' := by
    intro q hq
    rw [← hc0p, dist_eq_norm]
    have e : W q - c0 = q.1 • (Vi (s, q.2) - c0) := by simp [hW]
    rw [e, norm_smul, Real.norm_eq_abs]
    have h1 : |q.1| ≤ 3 / 2 := abs_le.2 ⟨hq.1.1.le, hq.1.2.le⟩
    have h2 : ‖Vi (s, q.2) - c0‖ < ρ' / 2 := by
      rw [← dist_eq_norm]
      exact hsm q.2
    calc |q.1| * ‖Vi (s, q.2) - c0‖ ≤ 3 / 2 * ‖Vi (s, q.2) - c0‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ < ρ' := by linarith
  have htr : ∀ q ∈ I ×ˢ (univ : Set ℝ), W q ∈ φ.target ∧ φ.symm (W q) ∈ ψ.source ∧
      dist (ψ (φ.symm (W q))) (ψ p) < ρ := fun q hq =>
    hD.trans i hi j hj p hKi hKj (W q) (hWd q hq)
  have hVit : ContDiff ℝ ∞ fun t : ℝ => Vi (s, t) :=
    contDiffOn_univ.1 (hVis.comp (contDiff_const.prod contDiff_id).contDiffOn
      (fun t _ => ⟨hgi, mem_univ _⟩))
  have hWs : ContDiff ℝ ∞ W :=
    contDiff_const.add (contDiff_fst.smul ((hVit.comp contDiff_snd).sub contDiff_const))
  set m : ℝ × ℝ → X := fun q => φ.symm (W q) with hm
  have hmd : ∀ q ∈ I ×ˢ (univ : Set ℝ), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ m q := by
    intro q hq
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm (W q) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := ∞) (x := i)).contMDiffAt
        (φ.open_target.mem_nhds (htr q hq).1)
    exact h1.comp q hWs.contMDiff.contMDiffAt
  set V' : ℝ × ℝ → E := fun q => ψ (m q) with hV'
  have hIo : IsOpen (I ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hV's : ContDiffOn ℝ ∞ V' (I ×ˢ univ) := by
    intro q hq
    refine ContDiffAt.contDiffWithinAt ?_
    rw [← contMDiffAt_iff_contDiffAt]
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ (m q) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := ∞) (x := j)).contMDiffAt
        (ψ.open_source.mem_nhds (htr q hq).2.1)
    exact h2.comp q (hmd q hq)
  have hper : ∀ σ t, V' (σ, t + 2 * π) = V' (σ, t) := by
    intro σ t
    simp only [hV', hm, hW, hVi, loopFam_periodic]
  have hBU : ball (ψ p) ρ ⊆ ψ.target :=
    ball_subset_closedBall.trans (hD.ball j hj p hKj)
  have hV'B : ∀ σ ∈ I, ∀ t, V' (σ, t) ∈ ball (ψ p) ρ := fun σ hσ t =>
    (htr (σ, t) ⟨hσ, mem_univ _⟩).2.2
  have hsub : Icc (0 : ℝ) 1 ⊆ I := fun σ hσ =>
    ⟨lt_of_lt_of_le (by norm_num) hσ.1, lt_of_le_of_lt hσ.2 (by norm_num)⟩
  have hpull : ∀ σ ∈ I, ∀ t : ℝ, pull (formCLM M.symp j) V' (1, 0) (0, 1) (σ, t) =
      density (formCLM M.symp i) Vi s (t, σ) := by
    intro σ hσ t
    have hq : ((σ, t) : ℝ × ℝ) ∈ I ×ˢ (univ : Set ℝ) := ⟨hσ, mem_univ _⟩
    have hmm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) m (σ, t) :=
      (hmd _ hq).mdifferentiableAt (by norm_num)
    have h1 : pull (formCLM M.symp j) (ψ ∘ m) (1, 0) (0, 1) (σ, t) =
        mpull M.symp m (1, 0) (0, 1) (σ, t) := formCLM_pull M.symp hmm (htr _ hq).2.1 _ _
    have h2 : pull (formCLM M.symp i) (φ ∘ m) (1, 0) (0, 1) (σ, t) =
        mpull M.symp m (1, 0) (0, 1) (σ, t) :=
      formCLM_pull M.symp hmm (φ.map_target (htr _ hq).1) _ _
    have h3 : (φ ∘ m) =ᶠ[𝓝 (σ, t)] W := by
      filter_upwards [hIo.mem_nhds hq] with q hq'
      exact φ.right_inv (htr q hq').1
    have h4 : pull (formCLM M.symp i) (φ ∘ m) (1, 0) (0, 1) (σ, t) =
        pull (formCLM M.symp i) W (1, 0) (0, 1) (σ, t) := by
      simp only [pull, h3.fderiv_eq, h3.eq_of_nhds]
    have h5 : pull (formCLM M.symp j) V' (1, 0) (0, 1) (σ, t) =
        pull (formCLM M.symp i) W (1, 0) (0, 1) (σ, t) := by
      rw [← h4, h2, ← h1]
      rfl
    rw [h5]
    have hd := (hWs.differentiable (by norm_num) (σ, t)).hasFDerivAt
    have hWσ : fderiv ℝ W (σ, t) (1, 0) = Vi (s, t) - c0 := by
      have hl : HasDerivAt (fun x : ℝ => ((x, t) : ℝ × ℝ)) (1, 0) σ :=
        (hasDerivAt_id σ).prod (hasDerivAt_const σ t)
      have h6 : HasDerivAt (fun x : ℝ => W (x, t)) ((1 : ℝ) • (Vi (s, t) - c0)) σ :=
        ((hasDerivAt_id σ).smul_const (Vi (s, t) - c0)).const_add c0
      rw [one_smul] at h6
      have h7 := hd.comp_hasDerivAt σ hl
      exact h7.unique h6
    have hWt : fderiv ℝ W (σ, t) (0, 1) = σ • fderiv ℝ Vi (s, t) (0, 1) := by
      have hl : HasDerivAt (fun x : ℝ => ((σ, x) : ℝ × ℝ)) (0, 1) t :=
        (hasDerivAt_const t σ).prod (hasDerivAt_id t)
      have hVd : DifferentiableAt ℝ Vi (s, t) :=
        (hVis.contDiffAt ((hIi.prod isOpen_univ).mem_nhds ⟨hgi, mem_univ _⟩)).differentiableAt
          (by norm_num)
      have hls : HasDerivAt (fun x : ℝ => ((s, x) : ℝ × ℝ)) (0, 1) t :=
        (hasDerivAt_const t s).prod (hasDerivAt_id t)
      have h6 : HasDerivAt (fun x : ℝ => W (σ, x)) (σ • fderiv ℝ Vi (s, t) (0, 1)) t :=
        (((hVd.hasFDerivAt.comp_hasDerivAt t hls).sub_const c0).const_smul σ).const_add c0
      have h7 := hd.comp_hasDerivAt t hl
      exact h7.unique h6
    have hf := fderiv_cone hIi hVis hgi σ t
    show formCLM M.symp i (W (σ, t)) (fderiv ℝ W (σ, t) (1, 0)) (fderiv ℝ W (σ, t) (0, 1)) =
      formCLM M.symp i (cone Vi (s, σ, t)) (fderiv ℝ (cone Vi) (s, σ, t) (0, 1, 0))
        (fderiv ℝ (cone Vi) (s, σ, t) (0, 0, 1))
    rw [hf.1, hf.2.1, hWσ, hWt]
    rfl
  -- the filling from the constant loop to the loop at height `s`
  have hder : ∀ σ ∈ Icc (0 : ℝ) 1, HasDerivAt (coneArea (formCLM M.symp j) V')
      (∫ t in Icc (-π) π, density (formCLM M.symp i) Vi s (t, σ)) σ := by
    intro σ hσ
    have h1 := hasDerivAt_coneArea (closedTwoForm_formCLM M.symp j) isOpen_ball (convex_ball _ _)
      hBU isOpen_Ioo hV's hper hV'B (hsub hσ)
    refine h1.congr_deriv ?_
    exact setIntegral_congr_fun measurableSet_Icc fun t _ => hpull σ (hsub hσ) t
  have hdc : ContinuousOn (density (formCLM M.symp i) Vi s) box := by
    have hC : ContDiffOn ℝ ∞ (cone Vi) (goodSet (E := E) u a b i ×ˢ univ) :=
      contDiffOn_cone hVis
    have h1 : ContinuousOn (fun q => fderiv ℝ (cone Vi) q) (goodSet (E := E) u a b i ×ˢ univ) :=
      (hC.fderiv_of_isOpen (m := ∞) (hIi.prod isOpen_univ) (by norm_cast)).continuousOn
    have hS : Continuous fun y : ℝ × ℝ => ((s, y.2, y.1) : ℝ × ℝ × ℝ) :=
      continuous_const.prod_mk (continuous_snd.prod_mk continuous_fst)
    have hm' : MapsTo (fun y : ℝ × ℝ => ((s, y.2, y.1) : ℝ × ℝ × ℝ)) box
        (goodSet (E := E) u a b i ×ˢ univ) := fun y _ => ⟨hgi, mem_univ _⟩
    have h2 := h1.comp hS.continuousOn hm'
    have h3 := hC.continuousOn.comp hS.continuousOn hm'
    have hF : ContinuousOn (fun y : ℝ × ℝ => formCLM M.symp i (cone Vi (s, y.2, y.1))) box := by
      refine (closedTwoForm_formCLM M.symp i).smooth.continuousOn.comp h3 fun y hy => ?_
      have h0 : dist (W (y.2, y.1)) (φ p) < ρ' := hWd (y.2, y.1) ⟨hsub hy.2, mem_univ _⟩
      show cone Vi (s, y.2, y.1) ∈ φ.target
      exact (htr (y.2, y.1) ⟨hsub hy.2, mem_univ _⟩).1
    exact (hF.clm_apply (h2.clm_apply continuousOn_const)).clm_apply
      (h2.clm_apply continuousOn_const)
  have hdi : IntegrableOn (density (formCLM M.symp i) Vi s) box :=
    hdc.integrableOn_compact isCompact_box
  have hprod : volume.restrict box =
      (volume.restrict (Icc (-π) π)).prod (volume.restrict (Icc (0 : ℝ) 1)) := by
    rw [box, Measure.volume_eq_prod, Measure.prod_restrict]
  have hdi' : Integrable (density (formCLM M.symp i) Vi s)
      ((volume.restrict (Icc (-π) π)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [← hprod]
    exact hdi
  have hftc : coneArea (formCLM M.symp j) V' 1 - coneArea (formCLM M.symp j) V' 0 =
      area J u i s := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (f := coneArea (formCLM M.symp j) V')
      (f' := fun σ => ∫ t in Icc (-π) π, density (formCLM M.symp i) Vi s (t, σ))
      (fun σ hσ => hder σ (by rwa [uIcc_of_le zero_le_one] at hσ))
      (by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
        exact hdi'.integral_prod_right)
    rw [← h1, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    show _ = ∫ y in box, density (formCLM M.symp i) Vi s y
    rw [hprod, integral_prod_symm _ hdi']
  have h0 : coneArea (formCLM M.symp j) V' 0 = 0 := by
    have hc : ∀ t, V' (0, t) = ψ (φ.symm c0) := fun t => by
      simp [hV', hm, hW]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
    have h0I : (0 : ℝ) ∈ I := hsub ⟨le_rfl, zero_le_one⟩
    have hf := fderiv_cone (V := V') isOpen_Ioo hV's h0I y.2 y.1
    have hz : fderiv ℝ V' (0, y.1) (0, 1) = 0 := by
      have hd : DifferentiableAt ℝ V' (0, y.1) :=
        (hV's.contDiffAt (hIo.mem_nhds ⟨h0I, mem_univ _⟩)).differentiableAt (by norm_num)
      have hls : HasDerivAt (fun x : ℝ => (((0 : ℝ), x) : ℝ × ℝ)) (0, 1) y.1 :=
        (hasDerivAt_const y.1 (0 : ℝ)).prod (hasDerivAt_id y.1)
      have h1 := hd.hasFDerivAt.comp_hasDerivAt y.1 hls
      have h2 : HasDerivAt (fun x : ℝ => V' (0, x)) 0 y.1 := by
        have e : (fun x : ℝ => V' (0, x)) = fun _ => ψ (φ.symm c0) := funext hc
        rw [e]
        exact hasDerivAt_const _ _
      exact h1.unique h2
    show formCLM M.symp j (cone V' (0, y.2, y.1)) (fderiv ℝ (cone V') (0, y.2, y.1) (0, 1, 0))
      (fderiv ℝ (cone V') (0, y.2, y.1) (0, 0, 1)) = 0
    rw [hf.2.1, hz, smul_zero, map_zero]
  have h1 : coneArea (formCLM M.symp j) V' 1 = area J u j s := by
    have e1 : ∀ t, V' (1, t) = Vj (s, t) := fun t => by
      have h2 : W (1, t) = Vi (s, t) := by simp [hW]
      show ψ (φ.symm (W (1, t))) = ψ (u (cexp (s, t)))
      rw [h2]
      exact congrArg ψ (φ.left_inv (hgi.2 t))
    have h1I : (1 : ℝ) ∈ I := hsub ⟨zero_le_one, le_rfl⟩
    refine setIntegral_congr_fun isCompact_box.measurableSet fun y _ => ?_
    have hf := fderiv_cone (V := V') isOpen_Ioo hV's h1I y.2 y.1
    have hg := fderiv_cone (V := Vj) hIj hVjs hgj y.2 y.1
    have hcone : cone V' (1, y.2, y.1) = cone Vj (s, y.2, y.1) := by
      simp only [cone, e1]
    have ht : fderiv ℝ V' (1, y.1) (0, 1) = fderiv ℝ Vj (s, y.1) (0, 1) := by
      have hd : DifferentiableAt ℝ V' (1, y.1) :=
        (hV's.contDiffAt (hIo.mem_nhds ⟨h1I, mem_univ _⟩)).differentiableAt (by norm_num)
      have hd' : DifferentiableAt ℝ Vj (s, y.1) :=
        (hVjs.contDiffAt ((hIj.prod isOpen_univ).mem_nhds ⟨hgj, mem_univ _⟩)).differentiableAt
          (by norm_num)
      have hls : ∀ q : ℝ, HasDerivAt (fun x : ℝ => ((q, x) : ℝ × ℝ)) (0, 1) y.1 := fun q =>
        (hasDerivAt_const y.1 q).prod (hasDerivAt_id y.1)
      have h2 := hd.hasFDerivAt.comp_hasDerivAt y.1 (hls 1)
      have h3 := hd'.hasFDerivAt.comp_hasDerivAt y.1 (hls s)
      have e : (V' ∘ fun x : ℝ => (((1 : ℝ), x) : ℝ × ℝ)) = Vj ∘ fun x : ℝ => ((s, x) : ℝ × ℝ) :=
        funext e1
      rw [e] at h2
      exact h2.unique h3
    show formCLM M.symp j (cone V' (1, y.2, y.1)) (fderiv ℝ (cone V') (1, y.2, y.1) (0, 1, 0))
        (fderiv ℝ (cone V') (1, y.2, y.1) (0, 0, 1)) =
      formCLM M.symp j (cone Vj (s, y.2, y.1)) (fderiv ℝ (cone Vj) (s, y.2, y.1) (0, 1, 0))
        (fderiv ℝ (cone Vj) (s, y.2, y.1) (0, 0, 1))
    rw [hcone, hf.1, hf.2.1, hg.1, hg.2.1, e1, e1, ht]
  rw [← hftc, h1, h0, sub_zero]

end ImplicitAtlas.Impl.Full.GW.GromovLocal.Decay

end
