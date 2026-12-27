import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact.Estimate

/-!
Pardon, arXiv:1309.2370v6, C.4: far out the second map is the orbit, so in the tube
coordinates of the orbit the difference of the two linearised operators is a term of order zero
whose coefficient depends on the first jet of the tube coordinates of the first map and vanishes
when this jet vanishes.
-/

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityTail
  (tubeDom expC mM gG pchi pchi0 pchi1 isOpen_tubeDom contDiffOn_expC contDiffOn_mM
    contDiffOn_gG exists_cover mfderiv_log mM_gG ae_restrict_of_locally ae_reflect
    reflect_reflect)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityLocal
  (leftCLM rightCLM leftCLM_append rightCLM_append)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge (reflIso reflIso_apply)
open scoped ContDiff Topology Manifold ENNReal

section Coef

variable {x : FloerOperatorDatum} (τ : FloerPullbackTransport x.raw)
  (C : FloerConnectionData x.raw) {p : FloerEnd x.raw.target} (A : FloerTube p)

local instance : FiniteDimensional ℝ x.raw.target.E := x.raw.target.σ.finite

/-- The arguments of the second jet of the difference, from the tube jet `(w, ∂ₜw, ∂ₛw)`. -/
def wT (a : x.raw.target.M) (σ t : ℝ) (h : Fin (A.n + (A.n + A.n)) → ℝ) :
    Fin 6 → x.raw.target.E :=
  ![expC a A (t, pchi A h), fderiv ℝ (expC a A) (t, pchi A h) (1, pchi0 A h),
    fderiv ℝ (expC a A) (t, pchi A h) (0, σ • pchi1 A h), expC a A (t, 0),
    fderiv ℝ (expC a A) (t, 0) (1, 0), fderiv ℝ (expC a A) (t, 0) (0, 0)]

/-- The coefficient in one chart. -/
def termT (a : x.raw.target.M) (σ s0 : ℝ) (d : Fin 2)
    (q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ)) : (Fin A.n → ℝ) →L[ℝ] (Fin A.n → ℝ) :=
  (gG a A (q.1, 0)).comp ((xiL τ C a a d (s0, q.1, wT A a σ q.1 q.2)).comp
    (mM a A (q.1, pchi A q.2)))

def termDom (a : x.raw.target.M) : Set (ℝ × (Fin (A.n + (A.n + A.n)) → ℝ)) :=
  {q | (q.1, pchi A q.2) ∈ tubeDom a A ∧ (q.1, (0 : Fin A.n → ℝ)) ∈ tubeDom a A ∧
    (A.exp (q.1 : FloerTime) (pchi A q.2), A.exp (q.1 : FloerTime) 0) ∈ τ.dom}

theorem isOpen_termDom (a : x.raw.target.M) : IsOpen (termDom τ A a) := by
  haveI := x.raw.target.σ.manifold
  have h1 : Continuous fun q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ) => (q.1, pchi A q.2) :=
    continuous_fst.prod_mk ((pchi A).continuous.comp continuous_snd)
  have h2 : Continuous fun q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ) =>
      (q.1, (0 : Fin A.n → ℝ)) := continuous_fst.prod_mk continuous_const
  set O : Set (ℝ × (Fin (A.n + (A.n + A.n)) → ℝ)) :=
    (fun q => (q.1, pchi A q.2)) ⁻¹' tubeDom a A ∩
      (fun q => (q.1, (0 : Fin A.n → ℝ))) ⁻¹' tubeDom a A with hOdef
  have hO : IsOpen O :=
    ((isOpen_tubeDom a A).preimage h1).inter ((isOpen_tubeDom a A).preimage h2)
  have hc : ContinuousOn (fun q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ) =>
      (A.exp (q.1 : FloerTime) (pchi A q.2), A.exp (q.1 : FloerTime) 0)) O :=
    (A.smoothExp.continuousOn.comp h1.continuousOn fun q hq => hq.1.1).prod
      (A.smoothExp.continuousOn.comp h2.continuousOn fun q hq => hq.2.1)
  have h := hc.isOpen_inter_preimage hO τ.isOpen_dom
  have e : termDom τ A a = O ∩ (fun q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ) =>
      (A.exp (q.1 : FloerTime) (pchi A q.2), A.exp (q.1 : FloerTime) 0)) ⁻¹' τ.dom := by
    ext q
    simp only [termDom, hOdef, mem_setOf_eq, mem_inter_iff, mem_preimage, and_assoc]
  rw [e]
  exact h

theorem mem_mDom_tube {a : x.raw.target.M} {s t : ℝ} {w : Fin A.n → ℝ}
    (h1 : (t, w) ∈ tubeDom a A) (h2 : (t, (0 : Fin A.n → ℝ)) ∈ tubeDom a A)
    (h3 : (A.exp (t : FloerTime) w, A.exp (t : FloerTime) 0) ∈ τ.dom) :
    (s, expC a A (t, w), expC a A (t, 0)) ∈ mDom τ a a := by
  refine ⟨(x.raw.localChart a).map_source h1.2, (x.raw.localChart a).map_source h2.2, ?_⟩
  show ((x.raw.localChart a).symm (x.raw.localChart a (A.exp (t : FloerTime) w)),
    (x.raw.localChart a).symm (x.raw.localChart a (A.exp (t : FloerTime) 0))) ∈ τ.dom
  rw [(x.raw.localChart a).left_inv h1.2, (x.raw.localChart a).left_inv h2.2]
  exact h3

theorem contDiffOn_termT (a : x.raw.target.M) (σ s0 : ℝ) (d : Fin 2) :
    ContDiffOn ℝ ∞ (termT τ C A a σ s0 d) (termDom τ A a) := by
  set D := termDom τ A a with hD
  have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ) =>
      (q.1, pchi A q.2)) D :=
    (contDiff_fst.prod ((pchi A).contDiff.comp contDiff_snd)).contDiffOn
  have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ) =>
      (q.1, (0 : Fin A.n → ℝ))) D := (contDiff_fst.prod contDiff_const).contDiffOn
  have m1 : MapsTo (fun q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ) => (q.1, pchi A q.2)) D
      (tubeDom a A) := fun q hq => hq.1
  have m2 : MapsTo (fun q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ) => (q.1, (0 : Fin A.n → ℝ))) D
      (tubeDom a A) := fun q hq => hq.2.1
  have hG : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ) => gG a A (q.1, 0)) D :=
    (contDiffOn_gG a A).comp h2 m2
  have hM : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ) =>
      mM a A (q.1, pchi A q.2)) D := (contDiffOn_mM a A).comp h1 m1
  have hE : ContDiffOn ℝ ∞ (expC a A) (tubeDom a A) := contDiffOn_expC a A
  have hDE : ContDiffOn ℝ ∞ (fderiv ℝ (expC a A)) (tubeDom a A) :=
    hE.fderiv_of_isOpen (isOpen_tubeDom a A) (by exact_mod_cast le_top)
  have e1 : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ) =>
      expC a A (q.1, pchi A q.2)) D := hE.comp h1 m1
  have e2 : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ) =>
      fderiv ℝ (expC a A) (q.1, pchi A q.2) (1, pchi0 A q.2)) D :=
    (hDE.comp h1 m1).clm_apply
      (contDiff_const.prod ((pchi0 A).contDiff.comp contDiff_snd)).contDiffOn
  have e3 : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ) =>
      fderiv ℝ (expC a A) (q.1, pchi A q.2) (0, σ • pchi1 A q.2)) D :=
    (hDE.comp h1 m1).clm_apply
      (contDiff_const.prod (((pchi1 A).contDiff.comp contDiff_snd).const_smul σ)).contDiffOn
  have e4 : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ) => expC a A (q.1, 0)) D :=
    hE.comp h2 m2
  have e5 : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ) =>
      fderiv ℝ (expC a A) (q.1, 0) (1, 0)) D := (hDE.comp h2 m2).clm_apply contDiffOn_const
  have e6 : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ) =>
      fderiv ℝ (expC a A) (q.1, 0) (0, 0)) D := (hDE.comp h2 m2).clm_apply contDiffOn_const
  have hj : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ) =>
      ((s0, q.1, wT A a σ q.1 q.2) : Jet x)) D := by
    refine contDiffOn_const.prod (contDiff_fst.contDiffOn.prod (contDiffOn_pi.2 fun i => ?_))
    fin_cases i
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
  have hm : MapsTo (fun q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ) =>
      ((s0, q.1, wT A a σ q.1 q.2) : Jet x)) D (pDom τ a a) := by
    intro q hq
    show (s0, expC a A (q.1, pchi A q.2), expC a A (q.1, 0)) ∈ mDom τ a a
    exact mem_mDom_tube τ A hq.1 hq.2.1 hq.2.2
  have hX : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ) =>
      xiL τ C a a d (s0, q.1, wT A a σ q.1 q.2)) D :=
    (contDiffOn_xiL τ C a a d).comp hj hm
  exact hG.clm_comp (hX.clm_comp hM)

/-- Uniformly in the time, small tube vectors give pairs in the domain of the transport. -/
theorem exists_radius : ∃ r > 0, ∀ t : ℝ, ∀ v : Fin A.n → ℝ, ‖v‖ ≤ r →
    (A.exp (t : FloerTime) v, A.exp (t : FloerTime) 0) ∈ τ.dom := by
  haveI := x.raw.target.σ.manifold
  set D : Set (ℝ × (Fin A.n → ℝ)) := {z | z.2 ∈ A.dom (z.1 : FloerTime)} with hD
  have h2 : Continuous fun z : ℝ × (Fin A.n → ℝ) => (z.1, (0 : Fin A.n → ℝ)) :=
    continuous_fst.prod_mk continuous_const
  have hc : ContinuousOn (fun z : ℝ × (Fin A.n → ℝ) =>
      (A.exp (z.1 : FloerTime) z.2, A.exp (z.1 : FloerTime) 0)) D :=
    A.smoothExp.continuousOn.prod
      (A.smoothExp.continuousOn.comp h2.continuousOn fun z _ => A.zero _)
  have hS := hc.isOpen_inter_preimage A.openDom τ.isOpen_dom
  set K : Set (ℝ × (Fin A.n → ℝ)) := (fun t => (t, (0 : Fin A.n → ℝ))) '' Icc (0 : ℝ) 1 with hK
  have hKc : IsCompact K := isCompact_Icc.image (continuous_id.prod_mk continuous_const)
  have hKS : K ⊆ D ∩ (fun z : ℝ × (Fin A.n → ℝ) =>
      (A.exp (z.1 : FloerTime) z.2, A.exp (z.1 : FloerTime) 0)) ⁻¹' τ.dom := by
    rintro _ ⟨t, _, rfl⟩
    exact ⟨A.zero _, τ.diag_mem _⟩
  obtain ⟨δ, hδ, hsub⟩ := hKc.exists_thickening_subset_open hS hKS
  refine ⟨δ / 2, half_pos hδ, fun t v hv => ?_⟩
  have hmem : (Int.fract t, v) ∈ Metric.thickening δ K := by
    rw [Metric.mem_thickening_iff]
    refine ⟨(Int.fract t, 0),
      ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, dist_zero_right]
    exact max_lt hδ (lt_of_le_of_lt hv (half_lt_self hδ))
  have h := (hsub hmem).2
  have e : ((Int.fract t : ℝ) : FloerTime) = (t : FloerTime) := by
    have h0 : (((⌊t⌋ : ℝ)) : FloerTime) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨⌊t⌋, by simp⟩
    rw [Int.fract, AddCircle.coe_sub, h0, sub_zero]
  change (A.exp ((Int.fract t : ℝ) : FloerTime) v,
    A.exp ((Int.fract t : ℝ) : FloerTime) 0) ∈ τ.dom at h
  rwa [e] at h

/-- Finitely many charts along the orbit glued by a periodic partition of unity. -/
theorem exists_tail_coef (σ s0 : ℝ) (d : Fin 2) :
    ∃ (W : Set (ℝ × (Fin (A.n + (A.n + A.n)) → ℝ)))
      (Ψ : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ) → (Fin A.n → ℝ) →L[ℝ] (Fin A.n → ℝ)) (ρ : ℝ)
      (T : Finset ℝ) (ε : ℝ → ℝ),
      IsOpen W ∧ 0 < ρ ∧ (∀ t h, ‖h‖ ≤ ρ → (t, h) ∈ W) ∧ ContDiffOn ℝ ∞ Ψ W ∧
      (∀ t, Ψ (t, 0) = 0) ∧
      (∀ s ∈ T, ∀ t h, Real.cos (2 * Real.pi * ε s) ≤ Real.cos (2 * Real.pi * (t - s)) →
        ‖h‖ ≤ ρ → (t, h) ∈ termDom τ A (p.loop (s : FloerTime))) ∧
      (∀ t h (u v : Fin A.n → ℝ), (∀ s ∈ T,
          Real.cos (2 * Real.pi * ε s) < Real.cos (2 * Real.pi * (t - s)) →
            termT τ C A (p.loop (s : FloerTime)) σ s0 d (t, h) u = v) → Ψ (t, h) u = v) := by
  obtain ⟨T, ε, ρ0, φ, hρ0, hφs, -, hφ1, hφsupp, hφdom⟩ := exists_cover x.raw A
  obtain ⟨r, hr, hrad⟩ := exists_radius τ A
  have hm : 0 < min ρ0 r := lt_min hρ0 hr
  have hnorm : ∀ h : Fin (A.n + (A.n + A.n)) → ℝ, ‖pchi A h‖ ≤ ‖h‖ := fun h =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg h)).2 fun i => norm_le_pi_norm h _
  have hdom : ∀ s ∈ T, ∀ t h, Real.cos (2 * Real.pi * ε s) ≤ Real.cos (2 * Real.pi * (t - s)) →
      ‖h‖ ≤ min ρ0 r → (t, h) ∈ termDom τ A (p.loop (s : FloerTime)) := by
    intro s hs t h hc hh
    have h1 : ‖pchi A h‖ ≤ ρ0 := (hnorm h).trans (hh.trans (min_le_left _ _))
    refine ⟨hφdom s hs t hc _ h1, hφdom s hs t hc 0 (by rw [norm_zero]; exact hρ0.le), ?_⟩
    exact hrad t _ ((hnorm h).trans (hh.trans (min_le_right _ _)))
  set W : Set (ℝ × (Fin (A.n + (A.n + A.n)) → ℝ)) := {q | ‖q.2‖ < min ρ0 r} with hW
  set Ψ : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ) → (Fin A.n → ℝ) →L[ℝ] (Fin A.n → ℝ) := fun q =>
    ∑ s ∈ T, φ s q.1 • termT τ C A (p.loop (s : FloerTime)) σ s0 d q with hΨ
  have hcosC : ∀ s : ℝ, Continuous (fun t : ℝ => Real.cos (2 * Real.pi * (t - s))) := fun s =>
    Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))
  refine ⟨W, Ψ, min ρ0 r / 2, T, ε, isOpen_lt (continuous_norm.comp continuous_snd)
    continuous_const, half_pos hm, fun t h hh => lt_of_le_of_lt hh (half_lt_self hm), ?_, ?_,
    fun s hs t h hc hh => hdom s hs t h hc (hh.trans (half_le_self hm.le)), ?_⟩
  · refine ContDiffOn.sum fun s hs => ?_
    intro q hq
    by_cases hc : Real.cos (2 * Real.pi * ε s) ≤ Real.cos (2 * Real.pi * (q.1 - s))
    · have h1 : ContDiffAt ℝ ∞ (termT τ C A (p.loop (s : FloerTime)) σ s0 d) q :=
        (contDiffOn_termT τ C A _ σ s0 d).contDiffAt
          ((isOpen_termDom τ A _).mem_nhds (hdom s hs q.1 q.2 hc (le_of_lt hq)))
      exact ((((hφs s).comp contDiff_fst).contDiffAt).smul h1).contDiffWithinAt
    · have h0 : (fun q' : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ) =>
          φ s q'.1 • termT τ C A (p.loop (s : FloerTime)) σ s0 d q') =ᶠ[𝓝 q] fun _ => 0 := by
        have ho : IsOpen {q' : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ) |
            Real.cos (2 * Real.pi * (q'.1 - s)) < Real.cos (2 * Real.pi * ε s)} :=
          isOpen_lt ((hcosC s).comp continuous_fst) continuous_const
        filter_upwards [ho.mem_nhds (not_le.1 hc)] with q' hq'
        have e : φ s q'.1 = 0 := by
          by_contra hne
          exact lt_asymm (hφsupp s _ hne) hq'
        rw [e, zero_smul]
      exact (contDiffAt_const.congr_of_eventuallyEq h0).contDiffWithinAt
  · intro t
    refine Finset.sum_eq_zero fun s hs => ?_
    show φ s t • termT τ C A (p.loop (s : FloerTime)) σ s0 d (t, 0) = 0
    by_cases hφ : φ s t = 0
    · rw [hφ, zero_smul]
    have hmem := hdom s hs t 0 (hφsupp s t hφ).le (by rw [norm_zero]; exact hm.le)
    have ht0 : (t, (0 : Fin A.n → ℝ)) ∈ tubeDom (p.loop (s : FloerTime)) A := hmem.2.1
    have hy : expC (p.loop (s : FloerTime)) A (t, 0) ∈
        (x.raw.localChart (p.loop (s : FloerTime))).target :=
      (x.raw.localChart (p.loop (s : FloerTime))).map_source ht0.2
    have e0 : wT A (p.loop (s : FloerTime)) σ t 0 =
        ![expC (p.loop (s : FloerTime)) A (t, 0),
          fderiv ℝ (expC (p.loop (s : FloerTime)) A) (t, 0) (1, 0),
          fderiv ℝ (expC (p.loop (s : FloerTime)) A) (t, 0) (0, 0),
          expC (p.loop (s : FloerTime)) A (t, 0),
          fderiv ℝ (expC (p.loop (s : FloerTime)) A) (t, 0) (1, 0),
          fderiv ℝ (expC (p.loop (s : FloerTime)) A) (t, 0) (0, 0)] := by
      simp only [wT, map_zero, smul_zero]
    have hx : xiL τ C (p.loop (s : FloerTime)) (p.loop (s : FloerTime)) d
        (s0, t, wT A (p.loop (s : FloerTime)) σ t 0) = 0 := by
      refine ContinuousLinearMap.ext fun v => ?_
      rw [xiL_apply, ContinuousLinearMap.zero_apply, e0]
      exact xiVal_diag τ C _ d s0 t _ _ _ v hy
    have hz : termT τ C A (p.loop (s : FloerTime)) σ s0 d (t, 0) = 0 := by
      unfold termT
      rw [hx, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
    rw [hz, smul_zero]
  · intro t h u v hv
    have e : ∀ s ∈ T, φ s t • (termT τ C A (p.loop (s : FloerTime)) σ s0 d (t, h) u) =
        φ s t • v := by
      intro s hs
      by_cases hφ : φ s t = 0
      · rw [hφ, zero_smul, zero_smul]
      rw [hv s hs (hφsupp s t hφ)]
    show (∑ s ∈ T, φ s t • termT τ C A (p.loop (s : FloerTime)) σ s0 d (t, h)) u = v
    rw [ContinuousLinearMap.sum_apply]
    simp only [ContinuousLinearMap.smul_apply]
    rw [Finset.sum_congr rfl e, ← Finset.sum_smul, hφ1, one_smul]

end Coef

/-! ### The identity far out -/

/-- The first jet of the tube coordinates. -/
def tjet {n : ℕ} (w : PlaneCoord → Fin n → ℝ) (y : PlaneCoord) : Fin (n + (n + n)) → ℝ :=
  Fin.append (w y) (Fin.append (fderiv ℝ w y (planeDir 0)) (fderiv ℝ w y (planeDir 1)))

theorem reflect_zero (b : Bool) (y : PlaneCoord) : (reflectAt b y) 0 = y 0 := by
  cases b
  · show (y - (2 * y 1) • planeDir 1 : PlaneCoord) 0 = y 0
    rw [PiLp.sub_apply, PiLp.smul_apply]
    simp [planeDir]
  · rfl

theorem outward_reflect {T : FloerTarget} {p q : FloerEnd T} (u : FloerCylinderMap T p q)
    (b : Bool) (y : PlaneCoord) : u.outward true (reflectAt b y) = u.outward b y := by
  cases b
  · have h1 : (reflectAt false y) 1 = -(y 1) := by
      show (y - (2 * y 1) • planeDir 1 : PlaneCoord) 1 = -(y 1)
      rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have e1 : (planeDir 1 : PlaneCoord) 1 = 1 := by simp [planeDir]
      rw [e1]
      ring
    show u.u (((reflectAt false y) 0 : FloerTime), (reflectAt false y) 1) =
      u.u ((y 0 : FloerTime), -(y 1))
    rw [reflect_zero, h1]
  · rfl

theorem far_identity (x : FloerOperatorDatum) (C : FloerConnectionData x.raw)
    (τ : FloerPullbackTransport x.raw)
    (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q) (hU : U.weighted x.raw.k x.raw.δ)
    (hsm : ContMDiff 𝓘(ℝ, PlaneCoord) x.raw.target.I ∞ (U.outward true))
    (hdom : ∀ y, (x.raw.liftMap y, U.outward true y) ∈ τ.dom)
    (b : Bool) (A : FloerTube (floerOrbitAt x.raw.p x.raw.q b)) (N : ℝ)
    (hin : x.raw.map.inTube b A N)
    (hw2 : ContDiffOn ℝ 2 (x.raw.map.logAt b A) (endStrip N))
    (ξ : FloerAlong x.raw) (hξ : x.raw.IsLocalSobolev x.raw.k ξ) (η : FloerForms x.raw)
    (η₀ : FloerForms (⟨{ x.raw with map := U }, hU⟩ : FloerOperatorDatum).raw)
    (hDu : FloerWeakEquation C .trajectory ξ η)
    (hDU : FloerWeakEquation (conn0 C U hU) .trajectory (τ.along U ξ) η₀) (d : Fin 2)
    (σ : ℝ) (hσ : ∀ y : PlaneCoord, (reflectAt b y) 1 = σ * y 1)
    (hσ0 : reflIso b (planeDir 0) = planeDir 0) (hσ1 : reflIso b (planeDir 1) = σ • planeDir 1)
    (s0 : ℝ) (I : Set ℝ) (hI : IsOpen I) (hs0 : s0 ∈ I)
    (hJ : ∀ s ∈ I, x.raw.path.J s = x.raw.path.J s0)
    (hH : ∀ s ∈ I, x.raw.path.H s = x.raw.path.H s0) (hτ : ∀ s ∈ I, τ.map s = τ.map s0)
    (M : ℝ) (hNM : N ≤ M)
    (horb : ∀ y : PlaneCoord, M < y 1 →
      U.outward b y = (floerOrbitAt x.raw.p x.raw.q b).loop (y 0 : FloerTime))
    (hσI : ∀ y : PlaneCoord, M < y 1 → σ * y 1 ∈ I)
    (Ψ : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ) → (Fin A.n → ℝ) →L[ℝ] (Fin A.n → ℝ)) (ρ : ℝ)
    (T : Finset ℝ) (ε : ℝ → ℝ)
    (hρ : ∀ y : PlaneCoord, M < y 1 → ‖tjet (x.raw.map.logAt b A) y‖ ≤ ρ)
    (hmem : ∀ s ∈ T, ∀ t h,
      Real.cos (2 * Real.pi * ε s) ≤ Real.cos (2 * Real.pi * (t - s)) → ‖h‖ ≤ ρ →
        (t, h) ∈ termDom τ A ((floerOrbitAt x.raw.p x.raw.q b).loop (s : FloerTime)))
    (hΨ : ∀ t h (u v : Fin A.n → ℝ), (∀ s ∈ T,
        Real.cos (2 * Real.pi * ε s) < Real.cos (2 * Real.pi * (t - s)) →
          termT τ C A ((floerOrbitAt x.raw.p x.raw.q b).loop (s : FloerTime)) σ s0 d (t, h) u
            = v) → Ψ (t, h) u = v) :
    ∀ᵐ y ∂volume.restrict (endStrip M),
      Ψ (y 0, tjet (x.raw.map.logAt b A) y) (x.raw.tubeExpr b A ξ y) =
        (⟨{ x.raw with map := U }, hU⟩ : FloerOperatorDatum).raw.tubeExpr b A
          (fun z => (show PlaneCoord →L[ℝ] x.raw.target.E from τ.forms U η z) (planeDir d) -
            (show PlaneCoord →L[ℝ] x.raw.target.E from η₀ z) (planeDir d)) y := by
  haveI := x.raw.target.σ.manifold
  haveI := x.raw.target.σ.finite
  haveI : x.raw.target.I.Boundaryless := ⟨x.raw.target.boundaryless⟩
  set w := x.raw.map.logAt b A with hwdef
  set χ := x.raw.tubeExpr b A ξ with hχ
  set κ := (⟨{ x.raw with map := U }, hU⟩ : FloerOperatorDatum).raw.tubeExpr b A
    (fun z => (show PlaneCoord →L[ℝ] x.raw.target.E from τ.forms U η z) (planeDir d) -
      (show PlaneCoord →L[ℝ] x.raw.target.E from η₀ z) (planeDir d)) with hκ
  have hstrip : IsOpen (endStrip M) := isOpen_endStrip M
  have hcos : ∀ s : ℝ, IsOpen (endStrip M ∩
      {y : PlaneCoord | Real.cos (2 * Real.pi * ε s) < Real.cos (2 * Real.pi * (y 0 - s))}) := by
    intro s
    have h0 : Continuous fun y : PlaneCoord => y 0 :=
      (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    exact hstrip.inter (isOpen_lt continuous_const
      (Real.continuous_cos.comp (continuous_const.mul (h0.sub continuous_const))))
  have main : ∀ s ∈ T, ∀ᵐ y ∂volume.restrict (endStrip M ∩
      {y : PlaneCoord | Real.cos (2 * Real.pi * ε s) < Real.cos (2 * Real.pi * (y 0 - s))}),
      termT τ C A ((floerOrbitAt x.raw.p x.raw.q b).loop (s : FloerTime)) σ s0 d
        (y 0, tjet w y) (χ y) = κ y := by
    intro s hs
    set a := (floerOrbitAt x.raw.p x.raw.q b).loop (s : FloerTime) with ha
    refine ae_restrict_of_locally (hcos s) fun y1 hy1 => ?_
    obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 ((hcos s).mem_nhds hy1)
    refine ⟨r, hr, ?_⟩
    set B' : Set PlaneCoord := ball (reflIso b y1) r with hB'
    have hrr : ∀ y : PlaneCoord, reflIso b (reflIso b y) = y := fun y => by
      rw [reflIso_apply, reflIso_apply, reflect_reflect]
    have hback : ∀ z ∈ closedBall (reflIso b y1) r, reflIso b z ∈ endStrip M ∩
        {y : PlaneCoord | Real.cos (2 * Real.pi * ε s) < Real.cos (2 * Real.pi * (y 0 - s))} := by
      intro z hz
      refine hsub ?_
      rw [mem_closedBall] at hz ⊢
      have e := (reflIso b).dist_map z (reflIso b y1)
      rw [hrr] at e
      rw [e]
      exact hz
    have hfacts : ∀ z ∈ closedBall (reflIso b y1) r,
        x.raw.liftMap z = A.exp (z 0 : FloerTime) (w (reflIso b z)) ∧
        U.outward true z = A.exp (z 0 : FloerTime) 0 ∧
        (z 0, tjet w (reflIso b z)) ∈ termDom τ A a ∧ M < (reflIso b z) 1 := by
      intro z hz
      obtain ⟨hzM, hzc⟩ := hback z hz
      have hzM' : M < (reflIso b z) 1 := hzM
      have h0 : (reflIso b z) 0 = z 0 := by rw [reflIso_apply, reflect_zero]
      have hz' : reflectAt b (reflIso b z) = z := by rw [← reflIso_apply, hrr]
      refine ⟨?_, ?_, ?_, hzM'⟩
      · have h1 := outward_reflect x.raw.map b (reflIso b z)
        rw [hz'] at h1
        show x.raw.map.outward true z = _
        rw [h1, ← h0]
        exact (FloerCylinderMap.exp_logAt x.raw.map b A hin _ (hNM.trans hzM'.le)).symm
      · have h1 := outward_reflect U b (reflIso b z)
        rw [hz'] at h1
        rw [h1, horb _ hzM', h0, A.center]
      · have h1 := hmem s hs ((reflIso b z) 0) (tjet w (reflIso b z)) hzc.le (hρ _ hzM')
        rwa [h0] at h1
    have hpchi : ∀ y : PlaneCoord, pchi A (tjet w y) = w y ∧
        pchi0 A (tjet w y) = fderiv ℝ w y (planeDir 0) ∧
        pchi1 A (tjet w y) = fderiv ℝ w y (planeDir 1) := by
      intro y
      refine ⟨leftCLM_append _ _, ?_, ?_⟩
      · show leftCLM A.n A.n (rightCLM A.n (A.n + A.n) (tjet w y)) = _
        unfold tjet
        rw [rightCLM_append, leftCLM_append]
      · show rightCLM A.n A.n (rightCLM A.n (A.n + A.n) (tjet w y)) = _
        unfold tjet
        rw [rightCLM_append, rightCLM_append]
    have hOc : IsCompact (closure B') := (isCompact_closedBall (reflIso b y1) r).of_isClosed_subset
      isClosed_closure closure_ball_subset_closedBall
    have hOa : closure B' ⊆ x.raw.liftMap ⁻¹' (x.raw.localChart a).source := by
      intro z hz
      obtain ⟨h1, -, h3, -⟩ := hfacts z (closure_ball_subset_closedBall hz)
      have h4 := h3.1.2
      rw [(hpchi _).1] at h4
      show x.raw.liftMap z ∈ (x.raw.localChart a).source
      rw [h1]
      exact h4
    have hOb : closure B' ⊆ U.outward true ⁻¹' (x.raw.localChart a).source := by
      intro z hz
      obtain ⟨-, h2, h3, -⟩ := hfacts z (closure_ball_subset_closedBall hz)
      show U.outward true z ∈ (x.raw.localChart a).source
      rw [h2]
      exact h3.2.1.2
    have hae := ae_identity C τ U hU hsm hdom a a (O := B') isOpen_ball hOc hOa hOb ξ hξ η η₀
      hDu hDU
    rw [ae_restrict_iff' measurableSet_ball] at hae
    have hae' := ae_reflect b hae
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [hae'] with y hae hyB
    set z := reflectAt b y with hz
    have hzr : reflIso b z = y := by rw [hz, ← reflIso_apply, hrr]
    have hz0 : z 0 = y 0 := reflect_zero b y
    have hz1 : z 1 = σ * y 1 := hσ y
    have hzB : z ∈ B' := by
      rw [hB', mem_ball, hz, ← reflIso_apply, (reflIso b).dist_map]
      exact hyB
    have hzc : z ∈ closedBall (reflIso b y1) r := ball_subset_closedBall hzB
    obtain ⟨hlift, hUz, hterm, hyM⟩ := hfacts z hzc
    rw [hzr] at hlift hterm hyM
    rw [hz0] at hlift hUz hterm
    have hw1 : (y 0, w y) ∈ tubeDom a A := by
      have h := hterm.1
      rwa [(hpchi y).1] at h
    have hw0 : (y 0, (0 : Fin A.n → ℝ)) ∈ tubeDom a A := hterm.2.1
    have hwτ : (A.exp (y 0 : FloerTime) (w y), A.exp (y 0 : FloerTime) 0) ∈ τ.dom := by
      have h := hterm.2.2
      rwa [(hpchi y).1] at h
    have hcont0 : HasFDerivAt (fun z' : PlaneCoord => z' 0)
        (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ) z :=
      (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt
    have hwd : HasFDerivAt w (fderiv ℝ w y) (reflIso b z) := by
      rw [hzr]
      have hyN : y ∈ endStrip N := lt_of_le_of_lt hNM hyM
      exact ((hw2.contDiffAt ((isOpen_endStrip N).mem_nhds hyN)).differentiableAt
        (by norm_num)).hasFDerivAt
    set R : PlaneCoord →L[ℝ] PlaneCoord :=
      ((reflIso b).toContinuousLinearEquiv : PlaneCoord →L[ℝ] PlaneCoord) with hR
    have hwR : HasFDerivAt (fun z' => w (reflIso b z')) ((fderiv ℝ w y).comp R) z :=
      hwd.comp z R.hasFDerivAt
    -- the two maps in the chart near `z`
    have hua : ua a =ᶠ[𝓝 z] fun z' => expC a A (z' 0, w (reflIso b z')) := by
      filter_upwards [isOpen_ball.mem_nhds hzB] with z' hz'
      have h := (hfacts z' (ball_subset_closedBall hz')).1
      show x.raw.localChart a (x.raw.liftMap z') = _
      rw [h]
      rfl
    have hub : ub U a =ᶠ[𝓝 z] fun z' => expC a A (z' 0, 0) := by
      filter_upwards [isOpen_ball.mem_nhds hzB] with z' hz'
      have h := (hfacts z' (ball_subset_closedBall hz')).2.1
      show x.raw.localChart a (U.outward true z') = _
      rw [h]
      rfl
    have hgz : ((z 0, w (reflIso b z)) : ℝ × (Fin A.n → ℝ)) = (y 0, w y) := by rw [hz0, hzr]
    have hE1 : HasFDerivAt (expC a A) (fderiv ℝ (expC a A) (y 0, w y))
        (z 0, w (reflIso b z)) := by
      rw [hgz]
      exact (((contDiffOn_expC a A).contDiffAt ((isOpen_tubeDom a A).mem_nhds hw1)
        ).differentiableAt (by exact_mod_cast le_top)).hasFDerivAt
    have hz00 : ((z 0, (0 : Fin A.n → ℝ)) : ℝ × (Fin A.n → ℝ)) = (y 0, 0) := by rw [hz0]
    have hE0 : HasFDerivAt (expC a A) (fderiv ℝ (expC a A) (y 0, 0))
        (z 0, (0 : Fin A.n → ℝ)) := by
      rw [hz00]
      exact (((contDiffOn_expC a A).contDiffAt ((isOpen_tubeDom a A).mem_nhds hw0)
        ).differentiableAt (by exact_mod_cast le_top)).hasFDerivAt
    have hdua : fderiv ℝ (ua a) z = (fderiv ℝ (expC a A) (y 0, w y)).comp
        ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).prod
          ((fderiv ℝ w y).comp R)) := by
      rw [hua.fderiv_eq]
      exact (hE1.comp z (hcont0.prod hwR)).fderiv
    have hdub : fderiv ℝ (ub U a) z = (fderiv ℝ (expC a A) (y 0, 0)).comp
        ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).prod
          (0 : PlaneCoord →L[ℝ] (Fin A.n → ℝ))) := by
      rw [hub.fderiv_eq]
      exact (hE0.comp z (hcont0.prod (hasFDerivAt_const (0 : Fin A.n → ℝ) z))).fderiv
    have p00 : (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ) (planeDir 0) = 1 := by
      show (planeDir 0 : PlaneCoord) 0 = 1
      simp [planeDir]
    have p01 : (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ) (planeDir 1) = 0 := by
      show (planeDir 1 : PlaneCoord) 0 = 0
      simp [planeDir]
    have r0 : R (planeDir 0) = planeDir 0 := hσ0
    have r1 : R (planeDir 1) = σ • planeDir 1 := hσ1
    have hpack : pack U a a z = (σ * y 1, y 0, wT A a σ (y 0) (tjet w y)) := by
      have v0 : ua a z = expC a A (y 0, w y) := by
        have h : ua a z = expC a A (z 0, w (reflIso b z)) := hua.self_of_nhds
        exact h.trans (congrArg (expC a A) hgz)
      have v3 : ub U a z = expC a A (y 0, 0) := by
        have h : ub U a z = expC a A (z 0, 0) := hub.self_of_nhds
        exact h.trans (congrArg (expC a A) hz00)
      have v1 : fderiv ℝ (ua a) z (planeDir 0) =
          fderiv ℝ (expC a A) (y 0, w y) (1, fderiv ℝ w y (planeDir 0)) := by
        rw [hdua, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, p00,
          ContinuousLinearMap.comp_apply, r0]
      have v2 : fderiv ℝ (ua a) z (planeDir 1) =
          fderiv ℝ (expC a A) (y 0, w y) (0, σ • fderiv ℝ w y (planeDir 1)) := by
        rw [hdua, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, p01,
          ContinuousLinearMap.comp_apply, r1, _root_.map_smul]
      have v4 : fderiv ℝ (ub U a) z (planeDir 0) = fderiv ℝ (expC a A) (y 0, 0) (1, 0) := by
        rw [hdub, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, p00,
          ContinuousLinearMap.zero_apply]
      have v5 : fderiv ℝ (ub U a) z (planeDir 1) = fderiv ℝ (expC a A) (y 0, 0) (0, 0) := by
        rw [hdub, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, p01,
          ContinuousLinearMap.zero_apply]
      unfold pack wT
      rw [hz1, hz0, v0, v1, v2, v3, v4, v5, (hpchi y).1, (hpchi y).2.1, (hpchi y).2.2]
    -- the coordinates of `ξ`
    have hlog : ∀ (q : x.raw.target.M), q = A.exp (y 0 : FloerTime) (w y) →
        ∀ v : x.raw.target.E,
        (show x.raw.target.E →L[ℝ] (Fin A.n → ℝ) from
          mfderiv x.raw.target.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime)) q) v =
        gG a A (y 0, w y)
          ((show x.raw.target.E →L[ℝ] x.raw.target.E from x.raw.toCoords a q) v) := by
      rintro q rfl v
      exact mfderiv_log a A hw1 v
    have hlog0 : ∀ (q : x.raw.target.M), q = A.exp (y 0 : FloerTime) 0 →
        ∀ v : x.raw.target.E,
        (show x.raw.target.E →L[ℝ] (Fin A.n → ℝ) from
          mfderiv x.raw.target.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime)) q) v =
        gG a A (y 0, 0)
          ((show x.raw.target.E →L[ℝ] x.raw.target.E from x.raw.toCoords a q) v) := by
      rintro q rfl v
      exact mfderiv_log a A hw0 v
    have hout : x.raw.map.outward b y = A.exp (y 0 : FloerTime) (w y) :=
      (FloerCylinderMap.exp_logAt x.raw.map b A hin _ (hNM.trans hyM.le)).symm
    have hv : (show x.raw.target.E →L[ℝ] x.raw.target.E from
          x.raw.toCoords a (x.raw.liftMap z)) (ξ z) = mM a A (y 0, w y) (χ y) := by
      have e : χ y = gG a A (y 0, w y)
          ((show x.raw.target.E →L[ℝ] x.raw.target.E from
            x.raw.toCoords a (x.raw.map.outward b y)) (ξ z)) :=
        (hlog _ hout (ξ z) : _)
      rw [e, mM_gG a A hw1, hlift, ← hout]
    have hUb : U.outward b y = A.exp (y 0 : FloerTime) 0 := by
      rw [horb y hyM, A.center]
    have hκy : κ y = gG a A (y 0, 0)
        ((show x.raw.target.E →L[ℝ] x.raw.target.E from x.raw.toCoords a (U.outward true z))
          ((show PlaneCoord →L[ℝ] x.raw.target.E from τ.forms U η z) (planeDir d) -
            (show PlaneCoord →L[ℝ] x.raw.target.E from η₀ z) (planeDir d))) := by
      rw [hUz, ← hUb]
      exact (hlog0 _ hUb _ : _)
    have hid := hae hzB d
    rw [hid, hpack, hv] at hκy
    have hshift := xiVal_shift τ C a a d (σ * y 1) s0 (y 0) (wT A a σ (y 0) (tjet w y))
      (mM a A (y 0, w y) (χ y)) I hI (hσI y hyM) hs0 hJ hH hτ
      (by
        show (σ * y 1, expC a A (y 0, pchi A (tjet w y)), expC a A (y 0, 0)) ∈ mDom τ a a
        rw [(hpchi y).1]
        exact mem_mDom_tube τ A hw1 hw0 hwτ)
    rw [hshift] at hκy
    rw [hκy]
    show gG a A (y 0, 0) (xiL τ C a a d (s0, y 0, wT A a σ (y 0) (tjet w y))
      (mM a A (y 0, pchi A (tjet w y)) (χ y))) = _
    rw [(hpchi y).1, xiL_apply]
  have hall : ∀ᵐ y ∂volume.restrict (endStrip M), ∀ s ∈ T,
      Real.cos (2 * Real.pi * ε s) < Real.cos (2 * Real.pi * (y 0 - s)) →
        termT τ C A ((floerOrbitAt x.raw.p x.raw.q b).loop (s : FloerTime)) σ s0 d
          (y 0, tjet w y) (χ y) = κ y := by
    refine (ae_ball_iff T.countable_toSet).2 fun s hs => ?_
    have h := main s hs
    rw [ae_restrict_iff' (hcos s).measurableSet] at h
    rw [ae_restrict_iff' hstrip.measurableSet]
    filter_upwards [h] with y hy hyM hyc
    exact hy ⟨hyM, hyc⟩
  filter_upwards [hall] with y hy
  exact hΨ _ _ _ _ hy

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact
