import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Flow
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Neigh.Proof
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Coord.Proof
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Cross.Proof
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Graph.Proof

/-!
# The gluing chart of a two-piece broken trajectory (Weber, Theorem 3.9)

The chart is parametrised by the gluing time `T`: in coordinates `A + g` around the breaking
point, the two transverse disks coming from the two pieces are flowed until they are graphs over
the two factors, and `T` is the length of the orbit segment joining these graphs.
-/

noncomputable section

open scoped Manifold ContDiff Topology NNReal
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.MC

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 3200000

namespace ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue

open ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo

attribute [local instance 2000] ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.t2_normed

/-- A continuous injective arc whose image covers a neighbourhood of its initial point gives a
half-line chart there. -/
theorem chart_of_curve {Y : Type} [TopologicalSpace Y] [T2Space Y] (H : ℝ → Y)
    (hc : ContinuousOn H (Icc 0 1)) (hi : InjOn H (Icc 0 1))
    (O : Set Y) (hO : IsOpen O) (hsub : O ⊆ H '' Ico 0 1) :
    ∃ e : PartialHomeomorph Y (Fin 1 → ℝ≥0), e.source = O ∧ e (H 0) 0 = 0 ∧
      ∀ y ∈ O, e y 0 = 0 → y = H 0 := by
  have : Nonempty ℝ := ⟨0⟩
  set g : Y → ℝ := Function.invFunOn H (Icc 0 1) with hg
  have hgl : ∀ u ∈ Icc (0 : ℝ) 1, g (H u) = u := fun u hu => hi.leftInvOn_invFunOn hu
  have hO' : ∀ y ∈ O, g y ∈ Ico (0 : ℝ) 1 ∧ H (g y) = y := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := hsub hy
    rw [hgl u (Ico_subset_Icc_self hu)]
    exact ⟨hu, rfl⟩
  have hgc : ContinuousOn g O := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨H '' (Icc 0 1 ∩ C),
      ((isCompact_Icc.inter_right hC).image_of_continuousOn (hc.mono inter_subset_left)).isClosed,
      ?_⟩
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨g y, ⟨Ico_subset_Icc_self (hO' y h2).1, h1⟩, (hO' y h2).2⟩, h2⟩
    · rintro ⟨⟨u, ⟨hu, huC⟩, rfl⟩, h2⟩
      refine ⟨?_, h2⟩
      show g (H u) ∈ C
      rw [hgl u hu]
      exact huC
  have hcoe : ∀ y ∈ O, ((g y).toNNReal : ℝ) = g y := fun y hy =>
    Real.coe_toNNReal _ (hO' y hy).1.1
  have hco : Continuous fun v : Fin 1 → ℝ≥0 => (v 0 : ℝ) :=
    NNReal.continuous_coe.comp (continuous_apply 0)
  have hT : IsOpen {v : Fin 1 → ℝ≥0 | (v 0 : ℝ) < 1 ∧ H (v 0) ∈ O} := by
    have h2 : ContinuousOn (fun v : Fin 1 → ℝ≥0 => H (v 0)) {v | (v 0 : ℝ) < 1} :=
      hc.comp hco.continuousOn fun v hv => ⟨NNReal.coe_nonneg _, le_of_lt hv⟩
    exact h2.isOpen_inter_preimage (isOpen_lt hco continuous_const) hO
  refine ⟨{ toFun := fun y _ => (g y).toNNReal
            invFun := fun v => H (v 0)
            source := O
            target := {v : Fin 1 → ℝ≥0 | (v 0 : ℝ) < 1 ∧ H (v 0) ∈ O}
            map_source' := ?_
            map_target' := fun v hv => hv.2
            left_inv' := ?_
            right_inv' := ?_
            open_source := hO
            open_target := hT
            continuousOn_toFun := ?_
            continuousOn_invFun := ?_ }, rfl, ?_, ?_⟩
  · intro y hy
    refine ⟨?_, ?_⟩
    · show ((g y).toNNReal : ℝ) < 1
      rw [hcoe y hy]
      exact (hO' y hy).1.2
    · show H ((g y).toNNReal : ℝ) ∈ O
      rw [hcoe y hy, (hO' y hy).2]
      exact hy
  · intro y hy
    show H ((g y).toNNReal : ℝ) = y
    rw [hcoe y hy, (hO' y hy).2]
  · intro v hv
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    show (g (H (v 0))).toNNReal = v 0
    rw [hgl _ ⟨NNReal.coe_nonneg _, hv.1.le⟩, Real.toNNReal_coe]
  · exact continuousOn_pi.2 fun _ => continuous_real_toNNReal.comp_continuousOn hgc
  · exact hc.comp hco.continuousOn fun v hv => ⟨NNReal.coe_nonneg _, hv.1.le⟩
  · show (g (H 0)).toNNReal = 0
    rw [hgl 0 (left_mem_Icc.2 zero_le_one), Real.toNNReal_zero]
  · intro y hy he
    change (g y).toNNReal = 0 at he
    have h1 : g y = 0 := le_antisymm (Real.toNNReal_eq_zero.1 he) (hO' y hy).1.1
    rw [← (hO' y hy).2, h1]

/-- The constant path in the one-point simplex. -/
def path01 : AN.FloerMorsePath 0 1 where
  positive := Nat.one_pos
  vertex := fun _ => 0
  first := rfl
  last := rfl
  ordered := monotone_const
  line := fun _ _ => AN.FloerSimplex.vertex 0
  smooth := fun _ => contDiff_const
  flow := fun _ _ j => j.elim0
  leftLimit := fun _ => by
    have e : (fun _ : ℝ => (AN.FloerSimplex.vertex 0 : AN.FloerSimplex 0)) =
        fun _ => AN.FloerSimplex.vertex 0 := rfl
    exact tendsto_const_nhds
  rightLimit := fun _ => tendsto_const_nhds

theorem proved :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (J : CompatibleJ M) (f : X → ℝ)
      (F : GradientFlow J f), IsMorseSmale F →
      ∀ (Λ : Type) (p q : X × Λ), trajectoryDimension E f 0 p.1 q.1 = 1 →
      ∀ x : MorseSpace J f 0 Λ p q, x.pieces = 2 →
      ∃ c : CornersChart (MorseSpace J f 0 Λ p q) 1, x ∈ c.e.source ∧
        ∀ y ∈ c.e.source, c.breaks y + 1 = y.pieces ∧ c.depth y = c.breaks y + y.faceDepth := by
  intro E _ _ X _ _ M J f F hMS Λ p q hdim x hx2
  haveI := M.compact
  haveI := M.hausdorff
  haveI := M.symp.manifold
  haveI := M.symp.finite
  haveI : SecondCountableTopology X := secondCountable_charted E X
  have hf : IsMorse E f := hMS.1
  have hfs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f := hf.1
  have hex := ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.proved E X M
  obtain ⟨_, huniq, hdesc, hfixed⟩ := hex.1 J f hfs
  have hcrit : ∀ z : X, z ∈ criticalLocus E f ↔ MC.gradient J f z = 0 := fun z =>
    ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.mem_criticalLocus_iff M J f hfs z
  have hfix : ∀ z ∈ criticalLocus E f, ∀ t, F.act t z = z := fun z hz => (hfixed F z).1 hz
  have hfixd : ∀ z ∈ criticalLocus E f, ∀ t, dflow F t z = z := fun z hz t => hfix z hz (-t)
  haveI : T2Space (MorseSpace J f 0 Λ p q) :=
    ((ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo.proved E X M J f hf).1 0 Λ p q).1
  have hind : morseIndex E f p.1 = morseIndex E f q.1 + 2 := by
    unfold trajectoryDimension at hdim
    omega
  have hpq : p.1 ≠ q.1 := fun h => by
    rw [h] at hind
    omega
  obtain ⟨σx, rfl⟩ : ∃ σ : StableTrajectories J f 0 Λ p q, Quotient.mk _ σ = x :=
    Quotient.inductionOn x fun a => ⟨a, rfl⟩
  have hlabel : p.2 = q.2 := by
    have h1 : σx.1.labelFrom = p.2 := congrArg Prod.snd σx.2.2.1
    have h2 : σx.1.labelTo = q.2 := congrArg Prod.snd σx.2.2.2
    rw [← h1, ← h2]
    exact σx.1.label_agree
  have hpc : p.1 ∈ criticalLocus E f :=
    (congrArg Prod.fst σx.2.2.1 : σx.1.crit ⟨0, Nat.succ_pos _⟩ = p.1) ▸ σx.1.critLocus _
  have hqc : q.1 ∈ criticalLocus E f :=
    (congrArg Prod.fst σx.2.2.2 : σx.1.crit (Fin.last σx.1.k) = q.1) ▸ σx.1.critLocus _
  obtain ⟨r, hr, -, -, hri1, hri2, u0, u1, hu0, hu1, u0bot, u0top, u1bot, u1top, hconv, hnear⟩ :=
    Neigh.proved E X M J f F hMS Λ p q hdim _ hx2
  have hpr : p.1 ≠ r := fun h => by
    rw [h] at hri1
    omega
  have hrq : r ≠ q.1 := fun h => by
    rw [h] at hri2
    omega
  -- orbits joining two different points are not stationary
  have hncr : ∀ (z a b : X), a ≠ b → Tendsto (fun t => dflow F t z) atBot (𝓝 a) →
      Tendsto (fun t => dflow F t z) atTop (𝓝 b) → z ∉ criticalLocus E f := by
    intro z a b hab h1 h2 hz
    have e : (fun t => dflow F t z) = fun _ => z := funext (hfixd z hz)
    rw [e] at h1 h2
    have e1 : z = a := tendsto_nhds_unique tendsto_const_nhds h1
    have e2 : z = b := tendsto_nhds_unique tendsto_const_nhds h2
    exact hab (e1.symm.trans e2)
  have hst : ∀ (z a : X), Tendsto (fun t => dflow F t z) atBot (𝓝 a) ↔ z ∈ stable F a := by
    intro z a
    constructor
    · intro h
      have h' := h.comp (tendsto_neg_atTop_atBot (β := ℝ))
      refine h'.congr fun t => ?_
      show F.act (- -t) z = F.act t z
      rw [neg_neg]
    · intro h
      exact h.comp (tendsto_neg_atBot_atTop (β := ℝ))
  have hun : ∀ (z a : X), Tendsto (fun t => dflow F t z) atTop (𝓝 a) ↔ z ∈ unstable F a := by
    intro z a
    constructor
    · intro h
      have h' := h.comp (tendsto_neg_atBot_atTop (β := ℝ))
      refine h'.congr fun t => ?_
      show F.act (- -t) z = F.act t z
      rw [neg_neg]
    · intro h
      exact h.comp (tendsto_neg_atTop_atBot (β := ℝ))
  have hu0d : ∀ t s, dflow F t (u0 s) = u0 (t + s) := by
    intro t s
    have e : ∀ a, u0 a = dflow F a (u0 0) := fun a => hu0 a
    rw [e s, e (t + s), ← dflow_add]
  have hu1d : ∀ t s, dflow F t (u1 s) = u1 (t + s) := by
    intro t s
    have e : ∀ a, u1 a = dflow F a (u1 0) := fun a => hu1 a
    rw [e s, e (t + s), ← dflow_add]
  have hu0b : ∀ s, Tendsto (fun t => dflow F t (u0 s)) atBot (𝓝 p.1) := fun s =>
    (u0bot.comp (tendsto_atBot_add_const_right atBot s tendsto_id)).congr fun t => (hu0d t s).symm
  have hu0t : ∀ s, Tendsto (fun t => dflow F t (u0 s)) atTop (𝓝 r) := fun s =>
    (u0top.comp (tendsto_atTop_add_const_right atTop s tendsto_id)).congr fun t => (hu0d t s).symm
  have hu1b : ∀ s, Tendsto (fun t => dflow F t (u1 s)) atBot (𝓝 r) := fun s =>
    (u1bot.comp (tendsto_atBot_add_const_right atBot s tendsto_id)).congr fun t => (hu1d t s).symm
  have hu1t : ∀ s, Tendsto (fun t => dflow F t (u1 s)) atTop (𝓝 q.1) := fun s =>
    (u1top.comp (tendsto_atTop_add_const_right atTop s tendsto_id)).congr fun t => (hu1d t s).symm
  -- the coordinates at the breaking point
  obtain ⟨k, m, hk, hkm, A1, A2, μ, hμ, hA1, hA2, hco⟩ := Coord.proved E X M J f F hf r hr
  obtain ⟨εL, T0, hεL, hT0, hloc⟩ := Local.proved μ hμ
  set ε : ℝ≥0 := min εL (μ / 16).toNNReal with hεdef
  have hε : 0 < ε := lt_min hεL (Real.toNNReal_pos.2 (by positivity))
  obtain ⟨g, δ, φ, hδ, hg1, hg0, hDg0, hgL, hsrc, hφ0, hφs, hφinv, hfwd, hODE⟩ := hco ε hε
  have hgL16 : LipschitzWith (μ / 16).toNNReal g := hgL.weaken (min_le_right _ _)
  have hgLL : LipschitzWith εL g := hgL.weaken (min_le_left _ _)
  have hgn : ∀ y z, ‖g y - g z‖ ≤ μ / 16 * ‖y - z‖ := by
    intro y z
    have h := hgL16.dist_le_mul y z
    rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at h
  set V : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m) :=
    fun y => (A1 y.1, A2 y.2) + g y with hVdef
  set K : ℝ := ‖A1‖ + ‖A2‖ + μ / 16 with hKdef
  have hK : 0 < K := by
    have h1 := norm_nonneg A1
    have h2 := norm_nonneg A2
    rw [hKdef]
    linarith only [h1, h2, hμ]
  have hVK : ∀ y z, ‖V y - V z‖ ≤ K * ‖y - z‖ := by
    intro y z
    have hA : ‖(A1 (y - z).1, A2 (y - z).2)‖ ≤ (‖A1‖ + ‖A2‖) * ‖y - z‖ := by
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · exact (A1.le_opNorm _).trans (mul_le_mul (le_add_of_nonneg_right (norm_nonneg _))
          (norm_fst_le _) (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
      · exact (A2.le_opNorm _).trans (mul_le_mul (le_add_of_nonneg_left (norm_nonneg _))
          (norm_snd_le _) (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    have e : V y - V z = (A1 (y - z).1, A2 (y - z).2) + (g y - g z) := by
      have h2 : (A1 (y - z).1, A2 (y - z).2) = (A1 y.1, A2 y.2) - (A1 z.1, A2 z.2) :=
        Prod.ext (map_sub A1 _ _) (map_sub A2 _ _)
      rw [h2]
      simp only [hVdef]
      abel
    rw [e, hKdef, add_mul]
    exact (norm_add_le _ _).trans (add_le_add hA (hgn y z))
  have hV0 : V 0 = 0 := by
    simp only [hVdef, Prod.fst_zero, Prod.snd_zero, map_zero, hg0, add_zero]
    rfl
  obtain ⟨Φ, hΦ0, hΦ, hΦadd⟩ := Flow.exists_flow V K hK.le hVK hV0
  have hΦsol : ∀ z (s : Set ℝ), ∀ t ∈ s, HasDerivWithinAt (fun u => Φ u z) (V (Φ t z)) s t :=
    fun z _ t _ => (hΦ z t).hasDerivWithinAt
  have hr0src : (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) ∈ φ.source := by
    rw [hsrc]
    exact mem_ball_self hδ
  have hrtgt : r ∈ φ.target := hφ0 ▸ φ.map_source hr0src
  have hsymr : φ.symm r = 0 := by rw [← hφ0]; exact φ.left_inv hr0src
  have hball : ∀ y, ‖y‖ < δ → y ∈ φ.source := fun y hy => by
    rw [hsrc]
    exact mem_ball_zero_iff.2 hy
  -- passing between coordinates and the manifold
  have horb : ∀ (w : X) (T : ℝ), (∀ t ∈ Icc (0 : ℝ) T, F.act (-t) w ∈ φ.target) →
      0 ≤ T → Φ T (φ.symm w) = φ.symm (F.act (-T) w) := by
    intro w T h hT
    have h1 := hODE w T h
    have h2 := Flow.sol_dist (V := V) hK.le hVK (x := fun s => Φ s (φ.symm w))
      (y := fun s => φ.symm (F.act (-s) w)) (T := T) (hΦsol _ _) h1 T (right_mem_Icc.2 hT)
    have h0 : Φ 0 (φ.symm w) - φ.symm (F.act (-0) w) = 0 := by
      rw [hΦ0, neg_zero, F.initial, sub_self]
    rw [h0, norm_zero, zero_mul] at h2
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  have hpush : ∀ z (T : ℝ), (∀ u ∈ Icc (0 : ℝ) T, ‖Φ u z‖ < δ) →
      ∀ u ∈ Icc (0 : ℝ) T, φ (Φ u z) = F.act (-u) (φ z) := by
    intro z T h u hu
    have h1 := hfwd (fun u => Φ u z) T
      (fun t ht => ⟨hΦsol z _ t ht, mem_ball_zero_iff.2 (h t ht)⟩) u hu
    simpa only [hΦ0] using h1
  set d : ℝ := δ / 16 with hddef
  have hd : 0 < d := by positivity
  have h7d : 7 * d < δ := by rw [hddef]; linarith only [hδ]
  have h2d : 2 * d < δ := by rw [hddef]; linarith only [hδ]
  have hdδ : d < δ := by rw [hddef]; linarith only [hδ]
  have hnear0 : ∀ᶠ y in 𝓝 r, y ∈ φ.target ∧ ‖φ.symm y‖ < d := by
    have h1 : ContinuousAt φ.symm r := φ.continuousAt_symm hrtgt
    have h2 : ∀ᶠ y in 𝓝 r, φ.symm y ∈ ball (0 : EuclideanSpace ℝ (Fin k) ×
        EuclideanSpace ℝ (Fin m)) d :=
      h1.preimage_mem_nhds (by rw [hsymr]; exact ball_mem_nhds 0 hd)
    filter_upwards [φ.open_target.mem_nhds hrtgt, h2] with y h3 h4
    exact ⟨h3, mem_ball_zero_iff.1 h4⟩
  obtain ⟨s1, hs1⟩ := eventually_atTop.1 (u0top.eventually hnear0)
  obtain ⟨s2, hs2⟩ := eventually_atBot.1 (u1bot.eventually hnear0)
  set a0 := φ.symm (u0 s1) with ha0def
  set b0 := φ.symm (u1 s2) with hb0def
  have hφa0 : φ a0 = u0 s1 := φ.right_inv (hs1 s1 le_rfl).1
  have hφb0 : φ b0 = u1 s2 := φ.right_inv (hs2 s2 le_rfl).1
  have ha0ball : a0 ∈ ball (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) δ :=
    hsrc ▸ φ.map_target (hs1 s1 le_rfl).1
  have hb0ball : b0 ∈ ball (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) δ :=
    hsrc ▸ φ.map_target (hs2 s2 le_rfl).1
  have hfwd0 : ∀ t : ℝ, 0 ≤ t → F.act (-t) (u0 s1) = u0 (t + s1) := fun t _ => hu0d t s1
  have hbwd1 : ∀ t : ℝ, F.act (-t) (u1 (s2 - t)) = u1 s2 := fun t => by
    have h := hu1d t (s2 - t)
    rwa [add_sub_cancel] at h
  have hΦa : ∀ t, 0 ≤ t → Φ t a0 = φ.symm (u0 (t + s1)) := by
    intro t ht
    rw [ha0def, horb (u0 s1) t (fun s hs => by
      rw [hfwd0 s hs.1]
      exact (hs1 _ (by linarith only [hs.1])).1) ht, hfwd0 t ht]
  have hΦb : ∀ t, 0 ≤ t → Φ (-t) b0 = φ.symm (u1 (s2 - t)) := by
    intro t ht
    have h1 : Φ t (φ.symm (u1 (s2 - t))) = b0 := by
      rw [horb (u1 (s2 - t)) t (fun s hs => by
        have e : F.act (-s) (u1 (s2 - t)) = u1 (s + (s2 - t)) := hu1d s (s2 - t)
        rw [e]
        exact (hs2 _ (by linarith only [hs.2])).1) ht, hbwd1 t]
    rw [← h1, ← hΦadd, neg_add_cancel, hΦ0]
  have hΦan : ∀ t, 0 ≤ t → ‖Φ t a0‖ ≤ d := fun t ht => by
    rw [hΦa t ht]
    exact (hs1 _ (by linarith only [ht])).2.le
  have hΦbn : ∀ t, 0 ≤ t → ‖Φ (-t) b0‖ ≤ d := fun t ht => by
    rw [hΦb t ht]
    exact (hs2 _ (by linarith only [ht])).2.le
  -- the two transverse disks
  have hcr := Cross.proved E X M J f F hMS k m hkm A1 A2 μ hμ hA1 hA2 g δ φ hδ hg1 hg0 hDg0
    hgL16 hsrc r hr hk hφ0 hφs hφinv hODE
  obtain ⟨σ, U, hUo, h0U, hσ, hσ0, hσm, htr, hcomp⟩ :=
    hcr.1 p.1 hpc (by omega) a0 ha0ball (by rw [hφa0]; exact (hst _ _).1 (hu0b s1))
      (by rw [hφa0]; exact (hun _ _).1 (hu0t s1))
      (fun t ht => by
        rw [hφa0, hfwd0 t ht]
        exact (hs1 _ (by linarith only [ht])).1)
  obtain ⟨τ, W, hWo, h0W, hτ, hτ0, hτm, htr', hcomp'⟩ :=
    hcr.2 q.1 hqc (by omega) b0 hb0ball (by rw [hφb0]; exact (hun _ _).1 (hu1t s2))
      (by rw [hφb0]; exact (hst _ _).1 (hu1b s2))
      (fun t ht => by
        have e : F.act t (φ b0) = u1 (-t + s2) := by
          have h := hu1d (-t) s2
          unfold dflow at h
          rwa [neg_neg, ← hφb0] at h
        rw [e]
        exact (hs2 _ (by linarith only [ht])).1)
  have hlimα : Tendsto (fun t => Φ t (σ 0)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => φ.symm (u0 (t + s1))) atTop (𝓝 0) := by
      have h2 := (φ.continuousAt_symm hrtgt).tendsto.comp
        (u0top.comp (tendsto_atTop_add_const_right atTop s1 tendsto_id))
      rwa [hsymr] at h2
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [hσ0, hΦa t ht]
  have hlimβ : Tendsto (fun t => Φ (-t) b0) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => φ.symm (u1 (s2 - t))) atTop (𝓝 0) := by
      have h3 : Tendsto (fun t : ℝ => s2 - t) atTop atBot := by
        have := tendsto_atBot_add_const_left atTop s2 (tendsto_neg_atTop_atBot (β := ℝ))
        exact this.congr fun t => (sub_eq_add_neg _ _).symm
      have h2 := (φ.continuousAt_symm hrtgt).tendsto.comp (u1bot.comp h3)
      rwa [hsymr] at h2
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [hΦb t ht]
  have htr1 : ∀ (v : EuclideanSpace ℝ (Fin k))
      (w : ℝ → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)),
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w ((A1 (w t).1, A2 (w t).2)
        + fderiv ℝ g (Φ t (σ 0)) (w t)) (Ici 0) t) →
      w 0 = fderiv ℝ σ 0 v → Tendsto w atTop (𝓝 0) → v = 0 := by
    intro v w hw hw0 hlim
    refine htr v w (fun t ht => ?_) hw0 hlim
    have ht0 : (0 : ℝ) ≤ t := ht
    have e : φ.symm (F.act (-t) (φ a0)) = Φ t (σ 0) := by
      rw [hσ0, hΦa t ht0, hφa0, hfwd0 t ht0]
    rw [e]
    exact hw t ht
  -- the second system, obtained by reversing time and exchanging the factors
  set sw : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :=
    ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin m))
    with hswdef
  set g' : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) := fun y => -(g y.swap).swap with hg'def
  set Ψ : ℝ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) →
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) :=
    fun t z => (Φ (-t) z.swap).swap with hΨdef
  set τ' : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) :=
    fun b => (τ b).swap with hτ'def
  have hg'fd : ∀ y, HasFDerivAt g'
      (-(sw.toContinuousLinearMap.comp ((fderiv ℝ g y.swap).comp
        sw.symm.toContinuousLinearMap))) y := by
    intro y
    have h1 : HasFDerivAt g (fderiv ℝ g y.swap) (sw.symm y) :=
      ((hg1.differentiable le_rfl) y.swap).hasFDerivAt
    exact (sw.hasFDerivAt.comp y (h1.comp y sw.symm.hasFDerivAt)).neg
  have hg'1 : ContDiff ℝ 1 g' :=
    (sw.contDiff.comp (hg1.comp sw.symm.contDiff)).neg
  have hg'0 : g' 0 = 0 := by
    simp only [hg'def, Prod.swap_zero, hg0, neg_zero]
  have hDg'0 : fderiv ℝ g' 0 = 0 := by
    rw [(hg'fd 0).fderiv, Prod.swap_zero, hDg0, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero, neg_zero]
  have hg'n : ∀ y z, ‖g' y - g' z‖ ≤ μ / 16 * ‖y - z‖ := by
    intro y z
    have e : g' y - g' z = (g z.swap - g y.swap).swap := by
      simp only [hg'def]
      rw [neg_sub_neg]
      rfl
    have e2 : z.swap - y.swap = (z - y).swap := rfl
    rw [e, Local.norm_swap]
    refine (hgn _ _).trans (le_of_eq ?_)
    rw [e2, Local.norm_swap, norm_sub_rev]
  have hg'L : LipschitzWith (μ / 16).toNNReal g' :=
    LipschitzWith.of_dist_le_mul fun y z => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      exact hg'n y z
  have hA1' : ∀ v : EuclideanSpace ℝ (Fin m), μ * ‖v‖ ^ 2 ≤ inner (𝕜 := ℝ) ((-A2) v) v := by
    intro v
    have h := hA2 v
    rw [ContinuousLinearMap.neg_apply, inner_neg_left]
    linarith only [h]
  have hA2' : ∀ w : EuclideanSpace ℝ (Fin k),
      inner (𝕜 := ℝ) ((-A1) w) w ≤ -(μ * ‖w‖ ^ 2) := by
    intro w
    have h := hA1 w
    rw [ContinuousLinearMap.neg_apply, inner_neg_left]
    linarith only [h]
  have hΨ0 : ∀ z, Ψ 0 z = z := fun z => by
    simp only [hΨdef, neg_zero, hΦ0, Prod.swap_swap]
  have hΨ : ∀ z t, HasDerivAt (fun s => Ψ s z)
      (((-A2) (Ψ t z).1, (-A1) (Ψ t z).2) + g' (Ψ t z)) t := by
    intro z t
    have h1 := (hΦ z.swap (-t)).scomp t (hasDerivAt_neg t)
    have h2 := sw.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h1
    refine h2.congr_deriv ?_
    rw [neg_one_smul, map_neg]
    refine Prod.ext ?_ ?_
    · show -(V (Φ (-t) z.swap)).2 =
        (-A2) (Φ (-t) z.swap).2 + -(g (Φ (-t) z.swap)).2
      rw [ContinuousLinearMap.neg_apply]
      show -(A2 (Φ (-t) z.swap).2 + (g (Φ (-t) z.swap)).2) = _
      abel
    · show -(V (Φ (-t) z.swap)).1 =
        (-A1) (Φ (-t) z.swap).1 + -(g (Φ (-t) z.swap)).1
      rw [ContinuousLinearMap.neg_apply]
      show -(A1 (Φ (-t) z.swap).1 + (g (Φ (-t) z.swap)).1) = _
      abel
  have hτ'0 : τ' 0 = b0.swap := by simp only [hτ'def, hτ0]
  have hτ' : ContDiffOn ℝ 1 τ' W := sw.contDiff.comp_contDiffOn hτ
  have hΨτ : ∀ t (b : EuclideanSpace ℝ (Fin m)), Ψ t (τ' b) = (Φ (-t) (τ b)).swap := fun t b => by
    simp only [hΨdef, hτ'def, Prod.swap_swap]
  have hlimΨ : Tendsto (fun t => Ψ t (τ' 0)) atTop (𝓝 0) := by
    have h1 := (sw.continuous.tendsto 0).comp hlimβ
    rw [map_zero] at h1
    refine h1.congr fun t => ?_
    rw [hΨτ, hτ0]
    rfl
  have htr2 : ∀ (v : EuclideanSpace ℝ (Fin m))
      (w : ℝ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)),
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w (((-A2) (w t).1, (-A1) (w t).2)
        + fderiv ℝ g' (Ψ t (τ' 0)) (w t)) (Ici 0) t) →
      w 0 = fderiv ℝ τ' 0 v → Tendsto w atTop (𝓝 0) → v = 0 := by
    intro v w hw hw0 hlim
    have hτd : DifferentiableAt ℝ τ 0 :=
      (hτ.contDiffAt (hWo.mem_nhds h0W)).differentiableAt le_rfl
    have hfdτ : fderiv ℝ τ' 0 = sw.toContinuousLinearMap.comp (fderiv ℝ τ 0) :=
      (sw.hasFDerivAt.comp 0 hτd.hasFDerivAt).fderiv
    refine htr' v (fun t => (w (-t)).swap) (fun t ht => ?_) ?_ ?_
    · have ht0 : t ≤ 0 := ht
      have hmaps : MapsTo (fun s : ℝ => -s) (Iic 0) (Ici 0) := fun s hs => by
        have : s ≤ 0 := hs
        exact neg_nonneg.2 this
      have h1 := (hw (-t) (hmaps ht)).scomp t ((hasDerivAt_neg t).hasDerivWithinAt (s := Iic 0))
        hmaps
      have h2 := sw.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t h1
      refine h2.congr_deriv ?_
      have hbase : (Ψ (-t) (τ' 0)).swap = φ.symm (F.act (-t) (φ b0)) := by
        rw [hΨτ, Prod.swap_swap, neg_neg, hτ0]
        have e1 : Φ t b0 = φ.symm (u1 (s2 - -t)) := by
          have h := hΦb (-t) (neg_nonneg.2 ht0)
          rwa [neg_neg] at h
        have e2 : F.act (-t) (φ b0) = u1 (s2 - -t) := by
          rw [hφb0, sub_neg_eq_add, add_comm]
          exact hu1d t s2
        rw [e1, e2]
      rw [(hg'fd _).fderiv, hbase, neg_one_smul, map_neg]
      refine Prod.ext ?_ ?_
      · show -(((-A1) (w (-t)).2 +
            -((fderiv ℝ g (φ.symm (F.act (-t) (φ b0)))) (w (-t)).swap).1)) = _
        rw [ContinuousLinearMap.neg_apply, neg_add, neg_neg, neg_neg]
        rfl
      · show -(((-A2) (w (-t)).1 +
            -((fderiv ℝ g (φ.symm (F.act (-t) (φ b0)))) (w (-t)).swap).2)) = _
        rw [ContinuousLinearMap.neg_apply, neg_add, neg_neg, neg_neg]
        rfl
    · show (w (-0)).swap = fderiv ℝ τ 0 v
      rw [neg_zero, hw0, hfdτ]
      exact Prod.swap_swap _
    · have h1 := (sw.symm.continuous.tendsto 0).comp (hlim.comp (tendsto_neg_atBot_atTop (β := ℝ)))
      rw [map_zero] at h1
      exact h1
  -- the disks become graphs
  set η : ℝ := d / 8 with hηdef
  have hη : 0 < η := by positivity
  have hηd : 2 * η ≤ d := by rw [hηdef]; linarith only [hd]
  set C1 : ℝ := Real.exp (K * (2 / μ)) with hC1
  have hC1pos : 0 < C1 := Real.exp_pos _
  have hC11 : 1 ≤ C1 := Real.one_le_exp (mul_nonneg hK.le (div_nonneg zero_le_two hμ.le))
  have hsmall : ∀ (n : ℕ) (ρ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) (S : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen S → (0 : EuclideanSpace ℝ (Fin n)) ∈ S → ContDiffOn ℝ 1 ρ S → ∀ c : ℝ, 0 < c →
      ∃ κ : ℝ, 0 < κ ∧ ∀ a, ‖a‖ ≤ κ → a ∈ S ∧ ‖ρ a - ρ 0‖ ≤ c := by
    intro n ρ S hS h0 hρ c hc
    have h1 : ContinuousAt ρ 0 := hρ.continuousOn.continuousAt (hS.mem_nhds h0)
    have h2 : ∀ᶠ a in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), a ∈ S ∧ ‖ρ a - ρ 0‖ ≤ c := by
      refine Filter.Eventually.and (hS.mem_nhds h0) ?_
      have h3 := h1.preimage_mem_nhds (closedBall_mem_nhds (ρ 0) hc)
      filter_upwards [h3] with a ha
      rwa [mem_preimage, mem_closedBall, dist_eq_norm] at ha
    obtain ⟨κ, hκ, h4⟩ := (nhds_basis_closedBall.eventually_iff).1 h2
    exact ⟨κ, hκ, fun a ha => h4 (mem_closedBall_zero_iff.2 ha)⟩
  obtain ⟨κ1, hκ1, hκ1S⟩ := hsmall k σ U hUo h0U hσ (d / C1) (by positivity)
  obtain ⟨κ2, hκ2, hκ2S⟩ := hsmall m τ W hWo h0W hτ (d / C1) (by positivity)
  obtain ⟨t1, κ1', G1, ht1, hκ1', hκ1le, hG1, hΦt1η, hG10, hcov1, hland1⟩ :=
    Graph.proved (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin m)) A1 A2 μ hμ hA1 hA2 g hg1
      hg0 hDg0 hgL16 Φ hΦ0 hΦ σ U hUo h0U hσ hlimα htr1 d η κ1 hη hηd hκ1
  obtain ⟨t2, κ2', G2, ht2, hκ2', hκ2le, hG2, hΨt2η, hG20, hcov2, hland2⟩ :=
    Graph.proved (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k)) (-A2) (-A1) μ hμ hA1'
      hA2' g' hg'1 hg'0 hDg'0 hg'L Ψ hΨ0 hΨ τ' W hWo h0W hτ' hlimΨ htr2 d η κ2 hη hηd hκ2
  -- the boundary value problems
  obtain ⟨α, β, z, ⟨hαs, hαg, hαt, hαu⟩, ⟨hβs, hβg, hβt, hβu⟩, hz, hzc, hzlim⟩ :=
    hloc (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin m)) A1 A2 hA1 hA2 g V hgLL hg0
      (fun _ => rfl) G1 G2 hG1 hG2
  have hland10 := (hland1 0 (by rw [norm_zero]; exact hκ1'.le)).2.2
  rw [hσ0] at hland10
  have hland20 := (hland2 0 (by rw [norm_zero]; exact hκ2'.le)).2.2
  rw [hΨτ, hτ0] at hland20
  have hαeq : EqOn (fun t => Φ (t + t1) a0) α (Ici 0) := by
    refine hαu _ (fun t _ => ?_) ?_ ?_
    · exact ((hΦ a0 (t + t1)).comp_add_const t t1).hasDerivWithinAt
    · show (Φ (0 + t1) a0).2 = G1 (Φ (0 + t1) a0).1
      rw [zero_add]
      exact hland10
    · refine isBounded_iff_forall_norm_le.2 ⟨d, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      have ht0 : (0 : ℝ) ≤ t := ht
      exact hΦan _ (by linarith only [ht0, ht1])
  have hβeq : EqOn (fun t => Φ (t - t2) b0) β (Iic 0) := by
    refine hβu _ (fun t _ => ?_) ?_ ?_
    · have h := (hΦ b0 (t + -t2)).comp_add_const t (-t2)
      have e : (fun x => Φ (x + -t2) b0) = fun x => Φ (x - t2) b0 := by
        funext x
        rw [← sub_eq_add_neg]
      rw [e, ← sub_eq_add_neg] at h
      exact h.hasDerivWithinAt
    · show (Φ (0 - t2) b0).1 = G2 (Φ (0 - t2) b0).2
      rw [zero_sub]
      exact hland20
    · refine isBounded_iff_forall_norm_le.2 ⟨d, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      have ht0 : t ≤ 0 := ht
      have e : t - t2 = -(t2 - t) := by ring
      show ‖Φ (t - t2) b0‖ ≤ d
      rw [e]
      exact hΦbn _ (by linarith only [ht0, ht2])
  have hα0 : α 0 = Φ t1 a0 := by
    have h := hαeq (le_refl (0 : ℝ))
    simp only [zero_add] at h
    exact h.symm
  have hβ0 : β 0 = Φ (-t2) b0 := by
    have h := hβeq (le_refl (0 : ℝ))
    simp only [zero_sub] at h
    exact h.symm
  have hzn : ∀ T, T0 ≤ T → ∀ t ∈ Icc (0 : ℝ) T, ‖z T t‖ ≤ d := by
    intro T hT t ht
    refine ((hz T hT).2.2.2.1 t ht).trans ?_
    have h1 : ‖G1 0‖ ≤ d / 8 := hG10
    have h2 : ‖G2 0‖ ≤ d / 8 := hG20
    linarith only [h1, h2, hd]
  have hzsol : ∀ T, T0 ≤ T → ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (z T) (V (z T t)) (Icc 0 T) t := fun T hT => (hz T hT).1
  have hzsrc : ∀ T, T0 ≤ T → ∀ t ∈ Icc (0 : ℝ) T, z T t ∈ φ.source := fun T hT t ht =>
    hball _ ((hzn T hT t ht).trans_lt hdδ)
  set w : ℝ → X := fun T => φ (z T 0) with hwdef
  have hT00 : ∀ T, T0 ≤ T → (0 : ℝ) ≤ T := fun T hT => hT0.le.trans hT
  have hP1 : ∀ T, T0 ≤ T → ∀ t ∈ Icc (0 : ℝ) T, φ (z T t) = F.act (-t) (w T) := by
    intro T hT t ht
    exact hfwd (z T) T (fun s hs => ⟨hzsol T hT s hs,
      mem_ball_zero_iff.2 ((hzn T hT s hs).trans_lt hdδ)⟩) t ht
  -- orbit segments of the disks stay in the coordinate ball
  have hVK' : ∀ y y' : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k),
      ‖(((-A2) y.1, (-A1) y.2) + g' y) - (((-A2) y'.1, (-A1) y'.2) + g' y')‖ ≤
        K * ‖y - y'‖ := by
    intro y y'
    have e : (((-A2) y.1, (-A1) y.2) + g' y) - (((-A2) y'.1, (-A1) y'.2) + g' y') =
        (V y'.swap - V y.swap).swap := by
      refine Prod.ext ?_ ?_
      · show (-A2) y.1 + -(g y.swap).2 - ((-A2) y'.1 + -(g y'.swap).2) =
          (A2 y'.1 + (g y'.swap).2) - (A2 y.1 + (g y.swap).2)
        rw [ContinuousLinearMap.neg_apply, ContinuousLinearMap.neg_apply]
        abel
      · show (-A1) y.2 + -(g y.swap).1 - ((-A1) y'.2 + -(g y'.swap).1) =
          (A1 y'.2 + (g y'.swap).1) - (A1 y.2 + (g y.swap).1)
        rw [ContinuousLinearMap.neg_apply, ContinuousLinearMap.neg_apply]
        abel
    have e2 : y'.swap - y.swap = (y' - y).swap := rfl
    rw [e, Local.norm_swap]
    refine (hVK _ _).trans (le_of_eq ?_)
    rw [e2, Local.norm_swap, norm_sub_rev]
  set S0 : Local.Sys (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin m)) :=
    ⟨A1, A2, g, 0, 0⟩ with hS0def
  have hS0 : S0.Hyp μ :=
    { pos := hμ
      hA1 := hA1
      hA2 := hA2
      hg := hgn
      hg0 := hg0
      hG1 := fun x y => by
        show ‖(0 : EuclideanSpace ℝ (Fin m)) - 0‖ ≤ _
        rw [sub_zero, norm_zero]
        exact norm_nonneg _
      hG2 := fun x y => by
        show ‖(0 : EuclideanSpace ℝ (Fin k)) - 0‖ ≤ _
        rw [sub_zero, norm_zero]
        exact norm_nonneg _ }
  set S0' : Local.Sys (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k)) :=
    ⟨-A2, -A1, g', 0, 0⟩ with hS0'def
  have hS0' : S0'.Hyp μ :=
    { pos := hμ
      hA1 := hA1'
      hA2 := hA2'
      hg := hg'n
      hg0 := hg'0
      hG1 := fun x y => by
        show ‖(0 : EuclideanSpace ℝ (Fin k)) - 0‖ ≤ _
        rw [sub_zero, norm_zero]
        exact norm_nonneg _
      hG2 := fun x y => by
        show ‖(0 : EuclideanSpace ℝ (Fin m)) - 0‖ ≤ _
        rw [sub_zero, norm_zero]
        exact norm_nonneg _ }
  have hmulC : ∀ c : ℝ, c ≤ d / C1 → c * C1 ≤ d := fun c hc =>
    (mul_le_mul_of_nonneg_right hc hC1pos.le).trans_eq (div_mul_cancel₀ d hC1pos.ne')
  have hdC : d / C1 ≤ d := div_le_self hd.le hC11
  have hob1 : ∀ a : EuclideanSpace ℝ (Fin k), ‖a‖ ≤ κ1 → ‖(Φ t1 (σ a)).1‖ ≤ d →
      ∀ s ∈ Icc (0 : ℝ) t1, ‖Φ s (σ a)‖ < δ := by
    intro a ha h1 s hs
    have h2 := (hκ1S a ha).2
    rw [hσ0] at h2
    refine (Flow.orbit_bound S0 (d := d) (t1 := t1) hS0 rfl rfl hK.le hVK
      (x := fun s => Φ s (σ a)) (y := fun s => Φ s a0) (hΦsol _ _) (hΦsol _ _)
      ?_ h1 (fun s hs => hΦan s hs.1) s hs).trans_lt h7d
    show ‖Φ 0 (σ a) - Φ 0 a0‖ * Real.exp (K * (2 / μ)) ≤ d
    rw [hΦ0, hΦ0, ← hC1]
    exact hmulC _ h2
  have hob2 : ∀ b : EuclideanSpace ℝ (Fin m), ‖b‖ ≤ κ2 → ‖(Ψ t2 (τ' b)).1‖ ≤ d →
      ∀ s ∈ Icc (0 : ℝ) t2, ‖Φ (-s) (τ b)‖ < δ := by
    intro b hb h1 s hs
    have h2 := (hκ2S b hb).2
    rw [hτ0] at h2
    have h3 := Flow.orbit_bound S0' (d := d) (t1 := t2) hS0' rfl rfl hK.le hVK'
      (x := fun s => Ψ s (τ' b)) (y := fun s => Ψ s (τ' 0))
      (fun t _ => (hΨ _ t).hasDerivWithinAt) (fun t _ => (hΨ _ t).hasDerivWithinAt)
      (by
        show ‖Ψ 0 (τ' b) - Ψ 0 (τ' 0)‖ * Real.exp (K * (2 / μ)) ≤ d
        rw [hΨ0, hΨ0, ← hC1]
        refine hmulC _ (le_trans (le_of_eq ?_) h2)
        have e : τ' b - τ' 0 = (τ b - b0).swap := by
          rw [hτ'0]
          rfl
        rw [e, Local.norm_swap]) h1
      (fun s hs => by
        show ‖Ψ s (τ' 0)‖ ≤ d
        rw [hΨτ, Local.norm_swap, hτ0]
        exact hΦbn s hs.1) s hs
    have h4 : ‖Φ (-s) (τ b)‖ = ‖Ψ s (τ' b)‖ := by rw [hΨτ, Local.norm_swap]
    rw [h4]
    exact h3.trans_lt h7d
  have hpush2 : ∀ (b : EuclideanSpace ℝ (Fin m)) (L : ℝ),
      (∀ s ∈ Icc (0 : ℝ) L, ‖Φ (-s) (τ b)‖ < δ) → ∀ s ∈ Icc (0 : ℝ) L,
      φ (Φ (-s) (τ b)) = F.act s (φ (τ b)) := by
    intro b L h s hs
    have h1 : ∀ u ∈ Icc (0 : ℝ) s, ‖Φ u (Φ (-s) (τ b))‖ < δ := by
      intro u hu
      have e : Φ u (Φ (-s) (τ b)) = Φ (-(s - u)) (τ b) := by
        rw [← hΦadd]
        congr 1
        ring
      rw [e]
      exact h _ ⟨by linarith only [hu.2], by linarith only [hu.1, hs.2]⟩
    have h2 := hpush (Φ (-s) (τ b)) s h1 s (right_mem_Icc.2 hs.1)
    rw [← hΦadd, add_neg_cancel, hΦ0] at h2
    rw [h2, ← F.compose, add_neg_cancel, F.initial]
  have hP2 : ∀ T, T0 ≤ T → w T ∈ stable F p.1 := by
    intro T hT
    have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 (hT00 T hT)
    have hy : ‖(z T 0).1‖ ≤ d := (norm_fst_le _).trans (hzn T hT 0 h0T)
    obtain ⟨a, haU, ha, he⟩ := hcov1 _ hy
    have he' : Φ t1 (σ a) = z T 0 := by
      rw [he]
      exact Prod.ext rfl ((hz T hT).2.1).symm
    have h1 : w T = F.act (-t1) (φ (σ a)) := by
      have h := hpush (σ a) t1 (hob1 a ha (by rw [he']; exact hy)) t1 (right_mem_Icc.2 ht1)
      rwa [he'] at h
    rw [h1]
    exact Neigh.stable_flow F (hσm a haU).2 t1
  have hP3 : ∀ T, T0 ≤ T → F.act (-T) (w T) ∈ unstable F q.1 := by
    intro T hT
    have hTT : T ∈ Icc 0 T := right_mem_Icc.2 (hT00 T hT)
    have hy : ‖(z T T).2‖ ≤ d := (norm_snd_le _).trans (hzn T hT T hTT)
    obtain ⟨b, hbW, hb, he⟩ := hcov2 _ hy
    have he' : Φ (-t2) (τ b) = z T T := by
      have h : (Φ (-t2) (τ b)).swap = ((z T T).2, G2 (z T T).2) := by
        rw [← hΨτ]
        exact he
      have h' := congrArg Prod.swap h
      rw [Prod.swap_swap] at h'
      rw [h']
      exact Prod.ext ((hz T hT).2.2.1).symm rfl
    have h1 : F.act (-T) (w T) = F.act t2 (φ (τ b)) := by
      have hb1 : ‖(Ψ t2 (τ' b)).1‖ ≤ d := by
        rw [he]
        exact hy
      have h := hpush2 b t2 (hob2 b hb hb1) t2 (right_mem_Icc.2 ht2)
      rw [he'] at h
      rw [← hP1 T hT T hTT]
      exact h
    rw [h1]
    have h2 := Neigh.unstable_flow F (hτm b hbW).2 (-t2)
    unfold dflow at h2
    rwa [neg_neg] at h2
  have hwb : ∀ T, T0 ≤ T → Tendsto (fun t => dflow F t (w T)) atBot (𝓝 p.1) := fun T hT =>
    (hst _ _).2 (hP2 T hT)
  have hwt : ∀ T, T0 ≤ T → Tendsto (fun t => dflow F t (w T)) atTop (𝓝 q.1) := by
    intro T hT
    have h1 := (hun _ _).2 (hP3 T hT)
    have h2 := h1.comp (tendsto_atTop_add_const_right atTop (-T) tendsto_id)
    refine h2.congr fun t => ?_
    show dflow F (t + -T) (dflow F T (w T)) = dflow F t (w T)
    rw [← dflow_add, neg_add_cancel_right]
  have hwnc : ∀ T, T0 ≤ T → w T ∉ criticalLocus E f := fun T hT =>
    hncr _ _ _ hpq (hwb T hT) (hwt T hT)
  -- one-piece trajectories
  have hmk : ∀ z0 : X, Tendsto (fun t => dflow F t z0) atBot (𝓝 p.1) →
      Tendsto (fun t => dflow F t z0) atTop (𝓝 q.1) →
      ∃ σ : StableTrajectories J f 0 Λ p q, σ.1.k = 1 ∧
        (∀ i t, σ.1.u i t = dflow F t z0) ∧ (z0, AN.FloerSimplex.vertex 0) ∈ σ.1.image ∧
        (∀ (w' : X), (w', AN.FloerSimplex.vertex 0) ∈ σ.1.image → w' ∉ criticalLocus E f →
          ∃ s, w' = dflow F s z0) := by
    intro z0 h1 h2
    have hcl : ∀ i : Fin 2, (![p.1, q.1] : Fin 2 → X) i ∈ criticalLocus E f := by
      intro i
      fin_cases i
      · exact hpc
      · exact hqc
    set τ0 : MorseTrajectory J f 0 Λ :=
      { k := 1
        positive := Nat.one_pos
        line := path01
        u := fun _ s => dflow F s z0
        crit := ![p.1, q.1]
        critLocus := hcl
        flow := fun _ => dflow_descent F hdesc z0
        ends := fun i => by
          obtain rfl : i = 0 := Subsingleton.elim _ _
          exact ⟨h1, h2⟩
        labelFrom := p.2
        labelTo := q.2
        label_agree := hlabel } with hτ0def
    have hstab : Stable τ0 := by
      refine (stable_iff_no_constant _).2 fun i h => ?_
      obtain ⟨c, hc⟩ := h
      have hc' : ∀ t, dflow F t z0 = z0 := fun t => by
        have e1 : dflow F t z0 = c.1 := congrArg Prod.fst (hc t)
        have e2 : dflow F 0 z0 = c.1 := congrArg Prod.fst (hc 0)
        rw [e1, ← e2, dflow_zero]
      have h3 := h1
      have h4 := h2
      rw [show (fun t => dflow F t z0) = fun _ => z0 from funext hc'] at h3 h4
      have e1 : z0 = p.1 := tendsto_nhds_unique tendsto_const_nhds h3
      have e2 : z0 = q.1 := tendsto_nhds_unique tendsto_const_nhds h4
      exact hpq (e1.symm.trans e2)
    refine ⟨⟨τ0, hstab, rfl, rfl⟩, rfl, fun _ _ => rfl, ?_, ?_⟩
    · show (z0, AN.FloerSimplex.vertex 0) ∈ τ0.image
      rw [Topo.image_eq]
      refine Or.inl (mem_iUnion.2 ⟨⟨0, Nat.one_pos⟩, 0, ?_⟩)
      exact Prod.ext (dflow_zero F z0) (Subsingleton.elim _ _)
    · intro w' hw' hnc
      change (w', AN.FloerSimplex.vertex 0) ∈ τ0.image at hw'
      rw [Topo.image_eq] at hw'
      rcases hw' with hm | ⟨j, hj⟩
      · obtain ⟨i, t, ht⟩ := mem_iUnion.1 hm
        exact ⟨t, (congrArg Prod.fst ht).symm⟩
      · have e : τ0.crit j = w' := congrArg Prod.fst hj
        exact absurd (e ▸ τ0.critLocus j) hnc
  -- a class with one piece is determined by any non-stationary point it meets
  have hdet : ∀ (y y' : MorseSpace J f 0 Λ p q) (z0 : X), z0 ∉ criticalLocus E f →
      y.pieces = 1 → y'.pieces = 1 → (z0, AN.FloerSimplex.vertex 0) ∈ y.image →
      (z0, AN.FloerSimplex.vertex 0) ∈ y'.image → y = y' := by
    intro y y' z0 hz0 hy hy'
    refine Quotient.inductionOn₂ y y' (fun ρ ρ' hk hk' hm hm' => ?_) hy hy'
    change ρ.1.k = 1 at hk
    change ρ'.1.k = 1 at hk'
    change (z0, AN.FloerSimplex.vertex 0) ∈ ρ.1.image at hm
    change (z0, AN.FloerSimplex.vertex 0) ∈ ρ'.1.image at hm'
    have key : ∀ (ρ : StableTrajectories J f 0 Λ p q), ρ.1.k = 1 →
        (z0, AN.FloerSimplex.vertex 0) ∈ ρ.1.image → ∀ i : Fin ρ.1.k,
        ∃ a, ∀ s, ρ.1.u i s = dflow F (s - a) z0 := by
      intro ρ hk hm i
      rw [Topo.image_eq] at hm
      rcases hm with hm | ⟨j, hj⟩
      · obtain ⟨i', t, ht⟩ := mem_iUnion.1 hm
        have ei : i' = i := Fin.ext (by
          have := i'.isLt
          have := i.isLt
          omega)
        refine ⟨t, fun s => ?_⟩
        rw [← ei, descent_shift F hdesc huniq (ρ.1.u i') (ρ.1.flow i') s t]
        congr 1
        exact congrArg Prod.fst ht
      · have e : ρ.1.crit j = z0 := congrArg Prod.fst hj
        exact absurd (e ▸ ρ.1.critLocus j) hz0
    refine Quotient.sound (show TrajectoryIso ρ.1 ρ'.1 from ?_)
    refine ⟨hk.trans hk'.symm, fun i => ?_⟩
    obtain ⟨a, ha⟩ := key ρ hk hm i
    obtain ⟨a', ha'⟩ := key ρ' hk' hm' (Fin.cast (hk.trans hk'.symm) i)
    refine ⟨a' - a, fun t => ⟨Subsingleton.elim _ _, ?_⟩⟩
    rw [ha, ha']
    congr 1
    ring
  have hex1 : ∀ T, T0 ≤ T → ∃ y : MorseSpace J f 0 Λ p q, y.pieces = 1 ∧
      (w T, AN.FloerSimplex.vertex 0) ∈ y.image ∧
      (∀ w', (w', AN.FloerSimplex.vertex 0) ∈ y.image → w' ∉ criticalLocus E f →
        ∃ s, w' = dflow F s (w T)) := by
    intro T hT
    obtain ⟨σ', h1, _, h3, h4⟩ := hmk (w T) (hwb T hT) (hwt T hT)
    exact ⟨Quotient.mk _ σ', h1, h3, h4⟩
  choose yT hyT using hex1
  -- continuity and convergence of the family
  have hwc : ContinuousOn w (Ici T0) := by
    refine φ.continuousOn.comp hzc fun T hT => ?_
    exact hzsrc T hT 0 (left_mem_Icc.2 (hT00 T hT))
  have hzlim0 : Tendsto (fun T => z T 0) atTop (𝓝 (α 0)) ∧
      Tendsto (fun T => z T T) atTop (𝓝 (β 0)) := by
    constructor
    · refine Metric.tendsto_atTop.2 fun e he => ?_
      obtain ⟨T1, hT1⟩ := hzlim (e / 2) (half_pos he)
      refine ⟨max T1 0, fun T hT => ?_⟩
      have h := (hT1 T ((le_max_left _ _).trans hT) 0 ⟨le_rfl, by
        linarith only [(le_max_right T1 0).trans hT]⟩).1
      rw [dist_eq_norm]
      exact h.trans_lt (half_lt_self he)
    · refine Metric.tendsto_atTop.2 fun e he => ?_
      obtain ⟨T1, hT1⟩ := hzlim (e / 2) (half_pos he)
      refine ⟨max T1 0, fun T hT => ?_⟩
      have h := (hT1 T ((le_max_left _ _).trans hT) 0 ⟨le_rfl, by
        linarith only [(le_max_right T1 0).trans hT]⟩).2
      rw [sub_zero, neg_zero] at h
      rw [dist_eq_norm]
      exact h.trans_lt (half_lt_self he)
  have hα0src : α 0 ∈ φ.source := by
    rw [hα0]
    exact hball _ ((hΦan t1 ht1).trans_lt hdδ)
  have hβ0src : β 0 ∈ φ.source := by
    rw [hβ0]
    exact hball _ ((hΦbn t2 ht2).trans_lt hdδ)
  have hφα0 : φ (α 0) = u0 (t1 + s1) := by
    rw [hα0, hΦa t1 ht1]
    exact φ.right_inv (hs1 _ (by linarith only [ht1])).1
  have hφβ0 : φ (β 0) = u1 (s2 - t2) := by
    rw [hβ0, hΦb t2 ht2]
    exact φ.right_inv (hs2 _ (by linarith only [ht2])).1
  have hwlim : Tendsto w atTop (𝓝 (u0 (t1 + s1))) := by
    rw [← hφα0]
    exact (φ.continuousAt hα0src).tendsto.comp hzlim0.1
  have hwlim' : Tendsto (fun T => F.act (-T) (w T)) atTop (𝓝 (u1 (s2 - t2))) := by
    rw [← hφβ0]
    refine ((φ.continuousAt hβ0src).tendsto.comp hzlim0.2).congr' ?_
    filter_upwards [eventually_ge_atTop T0] with T hT
    exact hP1 T hT T (right_mem_Icc.2 (hT00 T hT))
  have hstay : ∀ B ∈ 𝓝 r, ∃ S : ℝ, ∀ᶠ T in atTop, ∀ t ∈ Icc S (T - S),
      F.act (-t) (w T) ∈ B := by
    intro B hB
    have h1 : φ ⁻¹' B ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) := by
      refine (φ.continuousAt hr0src).preimage_mem_nhds ?_
      rwa [hφ0]
    obtain ⟨ρ, hρ, hρB⟩ := Metric.mem_nhds_iff.1 h1
    obtain ⟨S1, hS1⟩ := eventually_atTop.1 (hαt.eventually (ball_mem_nhds 0 (half_pos hρ)))
    obtain ⟨S2, hS2⟩ := eventually_atBot.1 (hβt.eventually (ball_mem_nhds 0 (half_pos hρ)))
    obtain ⟨T1, hT1⟩ := hzlim (ρ / 4) (by positivity)
    set S := max (max S1 (-S2)) 0 with hSdef
    have hS0 : 0 ≤ S := le_max_right _ _
    have hSS1 : S1 ≤ S := (le_max_left _ _).trans (le_max_left _ _)
    have hSS2 : -S2 ≤ S := (le_max_right _ _).trans (le_max_left _ _)
    refine ⟨S, ?_⟩
    filter_upwards [eventually_ge_atTop T1, eventually_ge_atTop T0] with T hT hT' t ht
    have htT : t ∈ Icc (0 : ℝ) T := ⟨hS0.trans ht.1, ht.2.trans (sub_le_self _ hS0)⟩
    rw [← hP1 T hT' t htT]
    have key : ‖z T t‖ < ρ := by
      by_cases hh : t ≤ T / 2
      · have h2 := (hT1 T hT t ⟨htT.1, hh⟩).1
        have h3 : ‖α t‖ < ρ / 2 := mem_ball_zero_iff.1 (hS1 t (hSS1.trans ht.1))
        have h4 := norm_sub_norm_le (z T t) (α t)
        linarith only [h2, h3, h4, hρ]
      · have h5 : T - t ∈ Icc (0 : ℝ) (T / 2) :=
          ⟨by linarith only [htT.2], by linarith only [not_le.1 hh]⟩
        have h2 := (hT1 T hT (T - t) h5).2
        rw [sub_sub_cancel] at h2
        have h3 : ‖β (-(T - t))‖ < ρ / 2 :=
          mem_ball_zero_iff.1 (hS2 (-(T - t)) (by linarith only [ht.2, hSS2]))
        have h4 := norm_sub_norm_le (z T t) (β (-(T - t)))
        linarith only [h2, h3, h4, hρ]
    exact hρB (mem_ball_zero_iff.2 key)
  set Y : ℝ → MorseSpace J f 0 Λ p q := fun T =>
    if h : T0 ≤ T then yT T h else Quotient.mk _ σx with hYdef
  have hY : ∀ T (h : T0 ≤ T), Y T = yT T h := fun T h => dif_pos h
  have hYlim : Tendsto Y atTop (𝓝 (Quotient.mk _ σx)) := by
    refine hconv (t1 + s1) (s2 - t2) ℝ atTop (fun T => T) w Y ?_ hwlim hwlim' tendsto_id hstay
    filter_upwards [eventually_ge_atTop T0] with T hT
    rw [hY T hT]
    exact ⟨(hyT T hT).1, (hyT T hT).2.1⟩
  have hYc : ContinuousOn Y (Ici T0) := by
    have h := (ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo.proved E X M J f hf).2 Λ p q
      (Ici T0) (fun T => w T.1) (continuousOn_iff_continuous_restrict.1 hwc)
      (fun T => hwnc T.1 T.2) (fun T => yT T.1 T.2) (fun T => ⟨(hyT T.1 T.2).1, (hyT T.1 T.2).2.1⟩)
    rw [continuousOn_iff_continuous_restrict]
    have e : (Ici T0).restrict Y = fun T : Ici T0 => yT T.1 T.2 := funext fun T => hY T.1 T.2
    rw [e]
    exact h
  -- an orbit meets each of the two graphs only once
  set S1 : Local.Sys (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin m)) :=
    ⟨A1, A2, g, G1, G2⟩ with hS1def
  have hS1 : S1.Hyp μ :=
    { pos := hμ
      hA1 := hA1
      hA2 := hA2
      hg := hgn
      hg0 := hg0
      hG1 := fun x y => by
        have h1 := hG1.dist_le_mul x y
        rwa [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul] at h1
      hG2 := fun x y => by
        have h1 := hG2.dist_le_mul x y
        rwa [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul] at h1 }
  have hstat : ∀ z0, V z0 = 0 → ∀ t, Φ t z0 = z0 := by
    intro z0 h
    have hpos : ∀ t, 0 ≤ t → Φ t z0 = z0 := by
      intro t ht
      have h1 := Flow.sol_dist (V := V) hK.le hVK (x := fun u => Φ u z0) (y := fun _ => z0)
        (T := t) (fun u _ => (hΦ z0 u).hasDerivWithinAt)
        (fun u _ => by rw [h]; exact (hasDerivAt_const u z0).hasDerivWithinAt) t
        (right_mem_Icc.2 ht)
      simp only [hΦ0, sub_self, norm_zero, zero_mul] at h1
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
    intro t
    rcases le_total 0 t with ht | ht
    · exact hpos t ht
    · have h1 := hΦadd t (-t) z0
      rw [add_neg_cancel, hΦ0, hpos (-t) (neg_nonneg.2 ht)] at h1
      exact h1.symm
  have hu0nc : ∀ s, u0 s ∉ criticalLocus E f := fun s => hncr _ _ _ hpr (hu0b s) (hu0t s)
  have hu1nc : ∀ s, u1 s ∉ criticalLocus E f := fun s => hncr _ _ _ hrq (hu1b s) (hu1t s)
  have hVα : V (α 0) ≠ 0 := by
    intro h
    have h1 := hstat (α 0) h
    have h2 : Tendsto (fun t => Φ t (α 0)) atTop (𝓝 0) := by
      have h3 := hlimα.comp (tendsto_atTop_add_const_right atTop t1 tendsto_id)
      refine h3.congr fun t => ?_
      show Φ (t + t1) (σ 0) = Φ t (α 0)
      rw [hσ0, hα0, hΦadd]
    rw [show (fun t => Φ t (α 0)) = fun _ => α 0 from funext h1] at h2
    have e : α 0 = 0 := tendsto_nhds_unique tendsto_const_nhds h2
    have e2 : u0 (t1 + s1) = r := by rw [← hφα0, e, hφ0]
    exact hu0nc (t1 + s1) (e2 ▸ hr)
  have hVβ : V (β 0) ≠ 0 := by
    intro h
    have h1 := hstat (β 0) h
    have h2 : Tendsto (fun t => Φ (-t) (β 0)) atTop (𝓝 0) := by
      have h3 := hlimβ.comp (tendsto_atTop_add_const_right atTop t2 tendsto_id)
      refine h3.congr fun t => ?_
      show Φ (-(t + t2)) b0 = Φ (-t) (β 0)
      rw [hβ0, ← hΦadd, neg_add]
    rw [show (fun t => Φ (-t) (β 0)) = fun _ => β 0 from funext fun t => h1 (-t)] at h2
    have e : β 0 = 0 := tendsto_nhds_unique tendsto_const_nhds h2
    have e2 : u1 (s2 - t2) = r := by rw [← hφβ0, e, hφ0]
    exact hu1nc (s2 - t2) (e2 ▸ hr)
  obtain ⟨c1, e1, R1, hc1, he1, hcross1⟩ :=
    Flow.cross_once S1 hS1 hK hVK hd (α 0) hVα
  have hVswap : ∀ y, S1.swap.V y = -(V y.swap).swap := fun y => Local.Sys.swap_V y
  have hVKs : ∀ y y', ‖S1.swap.V y - S1.swap.V y'‖ ≤ K * ‖y - y'‖ := by
    intro y y'
    have e : S1.swap.V y - S1.swap.V y' = (V y'.swap - V y.swap).swap := by
      rw [hVswap, hVswap, neg_sub_neg]
      rfl
    have e2 : y'.swap - y.swap = (y' - y).swap := rfl
    rw [e, Local.norm_swap]
    refine (hVK _ _).trans (le_of_eq ?_)
    rw [e2, Local.norm_swap, norm_sub_rev]
  have hVβs : S1.swap.V (β 0).swap ≠ 0 := by
    intro h
    rw [hVswap, Prod.swap_swap, neg_eq_zero] at h
    exact hVβ (by
      have h' := congrArg Prod.swap h
      rwa [Prod.swap_swap, Prod.swap_zero] at h')
  obtain ⟨c2, e2, R2, hc2, he2, hcross2⟩ :=
    Flow.cross_once S1.swap hS1.swap hK hVKs hd (β 0).swap hVβs
  -- a small flow time between nearby points
  have hflowtime : ∀ (w0 : X), w0 ∉ criticalLocus E f → ∀ c : ℝ, 0 < c → ∃ N ∈ 𝓝 w0,
      ∀ (z0 : X) (s : ℝ), z0 ∈ N → dflow F s z0 ∈ N → |s| ≤ c := by
    intro w0 hw0 c hc
    have hanti := Neigh.strictAnti_orbit F hdesc hcrit hfix hfs hw0
    have h1 := hanti (show -c < 0 by linarith only [hc])
    have h2 := hanti hc
    simp only [dflow_zero] at h1 h2
    set D := min (f (dflow F (-c) w0) - f w0) (f w0 - f (dflow F c w0)) with hDdef
    have hD : 0 < D := lt_min (sub_pos.2 h1) (sub_pos.2 h2)
    have hcont : ∀ s : ℝ, Continuous fun z0 : X => f (dflow F s z0) := fun s =>
      hfs.continuous.comp ((continuous_dflow F).comp (continuous_const.prod_mk continuous_id))
    refine ⟨{z0 | |f z0 - f w0| < D / 3} ∩ {z0 | |f (dflow F c z0) - f (dflow F c w0)| < D / 3} ∩
      {z0 | |f (dflow F (-c) z0) - f (dflow F (-c) w0)| < D / 3}, ?_, ?_⟩
    · have hopen : ∀ (h : X → ℝ), Continuous h → {z0 | |h z0 - h w0| < D / 3} ∈ 𝓝 w0 := by
        intro h hh
        refine (isOpen_lt ((hh.sub continuous_const).abs) continuous_const).mem_nhds ?_
        show |h w0 - h w0| < D / 3
        rw [sub_self, abs_zero]
        positivity
      exact inter_mem (inter_mem (hopen f hfs.continuous) (hopen _ (hcont c)))
        (hopen _ (hcont (-c)))
    · rintro z0 s ⟨⟨hz1, hz2⟩, hz3⟩ ⟨⟨hs1', _⟩, _⟩
      change |f z0 - f w0| < D / 3 at hz1
      change |f (dflow F c z0) - f (dflow F c w0)| < D / 3 at hz2
      change |f (dflow F (-c) z0) - f (dflow F (-c) w0)| < D / 3 at hz3
      change |f (dflow F s z0) - f w0| < D / 3 at hs1'
      have hznc : z0 ∉ criticalLocus E f := by
        intro h
        have e1 : dflow F c z0 = z0 := hfixd z0 h c
        have hz2' : |f z0 - f (dflow F c w0)| < D / 3 := by rwa [e1] at hz2
        have h3 := abs_lt.1 hz1
        have h4 := abs_lt.1 hz2'
        have h5 : D ≤ f w0 - f (dflow F c w0) := min_le_right _ _
        linarith only [h3.1, h3.2, h4.1, h4.2, h5, hD]
      have hz := (Neigh.strictAnti_orbit F hdesc hcrit hfix hfs hznc).antitone
      have hs1'' := abs_lt.1 hs1'
      have hz1' := abs_lt.1 hz1
      rw [abs_le]
      constructor
      · by_contra hlt
        have h3 : f (dflow F (-c) z0) ≤ f (dflow F s z0) := hz (le_of_lt (not_le.1 hlt))
        have h4 := abs_lt.1 hz3
        have h5 : D ≤ f (dflow F (-c) w0) - f w0 := min_le_left _ _
        linarith only [h3, h4.1, hs1''.2, h5, hD]
      · by_contra hlt
        have h3 : f (dflow F s z0) ≤ f (dflow F c z0) := hz (le_of_lt (not_le.1 hlt))
        have h4 := abs_lt.1 hz2
        have h5 : D ≤ f w0 - f (dflow F c w0) := min_le_right _ _
        linarith only [h3, h4.2, hs1''.1, h5, hD]
  obtain ⟨N0, hN0, hN0s⟩ := hflowtime (u0 (t1 + s1)) (hu0nc _) c1 hc1
  obtain ⟨N1, hN1, hN1s⟩ := hflowtime (u1 (s2 - t2)) (hu1nc _) c2 hc2
  have hbig : ∀ᶠ T in atTop, T0 ≤ T ∧ R1 ≤ T ∧ R2 ≤ T ∧ c1 ≤ T ∧ c2 ≤ T ∧
      ‖z T 0 - α 0‖ ≤ e1 ∧ ‖z T T - β 0‖ ≤ e2 ∧ w T ∈ N0 ∧ F.act (-T) (w T) ∈ N1 := by
    have h1 : ∀ᶠ T in atTop, ‖z T 0 - α 0‖ ≤ e1 := by
      filter_upwards [hzlim0.1.eventually (closedBall_mem_nhds _ he1)] with T hT
      have h := mem_closedBall.1 hT
      rwa [dist_eq_norm] at h
    have h2 : ∀ᶠ T in atTop, ‖z T T - β 0‖ ≤ e2 := by
      filter_upwards [hzlim0.2.eventually (closedBall_mem_nhds _ he2)] with T hT
      have h := mem_closedBall.1 hT
      rwa [dist_eq_norm] at h
    filter_upwards [eventually_ge_atTop T0, eventually_ge_atTop R1, eventually_ge_atTop R2,
      eventually_ge_atTop c1, eventually_ge_atTop c2, h1, h2, hwlim.eventually hN0,
      hwlim'.eventually hN1] with T a1 a2 a3 a4 a5 a6 a7 a8 a9
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  obtain ⟨Ts, hTs⟩ := eventually_atTop.1 hbig
  have hTs0 : T0 ≤ Ts := (hTs Ts le_rfl).1
  -- the gluing time is determined by the class
  have hinjT : ∀ T T', Ts ≤ T → Ts ≤ T' → T ≤ T' → Y T = Y T' → T = T' := by
    intro T T' hT hT' hle he
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hTs T hT
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hTs T' hT'
    rw [hY T a1, hY T' b1] at he
    obtain ⟨s, hs⟩ := (hyT T a1).2.2 (w T') (he ▸ (hyT T' b1).2.1) (hwnc T' b1)
    have hsc : |s| ≤ c1 := hN0s (w T) s a8 (hs ▸ b8)
    have hw : w T' = w T := by
      have key : ∀ (A B : ℝ), T0 ≤ A → R1 ≤ A → c1 ≤ A → ‖z A 0 - α 0‖ ≤ e1 → T0 ≤ B →
          ∀ s : ℝ, 0 ≤ s → s ≤ c1 → w B = dflow F s (w A) → w B = w A := by
        intro A B h1 h2 h3 h4 h5 s hs0 hsc' hwB
        have hsA : s ∈ Icc (0 : ℝ) A := ⟨hs0, hsc'.trans h3⟩
        have h0B : (0 : ℝ) ∈ Icc 0 B := left_mem_Icc.2 (hT00 B h5)
        have h6 : z A s = z B 0 := by
          refine φ.injOn (hzsrc A h1 s hsA) (hzsrc B h5 0 h0B) ?_
          rw [hP1 A h1 s hsA]
          exact hwB.symm
        have h7 : (z A s).2 = S1.G1 (z A s).1 := by
          rw [h6]
          exact (hz B h5).2.1
        have h8 := hcross1 (z A) A s h2 hs0 hsc' (hzsol A h1) (hzn A h1) (hz A h1).2.1 h7 h4
        rw [hwB, h8, dflow_zero]
      rcases le_total 0 s with h | h
      · exact key T T' a1 a2 a4 a6 b1 s h ((le_abs_self s).trans hsc) hs
      · refine (key T' T b1 b2 b4 b6 a1 (-s) (neg_nonneg.2 h)
          ((neg_le_abs s).trans hsc) ?_).symm
        rw [hs, ← dflow_add, neg_add_cancel, dflow_zero]
    have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 (hT00 T a1)
    have h0T' : (0 : ℝ) ∈ Icc 0 T' := left_mem_Icc.2 (hT00 T' b1)
    have hz0 : z T' 0 = z T 0 :=
      φ.injOn (hzsrc T' b1 0 h0T') (hzsrc T a1 0 h0T) hw
    have hTT : T ∈ Icc (0 : ℝ) T := right_mem_Icc.2 (hT00 T a1)
    have hTT' : T ∈ Icc (0 : ℝ) T' := ⟨hT00 T a1, hle⟩
    have hT'T' : T' ∈ Icc (0 : ℝ) T' := right_mem_Icc.2 (hT00 T' b1)
    have hzT : z T' T = z T T := by
      have h := Flow.sol_dist (V := V) hK.le hVK (x := z T') (y := z T) (T := T)
        (fun t ht => (hzsol T' b1 t ⟨ht.1, ht.2.trans hle⟩).mono (Icc_subset_Icc_right hle))
        (hzsol T a1) T hTT
      rw [hz0, sub_self, norm_zero, zero_mul] at h
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
    have hh : |T' - T| ≤ c2 := by
      refine hN1s (F.act (-T) (w T)) (T' - T) a9 ?_
      have e : dflow F (T' - T) (F.act (-T) (w T)) = F.act (-T') (w T') := by
        show dflow F (T' - T) (dflow F T (w T)) = dflow F T' (w T')
        rw [← dflow_add, sub_add_cancel, hw]
      rw [e]
      exact b9
    have hh0 : 0 ≤ T' - T := sub_nonneg.2 hle
    have hhc : T' - T ≤ c2 := (le_abs_self _).trans hh
    have hrev : S1.swap.Sol (fun t => (z T' (T' - t)).swap) (Icc 0 T') :=
      Local.Sys.reverse (S := S1) (S' := S1.swap) Local.Sys.swap_V (hzsol T' b1) T'
        fun t ht => ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
    have h9 := hcross2 (fun t => (z T' (T' - t)).swap) T' (T' - T) b3 hh0 hhc hrev
      (fun t ht => by
        rw [Local.norm_swap]
        exact hzn T' b1 _ ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩)
      (by
        show (z T' (T' - 0)).1 = G2 (z T' (T' - 0)).2
        rw [sub_zero]
        exact (hz T' b1).2.2.1)
      (by
        show (z T' (T' - (T' - T))).1 = G2 (z T' (T' - (T' - T))).2
        rw [sub_sub_cancel, hzT]
        exact (hz T a1).2.2.1)
      (by
        show ‖(z T' (T' - 0)).swap - (β 0).swap‖ ≤ e2
        rw [sub_zero]
        have e : (z T' T').swap - (β 0).swap = (z T' T' - β 0).swap := rfl
        rw [e, Local.norm_swap]
        exact b7)
    linarith only [h9]
  -- the arc
  set H : ℝ → MorseSpace J f 0 Λ p q := fun u =>
    if 0 < u then Y (Ts - Real.log u) else Quotient.mk _ σx with hHdef
  have hH0 : H 0 = Quotient.mk _ σx := if_neg (lt_irrefl 0)
  have hHp : ∀ u, 0 < u → H u = Y (Ts - Real.log u) := fun u hu => if_pos hu
  have hTu : ∀ u ∈ Ioc (0 : ℝ) 1, Ts ≤ Ts - Real.log u := fun u hu => by
    have := Real.log_nonpos hu.1.le hu.2
    linarith only [this]
  have hHne : ∀ u ∈ Ioc (0 : ℝ) 1, (H u).pieces = 1 := by
    intro u hu
    have h1 : T0 ≤ Ts - Real.log u := hTs0.trans (hTu u hu)
    rw [hHp u hu.1, hY _ h1]
    exact (hyT _ h1).1
  have hHc : ContinuousOn H (Icc 0 1) := by
    intro u hu
    rcases hu.1.eq_or_lt with h | h
    · subst h
      have h1 : Tendsto (fun u => Ts - Real.log u) (𝓝[>] (0 : ℝ)) atTop := by
        have h2 := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsWithin_zero.mono_left
          (nhdsWithin_mono 0 fun x (hx : (0 : ℝ) < x) => ne_of_gt hx))
        exact (tendsto_atTop_add_const_left (𝓝[>] (0 : ℝ)) Ts h2).congr fun u =>
          (sub_eq_add_neg _ _).symm
      have h3 : Tendsto H (𝓝[>] (0 : ℝ)) (𝓝 (Quotient.mk _ σx)) := by
        refine (hYlim.comp h1).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact (hHp u hu).symm
      rw [← hH0] at h3
      have h4 : ContinuousWithinAt H (Ici 0) 0 := by
        rw [← Ioi_insert, continuousWithinAt_insert_self]
        exact h3
      exact h4.mono Icc_subset_Ici_self
    · have h1 : ContinuousAt (fun u => Ts - Real.log u) u :=
        continuousAt_const.sub (Real.continuousAt_log h.ne')
      have h2 : ContinuousOn H (Ioc 0 1) := by
        have h3 : ContinuousOn (fun u => Y (Ts - Real.log u)) (Ioc 0 1) := by
          refine hYc.comp (continuousOn_const.sub (Real.continuousOn_log.mono fun u hu => ?_))
            fun u hu => hTs0.trans (hTu u hu)
          exact hu.1.ne'
        exact h3.congr fun u hu => hHp u hu.1
      refine (h2 u ⟨h, hu.2⟩).mono_of_mem_nhdsWithin ?_
      exact mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds h))
        fun v hv => ⟨hv.2, hv.1.2⟩
  have hHi : InjOn H (Icc 0 1) := by
    have hzero : ∀ v ∈ Icc (0 : ℝ) 1, H v = Quotient.mk _ σx → v = 0 := by
      intro v hv h
      rcases hv.1.eq_or_lt with h0 | h0
      · exact h0.symm
      have h1 := hHne v ⟨h0, hv.2⟩
      rw [h] at h1
      change σx.1.k = 1 at h1
      change σx.1.k = 2 at hx2
      omega
    intro u hu v hv he
    rcases hu.1.eq_or_lt with h | h
    · subst h
      rw [hH0] at he
      exact (hzero v hv he.symm).symm
    rcases hv.1.eq_or_lt with h' | h'
    · subst h'
      rw [hH0] at he
      exact hzero u hu he
    have hTu' := hTu u ⟨h, hu.2⟩
    have hTv' := hTu v ⟨h', hv.2⟩
    rw [hHp u h, hHp v h'] at he
    have key : Ts - Real.log u = Ts - Real.log v := by
      rcases le_total (Ts - Real.log u) (Ts - Real.log v) with hl | hl
      · exact hinjT _ _ hTu' hTv' hl he
      · exact (hinjT _ _ hTv' hTu' hl he.symm).symm
    exact Real.log_injOn_pos h h' (by linarith only [key])
  -- the arc covers a neighbourhood
  have hBr : φ '' ball 0 d ∈ 𝓝 r := by
    refine (φ.isOpen_image_of_subset_source isOpen_ball (fun y hy => ?_)).mem_nhds ?_
    · exact hball y ((mem_ball_zero_iff.1 hy).trans hdδ)
    · exact ⟨0, mem_ball_self hd, hφ0⟩
  obtain ⟨S, hS, hnb⟩ := hnear s1 s2 _ hBr
  set L : ℝ := S + t1 + t2 + 2 with hLdef
  have hL0 : 0 ≤ L := by rw [hLdef]; linarith only [hS, ht1, ht2]
  set C2 : ℝ := Real.exp (K * L) with hC2
  have hC2pos : 0 < C2 := Real.exp_pos _
  obtain ⟨κ3, hκ3, hκ3S⟩ := hsmall k σ U hUo h0U hσ (d / C2) (by positivity)
  obtain ⟨κ4, hκ4, hκ4S⟩ := hsmall m τ W hWo h0W hτ (d / C2) (by positivity)
  set κc : ℝ := min (min (min κ1' κ2') (min κ3 κ4)) (1 / 2) with hκcdef
  have hκc : 0 < κc :=
    lt_min (lt_min (lt_min hκ1' hκ2') (lt_min hκ3 hκ4)) (by norm_num)
  have hκc1 : κc ≤ κ1' := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκc2 : κc ≤ κ2' := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hκc3 : κc ≤ κ3 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκc4 : κc ≤ κ4 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hκch : κc ≤ 1 / 2 := min_le_right _ _
  obtain ⟨Wp, hWp, hcp⟩ := hcomp κc hκc
  obtain ⟨Wq, hWq, hcq⟩ := hcomp' κc hκc
  rw [hφa0] at hWp
  rw [hφb0] at hWq
  obtain ⟨O, hO, hOy⟩ := hnb Wp hWp Wq hWq (Ts + t1 + t2 + 2)
  have hcover : interior O ⊆ H '' Ico 0 1 := by
    intro y hy
    rcases hOy y (interior_subset hy) with h | ⟨hy1, z0, hz1, hzy, hzp, hzq, T, hT, hz2, horbit⟩
    · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, hH0.trans h.symm⟩
    have hz2u : F.act (-T) z0 ∈ unstable F q.1 := Neigh.unstable_flow F hzq T
    obtain ⟨sa, hsa, a, haU, ha, hza⟩ := hcp z0 hz1 hzp
    obtain ⟨sb, hsb, b, hbW, hb, hzb⟩ := hcq _ hz2 hz2u
    have hsa' := abs_le.1 (hsa.trans hκch)
    have hsb' := abs_le.1 (hsb.trans hκch)
    have hsC : ∀ s ∈ Icc (0 : ℝ) L, Real.exp (K * s) ≤ C2 := fun s hs =>
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hK.le)
    have hmul2 : ∀ c : ℝ, c ≤ d / C2 → c * C2 ≤ d := fun c hc =>
      (mul_le_mul_of_nonneg_right hc hC2pos.le).trans_eq (div_mul_cancel₀ d hC2pos.ne')
    have hA : ∀ s ∈ Icc (0 : ℝ) L, ‖Φ s (σ a)‖ ≤ 2 * d := by
      intro s hs
      have h1 := Flow.sol_dist (V := V) hK.le hVK (x := fun s => Φ s (σ a))
        (y := fun s => Φ s a0) (T := L) (hΦsol _ _) (hΦsol _ _) s hs
      have h2 := (hκ3S a (ha.trans hκc3)).2
      rw [hσ0] at h2
      have h3 : ‖Φ s (σ a) - Φ s a0‖ ≤ d := by
        refine h1.trans ?_
        show ‖Φ 0 (σ a) - Φ 0 a0‖ * Real.exp (K * s) ≤ d
        rw [hΦ0, hΦ0]
        exact (mul_le_mul_of_nonneg_left (hsC s hs) (norm_nonneg _)).trans (hmul2 _ h2)
      have h4 := norm_sub_norm_le (Φ s (σ a)) (Φ s a0)
      linarith only [h3, h4, hΦan s hs.1]
    have hB : ∀ s ∈ Icc (0 : ℝ) L, ‖Φ (-s) (τ b)‖ ≤ 2 * d := by
      intro s hs
      have h1 := Flow.sol_dist (V := fun y => ((-A2) y.1, (-A1) y.2) + g' y) hK.le hVK'
        (x := fun s => Ψ s (τ' b)) (y := fun s => Ψ s (τ' 0)) (T := L)
        (fun t _ => (hΨ _ t).hasDerivWithinAt) (fun t _ => (hΨ _ t).hasDerivWithinAt) s hs
      have h2 := (hκ4S b (hb.trans hκc4)).2
      rw [hτ0] at h2
      have h3 : ‖Ψ s (τ' b) - Ψ s (τ' 0)‖ ≤ d := by
        refine h1.trans ?_
        show ‖Ψ 0 (τ' b) - Ψ 0 (τ' 0)‖ * Real.exp (K * s) ≤ d
        rw [hΨ0, hΨ0]
        have e : τ' b - τ' 0 = (τ b - b0).swap := by
          rw [hτ'0]
          rfl
        rw [e, Local.norm_swap]
        exact (mul_le_mul_of_nonneg_left (hsC s hs) (norm_nonneg _)).trans (hmul2 _ h2)
      have h4 := norm_sub_norm_le (Ψ s (τ' b)) (Ψ s (τ' 0))
      have h5 : ‖Ψ s (τ' b)‖ = ‖Φ (-s) (τ b)‖ := by rw [hΨτ, Local.norm_swap]
      have h6 : ‖Ψ s (τ' 0)‖ ≤ d := by
        rw [hΨτ, Local.norm_swap, hτ0]
        exact hΦbn s hs.1
      rw [← h5]
      linarith only [h3, h4, h6]
    have hAp := hpush (σ a) L (fun s hs => (hA s hs).trans_lt h2d)
    have hBp := hpush2 b L (fun s hs => (hB s hs).trans_lt h2d)
    have ht1L : t1 ∈ Icc (0 : ℝ) L := ⟨ht1, by rw [hLdef]; linarith only [hS, ht2]⟩
    have ht2L : t2 ∈ Icc (0 : ℝ) L := ⟨ht2, by rw [hLdef]; linarith only [hS, ht1]⟩
    have hφσ : φ (σ a) = F.act (-sa) z0 := by
      rw [hza, ← F.compose, neg_add_cancel, F.initial]
    have hφτ : φ (τ b) = F.act (-sb + -T) z0 := by
      rw [F.compose, hzb, ← F.compose (-sb), neg_add_cancel, F.initial]
    set w1 : X := φ (Φ t1 (σ a)) with hw1def
    set w2 : X := φ (Φ (-t2) (τ b)) with hw2def
    have hw1 : w1 = F.act (-(t1 + sa)) z0 := by
      rw [hw1def, hAp t1 ht1L, hφσ, ← F.compose]
      congr 1
      ring
    have hw2 : w2 = F.act (t2 - sb - T) z0 := by
      rw [hw2def, hBp t2 ht2L, hφτ, ← F.compose]
      congr 1
      ring
    set T' : ℝ := T + sb - t2 - t1 - sa with hT'def
    have hT'big : Ts < T' := by rw [hT'def]; linarith only [hsb'.1, hsa'.2, hT]
    have hT'0 : T0 ≤ T' := hTs0.trans hT'big.le
    have hw12 : F.act (-T') w1 = w2 := by
      rw [hw1, hw2, ← F.compose]
      congr 1
      rw [hT'def]
      ring
    have horbit' : ∀ t ∈ Icc (0 : ℝ) T', ∃ q0, ‖q0‖ ≤ 2 * d ∧ φ q0 = F.act (-t) w1 := by
      intro t ht
      have hτt : F.act (-t) w1 = F.act (-(t + t1 + sa)) z0 := by
        rw [hw1, ← F.compose]
        congr 1
        ring
      by_cases h1 : t + t1 + sa < S
      · have hs : t + t1 ∈ Icc (0 : ℝ) L :=
          ⟨by linarith only [ht.1, ht1], by rw [hLdef]; linarith only [h1, hsa'.1, ht1, ht2]⟩
        refine ⟨Φ (t + t1) (σ a), hA _ hs, ?_⟩
        rw [hAp _ hs, hφσ, hτt, ← F.compose]
        congr 1
        ring
      by_cases h2 : T - S < t + t1 + sa
      · have hs : T' - t + t2 ∈ Icc (0 : ℝ) L :=
          ⟨by linarith only [ht.2, ht2], by rw [hLdef, hT'def]; linarith only [h2, hsb'.2, ht1, ht2]⟩
        refine ⟨Φ (-(T' - t + t2)) (τ b), hB _ hs, ?_⟩
        rw [hBp _ hs, hφτ, hτt, ← F.compose]
        congr 1
        rw [hT'def]
        ring
      · obtain ⟨q0, hq0, hq0e⟩ := horbit (t + t1 + sa) ⟨not_lt.1 h1, not_lt.1 h2⟩
        refine ⟨q0, ?_, ?_⟩
        · exact (mem_ball_zero_iff.1 hq0).le.trans (by linarith only [hd])
        · rw [hτt]
          exact hq0e
    have htg : ∀ t ∈ Icc (0 : ℝ) T', F.act (-t) w1 ∈ φ.target ∧
        ‖φ.symm (F.act (-t) w1)‖ ≤ 2 * d := by
      intro t ht
      obtain ⟨q0, hq0, hq0e⟩ := horbit' t ht
      have hq0s : q0 ∈ φ.source := hball _ (hq0.trans_lt h2d)
      rw [← hq0e]
      exact ⟨φ.map_source hq0s, by rw [φ.left_inv hq0s]; exact hq0⟩
    have h0T' : (0 : ℝ) ∈ Icc 0 T' := left_mem_Icc.2 (hT00 T' hT'0)
    have hT'T' : T' ∈ Icc (0 : ℝ) T' := right_mem_Icc.2 (hT00 T' hT'0)
    have hsolz := hODE w1 T' fun t ht => (htg t ht).1
    have hz0' : φ.symm (F.act (-0) w1) = Φ t1 (σ a) := by
      rw [neg_zero, F.initial, hw1def]
      exact φ.left_inv (hball _ ((hA t1 ht1L).trans_lt h2d))
    have hzT' : φ.symm (F.act (-T') w1) = Φ (-t2) (τ b) := by
      rw [hw12, hw2def]
      exact φ.left_inv (hball _ ((hB t2 ht2L).trans_lt h2d))
    have huq := (hz T' hT'0).2.2.2.2 (fun t => φ.symm (F.act (-t) w1)) hsolz
      (by
        show (φ.symm (F.act (-0) w1)).2 = G1 (φ.symm (F.act (-0) w1)).1
        rw [hz0']
        exact (hland1 a (ha.trans hκc1)).2.2)
      (by
        show (φ.symm (F.act (-T') w1)).1 = G2 (φ.symm (F.act (-T') w1)).2
        rw [hzT']
        have h := (hland2 b (hb.trans hκc2)).2.2
        rw [hΨτ] at h
        exact h)
    have hww : w T' = w1 := by
      have h := huq h0T'
      simp only at h
      rw [hz0'] at h
      show φ (z T' 0) = w1
      rw [← h]
    have hz0nc : z0 ∉ criticalLocus E f :=
      hncr _ _ _ hpq ((hst _ _).2 hzp) ((hun _ _).2 hzq)
    have hyT' : Y T' = y := by
      rw [hY T' hT'0]
      have hzmem : (z0, AN.FloerSimplex.vertex 0) ∈ (yT T' hT'0).image := by
        obtain ⟨σ', h1, h2, h3, h4⟩ := hmk (w T') (hwb T' hT'0) (hwt T' hT'0)
        have e1 : (Quotient.mk (StableTrajectories.setoid J f 0 Λ p q) σ') = yT T' hT'0 :=
          hdet _ _ (w T') (hwnc T' hT'0) h1 (hyT T' hT'0).1 h3 (hyT T' hT'0).2.1
        rw [← e1]
        show (z0, AN.FloerSimplex.vertex 0) ∈ σ'.1.image
        rw [Topo.image_eq]
        refine Or.inl (mem_iUnion.2 ⟨⟨0, σ'.1.positive⟩, -(t1 + sa), ?_⟩)
        refine Prod.ext ?_ (Subsingleton.elim _ _)
        show σ'.1.u ⟨0, σ'.1.positive⟩ (-(t1 + sa)) = z0
        rw [h2, hww, hw1]
        show F.act (- -(t1 + sa)) (F.act (-(t1 + sa)) z0) = z0
        rw [neg_neg, ← F.compose, add_neg_cancel, F.initial]
      exact hdet _ _ z0 hz0nc (hyT T' hT'0).1 hy1 hzmem hzy
    refine ⟨Real.exp (Ts - T'), ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.2 (by linarith only [hT'big])⟩, ?_⟩
    rw [hHp _ (Real.exp_pos _), Real.log_exp, sub_sub_cancel]
    exact hyT'
  have hxO : H 0 ∈ interior O := by
    rw [hH0]
    exact mem_interior_iff_mem_nhds.2 hO
  obtain ⟨e, hes, he0, heu⟩ := chart_of_curve H hHc hHi (interior O) isOpen_interior hcover
  refine ⟨⟨e, univ⟩, ?_, fun y hy => ?_⟩
  · show Quotient.mk _ σx ∈ e.source
    rw [hes, ← hH0]
    exact hxO
  have hyO : y ∈ interior O := hes ▸ hy
  have hface : y.faceDepth = 0 := MorseSpace.faceDepth_eq_zero y (by omega : (0 : ℕ) ≤ 1)
  have hbd : CornersChart.depth ⟨e, univ⟩ y = CornersChart.breaks ⟨e, univ⟩ y := by
    unfold CornersChart.depth CornersChart.breaks
    simp
  rw [hbd, hface, add_zero]
  refine ⟨?_, rfl⟩
  by_cases h : y = H 0
  · have hb : CornersChart.breaks ⟨e, univ⟩ y = 1 := by
      unfold CornersChart.breaks
      have e1 : {i : Fin 1 | i ∈ (univ : Set (Fin 1)) ∧ e y i = 0} = univ := by
        refine eq_univ_of_forall fun i => ⟨mem_univ _, ?_⟩
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rw [h]
        exact he0
      show {i : Fin 1 | i ∈ (univ : Set (Fin 1)) ∧ e y i = 0}.ncard = 1
      rw [e1, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hb, h, hH0]
    exact hx2.symm
  · have hb : CornersChart.breaks ⟨e, univ⟩ y = 0 := by
      unfold CornersChart.breaks
      have e1 : {i : Fin 1 | i ∈ (univ : Set (Fin 1)) ∧ e y i = 0} = ∅ := by
        refine eq_empty_of_forall_not_mem fun i hi => ?_
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact h (heu y hyO hi.2)
      show {i : Fin 1 | i ∈ (univ : Set (Fin 1)) ∧ e y i = 0}.ncard = 0
      rw [e1, ncard_empty]
    obtain ⟨v, hv, hvy⟩ := hcover hyO
    rcases hv.1.eq_or_lt with h0 | h0
    · exact absurd (hvy.symm.trans (by rw [← h0])) h
    rw [hb, ← hvy, hHne v ⟨h0, hv.2.le⟩]

end ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue
