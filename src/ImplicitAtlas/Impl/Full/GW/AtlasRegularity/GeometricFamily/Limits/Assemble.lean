import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits.Necks

/-!
Moving a source field from a fibre to a nearby fibre, node by node, with a
uniform bound for the Sobolev norm (Pardon arXiv:1309.2370v6, B.7 and B.10.4).
The new field agrees with the old one on the fixed disks, at the marked points
and on the thick part of every collar.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits

open MeasureTheory Filter Metric Set
open scoped Manifold Topology ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW.AtlasFamily

/-! ### The norms only see the values on the pieces -/

section Congr

variable {κ : Type} [Fintype κ]

theorem chartWeakCovWord_congr_ae {U : Set PlaneCoord}
    {Γ : PlaneCoord → Fin 2 → Matrix κ κ ℝ} {f f' : PlaneCoord → κ → ℝ}
    (h : f =ᵐ[volume.restrict U] f') :
    ∀ (w : List (Fin 2)) (g : PlaneCoord → κ → ℝ),
      chartWeakCovWord U Γ w f g → chartWeakCovWord U Γ w f' g := by
  intro w
  induction w with
  | nil => exact fun g hg => h.symm.trans hg
  | cons d w ih =>
    intro g hg
    obtain ⟨h₁, hw, hd⟩ := hg
    exact ⟨h₁, ih _ hw, hd⟩

theorem hasCovJet_congr_ae {U : Set PlaneCoord} {Γ : PlaneCoord → Fin 2 → Matrix κ κ ℝ}
    {k : ℕ} {f f' : PlaneCoord → κ → ℝ} {G : List (Fin 2) → PlaneCoord → κ → ℝ}
    (h : f =ᵐ[volume.restrict U] f') (hG : HasCovJet U Γ k f G) : HasCovJet U Γ k f' G :=
  fun w hw => chartWeakCovWord_congr_ae h w _ (hG w hw)

theorem measurableSet_period (r : CylinderRegion) : MeasurableSet r.period := by
  have h0 : Measurable (fun x : PlaneCoord => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  have h1 : Measurable (fun x : PlaneCoord => x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
  have hA : MeasurableSet {x : PlaneCoord | 0 ≤ x 0} := measurableSet_le measurable_const h0
  have hB : MeasurableSet {x : PlaneCoord | x 0 < 1} := measurableSet_lt h0 measurable_const
  cases r with
  | positive a =>
    exact hA.inter (hB.inter (measurableSet_le measurable_const h1))
  | negative b =>
    exact hA.inter (hB.inter (measurableSet_le h1 measurable_const))
  | finite a b =>
    exact hA.inter (hB.inter ((measurableSet_le measurable_const h1).inter
      (measurableSet_le h1 measurable_const)))

theorem pieceJets_congr {c : κ → ℝ} {f f' : PlaneCoord → κ → ℝ}
    {G : List (Fin 2) → PlaneCoord → κ → ℝ} {y : PlaneCoord} (h : f y = f' y) (j : ℕ) :
    pieceJets c f G y j = pieceJets c f' G y j := by
  cases j with
  | zero => simp [pieceJets, h]
  | succ j => rfl

theorem hasWeightedNormSq_congr_jets {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {k : ℕ}
    {δ : ℝ} {dist : Ω → ℝ} {cSq v : ℝ} {jets jets' : Ω → ℕ → ℝ}
    (h : ∀ᵐ x ∂μ, ∀ j, jets x j = jets' x j)
    (hv : HasWeightedNormSq μ k δ dist cSq jets v) :
    HasWeightedNormSq μ k δ dist cSq jets' v := by
  have e : (fun x => (∑ j ∈ Finset.range (k + 1), (jets x j) ^ 2) *
        Real.exp (2 * δ * dist x)) =ᵐ[μ]
      fun x => (∑ j ∈ Finset.range (k + 1), (jets' x j) ^ 2) * Real.exp (2 * δ * dist x) := by
    filter_upwards [h] with x hx
    simp only [hx]
  obtain ⟨hfin, hval⟩ := hv
  refine ⟨Integrable.congr hfin e, hval.trans ?_⟩
  unfold weightedIntegral
  rw [integral_congr_ae e]

theorem compactSq_congr {k : ℕ} {f f' : PlaneCoord → κ → ℝ} {r : ℝ}
    (h : ∀ y ∈ disk 2, f y = f' y) (hf : CompactSq k f r) : CompactSq k f' r := by
  obtain ⟨hc, J, hJ, hn⟩ := hf
  refine ⟨hc.congr (fun y hy => (h y hy).symm), J, ?_, ?_⟩
  · refine hasCovJet_congr_ae ?_ hJ
    exact (ae_restrict_iff' (isOpen_ball.measurableSet)).2 (ae_of_all _ h)
  · refine hasWeightedNormSq_congr_jets ?_ hn
    refine (ae_restrict_iff' (isOpen_ball.measurableSet)).2 (ae_of_all _ fun y hy j => ?_)
    exact pieceJets_congr (h y (ball_subset_ball (by norm_num) hy)) j

theorem compactSq_nonneg {k : ℕ} {f : PlaneCoord → κ → ℝ} {r : ℝ}
    (hf : CompactSq k f r) : 0 ≤ r := by
  obtain ⟨-, J, -, -, hv⟩ := hf
  rw [hv, zero_add]
  unfold weightedIntegral
  exact integral_nonneg fun x =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le

theorem cylSq_congr {src : Bool} {k : ℕ} {δ : ℝ} {a : ℂ} {f f' : Bool → PlaneCoord → κ → ℝ}
    {v : κ → ℝ} {r : ℝ} (h : ∀ b y, valid a (y 1) → f b y = f' b y)
    (hf : CylSq src k δ a f v r) : CylSq src k δ a f' v r := by
  have key : ∀ (kind : PieceKind),
      (∀ y ∈ kind.region.strip, valid a (y 1)) → (∀ y ∈ kind.region.period, valid a (y 1)) →
      (∀ b c c', kind.IsConstant (f b) c → c' = c → kind.IsConstant (f' b) c') →
      ∀ (b : Bool) (c : κ → ℝ) (s : ℝ),
        (ContinuousOn (f b) {y | valid a (y 1)} ∧ IsPeriodicIn kind.region (f b) ∧
          (if src then kind.IsConstant (f b) c else c = 0) ∧
          HasPieceNormSq kind.region 0 k δ c (f b) s) →
        ContinuousOn (f' b) {y | valid a (y 1)} ∧ IsPeriodicIn kind.region (f' b) ∧
          (if src then kind.IsConstant (f' b) c else c = 0) ∧
          HasPieceNormSq kind.region 0 k δ c (f' b) s := by
    intro kind hs hp hcon b c s ⟨h1, h2, h3, h4⟩
    have hstrip : f b =ᵐ[volume.restrict kind.region.strip] f' b :=
      (ae_restrict_iff' kind.region.isOpen_strip.measurableSet).2
        (ae_of_all _ fun y hy => h b y (hs y hy))
    refine ⟨h1.congr (fun y hy => (h b y hy).symm), ?_, ?_, ?_⟩
    · unfold IsPeriodicIn at h2 ⊢
      have hmem : ∀ᵐ y ∂volume.restrict kind.region.strip, y ∈ kind.region.strip :=
        ae_restrict_mem kind.region.isOpen_strip.measurableSet
      filter_upwards [h2, hmem] with y hy hym
      have e1 : valid a ((y + planeDir 0) 1) := by
        rw [e0_apply_one]
        exact hs y hym
      rw [← h b _ e1, ← h b y (hs y hym), hy]
    · split_ifs with hsrc
      · rw [if_pos hsrc] at h3
        exact hcon b c c h3 rfl
      · rwa [if_neg hsrc] at h3
    · obtain ⟨G, hG, hn⟩ := h4
      refine ⟨G, hasCovJet_congr_ae hstrip hG, hasWeightedNormSq_congr_jets ?_ hn⟩
      refine (ae_restrict_iff' (measurableSet_period _)).2 (ae_of_all _ fun y hy j => ?_)
      exact pieceJets_congr (h b y (hp y hy)) j
  by_cases ha : a = 0
  · simp only [CylSq, if_pos ha] at hf ⊢
    obtain ⟨x, y, hx, hy, hr⟩ := hf
    have hv : ∀ s : ℝ, 0 ≤ s → valid a s := fun s hs => ⟨hs, Or.inl ha⟩
    have hk := key .bubbleEnd (fun y hy => hv _ (le_of_lt hy))
      (fun y hy => hv _ hy.2.2) (fun b c c' hc e => by
        subst e
        intro ε hε
        obtain ⟨R, hR⟩ := hc ε hε
        refine ⟨R, fun z hz hRz => ?_⟩
        rw [← h b z (hv _ hz.le)]
        exact hR z hz hRz)
    exact ⟨x, y, hk true _ _ hx, hk false _ _ hy, hr⟩
  · simp only [CylSq, if_neg ha] at hf ⊢
    obtain ⟨c, hc⟩ := hf
    have hS : ∀ s : ℝ, 0 ≤ s → s ≤ 6 * length a → valid a s := fun s h0 h1 => ⟨h0, Or.inr h1⟩
    have hk := key (.bubbleNeck (length a))
      (fun y hy => hS _ (le_of_lt hy.1) (le_of_lt hy.2))
      (fun y hy => hS _ hy.2.2.1 hy.2.2.2) (fun b c c' hcc e => by
        subst e
        obtain ⟨h0, hint, hval⟩ := hcc
        have e3 : ∀ t : ℝ, f b !₂[t, 3 * length a] = f' b !₂[t, 3 * length a] := by
          intro t
          have e1 : (!₂[t, 3 * length a] : PlaneCoord) 1 = 3 * length a := by simp
          refine h b _ ?_
          rw [e1]
          exact hS _ (by linarith) (by linarith)
        exact ⟨h0, hint.congr_fun (fun t _ => e3 t) measurableSet_Ioc,
          hval.trans (setIntegral_congr_fun measurableSet_Ioc fun t _ => e3 t)⟩)
    exact ⟨c, hk true _ _ hc⟩

theorem cylSq_const_irrel {src : Bool} {k : ℕ} {δ : ℝ} {a : ℂ} (ha : a ≠ 0)
    {f : Bool → PlaneCoord → κ → ℝ} {v v' : κ → ℝ} {r : ℝ} (h : CylSq src k δ a f v r) :
    CylSq src k δ a f v' r := by
  simp only [CylSq, if_neg ha] at h ⊢
  exact h

end Congr

/-! ### The neck field of an arbitrary source field -/

variable {I : Context} {g : G I}

theorem disc_periodic (y : PlaneCoord) : disc (y + planeDir 0) = disc y := by
  rw [disc_eq_exp, disc_eq_exp, Complex.exp_eq_exp_iff_exists_int]
  have h0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
  refine ⟨-1, ?_⟩
  rw [h0, e0_apply_one]
  push_cast
  ring

theorem wide_add_e0 {a : ℂ} {y : PlaneCoord} (hy : y ∈ wide a) : y + planeDir 0 ∈ wide a := by
  simpa only [wide, Set.mem_setOf_eq, e0_apply_one] using hy

theorem valid_mem_wide {a : ℂ} {y : PlaneCoord} (hy : valid a (y 1)) : y ∈ wide a := by
  refine ⟨by linarith [hy.1], ?_⟩
  rcases hy.2 with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

theorem neckField_periodic (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (v : g.Field p)
    (j : Fin g.D.N) (b : Bool) {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) :
    g.neckField p v j b (y + planeDir 0) = g.neckField p v j b y := by
  have e : g.c.endPt p j b (y + planeDir 0) = g.c.endPt p j b y := by
    rw [endPt_eq hg hp j b (wide_add_e0 hy), endPt_eq hg hp j b hy]
    simp only [box, disc_periodic]
  unfold G.neckField G.anchored
  rw [e]

theorem neckField_seam (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (v : g.Field p)
    (j : Fin g.D.N) (ha : p.1 j ≠ 0) {y : PlaneCoord} (hy : y ∈ wide (p.1 j)) :
    g.neckField p v j false y = g.neckField p v j true (seam (p.1 j) y) := by
  have e := endPt_seam hg hp j false hy ha
  rw [Bool.not_false] at e
  unfold G.neckField G.anchored
  rw [e]

theorem delta_pos (hg : g.Good) : 0 < g.D.δ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := hg.1
  exact h

theorem cut_bounds (cut : SmoothCutoff) (k : ℕ) :
    ∃ M : ℝ, (∀ m ≤ k, ∀ x, |iteratedDeriv m cut.b x| ≤ M) ∧
      ∀ m ≤ k, ∀ x, |iteratedDeriv m (fun t => 1 - cut.b t) x| ≤ M := by
  obtain ⟨M, hM⟩ := bounded_iteratedDeriv cut.smooth (α := 1) (β := 0)
    (fun x hx => cut.left x hx.le) (fun x hx => cut.right x hx.le) k
  obtain ⟨M', hM'⟩ := bounded_iteratedDeriv (h := fun t => 1 - cut.b t)
    (contDiff_const.sub cut.smooth) (α := 0) (β := 1)
    (fun x hx => by simp [cut.left x hx.le]) (fun x hx => by simp [cut.right x hx.le]) k
  exact ⟨max M M', fun m hm x => (hM m hm x).trans (le_max_left _ _),
    fun m hm x => (hM' m hm x).trans (le_max_right _ _)⟩

/-! ### The global transport -/

/-- Moving a source field to a nearby fibre with a uniform bound for its norm. -/
theorem transport_sourceSq (hg : g.Good) {M : ℝ}
    (hM : ∀ m ≤ g.D.k, ∀ x, |iteratedDeriv m g.cut.b x| ≤ M)
    (hM' : ∀ m ≤ g.D.k, ∀ x, |iteratedDeriv m (fun t => 1 - g.cut.b t) x| ≤ M)
    {p p' : g.D.P} (hp : p ∈ g.D.Ω) (hp' : p' ∈ g.D.Ω)
    (hnode : ∀ j, p.1 j = 0 → p'.1 j = 0)
    (hlen : ∀ j, p.1 j ≠ 0 → p'.1 j ≠ 0 → |length (p.1 j) - length (p'.1 j)| ≤ 1/3)
    {v : g.Field p} {e : g.D.S.E} {r A : ℝ} (h : g.SourceSq p v e r)
    (hA : ∀ j, p.1 j ≠ 0 → p'.1 j ≠ 0 → ∀ c,
      PieceKind.IsConstant (.bubbleNeck (length (p.1 j))) (g.neckField p v j true) c →
      ∀ y : PlaneCoord, valid (p.1 j) (y 1) →
        ‖g.neckField p v j true y - c‖ ≤
          A * Real.exp (-g.D.δ * min (y 1) (6 * length (p.1 j) - y 1))) :
    ∃ (v' : g.Field p') (r' : ℝ), g.SourceSq p' v' e r' ∧
      r' ≤ (2 + 20 * leibC g.D.k M * Real.exp (4 * g.D.δ)) * r +
        g.D.N * (2 * Fintype.card (Fin (Module.finrank ℝ I.V)) * (1 + Real.exp (4 * g.D.δ) / g.D.δ) * A ^ 2) ∧
      (∀ i z, z ∈ disk 2 → g.coreField p' v' i z = g.coreField p v i z) ∧
      (∀ j b y, y ∈ wide (p'.1 j) → y 1 < 1 → g.neckField p' v' j b y = g.neckField p v j b y) ∧
      (∀ i, v' (g.tip p' i) = v (g.tip p i)) ∧
      (∀ j, p.1 j = 0 → ∀ b y, y ∈ wide (p'.1 j) →
        g.neckField p' v' j b y = g.neckField p v j b y) ∧
      (∀ j, p.1 j ≠ 0 → p'.1 j = 0 → ∀ b y, y ∈ wide (p'.1 j) → y 1 ≤ 3 * length (p.1 j) - 1 →
        g.neckField p' v' j b y = g.neckField p v j b y) ∧
      (∀ j, p.1 j ≠ 0 → p'.1 j ≠ 0 → ∀ y, y ∈ wide (p'.1 j) →
        g.neckField p' v' j true y =
          prof g.cut.b (3 * length (p'.1 j) + 2) y • g.neckField p v j true y +
          (1 - prof g.cut.b (3 * length (p'.1 j) + 2) y) • g.neckField p v j true
            (y + !₂[twist (p.1 j) - twist (p'.1 j), 6 * (length (p.1 j) - length (p'.1 j))])) := by
  have hδ := delta_pos hg
  obtain ⟨htan, a, b, ha, hb, hr⟩ := h
  set K1 := 2 + 20 * leibC g.D.k M * Real.exp (4 * g.D.δ) with hK1
  set K2 := 2 * (Fintype.card (Fin (Module.finrank ℝ I.V)) : ℝ) * (1 + Real.exp (4 * g.D.δ) / g.D.δ) * A ^ 2
    with hK2
  have hC : 0 ≤ leibC g.D.k M := leibC_nonneg _ _
  have hK1one : 1 ≤ K1 := by
    have : 0 ≤ 20 * leibC g.D.k M * Real.exp (4 * g.D.δ) := by positivity
    linarith
  have hK2n : 0 ≤ K2 := by
    have : 0 ≤ Real.exp (4 * g.D.δ) / g.D.δ := div_nonneg (Real.exp_pos _).le hδ.le
    positivity
  have h4 : ∀ {q : g.D.P}, q ∈ g.D.Ω → ∀ j, q.1 j ≠ 0 → 4 < length (q.1 j) :=
    fun hq j => ((hg.2.2.1.2 _ hq).2.2 j).1
  have node : ∀ j : Fin g.D.N, ∃ (hj : Bool → PlaneCoord → I.R) (cN : I.R) (bj : ℝ),
      (∀ s, ∀ y ∈ wide (p'.1 j), hj s (y + planeDir 0) = hj s y) ∧
      (p'.1 j ≠ 0 → ∀ s, ∀ y ∈ wide (p'.1 j), hj s y = hj (!s) (seam (p'.1 j) y)) ∧
      (∀ s, ∀ y ∈ wide (p'.1 j), y 1 < 1 → hj s y = g.neckField p v j s y) ∧
      CylSq true g.D.k g.D.δ (p'.1 j) hj cN bj ∧ bj ≤ K1 * b j + K2 ∧
      (p.1 j = 0 → ∀ s, ∀ y ∈ wide (p'.1 j), hj s y = g.neckField p v j s y) ∧
      (p.1 j ≠ 0 → p'.1 j = 0 → ∀ s, ∀ y ∈ wide (p'.1 j), y 1 ≤ 3 * length (p.1 j) - 1 →
        hj s y = g.neckField p v j s y) ∧
      (p.1 j ≠ 0 → p'.1 j ≠ 0 → ∀ y ∈ wide (p'.1 j),
        hj true y = prof g.cut.b (3 * length (p'.1 j) + 2) y • g.neckField p v j true y +
          (1 - prof g.cut.b (3 * length (p'.1 j) + 2) y) • g.neckField p v j true
            (y + !₂[twist (p.1 j) - twist (p'.1 j),
              6 * (length (p.1 j) - length (p'.1 j))])) := by
    intro j
    have hbj : 0 ≤ b j := cylSq_nonneg (hb j)
    have hper : ∀ s, ∀ y ∈ wide (p.1 j),
        g.neckField p v j s (y + planeDir 0) = g.neckField p v j s y :=
      fun s y hy => neckField_periodic hg hp v j s hy
    by_cases h0 : p.1 j = 0
    · have h0' := hnode j h0
      have ew : wide (p'.1 j) = wide (p.1 j) := by rw [h0, h0']
      refine ⟨fun s => g.neckField p v j s, g.nodeFrame j (v (g.c.pair p j 0)), b j,
        fun s y hy => hper s y (ew ▸ hy), fun h => absurd h0' h, fun _ _ _ _ => rfl, ?_, ?_,
        fun _ _ _ _ => rfl, fun h => absurd h0 h, fun h => absurd h0 h⟩
      · have := hb j
        rwa [h0, ← h0'] at this
      · nlinarith
    have hseam : ∀ y ∈ wide (p.1 j),
        g.neckField p v j false y = g.neckField p v j true (seam (p.1 j) y) :=
      fun y hy => neckField_seam hg hp v j h0 hy
    by_cases h0' : p'.1 j = 0
    · obtain ⟨gj, c, rj, g1, g2, g2', g3, g4⟩ :=
        neck_to_ends (ι := Fin (Module.finrank ℝ I.V)) hδ h0 (h4 hp j h0) g.cut hM
          (f := fun s => g.neckField p v j s) hper hseam (hb j)
      refine ⟨gj, c, rj, ?_, fun h => absurd h0' h, ?_, ?_, ?_, fun h => absurd h h0,
        fun _ _ s y hy h1 => g2' s y (by rwa [h0'] at hy) h1, fun _ h => absurd h0' h⟩
      · rw [h0']
        exact g1
      · rw [h0']
        exact g2
      · rw [h0']
        exact g3
      · refine g4.trans ?_
        have : (2 + 5 * leibC g.D.k M * Real.exp (4 * g.D.δ)) ≤ K1 := by
          have : 0 ≤ leibC g.D.k M * Real.exp (4 * g.D.δ) := by positivity
          rw [hK1]
          nlinarith
        have := mul_le_mul_of_nonneg_right this hbj
        linarith
    · obtain ⟨gj, c, rj, g1, g2, g3, g3', g4, g5⟩ :=
        neck_to_neck (ι := Fin (Module.finrank ℝ I.V)) hδ h0 h0' (h4 hp j h0) (h4 hp' j h0') (hlen j h0 h0')
          g.cut hM hM' (f := fun s => g.neckField p v j s) hper hseam (hb j) (hA j h0 h0')
      exact ⟨gj, c, rj, g1, fun _ => g2, g3, g4, g5, fun h => absurd h h0, fun _ h => absurd h h0',
        fun _ _ => g3'⟩
  choose hh cN b' n1 n2 n3 n4 n5 n6 n7 n8 using node
  set v' := moved g p p' v cN hh with hv'
  have hcore : ∀ i z, z ∈ disk 2 → g.coreField p' v' i z = g.coreField p v i z :=
    fun i z hz => coreField_moved hg hp hp' i hz
  have hneck : ∀ j s y, y ∈ wide (p'.1 j) → g.neckField p' v' j s y = hh j s y :=
    fun j s y hy => neckField_moved (p := p) (v := v) (cN := cN) (h := hh)
      (fun j s y hy => n1 j s y hy) (fun j hj s y hy => n2 j hj s y hy) hg hp hp'
      (fun j s y hy h1 => n3 j s y hy h1) j s hy
  refine ⟨v', ‖e‖ ^ 2 + (∑ i, a i) + ∑ j, b' j, ⟨?_, a, b', ?_, ?_, rfl⟩, ?_, hcore, ?_, ?_,
    fun j h0 s y hy => (hneck j s y hy).trans (n6 j h0 s y hy),
    fun j h0 h0' s y hy h1 => (hneck j s y hy).trans (n7 j h0 h0' s y hy h1),
    fun j h0 h0' y hy => (hneck j true y hy).trans (n8 j h0 h0' y hy)⟩
  · intro i
    obtain ⟨e1, e2⟩ := moved_tip (v := v) (cN := cN) (h := hh) hg hp hp' i
    rw [hv', e1, e2]
    exact htan i
  · intro i
    exact compactSq_congr (fun z hz => (hcore i z hz).symm) (ha i)
  · intro j
    have c1 : CylSq true g.D.k g.D.δ (p'.1 j) (g.neckField p' v' j) (cN j) (b' j) :=
      cylSq_congr (fun s y hy => (hneck j s y (valid_mem_wide hy)).symm) (n4 j)
    by_cases h0' : p'.1 j = 0
    · rw [hv', moved_node hg hp' j h0', ← hv']
      exact c1
    · exact cylSq_const_irrel h0' c1
  · have h1 : ∑ j, b' j ≤ K1 * ∑ j, b j + g.D.N * K2 := by
      refine (Finset.sum_le_sum fun j _ => n5 j).trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have h2 : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => compactSq_nonneg (ha i)
    have h3 : ‖e‖ ^ 2 + ∑ i, a i ≤ K1 * (‖e‖ ^ 2 + ∑ i, a i) :=
      le_mul_of_one_le_left (add_nonneg (sq_nonneg _) h2) hK1one
    rw [hr]
    linarith
  · intro j s y hy h1
    rw [hneck j s y hy, n3 j s y hy h1]
  · intro i
    exact (moved_tip (v := v) (cN := cN) (h := hh) hg hp hp' i).1

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits
