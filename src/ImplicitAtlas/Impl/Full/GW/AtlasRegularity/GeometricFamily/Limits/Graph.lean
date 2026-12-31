import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits.Far

/-!
Convergence of the whole graphs, marked points and parameters: the solutions read in the
slice converge along the data.
-/

noncomputable section
open MeasureTheory Filter Metric Set
open scoped Manifold Topology ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW.AtlasFamily

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits

variable {I : Context} {g : G I} {w : W g}

local instance vfinGraph (I : Context) : FiniteDimensional ℝ I.V := I.J.ac.finite

/-! ### Two general lemmas -/

theorem tendsto_of_subsubseq {X : Type*} [TopologicalSpace X] {x : ℕ → X} {l : X}
    (h : ∀ χ : ℕ → ℕ, StrictMono χ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun n => x (χ (ψ n))) atTop (𝓝 l)) : Tendsto x atTop (𝓝 l) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨a, ha, hm⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨ψ, -, h'⟩ := h (ns ∘ a) hm
  exact ⟨a ∘ ψ, h'⟩

/-- Ranges converge in the Hausdorff distance if every sequence of points has a subsequence
with limit in the limit range and every limit point is approximated. -/
theorem tendsto_hausdorff_range {Z B : Type*} [MetricSpace Z] {A : ℕ → Type*}
    (f : ∀ n, A n → Z) (f0 : B → Z)
    (hcc : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ a : ∀ n, A (φ n), ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ b, Tendsto (fun n => f (φ (ψ n)) (a (ψ n))) atTop (𝓝 (f0 b)))
    (hlsc : ∀ b, ∃ a : ∀ n, A n, Tendsto (fun n => f n (a n)) atTop (𝓝 (f0 b))) :
    Tendsto (fun n => EMetric.hausdorffEdist (range (f n)) (range f0)) atTop (𝓝 0) := by
  have hseq : ∀ y : ℕ → B, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ b,
      Tendsto (fun n => f0 (y (ψ n))) atTop (𝓝 (f0 b)) := by
    intro y
    have h : ∀ n : ℕ, ∀ᶠ m in atTop, ∃ a : A m, dist (f m a) (f0 (y n)) < 1 / (n + 1 : ℝ) := by
      intro n
      obtain ⟨a, ha⟩ := hlsc (y n)
      exact (Metric.tendsto_nhds.1 ha _ Nat.one_div_pos_of_nat).mono fun m hm => ⟨a m, hm⟩
    obtain ⟨m, hm, ha⟩ := extraction_forall_of_eventually h
    choose a ha using ha
    obtain ⟨ψ, hψ, b, hb⟩ := hcc m hm a
    refine ⟨ψ, hψ, b, hb.congr_dist ?_⟩
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => (ha (ψ n)).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_contra hcon
  obtain ⟨φ, hφ, hbig⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  have hsplit : ∀ n, (∃ a : A (φ n), ε < EMetric.infEdist (f (φ n) a) (range f0)) ∨
      ∃ b : B, ε < EMetric.infEdist (f0 b) (range (f (φ n))) := by
    intro n
    by_contra h
    simp only [not_or, not_exists, not_lt] at h
    refine hbig n (EMetric.hausdorffEdist_le_of_infEdist ?_ ?_)
    · rintro x ⟨a, rfl⟩
      exact h.1 a
    · rintro x ⟨b, rfl⟩
      exact h.2 b
  by_cases hfreq : ∃ᶠ n in atTop,
      ∃ a : A (φ n), ε < EMetric.infEdist (f (φ n) a) (range f0)
  · obtain ⟨χ, hχ, h⟩ := extraction_of_frequently_atTop hfreq
    choose a ha using h
    obtain ⟨ψ, -, b, hb⟩ := hcc (φ ∘ χ) (hφ.comp hχ) a
    have h0 := tendsto_iff_edist_tendsto_0.1 hb
    obtain ⟨n, hn⟩ := (h0.eventually_lt_const hε).exists
    exact absurd ((ha (ψ n)).trans_le
      (EMetric.infEdist_le_edist_of_mem (mem_range_self b))) (not_lt.2 hn.le)
  · have h' : ∀ᶠ n in atTop, ∃ b : B, ε < EMetric.infEdist (f0 b) (range (f (φ n))) :=
      (not_frequently.1 hfreq).mono fun n hn => (hsplit n).resolve_left hn
    obtain ⟨χ, hχ, h⟩ := extraction_of_eventually_atTop h'
    choose y hy using h
    obtain ⟨ψ, hψ, b, hb⟩ := hseq y
    obtain ⟨a, ha⟩ := hlsc b
    have h1 := tendsto_iff_edist_tendsto_0.1 hb
    have h2 := (tendsto_iff_edist_tendsto_0.1 ha).comp
      (hφ.comp (hχ.comp hψ)).tendsto_atTop
    have h3 : Tendsto (fun n => edist (f0 (y (ψ n))) (f0 b) +
        edist (f (φ (χ (ψ n))) (a (φ (χ (ψ n))))) (f0 b)) atTop (𝓝 0) := by
      have := h1.add h2
      rwa [add_zero] at this
    obtain ⟨n, hn⟩ := (h3.eventually_lt_const hε).exists
    refine absurd ((hy (ψ n)).trans_le ?_) (not_lt.2 hn.le)
    refine (EMetric.infEdist_le_edist_of_mem
      (mem_range_self (a (φ (χ (ψ n)))))).trans ?_
    exact edist_triangle_right _ _ _

/-! ### Every point of a fibre in a normal form -/

/-- A collar point of the near half, with a normalised angle. -/
def NeckPt (g : G I) (p : g.D.P) (j : Fin g.D.N) (b : Bool) (c : g.D.C p)
    (y : PlaneCoord) : Prop :=
  0 ≤ y 1 ∧ (p.1 j ≠ 0 → y 1 ≤ 3 * length (p.1 j)) ∧ y 0 ∈ Icc (0 : ℝ) 1 ∧
    g.c.endPt p j b y = c

theorem all_cases (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (c : g.D.C p) :
    (∃ i, ∃ z ∈ disk 1, g.c.pos p i z = c) ∨ (∃ j b y, NeckPt g p j b c y) ∨
      ∃ j, p.1 j = 0 ∧ c = g.c.pair p j 0 := by
  by_cases hq : c.val ∈ g.D.reg
  swap
  · exact Or.inr (Or.inr (((hg.2.2.1.2 p hp).1 c).1 hq))
  rcases smooth_cases hg hp c hq with h | ⟨j, b, y, hv, e⟩
  · exact Or.inl h
  refine Or.inr (Or.inl ⟨j, ?_⟩)
  obtain ⟨b', y', h0, h1, e'⟩ : ∃ b' y', 0 ≤ (y' : PlaneCoord) 1 ∧
      (p.1 j ≠ 0 → y' 1 ≤ 3 * length (p.1 j)) ∧ g.c.endPt p j b' y' = c := by
    by_cases h : p.1 j ≠ 0 ∧ 3 * length (p.1 j) < y 1
    · have h6 : y 1 ≤ 6 * length (p.1 j) := hv.2.resolve_left h.1
      refine ⟨!b, seam (p.1 j) y, ?_, fun _ => ?_, ?_⟩
      · rw [seam_one]; linarith
      · rw [seam_one]; linarith [h.2]
      · rw [← e]; exact (endPt_seam hg hp j b (valid_mem_wide hv) h.1).symm
    · exact ⟨b, y, hv.1, fun ha => le_of_not_lt fun hlt => h ⟨ha, hlt⟩, e⟩
  have hplane1 : (plane (y' 1) (Int.fract (y' 0))) 1 = y' 1 := by simp [plane]
  have hplane0 : (plane (y' 1) (Int.fract (y' 0))) 0 = Int.fract (y' 0) := by simp [plane]
  have hmem : ∀ z : PlaneCoord, z 1 = y' 1 → z ∈ wide (p.1 j) := by
    intro z hz
    refine ⟨by rw [hz]; linarith, ?_⟩
    by_cases ha : p.1 j = 0
    · exact Or.inl ha
    refine Or.inr ?_
    have h4 := Data.four_lt_length hg hp ha
    have := h1 ha
    rw [hz]; linarith
  have hd : disc (plane (y' 1) (Int.fract (y' 0))) = disc y' := by
    rw [disc_eq_exp, disc_eq_exp]
    have e2 : -((plane (y' 1) (Int.fract (y' 0))) 1 : ℂ)
          - 2 * Real.pi * ((plane (y' 1) (Int.fract (y' 0))) 0 : ℂ) * Complex.I
        = (-(y' 1 : ℂ) - 2 * Real.pi * (y' 0 : ℂ) * Complex.I)
          + (⌊y' 0⌋ : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hplane1, hplane0, Int.fract]
      push_cast
      ring
    rw [e2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  refine ⟨b', plane (y' 1) (Int.fract (y' 0)), by rw [hplane1]; exact h0,
    fun ha => by rw [hplane1]; exact h1 ha, ?_, ?_⟩
  · rw [hplane0]
    exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  · rw [endPt_eq hg hp j b' (hmem _ hplane1), ← e', endPt_eq hg hp j b' (hmem y' rfl)]
    unfold box
    rw [hd]

/-! ### Limits of graph points -/

/-- Every sequence of points of the fibres has a subsequence whose graph points converge to a
graph point of the limit. -/
theorem Data.graph_compact (hg : g.Good) {C R : ℝ} (d : Data w C R)
    (c : ∀ n, g.D.C (d.p n)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ c0 : g.D.C d.q,
      Tendsto (fun n => graphPt g (d.p (ψ n)) (w.fld (d.p (ψ n)) (d.ξ (ψ n))) (c (ψ n)))
        atTop (𝓝 (graphPt g d.q (w.fld d.q d.η) c0)) := by
  let T : Fin g.c.m ⊕ (Fin g.D.N × Bool) ⊕ Fin g.D.N → ℕ → Prop := fun t n =>
    match t with
    | .inl i => ∃ z ∈ disk 1, g.c.pos (d.p n) i z = c n
    | .inr (.inl jb) => ∃ y, NeckPt g (d.p n) jb.1 jb.2 (c n) y
    | .inr (.inr j) => (d.p n).1 j = 0 ∧ c n = g.c.pair (d.p n) j 0
  have key : ∀ n, ∃ t, T t n := by
    intro n
    rcases all_cases hg (d.base n).mem (c n) with ⟨i, h⟩ | ⟨j, b, h⟩ | ⟨j, h⟩
    · exact ⟨.inl i, h⟩
    · exact ⟨.inr (.inl (j, b)), h⟩
    · exact ⟨.inr (.inr j), h⟩
  have hfreq : ∃ t, ∃ᶠ n in atTop, T t n := by
    by_contra h
    simp only [not_exists, not_frequently] at h
    obtain ⟨n, hn⟩ := (eventually_all.2 h).exists
    obtain ⟨t, ht⟩ := key n
    exact hn t ht
  obtain ⟨t, ht⟩ := hfreq
  obtain ⟨χ, hχ, hT⟩ := extraction_of_frequently_atTop ht
  rcases t with i | ⟨j, b⟩ | j
  · have h' : ∀ n, ∃ z ∈ disk 1, g.c.pos (d.p (χ n)) i z = c (χ n) := hT
    choose z hz hpos using h'
    obtain ⟨z0, -, ψ, hψ, hlim⟩ := tendsto_subseq_of_bounded
      (isBounded_ball (x := (0 : PlaneCoord)) (r := 1)) hz
    have := (d.sub (χ ∘ ψ) (hχ.comp hψ)).core_graph hg i (z := fun n => z (ψ n))
      (fun n => hz (ψ n)) hlim
    refine ⟨χ ∘ ψ, hχ.comp hψ, g.c.pos d.q i z0, this.2.congr fun n => ?_⟩
    show graphPt g (d.p (χ (ψ n))) (w.fld (d.p (χ (ψ n))) (d.ξ (χ (ψ n))))
        (g.c.pos (d.p (χ (ψ n))) i (z (ψ n)))
      = graphPt g (d.p (χ (ψ n))) (w.fld (d.p (χ (ψ n))) (d.ξ (χ (ψ n)))) (c (χ (ψ n)))
    rw [hpos (ψ n)]
  · have h' : ∀ n, ∃ y, NeckPt g (d.p (χ n)) j b (c (χ n)) y := hT
    choose y hy using h'
    have h0 : ∀ n, 0 ≤ y n 1 := fun n => (hy n).1
    have h1 : ∀ n, (d.p (χ n)).1 j ≠ 0 → y n 1 ≤ 3 * length ((d.p (χ n)).1 j) :=
      fun n => (hy n).2.1
    by_cases hb : ∃ M : ℝ, ∃ᶠ n in atTop, y n 1 ≤ M
    · obtain ⟨M, hM⟩ := hb
      obtain ⟨κ, hκ, hκM⟩ := extraction_of_frequently_atTop hM
      have hbd : ∀ n, y (κ n) ∈ closedBall (0 : PlaneCoord) (1 + |M|) := by
        intro n
        rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        refine (Real.sqrt_le_sqrt (?_ : _ ≤ (1 + |M|) ^ 2)).trans_eq
          (Real.sqrt_sq (by positivity))
        rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        have ha := (hy (κ n)).2.2.1
        have hb0 := h0 (κ n)
        have hbM : y (κ n) 1 ≤ |M| := (hκM n).trans (le_abs_self M)
        have e1 : y (κ n) 0 ^ 2 ≤ 1 := by nlinarith [ha.1, ha.2]
        have e2 : y (κ n) 1 ^ 2 ≤ |M| ^ 2 := by nlinarith [abs_nonneg M]
        nlinarith [abs_nonneg M]
      obtain ⟨y0, -, ψ, hψ, hlim⟩ := tendsto_subseq_of_bounded
        (isBounded_closedBall (x := (0 : PlaneCoord)) (r := 1 + |M|)) hbd
      have hsm : StrictMono (fun n => χ (κ (ψ n))) := hχ.comp (hκ.comp hψ)
      have := (d.sub _ hsm).neck_graph hg j b (y := fun n => y (κ (ψ n)))
        (fun n => h0 _) (fun n => h1 _) hlim
      refine ⟨_, hsm, g.c.endPt d.q j b y0, this.2.congr fun n => ?_⟩
      show graphPt g (d.p (χ (κ (ψ n)))) (w.fld (d.p (χ (κ (ψ n)))) (d.ξ (χ (κ (ψ n)))))
          (g.c.endPt (d.p (χ (κ (ψ n)))) j b (y (κ (ψ n))))
        = graphPt g (d.p (χ (κ (ψ n)))) (w.fld (d.p (χ (κ (ψ n)))) (d.ξ (χ (κ (ψ n)))))
          (c (χ (κ (ψ n))))
      rw [(hy (κ (ψ n))).2.2.2]
    · have hfar : Tendsto (fun n => y n 1) atTop atTop := by
        refine tendsto_atTop.2 fun M => ?_
        have := not_frequently.1 (fun h => hb ⟨M, h⟩)
        exact this.mono fun n hn => le_of_lt (not_le.1 hn)
      have := (d.sub χ hχ).far_graph hg j b (y := y) h0 h1 hfar
      refine ⟨χ, hχ, g.c.pair d.q j 0, this.2.congr fun n => ?_⟩
      show graphPt g (d.p (χ n)) (w.fld (d.p (χ n)) (d.ξ (χ n))) (g.c.endPt (d.p (χ n)) j b (y n))
        = graphPt g (d.p (χ n)) (w.fld (d.p (χ n)) (d.ξ (χ n))) (c (χ n))
      rw [(hy n).2.2.2]
  · have h' : ∀ n, (d.p (χ n)).1 j = 0 ∧ c (χ n) = g.c.pair (d.p (χ n)) j 0 := hT
    have := (d.sub χ hχ).node_graph hg j (fun n => (h' n).1)
    refine ⟨χ, hχ, g.c.pair d.q j 0, this.2.congr fun n => ?_⟩
    show graphPt g (d.p (χ n)) (w.fld (d.p (χ n)) (d.ξ (χ n))) (g.c.pair (d.p (χ n)) j 0)
      = graphPt g (d.p (χ n)) (w.fld (d.p (χ n)) (d.ξ (χ n))) (c (χ n))
    rw [(h' n).2]

/-- Every graph point of the limit is a limit of graph points. -/
theorem Data.graph_lsc (hg : g.Good) {C R : ℝ} (d : Data w C R) (c0 : g.D.C d.q) :
    ∃ c : ∀ n, g.D.C (d.p n),
      Tendsto (fun n => graphPt g (d.p n) (w.fld (d.p n) (d.ξ n)) (c n)) atTop
        (𝓝 (graphPt g d.q (w.fld d.q d.η) c0)) := by
  classical
  rcases all_cases hg d.baseq.mem c0 with ⟨i, z, hz, e⟩ | ⟨j, b, y0, h0, h1, -, e⟩ | ⟨j, hq, e⟩
  · refine ⟨fun n => g.c.pos (d.p n) i z, ?_⟩
    rw [← e]
    exact (d.core_graph hg i (z := fun _ => z) (fun _ => hz) tendsto_const_nhds).2
  · let s : ℕ → ℝ := fun n =>
      if (d.p n).1 j = 0 then y0 1 else min (y0 1) (3 * length ((d.p n).1 j))
    have hs : Tendsto s atTop (𝓝 (y0 1)) := by
      by_cases hq : d.q.1 j = 0
      · have hc := d.tendsto_coord j
        rw [hq] at hc
        refine tendsto_const_nhds.congr'
          ((eventually_le_length hc ((y0 1 + 1) / 3)).mono fun n hn => ?_)
        simp only [s]
        split_ifs with ha
        · rfl
        · exact (min_eq_left (by linarith [hn ha])).symm
      · have hl : Tendsto (fun n => length ((d.p n).1 j)) atTop (𝓝 (length (d.q.1 j))) :=
          (continuousAt_length hq).tendsto.comp (d.tendsto_coord j)
        have hm : Tendsto (fun n => min (y0 1) (3 * length ((d.p n).1 j))) atTop (𝓝 (y0 1)) := by
          have := (tendsto_const_nhds (x := y0 1) (f := atTop (α := ℕ))).min (hl.const_mul 3)
          rwa [min_eq_left (h1 hq)] at this
        refine hm.congr' (((d.tendsto_coord j).eventually_ne hq).mono fun n hn => ?_)
        simp only [s, if_neg hn]
    let y : ℕ → PlaneCoord := fun n => y0 + (s n - y0 1) • planeDir 1
    have hy1 : ∀ n, y n 1 = s n := fun n => by simp [y, planeDir]
    have hlim : Tendsto y atTop (𝓝 y0) := by
      have := ((hs.sub_const (y0 1)).smul_const (planeDir 1)).const_add y0
      rwa [sub_self, zero_smul, add_zero] at this
    have hs0 : ∀ n, 0 ≤ y n 1 := by
      intro n
      rw [hy1]
      simp only [s]
      split_ifs with ha
      · exact h0
      · have h4 := Data.four_lt_length hg (d.base n).mem ha
        exact le_min h0 (by linarith)
    have hs1 : ∀ n, (d.p n).1 j ≠ 0 → y n 1 ≤ 3 * length ((d.p n).1 j) := by
      intro n ha
      rw [hy1]
      simp only [s, if_neg ha]
      exact min_le_right _ _
    refine ⟨fun n => g.c.endPt (d.p n) j b (y n), ?_⟩
    rw [← e]
    exact (d.neck_graph hg j b (y := y) hs0 hs1 hlim).2
  · let c : ∀ n, g.D.C (d.p n) := fun n =>
      if (d.p n).1 j = 0 then g.c.pair (d.p n) j 0
      else g.c.endPt (d.p n) j true (plane (3 * length ((d.p n).1 j)) 0)
    refine ⟨c, tendsto_of_subsubseq fun χ hχ => ?_⟩
    rw [e]
    by_cases hf : ∃ᶠ n in atTop, (d.p (χ n)).1 j = 0
    · obtain ⟨ψ, hψ, h0⟩ := extraction_of_frequently_atTop hf
      refine ⟨ψ, hψ, ?_⟩
      have hsm : StrictMono (fun n => χ (ψ n)) := hχ.comp hψ
      have := (d.sub _ hsm).node_graph hg j h0
      refine this.2.congr fun n => ?_
      show graphPt g (d.p (χ (ψ n))) (w.fld (d.p (χ (ψ n))) (d.ξ (χ (ψ n))))
          (g.c.pair (d.p (χ (ψ n))) j 0)
        = graphPt g (d.p (χ (ψ n))) (w.fld (d.p (χ (ψ n))) (d.ξ (χ (ψ n)))) (c (χ (ψ n)))
      simp only [c, if_pos (h0 n)]
    · obtain ⟨ψ, hψ, h0⟩ := extraction_of_eventually_atTop (not_frequently.1 hf)
      refine ⟨ψ, hψ, ?_⟩
      have hsm : StrictMono (fun n => χ (ψ n)) := hχ.comp hψ
      let y : ℕ → PlaneCoord := fun n => plane (3 * length ((d.p (χ (ψ n))).1 j)) 0
      have hy1 : ∀ n, y n 1 = 3 * length ((d.p (χ (ψ n))).1 j) := fun n => by simp [y, plane]
      have ha : Tendsto (fun n => (d.p (χ (ψ n))).1 j) atTop (𝓝 0) := by
        have := (d.tendsto_coord j).comp hsm.tendsto_atTop
        rwa [hq] at this
      have hfar : Tendsto (fun n => y n 1) atTop atTop := by
        refine tendsto_atTop.2 fun M => ?_
        refine (eventually_le_length ha (M / 3)).mono fun n hn => ?_
        rw [hy1]
        linarith [hn (h0 n)]
      have hy0 : ∀ n, 0 ≤ y n 1 := by
        intro n
        rw [hy1]
        have h4 := Data.four_lt_length hg (d.base (χ (ψ n))).mem (h0 n)
        linarith
      have := (d.sub _ hsm).far_graph hg j true (y := y) hy0 (fun n _ => (hy1 n).le) hfar
      refine this.2.congr fun n => ?_
      show graphPt g (d.p (χ (ψ n))) (w.fld (d.p (χ (ψ n))) (d.ξ (χ (ψ n))))
          (g.c.endPt (d.p (χ (ψ n))) j true (y n))
        = graphPt g (d.p (χ (ψ n))) (w.fld (d.p (χ (ψ n))) (d.ξ (χ (ψ n)))) (c (χ (ψ n)))
      simp only [c, y, if_neg (h0 n)]

/-! ### Convergence of the tuples -/

theorem Data.graph_tendsto (hg : g.Good) {C R : ℝ} (d : Data w C R) :
    Tendsto (fun n => (w.tuple (d.p n) (d.ξ n)).graph) atTop
      (@nhds _ g.D.S.input.graphMetric.hausdorffTopology (w.tuple d.q d.η).graph) := by
  let gm := g.D.S.input.graphMetric
  have htop : ∀ (x : ℕ → g.D.S.P.T × I.X) (a : g.D.S.P.T × I.X), Tendsto x atTop (𝓝 a) →
      Tendsto x atTop (@nhds _ gm.metric.toUniformSpace.toTopologicalSpace a) := by
    intro x a h
    rwa [gm.compatible]
  have h : Tendsto (fun n => gm.hausdorffEdist
      (range (graphPt g (d.p n) (w.fld (d.p n) (d.ξ n))))
      (range (graphPt g d.q (w.fld d.q d.η)))) atTop (𝓝 0) := by
    letI : MetricSpace (g.D.S.P.T × I.X) := gm.metric
    refine tendsto_hausdorff_range (Z := g.D.S.P.T × I.X) (A := fun n => g.D.C (d.p n))
      (fun n => graphPt g (d.p n) (w.fld (d.p n) (d.ξ n))) (graphPt g d.q (w.fld d.q d.η))
      (fun φ hφ a => ?_) (fun b => ?_)
    · obtain ⟨ψ, hψ, c0, h⟩ := (d.sub φ hφ).graph_compact hg a
      exact ⟨ψ, hψ, c0, htop _ _ h⟩
    · obtain ⟨c, h⟩ := d.graph_lsc hg b
      exact ⟨c, htop _ _ h⟩
  exact (@tendsto_iff_edist_tendsto_0 _ _ gm.setPseudoEMetric _ _ _).2 h

theorem tendsto_gwTuple {t : ℕ → GWTuple g.D.S.input} {t0 : GWTuple g.D.S.input}
    (h1 : Tendsto (fun n => (t n).base) atTop (𝓝 t0.base))
    (h2 : Tendsto (fun n => (t n).graph) atTop
      (@nhds _ g.D.S.input.graphMetric.hausdorffTopology t0.graph))
    (h3 : Tendsto (fun n i => ((t n).pts i).1) atTop (𝓝 (fun i => (t0.pts i).1)))
    (h4 : Tendsto (fun n => (t n).param) atTop (𝓝 t0.param)) : Tendsto t atTop (𝓝 t0) := by
  have e : 𝓝 t0 =
      @nhds _ (TopologicalSpace.induced GWTuple.base inferInstance) t0 ⊓
      @nhds _ (TopologicalSpace.induced GWTuple.graph
        g.D.S.input.graphMetric.hausdorffTopology) t0 ⊓
      @nhds _ (TopologicalSpace.induced
        (fun t : GWTuple g.D.S.input => fun i => (t.pts i).1) inferInstance) t0 ⊓
      @nhds _ (TopologicalSpace.induced GWTuple.param inferInstance) t0 := by
    rw [← @nhds_inf, ← @nhds_inf, ← @nhds_inf]
  rw [e]
  simp only [tendsto_inf]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [nhds_induced, tendsto_comap_iff]; exact h1
  · rw [@nhds_induced _ _ g.D.S.input.graphMetric.hausdorffTopology, tendsto_comap_iff]; exact h2
  · rw [nhds_induced, tendsto_comap_iff]; exact h3
  · rw [nhds_induced, tendsto_comap_iff]; exact h4

/-- The marked points of a solution are the only points of their branches on the divisors. -/
def PtsOK (w : W g) (p : g.D.P) (ξ : (w.f p).X) : Prop :=
  ∀ i, (w.pts p ξ i).val ∈ g.branch i ∧
    (w.tuple p ξ).map (w.pts p ξ i) ∈ (g.D.S.input.Dpt i).interior ∧
    ∀ q : g.D.C p, q.val ∈ closure (g.branch i) →
      (w.tuple p ξ).map q ∈ (g.D.S.input.Dpt i).carrier → q = w.pts p ξ i

theorem Data.pts_tendsto (hg : g.Good) {C R : ℝ} (d : Data w C R)
    (hn : ∀ n, PtsOK w (d.p n) (d.ξ n)) (hq : PtsOK w d.q d.η) (i : Fin I.r) :
    Tendsto (fun n => (w.pts (d.p n) (d.ξ n) i).val) atTop (𝓝 (w.pts d.q d.η i).val) := by
  refine tendsto_of_subsubseq fun χ hχ => ?_
  obtain ⟨ψ, hψ, c0, h⟩ := (d.sub χ hχ).graph_compact hg
    (fun n => w.pts (d.p (χ n)) (d.ξ (χ n)) i)
  have h' : Tendsto (fun n => graphPt g (d.p (χ (ψ n)))
      (w.fld (d.p (χ (ψ n))) (d.ξ (χ (ψ n)))) (w.pts (d.p (χ (ψ n))) (d.ξ (χ (ψ n))) i))
      atTop (𝓝 (graphPt g d.q (w.fld d.q d.η) c0)) := h
  have h1 : Tendsto (fun n => (w.pts (d.p (χ (ψ n))) (d.ξ (χ (ψ n))) i).val) atTop
      (𝓝 c0.val) := h'.fst_nhds
  have h2 : Tendsto (fun n => (w.tuple (d.p (χ (ψ n))) (d.ξ (χ (ψ n)))).map
      (w.pts (d.p (χ (ψ n))) (d.ξ (χ (ψ n))) i)) atTop
      (𝓝 ((w.tuple d.q d.η).map c0)) := h'.snd_nhds
  have hb : c0.val ∈ closure (g.branch i) :=
    mem_closure_of_tendsto h1 (Eventually.of_forall fun n => (hn _ i).1)
  have hc : (w.tuple d.q d.η).map c0 ∈ (g.D.S.input.Dpt i).carrier :=
    (isClosed_divisor i).mem_of_tendsto h2 (Eventually.of_forall fun n => (hn _ i).2.1.1)
  have e := (hq i).2.2 c0 hb hc
  rw [e] at h1
  exact ⟨ψ, hψ, h1⟩

theorem Data.tuple_tendsto (hg : g.Good) {C R : ℝ} (d : Data w C R)
    (hn : ∀ n, PtsOK w (d.p n) (d.ξ n)) (hq : PtsOK w d.q d.η) :
    Tendsto (fun n => w.tuple (d.p n) (d.ξ n)) atTop (𝓝 (w.tuple d.q d.η)) := by
  refine tendsto_gwTuple ?_ (d.graph_tendsto hg) ?_ ?_
  · have hbase := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hc : ContinuousAt g.D.base d.q :=
      hbase.continuousOn.continuousAt ((base_open hg).mem_nhds d.baseq.mem)
    exact hc.tendsto.comp d.lim
  · exact tendsto_pi_nhds.2 fun i => d.pts_tendsto hg hn hq i
  · have h : Tendsto (fun n => w.coeff (d.p n) (d.ξ n)) atTop (𝓝 (w.coeff d.q d.η)) :=
      (tendsto_clm_of_weak d.weak (w.coeff d.q)).congr fun n => (d.moved n).coeff
    exact h.const_add g.D.S.center.param

/-- The points read in the slice converge. -/
theorem Data.read_tendsto (hg : g.Good) {C R : ℝ} (d : Data w C R)
    (hn : ∀ n, PtsOK w (d.p n) (d.ξ n)) (hq : PtsOK w d.q d.η)
    (hr : (w.read d.q d.η).val.val = w.tuple d.q d.η) :
    Tendsto (fun n => w.read (d.p n) (d.ξ n)) atTop (𝓝 (w.read d.q d.η)) := by
  refine tendsto_subtype_rng.2 (tendsto_subtype_rng.2 ?_)
  have e : ∀ n, (w.read (d.p n) (d.ξ n)).val.val = w.tuple (d.p n) (d.ξ n) :=
    fun n => (d.sol n).read
  simp only [e, hr]
  exact d.tuple_tendsto hg hn hq

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits
