import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Coefficient.Base
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Coefficient.Tube
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Transfer
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.FarWeight

/-!
The weighted tails of `y ↦ A(y 1, u₀ y, u₁ y) (ξ y)` in the tube coordinates of `u₁`.
-/

noncomputable section

set_option autoImplicit false

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Coefficient

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open scoped Manifold ContDiff Topology ENNReal

theorem outward_refl {T : FloerTarget} {p q : FloerEnd T} (u : FloerCylinderMap T p q)
    (b : Bool) (y : PlaneCoord) : u.outward true (reflectAt b y) = u.outward b y := by
  cases b with
  | true => simp [reflectAt]
  | false =>
    have e0 : (reflectAt false y) 0 = y 0 := by
      show y 0 - 2 * y 1 * (planeDir 1 : PlaneCoord) 0 = y 0
      simp [planeDir]
    have e1 : (reflectAt false y) 1 = -(y 1) := by
      show y 1 - 2 * y 1 * (planeDir 1 : PlaneCoord) 1 = -(y 1)
      simp [planeDir]
      ring
    show u.u (((reflectAt false y) 0 : ℝ), (reflectAt false y) 1) = u.u (((y 0 : ℝ)), -(y 1))
    rw [e0, e1]

theorem reflect_one (b : Bool) (y : PlaneCoord) :
    (reflectAt b y) 1 = if b then y 1 else -(y 1) := by
  cases b with
  | true => simp [reflectAt]
  | false =>
    show y 1 - 2 * y 1 * (planeDir 1 : PlaneCoord) 1 = -(y 1)
    simp [planeDir]
    ring

theorem isOpen_strip (N : ℝ) : IsOpen (endStrip N) := isOpen_lt continuous_const cont1

/-- A tail beyond `N` is a tail beyond every larger cut. -/
theorem tail_mono {n m : ℕ} {δ N N' : ℝ} (h : N ≤ N') {f : PlaneCoord → Fin n → ℝ}
    (hf : IsFloerTail m δ N f) : IsFloerTail m δ N' f := by
  obtain ⟨G, hG, hfin⟩ := hf
  have hs : endStrip N' ⊆ endStrip N := fun y hy => lt_of_le_of_lt h hy
  have hp : endPeriod N' ⊆ endPeriod N := fun y hy => ⟨hy.1, hy.2.1, le_trans h hy.2.2⟩
  refine ⟨G, fun i ab hab => ⟨?_, (hG i ab hab).2.1, ?_⟩, ?_⟩
  · exact _root_.ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.word_restrict
      (isOpen_strip N') (isOpen_strip N) hs _ _ _ (hG i ab hab).1
  · exact (hG i ab hab).2.2.mono_measure (Measure.restrict_mono hs le_rfl)
  · refine lt_of_le_of_lt ?_ hfin
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ => lintegral_mono_set hp

/-- Two tails combine into a tail of the joined tuple. -/
theorem tail_append {n₀ n₁ m : ℕ} {δ N : ℝ} {f₀ : PlaneCoord → Fin n₀ → ℝ}
    {f₁ : PlaneCoord → Fin n₁ → ℝ} (h₀ : IsFloerTail m δ N f₀) (h₁ : IsFloerTail m δ N f₁) :
    IsFloerTail m δ N (fun y => Fin.append (f₀ y) (f₁ y)) := by
  obtain ⟨G₀, hG₀, hf₀⟩ := h₀
  obtain ⟨G₁, hG₁, hf₁⟩ := h₁
  set G : Fin (n₀ + n₁) → ℕ × ℕ → PlaneCoord → ℝ :=
    Fin.addCases (motive := fun _ => ℕ × ℕ → PlaneCoord → ℝ) G₀ G₁ with hG
  have el : ∀ i, G (Fin.castAdd n₁ i) = G₀ i := fun i => Fin.addCases_left i
  have er : ∀ i, G (Fin.natAdd n₀ i) = G₁ i := fun i => Fin.addCases_right i
  refine ⟨G, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [el, Fin.append_left]
      exact hG₀ i
    · simp only [er, Fin.append_right]
      exact hG₁ i
  · have e : floerTailJetPow m δ N G = floerTailJetPow m δ N G₀ + floerTailJetPow m δ N G₁ := by
      unfold floerTailJetPow
      rw [Fin.sum_univ_add]
      simp only [el, er]
    rw [e]
    exact ENNReal.add_lt_top.2 ⟨hf₀, hf₁⟩

/-- The tail of the logarithm of a weighted map in any tube containing its end. -/
theorem log_tail (x : FloerOperatorDatum) (b : Bool)
    (A : FloerTube (floerOrbitAt x.raw.p x.raw.q b)) {N : ℝ} (hA : x.raw.map.inTube b A N)
    {m : ℕ} (hm : m ≤ x.raw.k) : IsFloerTail m x.raw.δ N (x.raw.map.logAt b A) := by
  obtain ⟨A₀, N₀, hN₀, htail₀⟩ := x.weighted.2 b
  obtain ⟨G, hG, hfin⟩ := tail_transfer x.raw x.weighted.1 b A₀ A N₀ N hN₀ htail₀.1 hA htail₀.2
  have hindex : chartMultiIndices m ⊆ chartMultiIndices x.raw.k := by
    intro ab hab
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
    omega
  refine ⟨G, fun i ab hab => hG i ab (hindex hab), lt_of_le_of_lt ?_ hfin⟩
  unfold floerTailJetPow
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset hindex

/-- The tube coordinates of an exactly periodic section are periodic. -/
theorem tubeExpr_per (x : FloerCylinderInput) (b : Bool)
    (B : FloerTube (floerOrbitAt x.p x.q b)) (f : FloerAlong x)
    (hf : Function.Periodic f (planeDir 0)) :
    Function.Periodic (x.tubeExpr b B f) (planeDir 0) := by
  intro y
  have key : ∀ (t t' : FloerTime) (q q' : x.target.M) (v v' : x.target.E),
      t = t' → q = q' → v = v' →
      (mfderiv x.target.I 𝓘(ℝ, Fin B.n → ℝ) (B.log t) q v : Fin B.n → ℝ) =
        mfderiv x.target.I 𝓘(ℝ, Fin B.n → ℝ) (B.log t') q' v' := by
    rintro t _ q _ v _ rfl rfl rfl
    rfl
  have e0 : (y + planeDir 0) 0 = y 0 + 1 := by
    show y 0 + (planeDir 0 : PlaneCoord) 0 = y 0 + 1
    simp [planeDir]
  have ec : (((y + planeDir 0) 0 : ℝ) : FloerTime) = ((y 0 : ℝ) : FloerTime) := by
    rw [e0]
    exact AddCircle.coe_add_period 1 (y 0)
  have er : reflectAt b (y + planeDir 0) = reflectAt b y + planeDir 0 := by
    cases b with
    | true => simp [reflectAt]
    | false =>
      have e1 : (y + planeDir 0) 1 = y 1 := by
        show y 1 + (planeDir 0 : PlaneCoord) 1 = y 1
        simp [planeDir]
      simp only [reflectAt, Bool.false_eq_true, ↓reduceIte, e1]
      abel
  exact key _ _ _ _ _ _ ec (outward_periodic x.map b y) (by rw [er]; exact hf _)

section Datum

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  (P₀ P₁ : FloerCylinderPath T p q) (h₀ : P₀.admissible k δ) (h₁ : P₁.admissible k δ)
  (u₀ u₁ : FloerCylinderMap T p q) (w₀ : u₀.weighted k δ) (w₁ : u₁.weighted k δ)
  (O : Set (ℝ × T.M × T.M)) (A : ℝ → T.M → T.M → (T.E →L[ℝ] T.E))

set_option maxHeartbeats 3200000 in
include w₀ w₁ in
theorem tail_coeff (hO : IsOpen O) (hdiag : ∀ s z, (s, z, z) ∈ O)
    (hA : ∀ a b : T.M, ContDiffOn ℝ ∞ (coeffChart A a b) (coeffSet O a b))
    (hconst : ∃ R : ℝ, (∀ s, R ≤ s → A s = A R) ∧ ∀ s, s ≤ -R → A s = A (-R))
    (c₀ : FloerNormChoice (floerDatum P₀ h₀ u₀ w₀).raw)
    (c₁ : FloerNormChoice (floerDatum P₁ h₁ u₁ w₁).raw)
    {m : ℕ} (hm : 4 ≤ m) (hmk : m ≤ k) (g : PlaneCoord → T.E)
    (hgp : Function.Periodic g (planeDir 0))
    (b : Bool)
    (hgt : IsFloerTail m δ c₀.cut ((floerDatum P₀ h₀ u₀ w₀).raw.tubeExpr b (c₀.tube b) g))
    (hloc : (floerDatum P₁ h₁ u₁ w₁).raw.IsLocalSobolev m
      (fun y => A (y 1) (u₀.outward true y) (u₁.outward true y) (g y))) :
    IsFloerTail m δ c₁.cut ((floerDatum P₁ h₁ u₁ w₁).raw.tubeExpr b (c₁.tube b)
      (fun y => A (y 1) (u₀.outward true y) (u₁.outward true y) (g y))) := by
  haveI := T.σ.manifold
  obtain ⟨RA, hAp, hAm⟩ := hconst
  set A₀ := c₀.tube b with hA₀
  set A₁ := c₁.tube b with hA₁
  set sb : ℝ := if b then RA else -RA with hsb
  set η : PlaneCoord → T.E :=
    fun y => A (y 1) (u₀.outward true y) (u₁.outward true y) (g y) with hη
  -- the joined logarithm
  set h : PlaneCoord → Fin (A₀.n + A₁.n) → ℝ :=
    fun y => Fin.append (u₀.logAt b A₀ y) (u₁.logAt b A₁ y) with hh
  set N : ℝ := max c₀.cut c₁.cut with hN
  have hin₀ : u₀.inTube b A₀ c₀.cut := c₀.inTube b
  have hin₁ : u₁.inTube b A₁ c₁.cut := c₁.inTube b
  have ht₀ : IsFloerTail m δ c₀.cut (u₀.logAt b A₀) :=
    log_tail (floerDatum P₀ h₀ u₀ w₀) b A₀ hin₀ hmk
  have ht₁ : IsFloerTail m δ c₁.cut (u₁.logAt b A₁) :=
    log_tail (floerDatum P₁ h₁ u₁ w₁) b A₁ hin₁ hmk
  have htail : IsFloerTail m δ N h :=
    tail_append (tail_mono (le_max_left _ _) ht₀) (tail_mono (le_max_right _ _) ht₁)
  -- the coefficient in tube coordinates
  set p0 : (Fin (A₀.n + A₁.n) → ℝ) →L[ℝ] (Fin A₀.n → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd A₁.n i) with hp0
  set p1 : (Fin (A₀.n + A₁.n) → ℝ) →L[ℝ] (Fin A₁.n → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd A₀.n i) with hp1
  have hp0a : ∀ v₀ v₁, p0 (Fin.append v₀ v₁) = v₀ := fun v₀ v₁ =>
    funext fun i => Fin.append_left v₀ v₁ i
  have hp1a : ∀ v₀ v₁, p1 (Fin.append v₀ v₁) = v₁ := fun v₀ v₁ =>
    funext fun i => Fin.append_right v₀ v₁ i
  set D : Set (ℝ × (Fin (A₀.n + A₁.n) → ℝ)) :=
    {z | p0 z.2 ∈ A₀.dom (z.1 : FloerTime) ∧ p1 z.2 ∈ A₁.dom (z.1 : FloerTime)} with hD
  have hl0 : ContDiff ℝ ∞ fun z : ℝ × (Fin (A₀.n + A₁.n) → ℝ) => (z.1, p0 z.2) :=
    contDiff_fst.prod (p0.contDiff.comp contDiff_snd)
  have hl1 : ContDiff ℝ ∞ fun z : ℝ × (Fin (A₀.n + A₁.n) → ℝ) => (z.1, p1 z.2) :=
    contDiff_fst.prod (p1.contDiff.comp contDiff_snd)
  have hDo : IsOpen D :=
    ((isOpen_domS A₀).preimage hl0.continuous).inter ((isOpen_domS A₁).preimage hl1.continuous)
  set F : ℝ × (Fin (A₀.n + A₁.n) → ℝ) → ℝ × T.M × T.M :=
    fun z => (sb, Ex A₀ z.1 (p0 z.2), Ex A₁ z.1 (p1 z.2)) with hF
  have hFc : ContinuousOn F D := by
    refine continuousOn_const.prod (ContinuousOn.prod ?_ ?_)
    · exact (Ex_smooth A₀).continuousOn.comp hl0.continuous.continuousOn fun z hz => hz.1
    · exact (Ex_smooth A₁).continuousOn.comp hl1.continuous.continuousOn fun z hz => hz.2
  set W : Set (ℝ × (Fin (A₀.n + A₁.n) → ℝ)) := D ∩ F ⁻¹' O with hW
  have hWo : IsOpen W := hFc.isOpen_inter_preimage hDo hO
  set Φ : ℝ × (Fin (A₀.n + A₁.n) → ℝ) → (Fin A₀.n → ℝ) →L[ℝ] (Fin A₁.n → ℝ) := fun z =>
    (Dlog A₁ z.1 (Ex A₁ z.1 (p1 z.2))).comp
      ((show T.E →L[ℝ] T.E from A sb (Ex A₀ z.1 (p0 z.2)) (Ex A₁ z.1 (p1 z.2))).comp
        (Dexp A₀ z.1 (p0 z.2))) with hΦ
  have hΦs : ContDiffOn ℝ ∞ Φ W := by
    refine contDiffOn_of_locally_contDiffOn fun z0 hz0 => ?_
    set x1 : T.M := Ex A₀ z0.1 (p0 z0.2) with hx1
    set x2 : T.M := Ex A₁ z0.1 (p1 z0.2) with hx2
    set W0 : Set (ℝ × (Fin (A₀.n + A₁.n) → ℝ)) :=
      (fun z => (z.1, p0 z.2)) ⁻¹' eS A₀ x1 ∩ (fun z => (z.1, p1 z.2)) ⁻¹' eS A₁ x2 with hW0
    have hW0o : IsOpen W0 :=
      ((isOpen_eS A₀ x1).preimage hl0.continuous).inter
        ((isOpen_eS A₁ x2).preimage hl1.continuous)
    have hz0W : z0 ∈ W0 :=
      ⟨⟨hz0.1.1, mem_extChartAt_source _⟩, ⟨hz0.1.2, mem_extChartAt_source _⟩⟩
    refine ⟨W0, hW0o, hz0W, ?_⟩
    have h0 : ∀ z ∈ W ∩ W0, (z.1, p0 z.2) ∈ eS A₀ x1 := fun z hz => hz.2.1
    have h1 : ∀ z ∈ W ∩ W0, (z.1, p1 z.2) ∈ eS A₁ x2 := fun z hz => hz.2.2
    have ha : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin (A₀.n + A₁.n) → ℝ) => De A₀ x1 (z.1, p0 z.2))
        (W ∩ W0) := (De_smooth A₀ x1).comp hl0.contDiffOn h0
    have hb : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin (A₀.n + A₁.n) → ℝ) =>
        Dl A₁ x2 (z.1, ex A₁ x2 (z.1, p1 z.2))) (W ∩ W0) := by
      have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin (A₀.n + A₁.n) → ℝ) =>
          (z.1, ex A₁ x2 (z.1, p1 z.2))) (W ∩ W0) :=
        contDiffOn_fst.prod ((ex_smooth A₁ x2).comp hl1.contDiffOn h1)
      exact (Dl_smooth A₁ x2).comp h2 fun z hz => ex_lS A₁ x2 (h1 z hz)
    have hc : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin (A₀.n + A₁.n) → ℝ) =>
        coeffChart A x1 x2 (sb, ex A₀ x1 (z.1, p0 z.2), ex A₁ x2 (z.1, p1 z.2))) (W ∩ W0) := by
      have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × (Fin (A₀.n + A₁.n) → ℝ) =>
          (sb, ex A₀ x1 (z.1, p0 z.2), ex A₁ x2 (z.1, p1 z.2))) (W ∩ W0) :=
        contDiffOn_const.prod (((ex_smooth A₀ x1).comp hl0.contDiffOn h0).prod
          ((ex_smooth A₁ x2).comp hl1.contDiffOn h1))
      refine (hA x1 x2).comp h2 fun z hz => ?_
      have m0 := (h0 z hz).2
      have m1 := (h1 z hz).2
      refine ⟨(extChartAt T.I x1).map_source m0, (extChartAt T.I x2).map_source m1, ?_⟩
      show (sb, (extChartAt T.I x1).symm (extChartAt T.I x1 (Ex A₀ z.1 (p0 z.2))),
        (extChartAt T.I x2).symm (extChartAt T.I x2 (Ex A₁ z.1 (p1 z.2)))) ∈ O
      rw [(extChartAt T.I x1).left_inv m0, (extChartAt T.I x2).left_inv m1]
      exact hz.1.2
    refine (hb.clm_comp (hc.clm_comp ha)).congr fun z hz => ?_
    have e0 := h0 z hz
    have e1 := h1 z hz
    have hu : Ex A₁ z.1 (p1 z.2) ∈ (extChartAt T.I x2).source := e1.2
    have hi : Ex A₁ z.1 (p1 z.2) ∈ A₁.image (z.1 : FloerTime) := Ex_mem A₁ z.1 e1.1
    refine ContinuousLinearMap.ext fun w => ?_
    show Dlog A₁ z.1 (Ex A₁ z.1 (p1 z.2))
        (A sb (Ex A₀ z.1 (p0 z.2)) (Ex A₁ z.1 (p1 z.2)) (Dexp A₀ z.1 (p0 z.2) w)) =
      Dl A₁ x2 (z.1, extChartAt T.I x2 (Ex A₁ z.1 (p1 z.2)))
        (coeffChart A x1 x2 (sb, extChartAt T.I x1 (Ex A₀ z.1 (p0 z.2)),
          extChartAt T.I x2 (Ex A₁ z.1 (p1 z.2))) (De A₀ x1 (z.1, p0 z.2) w))
    have hde : Dexp A₀ z.1 (p0 z.2) w =
        T.fromCoords x1 (Ex A₀ z.1 (p0 z.2)) (De A₀ x1 (z.1, p0 z.2) w) :=
      Dexp_eq A₀ x1 (z := (z.1, p0 z.2)) e0 w
    have hcc := coeffChart_toCoords A x1 x2 sb (m₁ := Ex A₀ z.1 (p0 z.2))
      (m₂ := Ex A₁ z.1 (p1 z.2)) e0.2 hu
      (T.fromCoords x1 (Ex A₀ z.1 (p0 z.2)) (De A₀ x1 (z.1, p0 z.2) w))
    have htf : T.toCoords x1 (Ex A₀ z.1 (p0 z.2))
        (T.fromCoords x1 (Ex A₀ z.1 (p0 z.2)) (De A₀ x1 (z.1, p0 z.2) w)) =
        De A₀ x1 (z.1, p0 z.2) w := to_from x1 _ e0.2 _
    rw [htf] at hcc
    rw [hde, hcc, Dlog_eq A₁ x2 z.1 hu hi]
    rfl
  -- compact neighbourhood of the orbit
  have hcenter : ∀ t : ℝ, (t, (0 : Fin (A₀.n + A₁.n) → ℝ)) ∈ W := by
    intro t
    have z0 : p0 0 = 0 := map_zero p0
    have z1 : p1 0 = 0 := map_zero p1
    refine ⟨⟨by rw [z0]; exact A₀.zero _, by rw [z1]; exact A₁.zero _⟩, ?_⟩
    show (sb, Ex A₀ t (p0 0), Ex A₁ t (p1 0)) ∈ O
    unfold Ex
    rw [z0, z1, A₀.center, A₁.center]
    exact hdiag _ _
  have hW0 : Icc (-1 : ℝ) 2 ×ˢ {(0 : Fin (A₀.n + A₁.n) → ℝ)} ⊆ W := by
    rintro ⟨t, v⟩ ⟨_, hv⟩
    rw [mem_singleton_iff] at hv
    subst hv
    exact hcenter t
  obtain ⟨ρ, hρ, hthick⟩ :=
    (isCompact_Icc.prod isCompact_singleton).exists_cthickening_subset_open hWo hW0
  set K : Set (ℝ × (Fin (A₀.n + A₁.n) → ℝ)) := Icc (-1 : ℝ) 2 ×ˢ closedBall 0 ρ with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKW : K ⊆ W := by
    rintro ⟨t, v⟩ ⟨ht, hv⟩
    refine hthick (mem_cthickening_of_dist_le (t, v) (t, 0) ρ _ ⟨ht, rfl⟩ ?_)
    rw [Prod.dist_eq]
    exact max_le (by simpa using hρ.le) (by simpa using mem_closedBall_zero_iff.1 hv)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1
    (logAt_small (floerDatum P₀ h₀ u₀ w₀).raw b A₀ hρ)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1
    (logAt_small (floerDatum P₁ h₁ u₁ w₁).raw b A₁ hρ)
  set R : ℝ := max (max N RA) (max R₀ R₁) with hR
  have hNR : N ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hRA : RA ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hRR₀ : R₀ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRR₁ : R₁ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have h0N : 0 ≤ N := c₀.zero_le_cut.trans (le_max_left _ _)
  have hc0R : c₀.cut ≤ R := (le_max_left _ _).trans hNR
  have hc1R : c₁.cut ≤ R := (le_max_right _ _).trans hNR
  have hmem0 : ∀ y ∈ endStrip R, u₀.outward b y ∈ A₀.image (y 0 : FloerTime) :=
    fun y hy => hin₀ y (hc0R.trans (le_of_lt hy))
  have hmem1 : ∀ y ∈ endStrip R, u₁.outward b y ∈ A₁.image (y 0 : FloerTime) :=
    fun y hy => hin₁ y (hc1R.trans (le_of_lt hy))
  have hhc : ContinuousOn h (endStrip R) := by
    have c0 : ContinuousOn (u₀.logAt b A₀) (endStrip R) :=
      A₀.smoothLog.continuousOn.comp (cont0.prod_mk (outward_cont u₀ b)).continuousOn hmem0
    have c1 : ContinuousOn (u₁.logAt b A₁) (endStrip R) :=
      A₁.smoothLog.continuousOn.comp (cont0.prod_mk (outward_cont u₁ b)).continuousOn hmem1
    refine continuousOn_pi.2 fun i => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [hh, Fin.append_left]
      exact continuousOn_pi.1 c0 i
    · simp only [hh, Fin.append_right]
      exact continuousOn_pi.1 c1 i
  have hhK : ∀ y ∈ endStrip R, -1 ≤ y 0 → y 0 ≤ 2 → (y 0, h y) ∈ K := by
    intro y hy ht ht'
    refine ⟨⟨ht, ht'⟩, mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg hρ.le).2 fun i => ?_)⟩
    have n0 : ‖u₀.logAt b A₀ y‖ < ρ := hR₀ R hRR₀ y (le_of_lt hy)
    have n1 : ‖u₁.logAt b A₁ y‖ < ρ := hR₁ R hRR₁ y (le_of_lt hy)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [hh, Fin.append_left]
      exact (norm_le_pi_norm _ i).trans n0.le
    · simp only [hh, Fin.append_right]
      exact (norm_le_pi_norm _ i).trans n1.le
  have hper : Function.Periodic (fun y => Φ (y 0, h y)) (planeDir 0) := by
    intro y
    have e0 : (y + planeDir 0) 0 = y 0 + 1 := by
      show y 0 + (planeDir 0 : PlaneCoord) 0 = y 0 + 1
      simp [planeDir]
    have hhp : h (y + planeDir 0) = h y := by
      have p0' : u₀.logAt b A₀ (y + planeDir 0) = u₀.logAt b A₀ y :=
        funext fun i => logAt_periodic (floerDatum P₀ h₀ u₀ w₀).raw b A₀ i y
      have p1' : u₁.logAt b A₁ (y + planeDir 0) = u₁.logAt b A₁ y :=
        funext fun i => logAt_periodic (floerDatum P₁ h₁ u₁ w₁).raw b A₁ i y
      simp only [hh, p0', p1']
    have hΦp : ∀ t v, Φ (t + 1, v) = Φ (t, v) := by
      intro t v
      simp only [hΦ]
      unfold Dlog Dexp Ex
      rw [AddCircle.coe_add_period 1 t]
    show Φ ((y + planeDir 0) 0, h (y + planeDir 0)) = Φ (y 0, h y)
    rw [e0, hhp, hΦp]
  have heq : ∀ y ∈ endStrip R,
      (floerDatum P₁ h₁ u₁ w₁).raw.tubeExpr b A₁ η y =
        Φ (y 0, h y) ((floerDatum P₀ h₀ u₀ w₀).raw.tubeExpr b A₀ g y) := by
    intro y hy
    have hyR : R < y 1 := hy
    have hs : A ((reflectAt b y) 1) = A sb := by
      rw [reflect_one]
      cases b with
      | true =>
        simp only [hsb, ↓reduceIte]
        exact hAp _ (hRA.trans hyR.le)
      | false =>
        simp only [hsb, Bool.false_eq_true, ↓reduceIte]
        exact hAm _ (by linarith)
    have hv : η (reflectAt b y) =
        A sb (u₀.outward b y) (u₁.outward b y) (g (reflectAt b y)) := by
      show A ((reflectAt b y) 1) (u₀.outward true (reflectAt b y))
        (u₁.outward true (reflectAt b y)) (g (reflectAt b y)) = _
      rw [outward_refl u₀ b y, outward_refl u₁ b y, hs]
    have e0 : Ex A₀ (y 0) (p0 (h y)) = u₀.outward b y := by
      rw [show p0 (h y) = u₀.logAt b A₀ y from hp0a _ _]
      exact (A₀.exp_log _ _ (hmem0 y hy)).2
    have e1 : Ex A₁ (y 0) (p1 (h y)) = u₁.outward b y := by
      rw [show p1 (h y) = u₁.logAt b A₁ y from hp1a _ _]
      exact (A₁.exp_log _ _ (hmem1 y hy)).2
    have e2 : Dexp A₀ (y 0) (p0 (h y))
        (Dlog A₀ (y 0) (u₀.outward b y) (g (reflectAt b y))) = g (reflectAt b y) := by
      rw [show p0 (h y) = A₀.log (y 0 : FloerTime) (u₀.outward b y) from hp0a _ _]
      exact Dexp_Dlog A₀ (y 0) (hmem0 y hy) _
    show Dlog A₁ (y 0) (u₁.outward b y) (η (reflectAt b y)) =
      Dlog A₁ (y 0) (Ex A₁ (y 0) (p1 (h y)))
        (A sb (Ex A₀ (y 0) (p0 (h y))) (Ex A₁ (y 0) (p1 (h y)))
          (Dexp A₀ (y 0) (p0 (h y))
            (Dlog A₀ (y 0) (u₀.outward b y) (g (reflectAt b y)))))
    rw [hv, e2, e0, e1]
  obtain ⟨C, -, hC⟩ := Bound.farWeightedMultiplier (A₀.n + A₁.n) A₀.n A₁.n m hm δ N R
    h₀.2.1.le h0N hNR h W K hWo hKc hKW Φ hΦs htail hhc hhK hper
  obtain ⟨hfar, -⟩ := hC ((floerDatum P₀ h₀ u₀ w₀).raw.tubeExpr b A₀ g)
    ((floerDatum P₁ h₁ u₁ w₁).raw.tubeExpr b A₁ η)
    (tail_mono (le_max_left _ _) hgt) heq
  obtain ⟨M', hM', hin⟩ := FloerModels.inward (x := floerDatum P₁ h₁ u₁ w₁) c₁ b
  have hηp : Function.Periodic η (planeDir 0) := by
    intro y
    have e1 : (y + planeDir 0) 1 = y 1 := by
      show y 1 + (planeDir 0 : PlaneCoord) 1 = y 1
      simp [planeDir]
    show A ((y + planeDir 0) 1) (u₀.outward true (y + planeDir 0))
      (u₁.outward true (y + planeDir 0)) (g (y + planeDir 0)) = _
    rw [e1, outward_periodic u₀ true y, outward_periodic u₁ true y, hgp y]
  exact FloerModels.tail_glue h₁.2.1.le hM' _
    (tubeExpr_per (floerDatum P₁ h₁ u₁ w₁).raw b A₁ η hηp)
    (fun z hz => FloerModels.tube_local (x := floerDatum P₁ h₁ u₁ w₁) hm hmk b A₁ M' hin η hloc
      z hz) hfar (by linarith)

end Datum

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Coefficient
