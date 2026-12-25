import ImplicitAtlas.Specs.Full.MC.WehrheimStatements
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Product.Basic
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Slice.Proof
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo.Proof

/-!
# Charts of the space of broken lines when the index drops by one (`n = 1`)

Every stable trajectory has exactly one nonconstant gradient piece and exactly one nonconstant
simplex piece.  The trajectories with a given gradient line are therefore parametrised by the
relative translation of the two lines, compactified by the two broken configurations.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff NNReal

namespace ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Product

open ImplicitAtlas.Full ImplicitAtlas.Full.MC
open ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo

attribute [local instance 2000] ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.t2_normed

theorem iUnion_fin_one {α : Type} (s : Fin 1 → Set α) : ⋃ i, s i = s 0 := by
  ext y
  simp only [mem_iUnion, Fin.exists_fin_one]

theorem iUnion_fin_two {α : Type} (s : Fin 2 → Set α) : ⋃ i, s i = s 0 ∪ s 1 := by
  ext y
  simp only [mem_iUnion, Fin.exists_fin_two, mem_union]

theorem range_fin_two {α : Type} (g : Fin 2 → α) : range g = {g 0, g 1} := by
  ext y
  rw [mem_range, Fin.exists_fin_two, mem_insert_iff, mem_singleton_iff, eq_comm,
    eq_comm (b := y)]

theorem range_fin_three {α : Type} (g : Fin 3 → α) : range g = {g 0, g 1, g 2} := by
  ext y
  rw [mem_range, Fin.exists_fin_succ, Fin.exists_fin_two, mem_insert_iff, mem_insert_iff,
    mem_singleton_iff, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, eq_comm, eq_comm (b := y),
    eq_comm (b := y)]

/-! ### The charts obtained from a parametrised interval -/

theorem chart_of {T : Type} [TopologicalSpace T] (φ : unitInterval → T)
    (hφ : IsOpenEmbedding φ) (P Q : T → ℕ) (hQ : ∀ y, Q y = 0)
    (hP : ∀ b : unitInterval, P (φ b) = if (b : ℝ) = 0 ∨ (b : ℝ) = 1 then 2 else 1)
    (b : unitInterval) (hb : (b : ℝ) < 1) :
    ∃ c : CornersChart T 1, φ b ∈ c.e.source ∧
      ∀ y ∈ c.e.source, c.breaks y + 1 = P y ∧ c.depth y = c.breaks y + Q y := by
  have h : IsOpenEmbedding (φ ∘ ratio) := hφ.comp isOpenEmbedding_ratio
  let e0 : PartialHomeomorph ℝ≥0 T := h.toPartialHomeomorph (φ ∘ ratio)
  let u : (Fin 1 → ℝ≥0) ≃ₜ ℝ≥0 := Homeomorph.funUnique (Fin 1) ℝ≥0
  let e : PartialHomeomorph T (Fin 1 → ℝ≥0) := e0.symm.trans u.symm.toPartialHomeomorph
  have hsrc : ∀ y, y ∈ e.source ↔ ∃ r, φ (ratio r) = y := by
    intro y
    have h1 : y ∈ e.source ↔ y ∈ e0.target := by
      simp [e, PartialHomeomorph.trans_source]
    have h2 : e0.target = range (φ ∘ ratio) := by
      simp [e0]
    rw [h1, h2]
    exact Iff.rfl
  have hval : ∀ r, e (φ (ratio r)) 0 = r := by
    intro r
    have h1 : e0.symm (e0 r) = r := e0.left_inv (by simp [e0])
    have h2 : e0 r = φ (ratio r) := rfl
    rw [h2] at h1
    exact h1
  refine ⟨⟨e, univ⟩, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := exists_ratio b hb
    exact (hsrc _).2 ⟨r, by rw [hr]⟩
  · intro y hy
    obtain ⟨r, rfl⟩ := (hsrc y).1 hy
    have hbr : CornersChart.breaks ⟨e, univ⟩ (φ (ratio r)) = if r = 0 then 1 else 0 := by
      have hset : {i : Fin 1 | i ∈ (univ : Set (Fin 1)) ∧ e (φ (ratio r)) i = 0} =
          if r = 0 then univ else ∅ := by
        ext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst hi
        rw [mem_setOf_eq, hval]
        split_ifs with hr <;> simp [hr]
      change ({i : Fin 1 | i ∈ (univ : Set (Fin 1)) ∧ e (φ (ratio r)) i = 0}).ncard = _
      rw [hset]
      split_ifs <;> simp [Set.ncard_univ]
    have hdp : CornersChart.depth ⟨e, univ⟩ (φ (ratio r)) =
        CornersChart.breaks ⟨e, univ⟩ (φ (ratio r)) := by
      change ({i : Fin 1 | e (φ (ratio r)) i = 0}).ncard =
        ({i : Fin 1 | i ∈ (univ : Set (Fin 1)) ∧ e (φ (ratio r)) i = 0}).ncard
      simp
    refine ⟨?_, by rw [hdp, hQ, add_zero]⟩
    have h1 : (ratio r : ℝ) ≠ 1 := (ratio_lt_one r).ne
    rw [hbr, hP]
    simp only [ratio_eq_zero, h1, or_false]
    split_ifs <;> rfl

/-! ### The simplex lines of `Δ¹` -/

abbrev v (i : Fin 2) : AN.FloerSimplex 1 := AN.FloerSimplex.vertex i

theorem v0_val : (v 0).val 0 = 0 := by
  change (if 1 ≤ (0 : Fin 1).val + (0 : Fin 2).val then (1 : ℝ) else 0) = 0
  simp

theorem v1_val : (v 1).val 0 = 1 := by
  change (if 1 ≤ (0 : Fin 1).val + (1 : Fin 2).val then (1 : ℝ) else 0) = 1
  simp

theorem simplex_ext {a b : AN.FloerSimplex 1} (h : a.val 0 = b.val 0) : a = b := by
  apply Subtype.ext
  funext j
  rw [Subsingleton.elim j 0]
  exact h

/-- A solution of the simplex equation. -/
def SimplexFlow (l : ℝ → AN.FloerSimplex 1) : Prop :=
  ∀ s j, HasDerivAt (fun t => (l t).val j) (AN.FloerSimplex.velocity (l s).val j) s

theorem continuous_coord {l : ℝ → AN.FloerSimplex 1} (h : SimplexFlow l) :
    Continuous fun t => (l t).val 0 :=
  continuous_iff_continuousAt.2 fun s => (h s 0).continuousAt

theorem monotone_coord {l : ℝ → AN.FloerSimplex 1} (h : SimplexFlow l) :
    Monotone fun t => (l t).val 0 := by
  refine monotone_of_hasDerivAt_nonneg (fun t => h t 0) fun t => ?_
  have hb := (l t).property.2 0
  refine mul_nonneg Real.pi_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
  · exact mul_nonneg Real.pi_pos.le hb.1
  · exact mul_le_of_le_one_right Real.pi_pos.le hb.2

theorem tendsto_coord {l : ℝ → AN.FloerSimplex 1} {F : Filter ℝ} {a : AN.FloerSimplex 1}
    (h : Tendsto l F (𝓝 a)) : Tendsto (fun t => (l t).val 0) F (𝓝 (a.val 0)) :=
  (((continuous_apply (0 : Fin 1)).comp continuous_subtype_val).tendsto a).comp h

theorem lam_const {l : ℝ → AN.FloerSimplex 1} (h : SimplexFlow l) (i : Fin 2)
    (h1 : Tendsto l atBot (𝓝 (v i))) (h2 : Tendsto l atTop (𝓝 (v i))) (t : ℝ) : l t = v i := by
  apply simplex_ext
  have hm := monotone_coord h
  exact le_antisymm (hm.ge_of_tendsto (tendsto_coord h2) t) (hm.le_of_tendsto (tendsto_coord h1) t)

theorem lam_inner {l : ℝ → AN.FloerSimplex 1} (h : SimplexFlow l)
    (h1 : Tendsto l atBot (𝓝 (v 0))) (h2 : Tendsto l atTop (𝓝 (v 1))) :
    (∀ t, 0 < (l t).val 0 ∧ (l t).val 0 < 1) ∧ StrictMono fun t => (l t).val 0 := by
  have hsc : ∀ (c : ℝ), Real.sin (Real.pi * c) = 0 → ∀ t0, (l t0).val 0 = c →
      ∀ t, (l t).val 0 = c := by
    intro c hc t0 ht0 t
    have e := scalar_unique (g := fun r => (l (r + t0)).val 0) (h := fun _ => c)
      (fun r => (h (r + t0) 0).comp_add_const r t0)
      (fun r => by rw [hc, mul_zero]; exact hasDerivAt_const _ _)
      (by simpa using ht0)
    have := congrFun e (t - t0)
    simpa only [sub_add_cancel] using this
  have hin : ∀ t, 0 < (l t).val 0 ∧ (l t).val 0 < 1 := by
    intro t0
    have hb := (l t0).property.2 0
    constructor
    · refine lt_of_le_of_ne hb.1 fun e => ?_
      have hz := hsc 0 (by simp) t0 e.symm
      have hlim := tendsto_coord h2
      rw [v1_val] at hlim
      have : (0 : ℝ) = 1 := tendsto_nhds_unique
        (tendsto_const_nhds.congr fun t => (hz t).symm) hlim
      norm_num at this
    · refine lt_of_le_of_ne hb.2 fun e => ?_
      have hz := hsc 1 (by simp) t0 e
      have hlim := tendsto_coord h1
      rw [v0_val] at hlim
      have : (1 : ℝ) = 0 := tendsto_nhds_unique
        (tendsto_const_nhds.congr fun t => (hz t).symm) hlim
      norm_num at this
  refine ⟨hin, strictMono_of_hasDerivAt_pos (fun t => h t 0) fun t => ?_⟩
  refine mul_pos Real.pi_pos (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
  · exact mul_pos Real.pi_pos (hin t).1
  · exact mul_lt_of_lt_one_right Real.pi_pos (hin t).2

/-- Any two simplex lines from the first to the second vertex differ by a translation. -/
theorem lam_trans {l l0 : ℝ → AN.FloerSimplex 1} (h : SimplexFlow l) (h0 : SimplexFlow l0)
    (h1 : Tendsto l atBot (𝓝 (v 0))) (h2 : Tendsto l atTop (𝓝 (v 1)))
    (k1 : Tendsto l0 atBot (𝓝 (v 0))) (k2 : Tendsto l0 atTop (𝓝 (v 1))) :
    ∃ β, ∀ t, l t = l0 (t + β) := by
  have hc := (lam_inner h h1 h2).1 0
  have a1 := tendsto_coord k1
  have a2 := tendsto_coord k2
  rw [v0_val] at a1
  rw [v1_val] at a2
  obtain ⟨s1, hs1⟩ := (a1.eventually_lt_const hc.1).exists
  obtain ⟨s2, hs2⟩ := (a2.eventually_const_lt hc.2).exists
  obtain ⟨s0, hs0⟩ : (l 0).val 0 ∈ range fun t => (l0 t).val 0 :=
    mem_range_of_exists_le_of_exists_ge (continuous_coord h0) ⟨s1, hs1.le⟩ ⟨s2, hs2.le⟩
  refine ⟨s0, fun t => ?_⟩
  have := lam_unique l l0 h h0 0 s0 (simplex_ext hs0.symm) t
  simpa only [sub_zero] using this

/-! ### The pieces of a stable trajectory -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {M : GW.ClosedSymplectic E X} {J : CompatibleJ M} {f : X → ℝ} {Λ : Type} {p q : X × Λ}

section Lambda

theorem lam_structure (τ : MorseTrajectory J f 1 Λ) :
    ∃ j : Fin τ.k, τ.line.vertex j.castSucc = 0 ∧ τ.line.vertex j.succ = 1 ∧
      ∀ l, l ≠ j → τ.line.vertex l.castSucc = τ.line.vertex l.succ := by
  have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a => by omega
  obtain ⟨j, hj0, hj1⟩ : ∃ j : Fin τ.k, τ.line.vertex j.castSucc = 0 ∧
      τ.line.vertex j.succ = 1 := by
    by_contra hc
    have hall : ∀ a : Fin (τ.k + 1), τ.line.vertex a = 0 := by
      intro a
      induction a using Fin.induction with
      | zero => exact τ.line.first
      | succ i ih =>
        exact (h2 (τ.line.vertex i.succ)).resolve_right fun e => hc ⟨i, ih, e⟩
    have hl := τ.line.last
    rw [hall] at hl
    exact absurd (congrArg Fin.val hl) (by simp)
  refine ⟨j, hj0, hj1, fun l hl => ?_⟩
  rcases lt_or_gt_of_ne hl with h | h
  · have hm := τ.line.ordered (Fin.succ_le_castSucc_iff.2 h)
    rw [hj0] at hm
    have e1 : τ.line.vertex l.succ = 0 := le_antisymm hm (Fin.zero_le _)
    have hm' := τ.line.ordered (Fin.castSucc_le_succ l)
    rw [e1] at hm' ⊢
    exact le_antisymm hm' (Fin.zero_le _)
  · have hm := τ.line.ordered (Fin.succ_le_castSucc_iff.2 h)
    rw [hj1] at hm
    have e1 : τ.line.vertex l.castSucc = 1 := le_antisymm (Fin.le_last _) hm
    have hm' := τ.line.ordered (Fin.castSucc_le_succ l)
    rw [e1] at hm' ⊢
    exact le_antisymm hm' (Fin.le_last _)

end Lambda

section Gradient

variable (F : GradientFlow J f) (hMS : IsMorseSmale F)
  (hdesc : ∀ u : ℝ → X, descentLine J f u ↔ gradientLine J f (fun t => u (-t)))
  (huniq : ∀ (F : GradientFlow J f) (u : ℝ → X), gradientLine J f u → ∀ t, F.act t (u 0) = u t)
  (hfix : ∀ x ∈ criticalLocus E f, ∀ t, F.act t x = x)

include hMS hdesc huniq hfix in
/-- A gradient piece is either constant, or lowers the index. -/
theorem drop (τ : MorseTrajectory J f 1 Λ) (l : Fin τ.k) :
    ((∀ t, τ.u l t ∉ criticalLocus E f) ∧
      morseIndex E f (τ.crit l.succ) < morseIndex E f (τ.crit l.castSucc)) ∨
    ((∀ t, τ.u l t = τ.crit l.castSucc) ∧ τ.crit l.succ = τ.crit l.castSucc) := by
  haveI := M.hausdorff
  have hsh : ∀ t s, τ.u l t = dflow F (t - s) (τ.u l s) :=
    descent_shift F hdesc huniq _ (τ.flow l)
  have hfx : ∀ z ∈ criticalLocus E f, ∀ t, dflow F t z = z := fun z hz t => hfix z hz _
  by_cases h0 : τ.u l 0 ∈ criticalLocus E f
  · right
    have hc : ∀ t, τ.u l t = τ.u l 0 := fun t => (hsh t 0).trans (hfx _ h0 _)
    have hk : ∀ F' : Filter ℝ, Tendsto (τ.u l) F' (𝓝 (τ.u l 0)) := fun F' =>
      tendsto_const_nhds.congr fun t => (hc t).symm
    have e1 : τ.crit l.castSucc = τ.u l 0 := tendsto_nhds_unique (τ.ends l).1 (hk _)
    have e2 : τ.crit l.succ = τ.u l 0 := tendsto_nhds_unique (τ.ends l).2 (hk _)
    exact ⟨fun t => (hc t).trans e1.symm, e2.trans e1.symm⟩
  · left
    have hnc : ∀ t, τ.u l t ∉ criticalLocus E f := by
      intro t ht
      apply h0
      rw [hsh 0 t, hfx _ ht]
      exact ht
    refine ⟨hnc, ?_⟩
    have e : (fun t => F.act t (τ.u l 0)) = fun t => τ.u l (-t) := by
      funext t
      rw [hsh (-t) 0]
      unfold dflow
      rw [sub_zero, neg_neg]
    have hs : τ.u l 0 ∈ stable F (τ.crit l.castSucc) := by
      show Tendsto (fun t => F.act t (τ.u l 0)) atTop (𝓝 _)
      rw [e]
      exact (τ.ends l).1.comp tendsto_neg_atTop_atBot
    have hu : τ.u l 0 ∈ unstable F (τ.crit l.succ) := by
      show Tendsto (fun t => F.act t (τ.u l 0)) atBot (𝓝 _)
      rw [e]
      exact (τ.ends l).2.comp tendsto_neg_atBot_atTop
    exact (Slice.proved E X M J f F hMS _ (τ.critLocus _) _ (τ.critLocus _) _ hs hu h0).1

include hMS hdesc huniq hfix in
/-- Exactly one gradient piece is nonconstant when the index drops by one. -/
theorem u_structure (τ : MorseTrajectory J f 1 Λ) (h0 : τ.crit 0 = p.1)
    (h1 : τ.crit (Fin.last τ.k) = q.1) (hind : morseIndex E f p.1 = morseIndex E f q.1 + 1) :
    ∃ i : Fin τ.k, (∀ t, τ.u i t ∉ criticalLocus E f) ∧ τ.crit i.castSucc = p.1 ∧
      τ.crit i.succ = q.1 ∧ ∀ l, l ≠ i → ∀ t, τ.u l t = τ.crit l.castSucc := by
  have hd := drop F hMS hdesc huniq hfix τ
  obtain ⟨a, ha⟩ : ∃ a : Fin (τ.k + 1) → ℕ, ∀ j, a j = morseIndex E f (τ.crit j) :=
    ⟨_, fun _ => rfl⟩
  have hstep : ∀ l : Fin τ.k, a l.succ ≤ a l.castSucc := by
    intro l
    rw [ha, ha]
    rcases hd l with h | h
    · exact h.2.le
    · rw [h.2]
  have hanti : Antitone a := Fin.antitone_iff_succ_le.2 hstep
  have ha0 : a 0 = a (Fin.last τ.k) + 1 := by rw [ha, ha, h0, h1, hind]
  obtain ⟨i, hi⟩ : ∃ i : Fin τ.k, ∀ t, τ.u i t ∉ criticalLocus E f := by
    by_contra hc
    have hall : ∀ j : Fin (τ.k + 1), τ.crit j = τ.crit 0 := by
      intro j
      induction j using Fin.induction with
      | zero => rfl
      | succ l ih =>
        rcases hd l with h | h
        · exact absurd ⟨l, h.1⟩ hc
        · exact h.2.trans ih
    rw [ha, ha, hall (Fin.last τ.k)] at ha0
    omega
  have hdrop : ∀ l : Fin τ.k, (∀ t, τ.u l t ∉ criticalLocus E f) → a l.succ < a l.castSucc := by
    intro l hl
    rcases hd l with h | h
    · rw [ha, ha]
      exact h.2
    · exact absurd (h.1 0 ▸ τ.critLocus l.castSucc) (hl 0)
  have honly : ∀ l, l ≠ i → ¬ ∀ t, τ.u l t ∉ criticalLocus E f := by
    intro l hl hc
    have key : ∀ m n : Fin τ.k, m < n → a m.succ < a m.castSucc → a n.succ < a n.castSucc →
        False := by
      intro m n hmn e1 e2
      have h3 := hanti (Fin.succ_le_castSucc_iff.2 hmn)
      have h4 := hanti (Fin.le_last n.succ)
      have h5 := hanti (Fin.zero_le m.castSucc)
      omega
    rcases lt_or_gt_of_ne hl with h | h
    · exact key l i h (hdrop l hc) (hdrop i hi)
    · exact key i l h (hdrop i hi) (hdrop l hc)
  have hconst : ∀ l, l ≠ i → (∀ t, τ.u l t = τ.crit l.castSucc) ∧
      τ.crit l.succ = τ.crit l.castSucc := by
    intro l hl
    rcases hd l with h | h
    · exact absurd h.1 (honly l hl)
    · exact h
  have hlow : ∀ m (hm : m ≤ i.val), τ.crit ⟨m, by have := i.isLt; omega⟩ = τ.crit 0 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hmk : m < τ.k := by have := i.isLt; omega
      have hne : (⟨m, hmk⟩ : Fin τ.k) ≠ i := by
        intro e
        have := congrArg Fin.val e
        simp only at this
        omega
      exact (hconst _ hne).2.trans (ih (by omega))
  have hhigh : ∀ d m (hm : i.val < m) (hmd : m + d = τ.k),
      τ.crit ⟨m, by omega⟩ = τ.crit (Fin.last τ.k) := by
    intro d
    induction d with
    | zero =>
      intro m _ hmd
      exact congrArg τ.crit (Fin.ext (by simpa using hmd))
    | succ d ih =>
      intro m hm hmd
      have hmk : m < τ.k := by omega
      have hne : (⟨m, hmk⟩ : Fin τ.k) ≠ i := by
        intro e
        have := congrArg Fin.val e
        simp only at this
        omega
      exact (hconst _ hne).2.symm.trans (ih (m + 1) (by omega) (by omega))
  refine ⟨i, hi, ?_, ?_, fun l hl => (hconst l hl).1⟩
  · exact (hlow i.val le_rfl).trans h0
  · have hik := i.isLt
    exact (hhigh (τ.k - (i.val + 1)) (i.val + 1) (by omega) (by omega)).trans h1

end Gradient

/-! ### The image of a trajectory, according to its shape -/

section Shape

variable (γ : ℝ → X) (l0 : ℝ → AN.FloerSimplex 1) (p q)

def S1 (a : ℝ) : Set (X × AN.FloerSimplex 1) :=
  range (fun t => (γ (t + a), l0 t)) ∪ {(p.1, v 0), (q.1, v 1)}

def S0 : Set (X × AN.FloerSimplex 1) :=
  range (fun t => (γ t, v 0)) ∪ range (fun t => (q.1, l0 t)) ∪
    {(p.1, v 0), (q.1, v 0), (q.1, v 1)}

def S2 : Set (X × AN.FloerSimplex 1) :=
  range (fun t => (p.1, l0 t)) ∪ range (fun t => (γ t, v 1)) ∪
    {(p.1, v 0), (p.1, v 1), (q.1, v 1)}

variable {p q γ l0}

/-- Every stable trajectory through the line `γ` has one of the three shapes. -/
theorem shape (hl0 : SimplexFlow l0) (k1 : Tendsto l0 atBot (𝓝 (v 0)))
    (k2 : Tendsto l0 atTop (𝓝 (v 1)))
    (τ : MorseTrajectory J f 1 Λ) (hs : Stable τ) (i : Fin τ.k) (h0 : τ.crit 0 = p.1)
    (h1 : τ.crit (Fin.last τ.k) = q.1) (hcs : τ.crit i.castSucc = p.1)
    (hsc : τ.crit i.succ = q.1) (hco : ∀ l, l ≠ i → ∀ t, τ.u l t = τ.crit l.castSucc)
    (t1 : ℝ) (hu : ∀ t, τ.u i t = γ (t - t1)) :
    (∃ a, τ.image = S1 p q γ l0 a) ∨ τ.image = S0 p q γ l0 ∨ τ.image = S2 p q γ l0 := by
  obtain ⟨j, hj0, hj1, hjco⟩ := lam_structure τ
  have hlc : ∀ l, l ≠ j → ∀ t, τ.line.line l t = v (τ.line.vertex l.castSucc) := by
    intro l hl
    refine lam_const (τ.line.flow l) _ (τ.line.leftLimit l) ?_
    rw [hjco l hl]
    exact τ.line.rightLimit l
  have hall : ∀ l, l = i ∨ l = j := by
    intro l
    by_contra hc
    push_neg at hc
    refine not_stable_of_constantPiece (σ := τ) (i := l) ?_ hs
    exact ⟨(τ.crit l.castSucc, v (τ.line.vertex l.castSucc)),
      fun t => Prod.ext (hco l hc.1 t) (hlc l hc.2 t)⟩
  have hβ : ∃ β, ∀ t, τ.line.line j t = l0 (t + β) := by
    refine lam_trans (τ.line.flow j) hl0 ?_ ?_ k1 k2
    · have := τ.line.leftLimit j
      rwa [hj0] at this
    · have := τ.line.rightLimit j
      rwa [hj1] at this
  obtain ⟨β, hβ⟩ := hβ
  have hk : τ.k ≤ 2 := by
    have h : (Finset.univ : Finset (Fin τ.k)) ⊆ {i, j} := fun l _ => by
      simpa using hall l
    have h' := (Finset.card_le_card h).trans (Finset.card_le_two)
    simpa using h'
  have hk0 := τ.positive
  obtain ⟨k, hpos, ln, u, cr, hcl, hfl, hen, lf, lt', hla⟩ := τ
  dsimp only at *
  have hk' : k = 1 ∨ k = 2 := by omega
  have himg : ∀ σ : MorseTrajectory J f 1 Λ, σ.image =
      (⋃ i : Fin σ.k, range (pm σ i)) ∪ range (vtx σ) := Topo.image_eq
  rcases hk' with rfl | rfl
  · left
    have ei : i = 0 := Subsingleton.elim _ _
    have ej : j = 0 := Subsingleton.elim _ _
    subst ei ej
    refine ⟨-t1 - β, ?_⟩
    have hr : range (fun t => (u 0 t, ln.line 0 t)) =
        range (fun t => (γ (t + (-t1 - β)), l0 t)) := by
      have e : (fun t => (u 0 t, ln.line 0 t)) =
          (fun t => (γ (t + (-t1 - β)), l0 t)) ∘ (Homeomorph.addRight β) := by
        funext t
        refine Prod.ext ((hu t).trans (congrArg γ ?_)) (hβ t)
        change t - t1 = t + β + (-t1 - β)
        ring
      rw [e]
      exact (Homeomorph.addRight β).surjective.range_comp _
    have c0 : cr 0 = p.1 := h0
    have c1 : cr 1 = q.1 := h1
    have w0 : ln.vertex 0 = 0 := hj0
    have w1 : ln.vertex 1 = 1 := hj1
    rw [himg]
    change (⋃ i : Fin 1, range (fun t => (u i t, ln.line i t))) ∪
      range (fun j : Fin 2 => (cr j, v (ln.vertex j))) = _
    unfold S1
    rw [← hr, iUnion_fin_one, range_fin_two, c0, c1, w0, w1]
  · have hij : i ≠ j := by
      intro e
      subst e
      have : ∀ l : Fin 2, l = i := fun l => (hall l).elim id id
      have := (this 0).trans (this 1).symm
      exact zero_ne_one this
    have c0 : cr 0 = p.1 := h0
    have c2 : cr 2 = q.1 := h1
    have hi2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a => by omega
    have hshift : ∀ (z : AN.FloerSimplex 1), range (fun t => (γ (t - t1), z)) =
        range (fun t => (γ t, z)) := by
      intro z
      exact (Homeomorph.subRight t1).surjective.range_comp fun t => (γ t, z)
    have hshift' : ∀ (x : X), range (fun t => (x, l0 (t + β))) = range (fun t => (x, l0 t)) := by
      intro x
      exact (Homeomorph.addRight β).surjective.range_comp fun t => (x, l0 t)
    right
    rcases hi2 i with rfl | rfl
    · have ej : j = 1 := (hi2 j).resolve_left fun e => hij e.symm
      subst ej
      left
      have c1 : cr 1 = q.1 := hsc
      have w0 : ln.vertex 0 = 0 := ln.first
      have w1 : ln.vertex 1 = 0 := hj0
      have w2 : ln.vertex 2 = 1 := hj1
      have r0 : range (fun t => (u 0 t, ln.line 0 t)) = range (fun t => (γ t, v 0)) := by
        rw [← hshift]
        refine congrArg range (funext fun t => Prod.ext (hu t) ?_)
        exact (hlc 0 (show (0 : Fin 2) ≠ 1 from zero_ne_one) t).trans (congrArg v w0)
      have r1 : range (fun t => (u 1 t, ln.line 1 t)) = range (fun t => (q.1, l0 t)) := by
        rw [← hshift']
        refine congrArg range (funext fun t => Prod.ext ?_ (hβ t))
        exact (hco 1 (show (1 : Fin 2) ≠ 0 from one_ne_zero) t).trans c1
      rw [himg]
      change (⋃ i : Fin 2, range (fun t => (u i t, ln.line i t))) ∪
        range (fun j : Fin 3 => (cr j, v (ln.vertex j))) = _
      unfold S0
      rw [← r0, ← r1, iUnion_fin_two, range_fin_three, c0, c1, c2, w0, w1, w2]
    · have ej : j = 0 := (hi2 j).resolve_right fun e => hij e.symm
      subst ej
      right
      have c1 : cr 1 = p.1 := hcs
      have w0 : ln.vertex 0 = 0 := hj0
      have w1 : ln.vertex 1 = 1 := hj1
      have w2 : ln.vertex 2 = 1 := ln.last
      have r0 : range (fun t => (u 0 t, ln.line 0 t)) = range (fun t => (p.1, l0 t)) := by
        rw [← hshift']
        refine congrArg range (funext fun t => Prod.ext ?_ (hβ t))
        exact (hco 0 (show (0 : Fin 2) ≠ 1 from zero_ne_one) t).trans c0
      have r1 : range (fun t => (u 1 t, ln.line 1 t)) = range (fun t => (γ t, v 1)) := by
        rw [← hshift]
        refine congrArg range (funext fun t => Prod.ext (hu t) ?_)
        exact (hlc 1 (show (1 : Fin 2) ≠ 0 from one_ne_zero) t).trans (congrArg v w1)
      rw [himg]
      change (⋃ i : Fin 2, range (fun t => (u i t, ln.line i t))) ∪
        range (fun j : Fin 3 => (cr j, v (ln.vertex j))) = _
      unfold S2
      rw [← r0, ← r1, iUnion_fin_two, range_fin_three, c0, c1, c2, w0, w1, w2]

end Shape

/-! ### The three kinds of representatives -/

section Representatives

variable (γ : ℝ → X) (l0 : ℝ → AN.FloerSimplex 1)

/-- The data of a nonconstant line from `p` to `q`, and of a simplex line. -/
structure Lines (J : CompatibleJ M) (f : X → ℝ) (p q : X) (γ : ℝ → X)
    (l0 : ℝ → AN.FloerSimplex 1) : Prop where
  pc : p ∈ criticalLocus E f
  qc : q ∈ criticalLocus E f
  descent : descentLine J f γ
  shift : ∀ a, descentLine J f (fun t => γ (t + a))
  cp : descentLine J f (fun _ => p)
  cq : descentLine J f (fun _ => q)
  bot : Tendsto γ atBot (𝓝 p)
  top : Tendsto γ atTop (𝓝 q)
  smooth : ContDiff ℝ ⊤ (fun s => (l0 s).val)
  flow : SimplexFlow l0
  lbot : Tendsto l0 atBot (𝓝 (v 0))
  ltop : Tendsto l0 atTop (𝓝 (v 1))
  nc : ∀ t, γ t ∉ criticalLocus E f

variable {γ l0}

theorem const_flow (i : Fin 2) : SimplexFlow (fun _ => v i) := fun s j => by
  rw [velocity_vertex]
  exact hasDerivAt_const _ _

/-- The unbroken trajectory with relative translation `a`. -/
def T1 (h : Lines J f p.1 q.1 γ l0) (hpq : p.2 = q.2) (a : ℝ) : MorseTrajectory J f 1 Λ where
  k := 1
  positive := one_pos
  line :=
    { positive := one_pos
      vertex := ![0, 1]
      first := rfl
      last := rfl
      ordered := by
        refine Fin.monotone_iff_le_succ.2 fun i => ?_
        fin_cases i
        exact Fin.zero_le _
      line := fun _ => l0
      smooth := fun _ => h.smooth
      flow := fun _ => h.flow
      leftLimit := fun i => by
        fin_cases i
        exact h.lbot
      rightLimit := fun i => by
        fin_cases i
        exact h.ltop }
  u := fun _ t => γ (t + a)
  crit := ![p.1, q.1]
  critLocus := fun i => by
    fin_cases i
    exacts [h.pc, h.qc]
  flow := fun _ => h.shift a
  ends := fun i => by
    fin_cases i
    exact ⟨h.bot.comp (tendsto_add_const_atBot' a), h.top.comp (tendsto_add_const_atTop' a)⟩
  labelFrom := p.2
  labelTo := q.2
  label_agree := hpq

/-- The broken trajectory: first the gradient line, then the simplex line. -/
def T0 (h : Lines J f p.1 q.1 γ l0) (hpq : p.2 = q.2) : MorseTrajectory J f 1 Λ where
  k := 2
  positive := two_pos
  line :=
    { positive := two_pos
      vertex := ![0, 0, 1]
      first := rfl
      last := rfl
      ordered := by
        refine Fin.monotone_iff_le_succ.2 fun i => ?_
        fin_cases i
        exacts [le_refl (0 : Fin 2), Fin.zero_le _]
      line := ![fun _ => v 0, l0]
      smooth := fun i => by
        fin_cases i
        exacts [contDiff_const, h.smooth]
      flow := fun i => by
        fin_cases i
        exacts [const_flow 0, h.flow]
      leftLimit := fun i => by
        fin_cases i
        exacts [tendsto_const_nhds, h.lbot]
      rightLimit := fun i => by
        fin_cases i
        exacts [tendsto_const_nhds, h.ltop] }
  u := ![γ, fun _ => q.1]
  crit := ![p.1, q.1, q.1]
  critLocus := fun i => by
    fin_cases i
    exacts [h.pc, h.qc, h.qc]
  flow := fun i => by
    fin_cases i
    exacts [h.descent, h.cq]
  ends := fun i => by
    fin_cases i
    exacts [⟨h.bot, h.top⟩, ⟨tendsto_const_nhds, tendsto_const_nhds⟩]
  labelFrom := p.2
  labelTo := q.2
  label_agree := hpq

/-- The broken trajectory: first the simplex line, then the gradient line. -/
def T2 (h : Lines J f p.1 q.1 γ l0) (hpq : p.2 = q.2) : MorseTrajectory J f 1 Λ where
  k := 2
  positive := two_pos
  line :=
    { positive := two_pos
      vertex := ![0, 1, 1]
      first := rfl
      last := rfl
      ordered := by
        refine Fin.monotone_iff_le_succ.2 fun i => ?_
        fin_cases i
        exacts [Fin.zero_le _, le_refl (1 : Fin 2)]
      line := ![l0, fun _ => v 1]
      smooth := fun i => by
        fin_cases i
        exacts [h.smooth, contDiff_const]
      flow := fun i => by
        fin_cases i
        exacts [h.flow, const_flow 1]
      leftLimit := fun i => by
        fin_cases i
        exacts [h.lbot, tendsto_const_nhds]
      rightLimit := fun i => by
        fin_cases i
        exacts [h.ltop, tendsto_const_nhds] }
  u := ![fun _ => p.1, γ]
  crit := ![p.1, p.1, q.1]
  critLocus := fun i => by
    fin_cases i
    exacts [h.pc, h.pc, h.qc]
  flow := fun i => by
    fin_cases i
    exacts [h.cp, h.descent]
  ends := fun i => by
    fin_cases i
    exacts [⟨tendsto_const_nhds, tendsto_const_nhds⟩, ⟨h.bot, h.top⟩]
  labelFrom := p.2
  labelTo := q.2
  label_agree := hpq

theorem image_T1 (h : Lines J f p.1 q.1 γ l0) (hpq : p.2 = q.2) (a : ℝ) :
    (T1 h hpq a).image = S1 p q γ l0 a := by
  rw [Topo.image_eq]
  unfold S1
  ext z
  change z ∈ (⋃ i : Fin 1, range (pm (T1 h hpq a) i)) ∪ range (vtx (n := 1) (T1 h hpq a)) ↔ _
  have hr : ∀ i : Fin 1, pm (T1 h hpq a) i = fun t => (γ (t + a), l0 t) := fun _ => rfl
  have e0 : vtx (T1 h hpq a) (0 : Fin 2) = (p.1, v 0) := rfl
  have e1 : vtx (T1 h hpq a) (1 : Fin 2) = (q.1, v 1) := rfl
  have hv : range (vtx (T1 h hpq a)) = {(p.1, v 0), (q.1, v 1)} := by
    ext y
    change (∃ j : Fin 2, vtx (T1 h hpq a) j = y) ↔ _
    rw [Fin.exists_fin_two, e0, e1, mem_insert_iff, mem_singleton_iff, eq_comm, eq_comm (b := y)]
  have hu : (⋃ i : Fin 1, range (pm (T1 h hpq a) i)) = range fun t => (γ (t + a), l0 t) := by
    ext y
    rw [mem_iUnion]
    change (∃ i : Fin 1, y ∈ range (pm (T1 h hpq a) i)) ↔ _
    rw [Fin.exists_fin_one, hr]
  rw [hu, hv]

theorem image_T0 (h : Lines J f p.1 q.1 γ l0) (hpq : p.2 = q.2) :
    (T0 h hpq).image = S0 p q γ l0 := by
  rw [Topo.image_eq]
  unfold S0
  have e0 : vtx (T0 h hpq) (0 : Fin 3) = (p.1, v 0) := rfl
  have e1 : vtx (T0 h hpq) (1 : Fin 3) = (q.1, v 0) := rfl
  have e2 : vtx (T0 h hpq) (2 : Fin 3) = (q.1, v 1) := rfl
  have hv : range (vtx (T0 h hpq)) = {(p.1, v 0), (q.1, v 0), (q.1, v 1)} := by
    ext y
    change (∃ j : Fin 3, vtx (T0 h hpq) j = y) ↔ _
    simp only [Fin.exists_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      IsEmpty.exists_iff, or_false, e0, e1, e2, mem_insert_iff, mem_singleton_iff,
      eq_comm (b := y)]
  have r0 : pm (T0 h hpq) (0 : Fin 2) = fun t => (γ t, v 0) := rfl
  have r1 : pm (T0 h hpq) (1 : Fin 2) = fun t => (q.1, l0 t) := rfl
  have hu : (⋃ i : Fin 2, range (pm (T0 h hpq) i)) =
      range (fun t => (γ t, v 0)) ∪ range (fun t => (q.1, l0 t)) := by
    ext y
    rw [mem_iUnion]
    change (∃ i : Fin 2, y ∈ range (pm (T0 h hpq) i)) ↔ _
    rw [Fin.exists_fin_two, r0, r1, mem_union]
  change (⋃ i : Fin 2, range (pm (T0 h hpq) i)) ∪ range (vtx (T0 h hpq)) = _
  rw [hu, hv]

theorem image_T2 (h : Lines J f p.1 q.1 γ l0) (hpq : p.2 = q.2) :
    (T2 h hpq).image = S2 p q γ l0 := by
  rw [Topo.image_eq]
  unfold S2
  have e0 : vtx (T2 h hpq) (0 : Fin 3) = (p.1, v 0) := rfl
  have e1 : vtx (T2 h hpq) (1 : Fin 3) = (p.1, v 1) := rfl
  have e2 : vtx (T2 h hpq) (2 : Fin 3) = (q.1, v 1) := rfl
  have hv : range (vtx (T2 h hpq)) = {(p.1, v 0), (p.1, v 1), (q.1, v 1)} := by
    ext y
    change (∃ j : Fin 3, vtx (T2 h hpq) j = y) ↔ _
    simp only [Fin.exists_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      IsEmpty.exists_iff, or_false, e0, e1, e2, mem_insert_iff, mem_singleton_iff,
      eq_comm (b := y)]
  have r0 : pm (T2 h hpq) (0 : Fin 2) = fun t => (p.1, l0 t) := rfl
  have r1 : pm (T2 h hpq) (1 : Fin 2) = fun t => (γ t, v 1) := rfl
  have hu : (⋃ i : Fin 2, range (pm (T2 h hpq) i)) =
      range (fun t => (p.1, l0 t)) ∪ range (fun t => (γ t, v 1)) := by
    ext y
    rw [mem_iUnion]
    change (∃ i : Fin 2, y ∈ range (pm (T2 h hpq) i)) ↔ _
    rw [Fin.exists_fin_two, r0, r1, mem_union]
  change (⋃ i : Fin 2, range (pm (T2 h hpq) i)) ∪ range (vtx (T2 h hpq)) = _
  rw [hu, hv]

end Representatives

/-! ### The compactified curves -/

section Curves

variable {γ : ℝ → X} {l0 : ℝ → AN.FloerSimplex 1}
  {G : unitInterval → X} {L : unitInterval → AN.FloerSimplex 1}

/-- The values of a compactified line. -/
structure Ext {Y : Type} (g : ℝ → Y) (a b : Y) (G : unitInterval → Y) : Prop where
  zero : ∀ s : unitInterval, (s : ℝ) = 0 → G s = a
  one : ∀ s : unitInterval, (s : ℝ) = 1 → G s = b
  mid : ∀ s : unitInterval, 0 < (s : ℝ) → (s : ℝ) < 1 → G s = g (logit s)

theorem cases_unit (s : unitInterval) :
    (s : ℝ) = 0 ∨ (s : ℝ) = 1 ∨ (0 < (s : ℝ) ∧ (s : ℝ) < 1) := by
  rcases eq_or_lt_of_le s.2.1 with h | h
  · exact Or.inl h.symm
  rcases eq_or_lt_of_le s.2.2 with h' | h'
  · exact Or.inr (Or.inl h')
  exact Or.inr (Or.inr ⟨h, h'⟩)

def point (t : ℝ) : unitInterval := ⟨lg t, (lg_pos t).le, (lg_lt_one t).le⟩

theorem Ext.point {Y : Type} {g : ℝ → Y} {a b : Y} {G : unitInterval → Y} (h : Ext g a b G)
    (t : ℝ) : G (point t) = g t := by
  rw [h.mid (Product.point t) (lg_pos t) (lg_lt_one t)]
  exact congrArg g (logit_lg t)

def zeroI : unitInterval := ⟨0, le_rfl, zero_le_one⟩
def oneI : unitInterval := ⟨1, zero_le_one, le_rfl⟩

theorem Ext.range_eq {Y : Type} {g : ℝ → Y} {a b : Y} {G : unitInterval → Y} (h : Ext g a b G)
    (y : Y) : (∃ s, G s = y) ↔ y ∈ range g ∨ y = a ∨ y = b := by
  constructor
  · rintro ⟨s, rfl⟩
    rcases cases_unit s with hs | hs | hs
    · exact Or.inr (Or.inl (h.zero s hs))
    · exact Or.inr (Or.inr (h.one s hs))
    · exact Or.inl ⟨_, (h.mid s hs.1 hs.2).symm⟩
  · rintro (⟨t, rfl⟩ | rfl | rfl)
    · exact ⟨_, h.point t⟩
    · exact ⟨zeroI, h.zero _ rfl⟩
    · exact ⟨oneI, h.one _ rfl⟩

def ev (G : unitInterval → X) (L : unitInterval → AN.FloerSimplex 1)
    (z : unitInterval × unitInterval) : X × AN.FloerSimplex 1 := (G z.1, L z.2)

variable (hG : Ext γ p.1 q.1 G) (hL : Ext l0 (v 0) (v 1) L)

include hG hL in
theorem fam_zero (b : unitInterval) (hb : (b : ℝ) = 0) : fam (ev G L) b = S0 p q γ l0 := by
  have hrel : ∀ s w : unitInterval, Rel b s w ↔ (s : ℝ) = 1 ∨ (w : ℝ) = 0 := by
    intro s w
    unfold Rel
    rw [hb, mul_zero, zero_mul, sub_zero, mul_one, eq_comm, mul_eq_zero, sub_eq_zero,
      eq_comm (a := (1 : ℝ))]
  have z0 : L zeroI = v 0 := hL.zero _ rfl
  have g1 : G oneI = q.1 := hG.one _ rfl
  apply Subset.antisymm
  · rintro y hy
    obtain ⟨s, w, h, rfl⟩ := mem_fam.1 hy
    rcases (hrel s w).1 h with hs | hw
    · have e : G s = q.1 := hG.one s hs
      rcases (hL.range_eq (L w)).1 ⟨w, rfl⟩ with ⟨t, ht⟩ | hw | hw
      · exact Or.inl (Or.inr ⟨t, Prod.ext e.symm ht⟩)
      · refine Or.inr (Or.inr (Or.inl ?_))
        exact Prod.ext e hw
      · refine Or.inr (Or.inr (Or.inr ?_))
        exact Prod.ext e hw
    · have e : L w = v 0 := hL.zero w hw
      rcases (hG.range_eq (G s)).1 ⟨s, rfl⟩ with ⟨t, ht⟩ | hs | hs
      · exact Or.inl (Or.inl ⟨t, Prod.ext ht e.symm⟩)
      · exact Or.inr (Or.inl (Prod.ext hs e))
      · exact Or.inr (Or.inr (Or.inl (Prod.ext hs e)))
  · rintro y ((⟨t, rfl⟩ | ⟨t, rfl⟩) | rfl | rfl | rfl)
    · exact mem_fam.2 ⟨point t, zeroI, (hrel _ _).2 (Or.inr rfl), Prod.ext (hG.point t) z0⟩
    · exact mem_fam.2 ⟨oneI, point t, (hrel _ _).2 (Or.inl rfl), Prod.ext g1 (hL.point t)⟩
    · exact mem_fam.2 ⟨zeroI, zeroI, (hrel _ _).2 (Or.inr rfl),
        Prod.ext (hG.zero _ rfl) z0⟩
    · exact mem_fam.2 ⟨oneI, zeroI, (hrel _ _).2 (Or.inl rfl), Prod.ext g1 z0⟩
    · exact mem_fam.2 ⟨oneI, oneI, (hrel _ _).2 (Or.inl rfl),
        Prod.ext g1 (hL.one _ rfl)⟩

include hG hL in
theorem fam_one (b : unitInterval) (hb : (b : ℝ) = 1) : fam (ev G L) b = S2 p q γ l0 := by
  have hrel : ∀ s w : unitInterval, Rel b s w ↔ (s : ℝ) = 0 ∨ (w : ℝ) = 1 := by
    intro s w
    unfold Rel
    rw [hb, mul_one, sub_self, mul_zero, mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]
  have g0 : G zeroI = p.1 := hG.zero _ rfl
  have z1 : L oneI = v 1 := hL.one _ rfl
  apply Subset.antisymm
  · rintro y hy
    obtain ⟨s, w, h, rfl⟩ := mem_fam.1 hy
    rcases (hrel s w).1 h with hs | hw
    · have e : G s = p.1 := hG.zero s hs
      rcases (hL.range_eq (L w)).1 ⟨w, rfl⟩ with ⟨t, ht⟩ | hw | hw
      · exact Or.inl (Or.inl ⟨t, Prod.ext e.symm ht⟩)
      · exact Or.inr (Or.inl (Prod.ext e hw))
      · exact Or.inr (Or.inr (Or.inl (Prod.ext e hw)))
    · have e : L w = v 1 := hL.one w hw
      rcases (hG.range_eq (G s)).1 ⟨s, rfl⟩ with ⟨t, ht⟩ | hs | hs
      · exact Or.inl (Or.inr ⟨t, Prod.ext ht e.symm⟩)
      · exact Or.inr (Or.inr (Or.inl (Prod.ext hs e)))
      · exact Or.inr (Or.inr (Or.inr (Prod.ext hs e)))
  · rintro y ((⟨t, rfl⟩ | ⟨t, rfl⟩) | rfl | rfl | rfl)
    · exact mem_fam.2 ⟨zeroI, point t, (hrel _ _).2 (Or.inl rfl), Prod.ext g0 (hL.point t)⟩
    · exact mem_fam.2 ⟨point t, oneI, (hrel _ _).2 (Or.inr rfl), Prod.ext (hG.point t) z1⟩
    · exact mem_fam.2 ⟨zeroI, zeroI, (hrel _ _).2 (Or.inl rfl),
        Prod.ext g0 (hL.zero _ rfl)⟩
    · exact mem_fam.2 ⟨zeroI, oneI, (hrel _ _).2 (Or.inl rfl), Prod.ext g0 z1⟩
    · exact mem_fam.2 ⟨oneI, oneI, (hrel _ _).2 (Or.inr rfl),
        Prod.ext (hG.one _ rfl) z1⟩

include hG hL in
theorem fam_mid (a : ℝ) (b : unitInterval) (hb : (b : ℝ) = lg (-a)) :
    fam (ev G L) b = S1 p q γ l0 a := by
  have hb0 : (0 : ℝ) < b := hb ▸ lg_pos _
  have hb1 : (b : ℝ) < 1 := hb ▸ lg_lt_one _
  have hrel : ∀ t : ℝ, Rel b (point (t + a)) (point t) := by
    intro t
    unfold Rel
    change lg (t + a) * b * (1 - lg t) = (1 - lg (t + a)) * lg t * (1 - b)
    have key : Real.exp (t + a) * Real.exp (-a) = Real.exp t := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h1 := (one_add_exp_pos (t + a)).ne'
    have h2 := (one_add_exp_pos t).ne'
    have h3 := (one_add_exp_pos (-a)).ne'
    rw [hb, one_sub_lg, one_sub_lg, one_sub_lg]
    unfold lg
    field_simp
    linear_combination (1 + Real.exp (t + a)) * (1 + Real.exp t) * (1 + Real.exp (-a)) * key
  have z0 : L zeroI = v 0 := hL.zero _ rfl
  apply Subset.antisymm
  · rintro y hy
    obtain ⟨s, w, h, rfl⟩ := mem_fam.1 hy
    unfold Rel at h
    have hs0 : (s : ℝ) = 0 → (w : ℝ) = 0 := by
      intro hs
      rw [hs, zero_mul, zero_mul, sub_zero, one_mul, eq_comm, mul_eq_zero] at h
      exact h.resolve_right (by linarith)
    have hs1 : (s : ℝ) = 1 → (w : ℝ) = 1 := by
      intro hs
      rw [hs, sub_self, zero_mul, zero_mul, one_mul, mul_eq_zero] at h
      rcases h with h | h
      · exact absurd h hb0.ne'
      · linarith
    rcases cases_unit s with hs | hs | hs
    · exact Or.inr (Or.inl (Prod.ext (hG.zero s hs) (hL.zero w (hs0 hs))))
    · exact Or.inr (Or.inr (Prod.ext (hG.one s hs) (hL.one w (hs1 hs))))
    · have hw : 0 < (w : ℝ) ∧ (w : ℝ) < 1 := by
        rcases cases_unit w with hw | hw | hw
        · rw [hw, mul_zero, zero_mul, sub_zero, mul_one] at h
          exact absurd h (mul_pos hs.1 hb0).ne'
        · rw [hw, sub_self, mul_zero, mul_one, eq_comm] at h
          exact absurd h (mul_pos (by linarith [hs.2]) (by linarith : (0:ℝ) < 1 - b)).ne'
        · exact hw
      have hsw : (s : ℝ) = lg (logit w + a) := by
        have e1 := lg_logit hw.1 hw.2
        have h1 := (one_add_exp_pos (logit w + a)).ne'
        have h3 := (one_add_exp_pos (-a)).ne'
        have key : Real.exp (logit w + a) * Real.exp (-a) * (1 - w) = w := by
          rw [← Real.exp_add, add_neg_cancel_right, exp_logit hw.1 hw.2]
          exact div_mul_cancel₀ _ (by linarith [hw.2] : (1 - (w : ℝ)) ≠ 0)
        rw [hb, one_sub_lg] at h
        unfold lg at h
        field_simp at h
        unfold lg
        rw [eq_div_iff h1]
        have h4 : (s : ℝ) * Real.exp (-a) * (1 - w) = (1 - s) * w := by
          have := h
          linear_combination this
        have h5 : (1 - (w : ℝ)) * Real.exp (-a) ≠ 0 :=
          mul_ne_zero (by linarith [hw.2]) (Real.exp_pos _).ne'
        refine mul_right_cancel₀ h5 ?_
        linear_combination h4 + ((s : ℝ) - 1) * key
      refine Or.inl ⟨logit w, Prod.ext ?_ (hL.mid w hw.1 hw.2).symm⟩
      have es : s = point (logit w + a) := Subtype.ext hsw
      show γ (logit w + a) = G s
      rw [es, hG.point]
  · rintro y (⟨t, rfl⟩ | rfl | rfl)
    · exact mem_fam.2 ⟨point (t + a), point t, hrel t, Prod.ext (hG.point _) (hL.point _)⟩
    · refine mem_fam.2 ⟨zeroI, zeroI, ?_, Prod.ext (hG.zero _ rfl) z0⟩
      unfold Rel zeroI
      simp
    · refine mem_fam.2 ⟨oneI, oneI, ?_, Prod.ext (hG.one _ rfl) (hL.one _ rfl)⟩
      unfold Rel oneI
      simp

end Curves

/-! ### The theorem -/

set_option maxHeartbeats 1600000 in
theorem proved :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (J : CompatibleJ M) (f : X → ℝ)
      (F : GradientFlow J f), IsMorseSmale F →
      ∀ (Λ : Type) (p q : X × Λ), trajectoryDimension E f 1 p.1 q.1 = 1 →
      ∀ x : MorseSpace J f 1 Λ p q,
      ∃ c : CornersChart (MorseSpace J f 1 Λ p q) 1, x ∈ c.e.source ∧
        ∀ y ∈ c.e.source, c.breaks y + 1 = y.pieces ∧ c.depth y = c.breaks y + y.faceDepth := by
  intro E _ _ X _ _ M J f F hMS Λ p q hdim x
  haveI := M.compact
  haveI := M.hausdorff
  haveI := M.symp.manifold
  haveI := M.symp.finite
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hM : IsMorse E f := hMS.1
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f := hM.1
  have hex := ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.proved E X M
  obtain ⟨_, huniq, hdesc, hfixed⟩ := hex.1 J f hf
  have hcrit : ∀ z : X, z ∈ criticalLocus E f ↔ MC.gradient J f z = 0 := fun z =>
    ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.mem_criticalLocus_iff M J f hf z
  have hfix : ∀ z ∈ criticalLocus E f, ∀ t, F.act t z = z := fun z hz => (hfixed F z).1 hz
  have hind : morseIndex E f p.1 = morseIndex E f q.1 + 1 := by
    unfold trajectoryDimension at hdim
    omega
  have hcs : ∀ z ∈ criticalLocus E f, descentLine J f (fun _ => z) := by
    intro z hz
    have e : (fun t => dflow F t z) = fun _ => z := funext fun t => hfix z hz _
    rw [← e]
    exact dflow_descent F hdesc z
  -- the pieces of a representative of `x`
  obtain ⟨σ, hσ⟩ : ∃ σ : StableTrajectories J f 1 Λ p q, Quotient.mk _ σ = x :=
    Quotient.inductionOn x fun a => ⟨a, rfl⟩
  have hsrc : ∀ τ : StableTrajectories J f 1 Λ p q, τ.1.crit 0 = p.1 ∧
      τ.1.crit (Fin.last τ.1.k) = q.1 := fun τ =>
    ⟨congrArg Prod.fst τ.2.2.1, congrArg Prod.fst τ.2.2.2⟩
  have hpq : p.2 = q.2 := by
    have h1 : σ.1.labelFrom = p.2 := congrArg Prod.snd σ.2.2.1
    have h2 : σ.1.labelTo = q.2 := congrArg Prod.snd σ.2.2.2
    exact h1.symm.trans (σ.1.label_agree.trans h2)
  obtain ⟨i, hinc, hics, hisc, hico⟩ :=
    u_structure F hMS hdesc huniq hfix σ.1 (hsrc σ).1 (hsrc σ).2 hind
  obtain ⟨j, hj0, hj1, _⟩ := lam_structure σ.1
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → X, γ = σ.1.u i := ⟨_, rfl⟩
  obtain ⟨l0, hl0⟩ : ∃ l : ℝ → AN.FloerSimplex 1, l = σ.1.line.line j := ⟨_, rfl⟩
  obtain ⟨x0, hx0⟩ : ∃ z, z = γ 0 := ⟨_, rfl⟩
  have hdγ : descentLine J f γ := hγ ▸ σ.1.flow i
  have hflow : ∀ t, γ t = dflow F t x0 := by
    intro t
    have h := descent_shift F hdesc huniq γ hdγ t 0
    rwa [sub_zero, ← hx0] at h
  have hL : Lines J f p.1 q.1 γ l0 :=
    { pc := hics ▸ σ.1.critLocus i.castSucc
      qc := hisc ▸ σ.1.critLocus i.succ
      descent := hdγ
      shift := fun a => by
        have e : (fun t => γ (t + a)) = fun t => dflow F t (γ a) := by
          funext t
          rw [hflow (t + a), hflow a, dflow_add]
        rw [e]
        exact dflow_descent F hdesc (γ a)
      cp := hcs _ (hics ▸ σ.1.critLocus i.castSucc)
      cq := hcs _ (hisc ▸ σ.1.critLocus i.succ)
      bot := by
        have h := (σ.1.ends i).1
        rwa [hics, ← hγ] at h
      top := by
        have h := (σ.1.ends i).2
        rwa [hisc, ← hγ] at h
      smooth := hl0 ▸ σ.1.line.smooth j
      flow := hl0 ▸ σ.1.line.flow j
      lbot := by
        have h := σ.1.line.leftLimit j
        rwa [hj0, ← hl0] at h
      ltop := by
        have h := σ.1.line.rightLimit j
        rwa [hj1, ← hl0] at h
      nc := hγ ▸ hinc }
  -- the Lyapunov function along the line
  have hanti : StrictAnti fun t => f (γ t) := by
    refine strictAnti_of_hasDerivAt_neg (fun s => hasDerivAt_f hf γ hdγ s) fun s => ?_
    have hg : MC.gradient J f (γ s) ≠ 0 := fun h => hL.nc s ((hcrit _).2 h)
    exact neg_lt_zero.2 (metric_pos J (γ s) _ hg)
  have hfbot : Tendsto (fun t => f (γ t)) atBot (𝓝 (f p.1)) :=
    (hf.continuous.tendsto _).comp hL.bot
  have hftop : Tendsto (fun t => f (γ t)) atTop (𝓝 (f q.1)) :=
    (hf.continuous.tendsto _).comp hL.top
  have hbetween : ∀ t, f q.1 < f (γ t) ∧ f (γ t) < f p.1 := by
    intro t
    exact ⟨lt_of_le_of_lt (hanti.antitone.le_of_tendsto hftop (t + 1)) (hanti (by linarith)),
      lt_of_lt_of_le (hanti (show t - 1 < t by linarith))
        (hanti.antitone.ge_of_tendsto hfbot (t - 1))⟩
  have hc0 : f q.1 < f x0 ∧ f x0 < f p.1 := hx0 ▸ hbetween 0
  -- the line is isolated in its level
  have hxs : x0 ∈ stable F p.1 := by
    show Tendsto (fun t => F.act t x0) atTop (𝓝 p.1)
    have e : (fun t => F.act t x0) = fun t => γ (-t) := by
      funext t
      rw [hflow (-t)]
      unfold dflow
      rw [neg_neg]
    rw [e]
    exact hL.bot.comp tendsto_neg_atTop_atBot
  have hxu : x0 ∈ unstable F q.1 := by
    show Tendsto (fun t => F.act t x0) atBot (𝓝 q.1)
    have e : (fun t => F.act t x0) = fun t => γ (-t) := by
      funext t
      rw [hflow (-t)]
      unfold dflow
      rw [neg_neg]
    rw [e]
    exact hL.top.comp tendsto_neg_atBot_atTop
  have hx0n : x0 ∉ criticalLocus E f := hx0 ▸ hL.nc 0
  obtain ⟨_, es, hes⟩ := Slice.proved E X M J f F hMS _ hL.pc _ hL.qc x0 hxs hxu hx0n
  have hdim0 : morseIndex E f p.1 - morseIndex E f q.1 - 1 = 0 := by omega
  haveI : IsEmpty (Fin (morseIndex E f p.1 - morseIndex E f q.1 - 1)) := by
    rw [hdim0]
    exact Fin.isEmpty
  have hx0mem : x0 ∈ stable F p.1 ∧ x0 ∈ unstable F q.1 ∧ f x0 = f x0 := ⟨hxs, hxu, rfl⟩
  have hsingle : es.source = {⟨x0, hx0mem⟩} := by
    refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2 (hes hx0mem))
    exact es.injOn hz (hes hx0mem) (Subsingleton.elim _ _)
  obtain ⟨W, hW, hWe⟩ := isOpen_induced_iff.1 (hsingle ▸ es.open_source)
  have hx0W : x0 ∈ W := by
    have h : (⟨x0, hx0mem⟩ : {z : X // z ∈ stable F p.1 ∧ z ∈ unstable F q.1 ∧ f z = f x0}) ∈
        Subtype.val ⁻¹' W := by
      rw [hWe]
      rfl
    exact h
  have hWx : ∀ z, z ∈ stable F p.1 → z ∈ unstable F q.1 → f z = f x0 → z ∈ W → z = x0 := by
    intro z h1 h2 h3 h4
    have h : (⟨z, h1, h2, h3⟩ : {z : X // z ∈ stable F p.1 ∧ z ∈ unstable F q.1 ∧ f z = f x0}) ∈
        Subtype.val ⁻¹' W := h4
    rw [hWe] at h
    exact congrArg Subtype.val h
  obtain ⟨V, hVdef⟩ : ∃ V : Set X, V = {z | f z ≠ f x0} ∪ W := ⟨_, rfl⟩
  have hV : IsOpen V := hVdef ▸ (isOpen_ne_fun hf.continuous continuous_const).union hW
  -- the compactified curves
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun s => (hdγ s).1.continuousAt
  have hlc : Continuous l0 := continuous_induced_rng.2 hL.smooth.continuous
  obtain ⟨G, hGc, hG0, hG1, hGm⟩ := compactify γ hγc hL.bot hL.top
  obtain ⟨L, hLc, hL0, hL1, hLm⟩ := compactify l0 hlc hL.lbot hL.ltop
  have hG : Ext γ p.1 q.1 G := ⟨hG0, hG1, hGm⟩
  have hLe : Ext l0 (v 0) (v 1) L := ⟨hL0, hL1, hLm⟩
  have hevc : Continuous (ev G L) :=
    (hGc.comp continuous_fst).prod_mk (hLc.comp continuous_snd)
  -- representatives
  have hst : ∀ τ : MorseTrajectory J f 1 Λ, (∀ k, ¬ ConstantPiece τ k) → Stable τ := by
    intro τ hn
    haveI := M.hausdorff
    have e : τ.automorphisms = {0} := by
      ext a
      constructor
      · intro h
        show a = 0
        funext k
        show a k = 0
        by_contra ha
        refine hn k ⟨(τ.crit k.succ, AN.FloerSimplex.vertex (τ.line.vertex k.succ)), ?_⟩
        intro t
        have hper : ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] (w : ℝ → Y) (y : Y),
            Tendsto w atTop (𝓝 y) → (∀ s, w (s + a k) = w s) → ∀ s, w s = y := by
          intro Y _ _ w y hw hp s
          have hper : Function.Periodic w (a k) := hp
          obtain ⟨b, hb, hbp⟩ : ∃ b : ℝ, 0 < b ∧ Function.Periodic w b := by
            rcases lt_or_gt_of_ne ha with h | h
            · exact ⟨-a k, neg_pos.2 h, hper.neg⟩
            · exact ⟨a k, h, hper⟩
          have ht : Tendsto (fun m : ℕ => s + m * b) atTop atTop :=
            tendsto_atTop_add_const_left _ s (tendsto_natCast_atTop_atTop.atTop_mul_const hb)
          have h1 : Tendsto (fun _ : ℕ => w s) atTop (𝓝 y) := by
            refine (hw.comp ht).congr' (Eventually.of_forall fun m => ?_)
            simpa only [Function.comp_apply, nsmul_eq_mul] using hbp.nsmul m s
          exact tendsto_nhds_unique tendsto_const_nhds h1
        exact Prod.ext (hper _ _ (τ.ends k).2 (fun s => (h k s).2.symm) t)
          (hper _ _ (τ.line.rightLimit k) (fun s => (h k s).1.symm) t)
      · rintro (rfl : a = 0) k t
        simp
    unfold Stable
    rw [e]
    exact finite_singleton _
  have hsimp : ∀ s t : ℝ, l0 s = l0 t → s = t := fun s t h =>
    (lam_inner hL.flow hL.lbot hL.ltop).2.injective (congrArg (fun z => z.val 0) h)
  have h01 : v 0 ≠ v 1 := by
    intro h
    have := congrArg (fun z => z.val 0) h
    simp only [v0_val, v1_val] at this
    norm_num at this
  have hnl : ¬ ∀ t, l0 t = l0 0 := fun h => by
    have := hsimp 1 0 (h 1)
    norm_num at this
  have hnγ : ∀ a : ℝ, ¬ ∀ t, γ (t + a) = γ (0 + a) := fun a h => by
    have h2 := hanti (show 0 + a < 1 + a by linarith)
    simp only at h2
    rw [h 1] at h2
    exact lt_irrefl _ h2
  have s1 : ∀ a, Stable (T1 hL hpq a) := by
    intro a
    refine hst _ fun k hc => ?_
    obtain ⟨z, hz⟩ := hc
    exact hnl fun t => (congrArg Prod.snd (hz t)).trans (congrArg Prod.snd (hz 0)).symm
  have hnγ0 : ¬ ∀ t, γ t = γ 0 := fun h => hnγ 0 fun t => by simpa using h t
  have s0 : Stable (T0 hL hpq) := by
    refine hst _ fun k hc => ?_
    change Fin 2 at k
    obtain ⟨z, hz⟩ := hc
    fin_cases k
    · exact hnγ0 fun t => (congrArg Prod.fst (hz t)).trans (congrArg Prod.fst (hz 0)).symm
    · exact hnl fun t => (congrArg Prod.snd (hz t)).trans (congrArg Prod.snd (hz 0)).symm
  have s2 : Stable (T2 hL hpq) := by
    refine hst _ fun k hc => ?_
    change Fin 2 at k
    obtain ⟨z, hz⟩ := hc
    fin_cases k
    · exact hnl fun t => (congrArg Prod.snd (hz t)).trans (congrArg Prod.snd (hz 0)).symm
    · exact hnγ0 fun t => (congrArg Prod.fst (hz t)).trans (congrArg Prod.fst (hz 0)).symm
  have hrep : ∀ b : unitInterval, ∃ τ : StableTrajectories J f 1 Λ p q,
      τ.1.image = fam (ev G L) b ∧
      τ.1.k = if (b : ℝ) = 0 ∨ (b : ℝ) = 1 then 2 else 1 := by
    intro b
    rcases cases_unit b with hb | hb | hb
    · refine ⟨⟨T0 hL hpq, s0, rfl, rfl⟩, ?_, ?_⟩
      · exact (image_T0 hL hpq).trans (fam_zero hG hLe b hb).symm
      · rw [if_pos (Or.inl hb)]
        rfl
    · refine ⟨⟨T2 hL hpq, s2, rfl, rfl⟩, ?_, ?_⟩
      · exact (image_T2 hL hpq).trans (fam_one hG hLe b hb).symm
      · rw [if_pos (Or.inr hb)]
        rfl
    · have ha : (b : ℝ) = lg (-(-logit b)) := by
        rw [neg_neg, lg_logit hb.1 hb.2]
      refine ⟨⟨T1 hL hpq (-logit b), s1 _, rfl, rfl⟩, ?_, ?_⟩
      · exact (image_T1 hL hpq _).trans (fam_mid hG hLe _ b ha).symm
      · rw [if_neg (by push_neg; exact ⟨hb.1.ne', hb.2.ne⟩)]
        rfl
  choose rep hrepi hrepk using hrep
  obtain ⟨ψ, hψ⟩ : ∃ ψ : unitInterval → MorseSpace J f 1 Λ p q,
      ∀ b, ψ b = Quotient.mk _ (rep b) := ⟨_, fun _ => rfl⟩
  have hψi : ∀ b, (ψ b).image = fam (ev G L) b := fun b => by
    rw [hψ]
    exact hrepi b
  have hψk : ∀ b : unitInterval, (ψ b).pieces =
      if (b : ℝ) = 0 ∨ (b : ℝ) = 1 then 2 else 1 := fun b => by
    rw [hψ]
    exact hrepk b
  -- the image determines the class
  have hinj : ∀ y z : MorseSpace J f 1 Λ p q, y.image = z.image → y = z := by
    intro y z
    refine Quotient.inductionOn₂ y z fun a b h => ?_
    exact Quotient.sound (iso_of_image F hdesc huniq hcrit hfix hf a.1 b.1 a.2.1 b.2.1 h)
  have hψinj : Function.Injective ψ := by
    intro b b' h
    have himg : fam (ev G L) b = fam (ev G L) b' := by rw [← hψi, ← hψi, h]
    obtain ⟨s1, hs1⟩ : ∃ s1 : unitInterval, (s1 : ℝ) = 1 - b :=
      ⟨⟨1 - b, by linarith [b.2.2], by linarith [b.2.1]⟩, rfl⟩
    have hmem : (G s1, L half) ∈ fam (ev G L) b :=
      mem_fam.2 ⟨s1, half, (rel_half b s1).2 hs1, rfl⟩
    rw [himg] at hmem
    obtain ⟨s, w, hr, he⟩ := mem_fam.1 hmem
    have hLinj : ∀ w : unitInterval, L w = L half → w = half := by
      intro w hw
      have hh : (half : ℝ) = 1 / 2 := rfl
      have hhm : L half = l0 (logit half) := hLe.mid half (by rw [hh]; norm_num)
        (by rw [hh]; norm_num)
      have hin := (lam_inner hL.flow hL.lbot hL.ltop).1 (logit half)
      rw [hhm] at hw
      rcases cases_unit w with h0 | h0 | h0
      · rw [hLe.zero w h0] at hw
        rw [← hw, v0_val] at hin
        exact absurd hin.1 (lt_irrefl _)
      · rw [hLe.one w h0] at hw
        rw [← hw, v1_val] at hin
        exact absurd hin.2 (lt_irrefl _)
      · rw [hLe.mid w h0.1 h0.2] at hw
        have e := congrArg lg (hsimp _ _ hw)
        rw [lg_logit h0.1 h0.2, lg_logit (by rw [hh]; norm_num) (by rw [hh]; norm_num)] at e
        exact Subtype.ext e
    have hwh := hLinj w (congrArg Prod.snd he)
    subst hwh
    have hs := (rel_half _ _).1 hr
    have hGinj : Function.Injective G := by
      have hfG : StrictAnti fun s : unitInterval => f (G s) := by
        intro a c hac
        have hac' : (a : ℝ) < c := hac
        have hmidlt : ∀ s : unitInterval, 0 < (s : ℝ) → (s : ℝ) < 1 →
            f q.1 < f (G s) ∧ f (G s) < f p.1 := by
          intro s h0 h1
          rw [hG.mid s h0 h1]
          exact hbetween _
        show f (G c) < f (G a)
        rcases cases_unit a with ha | ha | ha
        · rw [hG.zero a ha]
          rcases cases_unit c with hc | hc | hc
          · linarith
          · rw [hG.one c hc]
            linarith [hc0.1, hc0.2]
          · exact (hmidlt c hc.1 hc.2).2
        · linarith [c.2.2]
        · rcases cases_unit c with hc | hc | hc
          · linarith [ha.1]
          · rw [hG.one c hc]
            exact (hmidlt a ha.1 ha.2).1
          · rw [hG.mid a ha.1 ha.2, hG.mid c hc.1 hc.2]
            refine hanti ?_
            unfold logit
            have h1 := Real.log_lt_log ha.1 hac'
            have h2 := Real.log_lt_log (by linarith [hc.2] : (0:ℝ) < 1 - c)
              (by linarith : 1 - (c:ℝ) < 1 - a)
            linarith
      exact fun a c h => hfG.injective (congrArg f h)
    have e := congrArg Subtype.val (hGinj (congrArg Prod.fst he))
    rw [hs1] at e
    exact Subtype.ext (by linarith)
  -- continuity
  have htop := topology_eq (J := J) (f := f) (n := 1) p q
  have hψc : Continuous ψ := by
    have h : Continuous[_, vietorisTopology (X × AN.FloerSimplex 1)]
        (fun b => (ψ b).image) := by
      have e : (fun b => (ψ b).image) = fam (ev G L) := funext hψi
      rw [e]
      exact continuous_fam (ev G L) hevc
    show @Continuous _ _ _ (MorseSpace.topologicalSpace J f 1 Λ p q) ψ
    rw [htop]
    exact continuous_induced_rng.2 h
  haveI : T2Space (MorseSpace J f 1 Λ p q) :=
    ((ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo.proved E X M J f hM).1 1 Λ p q).1
  -- the range
  have hU : IsOpen {y : MorseSpace J f 1 Λ p q | y.image ⊆ V ×ˢ (univ : Set _)} := by
    have h := isOpen_sub (fun y : MorseSpace J f 1 Λ p q => y.image) (hV.prod isOpen_univ)
    rwa [← htop] at h
  have hrange : ∀ τ : StableTrajectories J f 1 Λ p q, ∀ k : Fin τ.1.k,
      τ.1.crit k.castSucc = p.1 → τ.1.crit k.succ = q.1 →
      (∀ l, l ≠ k → ∀ t, τ.1.u l t = τ.1.crit l.castSucc) →
      (∀ t1 : ℝ, (∀ t, τ.1.u k t = γ (t - t1)) → Quotient.mk _ τ ∈ range ψ) := by
    intro τ k k1 k2 k3 t1 ht1
    have key : ∀ b : unitInterval, τ.1.image = fam (ev G L) b → Quotient.mk _ τ ∈ range ψ := by
      intro b hb
      exact ⟨b, hinj _ _ ((hψi b).trans hb.symm)⟩
    rcases shape hL.flow hL.lbot hL.ltop τ.1 τ.2.1 k (hsrc τ).1 (hsrc τ).2 k1 k2 k3 t1 ht1 with
      ⟨a, h⟩ | h | h
    · exact key (point (-a)) (h.trans (fam_mid hG hLe a (point (-a)) rfl).symm)
    · exact key zeroI (h.trans (fam_zero hG hLe zeroI rfl).symm)
    · exact key oneI (h.trans (fam_one hG hLe oneI rfl).symm)
  have hxr : x ∈ range ψ := by
    rw [← hσ]
    refine hrange σ i hics hisc hico 0 fun t => ?_
    rw [sub_zero, hγ]
  have hrU : range ψ = {y : MorseSpace J f 1 Λ p q | y.image ⊆ V ×ˢ (univ : Set _)} := by
    apply Subset.antisymm
    · rintro _ ⟨b, rfl⟩ z hz
      rw [hψi] at hz
      obtain ⟨s, w, _, rfl⟩ := mem_fam.1 hz
      refine ⟨?_, mem_univ _⟩
      show G s ∈ V
      rw [hVdef]
      rcases cases_unit s with h0 | h0 | h0
      · rw [hG.zero s h0]
        exact Or.inl hc0.2.ne'
      · rw [hG.one s h0]
        exact Or.inl hc0.1.ne
      · rw [hG.mid s h0.1 h0.2]
        by_cases h : f (γ (logit s)) = f x0
        · right
          have e : logit s = 0 := hanti.injective (h.trans (congrArg f hx0))
          rw [e, ← hx0]
          exact hx0W
        · exact Or.inl h
    · intro y hy
      obtain ⟨τ, hτ⟩ : ∃ τ : StableTrajectories J f 1 Λ p q, Quotient.mk _ τ = y :=
        Quotient.inductionOn y fun a => ⟨a, rfl⟩
      subst hτ
      obtain ⟨k, knc, k1, k2, k3⟩ :=
        u_structure F hMS hdesc huniq hfix τ.1 (hsrc τ).1 (hsrc τ).2 hind
      have huc : Continuous fun t => f (τ.1.u k t) :=
        hf.continuous.comp
          (continuous_iff_continuousAt.2 fun s => (τ.1.flow k s).1.continuousAt)
      have a1 : Tendsto (fun t => f (τ.1.u k t)) atBot (𝓝 (f p.1)) := by
        have h := (τ.1.ends k).1
        rw [k1] at h
        exact (hf.continuous.tendsto _).comp h
      have a2 : Tendsto (fun t => f (τ.1.u k t)) atTop (𝓝 (f q.1)) := by
        have h := (τ.1.ends k).2
        rw [k2] at h
        exact (hf.continuous.tendsto _).comp h
      obtain ⟨u1, hu1⟩ := (a1.eventually_const_lt hc0.2).exists
      obtain ⟨u2, hu2⟩ := (a2.eventually_lt_const hc0.1).exists
      obtain ⟨t1, ht1⟩ : f x0 ∈ range fun t => f (τ.1.u k t) :=
        mem_range_of_exists_le_of_exists_ge huc ⟨u2, hu2.le⟩ ⟨u1, hu1.le⟩
      have ht1' : f (τ.1.u k t1) = f x0 := ht1
      have hmem : (τ.1.u k t1, τ.1.line.line k t1) ∈ τ.1.image := by
        rw [Topo.image_eq]
        exact Or.inl (mem_iUnion.2 ⟨k, t1, rfl⟩)
      have hZV : τ.1.u k t1 ∈ V := (hy hmem).1
      have hZW : τ.1.u k t1 ∈ W := by
        rw [hVdef] at hZV
        exact hZV.resolve_left fun h => h ht1'
      have hsh := descent_shift F hdesc huniq (τ.1.u k) (τ.1.flow k)
      have e : (fun t => F.act t (τ.1.u k t1)) = fun t => τ.1.u k (t1 - t) := by
        funext t
        rw [hsh (t1 - t) t1]
        unfold dflow
        congr 1
        ring
      have hZs : τ.1.u k t1 ∈ stable F p.1 := by
        show Tendsto (fun t => F.act t (τ.1.u k t1)) atTop (𝓝 p.1)
        rw [e]
        have h := (τ.1.ends k).1
        rw [k1] at h
        refine h.comp ?_
        exact tendsto_atBot_add_const_left _ t1 tendsto_neg_atTop_atBot
      have hZu : τ.1.u k t1 ∈ unstable F q.1 := by
        show Tendsto (fun t => F.act t (τ.1.u k t1)) atBot (𝓝 q.1)
        rw [e]
        have h := (τ.1.ends k).2
        rw [k2] at h
        refine h.comp ?_
        exact tendsto_atTop_add_const_left _ t1 tendsto_neg_atBot_atTop
      have hZ := hWx _ hZs hZu ht1' hZW
      refine hrange τ k k1 k2 k3 t1 fun t => ?_
      rw [hsh t t1, hZ, ← hflow]
  have hopen : IsOpenEmbedding ψ := by
    have hce := hψc.isClosedEmbedding hψinj
    exact ⟨hce.isEmbedding, hrU ▸ hU⟩
  -- the charts
  obtain ⟨b, hb⟩ := hxr
  have hQ : ∀ y : MorseSpace J f 1 Λ p q, y.faceDepth = 0 := fun y =>
    MorseSpace.faceDepth_eq_zero y le_rfl
  by_cases hb1 : (b : ℝ) < 1
  · have h := chart_of ψ hopen (fun y => y.pieces) (fun y => y.faceDepth) hQ hψk b hb1
    rwa [hb] at h
  · have hbe : (b : ℝ) = 1 := le_antisymm b.2.2 (not_lt.1 hb1)
    let sy : unitInterval ≃ₜ unitInterval :=
      { toFun := unitInterval.symm
        invFun := unitInterval.symm
        left_inv := unitInterval.symm_symm
        right_inv := unitInterval.symm_symm
        continuous_toFun := unitInterval.continuous_symm
        continuous_invFun := unitInterval.continuous_symm }
    have hP : ∀ c : unitInterval, (ψ (sy c)).pieces =
        if (c : ℝ) = 0 ∨ (c : ℝ) = 1 then 2 else 1 := by
      intro c
      have e : (sy c : ℝ) = 1 - c := rfl
      rw [hψk, e]
      have : (1 - (c : ℝ) = 0 ∨ 1 - (c : ℝ) = 1) ↔ ((c : ℝ) = 0 ∨ (c : ℝ) = 1) := by
        rw [sub_eq_zero, eq_comm, sub_eq_self, or_comm]
      simp only [this]
    have h := chart_of (ψ ∘ sy) (hopen.comp sy.isOpenEmbedding) (fun y => y.pieces)
      (fun y => y.faceDepth) hQ hP (sy b) (by
        change 1 - (b : ℝ) < 1
        rw [hbe]
        norm_num)
    have e : (ψ ∘ sy) (sy b) = x := by
      rw [← hb]
      exact congrArg ψ (unitInterval.symm_symm b)
    rwa [e] at h

end ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Product

end
