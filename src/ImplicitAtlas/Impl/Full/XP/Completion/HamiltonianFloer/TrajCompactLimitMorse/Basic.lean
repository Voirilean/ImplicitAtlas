import ImplicitAtlas.Specs.Full.HF.TrajCompactLimitSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitMorse.MorseFlow
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitMorse.Variation
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking.Collar

/-!
# Broken Morse Flow-Line Limit Extraction (`XT3_HF_TRAJ_COMPACT_LIMIT_MORSE`)

Proves `ImplicitAtlas.Full.HF.TrajCompactLimitSplit.TrajCompactLimitMorseStep`:
given a domain limit `Dom : FloerDomainLimit S` and no concentration of `floerActivityOn`
(`S.NoConcentration`), extracts a further subsequence `ψ₂` and a broken Morse flow line
`line : AN.FloerMorsePath n Dom.k` with compact-uniform convergence of shifted Morse paths,
punctured-point convergence, and marked/breaking-point convergence to the matching vertices.
-/

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Set Filter MeasureTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitMorse.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitMorse

section Helpers

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  {D : GraphMetric (GraphSpace X n)} {x : ℕ → FloerModuli σ γm γp}
  {S : FloerMarkedSeq D x} {A : DM.CurveCharts}

/-- Pure domain version of `neck_uniform`: sufficiently deep collars lie inside the `ε`-ball
around `atMark Dom j` in the universal curve, without requiring `FloerMorseLimit`. -/
private theorem neck_ball_uniform (dm : Genus0DMData D.curves A)
    (Dom : FloerDomainLimit S) (j : Fin (Dom.k + 1)) {ε : ℝ} (hε : 0 < ε) :
    letI := D.curves.points 0 (2 + S.r)
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ m in atTop,
      ∀ q : (S.rep (Dom.ψ₁ m)).1.2.tree.Preimage,
        Valid (S.rep (Dom.ψ₁ m)).1.2.tree q →
        DeepQ Dom m j R q →
        dist ((S.L (Dom.ψ₁ m)).point q) (atMark Dom j) < ε := by
  letI := D.curves.points 0 (2 + S.r)
  by_contra h
  push_neg at h
  have hchoose := fun i : ℕ => frequently_atTop.mp
    (not_eventually.mp (h ((i : ℝ) + 1) (by positivity))) i
  simp only [not_forall] at hchoose
  choose φ hφ q hq hd bad using hchoose
  have ht : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  obtain ⟨q₀, ψ, hψ, hz⟩ := point_cluster dm Dom (Dom.ψ₁_mono.tendsto_atTop.comp ht) q
  have hρ : Tendsto (φ ∘ ψ) atTop atTop := ht.comp hψ.tendsto_atTop
  have heq := identify_deep Dom j hρ (fun m => q (ψ m)) (fun m => hq (ψ m)) (by
    intro R
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop).eventually
      (eventually_ge_atTop R)] with m hm
    exact deep_weaken (hd (ψ m)) (by change R ≤ (ψ m : ℝ) at hm; linarith)) q₀ hz
  rw [heq] at hz
  obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.mp hz ε hε).exists
  exact bad (ψ m) hm

/-- Helper showing that `mainQ` at `(p, t, s)` satisfies `DeepQ` for `j = 0`. -/
private lemma deepQ_negEnd (Dom : FloerDomainLimit S) {m : ℕ}
    (ho : Ordered (Dom.pieceIdx m) (Dom.sShift m)) (R : ℝ)
    {p : Fin (S.rep (Dom.ψ₁ m)).1.1} {t : AN.AngleCircle} {s : ℝ}
    (h : p < Dom.pieceIdx m ⟨0, Dom.tree.one_le⟩ ∨
      (p = Dom.pieceIdx m ⟨0, Dom.tree.one_le⟩ ∧ s < Dom.sShift m ⟨0, Dom.tree.one_le⟩ - R)) :
    DeepQ Dom m 0 R (mainQ (S.rep (Dom.ψ₁ m)).1.2.tree p t s) := by
  set T := (S.rep (Dom.ψ₁ m)).1.2.tree
  unfold DeepQ
  dsimp only
  rw [show T.pieceOf (mainQ T p t s).1 = p from T.main_piece p, mainQ_coords T p t s]
  refine ⟨fun i hi => by exact absurd hi (Nat.not_lt_zero _), fun i _ => ?_⟩
  let i0 : Fin Dom.k := ⟨0, Dom.tree.one_le⟩
  have hi0 : i0 ≤ i := Nat.zero_le i.val
  have hpi : Dom.pieceIdx m i0 ≤ Dom.pieceIdx m i := Dom.pieceIdx_mono m hi0
  rcases h with hlt | ⟨rfl, hs⟩
  · refine ⟨hlt.le.trans hpi, fun he => ?_⟩
    exact absurd he.symm (hlt.trans_le hpi).ne
  · refine ⟨hpi, fun he => ?_⟩
    have hsh : Dom.sShift m i0 ≤ Dom.sShift m i := ho i0 i hi0 he.symm
    linarith

/-- Helper showing that `mainQ` at `(p, t, s)` satisfies `DeepQ` for `j = Fin.last Dom.k`. -/
private lemma deepQ_posEnd (Dom : FloerDomainLimit S) {m : ℕ}
    (ho : Ordered (Dom.pieceIdx m) (Dom.sShift m)) (R : ℝ)
    {p : Fin (S.rep (Dom.ψ₁ m)).1.1} {t : AN.AngleCircle} {s : ℝ}
    (h : Dom.pieceIdx m ⟨Dom.k - 1, by have := Dom.tree.one_le; omega⟩ < p ∨
      (p = Dom.pieceIdx m ⟨Dom.k - 1, by have := Dom.tree.one_le; omega⟩ ∧
        Dom.sShift m ⟨Dom.k - 1, by have := Dom.tree.one_le; omega⟩ + R < s)) :
    DeepQ Dom m (Fin.last Dom.k) R (mainQ (S.rep (Dom.ψ₁ m)).1.2.tree p t s) := by
  set T := (S.rep (Dom.ψ₁ m)).1.2.tree
  unfold DeepQ
  dsimp only
  rw [show T.pieceOf (mainQ T p t s).1 = p from T.main_piece p, mainQ_coords T p t s]
  refine ⟨fun i _ => ?_, fun i hi => by
    change Dom.k ≤ i.val at hi; omega⟩
  let ilast : Fin Dom.k := ⟨Dom.k - 1, by have := Dom.tree.one_le; omega⟩
  have hil : i ≤ ilast := by change i.val ≤ Dom.k - 1; omega
  have hpi : Dom.pieceIdx m i ≤ Dom.pieceIdx m ilast := Dom.pieceIdx_mono m hil
  rcases h with hlt | ⟨rfl, hs⟩
  · refine ⟨hpi.trans hlt.le, fun he => ?_⟩
    exact absurd he (lt_of_le_of_lt hpi hlt).ne
  · refine ⟨hpi, fun he => ?_⟩
    have hsh : Dom.sShift m i ≤ Dom.sShift m ilast := ho i ilast hil he
    linarith

/-- Helper showing that `mainQ` at `(p, t, s)` satisfies `DeepQ` for an interior node `i.succ`. -/
private lemma deepQ_interior (Dom : FloerDomainLimit S) {m : ℕ}
    (ho : Ordered (Dom.pieceIdx m) (Dom.sShift m))
    (i : Fin Dom.k) (hi : i.val + 1 < Dom.k) (R : ℝ)
    {p : Fin (S.rep (Dom.ψ₁ m)).1.1} {t : AN.AngleCircle} {s : ℝ}
    (hl : Dom.pieceIdx m i ≤ p ∧ (Dom.pieceIdx m i = p → Dom.sShift m i + R < s))
    (hr : p ≤ Dom.pieceIdx m ⟨i.val + 1, hi⟩ ∧
      (p = Dom.pieceIdx m ⟨i.val + 1, hi⟩ → s < Dom.sShift m ⟨i.val + 1, hi⟩ - R)) :
    DeepQ Dom m i.succ R (mainQ (S.rep (Dom.ψ₁ m)).1.2.tree p t s) := by
  set T := (S.rep (Dom.ψ₁ m)).1.2.tree
  unfold DeepQ
  dsimp only
  rw [show T.pieceOf (mainQ T p t s).1 = p from T.main_piece p, mainQ_coords T p t s]
  refine deep_of_adj (Dom.pieceIdx_mono m) ho i.succ R p s ?_ ?_
  · intro a ha
    have hai : a = i := Fin.ext (by change a.val + 1 = i.val + 1 at ha; omega)
    subst hai
    exact ⟨hl.1, fun he => by linarith [hl.2 he]⟩
  · intro a ha
    have hai : a = ⟨i.val + 1, hi⟩ := Fin.ext ha
    subst hai
    exact ⟨hr.1, fun he => by linarith [hr.2 he.symm]⟩

/-- Monotonicity of a sequence of vertices in `Fin (n + 1)` from adjacent steps. -/
private lemma monotone_fin_of_step {k : ℕ} {v : Fin (k + 1) → Fin (n + 1)}
    (hstep : ∀ i : Fin k, v i.castSucc ≤ v i.succ) : Monotone v := by
  intro a b hab
  have aux : ∀ d : ℕ, ∀ (a b : Fin (k + 1)), b.val = a.val + d → v a ≤ v b := by
    intro d
    induction d with
    | zero =>
      intro a b h
      have : a = b := Fin.ext (by omega)
      rw [this]
    | succ d ih =>
      intro a b h
      let c : Fin (k + 1) := ⟨a.val + d, by omega⟩
      let i : Fin k := ⟨a.val + d, by omega⟩
      have h1 : v a ≤ v c := ih a c rfl
      have h2 : c = i.castSucc := Fin.ext rfl
      have h3 : b = i.succ := Fin.ext (by change b.val = a.val + d + 1; omega)
      rw [h2] at h1
      rw [h3]
      exact h1.trans (hstep i)
  exact aux (b.val - a.val) a b (by change a.val ≤ b.val at hab; omega)

end Helpers

/-- Main theorem proving `TrajCompactLimitMorseStep`. -/
theorem proved : TrajCompactLimitMorseStep := by
  intro _hCont C A hDM _hCF E _ _ _ X _ _ M n σ γm γp D hD x S hNoConc Dom
  subst hD
  letI := D.curves.points 0 (2 + S.r)
  -- Step 1: Compactness of `Fin Dom.k → AN.FloerSimplex n` yields `ψ₂` and limit initial points `p_lim`.
  let pSeq : ℕ → Fin Dom.k → AN.FloerSimplex n := fun m i =>
    (S.rep (Dom.ψ₁ m)).1.2.line.line (Dom.pieceIdx m i) (Dom.sShift m i)
  obtain ⟨p_lim, ψ₂, hψ₂_mono, hp_tend⟩ := extract_simplex_subseq pSeq
  have hp_coord : ∀ (i : Fin Dom.k) (j : Fin n),
      Tendsto (fun m => (pSeq (ψ₂ m) i).val j) atTop (𝓝 ((p_lim i).val j)) := by
    intro i j
    exact (((continuous_apply j).comp continuous_subtype_val).comp (continuous_apply i)).continuousAt.tendsto.comp hp_tend
  -- Step 2: Compact-uniform convergence of shifted Morse paths to `morseFlow n · (p_lim i)`.
  have hline_tend : ∀ (i : Fin Dom.k) (K : Set ℝ), IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ m in atTop, ∀ s ∈ K, ∀ j : Fin n,
        |((S.rep (Dom.ψ₁ (ψ₂ m))).1.2.line.line (Dom.pieceIdx (ψ₂ m) i)
            (s + Dom.sShift (ψ₂ m) i)).val j - (morseFlow n s (p_lim i)).val j| < ε := by
    intro i K hK ε hε
    have hKprod : IsCompact (K ×ˢ Set.Icc (0 : ℝ) 1) := hK.prod isCompact_Icc
    have hcontOn : ContinuousOn (fun q : ℝ × ℝ => morseFlow1D q.1 q.2) (K ×ˢ Set.Icc (0 : ℝ) 1) :=
      contDiffOn_morseFlow1D.continuousOn.mono (Set.prod_mono (Set.subset_univ K) le_rfl)
    have huc := hKprod.uniformContinuousOn_of_continuous hcontOn
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    have hclose : ∀ᶠ m in atTop, ∀ j : Fin n,
        |(pSeq (ψ₂ m) i).val j - (p_lim i).val j| < δ := by
      refine eventually_all.mpr fun j => ?_
      exact (Metric.tendsto_nhds.mp (hp_coord i j) δ hδ_pos).mono fun m hm => by
        simpa [Real.dist_eq] using hm
    filter_upwards [hclose] with m hm s hs j
    rw [floerMorsePath_eq_morseFlow]
    change |morseFlow1D s ((pSeq (ψ₂ m) i).val j) - morseFlow1D s ((p_lim i).val j)| < ε
    rw [← Real.dist_eq]
    refine hδ (s, (pSeq (ψ₂ m) i).val j) ⟨hs, (pSeq (ψ₂ m) i).property.2 j⟩
      (s, (p_lim i).val j) ⟨hs, (p_lim i).property.2 j⟩ ?_
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
    exact hm j
  -- Step 3: Monotonicity of vertices across consecutive limit pieces: `rightVertex (p_lim i) ≤ leftVertex (p_lim i')`.
  have hmono_vert : ∀ (i : Fin Dom.k) (hi : i.val + 1 < Dom.k),
      rightVertex (p_lim i) ≤ leftVertex (p_lim ⟨i.val + 1, hi⟩) := by
    intro i hi
    let i' : Fin Dom.k := ⟨i.val + 1, hi⟩
    have hcoord_le : ∀ j : Fin n,
        (AN.FloerSimplex.vertex (rightVertex (p_lim i))).val j ≤
        (AN.FloerSimplex.vertex (leftVertex (p_lim i'))).val j := by
      intro j
      have hR_le : ∀ R : ℝ,
          (morseFlow n R (p_lim i)).val j ≤ (morseFlow n (-R) (p_lim i')).val j := by
        intro R
        have hev : ∀ᶠ m in atTop,
            ((S.rep (Dom.ψ₁ (ψ₂ m))).1.2.line.line (Dom.pieceIdx (ψ₂ m) i)
              (R + Dom.sShift (ψ₂ m) i)).val j ≤
            ((S.rep (Dom.ψ₁ (ψ₂ m))).1.2.line.line (Dom.pieceIdx (ψ₂ m) i')
              ((-R) + Dom.sShift (ψ₂ m) i')).val j := by
          filter_upwards [hψ₂_mono.tendsto_atTop.eventually (Dom.sShift_gap i hi (2 * R))] with m hgap
          refine floerMorsePath_mono_piece (S.rep (Dom.ψ₁ (ψ₂ m))).1.2.line
            (Dom.pieceIdx_mono (ψ₂ m) (show i ≤ i' from Nat.le_succ i.val)) (fun he => ?_) j
          linarith [hgap he]
        have ht1 : Tendsto (fun m =>
            ((S.rep (Dom.ψ₁ (ψ₂ m))).1.2.line.line (Dom.pieceIdx (ψ₂ m) i)
              (R + Dom.sShift (ψ₂ m) i)).val j) atTop (𝓝 ((morseFlow n R (p_lim i)).val j)) := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          filter_upwards [hline_tend i {R} isCompact_singleton ε hε] with m hm
          simpa [Real.dist_eq] using hm R rfl j
        have ht2 : Tendsto (fun m =>
            ((S.rep (Dom.ψ₁ (ψ₂ m))).1.2.line.line (Dom.pieceIdx (ψ₂ m) i')
              ((-R) + Dom.sShift (ψ₂ m) i')).val j) atTop (𝓝 ((morseFlow n (-R) (p_lim i')).val j)) := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          filter_upwards [hline_tend i' {-R} isCompact_singleton ε hε] with m hm
          simpa [Real.dist_eq] using hm (-R) rfl j
        exact le_of_tendsto_of_tendsto ht1 ht2 hev
      have ht_top : Tendsto (fun R : ℝ => (morseFlow n R (p_lim i)).val j) atTop
          (𝓝 ((AN.FloerSimplex.vertex (rightVertex (p_lim i))).val j)) :=
        ((continuous_apply j).comp continuous_subtype_val).continuousAt.tendsto.comp
          (morseFlow_tendsto_atTop (p_lim i))
      have ht_bot : Tendsto (fun R : ℝ => (morseFlow n (-R) (p_lim i')).val j) atTop
          (𝓝 ((AN.FloerSimplex.vertex (leftVertex (p_lim i'))).val j)) :=
        (((continuous_apply j).comp continuous_subtype_val).continuousAt.tendsto.comp
          (morseFlow_tendsto_atBot (p_lim i'))).comp tendsto_neg_atTop_atBot
      exact le_of_tendsto_of_tendsto ht_top ht_bot (Eventually.of_forall hR_le)
    have hsum := coordSum_mono hcoord_le
    rw [coordSum_vertex, coordSum_vertex] at hsum
    exact Nat.cast_le.mp hsum
  -- Step 4: No-concentration (`η = 1/2`) matches endpoints and interior breaking vertices.
  obtain ⟨δ, hδ_pos, hδ_nc⟩ := hNoConc (1 / 2) (by norm_num)
  have hnc_seq : ∀ᶠ m in atTop, ∀ z : DM.PointedClasses 0 (2 + S.r),
      morseVariationOn σ (S.rep (Dom.ψ₁ (ψ₂ m))).1.2.toData
        {q | dist ((S.L (Dom.ψ₁ (ψ₂ m))).point q) z < δ} ≤ ENNReal.ofReal (1 / 2) := by
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
        ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    filter_upwards [(Dom.ψ₁_mono.comp hψ₂_mono).tendsto_atTop.eventually hδ_nc] with m hm z
    rw [← hhalf]
    exact le_add_self.trans (hm z)
  have hcoordSum_tend : ∀ (i : Fin Dom.k) (s : ℝ),
      Tendsto (fun m => coordSum ((S.rep (Dom.ψ₁ (ψ₂ m))).1.2.line.line
        (Dom.pieceIdx (ψ₂ m) i) (s + Dom.sShift (ψ₂ m) i))) atTop
        (𝓝 (coordSum (morseFlow n s (p_lim i)))) := by
    intro i s
    unfold coordSum
    refine tendsto_finset_sum _ fun j _ => ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hline_tend i {s} isCompact_singleton ε hε] with m hm
    simpa [Real.dist_eq] using hm s rfl j
  -- 4a: Negative end `leftVertex (p_lim 0) = 0`.
  have hfirst_vert : leftVertex (p_lim ⟨0, Dom.tree.one_le⟩) = 0 := by
    obtain ⟨R, _, hR⟩ := neck_ball_uniform hDM Dom 0 hδ_pos
    let i0 : Fin Dom.k := ⟨0, Dom.tree.one_le⟩
    have hev : ∀ᶠ m in atTop,
        coordSum ((S.rep (Dom.ψ₁ (ψ₂ m))).1.2.line.line (Dom.pieceIdx (ψ₂ m) i0)
          ((-R) + Dom.sShift (ψ₂ m) i0)) ≤ 1 / 2 := by
      filter_upwards [hψ₂_mono.tendsto_atTop.eventually hR,
        hψ₂_mono.tendsto_atTop.eventually (ordered_eventually Dom), hnc_seq] with m hball hord hnc
      have hvar := morseVariationOn_ge_negEnd (S.rep (Dom.ψ₁ (ψ₂ m))).1.2.toData
        {q | dist ((S.L (Dom.ψ₁ (ψ₂ m))).point q) (atMark Dom 0) < δ}
        (Dom.pieceIdx (ψ₂ m) i0) ((-R) + Dom.sShift (ψ₂ m) i0) (fun p t _ s hs => by
          have hmem := hball (mainQ (S.rep (Dom.ψ₁ (ψ₂ m))).1.2.tree p (t : AN.AngleCircle) s)
            (mainQ_valid _ _ _ _)
            (deepQ_negEnd Dom hord R (by
              rcases hs with hlt | ⟨rfl, hlt⟩
              · exact Or.inl hlt
              · exact Or.inr ⟨rfl, by linarith⟩))
          exact hmem)
      exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp (hvar.trans (hnc (atMark Dom 0)))
    have hlim : coordSum (morseFlow n (-R) (p_lim i0)) ≤ 1 / 2 :=
      le_of_tendsto (hcoordSum_tend i0 (-R)) hev
    have hge : ((leftVertex (p_lim i0)).val : ℝ) ≤ coordSum (morseFlow n (-R) (p_lim i0)) := by
      rw [← coordSum_vertex]
      exact coordSum_mono fun j => vertex_left_le_morseFlow (p_lim i0) (-R) j
    have hval : (leftVertex (p_lim i0)).val = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ ((leftVertex (p_lim i0)).val : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
      linarith
    exact Fin.ext hval
  -- 4b: Positive end `rightVertex (p_lim (k-1)) = Fin.last n`.
  have hlast_vert : rightVertex (p_lim ⟨Dom.k - 1, by have := Dom.tree.one_le; omega⟩) = Fin.last n := by
    obtain ⟨R, _, hR⟩ := neck_ball_uniform hDM Dom (Fin.last Dom.k) hδ_pos
    let ilast : Fin Dom.k := ⟨Dom.k - 1, by have := Dom.tree.one_le; omega⟩
    have hev : ∀ᶠ m in atTop,
        (n : ℝ) - coordSum ((S.rep (Dom.ψ₁ (ψ₂ m))).1.2.line.line (Dom.pieceIdx (ψ₂ m) ilast)
          (R + Dom.sShift (ψ₂ m) ilast)) ≤ 1 / 2 := by
      filter_upwards [hψ₂_mono.tendsto_atTop.eventually hR,
        hψ₂_mono.tendsto_atTop.eventually (ordered_eventually Dom), hnc_seq] with m hball hord hnc
      have hvar := morseVariationOn_ge_posEnd (S.rep (Dom.ψ₁ (ψ₂ m))).1.2.toData
        {q | dist ((S.L (Dom.ψ₁ (ψ₂ m))).point q) (atMark Dom (Fin.last Dom.k)) < δ}
        (Dom.pieceIdx (ψ₂ m) ilast) (R + Dom.sShift (ψ₂ m) ilast) (fun p t _ s hs => by
          have hmem := hball (mainQ (S.rep (Dom.ψ₁ (ψ₂ m))).1.2.tree p (t : AN.AngleCircle) s)
            (mainQ_valid _ _ _ _)
            (deepQ_posEnd Dom hord R (by
              rcases hs with hlt | ⟨rfl, hlt⟩
              · exact Or.inl hlt
              · exact Or.inr ⟨rfl, by linarith⟩))
          exact hmem)
      exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp (hvar.trans (hnc (atMark Dom (Fin.last Dom.k))))
    have hlim : (n : ℝ) - coordSum (morseFlow n R (p_lim ilast)) ≤ 1 / 2 :=
      le_of_tendsto (tendsto_const_nhds.sub (hcoordSum_tend ilast R)) hev
    have hle : coordSum (morseFlow n R (p_lim ilast)) ≤ ((rightVertex (p_lim ilast)).val : ℝ) := by
      rw [← coordSum_vertex]
      exact coordSum_mono fun j => morseFlow_le_vertex_right (p_lim ilast) R j
    have hval : (rightVertex (p_lim ilast)).val = n := by
      have hlt := (rightVertex (p_lim ilast)).isLt
      by_contra hne
      have h1 : ((rightVertex (p_lim ilast)).val : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast (show (rightVertex (p_lim ilast)).val + 1 ≤ n by omega)
      linarith
    exact Fin.ext hval
  -- 4c: Interior breaking nodes `rightVertex (p_lim i) = leftVertex (p_lim (i+1))`.
  have hmatch_vert : ∀ (i : Fin Dom.k) (hi : i.val + 1 < Dom.k),
      rightVertex (p_lim i) = leftVertex (p_lim ⟨i.val + 1, hi⟩) := by
    intro i hi
    let i' : Fin Dom.k := ⟨i.val + 1, hi⟩
    obtain ⟨R, _, hR⟩ := neck_ball_uniform hDM Dom i.succ hδ_pos
    have hev : ∀ᶠ m in atTop,
        coordSum ((S.rep (Dom.ψ₁ (ψ₂ m))).1.2.line.line (Dom.pieceIdx (ψ₂ m) i')
          ((-R) + Dom.sShift (ψ₂ m) i')) -
        coordSum ((S.rep (Dom.ψ₁ (ψ₂ m))).1.2.line.line (Dom.pieceIdx (ψ₂ m) i)
          (R + Dom.sShift (ψ₂ m) i)) ≤ 1 / 2 := by
      filter_upwards [hψ₂_mono.tendsto_atTop.eventually hR,
        hψ₂_mono.tendsto_atTop.eventually (ordered_eventually Dom),
        hψ₂_mono.tendsto_atTop.eventually (Dom.sShift_gap i hi (2 * R)),
        hnc_seq] with m hball hord hgap hnc
      have hvar := morseVariationOn_ge_between (S.rep (Dom.ψ₁ (ψ₂ m))).1.2.toData
        {q | dist ((S.L (Dom.ψ₁ (ψ₂ m))).point q) (atMark Dom i.succ) < δ}
        (Dom.pieceIdx (ψ₂ m) i) (Dom.pieceIdx (ψ₂ m) i')
        (R + Dom.sShift (ψ₂ m) i) ((-R) + Dom.sShift (ψ₂ m) i')
        (Dom.pieceIdx_mono (ψ₂ m) (show i ≤ i' from Nat.le_succ i.val))
        (fun he => by linarith [hgap he])
        (fun p t _ s hl hr => by
          have hmem := hball (mainQ (S.rep (Dom.ψ₁ (ψ₂ m))).1.2.tree p (t : AN.AngleCircle) s)
            (mainQ_valid _ _ _ _)
            (deepQ_interior Dom hord i hi R
              ⟨hl.1, fun he => by linarith [hl.2 he]⟩
              ⟨hr.1, fun he => by linarith [hr.2 he]⟩)
          exact hmem)
      exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp (hvar.trans (hnc (atMark Dom i.succ)))
    have hlim : coordSum (morseFlow n (-R) (p_lim i')) -
        coordSum (morseFlow n R (p_lim i)) ≤ 1 / 2 :=
      le_of_tendsto ((hcoordSum_tend i' (-R)).sub (hcoordSum_tend i R)) hev
    have hge : ((leftVertex (p_lim i')).val : ℝ) ≤ coordSum (morseFlow n (-R) (p_lim i')) := by
      rw [← coordSum_vertex]
      exact coordSum_mono fun j => vertex_left_le_morseFlow (p_lim i') (-R) j
    have hle : coordSum (morseFlow n R (p_lim i)) ≤ ((rightVertex (p_lim i)).val : ℝ) := by
      rw [← coordSum_vertex]
      exact coordSum_mono fun j => morseFlow_le_vertex_right (p_lim i) R j
    have hord_v := hmono_vert i hi
    apply le_antisymm hord_v
    change (leftVertex (p_lim i')).val ≤ (rightVertex (p_lim i)).val
    by_contra hlt
    push_neg at hlt
    have h1 : ((rightVertex (p_lim i)).val : ℝ) + 1 ≤ ((leftVertex (p_lim i')).val : ℝ) := by
      exact_mod_cast hlt
    linarith
  -- Step 5: Assemble `line : AN.FloerMorsePath n Dom.k`.
  let vert : Fin (Dom.k + 1) → Fin (n + 1) := fun j =>
    if h : j.val < Dom.k then leftVertex (p_lim ⟨j.val, h⟩)
    else rightVertex (p_lim ⟨Dom.k - 1, by have := Dom.tree.one_le; omega⟩)
  have hvert_castSucc : ∀ i : Fin Dom.k, vert i.castSucc = leftVertex (p_lim i) := by
    intro i; simp [vert, i.isLt]
  have hvert_succ : ∀ i : Fin Dom.k, vert i.succ = rightVertex (p_lim i) := by
    intro i
    dsimp [vert]
    split_ifs with h
    · exact (hmatch_vert i h).symm
    · have hi : i = ⟨Dom.k - 1, by have := Dom.tree.one_le; omega⟩ :=
        Fin.ext (by dsimp; have := i.isLt; change ¬ i.val + 1 < Dom.k at h; omega)
      rw [hi]
  let line : AN.FloerMorsePath n Dom.k :=
    { positive := Dom.tree.one_le
      vertex := vert
      first := by
        have hk0 : 0 < Dom.k := Dom.tree.one_le
        change vert ⟨0, by omega⟩ = 0
        simp [vert, hk0, hfirst_vert]
      last := by
        change vert (Fin.last Dom.k) = Fin.last n
        simp [vert, Fin.last, hlast_vert]
      ordered := monotone_fin_of_step fun i => by
        rw [hvert_castSucc, hvert_succ]
        exact leftVertex_le_rightVertex (p_lim i)
      line := fun i s => morseFlow n s (p_lim i)
      smooth := fun i => contDiff_morseFlow (p_lim i)
      flow := fun i s j => hasDerivAt_morseFlow (p_lim i) s j
      leftLimit := fun i => by
        rw [hvert_castSucc]
        exact morseFlow_tendsto_atBot (p_lim i)
      rightLimit := fun i => by
        rw [hvert_succ]
        exact morseFlow_tendsto_atTop (p_lim i) }
  -- Step 6: Package `FloerMorseLimit S Dom`.
  refine ⟨{
    ψ₂ := ψ₂
    ψ₂_mono := hψ₂_mono
    line := line
    line_tendsto := hline_tend
    punctured_morse_tendsto := by
      intro i q₀ hq₀ φ hφ q hdom hpt
      obtain ⟨hp_eq, -, hs_tend⟩ := Dom.punctured_tendsto_of_subseq hψ₂_mono.tendsto_atTop hφ
        i q₀ hq₀ q hdom hpt
      rw [tendsto_subtype_rng, tendsto_pi_nhds]
      intro j
      let s₀ := (Dom.tree.cylinder i q₀.1 q₀.2).2
      have harg_tend : Tendsto (fun m =>
          (((S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.cylinder
            ((S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.pieceOf (q m).1) (q m).1 (q m).2).2 -
            Dom.sShift (ψ₂ (φ m)) i, (pSeq (ψ₂ (φ m)) i).val j))
          atTop (𝓝 (s₀, (p_lim i).val j)) :=
        hs_tend.prod_mk_nhds ((hp_coord i j).comp hφ)
      have harg_within : Tendsto (fun m =>
          (((S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.cylinder
            ((S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.pieceOf (q m).1) (q m).1 (q m).2).2 -
            Dom.sShift (ψ₂ (φ m)) i, (pSeq (ψ₂ (φ m)) i).val j))
          atTop (𝓝[Set.univ ×ˢ Set.Icc (0 : ℝ) 1] (s₀, (p_lim i).val j)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg_tend
          (Eventually.of_forall fun m => ⟨Set.mem_univ _, (pSeq (ψ₂ (φ m)) i).property.2 j⟩)
      have hflow_tend := (contDiffOn_morseFlow1D.continuousOn.continuousWithinAt
        (show (s₀, (p_lim i).val j) ∈ Set.univ ×ˢ Set.Icc (0 : ℝ) 1 from
          ⟨Set.mem_univ s₀, (p_lim i).property.2 j⟩)).tendsto.comp harg_within
      refine hflow_tend.congr' ?_
      filter_upwards [hp_eq] with m hm
      dsimp only [Function.comp_apply]
      have hsub := floerMorsePath_eq_morseFlow (S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.line
        (Dom.pieceIdx (ψ₂ (φ m)) i) (Dom.sShift (ψ₂ (φ m)) i)
        (((S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.cylinder
          ((S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.pieceOf (q m).1) (q m).1 (q m).2).2 -
          Dom.sShift (ψ₂ (φ m)) i) j
      rw [sub_add_cancel] at hsub
      change (morseFlow n _ (pSeq (ψ₂ (φ m)) i)).val j = _
      dsimp only [pSeq]
      rw [← hsub]
      exact congrArg (fun p => ((S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.line.line p _).val j) hm.symm
    markPoint_morse_tendsto := by
      intro j φ hφ q hdom hpt
      rw [tendsto_subtype_rng, tendsto_pi_nhds]
      intro r
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hlower : ∀ᶠ m in atTop,
          (AN.FloerSimplex.vertex (line.vertex j)).val r - ε <
          ((S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.line.line
            ((S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.pieceOf (q m).1)
            ((S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.cylinder
              ((S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.pieceOf (q m).1) (q m).1 (q m).2).2).val r := by
        by_cases hj0 : j = 0
        · subst hj0
          rw [line.first]
          refine Eventually.of_forall fun m => ?_
          have h0 : (AN.FloerSimplex.vertex (0 : Fin (n + 1))).val r = 0 := by
            simp [AN.FloerSimplex.vertex, Nat.not_le.mpr r.isLt]
          rw [h0]
          have hnn := ((S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.line.line
            ((S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.pieceOf (q m).1)
            ((S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.cylinder
              ((S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.pieceOf (q m).1) (q m).1 (q m).2).2).property.2 r
          linarith [hnn.1]
        · let i : Fin Dom.k := ⟨j.val - 1, by omega⟩
          have hj_eq : j = i.succ := Fin.ext (by
            have : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
            dsimp [i]; omega)
          have ht_r : Tendsto (fun s => (line.line i s).val r) atTop
              (𝓝 ((AN.FloerSimplex.vertex (line.vertex i.succ)).val r)) :=
            ((continuous_apply r).comp continuous_subtype_val).continuousAt.tendsto.comp
              (line.rightLimit i)
          obtain ⟨R, hR_val⟩ := (ht_r.eventually (Ioi_mem_nhds
            (show (AN.FloerSimplex.vertex (line.vertex i.succ)).val r - ε / 2 <
              (AN.FloerSimplex.vertex (line.vertex i.succ)).val r by linarith))).exists
          have hR_val' : (AN.FloerSimplex.vertex (line.vertex i.succ)).val r - ε / 2 <
              (morseFlow n R (p_lim i)).val r := hR_val
          have hdeep := deep_at_mark Dom j (hψ₂_mono.tendsto_atTop.comp hφ) q hdom hpt R
          have hline := hφ.eventually (hline_tend i {R} isCompact_singleton (ε / 2) (by positivity))
          filter_upwards [hdeep, hline] with m hd hl
          dsimp only [Function.comp_apply, DeepQ, coords] at hd
          have hmono_m := floerMorsePath_mono_piece (S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.line
            (s := R + Dom.sShift (ψ₂ (φ m)) i)
            (t := ((S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.cylinder
              ((S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.pieceOf (q m).1) (q m).1 (q m).2).2)
            (hd.1 i (by rw [hj_eq]; exact Nat.lt_succ_self _)).1
            (fun he => by linarith [(hd.1 i (by rw [hj_eq]; exact Nat.lt_succ_self _)).2 he]) r
          have hl_r := abs_lt.mp (hl R rfl r)
          rw [hj_eq]
          linarith
      have hupper : ∀ᶠ m in atTop,
          ((S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.line.line
            ((S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.pieceOf (q m).1)
            ((S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.cylinder
              ((S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.pieceOf (q m).1) (q m).1 (q m).2).2).val r <
          (AN.FloerSimplex.vertex (line.vertex j)).val r + ε := by
        by_cases hjl : j = Fin.last Dom.k
        · subst hjl
          rw [line.last]
          refine Eventually.of_forall fun m => ?_
          have h1 : (AN.FloerSimplex.vertex (Fin.last n)).val r = 1 := by
            simp [AN.FloerSimplex.vertex, Fin.last]
          rw [h1]
          have hnn := ((S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.line.line
            ((S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.pieceOf (q m).1)
            ((S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.cylinder
              ((S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.pieceOf (q m).1) (q m).1 (q m).2).2).property.2 r
          linarith [hnn.2]
        · let i : Fin Dom.k := ⟨j.val, by
            have : j.val ≠ Dom.k := fun h => hjl (Fin.ext h)
            omega⟩
          have hj_eq : j = i.castSucc := Fin.ext rfl
          have ht_r : Tendsto (fun s => (line.line i s).val r) atBot
              (𝓝 ((AN.FloerSimplex.vertex (line.vertex i.castSucc)).val r)) :=
            ((continuous_apply r).comp continuous_subtype_val).continuousAt.tendsto.comp
              (line.leftLimit i)
          obtain ⟨R, hR_val⟩ := (ht_r.eventually (Iio_mem_nhds
            (show (AN.FloerSimplex.vertex (line.vertex i.castSucc)).val r <
              (AN.FloerSimplex.vertex (line.vertex i.castSucc)).val r + ε / 2 by linarith))).exists
          have hR_val' : (morseFlow n R (p_lim i)).val r <
              (AN.FloerSimplex.vertex (line.vertex i.castSucc)).val r + ε / 2 := hR_val
          have hdeep := deep_at_mark Dom j (hψ₂_mono.tendsto_atTop.comp hφ) q hdom hpt (-R)
          have hline := hφ.eventually (hline_tend i {R} isCompact_singleton (ε / 2) (by positivity))
          filter_upwards [hdeep, hline] with m hd hl
          dsimp only [Function.comp_apply, DeepQ, coords] at hd
          have hmono_m := floerMorsePath_mono_piece (S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.line
            (s := ((S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.cylinder
              ((S.rep (Dom.ψ₁ (ψ₂ (φ m)))).1.2.tree.pieceOf (q m).1) (q m).1 (q m).2).2)
            (t := R + Dom.sShift (ψ₂ (φ m)) i)
            (hd.2 i (by rw [hj_eq]; exact le_rfl)).1
            (fun he => by linarith [(hd.2 i (by rw [hj_eq]; exact le_rfl)).2 he.symm]) r
          have hl_r := abs_lt.mp (hl R rfl r)
          rw [hj_eq]
          linarith
      filter_upwards [hlower, hupper] with m h1 h2
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
  }⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitMorse.Basic
end
