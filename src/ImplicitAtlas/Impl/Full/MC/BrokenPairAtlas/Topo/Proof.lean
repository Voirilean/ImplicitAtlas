import ImplicitAtlas.Specs.Full.MC.WehrheimStatements
import ImplicitAtlas.Impl.Full.MC.BrokenMorseLines.Stability
import ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.Proof
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo.Basic

/-!
# Topology of the space of stable Morse trajectories

`MorseSpace` embeds into the compact subsets of `M × Δⁿ` with the Vietoris topology, so it is
Hausdorff and second countable. A stable trajectory is determined up to isomorphism by its image,
because `f + Σ cos(π λ)` strictly decreases along every nonconstant piece. For `n = 0` the class of
the one-piece trajectory through a noncritical point depends continuously on the point
(Weber, §3.2: finite time continuity and the energy estimate at the two ends).
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.MC

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

namespace ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo

attribute [local instance 2000] ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.t2_normed

/-! ### Vietoris topology on a family of compact sets -/

section Vietoris

variable {Y : Type} [TopologicalSpace Y] {S : Type} (ι : S → Set Y)

theorem isOpen_sub {U : Set Y} (hU : IsOpen U) :
    IsOpen[TopologicalSpace.induced ι (vietorisTopology Y)] {x | ι x ⊆ U} := by
  letI : TopologicalSpace (Set Y) := vietorisTopology Y
  exact isOpen_induced_iff.2
    ⟨{K | K ⊆ U}, TopologicalSpace.GenerateOpen.basic _ ⟨U, hU, Or.inl rfl⟩, rfl⟩

theorem isOpen_meet {U : Set Y} (hU : IsOpen U) :
    IsOpen[TopologicalSpace.induced ι (vietorisTopology Y)] {x | ι x ∩ U ≠ ∅} := by
  letI : TopologicalSpace (Set Y) := vietorisTopology Y
  exact isOpen_induced_iff.2
    ⟨{K | K ∩ U ≠ ∅}, TopologicalSpace.GenerateOpen.basic _ ⟨U, hU, Or.inr rfl⟩, rfl⟩

theorem t2_vietoris [T2Space Y] [CompactSpace Y] (hc : ∀ x, IsCompact (ι x))
    (hi : Function.Injective ι) :
    @T2Space S (TopologicalSpace.induced ι (vietorisTopology Y)) := by
  letI := TopologicalSpace.induced ι (vietorisTopology Y)
  refine ⟨fun x y h => ?_⟩
  have key : ∀ x y : S, ¬ ι x ⊆ ι y →
      ∃ u v : Set S, IsOpen u ∧ IsOpen v ∧ x ∈ u ∧ y ∈ v ∧ Disjoint u v := by
    intro x y hxy
    obtain ⟨a, ha, hay⟩ := not_subset.mp hxy
    obtain ⟨U, V, hU, hV, haU, hyV, hd⟩ :=
      normal_separation (isClosed_singleton (x := a)) (hc y).isClosed
        (disjoint_singleton_left.mpr hay)
    refine ⟨{x | ι x ∩ U ≠ ∅}, {x | ι x ⊆ V}, isOpen_meet ι hU, isOpen_sub ι hV, ?_, hyV, ?_⟩
    · exact nonempty_iff_ne_empty.mp ⟨a, ha, haU rfl⟩
    · rw [Set.disjoint_left]
      intro z h1 h2
      obtain ⟨b, hb, hbU⟩ := nonempty_iff_ne_empty.mpr h1
      exact Set.disjoint_left.mp hd hbU (h2 hb)
  by_cases hxy : ι x ⊆ ι y
  · have hyx : ¬ ι y ⊆ ι x := fun h' => h (hi (Subset.antisymm hxy h'))
    obtain ⟨u, v, hu, hv, hyu, hxv, hd⟩ := key y x hyx
    exact ⟨v, u, hv, hu, hxv, hyu, hd.symm⟩
  · exact key x y hxy

theorem secondCountable_vietoris [SecondCountableTopology Y] (hc : ∀ x, IsCompact (ι x)) :
    @SecondCountableTopology S (TopologicalSpace.induced ι (vietorisTopology Y)) := by
  letI := TopologicalSpace.induced ι (vietorisTopology Y)
  obtain ⟨B, hBc, _, hB⟩ := TopologicalSpace.exists_countable_basis Y
  let B' : Set (Set Y) := sUnion '' {s | s.Finite ∧ s ⊆ B}
  have hB'c : B'.Countable := (countable_setOf_finite_subset hBc).image _
  have hB'o : ∀ V ∈ B', IsOpen V := by
    rintro _ ⟨s, ⟨_, hs⟩, rfl⟩
    exact isOpen_sUnion fun t ht => hB.isOpen (hs ht)
  let C : Set (Set S) :=
    (fun V => {x | ι x ⊆ V}) '' B' ∪ (fun b => {x | ι x ∩ b ≠ ∅}) '' B
  refine ⟨⟨C, (hB'c.image _).union (hBc.image _), ?_⟩⟩
  apply le_antisymm
  · refine le_generateFrom fun s hs => ?_
    rcases hs with ⟨V, hV, rfl⟩ | ⟨b, hb, rfl⟩
    · exact isOpen_sub ι (hB'o V hV)
    · exact isOpen_meet ι (hB.isOpen hb)
  · show TopologicalSpace.generateFrom C ≤ TopologicalSpace.induced ι (vietorisTopology Y)
    unfold vietorisTopology
    rw [induced_generateFrom_eq]
    refine le_generateFrom ?_
    rintro _ ⟨s, ⟨U, hU, rfl | rfl⟩, rfl⟩
    · have e : ι ⁻¹' {K | K ⊆ U} = ⋃₀ {t | ∃ V ∈ B', V ⊆ U ∧ t = {x | ι x ⊆ V}} := by
        ext x
        constructor
        · intro hx
          have hcov : ι x ⊆ ⋃ b : {b : Set Y // b ∈ B ∧ b ⊆ U}, (b : Set Y) := by
            intro y hy
            obtain ⟨b, hb, hyb, hbU⟩ := hB.exists_subset_of_mem_open (hx hy) hU
            exact mem_iUnion.2 ⟨⟨b, hb, hbU⟩, hyb⟩
          obtain ⟨t, ht⟩ := (hc x).elim_finite_subcover
            (fun b : {b : Set Y // b ∈ B ∧ b ⊆ U} => (b : Set Y))
            (fun b => hB.isOpen b.2.1) hcov
          let s : Set (Set Y) := Subtype.val '' (t : Set {b : Set Y // b ∈ B ∧ b ⊆ U})
          have hsB : s ⊆ B := by
            rintro _ ⟨b, _, rfl⟩
            exact b.2.1
          refine ⟨{x | ι x ⊆ ⋃₀ s}, ⟨⋃₀ s, ⟨s, ⟨t.finite_toSet.image _, hsB⟩, rfl⟩, ?_, rfl⟩, ?_⟩
          · refine sUnion_subset ?_
            rintro _ ⟨b, _, rfl⟩
            exact b.2.2
          · intro y hy
            obtain ⟨b, hbt, hyb⟩ := mem_iUnion₂.1 (ht hy)
            exact ⟨b.1, ⟨b, hbt, rfl⟩, hyb⟩
        · rintro ⟨_, ⟨V, _, hVU, rfl⟩, hx⟩
          exact (show ι x ⊆ V from hx).trans hVU
      rw [e]
      refine @isOpen_sUnion _ (TopologicalSpace.generateFrom C) _ fun t ht => ?_
      obtain ⟨V, hV, _, rfl⟩ := ht
      exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨V, hV, rfl⟩)
    · have e : ι ⁻¹' {K | K ∩ U ≠ ∅} =
          ⋃₀ {t | ∃ b ∈ B, b ⊆ U ∧ t = {x | ι x ∩ b ≠ ∅}} := by
        ext x
        constructor
        · intro hx
          obtain ⟨y, hy, hyU⟩ := nonempty_iff_ne_empty.2 (show ι x ∩ U ≠ ∅ from hx)
          obtain ⟨b, hb, hyb, hbU⟩ := hB.exists_subset_of_mem_open hyU hU
          exact ⟨_, ⟨b, hb, hbU, rfl⟩, nonempty_iff_ne_empty.1 ⟨y, hy, hyb⟩⟩
        · rintro ⟨_, ⟨b, _, hbU, rfl⟩, hx⟩
          obtain ⟨y, hy, hyb⟩ := nonempty_iff_ne_empty.2 (show ι x ∩ b ≠ ∅ from hx)
          exact nonempty_iff_ne_empty.1 ⟨y, hy, hbU hyb⟩
      rw [e]
      refine @isOpen_sUnion _ (TopologicalSpace.generateFrom C) _ fun t ht => ?_
      obtain ⟨b, hb, _, rfl⟩ := ht
      exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨b, hb, rfl⟩)

end Vietoris

/-! ### Elementary facts -/

theorem isCompact_range_union {Y : Type} [TopologicalSpace Y] {g : ℝ → Y} (hg : Continuous g)
    {a b : Y} (ha : Tendsto g atBot (𝓝 a)) (hb : Tendsto g atTop (𝓝 b)) :
    IsCompact (range g ∪ {a, b}) := by
  refine isCompact_of_finite_subcover fun U hUo hcov => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (Or.inr (Or.inl rfl)))
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov (Or.inr (Or.inr rfl)))
  obtain ⟨A, hA⟩ := eventually_atBot.mp (ha.eventually_mem ((hUo i).mem_nhds hi))
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hb.eventually_mem ((hUo j).mem_nhds hj))
  obtain ⟨t, ht⟩ := (isCompact_Icc.image hg : IsCompact (g '' Icc A B)).elim_finite_subcover U hUo
    ((image_subset_range _ _).trans (subset_union_left.trans hcov))
  classical
  refine ⟨insert i (insert j t), fun y hy => ?_⟩
  simp only [Finset.set_biUnion_insert]
  rcases hy with ⟨s, rfl⟩ | hy
  · by_cases h1 : s ≤ A
    · exact Or.inl (hA s h1)
    by_cases h2 : B ≤ s
    · exact Or.inr (Or.inl (hB s h2))
    exact Or.inr (Or.inr (ht ⟨s, ⟨(not_le.1 h1).le, (not_le.1 h2).le⟩, rfl⟩))
  · rcases hy with hy | hy
    · rw [hy]; exact Or.inl hi
    · rw [mem_singleton_iff.1 hy]; exact Or.inr (Or.inl hj)

theorem scalar_unique {g h : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt g (Real.pi * Real.sin (Real.pi * g t)) t)
    (hh : ∀ t, HasDerivAt h (Real.pi * Real.sin (Real.pi * h t)) t) (h0 : g 0 = h 0) : g = h := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => Real.pi * Real.sin (Real.pi * x))
      (Real.pi * (Real.cos (Real.pi * x) * Real.pi)) x := fun x => by
    simpa using (((hasDerivAt_id x).const_mul Real.pi).sin).const_mul Real.pi
  have hL : LipschitzWith (Real.toNNReal (Real.pi ^ 2))
      (fun x => Real.pi * Real.sin (Real.pi * x)) := by
    refine lipschitzWith_of_nnnorm_deriv_le (fun x => (hd x).differentiableAt) fun x => ?_
    rw [(hd x).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by positivity),
      Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos]
    have h1 := Real.abs_cos_le_one (Real.pi * x)
    have h2 := abs_nonneg (Real.cos (Real.pi * x))
    nlinarith [Real.pi_pos, mul_pos Real.pi_pos Real.pi_pos]
  set K : ℝ := Real.pi ^ 2 with hK
  have hbd : ∀ a b : ℝ, |Real.pi * Real.sin (Real.pi * a) - Real.pi * Real.sin (Real.pi * b)|
      ≤ K * |a - b| := by
    intro a b
    have h := hL.dist_le_mul a b
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at h
    exact h
  set d : ℝ → ℝ := fun t => (g t - h t) ^ 2 with hdd
  set d' : ℝ → ℝ := fun t => 2 * (g t - h t) *
    (Real.pi * Real.sin (Real.pi * g t) - Real.pi * Real.sin (Real.pi * h t)) with hd'
  have hder : ∀ t, HasDerivAt d (d' t) t := by
    intro t
    refine (((hg t).sub (hh t)).pow 2).congr_deriv ?_
    simp only [hd', Pi.sub_apply]
    ring
  have hbound : ∀ t, |d' t| ≤ 2 * K * d t := by
    intro t
    have h1 := hbd (g t) (h t)
    have h2 := abs_nonneg (g t - h t)
    calc |d' t| = 2 * |g t - h t| *
          |Real.pi * Real.sin (Real.pi * g t) - Real.pi * Real.sin (Real.pi * h t)| := by
          simp only [hd', abs_mul, abs_two]
      _ ≤ 2 * |g t - h t| * (K * |g t - h t|) := by
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * K * d t := by
          simp only [hdd]
          rw [← sq_abs (g t - h t)]
          ring
  have hd0 : d 0 = 0 := by simp [hdd, h0]
  have hnn : ∀ t, 0 ≤ d t := fun t => sq_nonneg _
  have hexp : ∀ c t : ℝ, HasDerivAt (fun r => Real.exp (c * r) * d r)
      (Real.exp (c * t) * (d' t + c * d t)) t := by
    intro c t
    have h1 := ((hasDerivAt_id t).const_mul c).exp
    refine (h1.mul (hder t)).congr_deriv ?_
    simp only [id_eq]
    ring
  have hfw : Antitone fun r => Real.exp (-(2 * K) * r) * d r := by
    refine antitone_of_hasDerivAt_nonpos (fun t => hexp (-(2 * K)) t) fun t => ?_
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have := (abs_le.1 (hbound t)).2
    linarith
  have hbw : Monotone fun r => Real.exp (2 * K * r) * d r := by
    refine monotone_of_hasDerivAt_nonneg (fun t => hexp (2 * K) t) fun t => ?_
    refine mul_nonneg (Real.exp_pos _).le ?_
    have := (abs_le.1 (hbound t)).1
    linarith
  funext t
  have hz : d t = 0 := by
    refine le_antisymm ?_ (hnn t)
    rcases le_total 0 t with ht | ht
    · have h1 := hfw ht
      simp only [mul_zero, Real.exp_zero, one_mul, hd0] at h1
      exact nonpos_of_mul_nonpos_right h1 (Real.exp_pos _)
    · have h1 := hbw ht
      simp only [mul_zero, Real.exp_zero, one_mul, hd0] at h1
      exact nonpos_of_mul_nonpos_right h1 (Real.exp_pos _)
  exact sub_eq_zero.1 (pow_eq_zero_iff (n := 2) two_ne_zero |>.1 hz)

/-- Uniqueness for the auxiliary simplex equation, up to translation. -/
theorem lam_unique {n : ℕ} (l1 l2 : ℝ → AN.FloerSimplex n)
    (h1 : ∀ s j, HasDerivAt (fun t => (l1 t).val j) (AN.FloerSimplex.velocity (l1 s).val j) s)
    (h2 : ∀ s j, HasDerivAt (fun t => (l2 t).val j) (AN.FloerSimplex.velocity (l2 s).val j) s)
    (t0 s0 : ℝ) (h : l1 t0 = l2 s0) (t : ℝ) : l1 t = l2 (t - t0 + s0) := by
  apply Subtype.ext
  funext j
  have e := scalar_unique (g := fun r => (l1 (r + t0)).val j) (h := fun r => (l2 (r + s0)).val j)
    (fun r => (h1 (r + t0) j).comp_add_const r t0) (fun r => (h2 (r + s0) j).comp_add_const r s0)
    (by simp only [zero_add]; rw [h])
  have e' := congrFun e (t - t0)
  simpa only [sub_add_cancel] using e'

theorem velocity_vertex (n : ℕ) (i : Fin (n + 1)) (j : Fin n) :
    AN.FloerSimplex.velocity (AN.FloerSimplex.vertex i).val j = 0 := by
  unfold AN.FloerSimplex.velocity AN.FloerSimplex.vertex
  dsimp only
  split_ifs <;> simp

instance compactSpace_floerSimplex (n : ℕ) : CompactSpace (AN.FloerSimplex n) := by
  refine isCompact_iff_compactSpace.1 ?_
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_ ?_
  · have e : AN.floerSimplex n =
        {x : Fin n → ℝ | Monotone x} ∩ ⋂ j : Fin n, {x | 0 ≤ x j} ∩ {x | x j ≤ 1} := by
      ext x
      simp only [AN.floerSimplex, mem_setOf_eq, mem_inter_iff, mem_iInter]
    have hm : IsClosed {x : Fin n → ℝ | Monotone x} := by
      have e' : {x : Fin n → ℝ | Monotone x} =
          ⋂ a : Fin n, ⋂ b : Fin n, ⋂ _h : a ≤ b, {x : Fin n → ℝ | x a ≤ x b} := by
        ext x
        simp only [mem_setOf_eq, mem_iInter]
        exact ⟨fun h a b hab => h hab, fun h a b hab => h a b hab⟩
      rw [e']
      exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply a) (continuous_apply b)
    rw [e]
    exact hm.inter (isClosed_iInter fun j =>
      (isClosed_le continuous_const (continuous_apply j)).inter
        (isClosed_le (continuous_apply j) continuous_const))
  · intro x hx j _
    exact hx.2 j

/-! ### The tail estimate for a flow with a Lyapunov function -/

theorem tail {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] (ψ : ℝ → X → X)
    (hψ : Continuous fun z : ℝ × X => ψ z.1 z.2) (h0 : ∀ x, ψ 0 x = x)
    (hadd : ∀ s t x, ψ (s + t) x = ψ s (ψ t x)) (L : X → ℝ) (hL : Continuous L)
    (hanti : ∀ x, Antitone fun t => L (ψ t x)) (C : Set X) (hC : C.Finite)
    (hrig : ∀ y, (∀ r, L (ψ r y) = L y) → y ∈ C) (q : X)
    {ι : Type} (l : Ultrafilter ι) (x : X) (xs : ι → X) (ts : ι → ℝ)
    (hx : Tendsto xs l (𝓝 x)) (ht : Tendsto ts l atTop)
    (hq : Tendsto (fun t => ψ t x) atTop (𝓝 q))
    (hqs : ∀ i, Tendsto (fun t => ψ t (xs i)) atTop (𝓝 q))
    (W : Set X) (hW : IsOpen W) (hqW : q ∈ W) :
    ∀ᶠ i in (l : Filter ι), ψ (ts i) (xs i) ∈ W := by
  by_contra hcon
  have hout : ∀ᶠ i in (l : Filter ι), ψ (ts i) (xs i) ∉ W := Ultrafilter.eventually_not.2 hcon
  obtain ⟨V, hV, hqV, hVc⟩ : ∃ V, IsOpen V ∧ q ∈ V ∧ closure V ⊆ W ∩ (C \ {q})ᶜ := by
    have hopen : IsOpen (W ∩ (C \ {q})ᶜ) :=
      hW.inter (hC.subset diff_subset).isClosed.isOpen_compl
    have hmem : q ∈ W ∩ (C \ {q})ᶜ := ⟨hqW, fun h => h.2 rfl⟩
    obtain ⟨V, hV1, hV2, hV3⟩ :=
      normal_exists_closure_subset (isClosed_singleton (x := q)) hopen (singleton_subset_iff.2 hmem)
    exact ⟨V, hV1, singleton_subset_iff.1 hV2, hV3⟩
  have hcontx : ∀ T : ℝ, Continuous fun z : X => ψ T z := fun T =>
    hψ.comp (continuous_const.prod_mk continuous_id)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hq.eventually_mem (hV.mem_nhds hqV))
  have hTV : ∀ᶠ i in (l : Filter ι), ψ T (xs i) ∈ V :=
    (((hcontx T).tendsto x).comp hx).eventually_mem (hV.mem_nhds (hT T le_rfl))
  have hex : ∀ᶠ i in (l : Filter ι), ∃ s, T ≤ s ∧ ψ s (xs i) ∈ frontier V := by
    filter_upwards [hTV, hout, ht.eventually_ge_atTop T] with i h1 h2 h3
    have hcont : Continuous fun s => ψ s (xs i) :=
      hψ.comp (continuous_id.prod_mk continuous_const)
    have hnc : ψ (ts i) (xs i) ∉ closure V := fun h => h2 (hVc h).1
    by_contra hno
    have hpre : IsPreconnected ((fun s => ψ s (xs i)) '' Icc T (ts i)) :=
      isPreconnected_Icc.image _ hcont.continuousOn
    have hsub : (fun s => ψ s (xs i)) '' Icc T (ts i) ⊆ V ∪ (closure V)ᶜ := by
      rintro _ ⟨s, hs, rfl⟩
      by_cases hc : ψ s (xs i) ∈ closure V
      · refine Or.inl ?_
        by_contra hv
        refine hno ⟨s, hs.1, ?_⟩
        rw [frontier, hV.interior_eq]
        exact ⟨hc, hv⟩
      · exact Or.inr hc
    obtain ⟨y, _, hy1, hy2⟩ := hpre V (closure V)ᶜ hV isClosed_closure.isOpen_compl hsub
      ⟨_, ⟨T, left_mem_Icc.2 h3, rfl⟩, h1⟩ ⟨_, ⟨ts i, right_mem_Icc.2 h3, rfl⟩, hnc⟩
    exact hy2 (subset_closure hy1)
  obtain ⟨ss, hss⟩ := Filter.skolem.1 hex
  have hfr : IsCompact (frontier V) := isClosed_frontier.isCompact
  have hmap : ↑(l.map fun i => ψ (ss i) (xs i)) ≤ 𝓟 (frontier V) :=
    le_principal_iff.2 (hss.mono fun i hi => hi.2)
  obtain ⟨y, hy, hly⟩ := hfr.ultrafilter_le_nhds _ hmap
  have hlim : Tendsto (fun i => ψ (ss i) (xs i)) l (𝓝 y) := hly
  have hssTop : Tendsto ss l atTop := by
    by_contra h
    rw [tendsto_atTop] at h
    obtain ⟨b, hb⟩ := not_forall.1 h
    have hmem : ∀ᶠ i in (l : Filter ι), ss i ∈ Icc T b := by
      filter_upwards [hss, Ultrafilter.eventually_not.2 hb] with i h1 h2 using
        ⟨h1.1, (not_le.1 h2).le⟩
    have hmap' : ↑(l.map ss) ≤ 𝓟 (Icc T b) := le_principal_iff.2 hmem
    obtain ⟨s, hs, hls⟩ := isCompact_Icc.ultrafilter_le_nhds _ hmap'
    have hls' : Tendsto ss l (𝓝 s) := hls
    have h2 : Tendsto (fun i => ψ (ss i) (xs i)) l (𝓝 (ψ s x)) :=
      (hψ.tendsto (s, x)).comp (hls'.prod_mk_nhds hx)
    have heq := tendsto_nhds_unique hlim h2
    have hyV : y ∈ V := heq ▸ hT s hs.1
    rw [frontier, hV.interior_eq] at hy
    exact hy.2 hyV
  have hlow : ∀ i τ, L q ≤ L (ψ τ (xs i)) := fun i τ =>
    (hanti (xs i)).le_of_tendsto ((hL.tendsto q).comp (hqs i)) τ
  have hlev : ∀ r, L (ψ r y) = L q := by
    intro r
    have h1 : Tendsto (fun i => L (ψ (r + ss i) (xs i))) l (𝓝 (L (ψ r y))) := by
      have h2 : Tendsto (fun i => ψ r (ψ (ss i) (xs i))) l (𝓝 (ψ r y)) :=
        ((hcontx r).tendsto y).comp hlim
      simp only [← hadd] at h2
      exact (hL.tendsto _).comp h2
    apply le_antisymm
    · have hM : ∀ M' : ℝ, L (ψ r y) ≤ L (ψ M' x) := by
        intro M'
        have h2 : Tendsto (fun i => L (ψ M' (xs i))) l (𝓝 (L (ψ M' x))) :=
          ((hL.comp (hcontx M')).tendsto x).comp hx
        refine le_of_tendsto_of_tendsto h1 h2 ?_
        filter_upwards [hssTop.eventually_ge_atTop (M' - r)] with i hi
        exact hanti (xs i) (by linarith)
      exact ge_of_tendsto' ((hL.tendsto q).comp hq) hM
    · exact ge_of_tendsto' h1 fun i => hlow i _
  have hyC : y ∈ C := hrig y fun r => by
    have h1 := hlev 0
    rw [h0] at h1
    rw [hlev r, h1]
  have hyV : y ∈ closure V := frontier_subset_closure hy
  have hyq : y = q := by
    by_contra hne
    exact (hVc hyV).2 ⟨hyC, hne⟩
  rw [hyq, frontier, hV.interior_eq] at hy
  exact hy.2 hqV

/-! ### Trajectories -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {M : GW.ClosedSymplectic E X} {J : CompatibleJ M} {f : X → ℝ} {n : ℕ} {Λ : Type}

theorem metric_nonneg (x : X) (v : TangentSpace 𝓘(ℝ, E) x) : 0 ≤ metric J x v v := by
  by_cases h : v = 0
  · subst h
    unfold metric
    simp
  · exact (metric_pos J x v h).le

theorem hasDerivAt_f (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (u : ℝ → X) (hu : descentLine J f u)
    (s : ℝ) : HasDerivAt (fun t => f (u t))
      (-(metric J (u s) (MC.gradient J f (u s)) (MC.gradient J f (u s)))) s := by
  obtain ⟨hd, he⟩ := hu s
  have hf' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (u s) :=
    (hf (u s)).mdifferentiableAt (by exact_mod_cast le_top)
  have hc := hf'.hasMFDerivAt.comp s hd.hasMFDerivAt
  have h1 := (hasMFDerivAt_iff_hasFDerivAt.1 hc).hasDerivAt
  refine h1.congr_deriv ?_
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (u s) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u s (1 : ℝ)) = _
  rw [he, map_neg]
  exact congrArg (fun a : ℝ => -a) (gradient_spec J f (u s) (MC.gradient J f (u s))).symm

/-- The image point of the `i`-th piece at time `t`. -/
def pm (σ : MorseTrajectory J f n Λ) (i : Fin σ.k) (t : ℝ) : X × AN.FloerSimplex n :=
  (σ.u i t, σ.line.line i t)

/-- The critical point over the `j`-th vertex. -/
def vtx (σ : MorseTrajectory J f n Λ) (j : Fin (σ.k + 1)) : X × AN.FloerSimplex n :=
  (σ.crit j, AN.FloerSimplex.vertex (σ.line.vertex j))

theorem image_eq (σ : MorseTrajectory J f n Λ) :
    σ.image = (⋃ i : Fin σ.k, range (pm σ i)) ∪ range (vtx σ) := rfl

/-- The Lyapunov function `f + Σ cos(π λ)`. -/
def lyap (f : X → ℝ) (y : X × AN.FloerSimplex n) : ℝ := f y.1 + AN.FloerSimplex.potential y.2.val

/-- A rest point of the product flow. -/
def Stat (J : CompatibleJ M) (f : X → ℝ) (y : X × AN.FloerSimplex n) : Prop :=
  MC.gradient J f y.1 = 0 ∧ ∀ j, AN.FloerSimplex.velocity y.2.val j = 0

theorem continuous_lyap (hf : Continuous f) : Continuous (lyap (n := n) f) := by
  have h1 : Continuous fun y : X × AN.FloerSimplex n => AN.FloerSimplex.potential y.2.val := by
    unfold AN.FloerSimplex.potential
    refine continuous_finset_sum _ fun i _ => ?_
    exact Real.continuous_cos.comp (continuous_const.mul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)))
  exact (hf.comp continuous_fst).add h1

theorem tendsto_pm_bot (σ : MorseTrajectory J f n Λ) (i : Fin σ.k) :
    Tendsto (pm σ i) atBot (𝓝 (vtx σ i.castSucc)) :=
  (σ.ends i).1.prod_mk_nhds (σ.line.leftLimit i)

theorem tendsto_pm_top (σ : MorseTrajectory J f n Λ) (i : Fin σ.k) :
    Tendsto (pm σ i) atTop (𝓝 (vtx σ i.succ)) :=
  (σ.ends i).2.prod_mk_nhds (σ.line.rightLimit i)

theorem continuous_pm (σ : MorseTrajectory J f n Λ) (i : Fin σ.k) : Continuous (pm σ i) := by
  have h1 : Continuous (σ.u i) :=
    continuous_iff_continuousAt.2 fun s => (σ.flow i s).1.continuousAt
  have h2 : Continuous (σ.line.line i) :=
    continuous_induced_rng.2 (σ.line.smooth i).continuous
  exact h1.prod_mk h2

theorem isCompact_image (σ : MorseTrajectory J f n Λ) : IsCompact σ.image := by
  have e : σ.image =
      (⋃ i : Fin σ.k, range (pm σ i) ∪ {vtx σ i.castSucc, vtx σ i.succ}) ∪ range (vtx σ) := by
    rw [image_eq]
    ext y
    constructor
    · rintro (hy | hy)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
        exact Or.inl (mem_iUnion.2 ⟨i, Or.inl hi⟩)
      · exact Or.inr hy
    · rintro (hy | hy)
      · obtain ⟨i, hi | hi | hi⟩ := mem_iUnion.1 hy
        · exact Or.inl (mem_iUnion.2 ⟨i, hi⟩)
        · exact Or.inr ⟨i.castSucc, hi.symm⟩
        · exact Or.inr ⟨i.succ, (mem_singleton_iff.1 hi).symm⟩
      · exact Or.inr hy
  rw [e]
  exact (isCompact_iUnion fun i => isCompact_range_union (continuous_pm σ i)
    (tendsto_pm_bot σ i) (tendsto_pm_top σ i)).union (finite_range _).isCompact

/-! ### The descending flow -/

variable (F : GradientFlow J f)

/-- The flow of `-∇f`. -/
def dflow (t : ℝ) (x : X) : X := F.act (-t) x

theorem dflow_zero (x : X) : dflow F 0 x = x := by
  unfold dflow
  rw [neg_zero, F.initial]

theorem dflow_add (s t : ℝ) (x : X) : dflow F (s + t) x = dflow F s (dflow F t x) := by
  unfold dflow
  rw [neg_add, F.compose]

theorem continuous_dflow : Continuous fun z : ℝ × X => dflow F z.1 z.2 :=
  F.smooth.continuous.comp (continuous_fst.neg.prod_mk continuous_snd)

variable (hdesc : ∀ u : ℝ → X, descentLine J f u ↔ gradientLine J f (fun t => u (-t)))
  (huniq : ∀ (F : GradientFlow J f) (u : ℝ → X), gradientLine J f u → ∀ t, F.act t (u 0) = u t)

include hdesc in
theorem dflow_descent (x : X) : descentLine J f (fun t => dflow F t x) := by
  refine (hdesc _).2 ?_
  have e : (fun t => dflow F (-t) x) = fun s => F.act s x := by
    funext t
    unfold dflow
    rw [neg_neg]
  rw [e]
  exact F.solves x

include hdesc huniq in
theorem descent_shift (w : ℝ → X) (hw : descentLine J f w) (t s : ℝ) :
    w t = dflow F (t - s) (w s) := by
  have h : ∀ r, w r = dflow F r (w 0) := by
    intro r
    have h1 := huniq F (fun t => w (-t)) ((hdesc w).1 hw) (-r)
    simp only [neg_zero, neg_neg] at h1
    exact h1.symm
  rw [h t, h s, ← dflow_add, sub_add_cancel]

variable (hcrit : ∀ x : X, x ∈ criticalLocus E f ↔ MC.gradient J f x = 0)
  (hfix : ∀ x ∈ criticalLocus E f, ∀ t, F.act t x = x)

include F hdesc huniq hcrit hfix in
theorem not_stat (σ : MorseTrajectory J f n Λ) (hs : Stable σ) (i : Fin σ.k) (t : ℝ) :
    ¬ Stat J f (pm σ i t) := by
  rintro ⟨hg, hv⟩
  refine (stable_iff_no_constant σ).1 hs i ⟨pm σ i t, fun s => Prod.ext ?_ ?_⟩
  · have hc : σ.u i t ∈ criticalLocus E f := (hcrit _).2 hg
    show σ.u i s = σ.u i t
    rw [descent_shift F hdesc huniq (σ.u i) (σ.flow i) s t]
    exact hfix _ hc _
  · show σ.line.line i s = σ.line.line i t
    exact lam_unique (σ.line.line i) (fun _ => σ.line.line i t) (σ.line.flow i)
      (fun r j => by
        have h0 : AN.FloerSimplex.velocity (σ.line.line i t).val j = 0 := hv j
        rw [h0]
        exact hasDerivAt_const _ _) t 0 rfl s

theorem hasDerivAt_lyap (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (σ : MorseTrajectory J f n Λ)
    (i : Fin σ.k) (s : ℝ) : HasDerivAt (fun t => lyap f (pm σ i t))
      (-(metric J (σ.u i s) (MC.gradient J f (σ.u i s)) (MC.gradient J f (σ.u i s))) +
        ∑ j, -(AN.FloerSimplex.velocity (σ.line.line i s).val j) ^ 2) s := by
  have h1 : HasDerivAt (fun t => ∑ j, Real.cos (Real.pi * (σ.line.line i t).val j))
      (∑ j, -(AN.FloerSimplex.velocity (σ.line.line i s).val j) ^ 2) s := by
    refine HasDerivAt.sum fun j _ => ?_
    refine (((σ.line.flow i s j).const_mul Real.pi).cos).congr_deriv ?_
    unfold AN.FloerSimplex.velocity
    ring
  exact (hasDerivAt_f hf (σ.u i) (σ.flow i) s).add h1

include F hdesc huniq hcrit hfix in
theorem strictAnti_lyap (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (σ : MorseTrajectory J f n Λ)
    (hs : Stable σ) (i : Fin σ.k) : StrictAnti fun t => lyap f (pm σ i t) := by
  refine strictAnti_of_hasDerivAt_neg (fun s => hasDerivAt_lyap hf σ i s) fun s => ?_
  have hm := metric_nonneg (J := J) (σ.u i s) (MC.gradient J f (σ.u i s))
  have hsum : ∑ j, -(AN.FloerSimplex.velocity (σ.line.line i s).val j) ^ 2 ≤ 0 :=
    Finset.sum_nonpos fun j _ => neg_nonpos.2 (sq_nonneg _)
  by_cases hg : MC.gradient J f (σ.u i s) = 0
  · have hex : ∃ j, AN.FloerSimplex.velocity (σ.line.line i s).val j ≠ 0 := by
      by_contra h
      refine not_stat F hdesc huniq hcrit hfix σ hs i s ⟨hg, fun j => ?_⟩
      by_contra hj
      exact h ⟨j, hj⟩
    obtain ⟨j, hj⟩ := hex
    have h1 : 0 < ∑ j, (AN.FloerSimplex.velocity (σ.line.line i s).val j) ^ 2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, by positivity⟩
    rw [Finset.sum_neg_distrib]
    linarith
  · have h1 := metric_pos J (σ.u i s) _ hg
    linarith

include F hdesc huniq hcrit hfix in
theorem lyap_between (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (σ : MorseTrajectory J f n Λ)
    (hs : Stable σ) (i : Fin σ.k) (t : ℝ) :
    lyap f (vtx σ i.succ) < lyap f (pm σ i t) ∧
      lyap f (pm σ i t) < lyap f (vtx σ i.castSucc) := by
  have h := strictAnti_lyap F hdesc huniq hcrit hfix hf σ hs i
  have hc := continuous_lyap (n := n) hf.continuous
  have ha : Tendsto (fun t => lyap f (pm σ i t)) atBot (𝓝 (lyap f (vtx σ i.castSucc))) :=
    (hc.tendsto _).comp (tendsto_pm_bot σ i)
  have hb : Tendsto (fun t => lyap f (pm σ i t)) atTop (𝓝 (lyap f (vtx σ i.succ))) :=
    (hc.tendsto _).comp (tendsto_pm_top σ i)
  exact ⟨lt_of_le_of_lt (h.antitone.le_of_tendsto hb (t + 1)) (h (by linarith)),
    lt_of_lt_of_le (h (show t - 1 < t by linarith)) (h.antitone.ge_of_tendsto ha (t - 1))⟩

include F hdesc huniq hcrit hfix in
theorem strictAnti_vtx (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (σ : MorseTrajectory J f n Λ)
    (hs : Stable σ) : StrictAnti fun j => lyap f (vtx σ j) := by
  refine Fin.strictAnti_iff_succ_lt.2 fun i => ?_
  have h := lyap_between F hdesc huniq hcrit hfix hf σ hs i 0
  exact h.1.trans h.2

include hcrit in
theorem stat_vtx (σ : MorseTrajectory J f n Λ) (j : Fin (σ.k + 1)) : Stat J f (vtx σ j) :=
  ⟨(hcrit _).1 (σ.critLocus j), fun i => velocity_vertex n _ i⟩

include F hdesc huniq hcrit hfix in
theorem stat_image (σ : MorseTrajectory J f n Λ) (hs : Stable σ) :
    {y | y ∈ σ.image ∧ Stat J f y} = range (vtx σ) := by
  ext y
  constructor
  · rintro ⟨hy, hst⟩
    rw [image_eq] at hy
    rcases hy with hy | hy
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
      exact absurd hst (not_stat F hdesc huniq hcrit hfix σ hs i t)
    · exact hy
  · rintro ⟨j, rfl⟩
    refine ⟨?_, stat_vtx hcrit σ j⟩
    rw [image_eq]
    exact Or.inr ⟨j, rfl⟩

include F hdesc huniq hcrit hfix in
theorem range_pm (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (σ : MorseTrajectory J f n Λ)
    (hs : Stable σ) (i : Fin σ.k) :
    range (pm σ i) = {y | y ∈ σ.image ∧ lyap f (vtx σ i.succ) < lyap f y ∧
      lyap f y < lyap f (vtx σ i.castSucc)} := by
  have hA := (strictAnti_vtx F hdesc huniq hcrit hfix hf σ hs).antitone
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨?_, lyap_between F hdesc huniq hcrit hfix hf σ hs i t⟩
    rw [image_eq]
    exact Or.inl (mem_iUnion.2 ⟨i, t, rfl⟩)
  · rintro ⟨hy, h1, h2⟩
    rw [image_eq] at hy
    rcases hy with hy | ⟨j, rfl⟩
    · obtain ⟨i', t, rfl⟩ := mem_iUnion.1 hy
      have h3 := lyap_between F hdesc huniq hcrit hfix hf σ hs i' t
      rcases lt_trichotomy i' i with h | h | h
      · have h4 := hA (Fin.succ_le_castSucc_iff.2 h)
        exact absurd h2 (not_lt.2 (h4.trans h3.1.le))
      · subst h
        exact ⟨t, rfl⟩
      · have h4 := hA (Fin.succ_le_castSucc_iff.2 h)
        exact absurd h1 (not_lt.2 (h3.2.le.trans h4))
    · rcases le_or_lt j i.castSucc with h | h
      · exact absurd h2 (not_lt.2 (hA h))
      · have h' : i.succ ≤ j := Fin.castSucc_lt_iff_succ_le.1 h
        exact absurd h1 (not_lt.2 (hA h'))

include F hdesc huniq hcrit hfix in
/-- A stable trajectory is determined up to isomorphism by its image. -/
theorem iso_of_image (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (σ τ : MorseTrajectory J f n Λ)
    (hσ : Stable σ) (hτ : Stable τ) (h : σ.image = τ.image) : TrajectoryIso σ τ := by
  have hAσ := strictAnti_vtx F hdesc huniq hcrit hfix hf σ hσ
  have hAτ := strictAnti_vtx F hdesc huniq hcrit hfix hf τ hτ
  have hr : range (vtx σ) = range (vtx τ) := by
    rw [← stat_image F hdesc huniq hcrit hfix σ hσ, ← stat_image F hdesc huniq hcrit hfix τ hτ, h]
  have hiσ : Function.Injective (vtx σ) := fun a b hab =>
    hAσ.injective (by simp only [hab])
  have hiτ : Function.Injective (vtx τ) := fun a b hab =>
    hAτ.injective (by simp only [hab])
  have hk : σ.k = τ.k := by
    have h1 : Nat.card (Fin (σ.k + 1)) = Nat.card (Fin (τ.k + 1)) := by
      rw [Nat.card_congr (Equiv.ofInjective _ hiσ), Nat.card_congr (Equiv.ofInjective _ hiτ), hr]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin] at h1
    omega
  have hk' : σ.k + 1 = τ.k + 1 := by rw [hk]
  let e : Fin (σ.k + 1) → X × AN.FloerSimplex n := fun j => vtx τ (Fin.cast hk' j)
  have he : StrictAnti fun j => lyap f (e j) := fun a b hab => hAτ (by simpa using hab)
  have hre : range e = range (vtx τ) := by
    refine Subset.antisymm (range_subset_iff.2 fun j => mem_range_self _) ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨Fin.cast hk'.symm j, by simp [e]⟩
  have hval : ∀ j, lyap f (vtx σ j) = lyap f (e j) := by
    classical
    let s : Finset ℝᵒᵈ := Finset.univ.image fun j => OrderDual.toDual (lyap f (vtx σ j))
    have hs : s.card = σ.k + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b hab =>
        hAσ.injective (OrderDual.toDual.injective hab)), Finset.card_univ, Fintype.card_fin]
    have h1 := Finset.orderEmbOfFin_unique hs
      (f := fun j => OrderDual.toDual (lyap f (vtx σ j)))
      (fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)) (fun a b hab => hAσ hab)
    have h2 := Finset.orderEmbOfFin_unique hs
      (f := fun j => OrderDual.toDual (lyap f (e j)))
      (fun j => by
        show OrderDual.toDual (lyap f (e j)) ∈ s
        have hm : e j ∈ range (vtx σ) := by
          rw [hr, ← hre]
          exact mem_range_self j
        obtain ⟨j', hj'⟩ := hm
        rw [← hj']
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j'))
      (fun a b hab => he hab)
    intro j
    exact OrderDual.toDual.injective ((congrFun h1 j).trans (congrFun h2 j).symm)
  have hv : ∀ j, e j = vtx σ j := by
    intro j
    have hm : vtx σ j ∈ range e := by
      rw [hre, ← hr]
      exact mem_range_self j
    obtain ⟨j', hj'⟩ := hm
    have : j' = j := he.injective (by
      show lyap f (e j') = lyap f (e j)
      rw [hj', hval j])
    rw [this] at hj'
    exact hj'
  refine ⟨hk, fun i => ?_⟩
  have hsucc : vtx τ (Fin.cast hk i).succ = vtx σ i.succ := hv i.succ
  have hcast : vtx τ (Fin.cast hk i).castSucc = vtx σ i.castSucc := hv i.castSucc
  have hrange : range (pm σ i) = range (pm τ (Fin.cast hk i)) := by
    rw [range_pm F hdesc huniq hcrit hfix hf σ hσ i,
      range_pm F hdesc huniq hcrit hfix hf τ hτ (Fin.cast hk i), hsucc, hcast, h]
  have h0 : pm σ i 0 ∈ range (pm τ (Fin.cast hk i)) := hrange ▸ mem_range_self 0
  obtain ⟨s0, hs0⟩ := h0
  have hu : τ.u (Fin.cast hk i) s0 = σ.u i 0 := congrArg Prod.fst hs0
  have hl : τ.line.line (Fin.cast hk i) s0 = σ.line.line i 0 := congrArg Prod.snd hs0
  refine ⟨s0, fun t => ⟨?_, ?_⟩⟩
  · have h1 := lam_unique (σ.line.line i) (τ.line.line (Fin.cast hk i)) (σ.line.flow i)
      (τ.line.flow (Fin.cast hk i)) 0 s0 hl.symm t
    simpa only [sub_zero] using h1
  · rw [descent_shift F hdesc huniq (σ.u i) (σ.flow i) t 0,
      descent_shift F hdesc huniq (τ.u (Fin.cast hk i)) (τ.flow _) (t + s0) s0, hu, sub_zero,
      add_sub_cancel_right]

/-! ### The quotient topology is the image topology -/

theorem topology_eq (p q : X × Λ) :
    MorseSpace.topologicalSpace J f n Λ p q =
      TopologicalSpace.induced (fun x : MorseSpace J f n Λ p q => x.image)
        (vietorisTopology (X × AN.FloerSimplex n)) := by
  letI : TopologicalSpace (Set (X × AN.FloerSimplex n)) := vietorisTopology (X × AN.FloerSimplex n)
  refine TopologicalSpace.ext_iff.2 fun s => ?_
  have hsurj : Function.Surjective
      (Quotient.mk (StableTrajectories.setoid J f n Λ p q)) := fun x =>
    Quotient.inductionOn x fun a => ⟨a, rfl⟩
  show IsOpen[StableTrajectories.topologicalSpace J f n Λ p q]
    (Quotient.mk (StableTrajectories.setoid J f n Λ p q) ⁻¹' s) ↔ _
  refine isOpen_induced_iff.trans (Iff.trans ?_ isOpen_induced_iff.symm)
  exact exists_congr fun t => and_congr_right fun _ =>
    ⟨fun h => hsurj.preimage_injective h, fun h => by rw [← h]; rfl⟩

/-! ### The statement -/

theorem proved :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (J : CompatibleJ M) (f : X → ℝ),
      IsMorse E f →
      (∀ (n : ℕ) (Λ : Type) (p q : X × Λ),
        T2Space (MorseSpace J f n Λ p q) ∧ SecondCountableTopology (MorseSpace J f n Λ p q)) ∧
      ∀ (Λ : Type) (p q : X × Λ) (Z : Type) [TopologicalSpace Z] (g : Z → X), Continuous g →
        (∀ z, g z ∉ criticalLocus E f) → ∀ h : Z → MorseSpace J f 0 Λ p q,
        (∀ z, (h z).pieces = 1 ∧ (g z, AN.FloerSimplex.vertex 0) ∈ (h z).image) →
          Continuous h := by
  intro E _ _ X _ _ M J f hf
  haveI := M.compact
  haveI := M.hausdorff
  haveI := M.symp.manifold
  haveI := M.symp.finite
  haveI : SecondCountableTopology X := secondCountable_charted E X
  have hfs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f := hf.1
  have hex := ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.proved E X M
  obtain ⟨⟨F⟩, huniq, hdesc, hfixed⟩ := hex.1 J f hfs
  have hfin : (criticalLocus E f).Finite := hex.2.1 f hf
  have hcrit : ∀ x : X, x ∈ criticalLocus E f ↔ MC.gradient J f x = 0 := fun x =>
    ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.mem_criticalLocus_iff M J f hfs x
  have hfix : ∀ x ∈ criticalLocus E f, ∀ t, F.act t x = x := fun x hx => (hfixed F x).1 hx
  constructor
  · intro n Λ p q
    have hc : ∀ x : MorseSpace J f n Λ p q, IsCompact x.image := fun x =>
      Quotient.inductionOn x fun σ => isCompact_image σ.1
    have hi : Function.Injective fun x : MorseSpace J f n Λ p q => x.image := by
      intro x y
      refine Quotient.inductionOn₂ x y fun σ τ h => ?_
      exact Quotient.sound (iso_of_image F hdesc huniq hcrit hfix hfs σ.1 τ.1 σ.2.1 τ.2.1 h)
    constructor
    · have h := t2_vietoris (fun x : MorseSpace J f n Λ p q => x.image) hc hi
      rwa [← topology_eq] at h
    · have h := secondCountable_vietoris (fun x : MorseSpace J f n Λ p q => x.image) hc
      rwa [← topology_eq] at h
  intro Λ p q Z _ g hg hnc h hh
  set v : AN.FloerSimplex 0 := AN.FloerSimplex.vertex 0 with hv
  set S : Set X := {x | Tendsto (fun t => dflow F t x) atBot (𝓝 p.1) ∧
    Tendsto (fun t => dflow F t x) atTop (𝓝 q.1)} with hS
  let H : X → Set (X × AN.FloerSimplex 0) := fun x =>
    range (fun t => (dflow F t x, v)) ∪ {(p.1, v), (q.1, v)}
  have key : ∀ z, g z ∈ S ∧ (h z).image = H (g z) := by
    intro z
    obtain ⟨σ, hσ⟩ : ∃ σ : StableTrajectories J f 0 Λ p q, Quotient.mk _ σ = h z :=
      Quotient.inductionOn (h z) fun a => ⟨a, rfl⟩
    have hz := hh z
    rw [← hσ] at hz ⊢
    obtain ⟨hk, hmem⟩ := hz
    change σ.1.k = 1 at hk
    change (g z, v) ∈ σ.1.image at hmem
    change g z ∈ S ∧ σ.1.image = H (g z)
    let i0 : Fin σ.1.k := ⟨0, σ.1.positive⟩
    have hi0 : ∀ i : Fin σ.1.k, i = i0 := fun i =>
      Fin.ext (by have := i.isLt; show i.val = 0; omega)
    have hsrc : σ.1.crit i0.castSucc = p.1 := congrArg Prod.fst σ.2.2.1
    have htgt : σ.1.crit i0.succ = q.1 := by
      have e : i0.succ = Fin.last σ.1.k := Fin.ext (by show 0 + 1 = σ.1.k; omega)
      rw [e]
      exact congrArg Prod.fst σ.2.2.2
    have hj : ∀ j : Fin (σ.1.k + 1), σ.1.crit j = p.1 ∨ σ.1.crit j = q.1 := by
      intro j
      have hlt := j.isLt
      rcases Nat.eq_zero_or_pos j.val with h0 | h0
      · have e : j = i0.castSucc := Fin.ext h0
        exact Or.inl (e ▸ hsrc)
      · have e : j = i0.succ := Fin.ext (by show j.val = 0 + 1; omega)
        exact Or.inr (e ▸ htgt)
    have hlam : ∀ a : AN.FloerSimplex 0, a = v := fun a => Subsingleton.elim _ _
    obtain ⟨t0, ht0⟩ : ∃ t0, σ.1.u i0 t0 = g z := by
      rw [image_eq] at hmem
      rcases hmem with hm | ⟨j, hj'⟩
      · obtain ⟨i, t, ht⟩ := mem_iUnion.1 hm
        rw [hi0 i] at ht
        exact ⟨t, congrArg Prod.fst ht⟩
      · have e : σ.1.crit j = g z := congrArg Prod.fst hj'
        exact absurd (e ▸ σ.1.critLocus j) (hnc z)
    have hu : ∀ t, σ.1.u i0 t = dflow F (t - t0) (g z) := fun t => by
      rw [descent_shift F hdesc huniq (σ.1.u i0) (σ.1.flow i0) t t0, ht0]
    have hu' : ∀ t, dflow F t (g z) = σ.1.u i0 (t + t0) := fun t => by
      rw [hu, add_sub_cancel_right]
    have hgS : g z ∈ S := by
      constructor
      · have h1 := (σ.1.ends i0).1.comp (tendsto_add_const_atBot' t0)
        rw [hsrc] at h1
        exact h1.congr fun t => (hu' t).symm
      · have h1 := (σ.1.ends i0).2.comp (tendsto_add_const_atTop' t0)
        rw [htgt] at h1
        exact h1.congr fun t => (hu' t).symm
    refine ⟨hgS, ?_⟩
    rw [image_eq]
    ext y
    constructor
    · rintro (hy | ⟨j, rfl⟩)
      · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
        rw [hi0 i]
        refine Or.inl ⟨t - t0, ?_⟩
        exact Prod.ext (hu t).symm (hlam _).symm
      · refine Or.inr ?_
        rcases hj j with e | e
        · exact Or.inl (Prod.ext e (hlam _))
        · exact Or.inr (Prod.ext e (hlam _))
    · rintro (⟨t, rfl⟩ | hy)
      · refine Or.inl (mem_iUnion.2 ⟨i0, t + t0, ?_⟩)
        exact Prod.ext (hu' t).symm (hlam _)
      · rcases hy with hy | hy
        · rw [hy]
          exact Or.inr ⟨i0.castSucc, Prod.ext hsrc (hlam _)⟩
        · rw [mem_singleton_iff.1 hy]
          exact Or.inr ⟨i0.succ, Prod.ext htgt (hlam _)⟩
  -- openness in `S`
  have hcontx : ∀ t : ℝ, Continuous fun x : S => (dflow F t x.1, v) := fun t =>
    ((continuous_dflow F).comp (continuous_const.prod_mk continuous_subtype_val)).prod_mk
      continuous_const
  have hmeet : ∀ U : Set (X × AN.FloerSimplex 0), IsOpen U →
      IsOpen {x : S | H x.1 ∩ U ≠ ∅} := by
    intro U hU
    by_cases hend : (p.1, v) ∈ U ∨ (q.1, v) ∈ U
    · have e : {x : S | H x.1 ∩ U ≠ ∅} = univ := by
        refine eq_univ_of_forall fun x => nonempty_iff_ne_empty.1 ?_
        rcases hend with h1 | h1
        · exact ⟨_, Or.inr (Or.inl rfl), h1⟩
        · exact ⟨_, Or.inr (Or.inr rfl), h1⟩
      rw [e]
      exact isOpen_univ
    · have e : {x : S | H x.1 ∩ U ≠ ∅} = ⋃ t : ℝ, (fun x : S => (dflow F t x.1, v)) ⁻¹' U := by
        ext x
        constructor
        · intro hx
          obtain ⟨y, hy, hyU⟩ := nonempty_iff_ne_empty.2 (show H x.1 ∩ U ≠ ∅ from hx)
          rcases hy with ⟨t, rfl⟩ | hy
          · exact mem_iUnion.2 ⟨t, hyU⟩
          · exfalso
            rcases hy with hy | hy
            · exact hend (Or.inl (hy ▸ hyU))
            · exact hend (Or.inr (mem_singleton_iff.1 hy ▸ hyU))
        · intro hx
          obtain ⟨t, ht⟩ := mem_iUnion.1 hx
          exact nonempty_iff_ne_empty.1 ⟨_, Or.inl ⟨t, rfl⟩, ht⟩
      rw [e]
      exact isOpen_iUnion fun t => hU.preimage (hcontx t)
  have hsub : ∀ U : Set (X × AN.FloerSimplex 0), IsOpen U → IsOpen {x : S | H x.1 ⊆ U} := by
    intro U hU
    by_cases hend : (p.1, v) ∈ U ∧ (q.1, v) ∈ U
    swap
    · have e : {x : S | H x.1 ⊆ U} = ∅ := by
        refine eq_empty_of_forall_not_mem fun x hx => hend ?_
        exact ⟨hx (Or.inr (Or.inl rfl)), hx (Or.inr (Or.inr rfl))⟩
      rw [e]
      exact isOpen_empty
    have e : {x : S | H x.1 ⊆ U} = {x : S | ∀ t, (dflow F t x.1, v) ∈ U} := by
      ext x
      constructor
      · intro hx t
        exact hx (Or.inl ⟨t, rfl⟩)
      · intro hx y hy
        rcases hy with ⟨t, rfl⟩ | hy
        · exact hx t
        · rcases hy with hy | hy
          · rw [hy]; exact hend.1
          · rw [mem_singleton_iff.1 hy]; exact hend.2
    rw [e]
    refine isOpen_iff_ultrafilter.2 fun x hx l hl => ?_
    by_contra hcon
    have hbad : ∀ᶠ x' in (l : Filter S), ∃ t, (dflow F t x'.1, v) ∉ U :=
      (Ultrafilter.eventually_not.2 hcon).mono fun x' h' => not_forall.1 h'
    obtain ⟨ts, hts⟩ := Filter.skolem.1 hbad
    have hxs : Tendsto (fun x' : S => x'.1) l (𝓝 x.1) :=
      (continuous_subtype_val.tendsto x).mono_left hl
    set W : Set X := {y | (y, v) ∈ U} with hW
    have hWo : IsOpen W := hU.preimage (continuous_id.prod_mk continuous_const)
    have hrig : ∀ y : X, (∀ r, f (dflow F r y) = f y) → y ∈ criticalLocus E f := by
      intro y hy
      have h1 := hasDerivAt_f hfs (fun t => dflow F t y) (dflow_descent F hdesc y) 0
      have h2 : HasDerivAt (fun t => f (dflow F t y)) 0 0 := by
        have e' : (fun t => f (dflow F t y)) = fun _ => f y := funext hy
        rw [e']
        exact hasDerivAt_const _ _
      have h3 := h1.unique h2
      have e0 : dflow F 0 y = y := dflow_zero F y
      rw [e0] at h3
      refine (hcrit y).2 ?_
      by_contra hne
      have := metric_pos J y _ hne
      linarith
    have hanti : ∀ y : X, Antitone fun t => f (dflow F t y) := fun y =>
      antitone_of_hasDerivAt_nonpos
        (fun s => hasDerivAt_f hfs (fun t => dflow F t y) (dflow_descent F hdesc y) s)
        (fun s => neg_nonpos.2 (metric_nonneg _ _))
    by_cases htop : Tendsto ts l atTop
    · have h1 := tail (dflow F) (continuous_dflow F) (dflow_zero F) (dflow_add F) f
        hfs.continuous hanti (criticalLocus E f) hfin hrig q.1 l x.1 Subtype.val ts hxs htop
        x.2.2 (fun x' => x'.2.2) W hWo hend.2
      obtain ⟨x', h2, h3⟩ := (h1.and hts).exists
      exact h3 h2
    by_cases hbot : Tendsto ts l atBot
    · have hψ : Continuous fun z : ℝ × X => dflow F (-z.1) z.2 :=
        (continuous_dflow F).comp (continuous_fst.neg.prod_mk continuous_snd)
      have h1 := tail (fun t y => dflow F (-t) y) hψ (fun y => by simp only [neg_zero, dflow_zero])
        (fun s t y => by simp only [neg_add, dflow_add]) (fun y => -f y) hfs.continuous.neg
        (fun y a b hab => neg_le_neg (hanti y (neg_le_neg hab)))
        (criticalLocus E f) hfin
        (fun y hy => hrig y fun r => by
          have h' := hy (-r)
          simp only [neg_neg] at h'
          exact neg_injective h')
        p.1 l x.1 Subtype.val (fun x' => -ts x') hxs (tendsto_neg_atBot_atTop.comp hbot)
        (x.2.1.comp tendsto_neg_atTop_atBot)
        (fun x' => x'.2.1.comp tendsto_neg_atTop_atBot) W hWo hend.1
      obtain ⟨x', h2, h3⟩ := (h1.and hts).exists
      have h2' : dflow F (- -ts x') x'.1 ∈ W := h2
      rw [neg_neg] at h2'
      exact h3 h2'
    rw [tendsto_atTop] at htop
    rw [tendsto_atBot] at hbot
    obtain ⟨b, hb⟩ := not_forall.1 htop
    obtain ⟨a, ha⟩ := not_forall.1 hbot
    have hmem : ∀ᶠ x' in (l : Filter S), ts x' ∈ Icc a b := by
      filter_upwards [Ultrafilter.eventually_not.2 ha, Ultrafilter.eventually_not.2 hb] with x' h1 h2
        using ⟨(not_le.1 h1).le, (not_le.1 h2).le⟩
    have hmap : ↑(l.map ts) ≤ 𝓟 (Icc a b) := le_principal_iff.2 hmem
    obtain ⟨s, _, hls⟩ := isCompact_Icc.ultrafilter_le_nhds _ hmap
    have hls' : Tendsto ts l (𝓝 s) := hls
    have h1 : Tendsto (fun x' : S => dflow F (ts x') x'.1) l (𝓝 (dflow F s x.1)) :=
      ((continuous_dflow F).tendsto (s, x.1)).comp (hls'.prod_mk_nhds hxs)
    have h2 := h1.eventually_mem (hWo.mem_nhds (show dflow F s x.1 ∈ W from hx s))
    obtain ⟨x', h3, h4⟩ := (h2.and hts).exists
    exact h4 h3
  -- conclusion
  let gS : Z → S := fun z => ⟨g z, (key z).1⟩
  have hgS : Continuous gS := hg.subtype_mk _
  rw [topology_eq]
  refine continuous_induced_rng.2 (continuous_generateFrom_iff.2 ?_)
  rintro _ ⟨U, hU, rfl | rfl⟩
  · have e : ((fun x : MorseSpace J f 0 Λ p q => x.image) ∘ h) ⁻¹' {K | K ⊆ U} =
        gS ⁻¹' {x : S | H x.1 ⊆ U} := by
      ext z
      show (h z).image ⊆ U ↔ H (g z) ⊆ U
      rw [(key z).2]
    rw [e]
    exact (hsub U hU).preimage hgS
  · have e : ((fun x : MorseSpace J f 0 Λ p q => x.image) ∘ h) ⁻¹' {K | K ∩ U ≠ ∅} =
        gS ⁻¹' {x : S | H x.1 ∩ U ≠ ∅} := by
      ext z
      show (h z).image ∩ U ≠ ∅ ↔ H (g z) ∩ U ≠ ∅
      rw [(key z).2]
    rw [e]
    exact (hmeet U hU).preimage hgS

end ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo
