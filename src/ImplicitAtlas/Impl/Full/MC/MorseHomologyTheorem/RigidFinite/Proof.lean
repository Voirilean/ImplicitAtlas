import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Neigh.Proof

/-!
# Finiteness of the rigid moduli space (index difference one)

Each class between critical points `a`, `b` with `ind a = ind b + 1` has a single piece, so it
meets the middle level of `f` in a point of the set `L` of points of `W^s(a) ∩ W^u(b)` on that
level.  `L` is closed (a limit of trajectories can only break at critical points of strictly
intermediate index) and discrete (orbits of index difference one are isolated), hence finite.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.MC
open ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo
open ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Neigh

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

namespace ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.RigidFinite

attribute [local instance 2000] ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.t2_normed

/-- A flow on a compact Hausdorff space with a Lyapunov function and finitely many rest points. -/
structure LyapFlow (X : Type) [TopologicalSpace X] where
  ψ : ℝ → X → X
  cont : Continuous fun z : ℝ × X => ψ z.1 z.2
  zero : ∀ x, ψ 0 x = x
  add : ∀ s t x, ψ (s + t) x = ψ s (ψ t x)
  g : X → ℝ
  g_cont : Continuous g
  anti : ∀ x, Antitone fun t => g (ψ t x)
  C : Set X
  fin : C.Finite
  strict : ∀ x ∉ C, StrictAnti fun t => g (ψ t x)

/-- First exit time of a curve from an open set. -/
theorem exit_time {X : Type} [TopologicalSpace X] (γ : ℝ → X) (hγ : Continuous γ) (V : Set X)
    (hV : IsOpen V) {a b : ℝ} (hab : a ≤ b) (ha : γ a ∈ V) (hb : γ b ∉ V) :
    ∃ s, a ≤ s ∧ γ s ∉ V ∧ γ s ∈ closure V ∧ ∀ t ∈ Ico a s, γ t ∈ V := by
  set S : Set ℝ := Icc a b ∩ γ ⁻¹' Vᶜ with hS
  have hcl : IsClosed S := isClosed_Icc.inter (hV.isClosed_compl.preimage hγ)
  have hbdd : BddBelow S := ⟨a, fun t ht => ht.1.1⟩
  have hmem : sInf S ∈ S := hcl.csInf_mem ⟨b, right_mem_Icc.2 hab, hb⟩ hbdd
  have hnot : γ (sInf S) ∉ V := hmem.2
  have hlt : a < sInf S := lt_of_le_of_ne hmem.1.1 fun h => hnot (by rw [← h]; exact ha)
  have hbefore : ∀ t ∈ Ico a (sInf S), γ t ∈ V := by
    intro t ht
    by_contra h
    exact absurd (csInf_le hbdd ⟨⟨ht.1, ht.2.le.trans hmem.1.2⟩, h⟩) (not_le.2 ht.2)
  refine ⟨sInf S, hlt.le, hnot, ?_, hbefore⟩
  have hs : sInf S ∈ closure (Ico a (sInf S)) := by
    rw [closure_Ico hlt.ne]
    exact right_mem_Icc.2 hlt.le
  exact map_mem_closure hγ hs hbefore

namespace LyapFlow

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] (Φ : LyapFlow X)

theorem cont_time (x : X) : Continuous fun t => Φ.ψ t x :=
  Φ.cont.comp (continuous_id.prod_mk continuous_const)

theorem cont_point (t : ℝ) : Continuous fun x => Φ.ψ t x :=
  Φ.cont.comp (continuous_const.prod_mk continuous_id)

/-- Limit points of an orbit at `+∞` are rest points. -/
theorem limit_mem (x y : X) (l : Filter ℝ) [l.NeBot] (hl : l ≤ atTop)
    (h : Tendsto (fun t => Φ.ψ t x) l (𝓝 y)) : y ∈ Φ.C := by
  have hbdd : BddBelow (range fun t => Φ.g (Φ.ψ t x)) := by
    obtain ⟨m, hm⟩ := (isCompact_range Φ.g_cont).bddBelow
    exact ⟨m, by rintro _ ⟨t, rfl⟩; exact hm ⟨_, rfl⟩⟩
  have hφ : Tendsto (fun t => Φ.g (Φ.ψ t x)) atTop (𝓝 (⨅ t, Φ.g (Φ.ψ t x))) :=
    tendsto_atTop_ciInf (Φ.anti x) hbdd
  have hy : Φ.g y = ⨅ t, Φ.g (Φ.ψ t x) :=
    tendsto_nhds_unique ((Φ.g_cont.tendsto y).comp h) (hφ.mono_left hl)
  by_contra hyC
  have h1 : Φ.g (Φ.ψ 1 y) = ⨅ t, Φ.g (Φ.ψ t x) := by
    have ha : Tendsto (fun t => Φ.ψ 1 (Φ.ψ t x)) l (𝓝 (Φ.ψ 1 y)) :=
      ((Φ.cont_point 1).tendsto y).comp h
    have hb : Tendsto (fun t : ℝ => Φ.g (Φ.ψ (1 + t) x)) l (𝓝 (⨅ t, Φ.g (Φ.ψ t x))) :=
      (hφ.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)).mono_left hl
    refine tendsto_nhds_unique ((Φ.g_cont.tendsto _).comp ha) (hb.congr fun t => ?_)
    show Φ.g (Φ.ψ (1 + t) x) = Φ.g (Φ.ψ 1 (Φ.ψ t x))
    rw [Φ.add]
  have h2 : Φ.g (Φ.ψ 1 y) < Φ.g (Φ.ψ 0 y) := Φ.strict y hyC zero_lt_one
  rw [Φ.zero, h1, hy] at h2
  exact lt_irrefl _ h2

theorem shrink (q : X) (W : Set X) (hW : IsOpen W) (hqW : q ∈ W) :
    ∃ V, IsOpen V ∧ q ∈ V ∧ closure V ⊆ W ∩ (Φ.C \ {q})ᶜ := by
  have hopen : IsOpen (W ∩ (Φ.C \ {q})ᶜ) :=
    hW.inter (Φ.fin.subset diff_subset).isClosed.isOpen_compl
  have hmem : q ∈ W ∩ (Φ.C \ {q})ᶜ := ⟨hqW, fun h => h.2 rfl⟩
  obtain ⟨V, hV1, hV2, hV3⟩ :=
    normal_exists_closure_subset (isClosed_singleton (x := q)) hopen (singleton_subset_iff.2 hmem)
  exact ⟨V, hV1, singleton_subset_iff.1 hV2, hV3⟩

/-- Every orbit converges to a rest point. -/
theorem forward (x : X) : ∃ q ∈ Φ.C, Tendsto (fun t => Φ.ψ t x) atTop (𝓝 q) := by
  let l : Ultrafilter ℝ := Ultrafilter.of atTop
  have hl : (l : Filter ℝ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨q, -, hq⟩ := isCompact_univ.ultrafilter_le_nhds (l.map fun t => Φ.ψ t x)
    (le_principal_iff.2 univ_mem)
  have hq' : Tendsto (fun t => Φ.ψ t x) l (𝓝 q) := hq
  have hqC := Φ.limit_mem x q l hl hq'
  refine ⟨q, hqC, ?_⟩
  rw [tendsto_nhds]
  intro W hW hqW
  by_contra hcon
  have hfreq : ∃ᶠ t in atTop, Φ.ψ t x ∉ W := not_eventually.1 hcon
  obtain ⟨V, hV, hqV, hVc⟩ := Φ.shrink q W hW hqW
  have hlate : ∀ T : ℝ, ∃ s, T ≤ s ∧ Φ.ψ s x ∈ closure V \ V := by
    intro T
    obtain ⟨t1, ht1, hT1⟩ := ((hq'.eventually_mem (hV.mem_nhds hqV)).and
      ((eventually_ge_atTop T).filter_mono hl)).exists
    obtain ⟨t2, ht2, h12⟩ := (hfreq.and_eventually (eventually_ge_atTop t1)).exists
    obtain ⟨s, hs, hsV, hscl, -⟩ := exit_time (fun t => Φ.ψ t x) (Φ.cont_time x) V hV h12 ht1
      (fun h => ht2 (hVc (subset_closure h)).1)
    exact ⟨s, hT1.trans hs, hscl, hsV⟩
  choose s hsT hsV using fun n : ℕ => hlate n
  let l2 : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl2 : (l2 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hs : Tendsto s l2 atTop :=
    (tendsto_atTop_mono hsT tendsto_natCast_atTop_atTop).mono_left hl2
  have hfr : IsClosed (closure V \ V) := isClosed_closure.sdiff hV
  obtain ⟨z, hz, hlz⟩ := hfr.isCompact.ultrafilter_le_nhds (l2.map fun n => Φ.ψ (s n) x)
    (le_principal_iff.2 (show ∀ᶠ n in (l2 : Filter ℕ), Φ.ψ (s n) x ∈ closure V \ V from
      Eventually.of_forall hsV))
  have hlz' : Tendsto (fun n => Φ.ψ (s n) x) l2 (𝓝 z) := hlz
  have hzC : z ∈ Φ.C := Φ.limit_mem x z (map s l2) hs (tendsto_map'_iff.2 hlz')
  have hzq : z = q := by
    by_contra h
    exact (hVc hz.1).2 ⟨hzC, h⟩
  exact hz.2 (by rw [hzq]; exact hqV)

/-- The time-reversed flow. -/
def reverse : LyapFlow X where
  ψ t x := Φ.ψ (-t) x
  cont := Φ.cont.comp ((continuous_neg.comp continuous_fst).prod_mk continuous_snd)
  zero x := by
    show Φ.ψ (-0) x = x
    rw [neg_zero, Φ.zero]
  add s t x := by
    show Φ.ψ (-(s + t)) x = Φ.ψ (-s) (Φ.ψ (-t) x)
    rw [neg_add, Φ.add]
  g x := -Φ.g x
  g_cont := Φ.g_cont.neg
  anti x := fun s t h => neg_le_neg (Φ.anti x (neg_le_neg h))
  C := Φ.C
  fin := Φ.fin
  strict x hx := fun s t h => neg_lt_neg (Φ.strict x hx (neg_lt_neg h))

theorem backward (x : X) : ∃ p ∈ Φ.C, Tendsto (fun t => Φ.ψ t x) atBot (𝓝 p) := by
  obtain ⟨p, hp, h⟩ := Φ.reverse.forward x
  refine ⟨p, hp, ?_⟩
  refine (h.comp tendsto_neg_atBot_atTop).congr fun t => ?_
  show Φ.ψ (- -t) x = Φ.ψ t x
  rw [neg_neg]

/-- A limit of orbits ending at `b` ends at `b` or at a rest point of larger index. -/
theorem breaking (ind : X → ℤ)
    (hdrop : ∀ z ∉ Φ.C, ∀ p ∈ Φ.C, ∀ q ∈ Φ.C, Tendsto (fun t => Φ.ψ t z) atBot (𝓝 p) →
      Tendsto (fun t => Φ.ψ t z) atTop (𝓝 q) → ind q < ind p)
    {ι : Type} (l : Ultrafilter ι) (b : X) (hb : b ∈ Φ.C) (x0 : X) (xs0 : ι → X) (q0 : X)
    (hx0 : Tendsto xs0 l (𝓝 x0))
    (hxs0 : ∀ᶠ i in (l : Filter ι), Tendsto (fun t => Φ.ψ t (xs0 i)) atTop (𝓝 b))
    (hq0 : Tendsto (fun t => Φ.ψ t x0) atTop (𝓝 q0)) : q0 = b ∨ ind b < ind q0 := by
  have key : ∀ n (x : X) (xs : ι → X) (q : X), Tendsto xs l (𝓝 x) →
      (∀ᶠ i in (l : Filter ι), Tendsto (fun t => Φ.ψ t (xs i)) atTop (𝓝 b)) →
      Tendsto (fun t => Φ.ψ t x) atTop (𝓝 q) → (Φ.C ∩ {c | Φ.g c ≤ Φ.g x}).ncard = n →
      q = b ∨ ind b < ind q := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x xs q hx hxs hq hn
      by_cases hqb : q = b
      · exact Or.inl hqb
      refine Or.inr ?_
      have hqC : q ∈ Φ.C := Φ.limit_mem x q atTop le_rfl hq
      obtain ⟨V, hV, hqV, hVc⟩ := Φ.shrink q univ isOpen_univ (mem_univ _)
      have hbV : b ∉ closure V := fun h => (hVc h).2 ⟨hb, fun e => hqb (Eq.symm e)⟩
      obtain ⟨T, hT⟩ := eventually_atTop.1 (hq.eventually_mem (hV.mem_nhds hqV))
      have hex : ∀ᶠ i in (l : Filter ι), ∃ s, T ≤ s ∧ Φ.ψ s (xs i) ∉ V ∧
          Φ.ψ s (xs i) ∈ closure V ∧ ∀ t ∈ Ico T s, Φ.ψ t (xs i) ∈ V := by
        have hTV : ∀ᶠ i in (l : Filter ι), Φ.ψ T (xs i) ∈ V :=
          (((Φ.cont_point T).tendsto x).comp hx).eventually_mem (hV.mem_nhds (hT T le_rfl))
        filter_upwards [hTV, hxs] with i h1 h2
        obtain ⟨t, ht, hTt⟩ := ((h2.eventually_mem
          (isClosed_closure.isOpen_compl.mem_nhds hbV)).and (eventually_ge_atTop T)).exists
        exact exit_time (fun t => Φ.ψ t (xs i)) (Φ.cont_time _) V hV hTt h1
          (fun h => ht (subset_closure h))
      obtain ⟨s, hs⟩ := Filter.skolem.1 hex
      have hsTop : Tendsto s l atTop := by
        by_contra h
        rw [tendsto_atTop] at h
        obtain ⟨R, hR⟩ := not_forall.1 h
        have hmem : ∀ᶠ i in (l : Filter ι), s i ∈ Icc T R := by
          filter_upwards [hs, Ultrafilter.eventually_not.2 hR] with i h1 h2 using
            ⟨h1.1, (not_le.1 h2).le⟩
        obtain ⟨r, hr, hlr⟩ := isCompact_Icc.ultrafilter_le_nhds (l.map s) (le_principal_iff.2 hmem)
        have hlr' : Tendsto s l (𝓝 r) := hlr
        have h2 : Tendsto (fun i => Φ.ψ (s i) (xs i)) l (𝓝 (Φ.ψ r x)) :=
          (Φ.cont.tendsto (r, x)).comp (hlr'.prod_mk_nhds hx)
        have h3 : Φ.ψ r x ∈ Vᶜ :=
          hV.isClosed_compl.mem_of_tendsto h2 (hs.mono fun i hi => hi.2.1)
        exact h3 (hT r hr.1)
      obtain ⟨y, hy, hly⟩ : ∃ y, y ∈ closure V ∩ Vᶜ ∧
          Tendsto (fun i => Φ.ψ (s i) (xs i)) l (𝓝 y) := by
        have hcl : IsClosed (closure V ∩ Vᶜ) := isClosed_closure.inter hV.isClosed_compl
        obtain ⟨y, hy, h⟩ := hcl.isCompact.ultrafilter_le_nhds (l.map fun i => Φ.ψ (s i) (xs i))
          (le_principal_iff.2 (show ∀ᶠ i in (l : Filter ι), Φ.ψ (s i) (xs i) ∈ closure V ∩ Vᶜ from
            hs.mono fun i hi => ⟨hi.2.2.1, hi.2.1⟩))
        exact ⟨y, hy, h⟩
      have hyC : y ∉ Φ.C := by
        intro h
        have e : y = q := by
          by_contra e
          exact (hVc hy.1).2 ⟨h, e⟩
        exact hy.2 (by rw [e]; exact hqV)
      have hback : ∀ τ : ℝ, 0 < τ → Φ.ψ (-τ) y ∈ closure V := by
        intro τ hτ
        have h1 : Tendsto (fun i => Φ.ψ (-τ + s i) (xs i)) l (𝓝 (Φ.ψ (-τ) y)) := by
          refine (((Φ.cont_point (-τ)).tendsto y).comp hly).congr fun i => ?_
          show Φ.ψ (-τ) (Φ.ψ (s i) (xs i)) = Φ.ψ (-τ + s i) (xs i)
          rw [Φ.add]
        refine isClosed_closure.mem_of_tendsto h1 ?_
        filter_upwards [hs, hsTop.eventually_ge_atTop (T + τ)] with i h2 h3
        exact subset_closure (h2.2.2.2 _ ⟨by linarith, by linarith⟩)
      obtain ⟨p, hpC, hp⟩ := Φ.backward y
      have hpq : p = q := by
        have hpV : p ∈ closure V := by
          refine isClosed_closure.mem_of_tendsto hp ?_
          filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
          have h := hback (-t) (neg_pos.2 ht)
          rwa [neg_neg] at h
        by_contra h
        exact (hVc hpV).2 ⟨hpC, h⟩
      rw [hpq] at hp
      obtain ⟨q', hq'C, hq'⟩ := Φ.forward y
      have hlt : ind q' < ind q := hdrop y hyC q hqC q' hq'C hp hq'
      have hgy : Φ.g y < Φ.g q := by
        have h1 : Φ.g (Φ.ψ (-1) y) ≤ Φ.g q := by
          refine ge_of_tendsto ((Φ.g_cont.tendsto q).comp hp) ?_
          filter_upwards [eventually_le_atBot (-1 : ℝ)] with t ht using Φ.anti y ht
        have h2 : Φ.g (Φ.ψ 0 y) < Φ.g (Φ.ψ (-1) y) := Φ.strict y hyC (by norm_num)
        rw [Φ.zero] at h2
        exact h2.trans_le h1
      have hgq : Φ.g q ≤ Φ.g x := by
        refine le_of_tendsto ((Φ.g_cont.tendsto q).comp hq) ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have h : Φ.g (Φ.ψ t x) ≤ Φ.g (Φ.ψ 0 x) := Φ.anti x ht
        rwa [Φ.zero] at h
      have hcard : (Φ.C ∩ {c | Φ.g c ≤ Φ.g y}).ncard < n := by
        rw [← hn]
        refine Set.ncard_lt_ncard
          ⟨fun c hc => ⟨hc.1, le_trans hc.2 (hgy.le.trans hgq)⟩, fun h => ?_⟩
          (Φ.fin.subset inter_subset_left)
        have h' : Φ.g q ≤ Φ.g y := (h ⟨hqC, hgq⟩).2
        exact absurd h' (not_le.2 hgy)
      have hys : ∀ᶠ i in (l : Filter ι),
          Tendsto (fun t => Φ.ψ t (Φ.ψ (s i) (xs i))) atTop (𝓝 b) := by
        filter_upwards [hxs] with i hi
        exact (hi.comp (tendsto_atTop_add_const_right _ (s i) tendsto_id)).congr
          fun t => Φ.add t (s i) (xs i)
      rcases ih _ hcard y (fun i => Φ.ψ (s i) (xs i)) q' hly hys hq' rfl with h | h
      · rw [← h]; exact hlt
      · exact h.trans hlt
  exact key _ x0 xs0 q0 hx0 hxs0 hq0 rfl

end LyapFlow

theorem proved :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (J : CompatibleJ M) (f : X → ℝ)
      (F : GradientFlow J f),
      IsMorseSmale F → ∀ (Λ : Type) (a b : X × Λ), a.1 ∈ criticalLocus E f →
      b.1 ∈ criticalLocus E f → morseIndex E f a.1 = morseIndex E f b.1 + 1 →
      CompactSpace (MorseSpace J f 0 Λ a b) ∧ DiscreteTopology (MorseSpace J f 0 Λ a b) := by
  intro E _ _ X _ _ M J f F hMS Λ a b ha hb hab
  haveI := M.compact
  haveI := M.hausdorff
  haveI := M.symp.manifold
  haveI := M.symp.finite
  haveI : SecondCountableTopology X := secondCountable_charted E X
  have hf : IsMorse E f := hMS.1
  have hfs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f := hf.1
  have hex := ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.proved E X M
  obtain ⟨_, huniq, hdesc, hfixed⟩ := hex.1 J f hfs
  have hfin : (criticalLocus E f).Finite := hex.2.1 f hf
  have hcrit : ∀ z : X, z ∈ criticalLocus E f ↔ MC.gradient J f z = 0 := fun z =>
    ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.mem_criticalLocus_iff M J f hfs z
  have hfix : ∀ z ∈ criticalLocus E f, ∀ t, F.act t z = z := fun z hz => (hfixed F z).1 hz
  haveI : T2Space (MorseSpace J f 0 Λ a b) :=
    ((ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo.proved E X M J f hf).1 0 Λ a b).1
  suffices hF : Finite (MorseSpace J f 0 Λ a b) by
    haveI := hF
    refine ⟨Finite.compactSpace, singletons_open_iff_discrete.1 fun y => ?_⟩
    have h := (Set.toFinite ({y}ᶜ : Set (MorseSpace J f 0 Λ a b))).isClosed.isOpen_compl
    rwa [compl_compl] at h
  by_cases hne : IsEmpty (MorseSpace J f 0 Λ a b)
  · exact Finite.of_injective (fun _ : MorseSpace J f 0 Λ a b => ()) fun x => (hne.false x).elim
  rw [not_isEmpty_iff] at hne
  obtain ⟨y0⟩ := hne
  have hstr : ∀ y : MorseSpace J f 0 Λ a b, ∃ σ : StableTrajectories J f 0 Λ a b,
      Quotient.mk (StableTrajectories.setoid J f 0 Λ a b) σ = y :=
    fun y => Quotient.inductionOn y fun σ => ⟨σ, rfl⟩
  have hpiece : ∀ σ : StableTrajectories J f 0 Λ a b, σ.1.k = 1 := by
    intro σ
    have h := index_chain F hdesc huniq hfix hMS σ.1 σ.2.1 σ.1.k (Nat.lt_succ_self _)
    have hsrc : σ.1.crit ⟨0, Nat.succ_pos _⟩ = a.1 := congrArg Prod.fst σ.2.2.1
    have htgt : σ.1.crit ⟨σ.1.k, Nat.lt_succ_self _⟩ = b.1 := congrArg Prod.fst σ.2.2.2
    rw [hsrc, htgt] at h
    have := σ.1.positive
    omega
  have hline : ∀ σ : StableTrajectories J f 0 Λ a b, ∃ w : ℝ → X, Line F a.1 b.1 w ∧
      ∀ t, w t ∈ pts (Quotient.mk (StableTrajectories.setoid J f 0 Λ a b) σ) := by
    intro σ
    have hk := hpiece σ
    let i0 : Fin σ.1.k := ⟨0, by omega⟩
    have hsrc : σ.1.crit i0.castSucc = a.1 := congrArg Prod.fst σ.2.2.1
    have htgt : σ.1.crit i0.succ = b.1 := by
      have e : i0.succ = Fin.last σ.1.k := Fin.ext (by show 0 + 1 = σ.1.k; omega)
      rw [e]
      exact congrArg Prod.fst σ.2.2.2
    have h := piece_line F hdesc huniq hfix σ.1 σ.2.1 i0
    rw [hsrc, htgt] at h
    exact ⟨σ.1.u i0, h, fun t => (mem_pts_mk σ _).2 (Or.inl ⟨i0, t, rfl⟩)⟩
  have hba : f b.1 < f a.1 := by
    obtain ⟨σ, -⟩ := hstr y0
    obtain ⟨w, hw, -⟩ := hline σ
    exact (hw.above F hdesc hcrit hfix hfs 0).trans (hw.below F hdesc hcrit hfix hfs 0)
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (f a.1 + f b.1) / 2 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Set X, L = {z | Tendsto (fun t => dflow F t z) atBot (𝓝 a.1) ∧
    Tendsto (fun t => dflow F t z) atTop (𝓝 b.1) ∧ f z = v} := ⟨_, rfl⟩
  have hLm : ∀ z, z ∈ L ↔ Tendsto (fun t => dflow F t z) atBot (𝓝 a.1) ∧
      Tendsto (fun t => dflow F t z) atTop (𝓝 b.1) ∧ f z = v := fun z => by rw [hL]; rfl
  have hst : ∀ c z : X, z ∈ stable F c ↔ Tendsto (fun t => dflow F t z) atBot (𝓝 c) := by
    intro c z
    constructor
    · intro h
      exact Tendsto.comp h tendsto_neg_atBot_atTop
    · intro h
      refine (h.comp tendsto_neg_atTop_atBot).congr fun t => ?_
      show F.act (- -t) z = F.act t z
      rw [neg_neg]
  have hun : ∀ c z : X, z ∈ unstable F c ↔ Tendsto (fun t => dflow F t z) atTop (𝓝 c) := by
    intro c z
    constructor
    · intro h
      exact Tendsto.comp h tendsto_neg_atTop_atBot
    · intro h
      refine (h.comp tendsto_neg_atBot_atTop).congr fun t => ?_
      show F.act (- -t) z = F.act t z
      rw [neg_neg]
  have hdrop : ∀ z ∉ criticalLocus E f, ∀ p ∈ criticalLocus E f, ∀ q ∈ criticalLocus E f,
      Tendsto (fun t => dflow F t z) atBot (𝓝 p) → Tendsto (fun t => dflow F t z) atTop (𝓝 q) →
      (morseIndex E f q : ℤ) < (morseIndex E f p : ℤ) := by
    intro z hz p hp q hq h1 h2
    exact_mod_cast (ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Slice.proved E X M J f F hMS p hp q hq z
      ((hst p z).2 h1) ((hun q z).2 h2) hz).1
  obtain ⟨Φ, hΦψ, hΦC⟩ : ∃ Φ : LyapFlow X, Φ.ψ = dflow F ∧ Φ.C = criticalLocus E f :=
    ⟨{ ψ := dflow F
       cont := continuous_dflow F
       zero := dflow_zero F
       add := dflow_add F
       g := f
       g_cont := hfs.continuous
       anti := anti_orbit F hdesc hfs
       C := criticalLocus E f
       fin := hfin
       strict := fun x hx => strictAnti_orbit F hdesc hcrit hfix hfs hx }, rfl, rfl⟩
  have hrψ : ∀ t z, Φ.reverse.ψ t z = dflow F (-t) z := fun t z => by
    show Φ.ψ (-t) z = dflow F (-t) z
    rw [hΦψ]
  have hdropΦ : ∀ z ∉ Φ.C, ∀ p ∈ Φ.C, ∀ q ∈ Φ.C, Tendsto (fun t => Φ.ψ t z) atBot (𝓝 p) →
      Tendsto (fun t => Φ.ψ t z) atTop (𝓝 q) →
      (morseIndex E f q : ℤ) < (morseIndex E f p : ℤ) := by
    rw [hΦψ, hΦC]
    exact hdrop
  have hdropR : ∀ z ∉ Φ.reverse.C, ∀ p ∈ Φ.reverse.C, ∀ q ∈ Φ.reverse.C,
      Tendsto (fun t => Φ.reverse.ψ t z) atBot (𝓝 p) →
      Tendsto (fun t => Φ.reverse.ψ t z) atTop (𝓝 q) →
      -(morseIndex E f q : ℤ) < -(morseIndex E f p : ℤ) := by
    intro z hz p hp q hq h1 h2
    have h1' : Tendsto (fun t => dflow F t z) atTop (𝓝 p) := by
      refine (h1.comp tendsto_neg_atTop_atBot).congr fun t => ?_
      show Φ.reverse.ψ (-t) z = dflow F t z
      rw [hrψ, neg_neg]
    have h2' : Tendsto (fun t => dflow F t z) atBot (𝓝 q) := by
      refine (h2.comp tendsto_neg_atBot_atTop).congr fun t => ?_
      show Φ.reverse.ψ (-t) z = dflow F t z
      rw [hrψ, neg_neg]
    have e : Φ.reverse.C = criticalLocus E f := hΦC
    rw [e] at hz hp hq
    exact neg_lt_neg (hdrop z hz q hq p hp h2' h1')
  have hfixd : ∀ z ∈ criticalLocus E f, (fun t => dflow F t z) = fun _ => z :=
    fun z hz => funext fun t => hfix z hz (-t)
  have hab' : (morseIndex E f a.1 : ℤ) = morseIndex E f b.1 + 1 := by exact_mod_cast hab
  have hLnc : ∀ z ∈ L, z ∉ criticalLocus E f := by
    intro z hz h
    obtain ⟨h1, -, h3⟩ := (hLm z).1 hz
    rw [hfixd z h] at h1
    have e : z = a.1 := tendsto_nhds_unique tendsto_const_nhds h1
    rw [e, hv] at h3
    linarith
  have hLcl : IsClosed L := by
    refine isClosed_of_closure_subset fun z hz => ?_
    obtain ⟨l, hlL, hlz⟩ := mem_closure_iff_ultrafilter.1 hz
    have hx : Tendsto (id : X → X) (l : Filter X) (𝓝 z) := hlz
    have hfz : f z = v := by
      have h : ∀ᶠ w in (l : Filter X), id w ∈ {w | f w = v} :=
        Filter.mem_of_superset hlL fun w hw => ((hLm w).1 hw).2.2
      exact (isClosed_eq hfs.continuous continuous_const).mem_of_tendsto hx h
    obtain ⟨q, hqC, hq⟩ := Φ.forward z
    obtain ⟨p, hpC, hp⟩ := Φ.backward z
    have hfwd : q = b.1 ∨ (morseIndex E f b.1 : ℤ) < morseIndex E f q := by
      refine Φ.breaking (fun c => (morseIndex E f c : ℤ)) hdropΦ l b.1 (by rw [hΦC]; exact hb)
        z id q hx ?_ hq
      refine Filter.mem_of_superset hlL fun w hw => ?_
      show Tendsto (fun t => Φ.ψ t w) atTop (𝓝 b.1)
      rw [hΦψ]
      exact ((hLm w).1 hw).2.1
    have hbwd : p = a.1 ∨ -(morseIndex E f a.1 : ℤ) < -(morseIndex E f p : ℤ) := by
      have haC : a.1 ∈ Φ.reverse.C := by
        show a.1 ∈ Φ.C
        rw [hΦC]
        exact ha
      refine Φ.reverse.breaking (fun c => -(morseIndex E f c : ℤ)) hdropR l a.1 haC z id p hx ?_ ?_
      · refine Filter.mem_of_superset hlL fun w hw => ?_
        show Tendsto (fun t => Φ.reverse.ψ t w) atTop (𝓝 a.1)
        refine (((hLm w).1 hw).1.comp tendsto_neg_atTop_atBot).congr fun t => ?_
        exact (hrψ t w).symm
      · refine (hp.comp tendsto_neg_atTop_atBot).congr fun t => ?_
        show Φ.ψ (-t) z = Φ.reverse.ψ t z
        rfl
    rw [hΦψ] at hp hq
    rw [hΦC] at hpC hqC
    rw [hLm]
    have hfza : f z ≠ f a.1 := by
      rw [hfz, hv]; intro h; linarith
    have hfzb : f z ≠ f b.1 := by
      rw [hfz, hv]; intro h; linarith
    by_cases hzc : z ∈ criticalLocus E f
    · exfalso
      rw [hfixd z hzc] at hp hq
      have hpz : p = z := (tendsto_nhds_unique tendsto_const_nhds hp).symm
      have hqz : q = z := (tendsto_nhds_unique tendsto_const_nhds hq).symm
      rw [hpz] at hbwd
      rw [hqz] at hfwd
      rcases hfwd with h | h
      · exact hfzb (by rw [h])
      rcases hbwd with h' | h'
      · exact hfza (by rw [h'])
      omega
    · have h := hdrop z hzc p hpC q hqC hp hq
      have hpa : p = a.1 := by
        rcases hbwd with h' | h'
        · exact h'
        rcases hfwd with h'' | h''
        · rw [h''] at h
          omega
        · omega
      have hqb : q = b.1 := by
        rcases hfwd with h' | h'
        · exact h'
        rw [hpa] at h
        omega
      rw [hpa] at hp
      rw [hqb] at hq
      exact ⟨hp, hq, hfz⟩
  have hiso : ∀ z ∈ L, ∃ N : Set X, IsOpen N ∧ z ∈ N ∧ N ∩ L ⊆ {z} := by
    intro z hz
    have hz' := (hLm z).1 hz
    have hznc := hLnc z hz
    obtain ⟨N, hN, hzN, hNo⟩ := isolated F hdesc hcrit hfix hfs hMS ha hb hab.symm
      ((hst _ _).2 hz'.1) ((hun _ _).2 hz'.2.1) hznc
    refine ⟨N, hN, hzN, fun w hw => ?_⟩
    have hw' := (hLm w).1 hw.2
    obtain ⟨t, ht⟩ := hNo w hw.1 ((hst _ _).2 hw'.1) ((hun _ _).2 hw'.2.1)
    have hft : f (dflow F t z) = f (dflow F 0 z) := by
      rw [← ht, dflow_zero, hw'.2.2, hz'.2.2]
    have ht0 : t = 0 := (strictAnti_orbit F hdesc hcrit hfix hfs hznc).injective hft
    rw [mem_singleton_iff, ht, ht0, dflow_zero]
  have hLfin : L.Finite := by
    choose! N hN hzN hsub using hiso
    obtain ⟨t, htL, htc⟩ := hLcl.isCompact.elim_nhds_subcover N fun z hz =>
      (hN z hz).mem_nhds (hzN z hz)
    refine t.finite_toSet.subset fun w hw => ?_
    obtain ⟨z, hzt, hwz⟩ := mem_iUnion₂.1 (htc hw)
    have e : w = z := hsub z (htL z hzt) ⟨hwz, hw⟩
    rw [e]
    exact hzt
  have hmeet : ∀ y : MorseSpace J f 0 Λ a b, ∃ z, z ∈ L ∧ z ∈ pts y ∧ y.pieces = 1 := by
    intro y
    obtain ⟨σ, rfl⟩ := hstr y
    obtain ⟨w, hw, hmem⟩ := hline σ
    have hcont : Continuous fun t => f (w t) := hfs.continuous.comp (hw.cont F)
    have h1 : ∀ᶠ t in atBot, v < f (w t) :=
      ((hfs.continuous.tendsto a.1).comp hw.bot).eventually_const_lt (by rw [hv]; linarith)
    have h2 : ∀ᶠ t in atTop, f (w t) < v :=
      ((hfs.continuous.tendsto b.1).comp hw.top).eventually_lt_const (by rw [hv]; linarith)
    obtain ⟨s, hs⟩ := h1.exists
    obtain ⟨t, ht⟩ := h2.exists
    obtain ⟨r, hr⟩ : v ∈ range fun t => f (w t) :=
      mem_range_of_exists_le_of_exists_ge hcont ⟨t, ht.le⟩ ⟨s, hs.le⟩
    have hwm := hw.mem F r
    exact ⟨w r, (hLm _).2 ⟨(hst _ _).1 hwm.1, (hun _ _).1 hwm.2, hr⟩, hmem r, hpiece σ⟩
  choose z hzL hzp hz1 using hmeet
  haveI := hLfin.to_subtype
  refine Finite.of_injective (fun y => (⟨z y, hzL y⟩ : L)) fun x y h => ?_
  have e : z x = z y := congrArg Subtype.val h
  have hznc := hLnc (z x) (hzL x)
  have hzy : z x ∈ pts y := by
    rw [e]
    exact hzp y
  have hx := one_data F hdesc huniq hfix x (hz1 x) (hzp x) hznc
  have hy := one_data F hdesc huniq hfix y (hz1 y) hzy hznc
  exact eq_of_pts F hdesc huniq hcrit hfix hfs (hx.2.trans hy.2.symm)

end ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.RigidFinite
