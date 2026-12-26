import ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.RigidFinite.Proof
import ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells.Radial

/-!
# The descending flow: filtration by the index of the forward limit
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.MC
open ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo
open ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Neigh
open ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.RigidFinite

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

namespace ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells

attribute [local instance 2000] ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.t2_normed

/-! ## Energy gap for a flow with a Lyapunov function -/

theorem lyap_gap {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] (Φ : LyapFlow X)
    (p : X) (hp : p ∈ Φ.C) (V : Set X) (hV : IsOpen V) (hpV : p ∈ V)
    (hC : closure V ∩ Φ.C ⊆ {p}) :
    ∃ η > 0, ∀ y, Tendsto (fun t => Φ.ψ t y) atTop (𝓝 p) → Φ.g y < Φ.g p + η → y ∈ V := by
  set W := closure V \ V with hW
  have hWc : IsCompact W := (isClosed_closure.sdiff hV).isCompact
  have hdrop : ∀ z ∈ W, 0 < Φ.g z - Φ.g (Φ.ψ 1 z) := by
    intro z hz
    have hzC : z ∉ Φ.C := by
      intro h
      have := hC ⟨hz.1, h⟩
      rw [mem_singleton_iff] at this
      exact hz.2 (this ▸ hpV)
    have h := Φ.strict z hzC (show (0:ℝ) < 1 by norm_num)
    simp only [Φ.zero] at h
    linarith
  have hcont : Continuous fun z => Φ.g z - Φ.g (Φ.ψ 1 z) :=
    Φ.g_cont.sub (Φ.g_cont.comp (Φ.cont_point 1))
  obtain ⟨η, hη, hmin⟩ : ∃ η > 0, ∀ z ∈ W, η ≤ Φ.g z - Φ.g (Φ.ψ 1 z) := by
    rcases W.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun z hz => by rw [h] at hz; exact hz.elim⟩
    · obtain ⟨z, hz, hm⟩ := hWc.exists_isMinOn h hcont.continuousOn
      exact ⟨_, hdrop z hz, fun w hw => hm hw⟩
  refine ⟨η, hη, fun y hy hlt => ?_⟩
  by_contra hyV
  set T : Set ℝ := {t | 0 ≤ t ∧ Φ.ψ t y ∉ V} with hT
  have hcl : IsClosed T :=
    isClosed_Ici.inter (hV.isClosed_compl.preimage (Φ.cont_time y))
  have hne : T.Nonempty := ⟨0, le_refl 0, by rw [Φ.zero]; exact hyV⟩
  have hbd : BddAbove T := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hy.eventually (hV.mem_nhds hpV))
    refine ⟨N, fun t ht => ?_⟩
    by_contra h
    push_neg at h
    exact ht.2 (hN t h.le)
  have hs := hcl.csSup_mem hne hbd
  set s := sSup T with hsdef
  have hafter : ∀ t, s < t → Φ.ψ t y ∈ V := by
    intro t ht
    by_contra h
    have : t ∈ T := ⟨hs.1.trans ht.le, h⟩
    exact absurd (le_csSup hbd this) (not_le.mpr ht)
  have hzW : Φ.ψ s y ∈ W := by
    refine ⟨?_, hs.2⟩
    have h1 : s ∈ closure (Ioi s) := by
      rw [closure_Ioi]; exact Set.left_mem_Ici
    have h2 := map_mem_closure (t := V) (Φ.cont_time y) h1 hafter
    exact h2
  have h1 := hmin _ hzW
  have h2 : Φ.g (Φ.ψ s y) ≤ Φ.g y := by
    have := Φ.anti y hs.1
    simpa only [Φ.zero] using this
  have h3 : Φ.g p ≤ Φ.g (Φ.ψ 1 (Φ.ψ s y)) := by
    rw [← Φ.add]
    exact (Φ.anti y).le_of_tendsto ((Φ.g_cont.tendsto p).comp hy) (1 + s)
  linarith

/-! ## Basic facts on the gradient flow -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {J : CompatibleJ M} {f : X → ℝ}
  (F : GradientFlow J f)

structure Basics : Prop where
  smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f
  huniq : ∀ (F : GradientFlow J f) (u : ℝ → X), gradientLine J f u → ∀ t, F.act t (u 0) = u t
  hdesc : ∀ u : ℝ → X, descentLine J f u ↔ gradientLine J f (fun t => u (-t))
  hcrit : ∀ x : X, x ∈ criticalLocus E f ↔ MC.gradient J f x = 0
  hfix : ∀ x ∈ criticalLocus E f, ∀ t, F.act t x = x
  hfin : (criticalLocus E f).Finite

theorem basics (hMS : IsMorseSmale F) : Basics F := by
  haveI := M.compact
  haveI := M.hausdorff
  haveI := M.symp.manifold
  haveI := M.symp.finite
  haveI : SecondCountableTopology X := secondCountable_charted E X
  have hf : IsMorse E f := hMS.1
  have hfs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f := hf.1
  have hex := ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.proved E X M
  obtain ⟨_, huniq, hdesc, hfixed⟩ := hex.1 J f hfs
  exact ⟨hfs, huniq, hdesc, fun z =>
    ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.mem_criticalLocus_iff M J f hfs z,
    fun z hz => (hfixed F z).1 hz, hex.2.1 f hf⟩

theorem mem_stable_iff (p x : X) :
    x ∈ stable F p ↔ Tendsto (fun t => dflow F t x) atBot (𝓝 p) := by
  constructor
  · intro h
    exact Tendsto.comp h tendsto_neg_atBot_atTop
  · intro h
    refine (h.comp tendsto_neg_atTop_atBot).congr fun t => ?_
    show F.act (- -t) x = F.act t x
    rw [neg_neg]

theorem mem_unstable_iff (p x : X) :
    x ∈ unstable F p ↔ Tendsto (fun t => dflow F t x) atTop (𝓝 p) := by
  constructor
  · intro h
    exact Tendsto.comp h tendsto_neg_atTop_atBot
  · intro h
    refine (h.comp tendsto_neg_atBot_atTop).congr fun t => ?_
    show F.act (- -t) x = F.act t x
    rw [neg_neg]

variable {F}

/-- The descending flow as a flow with a Lyapunov function. -/
def lflow (h : Basics F) : LyapFlow X where
  ψ := dflow F
  cont := continuous_dflow F
  zero := dflow_zero F
  add := dflow_add F
  g := f
  g_cont := h.smooth.continuous
  anti := anti_orbit F h.hdesc h.smooth
  C := criticalLocus E f
  fin := h.hfin
  strict _ hx := strictAnti_orbit F h.hdesc h.hcrit h.hfix h.smooth hx

theorem dflow_crit (h : Basics F) {p : X} (hp : p ∈ criticalLocus E f) (t : ℝ) :
    dflow F t p = p := h.hfix p hp (-t)

theorem crit_stable (h : Basics F) {p : X} (hp : p ∈ criticalLocus E f) : p ∈ stable F p := by
  rw [mem_stable_iff]
  exact tendsto_const_nhds.congr fun t => (dflow_crit h hp t).symm

theorem crit_unstable (h : Basics F) {p : X} (hp : p ∈ criticalLocus E f) :
    p ∈ unstable F p := by
  rw [mem_unstable_iff]
  exact tendsto_const_nhds.congr fun t => (dflow_crit h hp t).symm

theorem crit_eq_of_unstable (h : Basics F) [T2Space X] {p x : X} (hx : x ∈ criticalLocus E f)
    (hxp : x ∈ unstable F p) : x = p := by
  rw [mem_unstable_iff] at hxp
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun t => (dflow_crit h hx t).symm) hxp

theorem crit_eq_of_stable (h : Basics F) [T2Space X] {p x : X} (hx : x ∈ criticalLocus E f)
    (hxp : x ∈ stable F p) : x = p := by
  rw [mem_stable_iff] at hxp
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun t => (dflow_crit h hx t).symm) hxp

theorem unstable_unique (h : Basics F) [T2Space X] {p q x : X} (hp : x ∈ unstable F p)
    (hq : x ∈ unstable F q) : p = q := by
  rw [mem_unstable_iff] at hp hq
  exact tendsto_nhds_unique hp hq

theorem exists_unstable (h : Basics F) [T2Space X] [CompactSpace X] (x : X) :
    ∃ p ∈ criticalLocus E f, x ∈ unstable F p := by
  obtain ⟨p, hp, ht⟩ := (lflow h).forward x
  exact ⟨p, hp, (mem_unstable_iff F p x).mpr ht⟩

theorem exists_stable (h : Basics F) [T2Space X] [CompactSpace X] (x : X) :
    ∃ p ∈ criticalLocus E f, x ∈ stable F p := by
  obtain ⟨p, hp, ht⟩ := (lflow h).backward x
  exact ⟨p, hp, (mem_stable_iff F p x).mpr ht⟩

theorem drop_lt (hMS : IsMorseSmale F) {p q z : X} (hp : p ∈ criticalLocus E f)
    (hq : q ∈ criticalLocus E f) (hzp : z ∈ stable F p) (hzq : z ∈ unstable F q)
    (hz : z ∉ criticalLocus E f) : morseIndex E f q < morseIndex E f p := by
  haveI := M.compact
  haveI := M.hausdorff
  haveI := M.symp.manifold
  haveI := M.symp.finite
  exact (ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Slice.proved E X M J f F hMS p hp q hq z
    hzp hzq hz).1

/-- The union of the ascending sets of the critical points of index less than `k`. -/
def level (F : GradientFlow J f) (k : ℕ) : Set X :=
  {x | ∃ p ∈ criticalLocus E f, morseIndex E f p < k ∧ x ∈ unstable F p}

theorem level_flow {k : ℕ} {x : X} (hx : x ∈ level F k) (t : ℝ) : dflow F t x ∈ level F k := by
  obtain ⟨p, hp, hk, hu⟩ := hx
  exact ⟨p, hp, hk, unstable_flow F hu t⟩

theorem level_mono {k l : ℕ} (h : k ≤ l) : level F k ⊆ level F l :=
  fun _ ⟨p, hp, hk, hu⟩ => ⟨p, hp, lt_of_lt_of_le hk h, hu⟩

theorem level_zero : level F 0 = ∅ :=
  Set.eq_empty_of_forall_not_mem fun _ ⟨_, _, h, _⟩ => Nat.not_lt_zero _ h

theorem not_mem_level (h : Basics F) [T2Space X] {p x : X} {k : ℕ} (hx : x ∈ unstable F p)
    (hk : k ≤ morseIndex E f p) : x ∉ level F k := by
  rintro ⟨q, -, hq, hu⟩
  rw [unstable_unique h hu hx] at hq
  omega

theorem isOpen_level (hMS : IsMorseSmale F) (k : ℕ) : IsOpen (level F k) := by
  haveI := M.compact
  haveI := M.hausdorff
  have h := basics F hMS
  rw [← isClosed_compl_iff]
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨l, hl, hlx⟩ := mem_closure_iff_ultrafilter.1 hx
  have hbex : ∀ y : X, ∃ p ∈ criticalLocus E f, y ∈ unstable F p := exists_unstable h
  choose b hbC hbu using hbex
  obtain ⟨b0, hb0C, hb0⟩ : ∃ b0 ∈ criticalLocus E f, ∀ᶠ y in (l : Filter X), b y = b0 := by
    have : ∀ᶠ y in (l : Filter X), ∃ c ∈ criticalLocus E f, b y = c :=
      Eventually.of_forall fun y => ⟨b y, hbC y, rfl⟩
    exact (Ultrafilter.eventually_exists_mem_iff h.hfin).mp this
  have hk : k ≤ morseIndex E f b0 := by
    obtain ⟨y, hy1, hy2⟩ := (hb0.and (hl : ∀ᶠ y in (l : Filter X), y ∈ (level F k)ᶜ)).exists
    by_contra hc
    push_neg at hc
    exact hy2 ⟨b0, hb0C, hc, hy1 ▸ hbu y⟩
  have hdropΦ : ∀ z ∉ (lflow h).C, ∀ p ∈ (lflow h).C, ∀ q ∈ (lflow h).C,
      Tendsto (fun t => (lflow h).ψ t z) atBot (𝓝 p) →
      Tendsto (fun t => (lflow h).ψ t z) atTop (𝓝 q) →
      (morseIndex E f q : ℤ) < (morseIndex E f p : ℤ) := by
    intro z hz p hp q hq h1 h2
    exact_mod_cast drop_lt hMS hp hq ((mem_stable_iff F p z).mpr h1)
      ((mem_unstable_iff F q z).mpr h2) hz
  have hbr := (lflow h).breaking (fun c => (morseIndex E f c : ℤ)) hdropΦ l b0 hb0C x id (b x)
    hlx (by
      filter_upwards [hb0] with y hy
      show Tendsto (fun t => dflow F t y) atTop (𝓝 b0)
      rw [← mem_unstable_iff, ← hy]
      exact hbu y) ((mem_unstable_iff F (b x) x).mp (hbu x))
  refine not_mem_level h (hbu x) ?_
  rcases hbr with h1 | h1
  · rw [h1]; exact hk
  · have h2 : morseIndex E f b0 < morseIndex E f (b x) := Nat.cast_lt.mp h1
    omega

theorem level_top [FiniteDimensional ℝ E] (hMS : IsMorseSmale F)
    (hind : ∀ p ∈ criticalLocus E f, morseIndex E f p ≤ Module.finrank ℝ E) :
    level F (Module.finrank ℝ E + 1) = univ := by
  haveI := M.compact
  haveI := M.hausdorff
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨p, hp, hu⟩ := exists_unstable (basics F hMS) x
  exact ⟨p, hp, Nat.lt_succ_of_le (hind p hp), hu⟩

/-- The non-constant points of a descending set lie below the index of the critical point. -/
theorem stable_sub_level (hMS : IsMorseSmale F) {q x : X} (hq : q ∈ criticalLocus E f)
    (hx : x ∈ stable F q) (hne : x ≠ q) : x ∈ level F (morseIndex E f q) := by
  haveI := M.compact
  haveI := M.hausdorff
  have h := basics F hMS
  have hxC : x ∉ criticalLocus E f := fun hc => hne (crit_eq_of_stable h hc hx)
  obtain ⟨p, hp, hu⟩ := exists_unstable h x
  exact ⟨p, hp, drop_lt hMS hq hp hx hu hxC, hu⟩

/-- Ascending sets of the top index are closed in the next level. -/
theorem closed_ascending (hMS : IsMorseSmale F) {p : X} (hp : p ∈ criticalLocus E f) :
    ∃ C : Set X, IsClosed C ∧
      C ∩ level F (morseIndex E f p + 1) = unstable F p := by
  haveI := M.compact
  haveI := M.hausdorff
  have h := basics F hMS
  refine ⟨closure (unstable F p), isClosed_closure, Set.Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hx, q, hq, hqk, hxq⟩
    obtain ⟨l, hl, hlx⟩ := mem_closure_iff_ultrafilter.1 hx
    have hdropΦ : ∀ z ∉ (lflow h).C, ∀ p ∈ (lflow h).C, ∀ q ∈ (lflow h).C,
        Tendsto (fun t => (lflow h).ψ t z) atBot (𝓝 p) →
        Tendsto (fun t => (lflow h).ψ t z) atTop (𝓝 q) →
        (morseIndex E f q : ℤ) < (morseIndex E f p : ℤ) := by
      intro z hz p hp q hq h1 h2
      exact_mod_cast drop_lt hMS hp hq ((mem_stable_iff F p z).mpr h1)
        ((mem_unstable_iff F q z).mpr h2) hz
    have hbr := (lflow h).breaking (fun c => (morseIndex E f c : ℤ)) hdropΦ l p hp x id q
      hlx (by
        filter_upwards [hl] with y hy
        exact (mem_unstable_iff F p y).mp hy) ((mem_unstable_iff F q x).mp hxq)
    rcases hbr with h1 | h1
    · exact h1 ▸ hxq
    · have h2 : morseIndex E f p < morseIndex E f q := Nat.cast_lt.mp h1
      omega
  · intro x hx
    exact ⟨subset_closure hx, p, hp, Nat.lt_succ_self _, hx⟩

/-- Points of an ascending set with energy close to the bottom are close to the critical point. -/
theorem gap_unstable (hMS : IsMorseSmale F) {p : X} (hp : p ∈ criticalLocus E f) (V : Set X)
    (hV : IsOpen V) (hpV : p ∈ V) (hC : closure V ∩ criticalLocus E f ⊆ {p}) :
    ∃ η > 0, ∀ y ∈ unstable F p, f y < f p + η → y ∈ V := by
  haveI := M.compact
  haveI := M.hausdorff
  have h := basics F hMS
  obtain ⟨η, hη, H⟩ := lyap_gap (lflow h) p hp V hV hpV hC
  exact ⟨η, hη, fun y hy hlt => H y ((mem_unstable_iff F p y).mp hy) hlt⟩

/-- Points of a descending set with energy close to the top are close to the critical point. -/
theorem gap_stable (hMS : IsMorseSmale F) {p : X} (hp : p ∈ criticalLocus E f) (V : Set X)
    (hV : IsOpen V) (hpV : p ∈ V) (hC : closure V ∩ criticalLocus E f ⊆ {p}) :
    ∃ η > 0, ∀ y ∈ stable F p, f p - η < f y → y ∈ V := by
  haveI := M.compact
  haveI := M.hausdorff
  have h := basics F hMS
  obtain ⟨η, hη, H⟩ := lyap_gap (lflow h).reverse p hp V hV hpV hC
  refine ⟨η, hη, fun y hy hlt => H y ?_ ?_⟩
  · refine (((mem_stable_iff F p y).mp hy).comp tendsto_neg_atTop_atBot).congr fun t => rfl
  · show -f y < -f p + η
    linarith

end ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells
end
