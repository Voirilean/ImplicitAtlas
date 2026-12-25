import ImplicitAtlas.Specs.Full.MC.WehrheimStatements
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo.Proof
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Slice.Proof

/-!
# Neighbourhoods of a two-piece broken trajectory (Weber §3.2, end of Theorem 3.9)

For `n = 0` a class is determined by the set of points of `M` it meets, and convergence in the
space of trajectories is convergence of these sets in the Vietoris sense.  Let `x` be broken at
`r`, with pieces `u0 : p → r` and `u1 : r → q`.

* A net of unbroken trajectories converges to `x` if it passes through points converging to
  `u0 s1`, reaches after times `T → ∞` points converging to `u1 s2`, and stays near `r` in
  between.
* Every trajectory close to `x` is `x` or is unbroken with this transit structure.  Other broken
  trajectories are excluded because their breaking point must lie on `x`, and because
  trajectories of index difference one are isolated in the zero-dimensional slices.  The transit
  time comes from an energy window around `f r`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.MC
open ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Topo

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

namespace ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Neigh

attribute [local instance 2000] ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.t2_normed

/-- Along an ultrafilter a real function tends to `+∞`, to `-∞` or to a finite limit. -/
theorem ultra_real {ι : Type} (l : Ultrafilter ι) (g : ι → ℝ) :
    Tendsto g l atTop ∨ Tendsto g l atBot ∨ ∃ c, Tendsto g l (𝓝 c) := by
  by_cases htop : Tendsto g l atTop
  · exact Or.inl htop
  by_cases hbot : Tendsto g l atBot
  · exact Or.inr (Or.inl hbot)
  rw [tendsto_atTop] at htop
  rw [tendsto_atBot] at hbot
  obtain ⟨b, hb⟩ := not_forall.1 htop
  obtain ⟨a, ha⟩ := not_forall.1 hbot
  have hmem : ∀ᶠ i in (l : Filter ι), g i ∈ Icc a b := by
    filter_upwards [Ultrafilter.eventually_not.2 ha, Ultrafilter.eventually_not.2 hb] with i h1 h2
      using ⟨(not_le.1 h1).le, (not_le.1 h2).le⟩
  have hmap : ↑(l.map g) ≤ 𝓟 (Icc a b) := le_principal_iff.2 hmem
  obtain ⟨c, _, hc⟩ := isCompact_Icc.ultrafilter_le_nhds _ hmap
  exact Or.inr (Or.inr ⟨c, hc⟩)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {M : GW.ClosedSymplectic E X} {J : CompatibleJ M} {f : X → ℝ} {Λ : Type} {p q : X × Λ}

/-! ### The points met by a class, and the topology -/

/-- The points of `M` met by a class (the simplex factor is a point for `n = 0`). -/
def pts (y : MorseSpace J f 0 Λ p q) : Set X := {w | (w, AN.FloerSimplex.vertex 0) ∈ y.image}

theorem image_eq_pts (y : MorseSpace J f 0 Λ p q) : y.image = Prod.fst ⁻¹' pts y := by
  ext ⟨w, a⟩
  have ha : a = AN.FloerSimplex.vertex 0 := Subsingleton.elim _ _
  subst ha
  rfl

theorem nhds_sub (y : MorseSpace J f 0 Λ p q) {U : Set X} (hU : IsOpen U) (h : pts y ⊆ U) :
    ∀ᶠ y' in 𝓝 y, pts y' ⊆ U := by
  have h1 := isOpen_sub (fun y' : MorseSpace J f 0 Λ p q => y'.image)
    (hU.preimage (continuous_fst : Continuous (Prod.fst : X × AN.FloerSimplex 0 → X)))
  rw [← topology_eq p q] at h1
  have h2 : y.image ⊆ Prod.fst ⁻¹' U := by
    rw [image_eq_pts]
    exact preimage_mono h
  filter_upwards [h1.mem_nhds h2] with y' hy' w hw
  exact hy' (show (w, AN.FloerSimplex.vertex 0) ∈ y'.image from hw)

theorem nhds_meet (y : MorseSpace J f 0 Λ p q) {U : Set X} (hU : IsOpen U) {w : X}
    (hw : w ∈ pts y) (hwU : w ∈ U) : ∀ᶠ y' in 𝓝 y, ∃ w' ∈ pts y', w' ∈ U := by
  have h1 := isOpen_meet (fun y' : MorseSpace J f 0 Λ p q => y'.image)
    (hU.preimage (continuous_fst : Continuous (Prod.fst : X × AN.FloerSimplex 0 → X)))
  rw [← topology_eq p q] at h1
  have h2 : y.image ∩ Prod.fst ⁻¹' U ≠ ∅ :=
    nonempty_iff_ne_empty.1 ⟨(w, AN.FloerSimplex.vertex 0), hw, hwU⟩
  filter_upwards [h1.mem_nhds h2] with y' hy'
  obtain ⟨⟨w', a⟩, ha, haU⟩ := nonempty_iff_ne_empty.2 hy'
  rw [image_eq_pts] at ha
  exact ⟨w', ha, haU⟩

theorem tendsto_of {ι : Type} {l : Filter ι} {y : ι → MorseSpace J f 0 Λ p q}
    {x : MorseSpace J f 0 Λ p q}
    (hsub : ∀ U : Set X, IsOpen U → pts x ⊆ U → ∀ᶠ i in l, pts (y i) ⊆ U)
    (hmeet : ∀ U : Set X, IsOpen U → ∀ w ∈ pts x, w ∈ U →
      ∀ᶠ i in l, ∃ w' ∈ pts (y i), w' ∈ U) :
    Tendsto y l (𝓝 x) := by
  letI : TopologicalSpace (Set (X × AN.FloerSimplex 0)) := vietorisTopology _
  have h : Tendsto (fun i => (y i).image) l (𝓝 x.image) := by
    refine TopologicalSpace.tendsto_nhds_generateFrom_iff.2 ?_
    rintro _ ⟨V, hV, rfl | rfl⟩ hx
    · have hU : IsOpen ((fun w : X => (w, AN.FloerSimplex.vertex (n := 0) 0)) ⁻¹' V) :=
        hV.preimage (continuous_id.prod_mk continuous_const)
      have hx' : x.image ⊆ V := hx
      refine (hsub _ hU fun w hw => hx' hw).mono fun i hi => ?_
      show (y i).image ⊆ V
      rintro ⟨w, a⟩ hz
      have ha : a = AN.FloerSimplex.vertex 0 := Subsingleton.elim _ _
      subst ha
      exact hi hz
    · have hU : IsOpen ((fun w : X => (w, AN.FloerSimplex.vertex (n := 0) 0)) ⁻¹' V) :=
        hV.preimage (continuous_id.prod_mk continuous_const)
      have hx' : x.image ∩ V ≠ ∅ := hx
      obtain ⟨⟨w, a⟩, hz, hzV⟩ := nonempty_iff_ne_empty.2 hx'
      have ha : a = AN.FloerSimplex.vertex 0 := Subsingleton.elim _ _
      subst ha
      refine (hmeet _ hU w hz hzV).mono fun i hi => ?_
      obtain ⟨w', hw', hw'U⟩ := hi
      show (y i).image ∩ V ≠ ∅
      exact nonempty_iff_ne_empty.1 ⟨_, hw', hw'U⟩
  rw [topology_eq p q, nhds_induced]
  exact tendsto_comap_iff.2 h

theorem mem_pts_mk (σ : StableTrajectories J f 0 Λ p q) (w : X) :
    w ∈ pts (J := J) (f := f) (p := p) (q := q)
        (Quotient.mk (StableTrajectories.setoid J f 0 Λ p q) σ) ↔
      (∃ i t, σ.1.u i t = w) ∨ ∃ j, σ.1.crit j = w := by
  show (w, AN.FloerSimplex.vertex 0) ∈ σ.1.image ↔ _
  rw [Topo.image_eq]
  constructor
  · rintro (h | ⟨j, h⟩)
    · obtain ⟨i, t, h⟩ := mem_iUnion.1 h
      exact Or.inl ⟨i, t, congrArg Prod.fst h⟩
    · exact Or.inr ⟨j, congrArg Prod.fst h⟩
  · rintro (⟨i, t, h⟩ | ⟨j, h⟩)
    · exact Or.inl (mem_iUnion.2 ⟨i, t, Prod.ext h (Subsingleton.elim _ _)⟩)
    · exact Or.inr ⟨j, Prod.ext h (Subsingleton.elim _ _)⟩

/-! ### Nonconstant descending lines -/

variable (F : GradientFlow J f)

/-- A nonconstant descending line from `c` to `d`. -/
structure Line (c d : X) (w : ℝ → X) : Prop where
  shift : ∀ s t, w t = dflow F (t - s) (w s)
  nc : ∀ t, w t ∉ criticalLocus E f
  bot : Tendsto w atBot (𝓝 c)
  top : Tendsto w atTop (𝓝 d)

theorem Line.eq_flow {c d : X} {w : ℝ → X} (h : Line F c d w) (t : ℝ) :
    w t = dflow F t (w 0) := by
  have := h.shift 0 t
  rwa [sub_zero] at this

theorem Line.cont {c d : X} {w : ℝ → X} (h : Line F c d w) : Continuous w := by
  have e : w = fun t => dflow F t (w 0) := funext (h.eq_flow F)
  rw [e]
  exact (continuous_dflow F).comp (continuous_id.prod_mk continuous_const)

theorem rev (y : X) : (fun t => dflow F (-t) y) = fun t => F.act t y := by
  funext t
  unfold dflow
  rw [neg_neg]

theorem stable_flow {c x : X} (hx : x ∈ stable F c) (t : ℝ) : dflow F t x ∈ stable F c := by
  have e : (fun s => F.act s (dflow F t x)) = fun s => F.act (s + -t) x := by
    funext s
    unfold dflow
    rw [F.compose]
  show Tendsto (fun s => F.act s (dflow F t x)) atTop (𝓝 c)
  rw [e]
  exact Tendsto.comp hx (tendsto_atTop_add_const_right _ (-t) tendsto_id)

theorem unstable_flow {c x : X} (hx : x ∈ unstable F c) (t : ℝ) :
    dflow F t x ∈ unstable F c := by
  have e : (fun s => F.act s (dflow F t x)) = fun s => F.act (s + -t) x := by
    funext s
    unfold dflow
    rw [F.compose]
  show Tendsto (fun s => F.act s (dflow F t x)) atBot (𝓝 c)
  rw [e]
  exact Tendsto.comp hx (tendsto_atBot_add_const_right _ (-t) tendsto_id)

theorem Line.mem {c d : X} {w : ℝ → X} (h : Line F c d w) (t : ℝ) :
    w t ∈ stable F c ∧ w t ∈ unstable F d := by
  have e : (fun s => F.act s (w 0)) = fun s => w (-s) := by
    funext s
    rw [h.eq_flow F (-s)]
    unfold dflow
    rw [neg_neg]
  have h1 : w 0 ∈ stable F c := by
    show Tendsto (fun s => F.act s (w 0)) atTop (𝓝 c)
    rw [e]
    exact h.bot.comp tendsto_neg_atTop_atBot
  have h2 : w 0 ∈ unstable F d := by
    show Tendsto (fun s => F.act s (w 0)) atBot (𝓝 d)
    rw [e]
    exact h.top.comp tendsto_neg_atBot_atTop
  rw [h.eq_flow F t]
  exact ⟨stable_flow F h1 t, unstable_flow F h2 t⟩

theorem Line.range_eq {c d c' d' : X} {w u : ℝ → X} (hw : Line F c d w) (hu : Line F c' d' u)
    (t τ : ℝ) (h : w t = u τ) : range w = range u := by
  apply Set.Subset.antisymm
  · rintro _ ⟨s, rfl⟩
    refine ⟨τ + (s - t), ?_⟩
    rw [hu.shift τ (τ + (s - t)), hw.shift t s, h, add_sub_cancel_left]
  · rintro _ ⟨s, rfl⟩
    refine ⟨t + (s - τ), ?_⟩
    rw [hw.shift t (t + (s - τ)), hu.shift τ s, h, add_sub_cancel_left]

variable (hdesc : ∀ u : ℝ → X, descentLine J f u ↔ gradientLine J f (fun t => u (-t)))
  (huniq : ∀ (F : GradientFlow J f) (u : ℝ → X), gradientLine J f u → ∀ t, F.act t (u 0) = u t)
  (hcrit : ∀ x : X, x ∈ criticalLocus E f ↔ MC.gradient J f x = 0)
  (hfix : ∀ x ∈ criticalLocus E f, ∀ t, F.act t x = x)
  (hfs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
  (hfin : (criticalLocus E f).Finite)

include hfix in
theorem noncrit_flow {x : X} (hx : x ∉ criticalLocus E f) (t : ℝ) :
    dflow F t x ∉ criticalLocus E f := by
  intro h
  apply hx
  have e : dflow F (-t) (dflow F t x) = x := by
    rw [← dflow_add, neg_add_cancel, dflow_zero]
  have e2 : dflow F (-t) (dflow F t x) = dflow F t x := hfix _ h _
  have e3 : dflow F t x = x := e2.symm.trans e
  rwa [e3] at h

include hdesc hfs in
theorem anti_orbit (x : X) : Antitone fun t => f (dflow F t x) :=
  antitone_of_hasDerivAt_nonpos
    (fun s => hasDerivAt_f hfs (fun t => dflow F t x) (dflow_descent F hdesc x) s)
    (fun _ => neg_nonpos.2 (metric_nonneg _ _))

include hdesc hcrit hfix hfs in
theorem strictAnti_orbit {x : X} (hx : x ∉ criticalLocus E f) :
    StrictAnti fun t => f (dflow F t x) :=
  strictAnti_of_hasDerivAt_neg
    (fun s => hasDerivAt_f hfs (fun t => dflow F t x) (dflow_descent F hdesc x) s)
    (fun s => by
      have hne : MC.gradient J f (dflow F s x) ≠ 0 := fun h =>
        noncrit_flow F hfix hx s ((hcrit _).2 h)
      have := metric_pos J (dflow F s x) _ hne
      linarith)

include hdesc hcrit hfix hfs in
theorem Line.strictAnti {c d : X} {w : ℝ → X} (h : Line F c d w) :
    StrictAnti fun t => f (w t) := by
  have e : (fun t => f (w t)) = fun t => f (dflow F t (w 0)) := by
    funext t
    rw [← h.eq_flow F t]
  rw [e]
  exact strictAnti_orbit F hdesc hcrit hfix hfs (h.nc 0)

include hdesc hcrit hfix hfs in
theorem Line.above {c d : X} {w : ℝ → X} (h : Line F c d w) (t : ℝ) : f d < f (w t) := by
  have hs := h.strictAnti F hdesc hcrit hfix hfs
  have h1 : f d ≤ f (w (t + 1)) :=
    hs.antitone.le_of_tendsto ((hfs.continuous.tendsto d).comp h.top) (t + 1)
  exact lt_of_le_of_lt h1 (hs (by linarith))

include hdesc hcrit hfix hfs in
theorem Line.below {c d : X} {w : ℝ → X} (h : Line F c d w) (t : ℝ) : f (w t) < f c := by
  have hs := h.strictAnti F hdesc hcrit hfix hfs
  have h1 : f (w (t - 1)) ≤ f c :=
    hs.antitone.ge_of_tendsto ((hfs.continuous.tendsto c).comp h.bot) (t - 1)
  exact lt_of_lt_of_le (hs (by linarith)) h1

/-! ### Index drop and the shape of trajectories -/

include hdesc huniq hfix in
theorem piece_line (σ : MorseTrajectory J f 0 Λ) (hs : Stable σ) (i : Fin σ.k) :
    Line F (σ.crit i.castSucc) (σ.crit i.succ) (σ.u i) where
  shift s t := descent_shift F hdesc huniq (σ.u i) (σ.flow i) t s
  nc t h := by
    refine (stable_iff_no_constant σ).1 hs i
      ⟨pm σ i t, fun r => Prod.ext ?_ (Subsingleton.elim _ _)⟩
    show σ.u i r = σ.u i t
    rw [descent_shift F hdesc huniq (σ.u i) (σ.flow i) r t]
    exact hfix _ h _
  bot := (σ.ends i).1
  top := (σ.ends i).2

theorem drop (hMS : IsMorseSmale F) {c d : X} (hc : c ∈ criticalLocus E f)
    (hd : d ∈ criticalLocus E f) {w : ℝ → X} (h : Line F c d w) :
    morseIndex E f d < morseIndex E f c :=
  (ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Slice.proved E X M J f F hMS c hc d hd (w 0)
    (h.mem F 0).1 (h.mem F 0).2 (h.nc 0)).1

include hdesc huniq hfix in
theorem index_chain (hMS : IsMorseSmale F) (σ : MorseTrajectory J f 0 Λ) (hs : Stable σ) :
    ∀ j (hj : j < σ.k + 1),
      morseIndex E f (σ.crit ⟨j, hj⟩) + j ≤ morseIndex E f (σ.crit ⟨0, Nat.succ_pos _⟩) := by
  intro j
  induction j with
  | zero => intro _; exact le_rfl
  | succ j ih =>
    intro hj
    have hjk : j < σ.k := by omega
    have h1 := ih (by omega)
    have h2 := drop F hMS (σ.critLocus _) (σ.critLocus _)
      (piece_line F hdesc huniq hfix σ hs ⟨j, hjk⟩)
    have e1 : (⟨j, hjk⟩ : Fin σ.k).castSucc = ⟨j, by omega⟩ := rfl
    have e2 : (⟨j, hjk⟩ : Fin σ.k).succ = ⟨j + 1, hj⟩ := rfl
    rw [e1, e2] at h2
    omega

include hdesc huniq hfix in
theorem pieces_le (hMS : IsMorseSmale F)
    (hpq : morseIndex E f p.1 = morseIndex E f q.1 + 2) (y : MorseSpace J f 0 Λ p q) :
    y.pieces = 1 ∨ y.pieces = 2 := by
  obtain ⟨σ, hσ⟩ : ∃ σ : StableTrajectories J f 0 Λ p q, Quotient.mk _ σ = y :=
    Quotient.inductionOn y fun a => ⟨a, rfl⟩
  have hk : y.pieces = σ.1.k := by rw [← hσ]; rfl
  have hpos := σ.1.positive
  have h := index_chain F hdesc huniq hfix hMS σ.1 σ.2.1 σ.1.k (Nat.lt_succ_self _)
  have hsrc : σ.1.crit ⟨0, Nat.succ_pos _⟩ = p.1 := congrArg Prod.fst σ.2.2.1
  have htgt : σ.1.crit ⟨σ.1.k, Nat.lt_succ_self _⟩ = q.1 := congrArg Prod.fst σ.2.2.2
  rw [hsrc, htgt] at h
  omega

include hdesc huniq hfix in
theorem two_data (hMS : IsMorseSmale F)
    (hpq : morseIndex E f p.1 = morseIndex E f q.1 + 2) (y : MorseSpace J f 0 Λ p q)
    (hy : y.pieces = 2) :
    p.1 ∈ criticalLocus E f ∧ q.1 ∈ criticalLocus E f ∧
    ∃ c ∈ criticalLocus E f, morseIndex E f c = morseIndex E f q.1 + 1 ∧
      ∃ w0 w1 : ℝ → X, Line F p.1 c w0 ∧ Line F c q.1 w1 ∧
        pts y = range w0 ∪ range w1 ∪ {p.1, c, q.1} := by
  obtain ⟨σ, hσ⟩ : ∃ σ : StableTrajectories J f 0 Λ p q, Quotient.mk _ σ = y :=
    Quotient.inductionOn y fun a => ⟨a, rfl⟩
  have hk : σ.1.k = 2 := by
    rw [← hσ] at hy
    exact hy
  let i0 : Fin σ.1.k := ⟨0, by omega⟩
  let i1 : Fin σ.1.k := ⟨1, by omega⟩
  have e01 : i1.castSucc = i0.succ := Fin.ext rfl
  have hsrc : σ.1.crit i0.castSucc = p.1 := congrArg Prod.fst σ.2.2.1
  have htgt : σ.1.crit i1.succ = q.1 := by
    have e : i1.succ = Fin.last σ.1.k := Fin.ext (by show 1 + 1 = σ.1.k; omega)
    rw [e]
    exact congrArg Prod.fst σ.2.2.2
  have h0 := piece_line F hdesc huniq hfix σ.1 σ.2.1 i0
  have h1 := piece_line F hdesc huniq hfix σ.1 σ.2.1 i1
  rw [hsrc] at h0
  rw [e01, htgt] at h1
  have hp : p.1 ∈ criticalLocus E f := hsrc ▸ σ.1.critLocus _
  have hq : q.1 ∈ criticalLocus E f := htgt ▸ σ.1.critLocus _
  have hc : σ.1.crit i0.succ ∈ criticalLocus E f := σ.1.critLocus _
  have d0 := drop F hMS hp hc h0
  have d1 := drop F hMS hc hq h1
  refine ⟨hp, hq, σ.1.crit i0.succ, hc, by omega, σ.1.u i0, σ.1.u i1, h0, h1, ?_⟩
  have hi : ∀ i : Fin σ.1.k, i = i0 ∨ i = i1 := by
    intro i
    have := i.isLt
    rcases Nat.eq_zero_or_pos i.val with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by show i.val = 1; omega))
  have hj : ∀ j : Fin (σ.1.k + 1), j = i0.castSucc ∨ j = i0.succ ∨ j = i1.succ := by
    intro j
    have := j.isLt
    rcases Nat.lt_trichotomy j.val 1 with h | h | h
    · exact Or.inl (Fin.ext (by show j.val = 0; omega))
    · exact Or.inr (Or.inl (Fin.ext (by show j.val = 0 + 1; omega)))
    · exact Or.inr (Or.inr (Fin.ext (by show j.val = 1 + 1; omega)))
  ext w
  rw [← hσ, mem_pts_mk]
  constructor
  · rintro (⟨i, t, h⟩ | ⟨j, h⟩)
    · rcases hi i with e | e
      · rw [e] at h
        exact Or.inl (Or.inl ⟨t, h⟩)
      · rw [e] at h
        exact Or.inl (Or.inr ⟨t, h⟩)
    · rcases hj j with e | e | e
      · rw [e, hsrc] at h
        exact Or.inr (Or.inl h.symm)
      · rw [e] at h
        exact Or.inr (Or.inr (Or.inl h.symm))
      · rw [e, htgt] at h
        exact Or.inr (Or.inr (Or.inr h.symm))
  · rintro ((⟨t, h⟩ | ⟨t, h⟩) | h | h | h)
    · exact Or.inl ⟨i0, t, h⟩
    · exact Or.inl ⟨i1, t, h⟩
    · exact Or.inr ⟨i0.castSucc, hsrc.trans h.symm⟩
    · exact Or.inr ⟨i0.succ, h.symm⟩
    · exact Or.inr ⟨i1.succ, htgt.trans (mem_singleton_iff.1 h).symm⟩

include hdesc huniq hfix in
theorem one_data (y : MorseSpace J f 0 Λ p q) (hy : y.pieces = 1) {z : X} (hz : z ∈ pts y)
    (hnc : z ∉ criticalLocus E f) :
    Line F p.1 q.1 (fun t => dflow F t z) ∧
      pts y = range (fun t => dflow F t z) ∪ {p.1, q.1} := by
  obtain ⟨σ, hσ⟩ : ∃ σ : StableTrajectories J f 0 Λ p q, Quotient.mk _ σ = y :=
    Quotient.inductionOn y fun a => ⟨a, rfl⟩
  have hk : σ.1.k = 1 := by
    rw [← hσ] at hy
    exact hy
  let i0 : Fin σ.1.k := ⟨0, by omega⟩
  have hi : ∀ i : Fin σ.1.k, i = i0 := fun i =>
    Fin.ext (by have := i.isLt; show i.val = 0; omega)
  have hj : ∀ j : Fin (σ.1.k + 1), j = i0.castSucc ∨ j = i0.succ := by
    intro j
    have := j.isLt
    rcases Nat.eq_zero_or_pos j.val with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by show j.val = 0 + 1; omega))
  have hsrc : σ.1.crit i0.castSucc = p.1 := congrArg Prod.fst σ.2.2.1
  have htgt : σ.1.crit i0.succ = q.1 := by
    have e : i0.succ = Fin.last σ.1.k := Fin.ext (by show 0 + 1 = σ.1.k; omega)
    rw [e]
    exact congrArg Prod.fst σ.2.2.2
  have h0 := piece_line F hdesc huniq hfix σ.1 σ.2.1 i0
  rw [hsrc, htgt] at h0
  rw [← hσ, mem_pts_mk] at hz
  obtain ⟨t0, ht0⟩ : ∃ t0, σ.1.u i0 t0 = z := by
    rcases hz with ⟨i, t, h⟩ | ⟨j, h⟩
    · rw [hi i] at h
      exact ⟨t, h⟩
    · exact absurd (h ▸ σ.1.critLocus j) hnc
  have hu : ∀ t, σ.1.u i0 t = dflow F (t - t0) z := fun t => by
    rw [h0.shift t0 t, ht0]
  have hu' : ∀ t, dflow F t z = σ.1.u i0 (t + t0) := fun t => by
    rw [hu, add_sub_cancel_right]
  have hl : Line F p.1 q.1 (fun t => dflow F t z) := by
    refine ⟨fun s t => ?_, fun t => ?_, ?_, ?_⟩
    · show dflow F t z = dflow F (t - s) (dflow F s z)
      rw [← dflow_add, sub_add_cancel]
    · show dflow F t z ∉ criticalLocus E f
      rw [hu']
      exact h0.nc _
    · exact (h0.bot.comp (tendsto_atBot_add_const_right _ t0 tendsto_id)).congr
        fun t => (hu' t).symm
    · exact (h0.top.comp (tendsto_atTop_add_const_right _ t0 tendsto_id)).congr
        fun t => (hu' t).symm
  refine ⟨hl, ?_⟩
  ext w
  rw [← hσ, mem_pts_mk]
  constructor
  · rintro (⟨i, t, h⟩ | ⟨j, h⟩)
    · rw [hi i, hu] at h
      exact Or.inl ⟨t - t0, h⟩
    · rcases hj j with e | e
      · rw [e, hsrc] at h
        exact Or.inr (Or.inl h.symm)
      · rw [e, htgt] at h
        exact Or.inr (Or.inr h.symm)
  · rintro (⟨t, h⟩ | h | h)
    · exact Or.inl ⟨i0, t + t0, (hu' t).symm.trans h⟩
    · exact Or.inr ⟨i0.castSucc, hsrc.trans h.symm⟩
    · exact Or.inr ⟨i0.succ, htgt.trans (mem_singleton_iff.1 h).symm⟩

include F hdesc huniq hcrit hfix hfs in
theorem eq_of_pts {x y : MorseSpace J f 0 Λ p q} (h : pts y = pts x) : y = x := by
  have hi : y.image = x.image := by rw [image_eq_pts, image_eq_pts, h]
  revert hi
  refine Quotient.inductionOn₂ y x fun σ τ hi => ?_
  exact Quotient.sound (iso_of_image F hdesc huniq hcrit hfix hfs σ.1 τ.1 σ.2.1 τ.2.1 hi)

/-! ### Isolation of orbits of index difference one -/

include hdesc hcrit hfix hfs in
theorem isolated (hMS : IsMorseSmale F) {c d : X} (hc : c ∈ criticalLocus E f)
    (hd : d ∈ criticalLocus E f) (hind : morseIndex E f d + 1 = morseIndex E f c) {a : X}
    (hac : a ∈ stable F c) (had : a ∈ unstable F d) (ha : a ∉ criticalLocus E f) :
    ∃ N : Set X, IsOpen N ∧ a ∈ N ∧ ∀ z ∈ N, z ∈ stable F c → z ∈ unstable F d →
      ∃ t, z = dflow F t a := by
  obtain ⟨-, e, he⟩ := ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Slice.proved E X M J f F hMS
    c hc d hd a hac had ha
  have hsrc := he ⟨hac, had, rfl⟩
  have hk : morseIndex E f c - morseIndex E f d - 1 = 0 := by omega
  have hsub : ∀ b ∈ e.source, b = ⟨a, hac, had, rfl⟩ := by
    intro b hb
    have h1 : e b = e ⟨a, hac, had, rfl⟩ := by
      funext i
      exact absurd i.isLt (by omega)
    exact e.injOn hb hsrc h1
  obtain ⟨N0, hN0, hN0e⟩ := isOpen_induced_iff.1 e.open_source
  have haN0 : a ∈ N0 := by
    have : (⟨a, hac, had, rfl⟩ : {z : X // z ∈ stable F c ∧ z ∈ unstable F d ∧ f z = f a}) ∈
        Subtype.val ⁻¹' N0 := by
      rw [hN0e]
      exact hsrc
    exact this
  have hflow : ∀ z : X, Continuous fun t : ℝ => dflow F t z := fun z =>
    (continuous_dflow F).comp (continuous_id.prod_mk continuous_const)
  have hflowx : ∀ t : ℝ, Continuous fun z : X => dflow F t z := fun t =>
    (continuous_dflow F).comp (continuous_const.prod_mk continuous_id)
  have hnhds : (fun t => dflow F t a) ⁻¹' N0 ∈ 𝓝 (0 : ℝ) := by
    refine (hN0.preimage (hflow a)).mem_nhds ?_
    show dflow F 0 a ∈ N0
    rw [dflow_zero]
    exact haN0
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  set δ : ℝ := ε / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hIcc : ∀ t ∈ Icc (-δ) δ, dflow F t a ∈ N0 := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hstrict := strictAnti_orbit F hdesc hcrit hfix hfs ha
  have h0 : dflow F 0 a = a := dflow_zero F a
  have hN1 : ∀ᶠ z in 𝓝 a, ∀ t ∈ Icc (-δ) δ, dflow F t z ∈ N0 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have hc2 : Continuous fun v : X × ℝ => dflow F v.2 v.1 :=
      (continuous_dflow F).comp (continuous_snd.prod_mk continuous_fst)
    exact (hN0.preimage hc2).mem_nhds (show dflow F t a ∈ N0 from hIcc t ht)
  have hN2 : ∀ᶠ z in 𝓝 a, f (dflow F δ z) < f a := by
    have h1 : f (dflow F δ a) < f a := by
      have := hstrict hδ0
      simp only [h0] at this
      exact this
    exact ((hfs.continuous.comp (hflowx δ)).tendsto a).eventually (gt_mem_nhds h1)
  have hN3 : ∀ᶠ z in 𝓝 a, f a < f (dflow F (-δ) z) := by
    have h1 : f a < f (dflow F (-δ) a) := by
      have := hstrict (show -δ < 0 by linarith)
      simp only [h0] at this
      exact this
    exact ((hfs.continuous.comp (hflowx (-δ))).tendsto a).eventually (lt_mem_nhds h1)
  obtain ⟨N, hNsub, hNo, haN⟩ := mem_nhds_iff.1 ((hN1.and (hN2.and hN3)))
  refine ⟨N, hNo, haN, fun z hz hzc hzd => ?_⟩
  obtain ⟨hz1, hz2, hz3⟩ := hNsub hz
  have hcont : Continuous fun t => f (dflow F t z) := hfs.continuous.comp (hflow z)
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (show -δ ≤ δ by linarith) hcont.continuousOn
    (show f a ∈ Icc (f (dflow F δ z)) (f (dflow F (-δ) z)) from ⟨le_of_lt hz2, le_of_lt hz3⟩)
  have hmem : (⟨dflow F t z, stable_flow F hzc t, unstable_flow F hzd t, hft⟩ :
      {z : X // z ∈ stable F c ∧ z ∈ unstable F d ∧ f z = f a}) ∈ Subtype.val ⁻¹' N0 :=
    hz1 t ht
  rw [hN0e] at hmem
  have heq : dflow F t z = a := congrArg Subtype.val (hsub _ hmem)
  refine ⟨-t, ?_⟩
  rw [← heq, ← dflow_add, neg_add_cancel, dflow_zero]

/-! ### The two halves of the statement -/

variable {x : MorseSpace J f 0 Λ p q} {r : X} {u0 u1 : ℝ → X}

include hdesc huniq hfix hcrit hfs hfin in
theorem converge (h0 : Line F p.1 r u0) (h1 : Line F r q.1 u1)
    (hx : pts x = range u0 ∪ range u1 ∪ {p.1, r, q.1})
    (s1 s2 : ℝ) (ι : Type) (l : Filter ι) (T : ι → ℝ) (z : ι → X)
    (y : ι → MorseSpace J f 0 Λ p q)
    (hy : ∀ᶠ i in l, (y i).pieces = 1 ∧ (z i, AN.FloerSimplex.vertex 0) ∈ (y i).image)
    (hz : Tendsto z l (𝓝 (u0 s1)))
    (hzT : Tendsto (fun i => F.act (-(T i)) (z i)) l (𝓝 (u1 s2)))
    (hT : Tendsto T l atTop)
    (htr : ∀ B ∈ 𝓝 r, ∃ S : ℝ, ∀ᶠ i in l, ∀ t ∈ Icc S (T i - S), F.act (-t) (z i) ∈ B) :
    Tendsto y l (𝓝 x) := by
  haveI := M.compact
  haveI := M.hausdorff
  have hzT' : Tendsto (fun i => dflow F (T i) (z i)) l (𝓝 (u1 s2)) := hzT
  have hnc : ∀ᶠ i in l, z i ∉ criticalLocus E f :=
    hz.eventually_mem (hfin.isClosed.isOpen_compl.mem_nhds (h0.nc s1))
  have hdat : ∀ᶠ i in l, Line F p.1 q.1 (fun t => dflow F t (z i)) ∧
      pts (y i) = range (fun t => dflow F t (z i)) ∪ {p.1, q.1} := by
    filter_upwards [hy, hnc] with i h1 h2
    exact one_data F hdesc huniq hfix (y i) h1.1 h1.2 h2
  have hflowx : ∀ t : ℝ, Continuous fun v : X => dflow F t v := fun t =>
    (continuous_dflow F).comp (continuous_const.prod_mk continuous_id)
  refine tendsto_of ?_ ?_
  swap
  · intro U hU w hw hwU
    rw [hx] at hw
    rcases hw with (⟨t, rfl⟩ | ⟨t, rfl⟩) | h
    · have h2 : Tendsto (fun i => dflow F (t - s1) (z i)) l (𝓝 (u0 t)) := by
        rw [h0.shift s1 t]
        exact ((hflowx (t - s1)).tendsto _).comp hz
      filter_upwards [h2.eventually_mem (hU.mem_nhds hwU), hdat] with i hi hd
      refine ⟨_, ?_, hi⟩
      rw [hd.2]
      exact Or.inl ⟨t - s1, rfl⟩
    · have h2 : Tendsto (fun i => dflow F (t - s2) (dflow F (T i) (z i))) l (𝓝 (u1 t)) := by
        rw [h1.shift s2 t]
        exact ((hflowx (t - s2)).tendsto _).comp hzT'
      filter_upwards [h2.eventually_mem (hU.mem_nhds hwU), hdat] with i hi hd
      refine ⟨_, ?_, hi⟩
      rw [hd.2]
      exact Or.inl ⟨t - s2 + T i, dflow_add F _ _ _⟩
    · rcases h with h | h | h
      · refine hdat.mono fun i hd => ⟨p.1, ?_, h ▸ hwU⟩
        rw [hd.2]
        exact Or.inr (Or.inl rfl)
      · obtain ⟨S, hS⟩ := htr U (hU.mem_nhds (h ▸ hwU))
        filter_upwards [hS, hT.eventually_ge_atTop (S + S), hdat] with i h2 h3 hd
        refine ⟨dflow F S (z i), ?_, h2 S ⟨le_rfl, by linarith⟩⟩
        rw [hd.2]
        exact Or.inl ⟨S, rfl⟩
      · refine hdat.mono fun i hd => ⟨q.1, ?_, (mem_singleton_iff.1 h) ▸ hwU⟩
        rw [hd.2]
        exact Or.inr (Or.inr rfl)
  · intro U hU hUx
    have hp1 : p.1 ∈ U := hUx (by rw [hx]; exact Or.inr (Or.inl rfl))
    have hru : r ∈ U := hUx (by rw [hx]; exact Or.inr (Or.inr (Or.inl rfl)))
    have hq1 : q.1 ∈ U := hUx (by rw [hx]; exact Or.inr (Or.inr (Or.inr rfl)))
    have hmain : ∀ᶠ i in l, ∀ t, dflow F t (z i) ∈ U := by
      refine Filter.mem_iff_ultrafilter.2 fun μ hμ => ?_
      by_contra hcon
      have hbad : ∀ᶠ i in (μ : Filter ι), ∃ t, dflow F t (z i) ∉ U :=
        (Ultrafilter.eventually_not.2 hcon).mono fun i h => not_forall.1 h
      obtain ⟨ts, hts⟩ := Filter.skolem.1 hbad
      have hzμ : Tendsto z μ (𝓝 (u0 s1)) := hz.mono_left hμ
      have hTμ : Tendsto T μ atTop := hT.mono_left hμ
      have hzTμ : Tendsto (fun i => dflow F (T i) (z i)) μ (𝓝 (u1 s2)) := hzT'.mono_left hμ
      have hanti := anti_orbit F hdesc hfs
      have hrig : ∀ v : X, (∀ s, f (dflow F s v) = f v) → v ∈ criticalLocus E f := by
        intro v hv
        by_contra hne
        have h2 := strictAnti_orbit F hdesc hcrit hfix hfs hne (show (0 : ℝ) < 1 by norm_num)
        simp only [hv] at h2
        exact lt_irrefl _ h2
      rcases ultra_real μ ts with htop | hbot | ⟨c, hc⟩
      rotate_left
      · classical
        set xs : ι → X := fun i => if z i ∈ stable F p.1 then z i else u0 s1 with hxs
        have hmemst : ∀ i, xs i ∈ stable F p.1 := by
          intro i
          by_cases h : z i ∈ stable F p.1
          · simp only [hxs, if_pos h]
            exact h
          · simp only [hxs, if_neg h]
            exact (h0.mem F s1).1
        have hxsz : ∀ᶠ i in (μ : Filter ι), xs i = z i := by
          refine (hdat.filter_mono hμ).mono fun i hd => ?_
          have h := (hd.1.mem F 0).1
          simp only [dflow_zero] at h
          simp only [hxs, if_pos h]
        have hxs' : Tendsto xs μ (𝓝 (u0 s1)) := hzμ.congr' (hxsz.mono fun i h => h.symm)
        have hψ : Continuous fun v : ℝ × X => dflow F (-v.1) v.2 :=
          (continuous_dflow F).comp (continuous_fst.neg.prod_mk continuous_snd)
        have hq' : ∀ v ∈ stable F p.1, Tendsto (fun t => dflow F (-t) v) atTop (𝓝 p.1) := by
          intro v hv
          rw [rev F v]
          exact hv
        have h2 := Topo.tail (fun t v => dflow F (-t) v) hψ (fun v => by simp only [neg_zero, dflow_zero])
          (fun s t v => by simp only [neg_add, dflow_add]) (fun v => -f v) hfs.continuous.neg
          (fun v a b hab => neg_le_neg (hanti v (neg_le_neg hab)))
          (criticalLocus E f) hfin
          (fun v hv => hrig v fun s => by
            have h' := hv (-s)
            simp only [neg_neg] at h'
            exact neg_injective h')
          p.1 μ (u0 s1) xs (fun i => -ts i) hxs' (tendsto_neg_atBot_atTop.comp hbot)
          (hq' _ (h0.mem F s1).1) (fun i => hq' _ (hmemst i)) U hU hp1
        obtain ⟨i, ⟨h3, h4⟩, h5⟩ := ((h2.and hxsz).and hts).exists
        have h3' : dflow F (- -ts i) (xs i) ∈ U := h3
        rw [neg_neg, h4] at h3'
        exact h5 h3'
      · have h2 : Tendsto (fun i => dflow F (ts i) (z i)) μ (𝓝 (dflow F c (u0 s1))) :=
          ((continuous_dflow F).tendsto (c, u0 s1)).comp (hc.prod_mk_nhds hzμ)
        have h3 : dflow F c (u0 s1) ∈ U := by
          have e := h0.shift s1 (s1 + c)
          rw [add_sub_cancel_left] at e
          rw [← e]
          exact hUx (by rw [hx]; exact Or.inl (Or.inl ⟨s1 + c, rfl⟩))
        obtain ⟨i, h4, h5⟩ := ((h2.eventually_mem (hU.mem_nhds h3)).and hts).exists
        exact h5 h4
      rcases ultra_real μ (fun i => ts i - T i) with htop2 | hbot2 | ⟨c, hc⟩
      · classical
        set ws : ι → X := fun i =>
          if z i ∈ unstable F q.1 then dflow F (T i) (z i) else u1 s2 with hws
        have hmemun : ∀ i, ws i ∈ unstable F q.1 := by
          intro i
          by_cases h : z i ∈ unstable F q.1
          · simp only [hws, if_pos h]
            exact unstable_flow F h _
          · simp only [hws, if_neg h]
            exact (h1.mem F s2).2
        have hwsz : ∀ᶠ i in (μ : Filter ι), ws i = dflow F (T i) (z i) := by
          refine (hdat.filter_mono hμ).mono fun i hd => ?_
          have h := (hd.1.mem F 0).2
          simp only [dflow_zero] at h
          simp only [hws, if_pos h]
        have hws' : Tendsto ws μ (𝓝 (u1 s2)) := hzTμ.congr' (hwsz.mono fun i h => h.symm)
        have hq' : ∀ v ∈ unstable F q.1, Tendsto (fun t => dflow F t v) atTop (𝓝 q.1) := by
          intro v hv
          exact Tendsto.comp hv tendsto_neg_atTop_atBot
        have h2 := Topo.tail (dflow F) (continuous_dflow F) (dflow_zero F) (dflow_add F) f
          hfs.continuous hanti (criticalLocus E f) hfin hrig q.1 μ (u1 s2) ws
          (fun i => ts i - T i) hws' htop2 (hq' _ (h1.mem F s2).2) (fun i => hq' _ (hmemun i))
          U hU hq1
        obtain ⟨i, ⟨h3, h4⟩, h5⟩ := ((h2.and hwsz).and hts).exists
        rw [h4, ← dflow_add, sub_add_cancel] at h3
        exact h5 h3
      · obtain ⟨S, hS⟩ := htr U (hU.mem_nhds hru)
        obtain ⟨i, ⟨⟨h2, h3⟩, h4⟩, h5⟩ :=
          ((((hS.filter_mono hμ).and (htop.eventually_ge_atTop S)).and
            (hbot2.eventually_le_atBot (-S))).and hts).exists
        exact h5 (h2 (ts i) ⟨h3, by linarith⟩)
      · have h2 : Tendsto (fun i => dflow F (ts i - T i) (dflow F (T i) (z i))) μ
            (𝓝 (dflow F c (u1 s2))) :=
          ((continuous_dflow F).tendsto (c, u1 s2)).comp (hc.prod_mk_nhds hzTμ)
        have h3 : dflow F c (u1 s2) ∈ U := by
          have e := h1.shift s2 (s2 + c)
          rw [add_sub_cancel_left] at e
          rw [← e]
          exact hUx (by rw [hx]; exact Or.inl (Or.inr ⟨s2 + c, rfl⟩))
        obtain ⟨i, h4, h5⟩ := ((h2.eventually_mem (hU.mem_nhds h3)).and hts).exists
        rw [← dflow_add, sub_add_cancel] at h4
        exact h5 h4
    filter_upwards [hmain, hdat] with i hi hd w hw
    rw [hd.2] at hw
    rcases hw with ⟨t, rfl⟩ | h | h
    · exact hi t
    · rw [h]; exact hp1
    · rw [mem_singleton_iff.1 h]; exact hq1

include hdesc huniq hfix hcrit hfs hfin in
theorem nearby (hMS : IsMorseSmale F)
    (hpq : morseIndex E f p.1 = morseIndex E f q.1 + 2)
    (hp : p.1 ∈ criticalLocus E f) (hq : q.1 ∈ criticalLocus E f) (hr : r ∈ criticalLocus E f)
    (hri : morseIndex E f r = morseIndex E f q.1 + 1)
    (h0 : Line F p.1 r u0) (h1 : Line F r q.1 u1)
    (hx : pts x = range u0 ∪ range u1 ∪ {p.1, r, q.1})
    (s1 s2 : ℝ) (B : Set X) (hB : B ∈ 𝓝 r) : ∃ S : ℝ, 0 < S ∧
    ∀ B1 ∈ 𝓝 (u0 s1), ∀ B2 ∈ 𝓝 (u1 s2), ∀ T0 : ℝ,
    ∃ O ∈ 𝓝 x, ∀ y ∈ O, y = x ∨
      (y.pieces = 1 ∧ ∃ z ∈ B1, (z, AN.FloerSimplex.vertex 0) ∈ y.image ∧
        z ∈ stable F p.1 ∧ z ∈ unstable F q.1 ∧
        ∃ T : ℝ, T0 ≤ T ∧ F.act (-T) z ∈ B2 ∧ ∀ t ∈ Icc S (T - S), F.act (-t) z ∈ B) := by
  haveI := M.compact
  haveI := M.hausdorff
  have hopen_nc : IsOpen (criticalLocus E f)ᶜ := hfin.isClosed.isOpen_compl
  have hflowx : ∀ t : ℝ, Continuous fun v : X => dflow F t v := fun t =>
    (continuous_dflow F).comp (continuous_const.prod_mk continuous_id)
  have hfflow : ∀ t : ℝ, Continuous fun v : X => f (dflow F t v) := fun t =>
    hfs.continuous.comp (hflowx t)
  have hu0f : ∀ t, f r < f (u0 t) := h0.above F hdesc hcrit hfix hfs
  have hu1f : ∀ t, f (u1 t) < f r := h1.below F hdesc hcrit hfix hfs
  have hpf : f r < f p.1 := lt_trans (hu0f 0) (h0.below F hdesc hcrit hfix hfs 0)
  have hqf : f q.1 < f r := lt_trans (h1.above F hdesc hcrit hfix hfs 0) (hu1f 0)
  have hu0x : u0 0 ∈ pts x := by rw [hx]; exact Or.inl (Or.inl ⟨0, rfl⟩)
  have hu1x : u1 0 ∈ pts x := by rw [hx]; exact Or.inl (Or.inr ⟨0, rfl⟩)
  -- no other broken trajectory is close to `x`
  have hex : ∀ᶠ y in 𝓝 x, y.pieces = 2 → y = x := by
    obtain ⟨N0, hN0, ha0, hiso0⟩ := isolated F hdesc hcrit hfix hfs hMS hp hr (by omega)
      (h0.mem F 0).1 (h0.mem F 0).2 (h0.nc 0)
    obtain ⟨N1, hN1, ha1, hiso1⟩ := isolated F hdesc hcrit hfix hfs hMS hr hq (by omega)
      (h1.mem F 0).1 (h1.mem F 0).2 (h1.nc 0)
    have hM0 : IsOpen (N0 ∩ f ⁻¹' Ioi (f r) ∩ (criticalLocus E f)ᶜ) :=
      (hN0.inter (isOpen_Ioi.preimage hfs.continuous)).inter hopen_nc
    have hM1 : IsOpen (N1 ∩ f ⁻¹' Iio (f r) ∩ (criticalLocus E f)ᶜ) :=
      (hN1.inter (isOpen_Iio.preimage hfs.continuous)).inter hopen_nc
    have hU2 : IsOpen (criticalLocus E f \ pts x)ᶜ :=
      (hfin.subset diff_subset).isClosed.isOpen_compl
    filter_upwards [nhds_sub x hU2 (fun w hw h => h.2 hw),
      nhds_meet x hM0 hu0x ⟨⟨ha0, hu0f 0⟩, h0.nc 0⟩,
      nhds_meet x hM1 hu1x ⟨⟨ha1, hu1f 0⟩, h1.nc 0⟩] with y hsub2 hm0 hm1 hk
    obtain ⟨z0, hz0, ⟨hz0N, hz0f⟩, hz0c⟩ := hm0
    obtain ⟨z1, hz1, ⟨hz1N, hz1f⟩, hz1c⟩ := hm1
    obtain ⟨-, -, c, hc, hci, w0, w1, hw0, hw1, hpy⟩ :=
      two_data F hdesc huniq hfix hMS hpq y hk
    have hcx : c ∈ pts x := by
      by_contra h
      exact hsub2 (show c ∈ pts y by rw [hpy]; exact Or.inr (Or.inr (Or.inl rfl))) ⟨hc, h⟩
    have hcr : c = r := by
      rw [hx] at hcx
      rcases hcx with (⟨t, ht⟩ | ⟨t, ht⟩) | h | h | h
      · exact absurd (ht.symm ▸ hc : u0 t ∈ criticalLocus E f) (h0.nc t)
      · exact absurd (ht.symm ▸ hc : u1 t ∈ criticalLocus E f) (h1.nc t)
      · rw [h] at hci
        omega
      · exact h
      · rw [mem_singleton_iff.1 h] at hci
        omega
    rw [hcr] at hw0 hw1 hpy
    have e0 : range w0 = range u0 := by
      rw [hpy] at hz0
      rcases hz0 with (⟨t, ht⟩ | ⟨t, ht⟩) | h | h | h
      · have hm := hw0.mem F t
        rw [ht] at hm
        obtain ⟨τ, hτ⟩ := hiso0 z0 hz0N hm.1 hm.2
        exact hw0.range_eq F h0 t τ (ht.trans (hτ.trans (h0.eq_flow F τ).symm))
      · rw [← ht] at hz0f
        exact absurd (hw1.below F hdesc hcrit hfix hfs t) (not_lt.2 (le_of_lt hz0f))
      · exact absurd (h.symm ▸ hp : z0 ∈ criticalLocus E f) hz0c
      · exact absurd (h.symm ▸ hr : z0 ∈ criticalLocus E f) hz0c
      · exact absurd ((mem_singleton_iff.1 h).symm ▸ hq : z0 ∈ criticalLocus E f) hz0c
    have e1 : range w1 = range u1 := by
      rw [hpy] at hz1
      rcases hz1 with (⟨t, ht⟩ | ⟨t, ht⟩) | h | h | h
      · rw [← ht] at hz1f
        exact absurd (hw0.above F hdesc hcrit hfix hfs t) (not_lt.2 (le_of_lt hz1f))
      · have hm := hw1.mem F t
        rw [ht] at hm
        obtain ⟨τ, hτ⟩ := hiso1 z1 hz1N hm.1 hm.2
        exact hw1.range_eq F h1 t τ (ht.trans (hτ.trans (h1.eq_flow F τ).symm))
      · exact absurd (h.symm ▸ hp : z1 ∈ criticalLocus E f) hz1c
      · exact absurd (h.symm ▸ hr : z1 ∈ criticalLocus E f) hz1c
      · exact absurd ((mem_singleton_iff.1 h).symm ▸ hq : z1 ∈ criticalLocus E f) hz1c
    exact eq_of_pts F hdesc huniq hcrit hfix hfs (by rw [hpy, hx, e0, e1])
  -- the energy window around `f r`
  have hcomp : IsCompact (pts x) := by
    have e : pts x = (range u0 ∪ {p.1, r}) ∪ (range u1 ∪ {r, q.1}) := by
      rw [hx]
      ext w
      simp only [mem_union, mem_insert_iff, mem_singleton_iff]
      tauto
    rw [e]
    exact (isCompact_range_union (h0.cont F) h0.bot h0.top).union
      (isCompact_range_union (h1.cont F) h1.bot h1.top)
  have hC : IsCompact (f '' (pts x \ interior B)) :=
    (hcomp.diff isOpen_interior).image hfs.continuous
  have hrC : f r ∉ f '' (pts x \ interior B) := by
    rintro ⟨w, ⟨hw, hwB⟩, hfw⟩
    rw [hx] at hw
    rcases hw with (⟨t, rfl⟩ | ⟨t, rfl⟩) | h | h | h
    · exact (ne_of_gt (hu0f t)) hfw
    · exact (ne_of_lt (hu1f t)) hfw
    · rw [h] at hfw
      exact (ne_of_gt hpf) hfw
    · rw [h] at hwB
      exact hwB (mem_interior_iff_mem_nhds.2 hB)
    · rw [mem_singleton_iff.1 h] at hfw
      exact (ne_of_lt hqf) hfw
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hC.isClosed.isOpen_compl.mem_nhds hrC)
  set δ : ℝ := ε / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set U : Set X := interior B ∪ f ⁻¹' Iio (f r - δ) ∪ f ⁻¹' Ioi (f r + δ) with hUdef
  have hU : IsOpen U := (isOpen_interior.union (isOpen_Iio.preimage hfs.continuous)).union
    (isOpen_Ioi.preimage hfs.continuous)
  have hUx : pts x ⊆ U := by
    intro w hw
    by_cases h : w ∈ interior B
    · exact Or.inl (Or.inl h)
    have h2 : f w ∉ Metric.ball (f r) ε := fun hb => hball hb ⟨w, ⟨hw, h⟩, rfl⟩
    rw [Metric.mem_ball, Real.dist_eq, not_lt] at h2
    rcases le_abs.1 h2 with h3 | h3
    · exact Or.inr (show f r + δ < f w by linarith)
    · exact Or.inl (Or.inr (show f w < f r - δ by linarith))
  have e0 : ∀ᶠ t : ℝ in atTop, f (u0 (s1 + t)) < f r + δ := by
    have h : Tendsto (fun t : ℝ => f (u0 (s1 + t))) atTop (𝓝 (f r)) :=
      (hfs.continuous.tendsto r).comp
        (h0.top.comp (tendsto_atTop_add_const_left _ s1 tendsto_id))
    exact h.eventually (gt_mem_nhds (by linarith))
  have e1 : ∀ᶠ t : ℝ in atTop, f r - δ < f (u1 (s2 - t)) := by
    have h2 : Tendsto (fun t : ℝ => s2 - t) atTop atBot := by
      simpa only [sub_eq_add_neg] using
        tendsto_atBot_add_const_left atTop s2 tendsto_neg_atTop_atBot
    have h : Tendsto (fun t : ℝ => f (u1 (s2 - t))) atTop (𝓝 (f r)) :=
      (hfs.continuous.tendsto r).comp (h1.bot.comp h2)
    exact h.eventually (lt_mem_nhds (by linarith))
  obtain ⟨S, ⟨hS1, hS2⟩, hS0⟩ := ((e0.and e1).and (eventually_gt_atTop (0 : ℝ))).exists
  refine ⟨S, hS0, fun B1 hB1 B2 hB2 T0 => ?_⟩
  have hs0 : dflow F T0 (u0 s1) = u0 (s1 + T0) := by
    have e := h0.shift s1 (s1 + T0)
    rw [add_sub_cancel_left] at e
    exact e.symm
  have hsS : dflow F S (u0 s1) = u0 (s1 + S) := by
    have e := h0.shift s1 (s1 + S)
    rw [add_sub_cancel_left] at e
    exact e.symm
  have hsm : dflow F (-S) (u1 s2) = u1 (s2 - S) := by
    have e := h1.shift s2 (s2 - S)
    rw [show s2 - S - s2 = -S by ring] at e
    exact e.symm
  set N1 : Set X := interior B1 ∩ (criticalLocus E f)ᶜ ∩ {v | f r < f (dflow F T0 v)} ∩
    {v | f (dflow F S v) < f r + δ} with hN1def
  set N2 : Set X := interior B2 ∩ (criticalLocus E f)ᶜ ∩ {v | f v < f r} ∩
    {v | f r - δ < f (dflow F (-S) v)} with hN2def
  have hN1o : IsOpen N1 := ((isOpen_interior.inter hopen_nc).inter
    (isOpen_lt continuous_const (hfflow T0))).inter (isOpen_lt (hfflow S) continuous_const)
  have hN2o : IsOpen N2 := ((isOpen_interior.inter hopen_nc).inter
    (isOpen_lt hfs.continuous continuous_const)).inter (isOpen_lt continuous_const (hfflow (-S)))
  have hm1 : u0 s1 ∈ N1 := by
    refine ⟨⟨⟨mem_interior_iff_mem_nhds.2 hB1, h0.nc s1⟩, ?_⟩, ?_⟩
    · show f r < f (dflow F T0 (u0 s1))
      rw [hs0]
      exact hu0f _
    · show f (dflow F S (u0 s1)) < f r + δ
      rw [hsS]
      exact hS1
  have hm2 : u1 s2 ∈ N2 := by
    refine ⟨⟨⟨mem_interior_iff_mem_nhds.2 hB2, h1.nc s2⟩, hu1f s2⟩, ?_⟩
    show f r - δ < f (dflow F (-S) (u1 s2))
    rw [hsm]
    exact hS2
  have hu0s : u0 s1 ∈ pts x := by rw [hx]; exact Or.inl (Or.inl ⟨s1, rfl⟩)
  have hu1s : u1 s2 ∈ pts x := by rw [hx]; exact Or.inl (Or.inr ⟨s2, rfl⟩)
  refine ⟨{y | (y.pieces = 2 → y = x) ∧ pts y ⊆ U ∧ (∃ w ∈ pts y, w ∈ N1) ∧
    ∃ w ∈ pts y, w ∈ N2}, ?_, ?_⟩
  · filter_upwards [hex, nhds_sub x hU hUx, nhds_meet x hN1o hu0s hm1,
      nhds_meet x hN2o hu1s hm2] with y a b c d
    exact ⟨a, b, c, d⟩
  rintro y ⟨h2, hsubU, ⟨z, hz, ⟨⟨hzB, hzc⟩, hzT0⟩, hzS⟩, ⟨w, hw, ⟨⟨hwB, hwc⟩, hwf⟩, hwS⟩⟩
  by_cases hyx : y = x
  · exact Or.inl hyx
  refine Or.inr ?_
  have hk : y.pieces = 1 :=
    (pieces_le F hdesc huniq hfix hMS hpq y).resolve_right fun h => hyx (h2 h)
  obtain ⟨hl, hpy⟩ := one_data F hdesc huniq hfix y hk hz hzc
  have hzmem := hl.mem F 0
  simp only [dflow_zero] at hzmem
  refine ⟨hk, z, interior_subset hzB, hz, hzmem.1, hzmem.2, ?_⟩
  rw [hpy] at hw
  obtain ⟨T, hTw⟩ : ∃ T : ℝ, dflow F T z = w := by
    rcases hw with ⟨T, h⟩ | h | h
    · exact ⟨T, h⟩
    · exact absurd (h.symm ▸ hp : w ∈ criticalLocus E f) hwc
    · exact absurd ((mem_singleton_iff.1 h).symm ▸ hq : w ∈ criticalLocus E f) hwc
  have hanti := anti_orbit F hdesc hfs z
  have hT : T0 ≤ T := by
    by_contra h
    have h3 : f (dflow F T0 z) ≤ f (dflow F T z) := hanti (le_of_lt (not_le.1 h))
    rw [hTw] at h3
    exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le hzT0 h3) (le_of_lt hwf))
  refine ⟨T, hT, ?_, fun t ht => ?_⟩
  · show dflow F T z ∈ B2
    rw [hTw]
    exact interior_subset hwB
  show dflow F t z ∈ B
  have htU : dflow F t z ∈ U := hsubU (by rw [hpy]; exact Or.inl ⟨t, rfl⟩)
  have h3 : f (dflow F t z) < f r + δ := lt_of_le_of_lt (hanti ht.1) hzS
  have h4 : f r - δ < f (dflow F t z) := by
    have e : dflow F (-S) w = dflow F (T - S) z := by
      rw [← hTw, ← dflow_add, neg_add_eq_sub]
    have h5 : f r - δ < f (dflow F (-S) w) := hwS
    rw [e] at h5
    exact lt_of_lt_of_le h5 (hanti ht.2)
  rcases htU with (h | h) | h
  · exact interior_subset h
  · have h' : f (dflow F t z) < f r - δ := h
    linarith
  · have h' : f r + δ < f (dflow F t z) := h
    linarith

/-! ### The statement -/

theorem proved :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (J : CompatibleJ M) (f : X → ℝ)
      (F : GradientFlow J f),
      IsMorseSmale F → ∀ (Λ : Type) (p q : X × Λ), trajectoryDimension E f 0 p.1 q.1 = 1 →
      ∀ x : MorseSpace J f 0 Λ p q, x.pieces = 2 →
      ∃ r ∈ criticalLocus E f, p.1 ∈ criticalLocus E f ∧ q.1 ∈ criticalLocus E f ∧
        morseIndex E f r + 1 = morseIndex E f p.1 ∧
        morseIndex E f q.1 + 1 = morseIndex E f r ∧
      ∃ u0 u1 : ℝ → X,
        (∀ t, u0 t = F.act (-t) (u0 0)) ∧ (∀ t, u1 t = F.act (-t) (u1 0)) ∧
        Tendsto u0 atBot (𝓝 p.1) ∧ Tendsto u0 atTop (𝓝 r) ∧
        Tendsto u1 atBot (𝓝 r) ∧ Tendsto u1 atTop (𝓝 q.1) ∧
        (∀ (s1 s2 : ℝ) (ι : Type) (l : Filter ι) (T : ι → ℝ) (z : ι → X)
            (y : ι → MorseSpace J f 0 Λ p q),
          (∀ᶠ i in l, (y i).pieces = 1 ∧ (z i, AN.FloerSimplex.vertex 0) ∈ (y i).image) →
          Tendsto z l (𝓝 (u0 s1)) → Tendsto (fun i => F.act (-(T i)) (z i)) l (𝓝 (u1 s2)) →
          Tendsto T l atTop →
          (∀ B ∈ 𝓝 r, ∃ S : ℝ, ∀ᶠ i in l, ∀ t ∈ Icc S (T i - S), F.act (-t) (z i) ∈ B) →
          Tendsto y l (𝓝 x)) ∧
        ∀ (s1 s2 : ℝ) (B : Set X), B ∈ 𝓝 r → ∃ S : ℝ, 0 < S ∧
          ∀ B1 ∈ 𝓝 (u0 s1), ∀ B2 ∈ 𝓝 (u1 s2), ∀ T0 : ℝ,
          ∃ O ∈ 𝓝 x, ∀ y ∈ O, y = x ∨
            (y.pieces = 1 ∧ ∃ z ∈ B1, (z, AN.FloerSimplex.vertex 0) ∈ y.image ∧
              z ∈ stable F p.1 ∧ z ∈ unstable F q.1 ∧
              ∃ T : ℝ, T0 ≤ T ∧ F.act (-T) z ∈ B2 ∧ ∀ t ∈ Icc S (T - S), F.act (-t) z ∈ B) := by
  intro E _ _ X _ _ M J f F hMS Λ p q hdim x hx2
  haveI := M.compact
  haveI := M.hausdorff
  haveI := M.symp.manifold
  haveI := M.symp.finite
  have hfs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f := hMS.1.1
  have hex := ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.proved E X M
  obtain ⟨-, huniq, hdesc, hfixed⟩ := hex.1 J f hfs
  have hfin : (criticalLocus E f).Finite := hex.2.1 f hMS.1
  have hcrit : ∀ x : X, x ∈ criticalLocus E f ↔ MC.gradient J f x = 0 := fun x =>
    ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.mem_criticalLocus_iff M J f hfs x
  have hfix : ∀ x ∈ criticalLocus E f, ∀ t, F.act t x = x := fun x hx => (hfixed F x).1 hx
  have hpq : morseIndex E f p.1 = morseIndex E f q.1 + 2 := by
    unfold trajectoryDimension at hdim
    omega
  obtain ⟨hp, hq, r, hr, hri, u0, u1, h0, h1, hx⟩ :=
    two_data F hdesc huniq hfix hMS hpq x hx2
  refine ⟨r, hr, hp, hq, by omega, by omega, u0, u1, h0.eq_flow F, h1.eq_flow F, h0.bot, h0.top,
    h1.bot, h1.top, ?_, ?_⟩
  · intro s1 s2 ι l T z y hy hz hzT hT htr
    exact converge F hdesc huniq hcrit hfix hfs hfin h0 h1 hx s1 s2 ι l T z y hy hz hzT hT htr
  · intro s1 s2 B hB
    exact nearby F hdesc huniq hcrit hfix hfs hfin hMS hpq hp hq hr hri h0 h1 hx s1 s2 B hB

end ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Neigh
