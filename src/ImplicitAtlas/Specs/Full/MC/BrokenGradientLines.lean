import Mathlib
import ImplicitAtlas.Specs.Full.MC.MorseSmale
import ImplicitAtlas.Specs.Full.AN.Floer.MorseSimplex

/-!
# Broken Morse trajectories (Pardon, Definition 10.5.1)

`ImplicitAtlas.Full.MC.MorseTrajectory J f n Λ`: the data of a broken gradient trajectory of
`H + f` on `M × Δⁿ` (Pardon v6, p. 107, Definition 10.5.1). A trajectory of type `(σₙ, p, q)`
consists of
* (i) an integer `k ≥ 1`;
* (ii) a broken Morse flow line `𝓁 : ∐₁ᵏ ℝ → Δⁿ` from vertex `0` to vertex `n` (an
  `AN.FloerMorsePath n k`, `MC.HF02`);
* (iii) for `i = 1, …, k`, a piece `uᵢ : ℝ → M` running from the critical point
  `crit i` to `crit (i+1)`: the `i`-th piece solves the flow equation of `MC01.descentLine` and runs from the
  critical point `crit i` to `crit (i+1)`; constant pieces are allowed;
* (iv) the `π`-labels of `p` and `q` agree.

An *isomorphism* is a translation of each factor of `∐₁ᵏ ℝ` respecting the ordering (so `k = k′`
and `u = u′ ∘ ι`, `𝓁 = 𝓁′ ∘ ι`); a trajectory is *stable* iff its automorphism group is finite.
By [Weh12, Remark 2.1 (iii), Theorem 2.3] this is so exactly when no piece is constant
(`StabilityStatement`).
-/

noncomputable section
open Filter Topology
namespace ImplicitAtlas.Full.MC

/-! ### Ends of lines and simultaneous translation -/

/-- The line `u : ℝ → M` runs from `p` (as `t → -∞`) to `q` (as `t → +∞`). -/
def lineEnds {M : Type} [TopologicalSpace M] (u : ℝ → M) (p q : M) : Prop :=
  Tendsto u atBot (𝓝 p) ∧ Tendsto u atTop (𝓝 q)

/-- The pair `(l, u)` is a common translate of the pair `(l', u')`: for one `a`,
`l t = l' (t + a)` and `u t = u' (t + a)` for all `t`. -/
def simultaneousShift {P M : Type} (l l' : ℝ → P) (u u' : ℝ → M) : Prop :=
  ∃ a : ℝ, ∀ t : ℝ, l t = l' (t + a) ∧ u t = u' (t + a)

theorem tendsto_add_const_atBot' (a : ℝ) : Tendsto (fun t : ℝ => t + a) atBot atBot := by
  rw [tendsto_atBot]
  intro b
  have h : ∀ᶠ t : ℝ in atBot, t ≤ b - a := tendsto_atBot.1 tendsto_id _
  exact h.mono fun t ht => by linarith

theorem tendsto_add_const_atTop' (a : ℝ) : Tendsto (fun t : ℝ => t + a) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  have h : ∀ᶠ t : ℝ in atTop, b - a ≤ t := tendsto_atTop.1 tendsto_id _
  exact h.mono fun t ht => by linarith

theorem tendsto_shift_atBot (a : ℝ) {M : Type} [TopologicalSpace M] (u : ℝ → M) (p : M) :
    Tendsto (fun t => u (t + a)) atBot (𝓝 p) ↔ Tendsto u atBot (𝓝 p) := by
  constructor
  · intro h
    refine (h.comp (tendsto_add_const_atBot' (-a))).congr' (Filter.Eventually.of_forall fun t => ?_)
    show u (t + -a + a) = u t
    congr 1
    ring
  · intro h
    exact h.comp (tendsto_add_const_atBot' a)

theorem tendsto_shift_atTop (a : ℝ) {M : Type} [TopologicalSpace M] (u : ℝ → M) (q : M) :
    Tendsto (fun t => u (t + a)) atTop (𝓝 q) ↔ Tendsto u atTop (𝓝 q) := by
  constructor
  · intro h
    refine (h.comp (tendsto_add_const_atTop' (-a))).congr' (Filter.Eventually.of_forall fun t => ?_)
    show u (t + -a + a) = u t
    congr 1
    ring
  · intro h
    exact h.comp (tendsto_add_const_atTop' a)

theorem lineEnds_shift {M : Type} [TopologicalSpace M] (a : ℝ) (u : ℝ → M) (p q : M) :
    lineEnds (fun t => u (t + a)) p q ↔ lineEnds u p q :=
  ⟨fun h => ⟨(tendsto_shift_atBot a u p).mp h.1, (tendsto_shift_atTop a u q).mp h.2⟩,
    fun h => ⟨(tendsto_shift_atBot a u p).mpr h.1, (tendsto_shift_atTop a u q).mpr h.2⟩⟩

/-! ### Morse trajectories -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {M : GW.ClosedSymplectic E X} (J : CompatibleJ M) (f : X → ℝ) (n : ℕ) (Λ : Type)

/-- A Morse trajectory of type `(σₙ, p, q)`, Definition 10.5.1: `k ≥ 1` pieces; `line` is the
broken Morse flow line `𝓁 : ∐₁ᵏ ℝ → Δⁿ` from vertex `0` to vertex `n`; `u i` is the `i`-th piece
of the broken gradient line of `H` on `M`, running from the critical point `crit i` to
`crit (i+1)`; `labelFrom`/`labelTo` are the `π`-labels of `p` and `q`. -/
structure MorseTrajectory (J : CompatibleJ M) (f : X → ℝ) (n : ℕ) (Λ : Type) where
  /-- The number `k ≥ 1` of pieces (Definition 10.5.1 (i)). -/
  k : ℕ
  positive : 0 < k
  /-- The broken Morse flow line `𝓁 : ∐₁ᵏ ℝ → Δⁿ` from vertex `0` to vertex `n`
  (Definition 10.5.1 (ii)); constant pieces are allowed. -/
  line : AN.FloerMorsePath n k
  /-- The pieces `uᵢ : ℝ → M`, `i = 1, …, k` (Definition 10.5.1 (iii)). -/
  u : Fin k → ℝ → X
  /-- The critical points: the `i`-th piece runs from `crit i` to `crit (i+1)`, `i = 0, …, k`. -/
  crit : Fin (k + 1) → X
  critLocus : ∀ i, crit i ∈ criticalLocus E f
  /-- Each piece solves the negative gradient flow equation `-J ∇f` (constant pieces allowed). -/
  flow : ∀ i, descentLine J f (u i)
  /-- Each piece runs from `crit i` to `crit (i+1)`, in the limit at `-∞` resp. `+∞`. -/
  ends : ∀ i : Fin k, lineEnds (u i) (crit i.castSucc) (crit i.succ)
  /-- The `π`-label of the starting point `p`. -/
  labelFrom : Λ
  /-- The `π`-label of the end point `q`. -/
  labelTo : Λ
  /-- Definition 10.5.1 (iv): the `π`-components of `p` and `q` agree. -/
  label_agree : labelFrom = labelTo

/-- The starting point `p ∈ P = crit(H) × π`. -/
def MorseTrajectory.source {J : CompatibleJ M} {f : X → ℝ} {n : ℕ} {Λ : Type}
    (σ : MorseTrajectory J f n Λ) : X × Λ := (σ.crit ⟨0, Nat.succ_pos σ.k⟩, σ.labelFrom)

/-- The end point `q ∈ P`. -/
def MorseTrajectory.target {J : CompatibleJ M} {f : X → ℝ} {n : ℕ} {Λ : Type}
    (σ : MorseTrajectory J f n Λ) : X × Λ :=
  (σ.crit (Fin.last σ.k), σ.labelTo)

/-- Isomorphism of Morse trajectories (Definition 10.5.1): `k = k′` and a translation of each
factor of `∐₁ᵏ ℝ`, respecting the ordering, with `𝓁 = 𝓁′ ∘ ι` and `u = u′ ∘ ι`. -/
def TrajectoryIso {J : CompatibleJ M} {f : X → ℝ} {n : ℕ} {Λ : Type}
    (σ τ : MorseTrajectory J f n Λ) : Prop :=
  ∃ hk : σ.k = τ.k, ∀ i : Fin σ.k,
    simultaneousShift (σ.line.line i) (τ.line.line (Fin.cast hk i)) (σ.u i) (τ.u (Fin.cast hk i))

theorem TrajectoryIso.refl {J : CompatibleJ M} {f : X → ℝ} {n : ℕ} {Λ : Type}
    (σ : MorseTrajectory J f n Λ) : TrajectoryIso σ σ :=
  ⟨rfl, fun i => ⟨0, fun t => ⟨by simp, by simp⟩⟩⟩

theorem TrajectoryIso.symm {J : CompatibleJ M} {f : X → ℝ} {n : ℕ} {Λ : Type}
    {σ τ : MorseTrajectory J f n Λ} (h : TrajectoryIso σ τ) :
    TrajectoryIso τ σ := by
  obtain ⟨hk, ha⟩ := h
  choose b hb using ha
  have hjj : ∀ j : Fin τ.k, Fin.cast hk (Fin.cast hk.symm j) = j := fun j => Fin.ext rfl
  refine ⟨hk.symm, fun j => ⟨-b (Fin.cast hk.symm j),
    fun t => ⟨?_, ?_⟩⟩⟩
  · have h1 := (hb (Fin.cast hk.symm j) (t + -b (Fin.cast hk.symm j))).1
    rw [hjj] at h1
    rw [h1]
    congr 1
    ring
  · have h1 := (hb (Fin.cast hk.symm j) (t + -b (Fin.cast hk.symm j))).2
    rw [hjj] at h1
    rw [h1]
    congr 1
    ring

theorem TrajectoryIso.trans {J : CompatibleJ M} {f : X → ℝ} {n : ℕ} {Λ : Type}
    {σ τ ρ : MorseTrajectory J f n Λ} (h₁ : TrajectoryIso σ τ)
    (h₂ : TrajectoryIso τ ρ) : TrajectoryIso σ ρ := by
  obtain ⟨hk, ha⟩ := h₁
  obtain ⟨hk', ha'⟩ := h₂
  choose b hb using ha
  choose b' hb' using ha'
  have hct : ∀ i : Fin σ.k, Fin.cast (hk.trans hk') i = Fin.cast hk' (Fin.cast hk i) :=
    fun i => Fin.ext rfl
  refine ⟨hk.trans hk', fun i => ⟨b i + b' (Fin.cast hk i),
    fun t => ⟨?_, ?_⟩⟩⟩
  · rw [hct i, (hb i t).1, (hb' (Fin.cast hk i) (t + b i)).1, add_assoc]
  · rw [hct i, (hb i t).2, (hb' (Fin.cast hk i) (t + b i)).2, add_assoc]

instance trajectoryIsoEquivalence {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
    (J : CompatibleJ M) (f : X → ℝ) (n : ℕ) (Λ : Type) :
    Equivalence (TrajectoryIso (J := J) (f := f) (n := n) (Λ := Λ)) :=
  ⟨TrajectoryIso.refl, TrajectoryIso.symm, TrajectoryIso.trans⟩

theorem TrajectoryIso.k_eq {J : CompatibleJ M} {f : X → ℝ} {n : ℕ} {Λ : Type}
    {σ τ : MorseTrajectory J f n Λ} (h : TrajectoryIso σ τ) : σ.k = τ.k := h.1

/-- The last piece of a trajectory (which exists since `k ≥ 1`). -/
def MorseTrajectory.lastPiece {J : CompatibleJ M} {f : X → ℝ} {n : ℕ} {Λ : Type}
    (σ : MorseTrajectory J f n Λ) : Fin σ.k :=
  ⟨σ.k - 1, Nat.sub_lt σ.positive Nat.zero_lt_one⟩

@[simp] theorem MorseTrajectory.lastPiece_succ {J : CompatibleJ M} {f : X → ℝ} {n : ℕ} {Λ : Type}
    (σ : MorseTrajectory J f n Λ) : σ.lastPiece.succ = Fin.last σ.k :=
  Fin.ext (Nat.sub_add_cancel (Nat.succ_le_of_lt σ.positive))

/-- The vertices of the simplex are pairwise distinct. -/
theorem FloerSimplex_vertex_injective (n : ℕ) :
    Function.Injective (AN.FloerSimplex.vertex (n := n)) := by
  intro a b hab
  by_contra hne
  have h : (AN.FloerSimplex.vertex a : Fin n → ℝ) = AN.FloerSimplex.vertex b :=
    congrArg (fun v : AN.FloerSimplex n => (v : Fin n → ℝ)) hab
  have ha : a.val < n + 1 := a.isLt
  have hb : b.val < n + 1 := b.isLt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt' : a.val < b.val := hlt
    have h1 := congrFun h ⟨n - a.val - 1, by omega⟩
    dsimp only [AN.FloerSimplex.vertex] at h1
    rw [if_neg (by omega), if_pos (by omega)] at h1
    norm_num at h1
  · have hgt' : b.val < a.val := hgt
    obtain ⟨j, hj⟩ : ∃ j : Fin n, (j : ℕ) = n - b.val - 1 := ⟨⟨_, by omega⟩, rfl⟩
    have h1 := congrFun h j
    dsimp only [AN.FloerSimplex.vertex] at h1
    rw [hj] at h1
    have c1 : ¬ n ≤ n - b.val - 1 + b.val := by omega
    have c2 : n ≤ n - b.val - 1 + a.val := by omega
    rw [if_neg c1, if_pos c2] at h1
    norm_num at h1
section
variable (M : GW.ClosedSymplectic E X)

theorem TrajectoryIso.crit_castSucc {J : CompatibleJ M} {f : X → ℝ} {n : ℕ} {Λ : Type}
    {σ τ : MorseTrajectory J f n Λ} (h : TrajectoryIso σ τ) (j : Fin σ.k) :
    τ.crit (Fin.cast (congrArg (fun k => k + 1) h.1) j.castSucc) = σ.crit j.castSucc := by
  haveI := M.hausdorff
  obtain ⟨hk, ha⟩ := h
  obtain ⟨b, hb⟩ := ha j
  have hcast : Fin.cast (congrArg (fun k => k + 1) hk) j.castSucc = (Fin.cast hk j).castSucc :=
    Fin.ext rfl
  rw [hcast]
  have h1 : Tendsto (fun t => τ.u (Fin.cast hk j) (t + b)) atBot (𝓝 (σ.crit j.castSucc)) := by
    have h2 := (σ.ends j).1
    rw [show σ.u j = fun t => τ.u (Fin.cast hk j) (t + b) from funext fun t => (hb t).2] at h2
    exact h2
  rw [tendsto_shift_atBot b] at h1
  exact (tendsto_nhds_unique h1 (τ.ends (Fin.cast hk j)).1).symm

theorem TrajectoryIso.crit_last {J : CompatibleJ M} {f : X → ℝ} {n : ℕ} {Λ : Type}
    {σ τ : MorseTrajectory J f n Λ} (h : TrajectoryIso σ τ) :
    τ.crit (Fin.cast (congrArg (fun k => k + 1) h.1) (Fin.last σ.k)) = σ.crit (Fin.last σ.k) := by
  haveI := M.hausdorff
  obtain ⟨hk, ha⟩ := h
  obtain ⟨b, hb⟩ := ha σ.lastPiece
  have hcast : Fin.cast (congrArg (fun k => k + 1) hk) (Fin.last σ.k) =
      (Fin.cast hk σ.lastPiece).succ := by
    rw [← σ.lastPiece_succ]
    exact Fin.ext rfl
  rw [hcast]
  have hs : (Fin.cast hk σ.lastPiece).succ = Fin.last τ.k := Fin.ext (by
    show σ.k - 1 + 1 = τ.k
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt σ.positive), hk])
  rw [hs]
  have h1 : Tendsto (fun t => τ.u (Fin.cast hk σ.lastPiece) (t + b)) atTop
      (𝓝 (σ.crit σ.lastPiece.succ)) := by
    have h2 := (σ.ends σ.lastPiece).2
    rw [show σ.u σ.lastPiece = fun t => τ.u (Fin.cast hk σ.lastPiece) (t + b) from
      funext fun t => (hb t).2] at h2
    exact h2
  rw [tendsto_shift_atTop b] at h1
  have h2 : Tendsto (τ.u (Fin.cast hk σ.lastPiece)) atTop
      (𝓝 (τ.crit (Fin.cast hk σ.lastPiece).succ)) := (τ.ends (Fin.cast hk σ.lastPiece)).2
  rw [hs] at h2
  rw [← σ.lastPiece_succ]
  exact (tendsto_nhds_unique h1 h2).symm
/-- Isomorphisms carry the critical points to the critical points. -/
theorem TrajectoryIso.crit {J : CompatibleJ M} {f : X → ℝ} {n : ℕ} {Λ : Type}
    {σ τ : MorseTrajectory J f n Λ} (h : TrajectoryIso σ τ) (i : Fin (σ.k + 1)) :
    τ.crit (Fin.cast (congrArg (fun k => k + 1) h.1) i) = σ.crit i := by
  refine Fin.lastCases (TrajectoryIso.crit_last (M := M) h)
    (fun j => TrajectoryIso.crit_castSucc (M := M) h j) i

theorem TrajectoryIso.vertex_castSucc {J : CompatibleJ M} {f : X → ℝ} {n : ℕ} {Λ : Type}
    {σ τ : MorseTrajectory J f n Λ} (h : TrajectoryIso σ τ) (j : Fin σ.k) :
    τ.line.vertex (Fin.cast (congrArg (fun k => k + 1) h.1) j.castSucc) =
      σ.line.vertex j.castSucc := by
  haveI := M.hausdorff
  obtain ⟨hk, ha⟩ := h
  obtain ⟨b, hb⟩ := ha j
  have hcast : Fin.cast (congrArg (fun k => k + 1) hk) j.castSucc = (Fin.cast hk j).castSucc :=
    Fin.ext rfl
  rw [hcast]
  have h1 : Tendsto (fun t => τ.line.line (Fin.cast hk j) (t + b)) atBot
      (𝓝 (AN.FloerSimplex.vertex (σ.line.vertex j.castSucc))) := by
    have h2 := σ.line.leftLimit j
    rw [show σ.line.line j = fun t => τ.line.line (Fin.cast hk j) (t + b) from
      funext fun t => (hb t).1] at h2
    exact h2
  rw [tendsto_shift_atBot b] at h1
  have h3 := tendsto_nhds_unique h1 (τ.line.leftLimit (Fin.cast hk j))
  exact (FloerSimplex_vertex_injective n h3).symm

theorem TrajectoryIso.vertex_last {J : CompatibleJ M} {f : X → ℝ} {n : ℕ} {Λ : Type}
    {σ τ : MorseTrajectory J f n Λ} (h : TrajectoryIso σ τ) :
    τ.line.vertex (Fin.cast (congrArg (fun k => k + 1) h.1) (Fin.last σ.k)) =
      σ.line.vertex (Fin.last σ.k) := by
  haveI := M.hausdorff
  obtain ⟨hk, ha⟩ := h
  obtain ⟨b, hb⟩ := ha σ.lastPiece
  have hcast : Fin.cast (congrArg (fun k => k + 1) hk) (Fin.last σ.k) =
      (Fin.cast hk σ.lastPiece).succ := by
    rw [← σ.lastPiece_succ]
    exact Fin.ext rfl
  rw [hcast]
  have hs : (Fin.cast hk σ.lastPiece).succ = Fin.last τ.k := Fin.ext (by
    show σ.k - 1 + 1 = τ.k
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt σ.positive), hk])
  rw [hs]
  have h1 : Tendsto (fun t => τ.line.line (Fin.cast hk σ.lastPiece) (t + b)) atTop
      (𝓝 (AN.FloerSimplex.vertex (σ.line.vertex σ.lastPiece.succ))) := by
    have h2 := σ.line.rightLimit σ.lastPiece
    rw [show σ.line.line σ.lastPiece = fun t => τ.line.line (Fin.cast hk σ.lastPiece) (t + b)
      from funext fun t => (hb t).1] at h2
    exact h2
  rw [tendsto_shift_atTop b] at h1
  have h2 := tendsto_nhds_unique h1 (by
    have h4 := τ.line.rightLimit (Fin.cast hk σ.lastPiece)
    rw [hs] at h4
    exact h4)
  rw [← σ.lastPiece_succ]
  exact (FloerSimplex_vertex_injective n h2).symm
/-- Isomorphisms carry the vertices to the vertices. -/
theorem TrajectoryIso.vertex {J : CompatibleJ M} {f : X → ℝ} {n : ℕ} {Λ : Type}
    {σ τ : MorseTrajectory J f n Λ} (h : TrajectoryIso σ τ) (i : Fin (σ.k + 1)) :
    τ.line.vertex (Fin.cast (congrArg (fun k => k + 1) h.1) i) = σ.line.vertex i := by
  refine Fin.lastCases (TrajectoryIso.vertex_last (M := M) h)
    (fun j => TrajectoryIso.vertex_castSucc (M := M) h j) i

end

/-! ### Stability -/

/-- The automorphism group of a Morse trajectory: the translations of the factors commuting with
it, i.e. its self-isomorphisms (Definition 10.5.1). -/
def MorseTrajectory.automorphisms {J : CompatibleJ M} {f : X → ℝ} {n : ℕ} {Λ : Type}
    (σ : MorseTrajectory J f n Λ) : Set (Fin σ.k → ℝ) :=
  {a | ∀ i t, σ.line.line i t = σ.line.line i (t + a i) ∧ σ.u i t = σ.u i (t + a i)}

/-- A Morse trajectory is *stable* iff its automorphism group is finite (Definition 10.5.1). -/
def Stable {J : CompatibleJ M} {f : X → ℝ} {n : ℕ} {Λ : Type} (σ : MorseTrajectory J f n Λ) : Prop :=
  σ.automorphisms.Finite

/-- The `i`-th piece is constant (both components). -/
def ConstantPiece {J : CompatibleJ M} {f : X → ℝ} {n : ℕ} {Λ : Type}
    (σ : MorseTrajectory J f n Λ) (i : Fin σ.k) : Prop :=
  ∃ x : X × AN.FloerSimplex n, ∀ t, (σ.u i t, σ.line.line i t) = x

theorem not_stable_of_constantPiece {J : CompatibleJ M} {f : X → ℝ} {n : ℕ} {Λ : Type}
    {σ : MorseTrajectory J f n Λ} {i : Fin σ.k}
    (h : ConstantPiece σ i) : ¬ Stable σ := by
  intro hfin
  obtain ⟨x, hx⟩ := h
  have key : ∀ s, σ.line.line i s = x.2 ∧ σ.u i s = x.1 :=
    fun s => ⟨congrArg Prod.snd (hx s), congrArg Prod.fst (hx s)⟩
  have hin : (Set.range fun c : ℝ => fun j : Fin σ.k => if j = i then c else 0) ⊆
      σ.automorphisms := by
    rintro _ ⟨c, rfl⟩ j t
    simp only []
    split
    · rename_i hji
      subst hji
      exact ⟨by rw [(key t).1, (key (t + c)).1], by rw [(key t).2, (key (t + c)).2]⟩
    · exact ⟨by rw [add_zero], by rw [add_zero]⟩
  have hinj : Function.Injective (fun c : ℝ => fun j : Fin σ.k => if j = i then c else 0) := by
    intro c c' h
    have h1 := congrArg (fun g : Fin σ.k → ℝ => g i) h
    simpa using h1
  exact Set.infinite_range_of_injective hinj (hfin.subset hin)

/-- Wehrheim [Weh12, Remark 2.1 (iii), Theorem 2.3], as used in Pardon p. 106: for a Morse
function `f`, a trajectory is stable exactly when none of its pieces is constant. -/
def StabilityStatement : Prop :=
  IsMorse E f → ∀ σ : MorseTrajectory J f n Λ, Stable σ ↔ ∀ i, ¬ ConstantPiece σ i

end ImplicitAtlas.Full.MC
end
