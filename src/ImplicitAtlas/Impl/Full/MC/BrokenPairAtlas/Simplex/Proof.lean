import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Simplex.Curve
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Slice.Proof
import ImplicitAtlas.Specs.Full.MC.WehrheimStatements

/-!
# Corner charts for the simplex direction of the broken Morse trajectories

For `n ≥ 2` and trajectory dimension one the space is empty unless `n = 2` and `p = q`; then the
`M`-component is constant and the space is the interval of parameters of the curves of
`Simplex.Curve`: the endpoint `1` is the simplex face `x₁ = x₂` and the endpoint `0` is the
breaking at the vertex `1`.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Filter Real

noncomputable section

namespace ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Simplex

open ImplicitAtlas.Full ImplicitAtlas.Full.MC ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.MC.GradientFlowExistence

attribute [local instance 2000] GradientFlowExistence.t2_normed
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {J : CompatibleJ M} {f : X → ℝ}

/-! ### The `M`-component -/

theorem crit_step (F : GradientFlow J f) (hMS : IsMorseSmale F) {u : ℝ → X}
    (hu : descentLine J f u) {a b : X} (ha : a ∈ criticalLocus E f) (hb : b ∈ criticalLocus E f)
    (he : lineEnds u a b) :
    ((∀ t, u t = a) ∧ b = a) ∨ morseIndex E f b < morseIndex E f a := by
  haveI := M.hausdorff
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f := hMS.1.1
  have hflow := (GradientFlowExistence.proved E X M).1 J f hf
  have hv : gradientLine J f (fun t => u (-t)) := (hflow.2.2.1 u).1 hu
  have hact : ∀ t, F.act t (u 0) = u (-t) := fun t => by
    have h := hflow.2.1 F _ hv t
    simpa only [neg_zero] using h
  have hs : u 0 ∈ stable F a := by
    show Tendsto (fun t => F.act t (u 0)) atTop (𝓝 a)
    exact (he.1.comp tendsto_neg_atTop_atBot).congr fun t => (hact t).symm
  have hus : u 0 ∈ unstable F b := by
    show Tendsto (fun t => F.act t (u 0)) atBot (𝓝 b)
    exact (he.2.comp tendsto_neg_atBot_atTop).congr fun t => (hact t).symm
  by_cases h0 : u 0 ∈ criticalLocus E f
  · left
    have hfix := (hflow.2.2.2 F _).1 h0
    have hu' : ∀ t, u t = u 0 := fun t => by
      have h := hact (-t)
      rw [neg_neg, hfix] at h
      exact h.symm
    have hbot : Tendsto u atBot (𝓝 (u 0)) := tendsto_const_nhds.congr fun t => (hu' t).symm
    have htop : Tendsto u atTop (𝓝 (u 0)) := tendsto_const_nhds.congr fun t => (hu' t).symm
    have h1 : a = u 0 := tendsto_nhds_unique he.1 hbot
    have h2 : b = u 0 := tendsto_nhds_unique he.2 htop
    exact ⟨fun t => (hu' t).trans h1.symm, h2.trans h1.symm⟩
  · right
    exact (BrokenPairAtlas.Slice.proved E X M J f F hMS a ha b hb (u 0) hs hus h0).1

theorem const_descent (F : GradientFlow J f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) {c : X}
    (hc : c ∈ criticalLocus E f) : descentLine J f (fun _ => c) := by
  have hflow := (GradientFlowExistence.proved E X M).1 J f hf
  refine (hflow.2.2.1 _).2 ?_
  have hfix := (hflow.2.2.2 F c).1 hc
  have h := F.solves c
  rw [show (fun s => F.act s c) = fun _ => c from funext hfix] at h
  exact h

theorem classify (F : GradientFlow J f) (hMS : IsMorseSmale F) {n : ℕ} (hn : 2 ≤ n) {Λ : Type}
    {p q : X × Λ} (hdim : trajectoryDimension E f n p.1 q.1 = 1)
    (σ : StableTrajectories J f n Λ p q) :
    n = 2 ∧ p.1 ∈ criticalLocus E f ∧ q = p ∧ (∀ i t, σ.1.u i t = p.1) ∧
      ∀ i : Fin σ.1.k, σ.1.line.vertex i.castSucc < σ.1.line.vertex i.succ := by
  obtain ⟨σ, hstab, hsrc, htgt⟩ := σ
  have step : ∀ i : Fin σ.k,
      ((∀ t, σ.u i t = σ.crit i.castSucc) ∧ σ.crit i.succ = σ.crit i.castSucc) ∨
      morseIndex E f (σ.crit i.succ) < morseIndex E f (σ.crit i.castSucc) := fun i =>
    crit_step F hMS (σ.flow i) (σ.critLocus _) (σ.critLocus _) (σ.ends i)
  have h0 : σ.crit 0 = p.1 := congrArg Prod.fst hsrc
  have hl : σ.crit (Fin.last σ.k) = q.1 := congrArg Prod.fst htgt
  obtain ⟨g, hgdef⟩ : ∃ g : Fin (σ.k + 1) → ℕ, ∀ j, g j = morseIndex E f (σ.crit j) :=
    ⟨_, fun _ => rfl⟩
  have hg : Antitone g := Fin.antitone_iff_succ_le.2 fun i => by
    rcases step i with ⟨-, e⟩ | h
    · rw [hgdef, hgdef, e]
    · rw [hgdef, hgdef]
      exact h.le
  have hle : g (Fin.last σ.k) ≤ g 0 := hg (Fin.zero_le _)
  have hdim' : (g 0 : ℤ) + n - g (Fin.last σ.k) - 1 = 1 := by
    rw [hgdef, hgdef, h0, hl]
    exact hdim
  have hn2 : n = 2 := by omega
  have heq : g (Fin.last σ.k) = g 0 := by omega
  have hconst : ∀ i : Fin σ.k,
      (∀ t, σ.u i t = σ.crit i.castSucc) ∧ σ.crit i.succ = σ.crit i.castSucc := by
    intro i
    rcases step i with h | h
    · exact h
    · have h1 : g i.castSucc ≤ g 0 := hg (Fin.zero_le _)
      have h2 : g (Fin.last σ.k) ≤ g i.succ := hg (Fin.le_last _)
      rw [← hgdef, ← hgdef] at h
      omega
  have hcrit : ∀ j, σ.crit j = p.1 := by
    intro j
    induction j using Fin.induction with
    | zero => exact h0
    | succ i ih => exact (hconst i).2.trans ih
  have hu : ∀ i t, σ.u i t = p.1 := fun i t => ((hconst i).1 t).trans (hcrit _)
  have hqp : q = p := by
    refine Prod.ext (hl.symm.trans (hcrit _)) ?_
    have h1 : σ.labelTo = q.2 := congrArg Prod.snd htgt
    have h2 : σ.labelFrom = p.2 := congrArg Prod.snd hsrc
    rw [← h1, ← h2, σ.label_agree]
  refine ⟨hn2, h0 ▸ σ.critLocus 0, hqp, hu, fun i => ?_⟩
  refine lt_of_le_of_ne (σ.line.ordered (Fin.castSucc_lt_succ i).le) fun e => ?_
  refine not_stable_of_constantPiece (σ := σ) (i := i) ?_ hstab
  have hc : ∀ t j, (σ.line.line i t).val j =
      (AN.FloerSimplex.vertex (n := n) (σ.line.vertex i.castSucc)).val j := by
    intro t j
    have hcont : Continuous fun v : AN.FloerSimplex n => v.val j :=
      (continuous_apply j).comp continuous_subtype_val
    refine field_const (x := fun t => (σ.line.line i t).val j) (fun s => σ.line.flow i s j)
      (fun s => (σ.line.line i s).2.2 j) ?_ ?_ t
    · exact (hcont.tendsto _).comp (σ.line.leftLimit i)
    · have h := (hcont.tendsto _).comp (σ.line.rightLimit i)
      rw [← e] at h
      exact h
  exact ⟨(p.1, AN.FloerSimplex.vertex (σ.line.vertex i.castSucc)),
    fun t => Prod.ext (hu i t) (Subtype.ext (funext fun j => hc t j))⟩

/-! ### The model trajectories -/

/-- The point `(a, b)` of the two-dimensional simplex. -/
def pt (a b : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ b) (h2 : b ≤ 1) : FloerSimplex 2 :=
  ⟨![a, b], by
    refine ⟨Fin.monotone_iff_le_succ.2 fun i => ?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · fin_cases i
      exact h1
    · exact ⟨h0, h1.trans h2⟩
    · exact ⟨h0.trans h1, h2⟩⟩

theorem simplex_ext {v w : FloerSimplex 2} (h0 : v.val 0 = w.val 0) (h1 : v.val 1 = w.val 1) :
    v = w :=
  Subtype.ext (funext (Fin.forall_fin_two.2 ⟨h0, h1⟩))

theorem simplex_le (v : FloerSimplex 2) : v.val 0 ≤ v.val 1 := v.2.1 (by decide : (0 : Fin 2) ≤ 1)

theorem vertex_val (i : Fin 3) (j : Fin 2) :
    (AN.FloerSimplex.vertex (n := 2) i).val j = if 2 ≤ j.val + i.val then 1 else 0 := rfl

theorem tendsto_simplex {l : Filter ℝ} {g : ℝ → FloerSimplex 2} {v : FloerSimplex 2}
    (h0 : Tendsto (fun s => (g s).val 0) l (𝓝 (v.val 0)))
    (h1 : Tendsto (fun s => (g s).val 1) l (𝓝 (v.val 1))) : Tendsto g l (𝓝 v) :=
  tendsto_subtype_rng.2 (tendsto_pi_nhds.2 (Fin.forall_fin_two.2 ⟨h0, h1⟩))

/-- The unbroken flow line with parameter `r`. -/
def lineOne (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (s : ℝ) : FloerSimplex 2 :=
  pt (ψ (r * exp (π ^ 2 * s))) (ψ (1 * exp (π ^ 2 * s)))
    (psi_nonneg (mul_nonneg h0 (exp_pos _).le))
    (psi_strictMono.monotone (mul_le_mul_of_nonneg_right h1 (exp_pos _).le))
    (psi_lt_one _).le

/-- The second piece of the broken flow line. -/
def lineTwo (s : ℝ) : FloerSimplex 2 :=
  pt (ψ (1 * exp (π ^ 2 * s))) 1
    (psi_nonneg (mul_nonneg zero_le_one (exp_pos _).le)) (psi_lt_one _).le le_rfl

theorem psi_exp_injective : Function.Injective fun s : ℝ => ψ (1 * exp (π ^ 2 * s)) := by
  intro a b h
  have h' := psi_strictMono.injective h
  rw [one_mul, one_mul] at h'
  exact mul_left_cancel₀ (pow_ne_zero 2 pi_ne_zero) (exp_injective h')

def pathOne (r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1) : FloerMorsePath 2 1 where
  positive := one_pos
  vertex := ![0, 2]
  first := rfl
  last := rfl
  ordered := Fin.monotone_iff_le_succ.2 fun i => by
    fin_cases i
    decide
  line := fun _ => lineOne r h0.le h1
  smooth := fun _ => contDiff_pi.2 (Fin.forall_fin_two.2
    ⟨contDiff_psi_exp r, contDiff_psi_exp 1⟩)
  flow := fun _ s => Fin.forall_fin_two.2 ⟨hasDerivAt_psi_exp r s, hasDerivAt_psi_exp 1 s⟩
  leftLimit := fun i => by
    fin_cases i
    exact tendsto_simplex (tendsto_psi_exp_atBot r) (tendsto_psi_exp_atBot 1)
  rightLimit := fun i => by
    fin_cases i
    exact tendsto_simplex (tendsto_psi_exp_atTop h0) (tendsto_psi_exp_atTop one_pos)

theorem hasDerivAt_one (s : ℝ) :
    HasDerivAt (fun _ : ℝ => (1 : ℝ)) (π * sin (π * 1)) s := by
  rw [mul_one, sin_pi, mul_zero]
  exact hasDerivAt_const _ _

theorem tendsto_psi_zero (l : Filter ℝ) :
    Tendsto (fun s : ℝ => ψ (0 * exp (π ^ 2 * s))) l (𝓝 0) := by
  simp only [zero_mul, psi_zero]
  exact tendsto_const_nhds

def pathTwo : FloerMorsePath 2 2 where
  positive := two_pos
  vertex := ![0, 1, 2]
  first := rfl
  last := rfl
  ordered := Fin.monotone_iff_le_succ.2 fun i => by
    fin_cases i <;> decide
  line := ![lineOne 0 le_rfl zero_le_one, lineTwo]
  smooth := Fin.forall_fin_two.2
    ⟨contDiff_pi.2 (Fin.forall_fin_two.2 ⟨contDiff_psi_exp 0, contDiff_psi_exp 1⟩),
      contDiff_pi.2 (Fin.forall_fin_two.2 ⟨contDiff_psi_exp 1, contDiff_const⟩)⟩
  flow := Fin.forall_fin_two.2
    ⟨fun s => Fin.forall_fin_two.2 ⟨hasDerivAt_psi_exp 0 s, hasDerivAt_psi_exp 1 s⟩,
      fun s => Fin.forall_fin_two.2 ⟨hasDerivAt_psi_exp 1 s, hasDerivAt_one s⟩⟩
  leftLimit := Fin.forall_fin_two.2
    ⟨tendsto_simplex (tendsto_psi_exp_atBot 0) (tendsto_psi_exp_atBot 1),
      tendsto_simplex (tendsto_psi_exp_atBot 1) tendsto_const_nhds⟩
  rightLimit := Fin.forall_fin_two.2
    ⟨tendsto_simplex (tendsto_psi_zero _) (tendsto_psi_exp_atTop one_pos),
      tendsto_simplex (tendsto_psi_exp_atTop one_pos) tendsto_const_nhds⟩

variable {Λ : Type} {p : X × Λ}

def trajOne (F : GradientFlow J f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hc : p.1 ∈ criticalLocus E f) (r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1) :
    MorseTrajectory J f 2 Λ where
  k := 1
  positive := one_pos
  line := pathOne r h0 h1
  u := fun _ _ => p.1
  crit := fun _ => p.1
  critLocus := fun _ => hc
  flow := fun _ => const_descent F hf hc
  ends := fun _ => ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  labelFrom := p.2
  labelTo := p.2
  label_agree := rfl

def trajTwo (F : GradientFlow J f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hc : p.1 ∈ criticalLocus E f) : MorseTrajectory J f 2 Λ where
  k := 2
  positive := two_pos
  line := pathTwo
  u := fun _ _ => p.1
  crit := fun _ => p.1
  critLocus := fun _ => hc
  flow := fun _ => const_descent F hf hc
  ends := fun _ => ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  labelFrom := p.2
  labelTo := p.2
  label_agree := rfl

theorem stable_of_injective {σ : MorseTrajectory J f 2 Λ}
    (h : ∀ i, Function.Injective (σ.line.line i)) : Stable σ := by
  refine (Set.finite_singleton (0 : Fin σ.k → ℝ)).subset fun a ha => ?_
  rw [mem_singleton_iff]
  funext i
  have h1 := h i (ha i 0).1
  show a i = 0
  linarith

theorem stable_trajOne (F : GradientFlow J f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hc : p.1 ∈ criticalLocus E f) (r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1) :
    Stable (trajOne (J := J) F hf hc r h0 h1) :=
  stable_of_injective fun _ a b h =>
    psi_exp_injective (congrArg (fun v : FloerSimplex 2 => v.val 1) h)

theorem stable_trajTwo (F : GradientFlow J f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hc : p.1 ∈ criticalLocus E f) : Stable (trajTwo (J := J) F hf hc) := by
  refine stable_of_injective fun i => ?_
  have key : ∀ i : Fin 2, Function.Injective ((pathTwo).line i) := Fin.forall_fin_two.2
    ⟨fun a b h => psi_exp_injective (congrArg (fun v : FloerSimplex 2 => v.val 1) h),
      fun a b h => psi_exp_injective (congrArg (fun v : FloerSimplex 2 => v.val 0) h)⟩
  exact key i

/-! ### Images -/

/-- The image of the class with parameter `r`. -/
def K (c : X) (r : ℝ) : Set (X × FloerSimplex 2) :=
  {z | z.1 = c ∧ Fr r (z.2.val 0) (z.2.val 1) = 0}

theorem exists_time {b : ℝ} (h0 : 0 < b) (h1 : b < 1) :
    ∃ t : ℝ, exp (π ^ 2 * t) = tan (π * b / 2) ∧ ψ (tan (π * b / 2)) = b := by
  have hπ := pi_pos
  have hw : 0 < tan (π * b / 2) := by
    refine tan_pos_of_pos_of_lt_pi_div_two (by positivity) ?_
    have := mul_lt_mul_of_pos_left h1 hπ
    linarith
  refine ⟨log (tan (π * b / 2)) / π ^ 2, ?_, psi_tan h0.le h1⟩
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 pi_ne_zero), exp_log hw]

theorem image_one (F : GradientFlow J f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hc : p.1 ∈ criticalLocus E f) (r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1) :
    (trajOne (J := J) F hf hc r h0 h1).image = K p.1 r := by
  have himg : (trajOne (J := J) F hf hc r h0 h1).image =
      (⋃ _i : Fin 1, range fun t : ℝ => (p.1, lineOne r h0.le h1 t)) ∪
        range fun i : Fin 2 => (p.1, AN.FloerSimplex.vertex (n := 2) (![0, 2] i)) := rfl
  rw [himg]
  ext ⟨x, v⟩
  constructor
  · rintro (h | ⟨i, e⟩)
    · obtain ⟨_, t, e⟩ := mem_iUnion.1 h
      dsimp only at e
      cases e
      refine ⟨rfl, ?_⟩
      show Fr r (ψ (r * exp (π ^ 2 * t))) (ψ (1 * exp (π ^ 2 * t))) = 0
      rw [one_mul]
      exact Fr_param r _
    · dsimp only at e
      cases e
      refine ⟨rfl, ?_⟩
      fin_cases i
      · exact Fr_zero_zero r
      · exact Fr_one_one r
  · rintro ⟨hx, h⟩
    change x = p.1 at hx
    change Fr r (v.val 0) (v.val 1) = 0 at h
    subst hx
    have ha := v.2.2 0
    have hb := v.2.2 1
    by_cases hb0 : v.val 1 = 0
    · rw [hb0] at h
      have ha0 := Fr_zero_b ha.1 ha.2 h
      refine Or.inr ⟨0, Prod.ext rfl (simplex_ext ?_ ?_)⟩
      · rw [ha0]; rfl
      · rw [hb0]; rfl
    by_cases hb1 : v.val 1 = 1
    · rw [hb1] at h
      have ha1 := Fr_one_b h0 ha.1 ha.2 h
      refine Or.inr ⟨1, Prod.ext rfl (simplex_ext ?_ ?_)⟩
      · rw [ha1]; rfl
      · rw [hb1]; rfl
    have hb0' : 0 < v.val 1 := lt_of_le_of_ne hb.1 (Ne.symm hb0)
    have hb1' : v.val 1 < 1 := lt_of_le_of_ne hb.2 hb1
    obtain ⟨t, ht, htb⟩ := exists_time hb0' hb1'
    obtain ⟨-, e, -⟩ := Fr_interior ha.1 ha.2 hb0' hb1' h
    refine Or.inl (mem_iUnion.2 ⟨0, t, Prod.ext rfl (simplex_ext ?_ ?_)⟩)
    · show ψ (r * exp (π ^ 2 * t)) = v.val 0
      rw [ht, ← e]
    · show ψ (1 * exp (π ^ 2 * t)) = v.val 1
      rw [one_mul, ht, htb]

theorem image_two (F : GradientFlow J f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hc : p.1 ∈ criticalLocus E f) : (trajTwo (J := J) F hf hc).image = K p.1 0 := by
  have himg : (trajTwo (J := J) F hf hc).image =
      (⋃ i : Fin 2, range fun t : ℝ => (p.1, pathTwo.line i t)) ∪
        range fun i : Fin 3 => (p.1, AN.FloerSimplex.vertex (n := 2) (![0, 1, 2] i)) := rfl
  rw [himg]
  ext ⟨x, v⟩
  constructor
  · rintro (h | ⟨i, e⟩)
    · obtain ⟨i, t, e⟩ := mem_iUnion.1 h
      dsimp only at e
      cases e
      refine ⟨rfl, ?_⟩
      fin_cases i
      · show Fr 0 (ψ (0 * exp (π ^ 2 * t))) (ψ (1 * exp (π ^ 2 * t))) = 0
        rw [zero_mul, psi_zero]
        exact Fr_zero_left _
      · exact Fr_zero_right _
    · dsimp only at e
      cases e
      refine ⟨rfl, ?_⟩
      fin_cases i
      · exact Fr_zero_zero 0
      · exact Fr_zero_left 1
      · exact Fr_one_one 0
  · rintro ⟨hx, h⟩
    change x = p.1 at hx
    change Fr 0 (v.val 0) (v.val 1) = 0 at h
    subst hx
    have ha := v.2.2 0
    have hb := v.2.2 1
    have vert : ∀ i : Fin 3, v.val 0 = (AN.FloerSimplex.vertex (n := 2) (![0, 1, 2] i)).val 0 →
        v.val 1 = (AN.FloerSimplex.vertex (n := 2) (![0, 1, 2] i)).val 1 →
        (p.1, v) ∈ (⋃ i : Fin 2, range fun t : ℝ => (p.1, pathTwo.line i t)) ∪
          range fun i : Fin 3 => (p.1, AN.FloerSimplex.vertex (n := 2) (![0, 1, 2] i)) :=
      fun i h0 h1 => Or.inr ⟨i, Prod.ext rfl (simplex_ext h0.symm h1.symm)⟩
    rcases Fr_r_zero ha.1 ha.2 hb.1 hb.2 h with h0 | h1
    · by_cases hb0 : v.val 1 = 0
      · exact vert 0 h0 hb0
      by_cases hb1 : v.val 1 = 1
      · exact vert 1 h0 hb1
      have hb0' : 0 < v.val 1 := lt_of_le_of_ne hb.1 (Ne.symm hb0)
      have hb1' : v.val 1 < 1 := lt_of_le_of_ne hb.2 hb1
      obtain ⟨t, ht, htb⟩ := exists_time hb0' hb1'
      refine Or.inl (mem_iUnion.2 ⟨0, t, Prod.ext rfl (simplex_ext ?_ ?_)⟩)
      · show ψ (0 * exp (π ^ 2 * t)) = v.val 0
        rw [zero_mul, psi_zero, h0]
      · show ψ (1 * exp (π ^ 2 * t)) = v.val 1
        rw [one_mul, ht, htb]
    · by_cases ha0 : v.val 0 = 0
      · exact vert 1 ha0 h1
      by_cases ha1 : v.val 0 = 1
      · exact vert 2 ha1 h1
      have ha0' : 0 < v.val 0 := lt_of_le_of_ne ha.1 (Ne.symm ha0)
      have ha1' : v.val 0 < 1 := lt_of_le_of_ne ha.2 ha1
      obtain ⟨t, ht, htb⟩ := exists_time ha0' ha1'
      refine Or.inl (mem_iUnion.2 ⟨1, t, Prod.ext rfl (simplex_ext ?_ ?_)⟩)
      · show ψ (1 * exp (π ^ 2 * t)) = v.val 0
        rw [one_mul, ht, htb]
      · show (1 : ℝ) = v.val 1
        exact h1.symm

/-! ### Every stable trajectory is a translate of a model -/

theorem coord_bot (σ : MorseTrajectory J f 2 Λ) (i : Fin σ.k) (j : Fin 2) (v : Fin 3)
    (hv : σ.line.vertex i.castSucc = v) (y : ℝ) (hy : (if 2 ≤ j.val + v.val then 1 else 0) = y) :
    Tendsto (fun t => (σ.line.line i t).val j) atBot (𝓝 y) := by
  have hcont : Continuous fun v : AN.FloerSimplex 2 => v.val j :=
    (continuous_apply j).comp continuous_subtype_val
  have h := (hcont.tendsto _).comp (σ.line.leftLimit i)
  rw [hv, vertex_val, hy] at h
  exact h

theorem coord_top (σ : MorseTrajectory J f 2 Λ) (i : Fin σ.k) (j : Fin 2) (v : Fin 3)
    (hv : σ.line.vertex i.succ = v) (y : ℝ) (hy : (if 2 ≤ j.val + v.val then 1 else 0) = y) :
    Tendsto (fun t => (σ.line.line i t).val j) atTop (𝓝 y) := by
  have hcont : Continuous fun v : AN.FloerSimplex 2 => v.val j :=
    (continuous_apply j).comp continuous_subtype_val
  have h := (hcont.tendsto _).comp (σ.line.rightLimit i)
  rw [hv, vertex_val, hy] at h
  exact h

theorem model (F : GradientFlow J f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hc : p.1 ∈ criticalLocus E f) (σ : MorseTrajectory J f 2 Λ) (hu : ∀ i t, σ.u i t = p.1)
    (hv : ∀ i : Fin σ.k, σ.line.vertex i.castSucc < σ.line.vertex i.succ) :
    (∃ (r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1), TrajectoryIso σ (trajOne F hf hc r h0 h1)) ∨
      TrajectoryIso σ (trajTwo F hf hc) := by
  have hmono : StrictMono σ.line.vertex := Fin.strictMono_iff_lt_succ.2 hv
  have hk2 : σ.k ≤ 2 := by
    have h := Fintype.card_le_of_injective _ hmono.injective
    rw [Fintype.card_fin, Fintype.card_fin] at h
    omega
  have hk1 := σ.positive
  have flow : ∀ (i : Fin σ.k) (j : Fin 2) (s : ℝ),
      HasDerivAt (fun t => (σ.line.line i t).val j)
        (π * sin (π * (σ.line.line i s).val j)) s := fun i j s => σ.line.flow i s j
  have bounds : ∀ (i : Fin σ.k) (j : Fin 2) (s : ℝ),
      0 ≤ (σ.line.line i s).val j ∧ (σ.line.line i s).val j ≤ 1 :=
    fun i j s => (σ.line.line i s).2.2 j
  rcases (show σ.k = 1 ∨ σ.k = 2 by omega) with hk | hk
  · left
    have hi : ∀ i : Fin σ.k, i = ⟨0, hk1⟩ := fun i => Fin.ext (by
      have := i.isLt
      show i.val = 0
      omega)
    have v0 : σ.line.vertex (⟨0, hk1⟩ : Fin σ.k).castSucc = 0 := σ.line.first
    have v1 : σ.line.vertex (⟨0, hk1⟩ : Fin σ.k).succ = 2 := by
      have e : (⟨0, hk1⟩ : Fin σ.k).succ = Fin.last σ.k := Fin.ext (by
        show 0 + 1 = σ.k
        omega)
      rw [e, σ.line.last]
      rfl
    obtain ⟨t1, e1⟩ := field_rising (flow ⟨0, hk1⟩ 0)
      (coord_bot σ _ 0 0 v0 0 (by simp)) (coord_top σ _ 0 2 v1 1 (by simp))
    obtain ⟨t2, e2⟩ := field_rising (flow ⟨0, hk1⟩ 1)
      (coord_bot σ _ 1 0 v0 0 (by simp)) (coord_top σ _ 1 2 v1 1 (by simp))
    have hπ2 : (0 : ℝ) < π ^ 2 := pow_pos pi_pos 2
    have ht : t2 ≤ t1 := by
      have h := simplex_le (σ.line.line ⟨0, hk1⟩ t1)
      rw [congrFun e1 t1, congrFun e2 t1, sub_self, mul_zero, exp_zero,
        psi_strictMono.le_iff_le, one_le_exp_iff] at h
      have := nonneg_of_mul_nonneg_right h hπ2
      linarith
    have hr1 : exp (π ^ 2 * (t2 - t1)) ≤ 1 := by
      rw [exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos hπ2.le (by linarith)
    refine ⟨_, exp_pos _, hr1, hk, fun i => ⟨-t2, fun t => ⟨?_, hu i t⟩⟩⟩
    rw [hi i]
    refine simplex_ext ?_ ?_
    · show (σ.line.line ⟨0, hk1⟩ t).val 0 =
        ψ (exp (π ^ 2 * (t2 - t1)) * exp (π ^ 2 * (t + -t2)))
      rw [congrFun e1 t, ← exp_add]
      congr 2
      ring
    · show (σ.line.line ⟨0, hk1⟩ t).val 1 = ψ (1 * exp (π ^ 2 * (t + -t2)))
      rw [congrFun e2 t, one_mul, sub_eq_add_neg]
  · right
    have h01 : 0 < σ.k := by omega
    have h11 : 1 < σ.k := by omega
    have v0 : σ.line.vertex (⟨0, h01⟩ : Fin σ.k).castSucc = 0 := σ.line.first
    have v2 : σ.line.vertex (⟨1, h11⟩ : Fin σ.k).succ = 2 := by
      have e : (⟨1, h11⟩ : Fin σ.k).succ = Fin.last σ.k := Fin.ext (by
        show 1 + 1 = σ.k
        omega)
      rw [e, σ.line.last]
      rfl
    have hmid : (⟨0, h01⟩ : Fin σ.k).succ = (⟨1, h11⟩ : Fin σ.k).castSucc := Fin.ext rfl
    have v1 : σ.line.vertex (⟨1, h11⟩ : Fin σ.k).castSucc = 1 := by
      have ha := hv ⟨0, h01⟩
      have hb := hv ⟨1, h11⟩
      rw [v0, hmid] at ha
      rw [v2] at hb
      apply Fin.ext
      have ha' : 0 < (σ.line.vertex (⟨1, h11⟩ : Fin σ.k).castSucc).val := ha
      have hb' : (σ.line.vertex (⟨1, h11⟩ : Fin σ.k).castSucc).val < 2 := hb
      show (σ.line.vertex (⟨1, h11⟩ : Fin σ.k).castSucc).val = 1
      omega
    have v1' : σ.line.vertex (⟨0, h01⟩ : Fin σ.k).succ = 1 := by rw [hmid, v1]
    have c00 : ∀ t, (σ.line.line ⟨0, h01⟩ t).val 0 = 0 :=
      field_const (flow ⟨0, h01⟩ 0) (bounds ⟨0, h01⟩ 0)
        (coord_bot σ _ 0 0 v0 0 (by simp)) (coord_top σ _ 0 1 v1' 0 (by simp))
    have c11 : ∀ t, (σ.line.line ⟨1, h11⟩ t).val 1 = 1 :=
      field_const (flow ⟨1, h11⟩ 1) (bounds ⟨1, h11⟩ 1)
        (coord_bot σ _ 1 1 v1 1 (by simp)) (coord_top σ _ 1 2 v2 1 (by simp))
    obtain ⟨s0, e0⟩ := field_rising (flow ⟨0, h01⟩ 1)
      (coord_bot σ _ 1 0 v0 0 (by simp)) (coord_top σ _ 1 1 v1' 1 (by simp))
    obtain ⟨s1, e1⟩ := field_rising (flow ⟨1, h11⟩ 0)
      (coord_bot σ _ 0 1 v1 0 (by simp)) (coord_top σ _ 0 2 v2 1 (by simp))
    have key : ∀ i : Fin σ.k, ∃ a : ℝ, ∀ t,
        σ.line.line i t = pathTwo.line (Fin.cast hk i) (t + a) := by
      intro i
      have hi : i = ⟨0, h01⟩ ∨ i = ⟨1, h11⟩ := by
        have := i.isLt
        rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases hi with rfl | rfl
      · refine ⟨-s0, fun t => simplex_ext ?_ ?_⟩
        · show (σ.line.line ⟨0, h01⟩ t).val 0 = ψ (0 * exp (π ^ 2 * (t + -s0)))
          rw [c00, zero_mul, psi_zero]
        · show (σ.line.line ⟨0, h01⟩ t).val 1 = ψ (1 * exp (π ^ 2 * (t + -s0)))
          rw [congrFun e0 t, one_mul, sub_eq_add_neg]
      · refine ⟨-s1, fun t => simplex_ext ?_ ?_⟩
        · show (σ.line.line ⟨1, h11⟩ t).val 0 = ψ (1 * exp (π ^ 2 * (t + -s1)))
          rw [congrFun e1 t, one_mul, sub_eq_add_neg]
        · show (σ.line.line ⟨1, h11⟩ t).val 1 = 1
          exact c11 t
    refine ⟨hk, fun i => ?_⟩
    obtain ⟨a, ha⟩ := key i
    exact ⟨a, fun t => ⟨ha t, hu i t⟩⟩

/-! ### The space is an interval -/

def sig (F : GradientFlow J f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hc : p.1 ∈ criticalLocus E f) (r : Icc (0 : ℝ) 1) : StableTrajectories J f 2 Λ p p :=
  if h : 0 < (r : ℝ) then
    ⟨trajOne F hf hc r h r.2.2, stable_trajOne F hf hc r h r.2.2, rfl, rfl⟩
  else ⟨trajTwo F hf hc, stable_trajTwo F hf hc, rfl, rfl⟩

theorem image_sig (F : GradientFlow J f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hc : p.1 ∈ criticalLocus E f) (r : Icc (0 : ℝ) 1) :
    (sig (J := J) F hf hc r).1.image = K p.1 r := by
  unfold sig
  split_ifs with h
  · exact image_one F hf hc r h r.2.2
  · have e : (r : ℝ) = 0 := le_antisymm (not_lt.1 h) r.2.1
    rw [e]
    exact image_two F hf hc

theorem pieces_sig (F : GradientFlow J f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hc : p.1 ∈ criticalLocus E f) (r : Icc (0 : ℝ) 1) :
    (sig (J := J) F hf hc r).1.k = if 0 < (r : ℝ) then 1 else 2 := by
  unfold sig
  split_ifs <;> rfl

theorem cos_sin_pos {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    0 < cos (π * a / 2) * sin (π * b / 2) := by
  have hπ := pi_pos
  refine mul_pos (cos_pos_of_mem_Ioo ⟨?_, ?_⟩) (angle_bounds hb0 hb1).1
  · have : 0 ≤ π * a / 2 := by positivity
    linarith
  · have := mul_lt_mul_of_pos_left ha1 hπ
    linarith

/-- The point of `K c r` at height `1/2`. -/
def mid (c : X) (r : Icc (0 : ℝ) 1) : X × FloerSimplex 2 :=
  (c, pt (ψ r) (1 / 2) (psi_nonneg r.2.1)
    (by rw [← psi_one]; exact psi_strictMono.monotone r.2.2) (by norm_num))

theorem mid_mem (c : X) (r : Icc (0 : ℝ) 1) : mid c r ∈ K c r := by
  refine ⟨rfl, ?_⟩
  show Fr r (ψ r) (1 / 2) = 0
  have h := Fr_param r 1
  rwa [mul_one, psi_one] at h

theorem mid_sign (c : X) (r : Icc (0 : ℝ) 1) (t : ℝ) :
    ∃ P : ℝ, 0 < P ∧ Fr t ((mid c r).2.val 0) ((mid c r).2.val 1) = ((r : ℝ) - t) * P := by
  have h0 : Fr r ((mid c r).2.val 0) ((mid c r).2.val 1) = 0 := (mid_mem c r).2
  refine ⟨_, cos_sin_pos (a := ψ r) (b := 1 / 2) (psi_nonneg r.2.1) (psi_lt_one _)
    (by norm_num) (by norm_num), ?_⟩
  rw [Fr_shift r, h0, zero_add]
  rfl

theorem K_injective {c : X} {r s : Icc (0 : ℝ) 1} (h : K c r = K c s) : r = s := by
  have hm : mid c r ∈ K c s := h ▸ mid_mem c r
  obtain ⟨P, hP, e⟩ := mid_sign c r s
  rw [hm.2] at e
  rcases mul_eq_zero.1 e.symm with h | h
  · exact Subtype.ext (sub_eq_zero.1 h)
  · exact absurd h hP.ne'

theorem isCompact_simplex : IsCompact (floerSimplex 2) := by
  have e : floerSimplex 2 = Set.pi univ (fun _ => Icc (0 : ℝ) 1) ∩ {x | x 0 ≤ x 1} := by
    ext x
    constructor
    · intro h
      exact ⟨fun j _ => h.2 j, h.1 (by decide : (0 : Fin 2) ≤ 1)⟩
    · intro h
      refine ⟨Fin.monotone_iff_le_succ.2 fun i => ?_, fun j => h.1 j (mem_univ _)⟩
      fin_cases i
      exact h.2
  rw [e]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    (isClosed_le (continuous_apply 0) (continuous_apply 1))

theorem continuous_Fr {Y : Type} [TopologicalSpace Y] {r a b : Y → ℝ} (hr : Continuous r)
    (ha : Continuous a) (hb : Continuous b) : Continuous fun y => Fr (r y) (a y) (b y) := by
  unfold Fr
  fun_prop

/-- A family of points of the curves which reaches the point `(a, 1)` of the broken line. -/
theorem broken_curve (c : X) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ γ : Icc (0 : ℝ) 1 → X × FloerSimplex 2, Continuous γ ∧
      (∀ r : Icc (0 : ℝ) 1, γ r ∈ K c r) ∧
      ∀ r : Icc (0 : ℝ) 1, (r : ℝ) = 0 → (γ r).1 = c ∧ (γ r).2.val 0 = a ∧ (γ r).2.val 1 = 1 := by
  obtain ⟨t, ht, htb⟩ := exists_time ha0 ha1
  obtain ⟨C, hC⟩ : ∃ C, C = tan (π * a / 2) := ⟨_, rfl⟩
  have hCpos : 0 < C := by rw [hC, ← ht]; exact exp_pos _
  rw [← hC] at htb
  clear hC ht t
  have hF : ∀ r : Icc (0 : ℝ) 1, Fr r a (1 - ψ ((r : ℝ) / C)) = 0 := by
    intro r
    rcases eq_or_lt_of_le r.2.1 with e | hr
    · rw [← e, zero_div, psi_zero, sub_zero]
      exact Fr_zero_right a
    · have h1 := psi_add_inv (div_pos hr hCpos)
      rw [inv_div] at h1
      have e1 : 1 - ψ ((r : ℝ) / C) = ψ (C / r) := sub_eq_of_eq_add' h1.symm
      have e2 : (r : ℝ) * (C / r) = C := mul_div_cancel₀ _ hr.ne'
      have h2 := Fr_param r (C / r)
      rw [e2, htb, ← e1] at h2
      exact h2
  have hb' : ∀ r : Icc (0 : ℝ) 1, 0 ≤ 1 - ψ ((r : ℝ) / C) ∧ 1 - ψ ((r : ℝ) / C) ≤ 1 :=
    fun r => ⟨sub_nonneg.2 (psi_lt_one _).le,
      sub_le_self _ (psi_nonneg (div_nonneg r.2.1 hCpos.le))⟩
  have hle : ∀ r : Icc (0 : ℝ) 1, a ≤ 1 - ψ ((r : ℝ) / C) := fun r =>
    Fr_le r.2.1 r.2.2 ha0.le ha1.le (hb' r).1 (hb' r).2 (hF r)
  refine ⟨fun r => (c, pt a (1 - ψ ((r : ℝ) / C)) ha0.le (hle r) (hb' r).2), ?_,
    fun r => ⟨rfl, hF r⟩, fun r hr => ⟨rfl, rfl, ?_⟩⟩
  · refine continuous_const.prod_mk (Continuous.subtype_mk (continuous_pi
      (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) _)
    · exact continuous_const
    · exact continuous_const.sub (continuous_psi.comp (continuous_subtype_val.div_const C))
  · show 1 - ψ ((r : ℝ) / C) = 1
    rw [hr, zero_div, psi_zero, sub_zero]

/-- Every point of `K c r₀` extends to a continuous family of points, possibly after moving
inside a prescribed neighbourhood. -/
theorem select (c : X) (r₀ : Icc (0 : ℝ) 1) (z : X × FloerSimplex 2) (hz : z ∈ K c r₀)
    (U : Set (X × FloerSimplex 2)) (hU : IsOpen U) (h0 : z ∈ U) :
    ∃ γ : Icc (0 : ℝ) 1 → X × FloerSimplex 2, Continuous γ ∧
      (∀ r : Icc (0 : ℝ) 1, γ r ∈ K c r) ∧ γ r₀ ∈ U := by
  obtain ⟨x, v⟩ := z
  obtain ⟨hx, h⟩ := hz
  change x = c at hx
  change Fr r₀ (v.val 0) (v.val 1) = 0 at h
  subst hx
  have ha := v.2.2 0
  have hb := v.2.2 1
  have const : (∀ r : ℝ, Fr r (v.val 0) (v.val 1) = 0) →
      ∃ γ : Icc (0 : ℝ) 1 → X × FloerSimplex 2, Continuous γ ∧
        (∀ r : Icc (0 : ℝ) 1, γ r ∈ K x r) ∧ γ r₀ ∈ U :=
    fun hF => ⟨fun _ => (x, v), continuous_const, fun r => ⟨rfl, hF r⟩, h0⟩
  by_cases hb0 : v.val 1 = 0
  · refine const fun r => ?_
    rw [hb0] at h ⊢
    rw [Fr_zero_b ha.1 ha.2 h]
    exact Fr_zero_zero r
  by_cases hb1 : v.val 1 = 1
  swap
  · have hb0' : 0 < v.val 1 := lt_of_le_of_ne hb.1 (Ne.symm hb0)
    have hb1' : v.val 1 < 1 := lt_of_le_of_ne hb.2 hb1
    obtain ⟨t, ht, htb⟩ := exists_time hb0' hb1'
    obtain ⟨-, e, -⟩ := Fr_interior ha.1 ha.2 hb0' hb1' h
    have hw : 0 ≤ tan (π * v.val 1 / 2) := ht ▸ (exp_pos _).le
    have hle : ∀ r : Icc (0 : ℝ) 1, ψ ((r : ℝ) * tan (π * v.val 1 / 2)) ≤ v.val 1 := fun r =>
      (psi_strictMono.monotone (mul_le_of_le_one_left hw r.2.2)).trans_eq htb
    refine ⟨fun r => (x, pt (ψ ((r : ℝ) * tan (π * v.val 1 / 2))) (v.val 1)
      (psi_nonneg (mul_nonneg r.2.1 hw)) (hle r) hb.2), ?_, fun r => ⟨rfl, ?_⟩, ?_⟩
    · refine continuous_const.prod_mk (Continuous.subtype_mk (continuous_pi
        (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) _)
      · exact continuous_psi.comp (continuous_subtype_val.mul continuous_const)
      · exact continuous_const
    · show Fr r (ψ ((r : ℝ) * tan (π * v.val 1 / 2))) (v.val 1) = 0
      have h' := Fr_param r (tan (π * v.val 1 / 2))
      rwa [htb] at h'
    · have e' : pt (ψ ((r₀ : ℝ) * tan (π * v.val 1 / 2))) (v.val 1)
          (psi_nonneg (mul_nonneg r₀.2.1 hw)) (hle r₀) hb.2 = v := simplex_ext e.symm rfl
      show (x, _) ∈ U
      rw [e']
      exact h0
  by_cases ha1 : v.val 0 = 1
  · refine const fun r => ?_
    rw [ha1, hb1]
    exact Fr_one_one r
  have ha1' : v.val 0 < 1 := lt_of_le_of_ne ha.2 ha1
  have hr0 : (r₀ : ℝ) = 0 := by
    refine le_antisymm (not_lt.1 fun hr => ha1 ?_) r₀.2.1
    rw [hb1] at h
    exact Fr_one_b hr ha.1 ha.2 h
  obtain ⟨g, hg⟩ : ∃ g : ℝ → X × FloerSimplex 2, g = fun a =>
      (x, pt (max 0 (min a 1)) 1 (le_max_left _ _) (max_le zero_le_one (min_le_right _ _))
        le_rfl) := ⟨_, rfl⟩
  have hgc : Continuous g := by
    rw [hg]
    refine continuous_const.prod_mk (Continuous.subtype_mk (continuous_pi
      (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) _)
    · exact continuous_const.max (continuous_id.min continuous_const)
    · exact continuous_const
  have hclamp : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → max 0 (min a 1) = a := fun a h0 h1 => by
    rw [min_eq_left h1, max_eq_right h0]
  have hg0 : g (v.val 0) = (x, v) := by
    rw [hg]
    exact Prod.ext rfl (simplex_ext (hclamp _ ha.1 ha.2) hb1.symm)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hgc) (v.val 0)
    (show g (v.val 0) ∈ U by rw [hg0]; exact h0)
  obtain ⟨a, haa⟩ : ∃ a, a = v.val 0 + min (ε / 2) ((1 - v.val 0) / 2) := ⟨_, rfl⟩
  have hm : 0 < min (ε / 2) ((1 - v.val 0) / 2) :=
    lt_min (half_pos hε) (half_pos (sub_pos.2 ha1'))
  have hm1 := min_le_left (ε / 2) ((1 - v.val 0) / 2)
  have hm2 := min_le_right (ε / 2) ((1 - v.val 0) / 2)
  have hav : v.val 0 < a := by rw [haa]; exact lt_add_of_pos_right _ hm
  have ha0' : 0 < a := lt_of_le_of_lt ha.1 hav
  have ha1'' : a < 1 := by
    have h2 : (1 - v.val 0) / 2 < 1 - v.val 0 := half_lt_self (sub_pos.2 ha1')
    have h3 := lt_of_le_of_lt hm2 h2
    rw [haa]
    exact lt_sub_iff_add_lt'.1 h3
  have haU : g a ∈ U := by
    refine hball ?_
    have h1 : a - v.val 0 = min (ε / 2) ((1 - v.val 0) / 2) := by
      rw [haa, add_sub_cancel_left]
    rw [Metric.mem_ball, Real.dist_eq, h1, abs_of_pos hm]
    exact lt_of_le_of_lt hm1 (half_lt_self hε)
  obtain ⟨γ, hγ, hmem, hend⟩ := broken_curve x ha0' ha1''
  refine ⟨γ, hγ, hmem, ?_⟩
  obtain ⟨e1, e2, e3⟩ := hend r₀ hr0
  have e : γ r₀ = g a := by
    rw [hg]
    refine Prod.ext e1 (simplex_ext ?_ e3)
    exact e2.trans (hclamp a ha0'.le ha1''.le).symm
  rw [e]
  exact haU

theorem continuous_K [CompactSpace X] [T2Space X] (c : X) :
    @Continuous _ _ _ (vietorisTopology (X × FloerSimplex 2))
      (fun r : Icc (0 : ℝ) 1 => K c r) := by
  haveI : CompactSpace (FloerSimplex 2) := isCompact_iff_compactSpace.1 isCompact_simplex
  refine continuous_generateFrom_iff.2 ?_
  rintro S ⟨U, hU, rfl | rfl⟩
  · have hv : ∀ j : Fin 2, Continuous fun w : Icc (0 : ℝ) 1 × (X × FloerSimplex 2) =>
        w.2.2.val j := fun j =>
      (continuous_apply j).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    have hC : IsClosed {w : Icc (0 : ℝ) 1 × (X × FloerSimplex 2) |
        w.2 ∈ K c w.1 ∧ w.2 ∉ U} := by
      refine IsClosed.inter (IsClosed.inter ?_ ?_) (hU.isClosed_compl.preimage continuous_snd)
      · exact isClosed_eq (continuous_fst.comp continuous_snd) continuous_const
      · exact isClosed_eq (continuous_Fr (continuous_subtype_val.comp continuous_fst) (hv 0)
          (hv 1)) continuous_const
    have h := (isClosedMap_fst_of_compactSpace (X := Icc (0 : ℝ) 1)
      (Y := X × FloerSimplex 2) _ hC).isOpen_compl
    refine (show _ = (fun r : Icc (0 : ℝ) 1 => K c r) ⁻¹' {L | L ⊆ U} from ?_) ▸ h
    ext r
    constructor
    · intro hr z hz
      by_contra hzU
      exact hr ⟨(r, z), ⟨hz, hzU⟩, rfl⟩
    · rintro hr ⟨⟨r', z⟩, ⟨hz, hzU⟩, rfl⟩
      exact hzU (hr hz)
  · refine isOpen_iff_mem_nhds.2 fun r₀ hr₀ => ?_
    obtain ⟨z, hz, hzU⟩ := nonempty_iff_ne_empty.2 hr₀
    obtain ⟨γ, hγ, hmem, h0⟩ := select c r₀ z hz U hU hzU
    refine Filter.mem_of_superset ((hU.preimage hγ).mem_nhds h0) fun r hr => ?_
    exact nonempty_iff_ne_empty.1 ⟨γ r, hmem r, hr⟩

theorem depth_one {Y : Type} [TopologicalSpace Y] (c : CornersChart Y 1) (y : Y) :
    c.depth y = if c.e y 0 = 0 then 1 else 0 := by
  unfold CornersChart.depth
  split_ifs with h
  · rw [show {i : Fin 1 | c.e y i = 0} = {0} from ?_, ncard_singleton]
    ext i
    simp [Subsingleton.elim i 0, h]
  · rw [show {i : Fin 1 | c.e y i = 0} = ∅ from ?_, ncard_empty]
    ext i
    simp [Subsingleton.elim i 0, h]

theorem faceDepth_eq (x : MorseSpace J f 2 Λ p p) (r : Icc (0 : ℝ) 1) (hx : x.image = K p.1 r) :
    x.faceDepth = if (r : ℝ) = 1 then 1 else 0 := by
  unfold MorseSpace.faceDepth
  rw [hx]
  have hj : ∀ i j : Fin 2, j.val = i.val + 1 → i = 0 ∧ j = 1 := by
    intro i j h
    have h1 := j.isLt
    exact ⟨Fin.ext (show i.val = 0 by omega), Fin.ext (show j.val = 1 by omega)⟩
  split_ifs with h
  · rw [show {i : Fin 2 | ∃ j : Fin 2, j.val = i.val + 1 ∧
        ∀ z ∈ K p.1 (r : ℝ), z.2.val i = z.2.val j} = {0} from ?_, ncard_singleton]
    ext i
    constructor
    · rintro ⟨j, h1, -⟩
      exact (hj i j h1).1
    · intro hi
      rw [mem_singleton_iff] at hi
      subst hi
      refine ⟨1, rfl, fun z hz => ?_⟩
      have h2 : Fr 1 (z.2.val 0) (z.2.val 1) = 0 := h ▸ hz.2
      have h3 : sin (π * z.2.val 0 / 2 - π * z.2.val 1 / 2) = 0 := by
        rw [sin_sub]
        unfold Fr at h2
        rwa [one_mul] at h2
      have hπ := pi_pos
      have a0 := z.2.2.2 0
      have a1 := z.2.2.2 1
      have m0 := mul_le_mul_of_nonneg_left a0.2 hπ.le
      have m1 := mul_le_mul_of_nonneg_left a1.2 hπ.le
      have n0 := mul_nonneg hπ.le a0.1
      have n1 := mul_nonneg hπ.le a1.1
      rw [sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)] at h3
      have h4 : π * z.2.val 0 = π * z.2.val 1 := by linarith
      exact mul_left_cancel₀ hπ.ne' h4
  · rw [show {i : Fin 2 | ∃ j : Fin 2, j.val = i.val + 1 ∧
        ∀ z ∈ K p.1 (r : ℝ), z.2.val i = z.2.val j} = ∅ from ?_, ncard_empty]
    refine eq_empty_iff_forall_not_mem.2 fun i => ?_
    rintro ⟨j, h1, h2⟩
    obtain ⟨rfl, rfl⟩ := hj i j h1
    have h3 : ψ r = 1 / 2 := h2 _ (mid_mem p.1 r)
    rw [← psi_one] at h3
    exact h (psi_strictMono.injective h3)

theorem proved :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (J : CompatibleJ M) (f : X → ℝ)
      (F : GradientFlow J f), IsMorseSmale F →
      ∀ (n : ℕ), 2 ≤ n → ∀ (Λ : Type) (p q : X × Λ), trajectoryDimension E f n p.1 q.1 = 1 →
      ∀ x : MorseSpace J f n Λ p q,
      ∃ c : CornersChart (MorseSpace J f n Λ p q) 1, x ∈ c.e.source ∧
        ∀ y ∈ c.e.source, c.breaks y + 1 = y.pieces ∧ c.depth y = c.breaks y + y.faceDepth := by
  intro E _ _ X _ _ M J f F hMS n hn Λ p q hdim x
  obtain ⟨σ0, -⟩ := Quotient.exists_rep x
  obtain ⟨hn2, hc, hqp, -, -⟩ := classify F hMS hn hdim σ0
  clear σ0
  subst hn2 hqp
  haveI := M.compact
  haveI := M.hausdorff
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f := hMS.1.1
  obtain ⟨h, hh⟩ : ∃ h : Icc (0 : ℝ) 1 → MorseSpace J f 2 Λ q q,
      ∀ r, h r = Quotient.mk (StableTrajectories.setoid J f 2 Λ q q) (sig F hf hc r) :=
    ⟨fun r => Quotient.mk (StableTrajectories.setoid J f 2 Λ q q) (sig F hf hc r), fun _ => rfl⟩
  have himg : ∀ r, (h r).image = K q.1 r := fun r => by
    rw [hh]
    exact image_sig F hf hc r
  have hpieces : ∀ r, (h r).pieces = if 0 < (r : ℝ) then 1 else 2 := fun r => by
    rw [hh]
    exact pieces_sig F hf hc r
  have hinj : Function.Injective h := fun r s e => by
    refine K_injective (c := q.1) ?_
    rw [← himg, ← himg, e]
  have hsurj : Function.Surjective h := by
    intro y
    obtain ⟨σ, rfl⟩ := Quotient.exists_rep y
    obtain ⟨-, -, -, hu, hv⟩ := classify F hMS hn hdim σ
    rcases model F hf hc σ.1 hu hv with ⟨r, h0, h1, hiso⟩ | hiso
    · refine ⟨⟨r, h0.le, h1⟩, ?_⟩
      rw [hh]
      refine Quotient.sound ?_
      show TrajectoryIso (sig F hf hc ⟨r, h0.le, h1⟩).1 σ.1
      unfold sig
      rw [dif_pos (show 0 < r from h0)]
      exact TrajectoryIso.symm hiso
    · refine ⟨⟨0, le_rfl, zero_le_one⟩, ?_⟩
      rw [hh]
      refine Quotient.sound ?_
      show TrajectoryIso (sig F hf hc ⟨0, le_rfl, zero_le_one⟩).1 σ.1
      unfold sig
      rw [dif_neg (show ¬ (0 : ℝ) < 0 from lt_irrefl _)]
      exact TrajectoryIso.symm hiso
  obtain ⟨e, he⟩ : ∃ e : Icc (0 : ℝ) 1 ≃ MorseSpace J f 2 Λ q q, ∀ r, e r = h r :=
    ⟨Equiv.ofBijective h ⟨hinj, hsurj⟩, fun _ => rfl⟩
  have eimg : ∀ y, y.image = K q.1 (e.symm y : ℝ) := fun y => by
    conv_lhs => rw [← e.apply_symm_apply y, he]
    exact himg _
  have hKc := continuous_K (X := X) q.1
  have hecont : Continuous e := by
    have hsig : Continuous (sig (J := J) (Λ := Λ) (p := q) F hf hc) := by
      refine continuous_induced_rng.2 ?_
      have e1 : ((fun σ : StableTrajectories J f 2 Λ q q => MorseTrajectory.image σ.1) ∘
          sig F hf hc) = fun r : Icc (0 : ℝ) 1 => K q.1 r := funext fun r => image_sig F hf hc r
      rw [e1]
      exact hKc
    have e2 : (e : Icc (0 : ℝ) 1 → MorseSpace J f 2 Λ q q) =
        (Quotient.mk (StableTrajectories.setoid J f 2 Λ q q)) ∘ sig F hf hc :=
      funext fun r => (he r).trans (hh r)
    rw [e2]
    exact continuous_quot_mk.comp hsig
  have hmeet : ∀ U : Set (X × FloerSimplex 2), IsOpen U →
      IsOpen {y : MorseSpace J f 2 Λ q q | (y.image ∩ U).Nonempty} := by
    intro U hU
    letI := vietorisTopology (X × FloerSimplex 2)
    have hic : Continuous (MorseSpace.image (J := J) (f := f) (n := 2) (Λ := Λ) (p := q)
        (q := q)) := continuous_quot_lift _ continuous_induced_dom
    have hS : IsOpen {L : Set (X × FloerSimplex 2) | L ∩ U ≠ ∅} :=
      TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, hU, Or.inr rfl⟩
    have h1 := hS.preimage hic
    simp only [preimage_setOf_eq, ← nonempty_iff_ne_empty] at h1
    exact h1
  have hv : ∀ j : Fin 2, Continuous fun z : X × FloerSimplex 2 => z.2.val j := fun j =>
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
  have hopen : ∀ t : ℝ, IsOpen {z : X × FloerSimplex 2 | 0 < z.2.val 1 ∧ z.2.val 1 < 1} :=
    fun _ => (isOpen_lt continuous_const (hv 1)).inter (isOpen_lt (hv 1) continuous_const)
  have hsign : ∀ (r : Icc (0 : ℝ) 1) (z : X × FloerSimplex 2), z ∈ K q.1 r →
      0 < z.2.val 1 → z.2.val 1 < 1 → ∀ t : ℝ,
      ∃ P : ℝ, 0 < P ∧ Fr t (z.2.val 0) (z.2.val 1) = ((r : ℝ) - t) * P := by
    intro r z hz h0 h1 t
    have a0 := z.2.2.2 0
    obtain ⟨-, -, hP⟩ := Fr_interior a0.1 a0.2 h0 h1 hz.2
    exact ⟨_, hP, by rw [Fr_shift r, hz.2, zero_add]⟩
  have hmid1 : ∀ r : Icc (0 : ℝ) 1, 0 < (mid q.1 r).2.val 1 ∧ (mid q.1 r).2.val 1 < 1 :=
    fun r => ⟨by show (0 : ℝ) < 1 / 2; norm_num, by show (1 / 2 : ℝ) < 1; norm_num⟩
  have hF : ∀ t : ℝ, Continuous fun z : X × FloerSimplex 2 => Fr t (z.2.val 0) (z.2.val 1) :=
    fun t => continuous_Fr continuous_const (hv 0) (hv 1)
  have hlt : ∀ t : ℝ, IsOpen {y : MorseSpace J f 2 Λ q q | (e.symm y : ℝ) < t} := by
    intro t
    have h1 := hmeet ({z | Fr t (z.2.val 0) (z.2.val 1) < 0} ∩
      {z | 0 < z.2.val 1 ∧ z.2.val 1 < 1}) ((isOpen_lt (hF t) continuous_const).inter (hopen t))
    refine (show _ = {y : MorseSpace J f 2 Λ q q | (e.symm y : ℝ) < t} from ?_) ▸ h1
    ext y
    constructor
    · rintro ⟨z, hz, h2, h3⟩
      rw [eimg] at hz
      obtain ⟨P, hP, eP⟩ := hsign _ z hz h3.1 h3.2 t
      change Fr t (z.2.val 0) (z.2.val 1) < 0 at h2
      rw [eP] at h2
      have := neg_of_mul_neg_left h2 hP.le
      show (e.symm y : ℝ) < t
      linarith
    · intro hy
      obtain ⟨P, hP, eP⟩ := mid_sign q.1 (e.symm y) t
      refine ⟨mid q.1 (e.symm y), ?_, ?_, hmid1 _⟩
      · rw [eimg]
        exact mid_mem _ _
      · show Fr t _ _ < 0
        rw [eP]
        exact mul_neg_of_neg_of_pos (sub_neg.2 hy) hP
  have hgt : ∀ t : ℝ, IsOpen {y : MorseSpace J f 2 Λ q q | t < (e.symm y : ℝ)} := by
    intro t
    have h1 := hmeet ({z | 0 < Fr t (z.2.val 0) (z.2.val 1)} ∩
      {z | 0 < z.2.val 1 ∧ z.2.val 1 < 1}) ((isOpen_lt continuous_const (hF t)).inter (hopen t))
    refine (show _ = {y : MorseSpace J f 2 Λ q q | t < (e.symm y : ℝ)} from ?_) ▸ h1
    ext y
    constructor
    · rintro ⟨z, hz, h2, h3⟩
      rw [eimg] at hz
      obtain ⟨P, hP, eP⟩ := hsign _ z hz h3.1 h3.2 t
      change 0 < Fr t (z.2.val 0) (z.2.val 1) at h2
      rw [eP] at h2
      have := pos_of_mul_pos_left h2 hP.le
      show t < (e.symm y : ℝ)
      linarith
    · intro hy
      obtain ⟨P, hP, eP⟩ := mid_sign q.1 (e.symm y) t
      refine ⟨mid q.1 (e.symm y), ?_, ?_, hmid1 _⟩
      · rw [eimg]
        exact mid_mem _ _
      · show 0 < Fr t _ _
        rw [eP]
        exact mul_pos (sub_pos.2 hy) hP
  obtain ⟨ρ, hρ⟩ : ∃ ρ : MorseSpace J f 2 Λ q q → ℝ, ρ = fun y => (e.symm y : ℝ) := ⟨_, rfl⟩
  have hρc : Continuous ρ := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    rw [ContinuousAt, tendsto_order, hρ]
    exact ⟨fun a ha => (hgt a).mem_nhds ha, fun b hb => (hlt b).mem_nhds hb⟩
  have hρe : ∀ r, ρ (e r) = r := fun r => by rw [hρ]; simp
  have heρ : ∀ y (r : Icc (0 : ℝ) 1), (r : ℝ) = ρ y → e r = y := by
    intro y r hr
    have : r = e.symm y := Subtype.ext (by rw [hr, hρ])
    rw [this, e.apply_symm_apply]
  have hρI : ∀ y, 0 ≤ ρ y ∧ ρ y ≤ 1 := fun y => by
    rw [hρ]
    exact (e.symm y).2
  have ypieces : ∀ y : MorseSpace J f 2 Λ q q, y.pieces = if 0 < ρ y then 1 else 2 := fun y => by
    conv_lhs => rw [← e.apply_symm_apply y, he]
    rw [hpieces, hρ]
  have yface : ∀ y : MorseSpace J f 2 Λ q q, y.faceDepth = if ρ y = 1 then 1 else 0 := fun y => by
    rw [hρ]
    exact faceDepth_eq y _ (eimg y)
  have hIa : ∀ v : Fin 1 → ℝ≥0, (1 + (v 0 : ℝ))⁻¹ ∈ Icc (0 : ℝ) 1 := fun v => by
    have h0 := (v 0).2
    have h1 : (1 : ℝ) ≤ 1 + (v 0 : ℝ) := le_add_of_nonneg_right h0
    exact ⟨inv_nonneg.2 (le_trans zero_le_one h1), inv_le_one_of_one_le₀ h1⟩
  have hIb : ∀ v : Fin 1 → ℝ≥0, min (v 0 : ℝ) 1 ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨le_min (v 0).2 zero_le_one, min_le_right _ _⟩
  have hcoe : Continuous fun v : Fin 1 → ℝ≥0 => (v 0 : ℝ) :=
    NNReal.continuous_coe.comp (continuous_apply 0)
  let A : PartialHomeomorph (MorseSpace J f 2 Λ q q) (Fin 1 → ℝ≥0) :=
    { toFun := fun y _ => Real.toNNReal ((ρ y)⁻¹ - 1)
      invFun := fun v => e ⟨(1 + (v 0 : ℝ))⁻¹, hIa v⟩
      source := {y | 0 < ρ y}
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun v _ => by
        show 0 < ρ (e _)
        rw [hρe]
        have h0 := (v 0).2
        exact inv_pos.2 (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right h0))
      left_inv' := fun y hy => by
        refine heρ y _ ?_
        have h1 : 0 ≤ (ρ y)⁻¹ - 1 := sub_nonneg.2 ((one_le_inv₀ hy).2 (hρI y).2)
        show (1 + ((Real.toNNReal ((ρ y)⁻¹ - 1) : ℝ≥0) : ℝ))⁻¹ = ρ y
        rw [Real.coe_toNNReal _ h1, add_sub_cancel, inv_inv]
      right_inv' := fun v _ => by
        funext i
        rw [Subsingleton.elim i 0]
        show Real.toNNReal ((ρ (e _))⁻¹ - 1) = v 0
        rw [hρe]
        show Real.toNNReal (((1 + (v 0 : ℝ))⁻¹)⁻¹ - 1) = v 0
        rw [inv_inv, add_sub_cancel_left, Real.toNNReal_coe]
      open_source := isOpen_lt continuous_const hρc
      open_target := isOpen_univ
      continuousOn_toFun := continuousOn_pi.2 fun _ =>
        continuous_real_toNNReal.comp_continuousOn
          ((hρc.continuousOn.inv₀ fun y (hy : 0 < ρ y) => hy.ne').sub continuousOn_const)
      continuousOn_invFun := (hecont.comp (Continuous.subtype_mk
        ((continuous_const.add hcoe).inv₀ fun v =>
          (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (v 0).2)).ne') hIa)).continuousOn }
  let B : PartialHomeomorph (MorseSpace J f 2 Λ q q) (Fin 1 → ℝ≥0) :=
    { toFun := fun y _ => Real.toNNReal (ρ y)
      invFun := fun v => e ⟨min (v 0 : ℝ) 1, hIb v⟩
      source := {y | ρ y < 1}
      target := {v | v 0 < 1}
      map_source' := fun y hy => by
        show Real.toNNReal (ρ y) < 1
        exact Real.toNNReal_lt_one.2 hy
      map_target' := fun v hv => by
        show ρ (e _) < 1
        rw [hρe]
        exact lt_of_le_of_lt (min_le_left _ _) (show (v 0 : ℝ) < 1 from hv)
      left_inv' := fun y _ => by
        refine heρ y _ ?_
        show min ((Real.toNNReal (ρ y) : ℝ≥0) : ℝ) 1 = ρ y
        rw [Real.coe_toNNReal _ (hρI y).1, min_eq_left (hρI y).2]
      right_inv' := fun v hv => by
        funext i
        rw [Subsingleton.elim i 0]
        show Real.toNNReal (ρ (e _)) = v 0
        rw [hρe]
        show Real.toNNReal (min (v 0 : ℝ) 1) = v 0
        have h1 : (v 0 : ℝ) ≤ 1 := le_of_lt (show (v 0 : ℝ) < 1 from hv)
        rw [min_eq_left h1, Real.toNNReal_coe]
      open_source := isOpen_lt hρc continuous_const
      open_target := isOpen_lt (continuous_apply 0) continuous_const
      continuousOn_toFun := continuousOn_pi.2 fun _ =>
        (continuous_real_toNNReal.comp hρc).continuousOn
      continuousOn_invFun := (hecont.comp (Continuous.subtype_mk
        (hcoe.min continuous_const) hIb)).continuousOn }
  by_cases hx : 0 < ρ x
  · refine ⟨⟨A, ∅⟩, hx, fun y hy => ?_⟩
    have hy' : 0 < ρ y := hy
    have hb : (⟨A, ∅⟩ : CornersChart (MorseSpace J f 2 Λ q q) 1).breaks y = 0 := by
      unfold CornersChart.breaks
      simp
    have hz : (A y 0 = 0) ↔ ρ y = 1 := by
      show Real.toNNReal ((ρ y)⁻¹ - 1) = 0 ↔ ρ y = 1
      rw [Real.toNNReal_eq_zero, sub_nonpos, inv_le_one₀ hy']
      exact ⟨fun h1 => le_antisymm (hρI y).2 h1, fun h1 => h1.ge⟩
    rw [hb, depth_one, ypieces, yface, if_pos hy', zero_add, zero_add]
    exact ⟨rfl, if_congr hz rfl rfl⟩
  · have hx0 : ρ x < 1 := lt_of_le_of_lt (not_lt.1 hx) zero_lt_one
    refine ⟨⟨B, univ⟩, hx0, fun y hy => ?_⟩
    have hy' : ρ y < 1 := hy
    have hb : (⟨B, univ⟩ : CornersChart (MorseSpace J f 2 Λ q q) 1).breaks y =
        (⟨B, univ⟩ : CornersChart (MorseSpace J f 2 Λ q q) 1).depth y := by
      unfold CornersChart.breaks CornersChart.depth
      simp
    have hz : (B y 0 = 0) ↔ ¬ 0 < ρ y := by
      show Real.toNNReal (ρ y) = 0 ↔ ¬ 0 < ρ y
      rw [Real.toNNReal_eq_zero, not_lt]
    rw [hb, depth_one, ypieces, yface, if_neg hy'.ne, add_zero]
    refine ⟨?_, rfl⟩
    show (if B y 0 = 0 then 1 else 0) + 1 = if 0 < ρ y then 1 else 2
    by_cases h0 : 0 < ρ y
    · rw [if_pos h0, if_neg (fun h => hz.1 h h0)]
    · rw [if_neg h0, if_pos (hz.2 h0)]

end ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Simplex

end
