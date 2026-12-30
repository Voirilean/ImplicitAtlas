import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Collect
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Collar

/-! Absorbing the quadratic error at once for all the truncations.
All parameter directions share the same scalar coefficient bounds. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
open Buffer
variable {I P : Type} {l : Filter I} {δ : I → ℝ} {S : Set P}

theorem uniform_induction (H : I → ℕ → Prop) (h0 : ∀ᶠ i in l, H i 0)
    (hs : ∀ N : I → ℕ, (∀ᶠ i in l, H i (N i)) → ∀ᶠ i in l, H i (N i + 1)) :
    ∀ᶠ i in l, ∀ n, H i n := by
  classical
  have h : ∀ i, ∃ n, H i 0 → H i n ∧ (H i (n+1) → ∀ k, H i k) := by
    intro i
    by_cases he : ∃ n, H i n ∧ ¬ H i (n+1)
    · obtain ⟨n,hn,hn'⟩ := he
      exact ⟨n,fun _ => ⟨hn,fun h => (hn' h).elim⟩⟩
    refine ⟨0,fun hi => ⟨hi,fun _ k => ?_⟩⟩
    induction k with
    | zero => exact hi
    | succ k ih => exact by_contra fun h => he ⟨k,ih,h⟩
  choose N hN using h
  have h1 := hs N (h0.mono fun i hi => (hN i hi).1)
  exact (h0.and h1).mono fun i hi => (hN i hi.1).2 hi.2

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

def partialBound (S : Set P) (x : ℕ → P → Sol (outer D)) (r : ℝ) (m : ℕ) :=
  ∃ β : ℕ → ℝ, (∀ k, 0 ≤ β k) ∧ (∑ k ∈ Finset.range m, β k ≤ r) ∧
    (∀ k < m, ∀ p ∈ S, field_bound (outer D) (x k p) (β k))

theorem absorb (hg : stableRange g n) (hks : KSInjective F b)
    (hδ : Tendsto δ l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ δ i)
    (x : I → ℕ → P → Sol (outer D)) (z : I → ℕ → P → Dat (outer D))
    (hsol : ∀ i k, ∀ p ∈ S, (outer D).DatOk (z i k p) ∧ (outer D).Adm (x i k p) ∧
      (outer D).Solves (x i k p) (z i k p))
    (hm : ∀ (N : I → ℕ) (β : I → ℕ → ℝ), budget l δ N β →
      (∀ᶠ i in l, ∀ k < N i, ∀ p ∈ S, field_bound (outer D) (x i k p) (β i k)) →
      cost l δ N (fun i k B => ∀ p ∈ S, inward_bound D (z i k p) B)) :
    ∀ᶠ i in l, ∀ m, partialBound D S (x i) (δ i) m := by
  classical
  obtain ⟨L,hL,hb⟩ := extension_estimate D hg hks
  refine uniform_induction (fun i m => partialBound D S (x i) (δ i) m)
    (hn.mono fun i hi => ⟨0,fun _ => le_rfl,by simpa using hi,fun k hk => absurd hk (Nat.not_lt_zero _)⟩) ?_
  intro N hN
  have he : ∀ i, ∃ β : ℕ → ℝ, partialBound D S (x i) (δ i) (N i) →
      (∀ k, 0 ≤ β k) ∧ (∑ k ∈ Finset.range (N i), β k ≤ δ i) ∧
        ∀ k < N i, ∀ p ∈ S, field_bound (outer D) (x i k p) (β k) := by
    intro i
    by_cases hi : partialBound D S (x i) (δ i) (N i)
    · exact ⟨hi.choose,fun _ => hi.choose_spec⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose β hβ using he
  obtain ⟨C,hC,hb'⟩ := hm N β
    ⟨hN.mono fun i hi k _ => (hβ i hi).1 k,hN.mono fun i hi => (hβ i hi).2.1⟩
    (hN.mono fun i hi => (hβ i hi).2.2)
  have ht : Tendsto (fun i => L*C*δ i) l (𝓝 0) := by simpa using hδ.const_mul (L*C)
  filter_upwards [hb',hn,ht.eventually (gt_mem_nhds zero_lt_one)] with i hi hpos ht'
  obtain ⟨c,hc,hs,hi'⟩ := hi
  refine ⟨fun k => L * c k,fun k => mul_nonneg hL.le (hc k),?_,?_⟩
  · rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hs hL.le).trans ?_
    calc L * (C * δ i ^ 2) = (L*C*δ i)*δ i := by ring
         _ ≤ δ i := mul_le_of_le_one_left hpos (le_of_lt ht')
  intro k hk p hp
  obtain ⟨hz,hx,hs'⟩ := hsol i k p hp
  exact hb _ hz _ hx hs' _ (hc k) (hi' k (Nat.le_of_lt_succ hk) _ le_rfl p hp)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
