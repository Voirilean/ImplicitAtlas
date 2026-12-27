import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks.Stability

/-!
# Energy bounds for the unstable components

Each unstable rational component of the domain of a stable map carries a nonconstant
holomorphic map, hence at least the energy gap `δ` by `EnergyFacts.gap`.  Since the total
energy is bounded by `EnergyFacts.bound`, the number of unstable components is uniformly
bounded.
-/

noncomputable section
open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Filter TopologicalSpace MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Impl.Full.GW.GromovSeparated

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks

variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X]
  [ChartedSpace V X] {M : ClosedSymplectic V X} {J : TameJ M} {β : H₂ X} {g n : ℕ}

theorem holomorphic_comp (b : StableMap J β g n) :
    IsHolomorphicOnNormalization J b.domain.curve.surface id (b.u ∘ b.domain.curve.ν) := by
  simpa [IsHolomorphicOnNormalization] using b.hol

theorem isConnected_E {m : ℕ} (A : MarkedCurve g m) (K : ConnectedComponents A.curve.N) :
    IsConnected (E A K) := by
  obtain ⟨x, hx⟩ := E_nonempty A K
  rw [E_eq_component A K hx]
  exact isConnected_connectedComponent

theorem nonconst_on_E (b : StableMap J β g n) (K : ConnectedComponents b.domain.curve.N)
    (hK : unstableRational b.domain K) :
    ∃ x ∈ E b.domain K, ∃ y ∈ E b.domain K,
      (b.u ∘ b.domain.curve.ν) x ≠ (b.u ∘ b.domain.curve.ν) y := by
  have h := noConst_map b K hK
  push_neg at h
  obtain ⟨x, y, hx, hy, hne⟩ := h
  exact ⟨x, hx, y, hy, hne⟩

theorem energy_component_ge {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ (S : AN.NormalizingSurface) (f : S.carrier → X),
      IsHolomorphicOnNormalization J S id f → ∀ A : Set S.carrier, IsClopen A → IsConnected A →
      (∃ x ∈ A, ∃ y ∈ A, f x ≠ f y) → ENNReal.ofReal δ ≤ surfaceEnergy J S f A)
    (b : StableMap J β g n) (K : ConnectedComponents b.domain.curve.N)
    (hK : unstableRational b.domain K) :
    ENNReal.ofReal δ ≤ surfaceEnergy J b.domain.curve.surface
      (b.u ∘ b.domain.curve.ν) (E b.domain K) :=
  hgap b.domain.curve.surface (b.u ∘ b.domain.curve.ν) (holomorphic_comp b)
    (E b.domain K) (isClopen_E b.domain K) (isConnected_E b.domain K)
    (nonconst_on_E b K hK)

theorem E_disjoint {m : ℕ} (A : MarkedCurve g m) {K K' : ConnectedComponents A.curve.N}
    (hKK' : K ≠ K') : Disjoint (E A K) (E A K') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  exact hKK' (hx.symm.trans hx')

/-- Additivity of the local energy over a finite pairwise disjoint measurable union. -/
theorem localEnergy_biUnion_finset {ι : Type*} (u : ℂ → X) (s : Finset ι)
    (V : ι → Set ℂ) (hmeas : ∀ i ∈ s, MeasurableSet (V i))
    (hdisj : (s : Set ι).PairwiseDisjoint V) :
    localEnergy J u (⋃ i ∈ s, V i) = ∑ i ∈ s, localEnergy J u (V i) := by
  classical
  revert hmeas hdisj
  refine Finset.induction_on s ?base ?step
  · intro hmeas hdisj
    simp [localEnergy]
  · intro a s ha ih hmeas hdisj
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hmeas_s : MeasurableSet (⋃ i ∈ s, V i) :=
      Finset.measurableSet_biUnion (s := s) (f := V)
        (fun i hi => hmeas i (Finset.mem_insert_of_mem hi))
    have hdisja : Disjoint (V a) (⋃ i ∈ s, V i) := by
      rw [Set.disjoint_left]
      intro x hxa hxs
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hxs
      exact (Set.disjoint_left.mp (hdisj (Finset.mem_insert_self a s)
        (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi)))) hxa hxi
    change (∫⁻ w in V a ∪ ⋃ i ∈ s, V i,
      ENNReal.ofReal (energyDensity J u w)) = _
    rw [MeasureTheory.lintegral_union hmeas_s hdisja]
    have h1 : (∫⁻ w in V a, ENNReal.ofReal (energyDensity J u w)) =
        localEnergy J u (V a) := rfl
    have h2 : (∫⁻ w in ⋃ i ∈ s, V i, ENNReal.ofReal (energyDensity J u w)) =
        localEnergy J u (⋃ i ∈ s, V i) := rfl
    rw [h1, h2]
    rw [ih (fun i hi => hmeas i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hne => hdisj (Finset.mem_insert_of_mem hi)
        (Finset.mem_insert_of_mem hj) hne)]

/-- Combine finitely many chart-piece families, one inside each component `E K` for `K ∈ S`,
into a single admissible family for the whole normalization. -/
theorem combined_energy_le_surfaceEnergy (b : StableMap J β g n)
    (S : Finset (ConnectedComponents b.domain.curve.N))
    (t : ConnectedComponents b.domain.curve.N → Finset b.domain.curve.N)
    (W₀ : ConnectedComponents b.domain.curve.N → b.domain.curve.N → Set ℂ)
    (hmeas : ∀ K, ∀ z ∈ t K,
      MeasurableSet (W₀ K z) ∧ W₀ K z ⊆ (chartAt ℂ z).target ∧
        (chartAt ℂ z).symm '' W₀ K z ⊆ E b.domain K)
    (hdisj : ∀ K, ((t K : Set b.domain.curve.N).PairwiseDisjoint
      fun z => (chartAt ℂ z).symm '' W₀ K z)) :
    ∑ K ∈ S, (∑ z ∈ t K, localEnergy J
        ((b.u ∘ b.domain.curve.ν) ∘ (chartAt ℂ z).symm) (W₀ K z))
      ≤ surfaceEnergy J b.domain.curve.surface (b.u ∘ b.domain.curve.ν) Set.univ := by
  classical
  let T : Finset b.domain.curve.N := S.biUnion t
  let V : b.domain.curve.N → Set ℂ := fun z =>
    ⋃ K ∈ S, (if z ∈ t K then W₀ K z else ∅)
  have hVeq : ∀ z, V z = ⋃ K ∈ S, (if z ∈ t K then W₀ K z else ∅) := fun _ => rfl
  have hmeasV : ∀ z ∈ T, MeasurableSet (V z) ∧ V z ⊆ (chartAt ℂ z).target ∧
      (chartAt ℂ z).symm '' V z ⊆ Set.univ := by
    intro z hz
    constructor
    · rw [hVeq z]
      exact Finset.measurableSet_biUnion (s := S) (f := fun K => if z ∈ t K then W₀ K z else ∅)
        (fun K hK => by
          by_cases hzt : z ∈ t K
          · simp only [if_pos hzt]
            exact (hmeas K z hzt).1
          · simp only [if_neg hzt]
            exact MeasurableSet.empty)
    constructor
    · intro w hw
      rw [hVeq z] at hw
      obtain ⟨K, hK, hwK⟩ := Set.mem_iUnion₂.mp hw
      by_cases hzt : z ∈ t K
      · simp only [if_pos hzt] at hwK
        exact (hmeas K z hzt).2.1 hwK
      · simp only [if_neg hzt] at hwK
        exact absurd hwK (Set.not_mem_empty w)
    · intro w hw
      exact Set.mem_univ _
  have hdisjV : (T : Set b.domain.curve.N).PairwiseDisjoint
      fun z => (chartAt ℂ z).symm '' V z := by
    intro z hz z' hz' hne
    have unpack : ∀ (z : b.domain.curve.N), z ∈ T → ∀ (x : b.domain.curve.N),
        x ∈ (chartAt ℂ z).symm '' V z →
        ∃ K ∈ S, z ∈ t K ∧ ∃ w ∈ W₀ K z, x = (chartAt ℂ z).symm w := by
      intro z zmem x hx
      obtain ⟨w, hw, rfl⟩ := hx
      rw [hVeq z] at hw
      obtain ⟨K, hK, hwK⟩ := Set.mem_iUnion₂.mp hw
      by_cases hzt : z ∈ t K
      · simp only [if_pos hzt] at hwK
        exact ⟨K, hK, hzt, w, hwK, rfl⟩
      · simp only [if_neg hzt] at hwK
        exact absurd hwK (Set.not_mem_empty w)
    rw [Function.onFun]
    rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨K1, hK1S, hzK1, w1, hw1, hx1⟩ := unpack z hz x hx
    obtain ⟨K2, hK2S, hzK2, w2, hw2, hx2⟩ := unpack z' hz' x hx'
    have hxE1 : x ∈ E b.domain K1 := by
      rw [hx1]
      exact (hmeas K1 z hzK1).2.2 ⟨w1, hw1, rfl⟩
    have hxE2 : x ∈ E b.domain K2 := by
      rw [hx2]
      exact (hmeas K2 z' hzK2).2.2 ⟨w2, hw2, rfl⟩
    have hK12 : K1 = K2 := by
      by_contra h
      exact Set.disjoint_left.mp (E_disjoint b.domain h) hxE1 hxE2
    have hzK2' : z' ∈ t K1 := by rwa [← hK12] at hzK2
    have hw2' : w2 ∈ W₀ K1 z' := by rwa [← hK12] at hw2
    exact Set.disjoint_left.mp (hdisj K1 hzK1 hzK2' hne)
      ⟨w1, hw1, hx1.symm⟩ ⟨w2, hw2', hx2.symm⟩
  have hsumV : ∀ z ∈ T, localEnergy J ((b.u ∘ b.domain.curve.ν) ∘ (chartAt ℂ z).symm) (V z) =
      ∑ K ∈ S, (if z ∈ t K then
        localEnergy J ((b.u ∘ b.domain.curve.ν) ∘ (chartAt ℂ z).symm) (W₀ K z) else 0) := by
    intro z hz
    rw [hVeq z]
    have hlin := localEnergy_biUnion_finset (J := J) (M := M)
      ((b.u ∘ b.domain.curve.ν) ∘ (chartAt ℂ z).symm) S
      (fun K => if z ∈ t K then W₀ K z else ∅)
      (fun K hK => by
        by_cases hzt : z ∈ t K
        · simp only [if_pos hzt]
          exact (hmeas K z hzt).1
        · simp only [if_neg hzt]
          exact MeasurableSet.empty)
      (fun K hK K' hK' hne => by
        rw [Function.onFun]
        rw [Set.disjoint_left]
        intro w hw hw'
        by_cases hzt : z ∈ t K <;> by_cases hzt' : z ∈ t K'
        · simp only [if_pos hzt] at hw
          simp only [if_pos hzt'] at hw'
          have hwE : (chartAt ℂ z).symm w ∈ E b.domain K :=
            (hmeas K z hzt).2.2 ⟨w, hw, rfl⟩
          have hwE' : (chartAt ℂ z).symm w ∈ E b.domain K' :=
            (hmeas K' z hzt').2.2 ⟨w, hw', rfl⟩
          exact Set.disjoint_left.mp (E_disjoint b.domain hne) hwE hwE'
        · simp only [if_pos hzt] at hw
          simp only [if_neg hzt'] at hw'
          exact Set.not_mem_empty w hw'
        · simp only [if_neg hzt] at hw
          exact Set.not_mem_empty w hw
        · simp only [if_neg hzt] at hw
          exact Set.not_mem_empty w hw)
    rw [hlin]
    refine Finset.sum_congr rfl fun K hK => ?_
    by_cases hzt : z ∈ t K
    · simp only [if_pos hzt]
    · simp only [if_neg hzt, localEnergy]
      simp
  have hstep1 : ∑ z ∈ T, localEnergy J ((b.u ∘ b.domain.curve.ν) ∘ (chartAt ℂ z).symm) (V z)
      = ∑ z ∈ T, ∑ K ∈ S, (if z ∈ t K then
          localEnergy J ((b.u ∘ b.domain.curve.ν) ∘ (chartAt ℂ z).symm) (W₀ K z) else 0) :=
    Finset.sum_congr rfl hsumV
  have hswap : ∑ z ∈ T, ∑ K ∈ S, (if z ∈ t K then
        localEnergy J ((b.u ∘ b.domain.curve.ν) ∘ (chartAt ℂ z).symm) (W₀ K z) else 0)
      = ∑ K ∈ S, ∑ z ∈ T, (if z ∈ t K then
          localEnergy J ((b.u ∘ b.domain.curve.ν) ∘ (chartAt ℂ z).symm) (W₀ K z) else 0) :=
    Finset.sum_comm
  have hinner : ∀ K ∈ S, ∑ z ∈ T, (if z ∈ t K then
        localEnergy J ((b.u ∘ b.domain.curve.ν) ∘ (chartAt ℂ z).symm) (W₀ K z) else 0)
      = ∑ z ∈ t K, localEnergy J ((b.u ∘ b.domain.curve.ν) ∘ (chartAt ℂ z).symm) (W₀ K z) := by
    intro K hK
    have hsub : t K ⊆ T := by
      intro z hz
      exact Finset.mem_biUnion.mpr ⟨K, hK, hz⟩
    refine (Finset.sum_subset hsub ?_).symm.trans ?_
    · intro z hzT hztK
      simp only [if_neg hztK]
    · refine Finset.sum_congr rfl fun z hz => ?_
      simp only [if_pos hz]
  have hEq : ∑ K ∈ S, (∑ z ∈ t K, localEnergy J
        ((b.u ∘ b.domain.curve.ν) ∘ (chartAt ℂ z).symm) (W₀ K z))
      = ∑ z ∈ T, localEnergy J ((b.u ∘ b.domain.curve.ν) ∘ (chartAt ℂ z).symm) (V z) := by
    rw [hstep1, hswap]
    exact Finset.sum_congr rfl fun K hK => (hinner K hK).symm
  rw [hEq]
  have hle : ∑ z ∈ T, localEnergy J ((b.u ∘ b.domain.curve.ν) ∘ (chartAt ℂ z).symm) (V z)
      ≤ surfaceEnergy J b.domain.curve.surface (b.u ∘ b.domain.curve.ν) Set.univ := by
    rw [surfaceEnergy]
    exact le_iSup_of_le T (le_iSup_of_le V (le_iSup_of_le hmeasV (le_iSup_of_le hdisjV le_rfl)))
  exact hle

/-- From the energy gap, a witness family of small chart pieces inside an unstable component
carrying more than `δ/2` energy. -/
theorem exists_witness_family (b : StableMap J β g n) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ (S : AN.NormalizingSurface) (f : S.carrier → X),
      IsHolomorphicOnNormalization J S id f → ∀ A : Set S.carrier, IsClopen A → IsConnected A →
      (∃ x ∈ A, ∃ y ∈ A, f x ≠ f y) → ENNReal.ofReal δ ≤ surfaceEnergy J S f A)
    (K : ConnectedComponents b.domain.curve.N) (hK : unstableRational b.domain K) :
    ∃ (t : Finset b.domain.curve.N) (W : b.domain.curve.N → Set ℂ),
      (∀ z ∈ t, MeasurableSet (W z) ∧ W z ⊆ (chartAt ℂ z).target ∧
        (chartAt ℂ z).symm '' W z ⊆ E b.domain K) ∧
      ((t : Set b.domain.curve.N).PairwiseDisjoint fun z => (chartAt ℂ z).symm '' W z) ∧
      ENNReal.ofReal (δ / 2) < ∑ z ∈ t, localEnergy J
        ((b.u ∘ b.domain.curve.ν) ∘ (chartAt ℂ z).symm) (W z) := by
  have hlt : ENNReal.ofReal (δ / 2) < surfaceEnergy J b.domain.curve.surface
      (b.u ∘ b.domain.curve.ν) (E b.domain K) := by
    refine lt_of_lt_of_le ?_ (energy_component_ge hδ hgap b K hK)
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith
  unfold surfaceEnergy at hlt
  rw [lt_iSup_iff] at hlt
  obtain ⟨t, hlt⟩ := hlt
  rw [lt_iSup_iff] at hlt
  obtain ⟨W, hlt⟩ := hlt
  rw [lt_iSup_iff] at hlt
  obtain ⟨hmeas, hlt⟩ := hlt
  rw [lt_iSup_iff] at hlt
  obtain ⟨hdisj, hlt⟩ := hlt
  exact ⟨t, W, hmeas, hdisj, hlt⟩

/-- The finite set of unstable rational components of a marked curve. -/
noncomputable def unstableFinset {m : ℕ} (A : MarkedCurve g m) :
    Finset (ConnectedComponents A.curve.N) :=
  letI : LocallyConnectedSpace A.curve.N := ChartedSpace.locallyConnectedSpace ℂ A.curve.N
  letI : Finite (ConnectedComponents A.curve.N) := finite_connectedComponents A.curve.N
  letI : Fintype (ConnectedComponents A.curve.N) := Fintype.ofFinite _
  letI : DecidablePred (fun K : ConnectedComponents A.curve.N => unstableRational A K) :=
    fun K => Classical.propDecidable _
  Finset.univ.filter (fun K => unstableRational A K)

theorem mem_unstableFinset {m : ℕ} (A : MarkedCurve g m) {K : ConnectedComponents A.curve.N} :
    K ∈ unstableFinset A ↔ unstableRational A K := by
  classical
  rw [unstableFinset]
  simp

/-- The number of unstable components of the domain of a stable map in class `β` is bounded
uniformly by twice the energy bound divided by the energy gap. -/
theorem card_unstable_le {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ (S : AN.NormalizingSurface) (f : S.carrier → X),
      IsHolomorphicOnNormalization J S id f → ∀ A : Set S.carrier, IsClopen A → IsConnected A →
      (∃ x ∈ A, ∃ y ∈ A, f x ≠ f y) → ENNReal.ofReal δ ≤ surfaceEnergy J S f A)
    (C : ℝ≥0) (hbound : ∀ c : StableMap J β g n,
      surfaceEnergy J c.domain.curve.surface (c.u ∘ c.domain.curve.ν) Set.univ ≤ (C : ℝ≥0∞))
    (b : StableMap J β g n) :
    (unstableFinset b.domain).card ≤ Nat.ceil (2 * (C : ℝ) / δ) := by
  classical
  set S : Finset (ConnectedComponents b.domain.curve.N) := unstableFinset b.domain
  let t (K : ConnectedComponents b.domain.curve.N) : Finset b.domain.curve.N :=
    if h : unstableRational b.domain K then
      Classical.choose (exists_witness_family b hδ hgap K h)
    else ∅
  let W₀ (K : ConnectedComponents b.domain.curve.N) : b.domain.curve.N → Set ℂ :=
    if h : unstableRational b.domain K then
      Classical.choose (Classical.choose_spec (exists_witness_family b hδ hgap K h))
    else fun _ => ∅
  have hspec : ∀ K (hK : unstableRational b.domain K),
      (∀ z ∈ t K, MeasurableSet (W₀ K z) ∧ W₀ K z ⊆ (chartAt ℂ z).target ∧
        (chartAt ℂ z).symm '' W₀ K z ⊆ E b.domain K) ∧
      ((t K : Set b.domain.curve.N).PairwiseDisjoint fun z => (chartAt ℂ z).symm '' W₀ K z) ∧
      ENNReal.ofReal (δ / 2) < ∑ z ∈ t K, localEnergy J
        ((b.u ∘ b.domain.curve.ν) ∘ (chartAt ℂ z).symm) (W₀ K z) := by
    intro K hK
    have ht : t K = Classical.choose (exists_witness_family b hδ hgap K hK) := by
      simp only [t, dif_pos hK]
    have hW : W₀ K = Classical.choose (Classical.choose_spec
        (exists_witness_family b hδ hgap K hK)) := by
      simp only [W₀, dif_pos hK]
    rw [ht, hW]
    exact Classical.choose_spec (Classical.choose_spec
      (exists_witness_family b hδ hgap K hK))
  have hmeas : ∀ K, ∀ z ∈ t K, MeasurableSet (W₀ K z) ∧ W₀ K z ⊆ (chartAt ℂ z).target ∧
      (chartAt ℂ z).symm '' W₀ K z ⊆ E b.domain K := by
    intro K z hz
    by_cases hK : unstableRational b.domain K
    · exact (hspec K hK).1 z hz
    · simp only [t, dif_neg hK] at hz
      simp at hz
  have hdisj : ∀ K, ((t K : Set b.domain.curve.N).PairwiseDisjoint
      fun z => (chartAt ℂ z).symm '' W₀ K z) := by
    intro K
    by_cases hK : unstableRational b.domain K
    · exact (hspec K hK).2.1
    · simp only [t, dif_neg hK]
      intro a ha
      simp at ha
  have hlow : ENNReal.ofReal ((S.card : ℝ) * (δ / 2)) ≤
      ∑ K ∈ S, ∑ z ∈ t K, localEnergy J
        ((b.u ∘ b.domain.curve.ν) ∘ (chartAt ℂ z).symm) (W₀ K z) := by
    have hterm : ∀ K ∈ S, ENNReal.ofReal (δ / 2) ≤ ∑ z ∈ t K, localEnergy J
        ((b.u ∘ b.domain.curve.ν) ∘ (chartAt ℂ z).symm) (W₀ K z) := by
      intro K hK
      exact le_of_lt (hspec K ((mem_unstableFinset b.domain).mp hK)).2.2
    have hconst : ENNReal.ofReal ((S.card : ℝ) * (δ / 2)) =
        ∑ K ∈ S, ENNReal.ofReal (δ / 2) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast S.card,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg S.card)]
    rw [hconst]
    exact Finset.sum_le_sum hterm
  have hcomb := combined_energy_le_surfaceEnergy (J := J) (M := M) b S t W₀ hmeas hdisj
  have hENN : ENNReal.ofReal ((S.card : ℝ) * (δ / 2)) ≤ (C : ℝ≥0∞) := by
    refine le_trans (le_trans hlow hcomb) (hbound b)
  have hreal : (S.card : ℝ) * (δ / 2) ≤ (C : ℝ) := by
    have hENN' : ENNReal.ofReal ((S.card : ℝ) * (δ / 2)) ≤ ENNReal.ofReal (C : ℝ) := by
      simpa [ENNReal.ofReal_coe_nnreal] using hENN
    exact (ENNReal.ofReal_le_ofReal_iff C.coe_nonneg).mp hENN'
  have hδ2 : 0 < δ / 2 := by linarith
  have hcard0 : (S.card : ℝ) ≤ (C : ℝ) / (δ / 2) :=
    (le_div_iff₀ hδ2).mpr hreal
  have hcard : (S.card : ℝ) ≤ 2 * (C : ℝ) / δ := by
    have hdiv : (C : ℝ) / (δ / 2) = 2 * (C : ℝ) / δ := by
      field_simp
      ring
    linarith
  exact_mod_cast le_trans hcard (Nat.le_ceil (2 * (C : ℝ) / δ))

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks
