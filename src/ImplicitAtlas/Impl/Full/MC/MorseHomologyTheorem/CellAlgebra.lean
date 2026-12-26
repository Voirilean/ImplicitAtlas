import ImplicitAtlas.Specs.Full.MC.MorseCellFiltration

/-! The cellular homology theorem for a chain complex of abelian groups with a finite cell
filtration (Salamon, *Morse theory, the Conley index and Floer homology*, 1990, index
filtrations; Audin–Damian, §4.9; Hatcher, *Algebraic Topology*, Theorem 2.35). -/

noncomputable section
open CategoryTheory
open scoped Classical

namespace ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.CellAlgebra
open ImplicitAtlas.Full ImplicitAtlas.Full.MC

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

section Homology
attribute [-instance] AddCommGroup.toIntModule

/-- Cycles of degree `n`. -/
def cycles (L : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ) : AddSubgroup (L.X n) :=
  (L.d n (n - 1)).hom.toAddMonoidHom.ker

/-- Boundaries of degree `n`, inside the cycles. -/
def boundaries (L : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ) : AddSubgroup (cycles L n) :=
  AddSubgroup.comap (cycles L n).subtype (L.d (n + 1) n).hom.toAddMonoidHom.range

theorem mem_cycles {L : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n : ℕ} {z : L.X n} :
    z ∈ cycles L n ↔ (L.d n (n - 1)).hom z = 0 := Iff.rfl

theorem mem_boundaries {L : ChainComplex (ModuleCat.{0} ℤ) ℕ} {n : ℕ} {a : cycles L n} :
    a ∈ boundaries L n ↔ ∃ y : L.X (n + 1), (L.d (n + 1) n).hom y = a.1 := Iff.rfl

/-- Homology of a chain complex of abelian groups as cycles modulo boundaries. -/
theorem homologyEquiv (L : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ) :
    Nonempty (↥(L.homology n) ≃+ (cycles L n ⧸ boundaries L n)) := by
  have hi : (ComplexShape.down ℕ).prev n = n + 1 := ChainComplex.prev ℕ n
  have hk : (ComplexShape.down ℕ).next n = n - 1 := by cases n <;> simp
  let S := L.sc' (n + 1) n (n - 1)
  let e := (L.homologyIsoSc' (n + 1) n (n - 1) hi hk ≪≫
    S.moduleCatHomologyIso).toLinearEquiv.toAddEquiv
  let h : cycles L n →+ S.moduleCatLeftHomologyData.H :=
    AddMonoidHom.mk' (fun z => S.moduleCatLeftHomologyData.π.hom
      ⟨z.1, (show S.g.hom z.1 = 0 from z.2)⟩) (fun a b => by
      rw [← map_add]
      rfl)
  have hsurj : Function.Surjective h := by
    intro y
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective (LinearMap.range S.moduleCatToCycles) y
    exact ⟨⟨x.1, (show (L.d n (n - 1)).hom x.1 = 0 from x.2)⟩, hx⟩
  have hker : h.ker = boundaries L n := by
    ext z
    refine AddMonoidHom.mem_ker.trans ?_
    refine (Submodule.Quotient.mk_eq_zero (LinearMap.range S.moduleCatToCycles)).trans ?_
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, congrArg Subtype.val hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, Subtype.ext hx⟩
  exact ⟨e.trans ((QuotientAddGroup.quotientKerEquivOfSurjective h hsurj).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq hker))⟩

end Homology

section Filtration

variable {K : ChainComplex (ModuleCat.{0} ℤ) ℕ} {P : Type} {ind : P → ℤ}
  (C : CellFiltration K ind)

theorem filt_le {k k' : ℕ} (h : k ≤ k') (n : ℕ) : C.F k n ≤ C.F k' n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (C.mono _ n)

theorem boundary_cycle (n : ℕ) (x : K.X (n + 1)) :
    (K.d n (n - 1)).hom ((K.d (n + 1) n).hom x) = 0 := by
  have h := congrArg (fun f => f.hom x) (K.d_comp_d (n + 1) n (n - 1))
  exact h

/-- A cycle of degree at least `k` in the `k`-th stage bounds inside that stage. -/
theorem stage_acyclic (k : ℕ) : ∀ (n : ℕ) (z : K.X n), k ≤ n → z ∈ C.F k n →
    (K.d n (n - 1)).hom z = 0 → ∃ b ∈ C.F k (n + 1), (K.d (n + 1) n).hom b = z := by
  induction k with
  | zero =>
    intro n z _ hz _
    rw [C.bot, Submodule.mem_bot] at hz
    exact ⟨0, zero_mem _, by rw [map_zero, hz]⟩
  | succ k ih =>
    intro n z hkn hz hdz
    obtain ⟨a, b, hb, w, hw, ha, heq⟩ := C.generate k n z hz (by rw [hdz]; exact zero_mem _)
    have ha0 : a = 0 := ha (by omega)
    rw [ha0, map_zero, zero_add] at heq
    have hdw : (K.d n (n - 1)).hom w = 0 := by
      have h := congrArg (K.d n (n - 1)).hom heq
      rw [hdz, map_add, boundary_cycle, zero_add] at h
      exact h.symm
    obtain ⟨b', hb', hbw⟩ := ih n w (by omega) hw hdw
    refine ⟨b + b', add_mem hb (C.mono k (n + 1) hb'), ?_⟩
    rw [map_add, hbw]
    exact heq.symm

/-- Every cycle is homologous to a cycle of the `(n+1)`-st stage. -/
theorem push_cycle (n : ℕ) (j : ℕ) : ∀ z : K.X n, z ∈ C.F (n + 1 + j) n →
    (K.d n (n - 1)).hom z = 0 → ∃ z' ∈ C.F (n + 1) n, (K.d n (n - 1)).hom z' = 0 ∧
      ∃ b : K.X (n + 1), z - z' = (K.d (n + 1) n).hom b := by
  induction j with
  | zero =>
    intro z hz hdz
    exact ⟨z, hz, hdz, 0, by rw [sub_self, map_zero]⟩
  | succ j ih =>
    intro z hz hdz
    obtain ⟨a, b, _, w, hw, ha, heq⟩ :=
      C.generate (n + 1 + j) n z hz (by rw [hdz]; exact zero_mem _)
    have ha0 : a = 0 := ha (by omega)
    rw [ha0, map_zero, zero_add] at heq
    have hdw : (K.d n (n - 1)).hom w = 0 := by
      have h := congrArg (K.d n (n - 1)).hom heq
      rw [hdz, map_add, boundary_cycle, zero_add] at h
      exact h.symm
    obtain ⟨z', hz', hdz', b', hb'⟩ := ih w hw hdw
    refine ⟨z', hz', hdz', b + b', ?_⟩
    rw [map_add, ← hb', heq]
    abel

/-- A chain whose boundary lies in the `(n+1)`-st stage can be replaced by one of the
`(n+2)`-nd stage with the same boundary. -/
theorem push_chain (n : ℕ) (j : ℕ) : ∀ x : K.X (n + 1), x ∈ C.F (n + 2 + j) (n + 1) →
    (K.d (n + 1) n).hom x ∈ C.F (n + 1) n →
    ∃ y ∈ C.F (n + 2) (n + 1), (K.d (n + 1) n).hom y = (K.d (n + 1) n).hom x := by
  induction j with
  | zero =>
    intro x hx _
    exact ⟨x, hx, rfl⟩
  | succ j ih =>
    intro x hx hdx
    have hdx' : (K.d (n + 1) n).hom x ∈ C.F (n + 2 + j) n := filt_le C (by omega) n hdx
    obtain ⟨a, b, _, w, hw, ha, heq⟩ := C.generate (n + 2 + j) (n + 1) x hx hdx'
    have ha0 : a = 0 := ha (by omega)
    rw [ha0, map_zero, zero_add] at heq
    have hdw : (K.d (n + 1) n).hom x = (K.d (n + 1) n).hom w := by
      have h := congrArg (K.d (n + 1) n).hom heq
      have h0 : (K.d (n + 1) n).hom ((K.d (n + 1 + 1) (n + 1)).hom b) = 0 :=
        boundary_cycle (K := K) (n + 1) b
      rw [map_add, h0, zero_add] at h
      exact h
    obtain ⟨y, hy, hdy⟩ := ih w hw (hdw ▸ hdx)
    exact ⟨y, hy, hdy.trans hdw.symm⟩

end Filtration

theorem proved :
    ∀ (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (P : Type) [Fintype P] (ind : P → ℤ), (∀ p, 0 ≤ ind p) →
      ∀ (C : CellFiltration K ind) (D : RigidTrajectoryData P ind),
      (∀ (k : ℕ) (q : {p : P // ind p = ((k + 1 : ℕ) : ℤ)}),
        ∃ b ∈ C.F (k + 1) (k + 1), ∃ w ∈ C.F k k,
          (K.d (k + 1) k).hom (C.cell (k + 1) q) =
            (∑ p : {p : P // ind p = (k : ℤ)}, reverseCount D q.1 p.1 • C.cell k p) +
              (K.d (k + 1) k).hom b + w) →
      ∃ hc : CancellationStatement D, ∀ n : ℕ,
        Nonempty (↥((Comparison.down D hc).homology n) ≃+ ↥(K.homology n)) := by
  intro K P _ ind hind0 C D hcells
  let S : ℕ → Type := fun n => {p : P // ind p = (n : ℤ)}
  let γ : ∀ n : ℕ, (S n →₀ ℤ) →ₗ[ℤ] K.X n := fun n => Finsupp.linearCombination ℤ (C.cell n)
  let δ : ∀ n : ℕ, (S (n + 1) →₀ ℤ) →ₗ[ℤ] (S n →₀ ℤ) := fun n =>
    descendingDifferential D (reverseCount D) (n : ℤ)
  let d : ∀ n : ℕ, K.X (n + 1) →ₗ[ℤ] K.X n := fun n => (K.d (n + 1) n).hom
  let Bd : ∀ n : ℕ, Submodule ℤ (K.X n) := fun n =>
    Submodule.map (d n) (C.F (n + 1) (n + 1)) ⊔ C.F n n
  have hdd : ∀ (n : ℕ) (x : K.X (n + 2)), d n (d (n + 1) x) = 0 := fun n x =>
    boundary_cycle (K := K) (n + 1) x
  have hBd_F : ∀ (n : ℕ) (w : K.X n), w ∈ C.F n n → w ∈ Bd n := fun n w hw =>
    Submodule.mem_sup_right hw
  have hBd_d : ∀ (n : ℕ) (b : K.X (n + 1)), b ∈ C.F (n + 1) (n + 1) → d n b ∈ Bd n :=
    fun n b hb => Submodule.mem_sup_left (Submodule.mem_map_of_mem hb)
  have hBd_split : ∀ (n : ℕ) (x : K.X n), x ∈ Bd n →
      ∃ b ∈ C.F (n + 1) (n + 1), ∃ w ∈ C.F n n, d n b + w = x := by
    intro n x hx
    obtain ⟨y, hy, w, hw, h⟩ := Submodule.mem_sup.mp hx
    obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp hy
    exact ⟨b, hb, w, hw, h⟩
  have hind : ∀ (n : ℕ) (a : S n →₀ ℤ), γ n a ∈ Bd n → a = 0 := by
    intro n a ha
    obtain ⟨b, hb, w, hw, h⟩ := hBd_split n _ ha
    exact C.independent n a b hb w hw h.symm
  have hγ : ∀ (n : ℕ) (a : S n →₀ ℤ), γ n a ∈ C.F (n + 1) n := by
    intro n a
    change Finsupp.linearCombination ℤ (C.cell n) a ∈ C.F (n + 1) n
    rw [Finsupp.linearCombination_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (C.cell_mem n i)
  have hδ1 : ∀ (n : ℕ) (q : S (n + 1)), δ n (Finsupp.single q 1) =
      ∑ p : S n, reverseCount D q.1 p.1 • Finsupp.single p (1 : ℤ) := by
    intro n q
    have h1 : δ n (Finsupp.single q 1) =
        ∑ p : S n, descendingEntry ind (reverseCount D) q.1 p.1 • Finsupp.single p (1 : ℤ) := by
      change Finsupp.linearCombination ℤ _ (Finsupp.single q 1) = _
      rw [Finsupp.linearCombination_single, one_smul]
    rw [h1]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h : ind q.1 - ind p.1 = 1 := by
      have hq : ind q.1 = ((n + 1 : ℕ) : ℤ) := q.2
      have hp : ind p.1 = (n : ℤ) := p.2
      omega
    rw [descendingEntry, if_pos h]
  have hcell : ∀ (n : ℕ) (a : S (n + 1) →₀ ℤ), d n (γ (n + 1) a) - γ n (δ n a) ∈ Bd n := by
    intro n a
    let φ : (S (n + 1) →₀ ℤ) →ₗ[ℤ] K.X n := (d n).comp (γ (n + 1)) - (γ n).comp (δ n)
    have hφ : ∀ a, φ a ∈ Bd n := by
      intro a
      induction a using Finsupp.induction_linear
      · rw [map_zero]
        exact zero_mem _
      · rename_i f g hf hg
        rw [map_add]
        exact add_mem hf hg
      · rename_i q m
        have hm : (Finsupp.single q m : S (n + 1) →₀ ℤ) = m • Finsupp.single q 1 := by
          rw [Finsupp.smul_single_one]
        rw [hm, map_smul]
        refine Submodule.smul_mem _ _ ?_
        obtain ⟨b, hb, w, hw, h⟩ := hcells n q
        have h1 : d n (γ (n + 1) (Finsupp.single q 1)) = d n (C.cell (n + 1) q) := by
          change d n (Finsupp.linearCombination ℤ (C.cell (n + 1)) (Finsupp.single q 1)) = _
          rw [Finsupp.linearCombination_single, one_smul]
        have h2 : γ n (δ n (Finsupp.single q 1)) =
            ∑ p : S n, reverseCount D q.1 p.1 • C.cell n p := by
          rw [hδ1, map_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [map_smul]
          change _ • Finsupp.linearCombination ℤ (C.cell n) (Finsupp.single p 1) = _
          rw [Finsupp.linearCombination_single, one_smul]
        have h3 : φ (Finsupp.single q 1) = d n b + w := by
          change d n (γ (n + 1) (Finsupp.single q 1)) - γ n (δ n (Finsupp.single q 1)) = _
          rw [h1, h2]
          change (K.d (n + 1) n).hom (C.cell (n + 1) q) - _ = (K.d (n + 1) n).hom b + w
          rw [h]
          abel
        rw [h3]
        exact add_mem (hBd_d n b hb) (hBd_F n w hw)
    exact hφ a
  have hδδ : ∀ (n : ℕ) (c : S (n + 2) →₀ ℤ), δ n (δ (n + 1) c) = 0 := by
    intro n c
    apply hind n
    obtain ⟨b, _, w, hw, h⟩ := hBd_split (n + 1) _ (hcell (n + 1) c)
    have h1 := congrArg (d n) h
    rw [map_add, map_sub, hdd, hdd, zero_add, zero_sub] at h1
    have h2 : d n (γ (n + 1) (δ (n + 1) c)) ∈ Bd n := by
      have hw' : d n w ∈ Bd n := hBd_d n w hw
      rw [h1] at hw'
      exact neg_mem_iff.mp hw'
    have h3 := sub_mem h2 (hcell n (δ (n + 1) c))
    rwa [sub_sub_cancel] at h3
  have hc : CancellationStatement D := by
    intro p r hpr
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ind p = (n : ℤ) := ⟨(ind p).toNat, (Int.toNat_of_nonneg (hind0 p)).symm⟩
    have hr : ind r = ((n + 2 : ℕ) : ℤ) := by
      push_cast
      omega
    let p' : S n := ⟨p, hn⟩
    let r' : S (n + 2) := ⟨r, hr⟩
    have h0 := hδδ n (Finsupp.single r' 1)
    have h1 : δ n (δ (n + 1) (Finsupp.single r' 1)) p' =
        ∑ q : S (n + 1), morseCoefficient D p q.1 * morseCoefficient D q.1 r := by
      rw [hδ1 (n + 1) r', map_sum, Finset.sum_apply']
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul, Finsupp.smul_apply, hδ1 n q, Finset.sum_apply',
        Finset.sum_eq_single_of_mem p' (Finset.mem_univ p')]
      · rw [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one]
        change morseCoefficient D q.1 r * morseCoefficient D p q.1 = _
        exact mul_comm _ _
      · intro b _ hb
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hb, smul_zero]
    have h2 : (∑ q : S (n + 1), morseCoefficient D p q.1 * morseCoefficient D q.1 r) = 0 := by
      rw [← h1, h0]
      rfl
    have h3 : (∑ q : P, morseCoefficient D p q * morseCoefficient D q r) = 0 := by
      have hz : ∑ q : {q : P // ¬ind q = ((n + 1 : ℕ) : ℤ)},
          morseCoefficient D p q.1 * morseCoefficient D q.1 r = 0 := by
        apply Finset.sum_eq_zero
        intro q _
        have h : ¬ind q.1 - ind p = 1 := by
          have hq := q.2
          omega
        rw [morseCoefficient, dif_neg h, zero_mul]
      have hs := Fintype.sum_subtype_add_sum_subtype (fun q => ind q = ((n + 1 : ℕ) : ℤ))
        (fun q => morseCoefficient D p q * morseCoefficient D q r)
      rw [hz, add_zero] at hs
      rw [← hs]
      exact h2
    refine Eq.trans ?_ h3
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : ind q - ind p = 1
    · have hrq : ind r - ind q = 1 := by omega
      simp only [morseCoefficient, signedCount, dif_pos hq, dif_pos hrq, Finset.sum_mul_sum]
    · rw [dif_neg hq, morseCoefficient, dif_neg hq, zero_mul]
  refine ⟨hc, fun n => ?_⟩
  let L := Comparison.down D hc
  have hLd : ∀ m : ℕ, L.d (m + 1) m =
      ModuleCat.ofHom (descendingDifferential D (reverseCount D) (m : ℤ)) := fun m =>
    ChainComplex.of_d _ _ _ m
  have hLδ : ∀ (m : ℕ) (x : S (m + 1) →₀ ℤ), (L.d (m + 1) m).hom x = δ m x := by
    intro m x
    rw [hLd]
    rfl
  let Zc : AddSubgroup (L.X n) := cycles L n
  let Zk : AddSubgroup (K.X n) := cycles K n
  let coords : Zc → (S n →₀ ℤ) := fun a => a.1
  have lift : ∀ a : Zc, ∃ z : Zk, z.1 ∈ C.F (n + 1) n ∧ z.1 - γ n (coords a) ∈ Bd n := by
    intro a
    have key : ∃ z : K.X n, (K.d n (n - 1)).hom z = 0 ∧ z ∈ C.F (n + 1) n ∧
        z - γ n (coords a) ∈ Bd n := by
      have ha : (L.d n (n - 1)).hom (coords a) = 0 := mem_cycles.mp a.2
      generalize coords a = x at ha ⊢
      cases n with
      | zero =>
        refine ⟨γ 0 x, ?_, hγ 0 x, ?_⟩
        · have h0 : K.d 0 (0 - 1) = 0 := K.shape _ _ (by simp)
          rw [h0]
          rfl
        · rw [sub_self]
          exact zero_mem _
      | succ m =>
        have hx : δ m x = 0 := by
          rw [← hLδ]
          exact ha
        have h1 := hcell m x
        rw [hx, map_zero, sub_zero] at h1
        obtain ⟨b, hb, w, hw, h⟩ := hBd_split m _ h1
        have hdw : (K.d m (m - 1)).hom w = 0 := by
          have h2 := congrArg (K.d m (m - 1)).hom h
          have h3 : (K.d m (m - 1)).hom (d m b) = 0 := boundary_cycle (K := K) m b
          have h4 : (K.d m (m - 1)).hom (d m (γ (m + 1) x)) = 0 := boundary_cycle (K := K) m _
          rw [map_add, h3, zero_add, h4] at h2
          exact h2
        obtain ⟨b', hb', hbw⟩ := stage_acyclic C m m w le_rfl hw hdw
        refine ⟨γ (m + 1) x - b - b', ?_, ?_, ?_⟩
        · change d m (γ (m + 1) x - b - b') = 0
          have hbw' : d m b' = w := hbw
          rw [map_sub, map_sub, hbw', ← h]
          abel
        · exact sub_mem (sub_mem (hγ (m + 1) x) (C.mono _ _ hb))
            (filt_le C (by omega) _ hb')
        · have h5 : γ (m + 1) x - b - b' - γ (m + 1) x = -(b + b') := by abel
          rw [h5]
          exact neg_mem (hBd_F (m + 1) _ (add_mem hb (C.mono _ _ hb')))
    obtain ⟨z, h1, h2, h3⟩ := key
    exact ⟨⟨z, mem_cycles.mpr h1⟩, h2, h3⟩
  have crit : ∀ (a : Zc) (z : Zk), z.1 ∈ C.F (n + 1) n → z.1 - γ n (coords a) ∈ Bd n →
      ((∃ y : K.X (n + 1), d n y = z.1) ↔
        ∃ c : S (n + 1) →₀ ℤ, δ n c = coords a) := by
    intro a z hzF hza
    constructor
    · rintro ⟨y, hy'⟩
      have hytop : y ∈ C.F (n + 2 + C.top) (n + 1) :=
        filt_le C (show C.top + 1 ≤ n + 2 + C.top by omega) (n + 1) (by rw [C.full]; trivial)
      obtain ⟨y', hy'F, hdy'⟩ := push_chain C n C.top y hytop (by
        change d n y ∈ C.F (n + 1) n
        rw [hy']
        exact hzF)
      have hdy'' : d n y' = z.1 := by
        change (K.d (n + 1) n).hom y' = z.1
        rw [hdy']
        exact hy'
      have hrel : (K.d (n + 1) n).hom y' ∈ C.F (n + 1) n := by
        change d n y' ∈ C.F (n + 1) n
        rw [hdy'']
        exact hzF
      obtain ⟨c, b, _, w, hw, _, heq⟩ := C.generate (n + 1) (n + 1) y' hy'F hrel
      have h1 : z.1 = d n (γ (n + 1) c) + d n w := by
        rw [← hdy'']
        have h := congrArg (d n) heq
        have h0 : d n ((K.d (n + 1 + 1) (n + 1)).hom b) = 0 := hdd n b
        rw [map_add, map_add, h0, add_zero] at h
        exact h
      have h2 : z.1 - γ n (δ n c) ∈ Bd n := by
        have h3 : z.1 - γ n (δ n c) = (d n (γ (n + 1) c) - γ n (δ n c)) + d n w := by
          rw [h1]
          abel
        rw [h3]
        exact add_mem (hcell n c) (hBd_d n w hw)
      have h4 : coords a - δ n c = 0 := by
        apply hind n
        have h5 := sub_mem h2 hza
        have h6 : z.1 - γ n (δ n c) - (z.1 - γ n (coords a)) = γ n (coords a - δ n c) := by
          rw [map_sub]
          abel
        rwa [h6] at h5
      exact ⟨c, (sub_eq_zero.mp h4).symm⟩
    · rintro ⟨c, hcδ⟩
      have h1 : z.1 - d n (γ (n + 1) c) ∈ Bd n := by
        have h2 : z.1 - d n (γ (n + 1) c) =
            (z.1 - γ n (coords a)) - (d n (γ (n + 1) c) - γ n (δ n c)) := by
          rw [hcδ]
          abel
        rw [h2]
        exact sub_mem hza (hcell n c)
      obtain ⟨b, hb, w, hw, h⟩ := hBd_split n _ h1
      have hw_eq : w = z.1 - d n (γ (n + 1) c) - d n b := by
        rw [← h]
        abel
      have hdw : (K.d n (n - 1)).hom w = 0 := by
        have hz0 : (K.d n (n - 1)).hom z.1 = 0 := mem_cycles.mp z.2
        have h3 : (K.d n (n - 1)).hom (d n (γ (n + 1) c)) = 0 := boundary_cycle (K := K) n _
        have h4 : (K.d n (n - 1)).hom (d n b) = 0 := boundary_cycle (K := K) n _
        rw [hw_eq, map_sub, map_sub, hz0, h3, h4, sub_zero, sub_zero]
      obtain ⟨v, _, hv⟩ := stage_acyclic C n n w le_rfl hw hdw
      refine ⟨γ (n + 1) c + b + v, ?_⟩
      have hv' : d n v = w := hv
      rw [map_add, map_add, hv', hw_eq]
      abel
  have crit' : ∀ (a : Zc) (z : Zk), z.1 ∈ C.F (n + 1) n → z.1 - γ n (coords a) ∈ Bd n →
      (z ∈ boundaries K n ↔ a ∈ boundaries L n) := by
    intro a z h1 h2
    have hB : a ∈ boundaries L n ↔ ∃ c : S (n + 1) →₀ ℤ, δ n c = coords a := by
      rw [mem_boundaries]
      constructor
      · rintro ⟨c0, hc0⟩
        refine ⟨c0, ?_⟩
        rw [← hLδ]
        exact hc0
      · rintro ⟨c, hcδ⟩
        refine ⟨(c : S (n + 1) →₀ ℤ), ?_⟩
        exact (hLδ n c).trans hcδ
    rw [hB, mem_boundaries]
    exact crit a z h1 h2
  choose lz hlzF hlzB using lift
  have coords_add : ∀ a b : Zc, coords (a + b) = coords a + coords b := fun a b => rfl
  have coords_zero : coords 0 = 0 := rfl
  have same : ∀ (a : Zc) (z z' : Zk), z.1 ∈ C.F (n + 1) n → z.1 - γ n (coords a) ∈ Bd n →
      z'.1 ∈ C.F (n + 1) n → z'.1 - γ n (coords a) ∈ Bd n →
      (z : Zk ⧸ boundaries K n) = z' := by
    intro a z z' h1 h2 h3 h4
    rw [QuotientAddGroup.eq_iff_sub_mem]
    refine (crit' 0 (z - z') ?_ ?_).mpr (zero_mem _)
    · exact sub_mem h1 h3
    · rw [coords_zero, map_zero, sub_zero]
      have h5 := sub_mem h2 h4
      have h6 : z.1 - γ n (coords a) - (z'.1 - γ n (coords a)) = (z - z').1 := by
        change _ = z.1 - z'.1
        abel
      rwa [h6] at h5
  let g : Zc →+ (Zk ⧸ boundaries K n) :=
    AddMonoidHom.mk' (fun a => (lz a : Zk ⧸ boundaries K n)) (fun a b => by
      rw [← QuotientAddGroup.mk_add]
      refine same (a + b) _ _ (hlzF _) (hlzB _) ?_ ?_
      · exact add_mem (hlzF a) (hlzF b)
      · have h := add_mem (hlzB a) (hlzB b)
        have h' : (lz a).1 - γ n (coords a) + ((lz b).1 - γ n (coords b)) =
            (lz a + lz b).1 - γ n (coords (a + b)) := by
          rw [coords_add, map_add]
          change _ = (lz a).1 + (lz b).1 - (γ n (coords a) + γ n (coords b))
          abel
        rwa [h'] at h)
  have hg_ker : g.ker = boundaries L n := by
    ext a
    rw [AddMonoidHom.mem_ker]
    change (lz a : Zk ⧸ boundaries K n) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff]
    exact crit' a (lz a) (hlzF a) (hlzB a)
  have hg_surj : Function.Surjective g := by
    intro y
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective y
    have hzc : (K.d n (n - 1)).hom z.1 = 0 := mem_cycles.mp z.2
    have hztop : z.1 ∈ C.F (n + 1 + C.top) n :=
      filt_le C (show C.top + 1 ≤ n + 1 + C.top by omega) n (by rw [C.full]; trivial)
    obtain ⟨z', hz'F, hdz', b, hb⟩ := push_cycle C n C.top z.1 hztop hzc
    have hrel : (K.d n (n - 1)).hom z' ∈ C.F n (n - 1) := by
      rw [hdz']
      exact zero_mem _
    obtain ⟨x, b1, hb1, w1, hw1, _, heq⟩ := C.generate n n z' hz'F hrel
    have hz'x : z' - γ n x ∈ Bd n := by
      have h : z' - γ n x = d n b1 + w1 := by
        rw [heq]
        change γ n x + d n b1 + w1 - γ n x = _
        abel
      rw [h]
      exact add_mem (hBd_d n b1 hb1) (hBd_F n w1 hw1)
    have hx : (L.d n (n - 1)).hom x = 0 := by
      cases n with
      | zero =>
        have h0 : L.d 0 (0 - 1) = 0 := L.shape _ _ (by simp)
        rw [h0]
        rfl
      | succ m =>
        have hgoal : δ m x = 0 := by
          apply hind m
          have h1 : d m z' = 0 := hdz'
          obtain ⟨b2, _, w2, hw2, h2⟩ := hBd_split (m + 1) _ hz'x
          have h3 := congrArg (d m) h2
          rw [map_add, hdd, zero_add, map_sub, h1, zero_sub] at h3
          have h4 : d m (γ (m + 1) x) ∈ Bd m := by
            have h5 : d m w2 ∈ Bd m := hBd_d m w2 hw2
            rw [h3] at h5
            exact neg_mem_iff.mp h5
          have h6 := sub_mem h4 (hcell m x)
          rwa [sub_sub_cancel] at h6
        change (L.d (m + 1) m).hom x = 0
        rw [hLδ]
        exact hgoal
    let a : Zc := ⟨x, mem_cycles.mpr hx⟩
    refine ⟨a, ?_⟩
    let z'' : Zk := ⟨z', mem_cycles.mpr hdz'⟩
    have h1 : (lz a : Zk ⧸ boundaries K n) = z'' :=
      same a _ _ (hlzF _) (hlzB _) hz'F hz'x
    change (lz a : Zk ⧸ boundaries K n) = z
    rw [h1, QuotientAddGroup.eq_iff_sub_mem]
    refine mem_boundaries.mpr ⟨-b, ?_⟩
    change d n (-b) = z' - z.1
    have hb' : z.1 - z' = d n b := hb
    rw [map_neg, ← hb', neg_sub]
  have eqv : (Zc ⧸ boundaries L n) ≃+ (Zk ⧸ boundaries K n) :=
    (QuotientAddGroup.quotientAddEquivOfEq hg_ker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective g hg_surj)
  obtain ⟨eL⟩ := homologyEquiv L n
  obtain ⟨eK⟩ := homologyEquiv K n
  exact ⟨eL.trans (eqv.trans eK.symm)⟩

end ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.CellAlgebra
