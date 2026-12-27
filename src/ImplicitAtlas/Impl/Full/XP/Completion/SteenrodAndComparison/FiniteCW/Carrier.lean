import Mathlib

/-!
# Acyclic carriers

Chain maps and chain homotopies out of a complex with a distinguished basis, constructed by
induction on the degree from "carriers": submodules of the target in which reduced cycles bound.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.FiniteCW

/-- An augmented chain complex of rational vector spaces. -/
structure Aug where
  /-- chains of degree `p` -/
  C : ℕ → Type
  [acg : ∀ p, AddCommGroup (C p)]
  [mod : ∀ p, Module ℚ (C p)]
  /-- the boundary -/
  d : ∀ p, C (p+1) →ₗ[ℚ] C p
  /-- the augmentation -/
  aug : C 0 →ₗ[ℚ] ℚ
  dd : ∀ p x, d p (d (p+1) x) = 0
  ad : ∀ x, aug (d 0 x) = 0

attribute [instance] Aug.acg Aug.mod

/-- A reduced cycle. -/
def Aug.Red (D : Aug) : ∀ p, D.C p → Prop
  | 0, x => D.aug x = 0
  | p+1, x => D.d p x = 0

/-- A cycle (no condition in degree zero). -/
def Aug.Cyc (D : Aug) : ∀ p, D.C p → Prop
  | 0, _ => True
  | p+1, x => D.d p x = 0

theorem Aug.red_d (D : Aug) (p : ℕ) (x : D.C (p+1)) : D.Red p (D.d p x) := by
  cases p with
  | zero => exact D.ad x
  | succ p => exact D.dd p x

/-- The chains of a complex with basis `G`, with boundary given on generators by `β`. -/
structure Based where
  /-- the generators -/
  G : ℕ → Type
  /-- the boundary of a generator -/
  β : ∀ p, G (p+1) → (G p →₀ ℚ)
  ββ : ∀ p g, Finsupp.linearCombination ℚ (β p) (β (p+1) g) = 0
  βε : ∀ g, Finsupp.linearCombination ℚ (fun _ => (1 : ℚ)) (β 0 g) = 0

/-- The boundary of a based complex. -/
abbrev Based.bd (S : Based) (p : ℕ) : (S.G (p+1) →₀ ℚ) →ₗ[ℚ] (S.G p →₀ ℚ) :=
  Finsupp.linearCombination ℚ (S.β p)

/-- The augmented complex of a based complex. -/
def Based.toAug (S : Based) : Aug where
  C p := S.G p →₀ ℚ
  d p := Finsupp.linearCombination ℚ (S.β p)
  aug := Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))
  dd p x := by
    have h : (Finsupp.linearCombination ℚ (S.β p)).comp
        (Finsupp.linearCombination ℚ (S.β (p+1))) = 0 := by
      refine Finsupp.lhom_ext fun g a => ?_
      simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul,
        S.ββ p g, smul_zero, LinearMap.zero_apply]
    exact LinearMap.congr_fun h x
  ad x := by
    have h : (Finsupp.linearCombination ℚ (fun _ : S.G 0 => (1 : ℚ))).comp
        (Finsupp.linearCombination ℚ (S.β 0)) = 0 := by
      refine Finsupp.lhom_ext fun g a => ?_
      rw [LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul, S.βε g, smul_zero]
      rfl
    exact LinearMap.congr_fun h x

theorem lc_mem {α M : Type} [AddCommGroup M] [Module ℚ M] (f : (α →₀ ℚ) →ₗ[ℚ] M)
    (s : α →₀ ℚ) (W : Submodule ℚ M) (h : ∀ a ∈ s.support, f (Finsupp.single a 1) ∈ W) :
    f s ∈ W := by
  have e : f s = ∑ a ∈ s.support, s a • f (Finsupp.single a 1) := by
    conv_lhs => rw [← Finsupp.sum_single s]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [e]
  exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (h a ha)

/-- Chain map equations of a family of linear maps out of a based complex, up to degree `N`. -/
structure IsChain (S : Based) (D : Aug) (N : ℕ) (f : ∀ p, (S.G p →₀ ℚ) →ₗ[ℚ] D.C p) : Prop where
  comm : ∀ p < N, ∀ x, D.d p (f (p+1) x) = f p (S.bd p x)
  aug : ∀ x, D.aug (f 0 x) = S.toAug.aug x

/-- Extension lemma: a chain map carried by `B` exists if every reduced cycle carried by the
faces of a generator bounds in the carrier of the generator. -/
theorem exists_chain (S : Based) (D : Aug) (N : ℕ) (B : ∀ p, S.G p → Submodule ℚ (D.C p))
    (h0 : ∀ g, ∃ x ∈ B 0 g, D.aug x = 1)
    (h1 : ∀ p < N, ∀ g : S.G (p+1), ∀ z ∈ ⨆ h ∈ (S.β p g).support, B p h, D.Red p z →
      ∃ w ∈ B (p+1) g, D.d p w = z) :
    ∃ f : ∀ p, (S.G p →₀ ℚ) →ₗ[ℚ] D.C p, IsChain S D N f ∧
      ∀ p ≤ N, ∀ g, f p (Finsupp.single g 1) ∈ B p g := by
  classical
  let f : ∀ p, (S.G p →₀ ℚ) →ₗ[ℚ] D.C p := fun p => Nat.rec
    (motive := fun p => (S.G p →₀ ℚ) →ₗ[ℚ] D.C p)
    (Finsupp.linearCombination ℚ fun g => (h0 g).choose)
    (fun p fp => Finsupp.linearCombination ℚ fun g =>
      if h : ∃ w ∈ B (p+1) g, D.d p w = fp (S.β p g) then h.choose else 0) p
  have f0 : ∀ g, f 0 (Finsupp.single g 1) = (h0 g).choose := fun g => by
    change Finsupp.linearCombination ℚ (fun g => (h0 g).choose) (Finsupp.single g 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
  have fs : ∀ p g, f (p+1) (Finsupp.single g 1) =
      if h : ∃ w ∈ B (p+1) g, D.d p w = f p (S.β p g) then h.choose else 0 := fun p g => by
    change Finsupp.linearCombination ℚ (fun g =>
      if h : ∃ w ∈ B (p+1) g, D.d p w = f p (S.β p g) then h.choose else 0)
      (Finsupp.single g 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
  have haug : ∀ x, D.aug (f 0 x) = S.toAug.aug x := by
    have h : D.aug.comp (f 0) = S.toAug.aug := by
      refine Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_
      change D.aug (f 0 (Finsupp.single g 1)) =
        Finsupp.linearCombination ℚ (fun _ => (1 : ℚ)) (Finsupp.single g 1)
      rw [f0, (h0 g).choose_spec.2, Finsupp.linearCombination_single, one_smul]
    exact LinearMap.congr_fun h
  have hbd1 : ∀ (p : ℕ) (g : S.G (p+1)), S.bd p (Finsupp.single g 1) = S.β p g := by
    intro p g
    change Finsupp.linearCombination ℚ (S.β p) (Finsupp.single g 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
  have key : ∀ p ≤ N, (∀ g, f p (Finsupp.single g 1) ∈ B p g) ∧
      (∀ j, p = j+1 → ∀ x : S.G (j+1) →₀ ℚ, D.d j (f (j+1) x) = f j (S.bd j x)) := by
    intro p
    induction p with
    | zero =>
      intro _
      refine ⟨fun g => ?_, fun j hj => by omega⟩
      rw [f0]
      exact (h0 g).choose_spec.1
    | succ p ih =>
      intro hp
      obtain ⟨hB, hc⟩ := ih (by omega)
      have ex : ∀ g : S.G (p+1), ∃ w ∈ B (p+1) g, D.d p w = f p (S.β p g) := by
        intro g
        refine h1 p (by omega) g _ ?_ ?_
        · refine lc_mem (f p) _ _ fun h hh => ?_
          exact Submodule.mem_iSup_of_mem h (Submodule.mem_iSup_of_mem hh (hB h))
        · cases p with
          | zero =>
            change D.aug (f 0 (S.β 0 g)) = 0
            rw [haug]
            exact S.βε g
          | succ p =>
            change D.d p (f (p+1) (S.β (p+1) g)) = 0
            rw [hc p rfl]
            have e : S.bd p (S.β (p+1) g) = 0 := S.ββ p g
            rw [e, map_zero]
      have hval : ∀ g : S.G (p+1), f (p+1) (Finsupp.single g 1) ∈ B (p+1) g ∧
          D.d p (f (p+1) (Finsupp.single g 1)) = f p (S.β p g) := by
        intro g
        rw [fs, dif_pos (ex g)]
        exact (ex g).choose_spec
      refine ⟨fun g => (hval g).1, fun j hj x => ?_⟩
      obtain rfl : p = j := by omega
      have h : (D.d p).comp (f (p+1)) = (f p).comp (S.bd p) := by
        refine Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_
        change D.d p (f (p+1) (Finsupp.single g 1)) = f p (S.bd p (Finsupp.single g 1))
        rw [(hval g).2, hbd1]
      exact LinearMap.congr_fun h x
  exact ⟨f, ⟨fun p hp x => (key (p+1) hp).2 p rfl x, haug⟩, fun p hp g => (key p hp).1 g⟩

/-- Homotopy lemma: two augmentation preserving chain maps with a common acyclic carrier are
chain homotopic. -/
theorem exists_homotopy (S : Based) (D : Aug) (N : ℕ)
    (f f' : ∀ p, (S.G p →₀ ℚ) →ₗ[ℚ] D.C p)
    (hf : IsChain S D (N+1) f) (hf' : IsChain S D (N+1) f')
    (E : ∀ p, S.G p → Submodule ℚ (D.C p)) (E' : ∀ p, S.G p → Submodule ℚ (D.C (p+1)))
    (hfE : ∀ p ≤ N, ∀ g, f p (Finsupp.single g 1) - f' p (Finsupp.single g 1) ∈ E p g)
    (hEE : ∀ p < N, ∀ g : S.G (p+1), ∀ h ∈ (S.β p g).support, E' p h ≤ E (p+1) g)
    (hfill : ∀ p ≤ N, ∀ g, ∀ z ∈ E p g, D.Red p z → ∃ w ∈ E' p g, D.d p w = z) :
    ∀ k ≤ N, ∀ x : S.G k →₀ ℚ, S.toAug.Cyc k x →
      ∃ w : D.C (k+1), D.d k w = f k x - f' k x := by
  classical
  let K : ∀ p, (S.G p →₀ ℚ) →ₗ[ℚ] D.C (p+1) := fun p => Nat.rec
    (motive := fun p => (S.G p →₀ ℚ) →ₗ[ℚ] D.C (p+1))
    (Finsupp.linearCombination ℚ fun g =>
      if h : ∃ w ∈ E' 0 g, D.d 0 w = f 0 (Finsupp.single g 1) - f' 0 (Finsupp.single g 1)
      then h.choose else 0)
    (fun p Kp => Finsupp.linearCombination ℚ fun g =>
      if h : ∃ w ∈ E' (p+1) g, D.d (p+1) w =
        f (p+1) (Finsupp.single g 1) - f' (p+1) (Finsupp.single g 1) - Kp (S.β p g)
      then h.choose else 0) p
  have hbd1 : ∀ (p : ℕ) (g : S.G (p+1)), S.bd p (Finsupp.single g 1) = S.β p g := by
    intro p g
    change Finsupp.linearCombination ℚ (S.β p) (Finsupp.single g 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
  have K0 : ∀ g, K 0 (Finsupp.single g 1) =
      if h : ∃ w ∈ E' 0 g, D.d 0 w = f 0 (Finsupp.single g 1) - f' 0 (Finsupp.single g 1)
      then h.choose else 0 := fun g => by
    change Finsupp.linearCombination ℚ (fun g =>
      if h : ∃ w ∈ E' 0 g, D.d 0 w = f 0 (Finsupp.single g 1) - f' 0 (Finsupp.single g 1)
      then h.choose else 0) (Finsupp.single g 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
  have Ks : ∀ p g, K (p+1) (Finsupp.single g 1) =
      if h : ∃ w ∈ E' (p+1) g, D.d (p+1) w =
        f (p+1) (Finsupp.single g 1) - f' (p+1) (Finsupp.single g 1) - K p (S.β p g)
      then h.choose else 0 := fun p g => by
    change Finsupp.linearCombination ℚ (fun g =>
      if h : ∃ w ∈ E' (p+1) g, D.d (p+1) w =
        f (p+1) (Finsupp.single g 1) - f' (p+1) (Finsupp.single g 1) - K p (S.β p g)
      then h.choose else 0) (Finsupp.single g 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
  have key : ∀ p ≤ N, (∀ g, K p (Finsupp.single g 1) ∈ E' p g) ∧
      (p = 0 → ∀ x : S.G 0 →₀ ℚ, D.d 0 (K 0 x) = f 0 x - f' 0 x) ∧
      (∀ j, p = j+1 → ∀ x : S.G (j+1) →₀ ℚ,
        D.d (j+1) (K (j+1) x) = f (j+1) x - f' (j+1) x - K j (S.bd j x)) := by
    intro p
    induction p with
    | zero =>
      intro _
      have ex : ∀ g : S.G 0, ∃ w ∈ E' 0 g,
          D.d 0 w = f 0 (Finsupp.single g 1) - f' 0 (Finsupp.single g 1) := by
        intro g
        refine hfill 0 (Nat.zero_le _) g _ (hfE 0 (Nat.zero_le _) g) ?_
        change D.aug (_ - _) = 0
        rw [map_sub, hf.aug, hf'.aug, sub_self]
      have hval : ∀ g : S.G 0, K 0 (Finsupp.single g 1) ∈ E' 0 g ∧
          D.d 0 (K 0 (Finsupp.single g 1)) =
            f 0 (Finsupp.single g 1) - f' 0 (Finsupp.single g 1) := by
        intro g
        rw [K0, dif_pos (ex g)]
        exact (ex g).choose_spec
      refine ⟨fun g => (hval g).1, fun _ x => ?_, fun j hj => by omega⟩
      have h : (D.d 0).comp (K 0) = f 0 - f' 0 := by
        refine Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_
        exact (hval g).2
      exact LinearMap.congr_fun h x
    | succ p ih =>
      intro hp
      obtain ⟨hE, h0', hs⟩ := ih (by omega)
      have ex : ∀ g : S.G (p+1), ∃ w ∈ E' (p+1) g, D.d (p+1) w =
          f (p+1) (Finsupp.single g 1) - f' (p+1) (Finsupp.single g 1) - K p (S.β p g) := by
        intro g
        refine hfill (p+1) hp g _ ?_ ?_
        · refine Submodule.sub_mem _ (hfE (p+1) hp g) ?_
          exact lc_mem (K p) _ _ fun h hh => hEE p (by omega) g h hh (hE h)
        · change D.d p (_ - _ - _) = 0
          have hdd : D.d p (K p (S.β p g)) = f p (S.β p g) - f' p (S.β p g) := by
            cases p with
            | zero => exact h0' rfl _
            | succ q =>
              rw [hs q rfl]
              have e : S.bd q (S.β (q+1) g) = 0 := S.ββ q g
              rw [e, map_zero, sub_zero]
          rw [map_sub, map_sub, hf.comm p (by omega), hf'.comm p (by omega), hbd1, hdd, sub_self]
      have hval : ∀ g : S.G (p+1), K (p+1) (Finsupp.single g 1) ∈ E' (p+1) g ∧
          D.d (p+1) (K (p+1) (Finsupp.single g 1)) =
            f (p+1) (Finsupp.single g 1) - f' (p+1) (Finsupp.single g 1) - K p (S.β p g) := by
        intro g
        rw [Ks, dif_pos (ex g)]
        exact (ex g).choose_spec
      refine ⟨fun g => (hval g).1, fun h => by omega, fun j hj x => ?_⟩
      obtain rfl : p = j := by omega
      have h : (D.d (p+1)).comp (K (p+1)) = f (p+1) - f' (p+1) - (K p).comp (S.bd p) := by
        refine Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_
        change D.d (p+1) (K (p+1) (Finsupp.single g 1)) =
          f (p+1) (Finsupp.single g 1) - f' (p+1) (Finsupp.single g 1) -
            K p (S.bd p (Finsupp.single g 1))
        rw [(hval g).2, hbd1]
      exact LinearMap.congr_fun h x
  intro k hk x hx
  obtain ⟨-, h0', hs⟩ := key k hk
  refine ⟨K k x, ?_⟩
  cases k with
  | zero => exact h0' rfl x
  | succ k =>
    rw [hs k rfl]
    have e : S.bd k x = 0 := hx
    rw [e, map_zero, sub_zero]

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.FiniteCW
end
