import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.Tools

/-! Finite clopen decompositions of a space and suspension of a pair by half lines. -/

noncomputable section
set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.VA.PartialPurity

namespace ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R]

/-! ## Simplices and clopen sets -/

theorem range_subset_clopen {Y : Type} [TopologicalSpace Y] {n : ℕ} (σ : C(Pt n, Y)) (s : Set Y)
    (hs : IsClopen s) (h : σ (vertexPt 0) ∈ s) : range σ ⊆ s := by
  have hI : PreconnectedSpace unitInterval := Subtype.preconnectedSpace isPreconnected_Icc
  rintro _ ⟨v, rfl⟩
  have hmem : ∀ t : unitInterval, ∑ i : Fin (n + 1),
      (Real.toNNReal (1 - t.val) * (vertexPt (0 : Fin (n + 1))).val i +
        Real.toNNReal t.val * v.val i) = 1 := by
    intro t
    have hu : ∑ i : Fin (n + 1), (vertexPt (0 : Fin (n + 1))).val i = 1 :=
      (vertexPt (0 : Fin (n + 1))).property
    have hv : ∑ i : Fin (n + 1), v.val i = 1 := v.property
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu, hv, mul_one, mul_one,
      ← Real.toNNReal_add (sub_nonneg.2 t.2.2) t.2.1, sub_add_cancel, Real.toNNReal_one]
  let γ : unitInterval → Pt n := fun t => ⟨_, hmem t⟩
  have hγ : Continuous γ := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact ((continuous_real_toNNReal.comp (continuous_const.sub continuous_subtype_val)).mul
      continuous_const).add ((continuous_real_toNNReal.comp continuous_subtype_val).mul
        continuous_const)
  have h0 : γ 0 = vertexPt (0 : Fin (n + 1)) := by
    refine Subtype.ext (funext fun i => ?_)
    simp [γ]
  have h1 : γ 1 = v := by
    refine Subtype.ext (funext fun i => ?_)
    simp [γ]
  have hc : IsClopen ((fun t => σ (γ t)) ⁻¹' s) := hs.preimage (σ.continuous.comp hγ)
  have hu := hc.eq_univ ⟨0, by show σ (γ 0) ∈ s; rw [h0]; exact h⟩
  have h2 : (1 : unitInterval) ∈ (fun t => σ (γ t)) ⁻¹' s := by rw [hu]; trivial
  change σ (γ 1) ∈ s at h2
  rwa [h1] at h2

/-! ## Decompositions into clopen pieces -/

/-- A finite decomposition of `Y` into closed pieces, each a copy of `N t`. -/
structure Pieces (Y T : Type) [TopologicalSpace Y] (N : T → Type)
    [∀ t, TopologicalSpace (N t)] where
  j : ∀ t, C(N t, Y)
  q : ∀ t, C(range (j t), N t)
  jq : ∀ t (y : range (j t)), j t (q t y) = y.val
  qj : ∀ t x, q t ⟨j t x, mem_range_self x⟩ = x
  closed : ∀ t, IsClosed (range (j t))
  disj : ∀ s t y, y ∈ range (j s) → y ∈ range (j t) → s = t
  cover : ∀ y, ∃ t, y ∈ range (j t)

namespace Pieces

variable {Y T : Type} [TopologicalSpace Y] {N : T → Type} [∀ t, TopologicalSpace (N t)]
  [Fintype T] (P : Pieces Y T N)

theorem isClopen (t : T) : IsClopen (range (P.j t)) := by
  refine ⟨P.closed t, ?_⟩
  have e : (range (P.j t))ᶜ = ⋃ s ∈ ({t}ᶜ : Set T), range (P.j s) := by
    ext y
    simp only [mem_compl_iff, mem_iUnion, mem_singleton_iff, exists_prop]
    constructor
    · intro h
      obtain ⟨s, hs⟩ := P.cover y
      exact ⟨s, fun e => h (e ▸ hs), hs⟩
    · rintro ⟨s, hs, h⟩ ht
      exact hs (P.disj s t y h ht)
  rw [← isClosed_compl_iff, e]
  exact (Set.toFinite _).isClosed_biUnion fun s _ => P.closed s

theorem exists_range {n : ℕ} (σ : C(Pt n, Y)) : ∃ t, range σ ⊆ range (P.j t) := by
  obtain ⟨t, ht⟩ := P.cover (σ (vertexPt 0))
  exact ⟨t, range_subset_clopen σ _ (P.isClopen t) ht⟩

theorem eq_of_range {n : ℕ} (σ : C(Pt n, Y)) {s t : T} (hs : range σ ⊆ range (P.j s))
    (ht : range σ ⊆ range (P.j t)) : s = t :=
  P.disj s t _ (hs (mem_range_self (vertexPt 0))) (ht (mem_range_self (vertexPt 0)))

/-- The lift of a simplex lying in the `t`-th piece. -/
def lift1 (t : T) {n : ℕ} (σ : C(Pt n, Y)) (h : range σ ⊆ range (P.j t)) : C(Pt n, N t) :=
  (P.q t).comp ⟨fun x => ⟨σ x, h (mem_range_self x)⟩, σ.continuous.subtype_mk _⟩

theorem j_lift (t : T) {n : ℕ} (σ : C(Pt n, Y)) (h : range σ ⊆ range (P.j t)) :
    (P.j t).comp (P.lift1 t σ h) = σ :=
  ContinuousMap.ext fun _ => P.jq t _

open Classical in
/-- The part of a chain lying in the `t`-th piece. -/
def chain (t : T) (n : ℕ) : singularChain R Y n →ₗ[R] singularChain R (N t) n :=
  (Finsupp.linearCombination R (fun σ : C(Pt n, Y) =>
    if h : range σ ⊆ range (P.j t) then
      (single R (P.lift1 t σ h) 1 : singularChain R (N t) n) else 0) :
    (C(Pt n, Y) →₀ R) →ₗ[R] singularChain R (N t) n)

open Classical in
theorem chain_single (t : T) (n : ℕ) (σ : C(Pt n, Y)) (a : R) :
    P.chain t n (single R σ a) = a • (if h : range σ ⊆ range (P.j t) then
      (single R (P.lift1 t σ h) 1 : singularChain R (N t) n) else 0) := by
  show Finsupp.linearCombination R _ (Finsupp.single σ a) = _
  rw [Finsupp.linearCombination_single]

theorem chain_same (t : T) (n : ℕ) (σ : C(Pt n, Y)) (h : range σ ⊆ range (P.j t)) (a : R) :
    P.chain t n (single R σ a) = single R (P.lift1 t σ h) a := by
  rw [chain_single, dif_pos h, ← single_eq_smul]

theorem chain_diff {s t : T} (hst : s ≠ t) (n : ℕ) (σ : C(Pt n, Y))
    (h : range σ ⊆ range (P.j s)) (a : R) : P.chain (R := R) t n (single R σ a) = 0 := by
  rw [chain_single, dif_neg (fun h' => hst (P.eq_of_range σ h h')), smul_zero]

theorem chain_push_same (t : T) (n : ℕ) (c : singularChain R (N t) n) :
    P.chain t n (push R n (P.j t) c) = c := by
  refine chain_induction R n (P := fun c => P.chain t n (push R n (P.j t) c) = c)
    (by simp only [map_zero]) (fun x y hx hy => by simp only [map_add, hx, hy])
    (fun σ a => ?_) c
  have h : range ((P.j t).comp σ) ⊆ range (P.j t) := by
    rintro _ ⟨x, rfl⟩
    exact mem_range_self _
  show P.chain t n (push R n (P.j t) (single R σ a)) = single R σ a
  rw [push_single, P.chain_same t n _ h]
  congr 1
  exact ContinuousMap.ext fun x => P.qj t (σ x)

theorem chain_push_diff {s t : T} (hst : s ≠ t) (n : ℕ) (c : singularChain R (N s) n) :
    P.chain (R := R) t n (push R n (P.j s) c) = 0 := by
  refine chain_induction R n (P := fun c => P.chain t n (push R n (P.j s) c) = 0)
    (by simp only [map_zero]) (fun x y hx hy => by simp only [map_add, hx, hy, add_zero])
    (fun σ a => ?_) c
  show P.chain t n (push R n (P.j s) (single R σ a)) = 0
  rw [push_single]
  refine P.chain_diff hst n _ ?_ a
  rintro _ ⟨x, rfl⟩
  exact mem_range_self _

theorem chain_bd (t : T) (n : ℕ) (z : singularChain R Y (n+1)) :
    bd R n (P.chain t (n+1) z) = P.chain t n (bd R n z) := by
  refine chain_induction R (n+1) (P := fun z => bd R n (P.chain t (n+1) z) = P.chain t n (bd R n z))
    (by simp only [map_zero]) (fun x y hx hy => by simp only [map_add, hx, hy])
    (fun σ a => ?_) z
  obtain ⟨s, hs⟩ := P.exists_range σ
  have e : (single R σ a : singularChain R Y (n+1)) =
      push R (n+1) (P.j s) (single R (P.lift1 s σ hs) a) := by
    rw [push_single, P.j_lift]
  show bd R n (P.chain t (n+1) (single R σ a)) = P.chain t n (bd R n (single R σ a))
  rw [e, push_bd]
  by_cases hst : s = t
  · subst hst
    rw [chain_push_same, chain_push_same]
  · rw [P.chain_push_diff hst, P.chain_push_diff hst, map_zero]

theorem chain_supp (t : T) (n : ℕ) (A : Set Y) {z : singularChain R Y n} (hz : z ∈ supp R A n) :
    P.chain t n z ∈ supp R (P.j t ⁻¹' A) n := by
  have h : supp R A n ≤ (supp R (P.j t ⁻¹' A) n).comap (P.chain t n) := by
    refine supp_le_of_single R _ fun σ hσ => ?_
    rw [Submodule.mem_comap]
    by_cases hr : range σ ⊆ range (P.j t)
    · rw [P.chain_same t n σ hr]
      refine single_mem_supp R ?_ 1
      rintro _ ⟨x, rfl⟩
      show P.j t (P.lift1 t σ hr x) ∈ A
      rw [show P.j t (P.lift1 t σ hr x) = σ x from P.jq t _]
      exact hσ (mem_range_self x)
    · rw [chain_single, dif_neg hr, smul_zero]
      exact zero_mem _
  exact h hz

theorem sum_chain (n : ℕ) (z : singularChain R Y n) :
    ∑ t, push R n (P.j t) (P.chain t n z) = z := by
  refine chain_induction R n (P := fun z => ∑ t, push R n (P.j t) (P.chain t n z) = z)
    (by simp only [map_zero, Finset.sum_const_zero])
    (fun x y hx hy => by simp only [map_add, Finset.sum_add_distrib, hx, hy])
    (fun σ a => ?_) z
  obtain ⟨s, hs⟩ := P.exists_range σ
  show ∑ t, push R n (P.j t) (P.chain t n (single R σ a)) = single R σ a
  rw [Finset.sum_eq_single s]
  · rw [P.chain_same s n σ hs, push_single, P.j_lift]
  · intro t _ ht
    rw [P.chain_diff (Ne.symm ht) n σ hs, map_zero]
  · intro h
    exact absurd (Finset.mem_univ s) h

theorem cyc_chain (t : T) (n : ℕ) (A : Set Y) {z : singularChain R Y n} (hz : Cyc R A n z) :
    Cyc R (P.j t ⁻¹' A) n (P.chain t n z) := by
  cases n with
  | zero => exact cyc_zero _ _
  | succ n =>
    rw [cyc_succ] at hz ⊢
    rw [chain_bd]
    exact P.chain_supp t n A hz

/-- A map preserving the pieces acts by `c` if it does so on every piece. -/
theorem acts (A : Set Y) (f : C(Y, Y)) (hf : MapsTo f A A) (ft : ∀ t, C(N t, N t))
    (hft : ∀ t, MapsTo (ft t) (P.j t ⁻¹' A) (P.j t ⁻¹' A))
    (hc : ∀ t x, P.j t (ft t x) = f (P.j t x)) (n : ℕ) (c : R)
    (h : ∀ t, Acts R (P.j t ⁻¹' A) (ft t) (hft t) n c) : Acts R A f hf n c := by
  rw [acts_iff]
  intro z hz
  have hw := fun t => (acts_iff _ _ (hft t) n c).1 (h t) _ (P.cyc_chain t n A hz)
  choose w hw using hw
  refine ⟨∑ t, push R (n+1) (P.j t) (w t), ?_⟩
  have e : push R n f z - c • z - bd R n (∑ t, push R (n+1) (P.j t) (w t)) =
      ∑ t, push R n (P.j t) (push R n (ft t) (P.chain t n z) - c • P.chain t n z -
        bd R n (w t)) := by
    have e1 : push R n f z = ∑ t, push R n (P.j t) (push R n (ft t) (P.chain t n z)) := by
      conv_lhs => rw [← P.sum_chain n z]
      rw [map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← push_comp, ← push_comp]
      congr 2
      exact ContinuousMap.ext fun x => (hc t x).symm
    have e2 : c • z = ∑ t, push R n (P.j t) (c • P.chain t n z) := by
      conv_lhs => rw [← P.sum_chain n z]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun t _ => (map_smul _ _ _).symm
    rw [e1, e2, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_sub, map_sub, push_bd]
  rw [e]
  refine Submodule.sum_mem _ fun t _ => ?_
  exact push_supp (P.j t) (mapsTo_preimage _ _) (hw t)

end Pieces

/-! ## Suspension by a half line -/

theorem Hm_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X) (B : Set Y)
    (n : ℕ) (H : C(X × unitInterval, Y)) (f g : C(X, Y)) (h0 : ∀ z, f z = H (z, 0))
    (h1 : ∀ z, g z = H (z, 1)) (hH : ∀ z ∈ A, ∀ t, H (z, t) ∈ B) (hf : MapsTo f A B)
    (hg : MapsTo g A B) (x : (singularPair R A).homology n) :
    Hm R A B f hf n x = Hm R A B g hg n x := by
  unfold Hm
  rw [ImplicitAtlas.Impl.Full.XP.Completion.PairStalks.pairMap_homotopy R A B n H f g h0 h1 hH
    hf hg]

section Susp

variable {W : Type} [TopologicalSpace W]

/-- The complement of `{0} × Z`. -/
abbrev slot (V : Type) [Zero V] (Z : Set W) : Set (V × W) := (({0} : Set V) ×ˢ Z)ᶜ

theorem mem_slot {V : Type} [Zero V] {Z : Set W} {p : V × W} :
    p ∈ slot V Z ↔ (p.1 = 0 → p.2 ∉ Z) := by
  show p ∉ ({0} : Set V) ×ˢ Z ↔ _
  rw [mem_prod, mem_singleton_iff, not_and]

/-- The product of the identity of `V` with a self map of `W`. -/
abbrev idProd (V : Type) [TopologicalSpace V] (f : C(W, W)) : C(V × W, V × W) :=
  (ContinuousMap.id V).prodMap f

theorem mapsTo_idProd {V : Type} [TopologicalSpace V] [Zero V] {Z : Set W} {f : C(W, W)}
    (hf : MapsTo f Zᶜ Zᶜ) : MapsTo (idProd V f) (slot V Z) (slot V Z) := by
  intro p hp
  rw [mem_slot] at hp ⊢
  exact fun h => hf (hp h)

/-- The pair of the line times `W` relative to an open half is acyclic. -/
theorem up_zero (Z : Set W) (n : ℕ)
    (x : (singularPair R {p : ℝ × W | 0 < p.1 ∨ p.2 ∉ Z}).homology n) : x = 0 := by
  obtain ⟨U, hU⟩ : ∃ U : Set (ℝ × W), U = {p : ℝ × W | 0 < p.1 ∨ p.2 ∉ Z} := ⟨_, rfl⟩
  revert x
  rw [← hU]
  intro x
  have hm : ∀ p : ℝ × W, p ∈ U ↔ (0 < p.1 ∨ p.2 ∉ Z) := fun p => by rw [hU]; rfl
  let g : C(ℝ × W, ℝ × W) := ⟨fun p => (1, p.2), continuous_const.prod_mk continuous_snd⟩
  have hg : MapsTo g U U := fun _ _ => (hm _).2 (Or.inl one_pos)
  have hg' : MapsTo g univ U := fun _ _ => (hm _).2 (Or.inl one_pos)
  have hi : MapsTo (ContinuousMap.id (ℝ × W)) U univ := fun _ _ => mem_univ _
  let H : C((ℝ × W) × unitInterval, ℝ × W) :=
    ⟨fun q => ((1 - (q.2 : ℝ)) * q.1.1 + (q.2 : ℝ), q.1.2), by
      refine Continuous.prod_mk ?_ (continuous_snd.comp continuous_fst)
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
        (continuous_fst.comp continuous_fst)).add (continuous_subtype_val.comp continuous_snd)⟩
  have h1 : Hm R U U (ContinuousMap.id _) (mapsTo_id U) n x = Hm R U U g hg n x := by
    refine Hm_homotopy U U n H _ _ (fun p => ?_) (fun p => ?_) (fun p hp t => ?_) _ _ x
    · show p = ((1 - (0 : ℝ)) * p.1 + (0 : ℝ), p.2)
      simp
    · show ((1 : ℝ), p.2) = ((1 - (1 : ℝ)) * p.1 + (1 : ℝ), p.2)
      simp
    · rw [hm]
      rcases (hm p).1 hp with hp | hp
      · exact Or.inl (den_pos hp t.2.1 t.2.2)
      · exact Or.inr hp
  rw [Hm_self U (ContinuousMap.id _) (mapsTo_id U) (fun _ => rfl) n x] at h1
  have h2 : Hm R U U g hg n x =
      Hm R univ U g hg' n (Hm R U univ (ContinuousMap.id _) hi n x) := by
    rw [Hm_comp]
    exact Hm_congr _ _ _ _ _ _ (fun _ => rfl) n x
  rw [h1, h2, hom_zero_of_univ (univ : Set (ℝ × W)) (fun _ => mem_univ _) n
    (Hm R U univ (ContinuousMap.id _) hi n x), map_zero]

/-- Suspension of an action by one line. -/
theorem acts_susp (Z : Set W) (hZ : IsClosed Z) (f : C(W, W)) (hf : MapsTo f Zᶜ Zᶜ) (n : ℕ)
    (c : R) (h : Acts R Zᶜ f hf n c) :
    Acts R (slot ℝ Z) (idProd ℝ f) (mapsTo_idProd hf) (n+1) c := by
  set A : Set (ℝ × W) := {p : ℝ × W | 0 < p.1 ∨ p.2 ∉ Z} with hA
  set A' : Set (ℝ × W) := slot ℝ Z with hA'
  have hAA : A ⊆ A' := by
    rintro p (hp | hp)
    · exact mem_slot.2 fun h => absurd h hp.ne'
    · exact mem_slot.2 fun _ => hp
  set V : Set (ℝ × W) := {p : ℝ × W | p.1 < 0 ∨ p.2 ∉ Z} with hV
  have hVA : V ⊆ A' := by
    rintro p (hp | hp)
    · exact mem_slot.2 fun h => absurd h hp.ne
    · exact mem_slot.2 fun _ => hp
  let F : C(A', A') := ⟨fun p => ⟨(p.val.1, f p.val.2), mapsTo_idProd (V := ℝ) hf p.property⟩,
    ((continuous_fst.comp continuous_subtype_val).prod_mk
      (f.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩
  have hF : MapsTo F (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' A) := by
    rintro p (hp | hp)
    · exact Or.inl hp
    · exact Or.inr (hf hp)
  -- the action on the excised pair
  let VA : Set A' := Subtype.val ⁻¹' V
  let Zc : Set A' := {p | p.val.1 ≤ 0 ∧ p.val.2 ∈ Z}
  have hZc : IsClosed Zc := by
    refine IsClosed.inter ?_ ?_
    · exact isClosed_le (continuous_fst.comp continuous_subtype_val) continuous_const
    · exact hZ.preimage (continuous_snd.comp continuous_subtype_val)
  have hVo : IsOpen VA := by
    refine IsOpen.preimage continuous_subtype_val ?_
    exact IsOpen.union (isOpen_lt continuous_fst continuous_const)
      (hZ.isOpen_compl.preimage continuous_snd)
  have hZcV : Zc ⊆ VA := by
    intro p hp
    have h0 : p.val.1 ≠ 0 := fun h => mem_slot.1 p.property h hp.2
    exact Or.inl (lt_of_le_of_ne hp.1 h0)
  have hZcA : Zcᶜ = (Subtype.val ⁻¹' A : Set A') := by
    ext p
    have hp := mem_slot.1 p.property
    constructor
    · intro hn
      by_cases hz : p.val.2 ∈ Z
      · left
        by_contra hc
        exact hn ⟨not_lt.1 hc, hz⟩
      · exact Or.inr hz
    · rintro (h1 | h1) ⟨h2, h3⟩
      · exact absurd h1 (not_lt.2 h2)
      · exact h1 h3
  have hexc : MapsTo (incl VA) (Subtype.val ⁻¹' Zcᶜ : Set VA) Zcᶜ := fun _ h => h
  have hFVm : ∀ p : VA, F p.val ∈ VA := fun p => by
    rcases p.property with hp | hp
    · exact Or.inl hp
    · exact Or.inr (hf hp)
  let FV : C(VA, VA) := ⟨fun p => ⟨F p.val, hFVm p⟩,
    (F.continuous.comp continuous_subtype_val).subtype_mk hFVm⟩
  have hFV : MapsTo FV (Subtype.val ⁻¹' Zcᶜ : Set VA) (Subtype.val ⁻¹' Zcᶜ : Set VA) := by
    intro p hp
    change p.val ∈ Zcᶜ at hp
    change F p.val ∈ Zcᶜ
    rw [hZcA] at hp ⊢
    exact hF hp
  have hm1 : (-1 : ℝ) < 0 := by norm_num
  have hsA : ∀ w : W, ((-1 : ℝ), w) ∈ A' := fun w => mem_slot.2 fun h => absurd h hm1.ne
  have hsV : ∀ w : W, (⟨(-1, w), hsA w⟩ : A') ∈ VA := fun _ => Or.inl hm1
  let s : C(W, VA) := ⟨fun w => ⟨⟨(-1, w), hsA w⟩, hsV w⟩,
    ((continuous_const.prod_mk continuous_id).subtype_mk hsA).subtype_mk hsV⟩
  let r : C(VA, W) := ⟨fun p => p.val.val.2,
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)⟩
  have hs : MapsTo s Zᶜ (Subtype.val ⁻¹' Zcᶜ : Set VA) := fun w hw h => hw h.2
  have hr : MapsTo r (Subtype.val ⁻¹' Zcᶜ : Set VA) Zᶜ := by
    intro p hp hz
    refine hp ⟨?_, hz⟩
    rcases p.property with h | h
    · exact h.le
    · exact absurd hz h
  have hconv : ∀ (p : VA) (u : unitInterval),
      ((1 - (u : ℝ)) * p.val.val.1 + (u : ℝ) * (-1), p.val.val.2) ∈ V := by
    intro p u
    rcases p.property with hp | hp
    · left
      have h := den_pos (neg_pos.2 hp) u.2.1 u.2.2
      show (1 - (u : ℝ)) * p.val.val.1 + (u : ℝ) * (-1) < 0
      linarith
    · exact Or.inr hp
  let H : C(VA × unitInterval, VA) := ⟨fun q =>
    ⟨⟨_, hVA (hconv q.1 q.2)⟩, hconv q.1 q.2⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prod_mk ?_ ?_) _) _
      · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
          (continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
            continuous_fst)))).add
          ((continuous_subtype_val.comp continuous_snd).mul continuous_const)
      · exact continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
          continuous_fst))⟩
  have hsb : Function.Surjective (Hm R Zᶜ (Subtype.val ⁻¹' Zcᶜ : Set VA) s hs n) := by
    refine (homotopy_bij (R := R) (Subtype.val ⁻¹' Zcᶜ : Set VA) Zᶜ s r hs hr (fun _ => rfl) H
      (fun p => ?_) (fun p => ?_) (fun p hp u => ?_) n).2
    · refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl))
      show (1 - (0 : ℝ)) * p.val.val.1 + (0 : ℝ) * (-1) = p.val.val.1
      ring
    · refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl))
      show (1 - (1 : ℝ)) * p.val.val.1 + (1 : ℝ) * (-1) = -1
      ring
    · intro hz
      refine hp ⟨?_, hz.2⟩
      rcases p.property with h | h
      · exact h.le
      · exact absurd hz.2 h
  have h1 : Acts R (Subtype.val ⁻¹' Zcᶜ : Set VA) FV hFV n c :=
    acts_push _ _ f FV s hf hFV hs (fun _ => rfl) n c hsb h
  have hF' : MapsTo F Zcᶜ Zcᶜ := by rw [hZcA]; exact hF
  have h2 : Acts R Zcᶜ F hF' n c :=
    acts_push _ _ FV F (incl VA) hFV hF' hexc (fun _ => rfl) n c
      (closedExcision R VA Zc hVo hZc hZcV n hexc).2 h1
  have h3 : Acts R (Subtype.val ⁻¹' A : Set A') F hF n c := by
    revert hF' h2
    rw [hZcA]
    exact fun _ h => h
  rw [acts_iff] at h3 ⊢
  intro z hz
  rw [cyc_succ] at hz
  obtain ⟨b, hb⟩ := supp_le_range R A' n hz
  have hbc : Cyc R (Subtype.val ⁻¹' A : Set A') n b := by
    apply cyc_incl
    rw [hb]
    cases n with
    | zero => exact cyc_zero _ _
    | succ n =>
      rw [cyc_succ, bd_bd]
      exact zero_mem _
  obtain ⟨e, he⟩ := h3 b hbc
  set z' := push R (n+1) (idProd ℝ f) z - c • z - push R (n+1) (incl A') e with hz'
  have hbd : bd R n z' ∈ supp R A n := by
    have h4 := push_supp (R := R) (B := A) (incl A') (mapsTo_preimage _ _) he
    have h5 : push R n (incl A') (push R n F b) = push R n (idProd ℝ f) (bd R n z) := by
      rw [← hb, ← push_comp, ← push_comp]
      rfl
    rw [map_sub, map_sub, map_smul, h5, hb] at h4
    rw [hz', map_sub, map_sub, map_smul, push_bd, push_bd]
    exact h4
  have hz'c : Cyc R A (n+1) z' := (cyc_succ A n z').2 hbd
  have hzero : Acts R A (ContinuousMap.id _) (mapsTo_id A) (n+1) (0 : R) := by
    intro x
    rw [up_zero Z (n+1) x, map_zero, smul_zero]
  obtain ⟨w, hw⟩ := (acts_iff _ _ _ _ _).1 hzero z' hz'c
  rw [push_id, zero_smul, sub_zero] at hw
  refine ⟨w, ?_⟩
  have e5 : push R (n+1) (idProd ℝ f) z - c • z - bd R (n+1) w =
      (z' - bd R (n+1) w) + push R (n+1) (incl A') e := by
    rw [hz']
    abel
  rw [e5]
  exact add_mem (supp_mono' hAA _ hw) (push_mem_supp R A' _ e)

end Susp

end ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off
