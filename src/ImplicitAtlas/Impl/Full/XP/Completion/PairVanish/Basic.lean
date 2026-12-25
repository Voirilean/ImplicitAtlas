import ImplicitAtlas.Impl.Full.XP.Completion.PairVanish.Supported
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.LocalModels.Proof

/-! # Constancy over convex sets and vanishing in high degrees

The topological input of the two-chart example (Pardon, Appendix A.6). Complements of finite
unions of compact convex subsets of `ℝ^m` have no homology from degree `m` on; hence the same
holds for open subsets of `ℝ^m`, for open subsets of their retracts, and, two degrees higher,
for relative homology of spaces locally of this form. -/
open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas.PhaseOne ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.PairVanish

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R]

/-! ## Passage between relative and absolute chains -/

section Relative

variable {X : Type} [TopologicalSpace X]

theorem rel_subsingleton (Q : Set X) (n : ℕ)
    (h : ∀ c : singularChain R X (n+1), bd R n c ∈ supp R Q n →
      ∃ t : singularChain R X (n+2), ∃ a ∈ supp R Q (n+1), c = bd R (n+1) t + a) :
    Subsingleton ((singularPair R Q).homology (n+1)) := by
  let K := singularPair R Q
  have key : ∀ u : K.homology (n+1), u = 0 := by
    intro u
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ (n+1))).mp inferInstance u
    obtain ⟨c, hc⟩ := proj_surjective R Q (n+1) (K.iCycles (n+1) z)
    have hd : K.d (n+1) n (K.iCycles (n+1) z) = 0 :=
      congrArg (fun g : K.cycles (n+1) ⟶ K.X n => g z) (K.iCycles_d (n+1) n)
    rw [← hc, proj_d, proj_eq_zero] at hd
    obtain ⟨t, a, ha, he⟩ := h c hd
    refine (homologyπ_eq_zero K (n+1) z).mpr ⟨(singularPairProj R Q).f (n+2) t, ?_⟩
    rw [proj_d, ← hc, he, map_add, (proj_eq_zero R Q _ a).mpr ha, add_zero]
  exact ⟨fun a b => (key a).trans (key b).symm⟩

theorem pair_id (A B : Set X) (h : Set.MapsTo (ContinuousMap.id X) A B) (n : ℕ)
    (c : singularChain R X n) :
    (pairMap R A B (ContinuousMap.id X) h).f n ((singularPairProj R A).f n c) =
      (singularPairProj R B).f n c := by
  have e := congrArg (fun m : (singularFunctor R).obj (TopCat.of X) ⟶ singularPair R B =>
    m.f n c) (pairMap_proj R A B (ContinuousMap.id X) h)
  refine e.trans ?_
  change (singularPairProj R B).f n (push R n (ContinuousMap.id X) c) = _
  rw [push_id']

/-- The identity of `X` as a map of pairs is bijective on homology when the smaller and the
larger subset have the same cycles up to boundaries and `X` is acyclic. -/
theorem pair_bijective (A B : Set X) (h : Set.MapsTo (ContinuousMap.id X) A B)
    (surj : ∀ (q : ℕ) (z : singularChain R X q), z ∈ supp R B q → IsCyc R q z →
      ∃ z' ∈ supp R A q, IsCyc R q z' ∧ ∃ t ∈ supp R B (q+1), z = z' + bd R q t)
    (inj : ∀ (q : ℕ) (z : singularChain R X q), z ∈ supp R A q → IsCyc R q z →
      ∀ t ∈ supp R B (q+1), z = bd R q t → ∃ t' ∈ supp R A (q+1), z = bd R q t')
    (abs : ∀ j : ℕ, AcyS R X j) (k : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap
      (pairMap R A B (ContinuousMap.id X) h) k) := by
  let K := singularPair R A
  let L := singularPair R B
  refine homology_bijective (pairMap R A B (ContinuousMap.id X) h) k ?_ ?_
  · intro y hy
    obtain ⟨c, rfl⟩ := proj_surjective R B k y
    cases k with
    | zero =>
      refine ⟨(singularPairProj R A).f 0 c, ?_, 0, ?_⟩
      · rw [K.shape 0 _ (by simp [ComplexShape.down_Rel])]
        rfl
      · rw [map_zero, pair_id, sub_self]
    | succ k =>
      rw [ChainComplex.next_nat_succ] at hy ⊢
      rw [proj_d, proj_eq_zero] at hy
      have hcyc : IsCyc R k (bd R k c) := by
        cases k with
        | zero => trivial
        | succ j => exact bd_bd R j c
      obtain ⟨z', hz', hz'c, t, ht, e⟩ := surj k (bd R k c) hy hcyc
      refine ⟨(singularPairProj R A).f (k+1) (c - t), ?_, 0, ?_⟩
      · rw [proj_d, proj_eq_zero, map_sub, e, add_sub_cancel_right]
        exact hz'
      · rw [map_zero, pair_id, map_sub, sub_sub_cancel, (proj_eq_zero R B _ t).mpr ht]
  · intro x hx hw
    obtain ⟨c, rfl⟩ := proj_surjective R A k x
    obtain ⟨w, hw⟩ := hw
    obtain ⟨s, rfl⟩ := proj_surjective R B (k+1) w
    rw [pair_id, proj_d] at hw
    have ha : c - bd R k s ∈ supp R B k := by
      rw [← proj_eq_zero, map_sub, hw, sub_self]
    have main : ∃ s' : singularChain R X (k+1), ∃ a' ∈ supp R A k, c = bd R k s' + a' := by
      cases k with
      | zero =>
        obtain ⟨z', hz', -, t, ht, e⟩ := surj 0 _ ha trivial
        refine ⟨s + t, z', hz', ?_⟩
        rw [sub_eq_iff_eq_add] at e
        rw [e, map_add]
        abel
      | succ j =>
        rw [ChainComplex.next_nat_succ, proj_d, proj_eq_zero] at hx
        have hz : bd R j c = bd R j (c - bd R (j+1) s) := by
          rw [map_sub, bd_bd, sub_zero]
        have hcyc : IsCyc R j (bd R j c) := by
          cases j with
          | zero => trivial
          | succ i => exact bd_bd R i c
        obtain ⟨a', ha', e⟩ := inj j (bd R j c) hx hcyc _ ha hz
        obtain ⟨s', hs'⟩ := abs j (c - a') (by rw [map_sub, ← e, sub_self])
        exact ⟨s', a', ha', by rw [hs', sub_add_cancel]⟩
    obtain ⟨s', a', ha', e⟩ := main
    refine ⟨(singularPairProj R A).f (k+1) s', ?_⟩
    rw [proj_d, e, map_add, (proj_eq_zero R A _ a').mpr ha', add_zero]

end Relative

/-! ## Radial deformation away from a point of a convex set -/

section Radial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem radial_not_mem {C : Set E} (hC : Convex ℝ C) {x y : E} (hy : y ∈ C) (hx : x ∉ C)
    {s : ℝ} (hs : 1 ≤ s) : y + s • (x - y) ∉ C := by
  intro hw
  apply hx
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le hs).ne'
  have h := hC.add_smul_sub_mem hy hw (t := s⁻¹)
    ⟨inv_nonneg.mpr (zero_le_one.trans hs), inv_le_one_of_one_le₀ hs⟩
  rwa [add_sub_cancel_left, inv_smul_smul₀ hs0, add_sub_cancel] at h

/-- The two homotopy facts for the inclusion `Cᶜ ⊆ {y}ᶜ`, at the level of chains. -/
theorem radial_chains {C : Set E} (hCc : IsCompact C) (hC : Convex ℝ C) {y : E} (hy : y ∈ C) :
    (∀ (q : ℕ) (z : singularChain R E q), z ∈ supp R ({y}ᶜ : Set E) q → IsCyc R q z →
      ∃ z' ∈ supp R Cᶜ q, IsCyc R q z' ∧ ∃ t ∈ supp R ({y}ᶜ : Set E) (q+1),
        z = z' + bd R q t) ∧
    (∀ (q : ℕ) (z : singularChain R E q), z ∈ supp R Cᶜ q → IsCyc R q z →
      ∀ t ∈ supp R ({y}ᶜ : Set E) (q+1), z = bd R q t →
        ∃ t' ∈ supp R Cᶜ (q+1), z = bd R q t') := by
  obtain ⟨R0, hR0⟩ := hCc.isBounded.subset_closedBall y
  let ρ : ℝ := max R0 0 + 1
  have hρ : 0 < ρ := add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one
  let φ : E → ℝ := fun x => max 1 (ρ / ‖x - y‖)
  have hφ1 : ∀ x, 1 ≤ φ x := fun x => le_max_left _ _
  have hs : ∀ (x : E) (t : unitInterval), 1 ≤ 1 + (t : ℝ) * (φ x - 1) := fun x t =>
    le_add_of_nonneg_right (mul_nonneg t.2.1 (sub_nonneg.mpr (hφ1 x)))
  let A : Set E := Cᶜ
  let B : Set E := {y}ᶜ
  have hAB : A ⊆ B := fun x hx h => hx (by rw [Set.mem_singleton_iff.mp h]; exact hy)
  have hne : ∀ x : E, x ∈ B → ‖x - y‖ ≠ 0 := fun x hx h =>
    hx (Set.mem_singleton_iff.mpr (sub_eq_zero.mp (norm_eq_zero.mp h)))
  have hB : ∀ (x : E), x ∈ B → ∀ s : ℝ, 1 ≤ s → y + s • (x - y) ∈ B := by
    intro x hx s hs1 h
    rw [Set.mem_singleton_iff, add_right_eq_self, smul_eq_zero] at h
    rcases h with h | h
    · exact (zero_lt_one.trans_le hs1).ne' h
    · exact hx (Set.mem_singleton_iff.mpr (sub_eq_zero.mp h))
  have hg : ∀ x : E, x ∈ B → y + φ x • (x - y) ∈ A := by
    intro x hx h
    have h1 := Metric.mem_closedBall.mp (hR0 h)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
      (zero_le_one.trans (hφ1 x))] at h1
    have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (hne x hx).symm
    have h2 : ρ ≤ φ x * ‖x - y‖ := by
      have := mul_le_mul_of_nonneg_right (le_max_right 1 (ρ / ‖x - y‖)) hpos.le
      rwa [div_mul_cancel₀ _ hpos.ne'] at this
    have h3 : R0 < ρ := (le_max_left R0 0).trans_lt (lt_add_one _)
    exact absurd (h2.trans h1) (not_le.mpr h3)
  have cont : ∀ (S : Set E), S ⊆ B → Continuous (fun x : ↥S => φ x.1) := by
    intro S hS
    refine continuous_const.max (continuous_const.div ?_ fun x => hne x.1 (hS x.2))
    exact (continuous_subtype_val.sub continuous_const).norm
  have contH : ∀ (S : Set E), S ⊆ B → Continuous (fun p : ↥S × unitInterval =>
      y + (1 + (p.2 : ℝ) * (φ p.1.1 - 1)) • (p.1.1 - y)) := by
    intro S hS
    exact continuous_const.add ((continuous_const.add
      ((continuous_subtype_val.comp continuous_snd).mul
        (((cont S hS).comp continuous_fst).sub continuous_const))).smul
      ((continuous_subtype_val.comp continuous_fst).sub continuous_const))
  let ι : C(↥A, ↥B) := ⟨Set.inclusion hAB, continuous_inclusion hAB⟩
  let g : C(↥B, ↥A) := ⟨fun x => ⟨y + φ x.1 • (x.1 - y), hg x.1 x.2⟩,
    Continuous.subtype_mk (continuous_const.add ((cont B (Set.Subset.refl B)).smul
      (continuous_subtype_val.sub continuous_const))) _⟩
  let HA : C(↥A × unitInterval, ↥A) := ⟨fun p =>
    ⟨y + (1 + (p.2 : ℝ) * (φ p.1.1 - 1)) • (p.1.1 - y),
      radial_not_mem hC hy p.1.2 (hs _ _)⟩,
    Continuous.subtype_mk (contH A hAB) _⟩
  let HB : C(↥B × unitInterval, ↥B) := ⟨fun p =>
    ⟨y + (1 + (p.2 : ℝ) * (φ p.1.1 - 1)) • (p.1.1 - y), hB _ p.1.2 _ (hs _ _)⟩,
    Continuous.subtype_mk (contH B (Set.Subset.refl B)) _⟩
  have htA : ∀ (q : ℕ) (z : singularChain R ↥A q), IsCyc R q z →
      ∃ s : singularChain R ↥A (q+1), push R q (g.comp ι) z = z + bd R q s := by
    intro q z hz
    obtain ⟨s, e⟩ := chain_homotopy R HA (ContinuousMap.id _) (g.comp ι)
      (fun x => Subtype.ext (by
        change x.1 = y + (1 + ((0 : unitInterval) : ℝ) * (φ x.1 - 1)) • (x.1 - y)
        rw [Set.Icc.coe_zero, zero_mul, add_zero, one_smul, add_sub_cancel]))
      (fun x => Subtype.ext (by
        change y + φ x.1 • (x.1 - y) = y + (1 + ((1 : unitInterval) : ℝ) * (φ x.1 - 1)) • (x.1 - y)
        rw [Set.Icc.coe_one, one_mul, add_sub_cancel])) q z hz
    rw [push_id'] at e
    exact ⟨s, e⟩
  have htB : ∀ (q : ℕ) (z : singularChain R ↥B q), IsCyc R q z →
      ∃ s : singularChain R ↥B (q+1), push R q (ι.comp g) z = z + bd R q s := by
    intro q z hz
    obtain ⟨s, e⟩ := chain_homotopy R HB (ContinuousMap.id _) (ι.comp g)
      (fun x => Subtype.ext (by
        change x.1 = y + (1 + ((0 : unitInterval) : ℝ) * (φ x.1 - 1)) • (x.1 - y)
        rw [Set.Icc.coe_zero, zero_mul, add_zero, one_smul, add_sub_cancel]))
      (fun x => Subtype.ext (by
        change y + φ x.1 • (x.1 - y) = y + (1 + ((1 : unitInterval) : ℝ) * (φ x.1 - 1)) • (x.1 - y)
        rw [Set.Icc.coe_one, one_mul, add_sub_cancel])) q z hz
    rw [push_id'] at e
    exact ⟨s, e⟩
  have hcomp : (incl B).comp ι = incl A := rfl
  have cyc_down : ∀ (S : Set E) (q : ℕ) (z : singularChain R ↥S q),
      IsCyc R q (push R q (incl S) z) → IsCyc R q z := by
    intro S q z hz
    cases q with
    | zero => trivial
    | succ k =>
      change bd R k (push R (k+1) (incl S) z) = 0 at hz
      rw [push_bd] at hz
      exact push_inj R (incl S) Subtype.val_injective k (by rw [hz, map_zero])
  have cyc_map : ∀ {S T : Type} [TopologicalSpace S] [TopologicalSpace T] (f : C(S, T)) (q : ℕ)
      (z : singularChain R S q), IsCyc R q z → IsCyc R q (push R q f z) := by
    intro S T _ _ f q z hz
    cases q with
    | zero => trivial
    | succ k =>
      change bd R k z = 0 at hz
      change bd R k (push R (k+1) f z) = 0
      rw [push_bd, hz, map_zero]
  constructor
  · intro q z hz hzc
    obtain ⟨z0, rfl⟩ := supp_le_range R B q hz
    have hz0 := cyc_down B q z0 hzc
    obtain ⟨s, e⟩ := htB q z0 hz0
    refine ⟨push R q (incl A) (push R q g z0), push_mem_supp R A q _,
      cyc_map (incl A) q _ (cyc_map g q z0 hz0),
      -push R (q+1) (incl B) s, neg_mem (push_mem_supp R B (q+1) s), ?_⟩
    have h1 : push R q (incl A) (push R q g z0) =
        push R q (incl B) (push R q (ι.comp g) z0) := by
      rw [← hcomp, push_comp, push_comp]
    rw [h1, e, map_add, ← push_bd, map_neg]
    abel
  · intro q z hz hzc t ht e
    obtain ⟨z1, rfl⟩ := supp_le_range R A q hz
    obtain ⟨t0, rfl⟩ := supp_le_range R B (q+1) ht
    have hz1 := cyc_down A q z1 hzc
    have e0 : bd R q t0 = push R q ι z1 := by
      refine push_inj R (incl B) Subtype.val_injective q ?_
      rw [← push_bd, ← e, ← push_comp, hcomp]
    obtain ⟨s, hs'⟩ := htA q z1 hz1
    refine ⟨push R (q+1) (incl A) (push R (q+1) g t0 - s), push_mem_supp R A (q+1) _, ?_⟩
    rw [push_bd, map_sub, push_bd, e0, ← push_comp, hs', add_sub_cancel_right]

end Radial

/-! ## Vanishing in Euclidean space -/

section Euclidean

variable (m : ℕ)

local notation "E" => EuclideanSpace ℝ (Fin m)

theorem space_acy (j : ℕ) : Acy R (Set.univ : Set E) j :=
  acy_star R (p := (0 : E)) (convex_univ.starConvex trivial) j

theorem space_acyS (j : ℕ) : AcyS R E j := by
  intro z hz
  obtain ⟨t, -, ht⟩ := space_acy R m j z (supp_univ R _ z) hz
  exact ⟨t, ht⟩

theorem punct_acy (hm : 1 ≤ m) (y : E) (j : ℕ) (hj : j + 2 ≠ m) : Acy R ({y}ᶜ : Set E) j := by
  intro z _ hb
  haveI : NeZero m := ⟨by omega⟩
  obtain ⟨s, hs⟩ := space_acyS R m j z hb
  let K := singularPair R ({y}ᶜ : Set E)
  have hsub : Subsingleton (K.homology (j+2)) :=
    ((ImplicitAtlas.Full.XP.local_models_proved R m).1 y).2 (j+2) hj
  have hx : K.d (j+2) ((ComplexShape.down ℕ).next (j+2))
      ((singularPairProj R ({y}ᶜ : Set E)).f (j+2) s) = 0 := by
    rw [ChainComplex.next_nat_succ, proj_d, proj_eq_zero, hs]
    assumption
  obtain ⟨w, hw⟩ := lift_cycle K (j+2) _ hx
  obtain ⟨b, hb'⟩ := (homologyπ_eq_zero K (j+2) w).mp (Subsingleton.elim _ _)
  obtain ⟨t, rfl⟩ := proj_surjective R ({y}ᶜ : Set E) (j+3) b
  rw [proj_d, hw] at hb'
  have ha : s - bd R (j+2) t ∈ supp R ({y}ᶜ : Set E) (j+2) := by
    rw [← proj_eq_zero, map_sub, hb', sub_self]
  exact ⟨_, ha, by rw [map_sub, bd_bd, sub_zero, hs]⟩

theorem convex_compl_acy (hm : 1 ≤ m) (C : Set E) (hCc : IsCompact C) (hC : Convex ℝ C) (j : ℕ)
    (hj : m ≤ j + 1) : Acy R (Cᶜ : Set E) j := by
  rcases C.eq_empty_or_nonempty with h | ⟨y, hy⟩
  · rw [h, Set.compl_empty]
    exact space_acy R m j
  · intro z hz hb
    have hsub : (Cᶜ : Set E) ⊆ {y}ᶜ := by
      intro x hx h
      apply hx
      rw [Set.mem_singleton_iff.mp h]
      exact hy
    have hzB : z ∈ supp R ({y}ᶜ : Set E) (j+1) := supp_mono R hsub _ hz
    obtain ⟨t, ht, e⟩ := punct_acy R m hm y j (by omega) z hzB hb
    obtain ⟨t', ht', e'⟩ := (radial_chains R hCc hC hy).2 (j+1) z hz hb t ht e.symm
    exact ⟨t', ht', e'.symm⟩

theorem union_compl_acy (hm : 1 ≤ m) : ∀ (n : ℕ) (C : Fin n → Set E), (∀ i, IsCompact (C i)) →
    (∀ i, Convex ℝ (C i)) → ∀ j : ℕ, m ≤ j + 1 → Acy R ((⋃ i, C i)ᶜ : Set E) j := by
  intro n
  induction n with
  | zero =>
    intro C _ _ j _
    rw [Set.iUnion_of_empty, Set.compl_empty]
    exact space_acy R m j
  | succ n ih =>
    intro C hc hv j hj
    let D := C (Fin.last n)
    let Z : Set E := ⋃ i : Fin n, C i.castSucc
    have hU : (⋃ i, C i) = Z ∪ D := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        induction i using Fin.lastCases with
        | last => exact Or.inr hi
        | cast k => exact Or.inl (Set.mem_iUnion.mpr ⟨k, hi⟩)
      · rintro (hx | hx)
        · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
          exact Set.mem_iUnion.mpr ⟨k.castSucc, hk⟩
        · exact Set.mem_iUnion.mpr ⟨Fin.last n, hx⟩
    have hZ : IsClosed Z := (isCompact_iUnion fun i : Fin n => hc i.castSucc).isClosed
    have hD : IsClosed D := (hc (Fin.last n)).isClosed
    rw [hU, Set.compl_union]
    refine acy_inter R hZ.isOpen_compl hD.isOpen_compl j ?_
      (ih (fun i => C i.castSucc) (fun _ => hc _) (fun _ => hv _) j hj)
      (convex_compl_acy R m hm D (hc _) (hv _) j hj)
    rw [← Set.compl_inter, Set.iUnion_inter]
    exact ih (fun i => C i.castSucc ∩ D) (fun _ => (hc _).inter (hc _))
      (fun _ => (hv _).inter (hv _)) (j+1) (by omega)

theorem open_acy (hm : 1 ≤ m) (W : Set E) (hW : IsOpen W) (j : ℕ) (hj : m ≤ j + 1) :
    Acy R W j := by
  intro z hz hb
  obtain ⟨K, hK, hKW, hzK⟩ := compact_support R hz
  obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_ball (0 : E)
  let U : Set E := W ∩ Metric.ball 0 ρ
  let V : Set E := (Metric.closedBall 0 ρ)ᶜ
  let D : Set E := Metric.closedBall 0 ρ \ U
  have hUo : IsOpen U := hW.inter Metric.isOpen_ball
  have hD : IsCompact D := (isCompact_closedBall _ _).diff hUo
  have hKU : K ⊆ U := Set.subset_inter hKW hρ
  have hε : ∀ x ∈ D, ∃ ε : ℝ, 0 < ε ∧ Metric.closedBall x ε ⊆ Kᶜ := by
    intro x hx
    exact Metric.nhds_basis_closedBall.mem_iff.mp
      (hK.isClosed.isOpen_compl.mem_nhds fun h => hx.2 (hKU h))
  choose! ε hεp hεK using hε
  obtain ⟨T, hT, hcov⟩ := hD.elim_nhds_subcover (fun x => Metric.ball x (ε x))
    (fun x hx => Metric.ball_mem_nhds x (hεp x hx))
  let C : Fin T.card → Set E := fun i =>
    Metric.closedBall (T.equivFin.symm i).1 (ε (T.equivFin.symm i).1)
  have hKZ : K ⊆ (⋃ i, C i)ᶜ := by
    intro x hx h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    exact hεK _ (hT _ (T.equivFin.symm i).2) hi hx
  have hDZ : D ⊆ ⋃ i, C i := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcov hx)
    refine Set.mem_iUnion.mpr ⟨T.equivFin ⟨y, hy⟩, ?_⟩
    change x ∈ Metric.closedBall (T.equivFin.symm (T.equivFin ⟨y, hy⟩)).1
      (ε (T.equivFin.symm (T.equivFin ⟨y, hy⟩)).1)
    rw [Equiv.symm_apply_apply]
    exact Metric.ball_subset_closedBall hxy
  obtain ⟨t, ht, e⟩ := union_compl_acy R m hm T.card C (fun _ => isCompact_closedBall _ _)
    (fun _ => convex_closedBall _ _) j hj z (supp_mono R hKZ _ hzK) hb
  have hZUV : ((⋃ i, C i)ᶜ : Set E) ⊆ U ∪ V := by
    intro x hx
    by_cases h : x ∈ Metric.closedBall (0 : E) ρ
    · exact Or.inl (by_contra fun hU => hx (hDZ ⟨h, hU⟩))
    · exact Or.inr h
  have hVo : IsOpen V := Metric.isClosed_ball.isOpen_compl
  have hdis : Disjoint U V := by
    refine Set.disjoint_left.mpr fun x hx h => h ?_
    exact Metric.ball_subset_closedBall hx.2
  obtain ⟨t1, ht1, t2, ht2, rfl⟩ := Submodule.mem_sup.mp
    (supp_disjoint R hUo hVo hdis _ (supp_mono R hZUV _ ht))
  rw [map_add] at e
  have h2 : bd R (j+1) t2 = 0 := by
    have hU : bd R (j+1) t2 ∈ supp R U (j+1) := by
      rw [eq_sub_of_add_eq' e]
      exact sub_mem (supp_mono R hKU _ hzK) (bd_mem_supp R ht1)
    have h := mem_supp_inter' R hU (bd_mem_supp R ht2)
    rw [hdis.inter_eq] at h
    exact supp_empty_eq R _ _ h
  rw [h2, add_zero] at e
  exact ⟨t1, supp_mono R Set.inter_subset_left _ ht1, e⟩

end Euclidean

/-! ## Spaces locally retracts of open subsets of Euclidean space -/

section Local

variable (m : ℕ) {P : Type} [TopologicalSpace P]

/-- An open set which is a retract of an open subset of `ℝ^m`. -/
def Good (U : Set P) : Prop :=
  ∃ (W : Set (EuclideanSpace ℝ (Fin m))) (i : C(U, W)) (r : C(W, U)),
    IsOpen W ∧ r.comp i = ContinuousMap.id U

theorem good_sub (hm : 1 ≤ m) {U : Set P} (hU : Good m U) (O : Set P) (hO : IsOpen O)
    (hOU : O ⊆ U) (j : ℕ) (hj : m ≤ j + 1) : Acy R O j := by
  obtain ⟨W, i, r, hW, e⟩ := hU
  have hri : ∀ u : U, r (i u) = u := fun u => DFunLike.congr_fun e u
  let T : Set W := r ⁻¹' (Subtype.val ⁻¹' O)
  let O' : Set (EuclideanSpace ℝ (Fin m)) := Subtype.val '' T
  have hO' : IsOpen O' :=
    hW.isOpenMap_subtype_val _ ((hO.preimage continuous_subtype_val).preimage r.continuous)
  have hW' : ∀ y : O', y.1 ∈ W := by
    intro y
    obtain ⟨w, -, h⟩ := y.2
    exact h ▸ w.2
  have hmem : ∀ y : O', (r ⟨y.1, hW' y⟩).1 ∈ O := by
    intro y
    obtain ⟨w, hw, h⟩ := y.2
    have h' : (⟨y.1, hW' y⟩ : W) = w := Subtype.ext h.symm
    rw [h']
    exact hw
  have hf : ∀ x : O, (i ⟨x.1, hOU x.2⟩).1 ∈ O' := by
    intro x
    refine ⟨i ⟨x.1, hOU x.2⟩, ?_, rfl⟩
    change (r (i ⟨x.1, hOU x.2⟩)).1 ∈ O
    rw [hri]
    exact x.2
  let f : C(O, O') := ⟨fun x => ⟨(i ⟨x.1, hOU x.2⟩).1, hf x⟩,
    Continuous.subtype_mk (continuous_subtype_val.comp (i.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val _))) _⟩
  let g : C(O', O) := ⟨fun y => ⟨(r ⟨y.1, hW' y⟩).1, hmem y⟩,
    Continuous.subtype_mk (continuous_subtype_val.comp (r.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val _))) _⟩
  refine (acy_iff R O j).mpr (acy_retract R j
    ((acy_iff R O' j).mp (open_acy R m hm O' hO' j hj)) f g ?_)
  refine ContinuousMap.ext fun x => Subtype.ext ?_
  change (r ⟨(i ⟨x.1, hOU x.2⟩).1, _⟩).1 = x.1
  have h' : ∀ h : (i ⟨x.1, hOU x.2⟩).1 ∈ W, (⟨(i ⟨x.1, hOU x.2⟩).1, h⟩ : W) =
      i ⟨x.1, hOU x.2⟩ := fun _ => Subtype.ext rfl
  rw [h', hri]

theorem union_acy (U : P → Set P) (hU : ∀ p, IsOpen (U p) ∧ Good m (U p))
    (V : P → Set P) (hV : ∀ p, IsOpen (V p)) (hVU : ∀ p, V p ⊆ U p) (s : Finset P) :
    ∀ j : ℕ, m ≤ j → Acy R (⋃ p ∈ s, V p) j := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro j _
    have h : (⋃ p ∈ (∅ : Finset P), V p) = ∅ := by simp
    rw [h]
    exact acy_empty R j
  | @insert a s _ ih =>
    intro j hj
    rw [Finset.set_biUnion_insert]
    have hA : IsOpen (V a) := hV a
    have hB : IsOpen (⋃ p ∈ s, V p) := isOpen_biUnion fun p _ => hV p
    rcases Nat.eq_zero_or_pos m with h0 | hm
    · have hsub : Subsingleton (U a) := by
        obtain ⟨W, i, r, -, e⟩ := (hU a).2
        have hri : ∀ u : U a, r (i u) = u := fun u => DFunLike.congr_fun e u
        have : IsEmpty (Fin m) := by rw [h0]; exact Fin.isEmpty
        have hE : Subsingleton (EuclideanSpace ℝ (Fin m)) :=
          ⟨fun x y => PiLp.ext fun k => (IsEmpty.false k).elim⟩
        refine ⟨fun u v => ?_⟩
        have h : i u = i v := Subtype.ext (Subsingleton.elim _ _)
        rw [← hri u, ← hri v, h]
      have hpt : ∀ x ∈ V a, ∀ y ∈ V a, x = y := fun x hx y hy =>
        congrArg Subtype.val (Subsingleton.elim (⟨x, hVU a hx⟩ : U a) ⟨y, hVU a hy⟩)
      by_cases hmeet : (V a ∩ ⋃ p ∈ s, V p).Nonempty
      · obtain ⟨x, hxa, hxs⟩ := hmeet
        have hsubset : V a ⊆ ⋃ p ∈ s, V p := fun y hy => hpt x hxa y hy ▸ hxs
        rw [Set.union_eq_self_of_subset_left hsubset]
        exact ih j hj
      · refine acy_disjoint R hA hB
          (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hmeet)) j
          ?_ (ih j hj)
        rcases (V a).eq_empty_or_nonempty with h | ⟨p, hp⟩
        · rw [h]
          exact acy_empty R j
        · have hline : AcyS R ℝ j := by
            intro z hz
            obtain ⟨t, -, ht⟩ := acy_star R (p := (0 : ℝ)) (A := Set.univ)
              (convex_univ.starConvex trivial) j z (supp_univ R _ z) hz
            exact ⟨t, ht⟩
          refine (acy_iff R (V a) j).mpr (acy_retract R j hline (ContinuousMap.const _ (0 : ℝ))
            (ContinuousMap.const _ (⟨p, hp⟩ : V a)) ?_)
          exact ContinuousMap.ext fun q => Subtype.ext (hpt p hp q.1 q.2)
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      refine acy_union R hA hB k (good_sub R m hm (hU a).2 (V a) hA (hVU a) (k+1) (by omega))
        (ih (k+1) hj) ?_
      exact good_sub R m hm (hU a).2 _ (hA.inter hB) (Set.inter_subset_left.trans (hVU a)) k hj

theorem local_acy (hP : ∀ p : P, ∃ U : Set P, IsOpen U ∧ p ∈ U ∧ Good m U)
    (Y : Set P) (hY : IsOpen Y) (j : ℕ) (hj : m ≤ j) : Acy R Y j := by
  choose U hUo hpU hUg using hP
  intro z hz hb
  obtain ⟨K, hK, hKY, hzK⟩ := compact_support R hz
  obtain ⟨T, -, hcov⟩ := hK.elim_nhds_subcover U fun p _ => (hUo p).mem_nhds (hpU p)
  have hzT : z ∈ supp R (⋃ p ∈ T, U p ∩ Y) (j+1) := by
    refine supp_mono R (fun x hx => ?_) _ hzK
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp (hcov hx)
    exact Set.mem_iUnion₂.mpr ⟨p, hp, hxp, hKY hx⟩
  obtain ⟨t, ht, e⟩ := union_acy R m U (fun p => ⟨hUo p, hUg p⟩) (fun p => U p ∩ Y)
    (fun p => (hUo p).inter hY) (fun _ => Set.inter_subset_left) T j hj z hzT hb
  refine ⟨t, supp_mono R ?_ _ ht, e⟩
  exact Set.iUnion₂_subset fun _ _ => Set.inter_subset_right

end Local

/-! ## The two statements -/

theorem proved :
    (∀ (R : Type) [CommRing R] (m : ℕ) (C : Set (EuclideanSpace ℝ (Fin m))),
      IsCompact C → Convex ℝ C → ∀ y : EuclideanSpace ℝ (Fin m), ∀ hy : y ∈ C, ∀ k : ℕ,
        Function.Bijective (HomologicalComplex.homologyMap
          (pairMap R Cᶜ ({y} : Set (EuclideanSpace ℝ (Fin m)))ᶜ (ContinuousMap.id _)
            (fun x (hx : x ∈ Cᶜ) (h : x = y) => hx (h ▸ hy))) k)) ∧
    (∀ (R : Type) [CommRing R] (m : ℕ) (P : Type) [TopologicalSpace P],
      (∀ p : P, ∃ U : Set P, IsOpen U ∧ p ∈ U ∧
        ∃ (W : Set (EuclideanSpace ℝ (Fin m))) (i : C(U, W)) (r : C(W, U)),
          IsOpen W ∧ r.comp i = ContinuousMap.id U) →
      ∀ Q : Set P, IsOpen Q → ∀ k : ℕ, m + 2 ≤ k →
        Subsingleton ↥((singularPair R Q).homology k)) := by
  constructor
  · intro R _ m C hCc hC y hy k
    have h := radial_chains R hCc hC hy
    exact pair_bijective R _ _ _ h.1 h.2 (space_acyS R m) k
  · intro R _ m P _ hP Q hQ k hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    refine rel_subsingleton R Q n fun c hc => ?_
    obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
    obtain ⟨a, ha, e⟩ := local_acy R m hP Q hQ l (by omega) (bd R (l+1) c) hc (bd_bd R l c)
    obtain ⟨t, -, et⟩ := local_acy R m hP Set.univ isOpen_univ (l+1) (by omega) (c - a)
      (supp_univ R _ _) (by rw [map_sub, e, sub_self])
    exact ⟨t, a, ha, by rw [et, sub_add_cancel]⟩

end ImplicitAtlas.Impl.Full.XP.Completion.PairVanish
end
