import ImplicitAtlas.Specs.Full.HF.TrajCompactLimitDomainSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitDomainTree.DualTree
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitDomainTree.Combinatorics
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.Basic

/-!
# Dual-tree uniformization of a rigid genus-0 stable marked curve

Proves Part A of `TrajCompactLimitDomainTreeStep`: given `hTree : TreePresentationAll`,
`r > 0`, and a rigid `C_lim : DM.StableMarked 0 (2 + r)`, constructs `k ≥ 1`, a
`tree : AN.FloerCylinderTree k`, and rigid `L : FloerAuxMarks tree r` with
`DMcoarsePoint L.markedCurve = DMcoarsePoint C_lim`.
-/

set_option linter.all false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1200000

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajectoriesSplit
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitDomainTree.DualTree
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitDomainTree.Combinatorics

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitDomainTree.Uniformize

/-! ### Auxiliary lemmas -/

/-- Move two distinct points `a ≠ b` on `RiemannSphere` to `0` and `∞` by a biholomorphism. -/
theorem sphere_move_two (a b : AN.RiemannSphere) (hab : a ≠ b) :
    ∃ ψ : AN.RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere,
      ψ a = OnePoint.some 0 ∧ ψ b = OnePoint.infty := by
  obtain ⟨ψ₁, hψ₁⟩ := sphere_move_to_infty b
  have hne : ψ₁ a ≠ OnePoint.infty := fun h => hab (ψ₁.injective (h.trans hψ₁.symm))
  obtain ⟨t, ht⟩ := OnePoint.ne_infty_iff_exists.1 hne
  refine ⟨ψ₁.trans (translateDiffeo t), ?_, ?_⟩
  · show translateDiffeo t (ψ₁ a) = OnePoint.some 0
    rw [← ht, translateDiffeo_self]
  · show translateDiffeo t (ψ₁ b) = OnePoint.infty
    rw [hψ₁, translateDiffeo_infty]

/-- A downward-closed subset `F` of `Fin m` is exactly `{j | j.val < F.card}`. -/
lemma downward_closed_mem_iff {m : ℕ} (F : Finset (Fin m))
    (hF : ∀ a b : Fin m, a ≤ b → b ∈ F → a ∈ F) (j : Fin m) :
    j ∈ F ↔ j.val < F.card := by
  constructor
  · intro hj
    have hsub : Finset.univ.filter (fun i : Fin m => i ≤ j) ⊆ F := by
      intro i hi
      exact hF i j (Finset.mem_filter.mp hi).2 hj
    have hcard_le := Finset.card_le_card hsub
    have hcard_eq : (Finset.univ.filter (fun i : Fin m => i ≤ j)).card = j.val + 1 := by
      have hbij : (Finset.univ.filter (fun i : Fin m => i ≤ j)).card =
          (Finset.range (j.val + 1)).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_range]
          have := (Finset.mem_filter.mp hi).2
          exact Nat.lt_succ_of_le this
        · intro i₁ _ i₂ _ h
          exact Fin.ext h
        · intro n hn
          rw [Finset.mem_range] at hn
          refine ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          show n ≤ j.val; omega
      rw [hbij, Finset.card_range]
    omega
  · intro hlt
    by_contra hnot
    have hsub : F ⊆ Finset.univ.filter (fun i : Fin m => i < j) := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      push_neg at hge
      exact hnot (hF j i hge hi)
    have hcard_le := Finset.card_le_card hsub
    have hcard_eq : (Finset.univ.filter (fun i : Fin m => i < j)).card = j.val := by
      have hbij : (Finset.univ.filter (fun i : Fin m => i < j)).card =
          (Finset.range j.val).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_range]
          exact (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h
          exact Fin.ext h
        · intro n hn
          rw [Finset.mem_range] at hn
          refine ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          exact hn
      rw [hbij, Finset.card_range]
    omega

/-- Adding a finset `T` of edges reduces `nComp` by at most `T.card`. -/
lemma nComp_le_union_add {V E : Type*} [Fintype V] [DecidableEq E]
    (u v : E → V) (S T : Finset E) :
    nComp u v S ≤ nComp u v (S ∪ T) + T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert e T he ih =>
    rw [Finset.card_insert_of_not_mem he, Finset.union_insert]
    have h1 := nComp_insert_le u v (S ∪ T) e
    omega

/-! ### Spine path in the dual tree of a genus-0 stable curve -/

/-- Existence of a simple spine path in the dual tree of `A` from `K_neg` to `K_pos`. -/
theorem exists_spine {n : ℕ} (A : DM.StableMarked 0 n) (K_neg K_pos : Comp A) :
    ∃ (k : ℕ) (hk : 1 ≤ k) (mainComp : Fin k → Comp A) (posPt : Fin (k - 1) → A.val.curve.N),
      mainComp ⟨0, hk⟩ = K_neg ∧
      mainComp ⟨k - 1, by omega⟩ = K_pos ∧
      Function.Injective mainComp ∧
      ∀ j : Fin (k - 1), ∃ _hbr : posPt j ∈ A.val.curve.branchPoints,
        ConnectedComponents.mk (posPt j) = mainComp ⟨j.val, by omega⟩ ∧
        ConnectedComponents.mk (A.val.curve.partner (posPt j)) = mainComp ⟨j.val + 1, by omega⟩ := by
  classical
  letI : Fintype (Comp A) := Fintype.ofFinite (Comp A)
  suffices hmain : ∀ (m : ℕ) (K : Comp A) (S : Finset (Comp A)),
      S.card ≤ m → K ∈ S → K_pos ∈ S →
      (∀ (a : A.val.curve.N) (ha : a ∈ A.val.curve.branchPoints),
        ConnectedComponents.mk a = K → K_pos ∈ side A a ha →
        ∀ w ∈ side A a ha, w ∈ S) →
      ∃ (k : ℕ) (hk : 1 ≤ k) (mainComp : Fin k → Comp A) (posPt : Fin (k - 1) → A.val.curve.N),
        mainComp ⟨0, hk⟩ = K ∧
        mainComp ⟨k - 1, by omega⟩ = K_pos ∧
        (∀ i, mainComp i ∈ S) ∧
        Function.Injective mainComp ∧
        ∀ j : Fin (k - 1), ∃ _hbr : posPt j ∈ A.val.curve.branchPoints,
          ConnectedComponents.mk (posPt j) = mainComp ⟨j.val, by omega⟩ ∧
          ConnectedComponents.mk (A.val.curve.partner (posPt j)) = mainComp ⟨j.val + 1, by omega⟩ by
    obtain ⟨k, hk, mc, pp, h0, h1, _, hinj, hstep⟩ :=
      hmain (Fintype.card (Comp A)) K_neg Finset.univ (by simp)
        (Finset.mem_univ _) (Finset.mem_univ _) (fun _ _ _ _ _ _ => Finset.mem_univ _)
    exact ⟨k, hk, mc, pp, h0, h1, hinj, hstep⟩
  intro m
  induction m with
  | zero =>
    intro K S hcard hKS _ _
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨K, hKS⟩
    omega
  | succ m ih =>
    intro K S hcard hKS hposS hclosed
    by_cases hKp : K = K_pos
    · refine ⟨1, le_rfl, fun _ => K, fun j => Fin.elim0 j, rfl, hKp, fun _ => hKS,
        fun i₁ i₂ _ => Subsingleton.elim i₁ i₂, fun j => Fin.elim0 j⟩
    · obtain ⟨a, ⟨ha, haK, hpos_side⟩, _⟩ := existsUnique_dir A K K_pos (Ne.symm hKp)
      let K' := ConnectedComponents.mk (A.val.curve.partner a)
      let S' : Finset (Comp A) := Finset.univ.filter fun w : Comp A => w ∈ side A a ha
      have hS'_sub : S' ⊆ S.erase K := by
        intro w hw
        have hw_side : w ∈ side A a ha := (Finset.mem_filter.mp hw).2
        refine Finset.mem_erase.mpr ⟨?_, hclosed a ha haK hpos_side w hw_side⟩
        intro hEq
        exact self_not_mem_side A ha (haK.symm ▸ hEq ▸ hw_side)
      have hS'_card : S'.card ≤ m := by
        have h1 := Finset.card_le_card hS'_sub
        rw [Finset.card_erase_of_mem hKS] at h1
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨K, hKS⟩
        omega
      have hK'_mem : K' ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, partner_mem_side A ha⟩
      have hpos_mem : K_pos ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos_side⟩
      have hclosed' : ∀ (b : A.val.curve.N) (hb : b ∈ A.val.curve.branchPoints),
          ConnectedComponents.mk b = K' → K_pos ∈ side A b hb →
          ∀ w ∈ side A b hb, w ∈ S' := by
        intro b hb hbK' hpos_b w hw
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hne_ν : A.val.curve.ν b ≠ A.val.curve.ν a := by
          intro hν
          have hpa := A.val.curve.paired_partner ha
          rcases A.val.curve.fibre_le_two a (A.val.curve.partner a) b hpa.2 hν.symm with h1 | h1 | h1
          · exact hpa.1 h1
          · exact paired_ne_comp A hpa ((congrArg ConnectedComponents.mk h1).trans hbK')
          · subst h1
            exact side_disjoint_partner A ha K_pos ⟨hpos_side, hpos_b⟩
        have ha_not : ConnectedComponents.mk a ∉ side A b hb := by
          intro hmem
          have hstep := (side_step A hb ha hne_ν.symm).mp hmem
          exact self_not_mem_side A hb (hbK'.symm ▸ hstep)
        exact side_subset_of_not_mem A ha hb hne_ν (hbK' ▸ partner_mem_side A ha) ha_not hw
      obtain ⟨k', hk', mc', pp', h0', h1', hmem', hinj', hstep'⟩ :=
        ih K' S' hS'_card hK'_mem hpos_mem hclosed'
      let mc : Fin (k' + 1) → Comp A := fun i =>
        if h : i.val = 0 then K else mc' ⟨i.val - 1, by omega⟩
      let pp : Fin k' → A.val.curve.N := fun j =>
        if h : j.val = 0 then a else pp' ⟨j.val - 1, by omega⟩
      have hmc_zero : mc ⟨0, by omega⟩ = K := by simp [mc]
      have hmc_succ : ∀ i : Fin k', mc ⟨i.val + 1, by omega⟩ = mc' i := by
        intro i; simp [mc]
      refine ⟨k' + 1, by omega, mc, pp, hmc_zero, ?_, ?_, ?_, ?_⟩
      · have heq : (⟨k' + 1 - 1, by omega⟩ : Fin (k' + 1)) = ⟨(k' - 1) + 1, by omega⟩ := by
          ext; dsimp; omega
        rw [heq, hmc_succ ⟨k' - 1, by omega⟩, h1']
      · intro i
        by_cases h0 : i.val = 0
        · simp [mc, h0, hKS]
        · have hi : mc i = mc' ⟨i.val - 1, by omega⟩ := by simp [mc, h0]
          rw [hi]
          exact Finset.erase_subset K S (hS'_sub (hmem' ⟨i.val - 1, by omega⟩))
      · intro i₁ i₂ hEq
        by_cases h1 : i₁.val = 0 <;> by_cases h2 : i₂.val = 0
        · exact Fin.ext (h1.trans h2.symm)
        · exfalso
          simp only [mc, h1, h2, ↓reduceDIte] at hEq
          have hmemS' := hmem' ⟨i₂.val - 1, by omega⟩
          rw [← hEq] at hmemS'
          exact (Finset.mem_erase.mp (hS'_sub hmemS')).1 rfl
        · exfalso
          simp only [mc, h1, h2, ↓reduceDIte] at hEq
          have hmemS' := hmem' ⟨i₁.val - 1, by omega⟩
          rw [hEq] at hmemS'
          exact (Finset.mem_erase.mp (hS'_sub hmemS')).1 rfl
        · simp only [mc, h1, h2, ↓reduceDIte] at hEq
          have hfin := hinj' hEq
          have := congrArg Fin.val hfin
          dsimp at this
          exact Fin.ext (by omega)
      · intro j
        by_cases h0 : j.val = 0
        · refine ⟨by simp [pp, h0, ha], ?_, ?_⟩
          · simp only [pp, mc, h0, ↓reduceDIte]; exact haK
          · simp only [pp, h0, ↓reduceDIte]
            exact ((hmc_succ ⟨0, hk'⟩).trans h0').symm
        · have hppj : pp j = pp' ⟨j.val - 1, by omega⟩ := by simp [pp, h0]
          obtain ⟨hbr', hm1', hm2'⟩ := hstep' ⟨j.val - 1, by omega⟩
          refine ⟨by rwa [hppj], ?_, ?_⟩
          · rw [hppj, hm1']
            simp only [mc, h0, ↓reduceDIte]
          · rw [hppj, hm2']
            have h1 : (⟨j.val + 1, by omega⟩ : Fin (k' + 1)) =
                ⟨(j.val - 1 + 1) + 1, by omega⟩ := by ext; dsimp; omega
            rw [h1, hmc_succ ⟨j.val - 1 + 1, by omega⟩]

/-! ### Part A: Uniformization of a rigid genus-0 stable marked curve -/

theorem uniformize_rigid_genus0
    (hTree : TreePresentationAll)
    (r : ℕ) (hr : 0 < r)
    (C_lim : DM.StableMarked 0 (2 + r))
    (hRig : Subsingleton (DM.automorphismGroup (DM.markedRelation 0 (2 + r)) C_lim.val)) :
    ∃ (k : ℕ) (tree : AN.FloerCylinderTree k) (L : FloerAuxMarks tree r),
      L.Rigid ∧
      DM.DMcoarsePoint (DM.markedRelation 0 (2 + r)) L.markedCurve =
        DM.DMcoarsePoint (DM.markedRelation 0 (2 + r)) C_lim := by
  classical
  letI : Fintype (Comp C_lim) := Fintype.ofFinite (Comp C_lim)
  letI : Fintype C_lim.val.curve.nodes := Fintype.ofFinite C_lim.val.curve.nodes
  -- Step 1: Smooth lifts of the two main marks `m0`, `m1`
  let m0 : Fin (2 + r) := finSumFinEquiv (Sum.inl 0)
  let m1 : Fin (2 + r) := finSumFinEquiv (Sum.inl 1)
  have hm01 : m0 ≠ m1 := by
    intro h
    have := finSumFinEquiv.injective h
    exact absurd (Sum.inl.inj this) (by decide)
  let x0 : C_lim.val.curve.N := smoothLift C_lim (C_lim.val.mark_not_mem_nodes m0)
  let x1 : C_lim.val.curve.N := smoothLift C_lim (C_lim.val.mark_not_mem_nodes m1)
  have hx0_ν : C_lim.val.curve.ν x0 = C_lim.val.mark m0 := smoothLift_ν C_lim _
  have hx1_ν : C_lim.val.curve.ν x1 = C_lim.val.mark m1 := smoothLift_ν C_lim _
  have hx0_nb : x0 ∉ C_lim.val.curve.branchPoints := smoothLift_not_branch C_lim _
  have hx1_nb : x1 ∉ C_lim.val.curve.branchPoints := smoothLift_not_branch C_lim _
  have hx01 : x0 ≠ x1 := fun h =>
    hm01 (C_lim.val.legal.1 (hx0_ν.symm.trans ((congrArg C_lim.val.curve.ν h).trans hx1_ν)))
  let K_neg : Comp C_lim := ConnectedComponents.mk x0
  let K_pos : Comp C_lim := ConnectedComponents.mk x1
  -- Step 2: Spine path from `K_neg` to `K_pos`
  obtain ⟨k, hk, mainComp, posPt, hmain0, hmain1, hmain_inj, hspine⟩ :=
    exists_spine C_lim K_neg K_pos
  have posBr : ∀ j : Fin (k - 1), posPt j ∈ C_lim.val.curve.branchPoints :=
    fun j => (hspine j).choose
  have posPt_mk : ∀ j : Fin (k - 1),
      ConnectedComponents.mk (posPt j) = mainComp ⟨j.val, by omega⟩ :=
    fun j => (hspine j).choose_spec.1
  have negPt_mk : ∀ j : Fin (k - 1),
      ConnectedComponents.mk (C_lim.val.curve.partner (posPt j)) = mainComp ⟨j.val + 1, by omega⟩ :=
    fun j => (hspine j).choose_spec.2
  -- Spine nodes are distinct
  have spine_ν_inj : Function.Injective (fun j : Fin (k - 1) => C_lim.val.curve.ν (posPt j)) := by
    intro j₁ j₂ hν
    have hp1 := C_lim.val.curve.paired_partner (posBr j₁)
    rcases C_lim.val.curve.fibre_le_two (posPt j₁) (C_lim.val.curve.partner (posPt j₁))
      (posPt j₂) hp1.2 hν with h1 | h1 | h1
    · exact absurd h1 hp1.1
    · have hmk := (posPt_mk j₁).symm.trans ((congrArg ConnectedComponents.mk h1).trans (posPt_mk j₂))
      have hfin := hmain_inj hmk
      exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) hfin)
    · have hmk := (negPt_mk j₁).symm.trans ((congrArg ConnectedComponents.mk h1).trans (posPt_mk j₂))
      have hfin1 := congrArg Fin.val (hmain_inj hmk)
      dsimp at hfin1
      have hp2 := C_lim.val.curve.paired_partner (posBr j₂)
      have hpart : C_lim.val.curve.partner (posPt j₂) = posPt j₁ := by
        rw [← h1, C_lim.val.curve.partner_partner]
      have hmk2 := (negPt_mk j₂).symm.trans ((congrArg ConnectedComponents.mk hpart).trans (posPt_mk j₁))
      have hfin2 := congrArg Fin.val (hmain_inj hmk2)
      dsimp at hfin2
      omega
  -- Half-trees `S j` and their nesting
  let S : Fin (k - 1) → Set (Comp C_lim) := fun j => side C_lim (posPt j) (posBr j)
  have hmain_mem_S : ∀ (j : Fin (k - 1)) (i : Fin k), mainComp i ∈ S j ↔ j.val < i.val := by
    intro j i
    have hstep_ne : ∀ j' : Fin (k - 1), j' ≠ j →
        (mainComp ⟨j'.val, by omega⟩ ∈ S j ↔ mainComp ⟨j'.val + 1, by omega⟩ ∈ S j) := by
      intro j' hne
      rw [← posPt_mk j', ← negPt_mk j']
      exact side_step C_lim (posBr j) (posBr j') (fun h => hne (spine_ν_inj h))
    have hup : ∀ (d : ℕ) (hd : j.val + 1 + d < k), mainComp ⟨j.val + 1 + d, hd⟩ ∈ S j := by
      intro d
      induction d with
      | zero =>
        intro hd
        have heq : (⟨j.val + 1 + 0, hd⟩ : Fin k) = ⟨j.val + 1, by omega⟩ := by ext; simp
        rw [heq, ← negPt_mk j]
        exact partner_mem_side C_lim (posBr j)
      | succ d ih =>
        intro hd
        have hj' : (⟨j.val + 1 + d, by omega⟩ : Fin (k - 1)) ≠ j := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        exact (hstep_ne ⟨j.val + 1 + d, by omega⟩ hj').mp (ih (by omega))
    have hdown : ∀ (d : ℕ) (hd : d ≤ j.val), mainComp ⟨j.val - d, by omega⟩ ∉ S j := by
      intro d
      induction d with
      | zero =>
        intro _
        have heq : (⟨j.val - 0, by omega⟩ : Fin k) = ⟨j.val, by omega⟩ := by ext; simp
        rw [heq, ← posPt_mk j]
        exact self_not_mem_side C_lim (posBr j)
      | succ d ih =>
        intro hd
        have hj' : (⟨j.val - (d + 1), by omega⟩ : Fin (k - 1)) ≠ j := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        intro hmem
        have hnext := (hstep_ne ⟨j.val - (d + 1), by omega⟩ hj').mp hmem
        have heq : (⟨j.val - (d + 1) + 1, by omega⟩ : Fin k) = ⟨j.val - d, by omega⟩ := by
          ext; dsimp; omega
        rw [heq] at hnext
        exact ih (by omega) hnext
    constructor
    · intro hmem
      by_contra hle
      push_neg at hle
      have heq : i = ⟨j.val - (j.val - i.val), by omega⟩ := by ext; dsimp; omega
      rw [heq] at hmem
      exact hdown (j.val - i.val) (by omega) hmem
    · intro hlt
      have heq : i = ⟨j.val + 1 + (i.val - (j.val + 1)), by omega⟩ := by ext; dsimp; omega
      rw [heq]
      exact hup (i.val - (j.val + 1)) (by omega)
  have hS_anti : ∀ j₁ j₂ : Fin (k - 1), j₁ ≤ j₂ → S j₂ ⊆ S j₁ := by
    intro j₁ j₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact Subset.rfl
    · have hne : C_lim.val.curve.ν (posPt j₂) ≠ C_lim.val.curve.ν (posPt j₁) :=
        fun h => ne_of_gt hlt (spine_ν_inj h)
      have hba : ConnectedComponents.mk (posPt j₂) ∈ S j₁ := by
        rw [posPt_mk j₂, hmain_mem_S]; exact hlt
      have hnot : ConnectedComponents.mk (posPt j₁) ∉ S j₂ := by
        rw [posPt_mk j₁, hmain_mem_S]; exact not_lt.mpr (le_of_lt hlt)
      exact side_subset_of_not_mem C_lim (posBr j₁) (posBr j₂) hne hba hnot
  -- Step 3: Piece assignment `pieceOfComp : Comp C_lim → Fin k`
  let pieceOfComp : Comp C_lim → Fin k := fun w =>
    ⟨(Finset.univ.filter fun j : Fin (k - 1) => w ∈ S j).card, by
      have h := Finset.card_filter_le (Finset.univ : Finset (Fin (k - 1))) (fun j => w ∈ S j)
      simp only [Finset.card_univ, Fintype.card_fin] at h
      omega⟩
  have hmem_S_iff : ∀ (w : Comp C_lim) (j : Fin (k - 1)), w ∈ S j ↔ j.val < (pieceOfComp w).val := by
    intro w j
    have hdc := downward_closed_mem_iff (Finset.univ.filter fun j' : Fin (k - 1) => w ∈ S j')
      (fun a b hab hb => Finset.mem_filter.mpr
        ⟨Finset.mem_univ a, hS_anti a b hab (Finset.mem_filter.mp hb).2⟩) j
    simpa [pieceOfComp] using hdc
  have hpiece_main : ∀ i : Fin k, pieceOfComp (mainComp i) = i := by
    intro i
    ext
    have hfilt : (Finset.univ.filter fun j : Fin (k - 1) => mainComp i ∈ S j) =
        Finset.univ.filter fun j : Fin (k - 1) => j.val < i.val := by
      ext j; simp [hmain_mem_S]
    show (Finset.univ.filter fun j : Fin (k - 1) => mainComp i ∈ S j).card = i.val
    rw [hfilt]
    have hbij : (Finset.univ.filter fun j : Fin (k - 1) => j.val < i.val).card =
        (Finset.range i.val).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro n hn
        rw [Finset.mem_range] at hn
        exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩
    rw [hbij, Finset.card_range]
  -- Partition of nodes into spine nodes and bubble nodes
  let spineNode : Fin (k - 1) → C_lim.val.curve.nodes := fun j =>
    ⟨C_lim.val.curve.ν (posPt j), posPt j, C_lim.val.curve.partner (posPt j),
      (C_lim.val.curve.paired_partner (posBr j)).1, rfl,
      (C_lim.val.curve.paired_partner (posBr j)).2.symm⟩
  have hspineNode_inj : Function.Injective spineNode := fun j₁ j₂ h =>
    spine_ν_inj (congrArg Subtype.val h)
  let E_spine : Finset C_lim.val.curve.nodes := Finset.univ.image spineNode
  let E_bub : Finset C_lim.val.curve.nodes := Finset.univ \ E_spine
  have hE_spine_card : E_spine.card = k - 1 := by
    rw [Finset.card_image_of_injective _ hspineNode_inj, Finset.card_univ, Fintype.card_fin]
  have hE_union : E_bub ∪ E_spine = Finset.univ := by
    ext c; simp [E_bub]
  have hE_disj : Disjoint E_bub E_spine := Finset.sdiff_disjoint
  have hE_bub_card : E_bub.card + (k - 1) = Fintype.card C_lim.val.curve.nodes := by
    have h := Finset.card_union_of_disjoint hE_disj
    rw [hE_union, Finset.card_univ, hE_spine_card] at h
    exact h.symm
  -- Every bubble node stays within a single piece
  have hbub_piece : ∀ c ∈ E_bub, pieceOfComp (nodeEnd0 C_lim c) = pieceOfComp (nodeEnd1 C_lim c) := by
    intro c hc
    have hnot : c ∉ E_spine := (Finset.mem_sdiff.mp hc).2
    ext
    show (Finset.univ.filter fun j : Fin (k - 1) => nodeEnd0 C_lim c ∈ S j).card =
      (Finset.univ.filter fun j : Fin (k - 1) => nodeEnd1 C_lim c ∈ S j).card
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hne : C_lim.val.curve.ν (nodeBranch0 C_lim c) ≠ C_lim.val.curve.ν (posPt j) := by
      intro hν
      apply hnot
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j,
        Subtype.ext (hν.symm.trans (nodeBranch0_ν C_lim c))⟩
    have hbr0 : nodeBranch0 C_lim c ∈ C_lim.val.curve.branchPoints :=
      ⟨nodeBranch1 C_lim c, nodeBranch_paired C_lim c⟩
    have hpart : C_lim.val.curve.partner (nodeBranch0 C_lim c) = nodeBranch1 C_lim c :=
      C_lim.val.curve.partner_eq (nodeBranch_paired C_lim c)
    have hst := side_step C_lim (posBr j) hbr0 hne
    rwa [hpart] at hst
  -- Exact component count of `E_bub` is `k`, so pieces = connected components of `E_bub`
  have hnComp_bub : nComp (nodeEnd0 C_lim) (nodeEnd1 C_lim) E_bub = k := by
    have hcount := (genus0_tree_counts C_lim).2
    have hcomp_card : C_lim.val.curve.numComponents = Fintype.card (Comp C_lim) :=
      Nat.card_eq_fintype_card
    have hnode_card : C_lim.val.curve.numNodes = Fintype.card C_lim.val.curve.nodes := by
      unfold NodalCurve.numNodes
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    have hge := nComp_ge_card_sub (nodeEnd0 C_lim) (nodeEnd1 C_lim) E_bub
    have hle := nComp_le_union_add (nodeEnd0 C_lim) (nodeEnd1 C_lim) E_bub E_spine
    rw [hE_union, hE_spine_card,
      nComp_eq_one_of_connected (nodeEnd0 C_lim) (nodeEnd1 C_lim) Finset.univ
        (dual_connected C_lim)] at hle
    omega
  have hbub_conn_iff : ∀ u v : Comp C_lim,
      (compSetoid (nodeEnd0 C_lim) (nodeEnd1 C_lim) E_bub).r u v ↔
        pieceOfComp u = pieceOfComp v := by
    let Q := Quotient (compSetoid (nodeEnd0 C_lim) (nodeEnd1 C_lim) E_bub)
    haveI : Finite Q := Finite.of_surjective _ Quotient.mk_surjective
    letI : Fintype Q := Fintype.ofFinite Q
    let f : Q → Fin k := Quotient.lift pieceOfComp (fun a b hab => by
      induction hab with
      | rel x y hxy =>
        rcases hxy with ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact hbub_piece c hc
        · exact (hbub_piece c hc).symm
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)
    have hf_surj : Function.Surjective f := fun i =>
      ⟨Quotient.mk _ (mainComp i), hpiece_main i⟩
    have hcardQ : Fintype.card Q = Fintype.card (Fin k) := by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
      exact hnComp_bub
    have hf_inj : Function.Injective f :=
      (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, hcardQ⟩ |>.1
    intro u v
    constructor
    · intro h
      exact congrArg f (Quotient.sound h)
    · intro h
      exact Quotient.exact (hf_inj h)
  -- Step 4: Enumerate components and bubble nodes
  let nBranch : ℕ := Fintype.card (Comp C_lim)
  let eComp : Comp C_lim ≃ Fin nBranch := Fintype.equivFin (Comp C_lim)
  let nBubble : ℕ := E_bub.card
  let eBub : ↥E_bub ≃ Fin nBubble :=
    (Fintype.equivFin ↥E_bub).trans (finCongr (Fintype.card_coe E_bub))
  -- Main endpoints on each main component
  let negBranch : Fin k → C_lim.val.curve.N := fun i =>
    if h : i.val = 0 then x0 else C_lim.val.curve.partner (posPt ⟨i.val - 1, by omega⟩)
  let posBranch : Fin k → C_lim.val.curve.N := fun i =>
    if h : i.val + 1 < k then posPt ⟨i.val, by omega⟩ else x1
  have hnegBranch_mk : ∀ i : Fin k, ConnectedComponents.mk (negBranch i) = mainComp i := by
    intro i
    by_cases h0 : i.val = 0
    · simp only [negBranch, h0, ↓reduceDIte]
      have hi : i = ⟨0, hk⟩ := Fin.ext h0
      rw [hi, hmain0]
    · simp only [negBranch, h0, ↓reduceDIte]
      rw [negPt_mk ⟨i.val - 1, by omega⟩]
      congr 1; ext; dsimp; omega
  have hposBranch_mk : ∀ i : Fin k, ConnectedComponents.mk (posBranch i) = mainComp i := by
    intro i
    by_cases h1 : i.val + 1 < k
    · simp only [posBranch, h1, ↓reduceDIte]
      rw [posPt_mk ⟨i.val, by omega⟩]
    · simp only [posBranch, h1, ↓reduceDIte]
      have hi : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
      rw [hi, hmain1]
  have hneg_ne_pos : ∀ i : Fin k, negBranch i ≠ posBranch i := by
    intro i
    by_cases h0 : i.val = 0 <;> by_cases h1 : i.val + 1 < k
    · dsimp only [negBranch, posBranch]; rw [dif_pos h0, dif_pos h1]
      intro h; exact hx0_nb (h ▸ posBr ⟨i.val, by omega⟩)
    · dsimp only [negBranch, posBranch]; rw [dif_pos h0, dif_neg h1]
      exact hx01
    · dsimp only [negBranch, posBranch]; rw [dif_neg h0, dif_pos h1]
      intro h
      have hpart := congrArg C_lim.val.curve.partner h
      rw [C_lim.val.curve.partner_partner] at hpart
      have hmk := congrArg ConnectedComponents.mk hpart
      rw [posPt_mk ⟨i.val - 1, by omega⟩, negPt_mk ⟨i.val, by omega⟩] at hmk
      have hfin := congrArg Fin.val (hmain_inj hmk)
      dsimp at hfin; omega
    · dsimp only [negBranch, posBranch]; rw [dif_neg h0, dif_neg h1]
      intro h
      have hbr : C_lim.val.curve.partner (posPt ⟨i.val - 1, by omega⟩) ∈
          C_lim.val.curve.branchPoints :=
        ⟨posPt ⟨i.val - 1, by omega⟩, (C_lim.val.curve.paired_partner (posBr _)).symm⟩
      exact hx1_nb (h ▸ hbr)
  -- Step 5: Uniformize each component to `RiemannSphere`, normalizing main branches to `0, ∞`
  let φ_raw : ∀ K : Comp C_lim, ↥(compOpen C_lim K) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere :=
    fun K => (component_biholo_sphere C_lim K).some
  let φ : ∀ K : Comp C_lim, ↥(compOpen C_lim K) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere := fun K =>
    if h : ∃ i : Fin k, mainComp i = K then
      let i := h.choose
      have hi : mainComp i = K := h.choose_spec
      let a : AN.RiemannSphere := φ_raw K ⟨negBranch i, (hnegBranch_mk i).trans hi⟩
      let b : AN.RiemannSphere := φ_raw K ⟨posBranch i, (hposBranch_mk i).trans hi⟩
      have hab : a ≠ b := fun heq =>
        hneg_ne_pos i (congrArg Subtype.val ((φ_raw K).injective heq))
      (φ_raw K).trans (sphere_move_two a b hab).choose
    else φ_raw K
  have hφ_neg : ∀ i : Fin k,
      φ (mainComp i) ⟨negBranch i, hnegBranch_mk i⟩ = OnePoint.some 0 := by
    intro i
    have hex : ∃ j : Fin k, mainComp j = mainComp i := ⟨i, rfl⟩
    have hj : hex.choose = i := hmain_inj hex.choose_spec
    simp only [φ, dif_pos hex]
    have hsp := (sphere_move_two
      (φ_raw (mainComp i) ⟨negBranch hex.choose, (hnegBranch_mk hex.choose).trans hex.choose_spec⟩)
      (φ_raw (mainComp i) ⟨posBranch hex.choose, (hposBranch_mk hex.choose).trans hex.choose_spec⟩)
      (fun heq => hneg_ne_pos hex.choose (congrArg Subtype.val ((φ_raw _).injective heq)))).choose_spec.1
    have hsub : (⟨negBranch i, hnegBranch_mk i⟩ : ↥(compOpen C_lim (mainComp i))) =
        ⟨negBranch hex.choose, (hnegBranch_mk hex.choose).trans hex.choose_spec⟩ :=
      Subtype.ext (congrArg negBranch hj.symm)
    rw [hsub]
    exact hsp
  have hφ_pos : ∀ i : Fin k,
      φ (mainComp i) ⟨posBranch i, hposBranch_mk i⟩ = OnePoint.infty := by
    intro i
    have hex : ∃ j : Fin k, mainComp j = mainComp i := ⟨i, rfl⟩
    have hj : hex.choose = i := hmain_inj hex.choose_spec
    simp only [φ, dif_pos hex]
    have hsp := (sphere_move_two
      (φ_raw (mainComp i) ⟨negBranch hex.choose, (hnegBranch_mk hex.choose).trans hex.choose_spec⟩)
      (φ_raw (mainComp i) ⟨posBranch hex.choose, (hposBranch_mk hex.choose).trans hex.choose_spec⟩)
      (fun heq => hneg_ne_pos hex.choose (congrArg Subtype.val ((φ_raw _).injective heq)))).choose_spec.2
    have hsub : (⟨posBranch i, hposBranch_mk i⟩ : ↥(compOpen C_lim (mainComp i))) =
        ⟨posBranch hex.choose, (hposBranch_mk hex.choose).trans hex.choose_spec⟩ :=
      Subtype.ext (congrArg posBranch hj.symm)
    rw [hsub]
    exact hsp
  have hφ_eq : ∀ {K₁ K₂ : Comp C_lim} (h : K₁ = K₂) (y : C_lim.val.curve.N)
      (hy1 : y ∈ compOpen C_lim K₁) (hy2 : y ∈ compOpen C_lim K₂),
      φ K₁ ⟨y, hy1⟩ = φ K₂ ⟨y, hy2⟩ := by
    rintro K _ rfl y hy1 hy2; rfl
  -- Normalization bijection `Φ_N : C_lim.val.curve.N ≃ Fin nBranch × RiemannSphere`
  let Φ_N : C_lim.val.curve.N ≃ Fin nBranch × AN.RiemannSphere :=
    { toFun := fun x => (eComp (ConnectedComponents.mk x), φ (ConnectedComponents.mk x) ⟨x, rfl⟩)
      invFun := fun p => ((φ (eComp.symm p.1)).symm p.2).1
      left_inv := fun x => by
        have hleft : ∀ (K : Comp C_lim) (hK : K = ConnectedComponents.mk x),
            ((φ K).symm (φ (ConnectedComponents.mk x) ⟨x, rfl⟩)).1 = x := by
          rintro _ rfl; simp
        exact hleft _ (eComp.symm_apply_apply _)
      right_inv := fun ⟨c, z⟩ => by
        let x := (φ (eComp.symm c)).symm z
        have hx : ConnectedComponents.mk x.1 = eComp.symm c := x.2
        refine Prod.ext ?_ ?_
        · dsimp; rw [hx, eComp.apply_symm_apply]
        · dsimp
          rw [hφ_eq hx x.1 rfl x.2]
          exact (φ (eComp.symm c)).apply_symm_apply z }
  -- Step 6: Build `tree : AN.FloerCylinderTree k`
  let pieceOf : Fin nBranch → Fin k := fun c => pieceOfComp (eComp.symm c)
  let main : Fin k → Fin nBranch := fun i => eComp (mainComp i)
  let bubbleNode : Fin nBubble → Fin 2 → Fin nBranch × AN.RiemannSphere := fun n s =>
    let c := (eBub.symm n).1
    if s = 0 then Φ_N (nodeBranch0 C_lim c) else Φ_N (nodeBranch1 C_lim c)
  have hbub_node_piece : ∀ n : Fin nBubble, pieceOf (bubbleNode n 0).1 = pieceOf (bubbleNode n 1).1 := by
    intro n
    simp only [bubbleNode, pieceOf, Φ_N, Equiv.coe_fn_mk, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, eComp.symm_apply_apply]
    exact hbub_piece (eBub.symm n).1 (eBub.symm n).2
  have hbub_node_inj : Function.Injective (fun x : Fin nBubble × Fin 2 => bubbleNode x.1 x.2) := by
    rintro ⟨n₁, s₁⟩ ⟨n₂, s₂⟩ hEq
    have hpt : (if s₁ = 0 then nodeBranch0 C_lim (eBub.symm n₁).1 else nodeBranch1 C_lim (eBub.symm n₁).1) =
        (if s₂ = 0 then nodeBranch0 C_lim (eBub.symm n₂).1 else nodeBranch1 C_lim (eBub.symm n₂).1) := by
      apply Φ_N.injective
      simpa only [bubbleNode, apply_ite Φ_N] using hEq
    have hs : ∀ s : Fin 2, s = 0 ∨ s = 1 := fun s => by fin_cases s <;> simp
    have hν : (eBub.symm n₁).1.1 = (eBub.symm n₂).1.1 := by
      have h := congrArg C_lim.val.curve.ν hpt
      rcases hs s₁ with rfl | rfl <;> rcases hs s₂ with rfl | rfl <;>
        simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
          nodeBranch0_ν, nodeBranch1_ν] at h <;> exact h
    have hn : n₁ = n₂ := eBub.symm.injective (Subtype.ext (Subtype.ext hν))
    subst hn
    ext
    · rfl
    · rcases hs s₁ with rfl | rfl <;> rcases hs s₂ with rfl | rfl
      · rfl
      · simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at hpt
        exact absurd hpt (nodeBranch_ne C_lim _)
      · simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at hpt
        exact absurd hpt.symm (nodeBranch_ne C_lim _)
      · rfl
  have hends_ne_bub : ∀ (i : Fin k) (n : Fin nBubble) (s : Fin 2),
      (main i, (OnePoint.some 0 : AN.RiemannSphere)) ≠ bubbleNode n s ∧
      (main i, (OnePoint.infty : AN.RiemannSphere)) ≠ bubbleNode n s := by
    intro i n s
    have hs : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    have hneg_eq : (main i, (OnePoint.some 0 : AN.RiemannSphere)) = Φ_N (negBranch i) := by
      refine Prod.ext (congrArg eComp (hnegBranch_mk i).symm) ?_
      exact (hφ_neg i).symm.trans (hφ_eq (hnegBranch_mk i).symm (negBranch i) (hnegBranch_mk i) rfl)
    have hpos_eq : (main i, (OnePoint.infty : AN.RiemannSphere)) = Φ_N (posBranch i) := by
      refine Prod.ext (congrArg eComp (hposBranch_mk i).symm) ?_
      exact (hφ_pos i).symm.trans (hφ_eq (hposBranch_mk i).symm (posBranch i) (hposBranch_mk i) rfl)
    have hnot : (eBub.symm n).1 ∉ E_spine := (Finset.mem_sdiff.mp (eBub.symm n).2).2
    constructor
    · intro h
      rw [hneg_eq] at h
      have hpt := Φ_N.injective (by simpa only [bubbleNode, ← apply_ite Φ_N] using h)
      by_cases h0 : i.val = 0
      · simp only [negBranch, h0, ↓reduceDIte] at hpt
        have hbr : x0 ∈ C_lim.val.curve.branchPoints := by
          rw [hpt]; rcases hs with rfl | rfl
          · exact ⟨nodeBranch1 C_lim _, nodeBranch_paired C_lim _⟩
          · exact ⟨nodeBranch0 C_lim _, (nodeBranch_paired C_lim _).symm⟩
        exact hx0_nb hbr
      · simp only [negBranch, h0, ↓reduceDIte] at hpt
        have hν := congrArg C_lim.val.curve.ν hpt
        rw [(C_lim.val.curve.paired_partner (posBr ⟨i.val - 1, by omega⟩)).2.symm] at hν
        have hν' : C_lim.val.curve.ν (posPt ⟨i.val - 1, by omega⟩) = (eBub.symm n).1.1 := by
          rcases hs with rfl | rfl <;>
            simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
              nodeBranch0_ν, nodeBranch1_ν] at hν <;> exact hν
        exact hnot (Finset.mem_image.mpr ⟨⟨i.val - 1, by omega⟩, Finset.mem_univ _, Subtype.ext hν'⟩)
    · intro h
      rw [hpos_eq] at h
      have hpt := Φ_N.injective (by simpa only [bubbleNode, ← apply_ite Φ_N] using h)
      by_cases h1 : i.val + 1 < k
      · simp only [posBranch, h1, ↓reduceDIte] at hpt
        have hν := congrArg C_lim.val.curve.ν hpt
        have hν' : C_lim.val.curve.ν (posPt ⟨i.val, by omega⟩) = (eBub.symm n).1.1 := by
          rcases hs with rfl | rfl <;>
            simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
              nodeBranch0_ν, nodeBranch1_ν] at hν <;> exact hν
        exact hnot (Finset.mem_image.mpr ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Subtype.ext hν'⟩)
      · simp only [posBranch, h1, ↓reduceDIte] at hpt
        have hbr : x1 ∈ C_lim.val.curve.branchPoints := by
          rw [hpt]; rcases hs with rfl | rfl
          · exact ⟨nodeBranch1 C_lim _, nodeBranch_paired C_lim _⟩
          · exact ⟨nodeBranch0 C_lim _, (nodeBranch_paired C_lim _).symm⟩
        exact hx1_nb hbr
  -- `piece_connected`
  have hpiece_conn : ∀ i : Fin k,
      ((AN.nodeAdjacency bubbleNode).induce {c | pieceOf c = i}).Connected := by
    intro i
    refine (SimpleGraph.connected_iff _).mpr ⟨?_, ⟨⟨main i, by
      show pieceOfComp (eComp.symm (eComp (mainComp i))) = i
      rw [eComp.symm_apply_apply, hpiece_main]⟩⟩⟩
    rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
    have hrel : (compSetoid (nodeEnd0 C_lim) (nodeEnd1 C_lim) E_bub).r
        (eComp.symm c₁) (eComp.symm c₂) :=
      (hbub_conn_iff _ _).mpr (hc₁.trans hc₂.symm)
    suffices ∀ u v : Comp C_lim,
        (compSetoid (nodeEnd0 C_lim) (nodeEnd1 C_lim) E_bub).r u v →
        ∀ (hu : pieceOf (eComp u) = i) (hv : pieceOf (eComp v) = i),
        ((AN.nodeAdjacency bubbleNode).induce {c | pieceOf c = i}).Reachable
          ⟨eComp u, hu⟩ ⟨eComp v, hv⟩ by
      have h := this (eComp.symm c₁) (eComp.symm c₂) hrel
        (by simpa [eComp.apply_symm_apply] using hc₁)
        (by simpa [eComp.apply_symm_apply] using hc₂)
      simpa only [eComp.apply_symm_apply] using h
    intro u v huv
    induction huv with
    | rel a b hab =>
      intro ha hb
      rcases hab with ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · refine SimpleGraph.Adj.reachable ?_
        have hne : nodeEnd0 C_lim c ≠ nodeEnd1 C_lim c :=
          paired_ne_comp C_lim (nodeBranch_paired C_lim c)
        refine ⟨fun h => hne (eComp.injective h), Or.inl ⟨eBub ⟨c, hc⟩, ?_, ?_⟩⟩
        · simp [bubbleNode, Φ_N, eBub.symm_apply_apply]; rfl
        · simp [bubbleNode, Φ_N, eBub.symm_apply_apply]; rfl
      · refine SimpleGraph.Adj.reachable ?_
        have hne : nodeEnd1 C_lim c ≠ nodeEnd0 C_lim c :=
          (paired_ne_comp C_lim (nodeBranch_paired C_lim c)).symm
        refine ⟨fun h => hne (eComp.injective h), Or.inr ⟨eBub ⟨c, hc⟩, ?_, ?_⟩⟩
        · simp [bubbleNode, Φ_N, eBub.symm_apply_apply]; rfl
        · simp [bubbleNode, Φ_N, eBub.symm_apply_apply]; rfl
    | refl _ => intro hu hv; exact SimpleGraph.Reachable.refl _
    | symm _ _ _ ih => intro hu hv; exact (ih hv hu).symm
    | trans a b c hab _ ih1 ih2 =>
      intro ha hc
      have hb : pieceOf (eComp b) = i := by
        show pieceOfComp (eComp.symm (eComp b)) = i
        rw [eComp.symm_apply_apply, ← (hbub_conn_iff a b).mp hab]
        simpa [pieceOf, eComp.symm_apply_apply] using ha
      exact (ih1 ha hb).trans (ih2 hb hc)
  -- `piece_card`
  have hpiece_card : ∀ i : Fin k,
      (Finset.univ.filter fun n : Fin nBubble => pieceOf (bubbleNode n 0).1 = i).card + 1 =
        (Finset.univ.filter fun c : Fin nBranch => pieceOf c = i).card := by
    let V_i : Fin k → Finset (Fin nBranch) := fun i =>
      Finset.univ.filter fun c : Fin nBranch => pieceOf c = i
    let E_i : Fin k → Finset (Fin nBubble) := fun i =>
      Finset.univ.filter fun n : Fin nBubble => pieceOf (bubbleNode n 0).1 = i
    have hle_i : ∀ i : Fin k, (V_i i).card ≤ (E_i i).card + 1 := by
      intro i
      let u_i : ↥(E_i i) → ↥(V_i i) := fun n =>
        ⟨(bubbleNode n.1 0).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp n.2).2⟩⟩
      let v_i : ↥(E_i i) → ↥(V_i i) := fun n =>
        ⟨(bubbleNode n.1 1).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hbub_node_piece n.1).symm.trans (Finset.mem_filter.mp n.2).2⟩⟩
      have hconn_i : ∀ x y : ↥(V_i i), (compSetoid u_i v_i Finset.univ).r x y := by
        intro x y
        have hx : pieceOf x.1 = i := (Finset.mem_filter.mp x.2).2
        have hy : pieceOf y.1 = i := (Finset.mem_filter.mp y.2).2
        obtain ⟨p⟩ := (hpiece_conn i).preconnected ⟨x.1, hx⟩ ⟨y.1, hy⟩
        suffices ∀ (a b : {c : Fin nBranch // pieceOf c = i}),
            ((AN.nodeAdjacency bubbleNode).induce {c | pieceOf c = i}).Walk a b →
            (compSetoid u_i v_i Finset.univ).r
              ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩
              ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩⟩ from this _ _ p
        intro a b w
        induction w with
        | nil => exact Relation.EqvGen.refl _
        | @cons a b c hab _ ih =>
          refine Relation.EqvGen.trans _ _ _ ?_ ih
          rcases hab.2 with ⟨n, h0, h1⟩ | ⟨n, h0, h1⟩
          · have hn : n ∈ E_i i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0.symm ▸ a.2⟩
            exact Relation.EqvGen.rel _ _ ⟨⟨n, hn⟩, Finset.mem_univ _,
              Or.inl ⟨Subtype.ext h0, Subtype.ext h1⟩⟩
          · have hn : n ∈ E_i i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0.symm ▸ b.2⟩
            exact Relation.EqvGen.rel _ _ ⟨⟨n, hn⟩, Finset.mem_univ _,
              Or.inr ⟨Subtype.ext h0, Subtype.ext h1⟩⟩
      haveI : Nonempty ↥(V_i i) := ⟨⟨main i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        show pieceOfComp (eComp.symm (eComp (mainComp i))) = i
        rw [eComp.symm_apply_apply, hpiece_main]⟩⟩⟩
      have hge := nComp_ge_card_sub u_i v_i Finset.univ
      rw [nComp_eq_one_of_connected u_i v_i Finset.univ hconn_i,
        Finset.card_univ, Fintype.card_coe, Fintype.card_coe] at hge
      omega
    have hsumV : ∑ i : Fin k, (V_i i).card = nBranch := by
      have h := Finset.card_eq_sum_card_fiberwise (f := pieceOf)
        (s := (Finset.univ : Finset (Fin nBranch))) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      simpa [V_i, nBranch] using h.symm
    have hsumE : ∑ i : Fin k, (E_i i).card = nBubble := by
      have h := Finset.card_eq_sum_card_fiberwise (f := fun n : Fin nBubble => pieceOf (bubbleNode n 0).1)
        (s := (Finset.univ : Finset (Fin nBubble))) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      simpa [E_i, nBubble] using h.symm
    have hsum_eq : ∑ i : Fin k, (V_i i).card = ∑ i : Fin k, ((E_i i).card + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, hsumV, hsumE]
      have hcount := (genus0_tree_counts C_lim).2
      have hcomp_card : C_lim.val.curve.numComponents = nBranch := Nat.card_eq_fintype_card
      have hnode_card : C_lim.val.curve.numNodes = Fintype.card C_lim.val.curve.nodes := by
        unfold NodalCurve.numNodes
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      omega
    intro i
    by_contra hne
    have hlt : (V_i i).card < (E_i i).card + 1 := lt_of_le_of_ne (hle_i i) (Ne.symm hne)
    have hsum_lt : ∑ j : Fin k, (V_i j).card < ∑ j : Fin k, ((E_i j).card + 1) :=
      Finset.sum_lt_sum (fun j _ => hle_i j) ⟨i, Finset.mem_univ i, hlt⟩
    omega
  -- Cylinder coordinate map on each piece
  let cyl : Fin k → Fin nBranch → AN.RiemannSphere → AN.Cylinder := fun i c x =>
    if c = main i then AN.Cylinder.ofC (AN.RiemannSphere.toC x)
    else
      let K := eComp.symm c
      let x0K : C_lim.val.curve.N := (Quotient.exists_rep K).choose
      AN.Cylinder.ofC (AN.RiemannSphere.toC (φ (mainComp i) (dirNorm C_lim (mainComp i) x0K)))
  have hcyl_bubble_eq : ∀ (i : Fin k) (x : C_lim.val.curve.N)
      (hne : eComp (ConnectedComponents.mk x) ≠ main i),
      cyl i (eComp (ConnectedComponents.mk x)) (φ (ConnectedComponents.mk x) ⟨x, rfl⟩) =
        AN.Cylinder.ofC (AN.RiemannSphere.toC (φ (mainComp i) (dirNorm C_lim (mainComp i) x))) := by
    intro i x hne
    simp only [cyl, if_neg hne]
    congr 3
    have hrep : ConnectedComponents.mk (Quotient.exists_rep (eComp.symm (eComp (ConnectedComponents.mk x)))).choose =
        ConnectedComponents.mk x := by
      rw [eComp.symm_apply_apply]
      exact (Quotient.exists_rep (ConnectedComponents.mk x)).choose_spec
    have hneK : ConnectedComponents.mk x ≠ mainComp i := fun h => hne (congrArg eComp h)
    obtain ⟨ha, haK, hxs⟩ := dirNorm_of_ne C_lim hneK
    have h1 := dirNorm_eq_of_side C_lim ha haK (hrep.symm ▸ hxs)
    exact Subtype.ext h1
  let tree : AN.FloerCylinderTree k :=
    { one_le := hk
      nBranch := nBranch
      nBubble := nBubble
      pieceOf := pieceOf
      main := main
      main_piece := fun i => by
        show pieceOfComp (eComp.symm (eComp (mainComp i))) = i
        rw [eComp.symm_apply_apply, hpiece_main]
      negEnd := fun _ => OnePoint.some 0
      posEnd := fun _ => OnePoint.infty
      negEnd_ne_posEnd := fun _ => (OnePoint.infty_ne_coe 0).symm
      bubbleNode := bubbleNode
      bubbleNode_piece := hbub_node_piece
      bubbleNode_injective := hbub_node_inj
      ends_ne_bubbleNode := hends_ne_bub
      piece_connected := hpiece_conn
      piece_card := hpiece_card
      cylinder := cyl
      cylinder_holomorphic := by
        intro i c _
        by_cases hc : c = main i
        · simp only [AN.cylinderDomain, cyl, if_pos hc]
          have hchart : chartAt ℂ (OnePoint.some (0 : ℂ) : AN.RiemannSphere) = AN.RiemannSphere.chart0 := by
            show (if (OnePoint.some (0 : ℂ) : AN.RiemannSphere) = OnePoint.infty then
              AN.RiemannSphere.chartInf else AN.RiemannSphere.chart0) = _
            rw [if_neg (OnePoint.coe_ne_infty 0)]
          have h1 := (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (n := 1)
            (x := (OnePoint.some (0 : ℂ) : AN.RiemannSphere))).mdifferentiableOn le_rfl
          rw [hchart] at h1
          have h2 : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun x : AN.RiemannSphere => AN.RiemannSphere.toC x)
              {OnePoint.some (0 : ℂ), OnePoint.infty}ᶜ := by
            refine h1.mono fun x hx => ?_
            rw [AN.RiemannSphere.mem_chart0_source]
            exact fun h => hx (Or.inr h)
          have heq : ∀ y ∈ ({OnePoint.some (0 : ℂ), OnePoint.infty}ᶜ : Set AN.RiemannSphere),
              (AN.Cylinder.ofC (AN.RiemannSphere.toC y)).coord = AN.RiemannSphere.toC y := by
            intro y hy
            exact AN.Cylinder.coord_ofC (AN.RiemannSphere.toC_ne_zero (fun h => hy (Or.inl h)) (fun h => hy (Or.inr h)))
          intro x hx
          exact (h2 x hx).congr heq (heq x hx)
        · simp only [AN.cylinderDomain, cyl, if_neg hc]
          exact mdifferentiableOn_const
      cylinder_node := by
        intro n
        let c := (eBub.symm n).1
        let i := pieceOf (bubbleNode n 0).1
        have h0_eq : bubbleNode n 0 = Φ_N (nodeBranch0 C_lim c) := by simp [bubbleNode, c]
        have h1_eq : bubbleNode n 1 = Φ_N (nodeBranch1 C_lim c) := by
          simp [bubbleNode, c, show (1 : Fin 2) ≠ 0 by decide]
        have hν_eq : C_lim.val.curve.ν (nodeBranch0 C_lim c) = C_lim.val.curve.ν (nodeBranch1 C_lim c) :=
          (nodeBranch_paired C_lim c).2
        have hdir : dirNorm C_lim (mainComp i) (nodeBranch0 C_lim c) =
            dirNorm C_lim (mainComp i) (nodeBranch1 C_lim c) :=
          dirNorm_eq_of_ν_eq C_lim (mainComp i) hν_eq
        change cyl i (bubbleNode n 0).1 (bubbleNode n 0).2 =
          cyl i (bubbleNode n 1).1 (bubbleNode n 1).2
        rw [h0_eq, h1_eq]
        have hne_both : ∀ x : C_lim.val.curve.N,
            cyl i (Φ_N x).1 (Φ_N x).2 =
              AN.Cylinder.ofC (AN.RiemannSphere.toC (φ (mainComp i) (dirNorm C_lim (mainComp i) x))) := by
          intro x
          by_cases hxm : eComp (ConnectedComponents.mk x) = main i
          · have hmk : ConnectedComponents.mk x = mainComp i := eComp.injective hxm
            show cyl i (eComp (ConnectedComponents.mk x)) (φ (ConnectedComponents.mk x) ⟨x, rfl⟩) = _
            simp only [cyl, if_pos hxm]
            congr 2
            have hd : dirNorm C_lim (mainComp i) x = ⟨x, hmk⟩ := Subtype.ext (dirNorm_of_mem C_lim hmk)
            rw [hd]
            exact hφ_eq hmk x rfl hmk
          · exact hcyl_bubble_eq i x hxm
        rw [hne_both (nodeBranch0 C_lim c), hne_both (nodeBranch1 C_lim c), hdir]
      cylinder_main_bijective := by
        intro i
        simp only [cyl, ↓reduceIte]
        constructor
        · rintro ⟨x, hx0, hxinf⟩ ⟨y, hy0, hyinf⟩ h
          have h' := congrArg AN.Cylinder.coord h
          simp only at h'
          rw [AN.Cylinder.coord_ofC (AN.RiemannSphere.toC_ne_zero hx0 hxinf),
            AN.Cylinder.coord_ofC (AN.RiemannSphere.toC_ne_zero hy0 hyinf)] at h'
          exact Subtype.ext (AN.RiemannSphere.eq_of_toC_eq hxinf hyinf h')
        · intro p
          refine ⟨⟨OnePoint.some p.coord, ?_, OnePoint.coe_ne_infty _⟩, ?_⟩
          · exact fun h => AN.Cylinder.coord_ne_zero p (OnePoint.coe_injective h)
          · exact AN.Cylinder.ofC_coord p
      cylinder_tendsto_neg := by
        intro i
        simp only [cyl, ↓reduceIte]
        have hinf : ∀ᶠ x in 𝓝[≠] (OnePoint.some (0 : ℂ) : AN.RiemannSphere), x ≠ OnePoint.infty :=
          mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds (OnePoint.coe_ne_infty 0))
        have hcont : ContinuousAt AN.RiemannSphere.toC (OnePoint.some (0 : ℂ)) :=
          OnePoint.continuousAt_coe.mpr continuousAt_id
        have h1 : Tendsto (fun x : AN.RiemannSphere => ‖AN.RiemannSphere.toC x‖)
            (𝓝[≠] (OnePoint.some (0 : ℂ) : AN.RiemannSphere)) (𝓝[≠] 0) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · have h0 : ‖AN.RiemannSphere.toC (OnePoint.some (0 : ℂ))‖ = 0 := norm_zero
            rw [← h0]
            exact (continuous_norm.continuousAt.comp hcont).tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [hinf, self_mem_nhdsWithin] with x hx1 hx2
            exact norm_ne_zero_iff.mpr (AN.RiemannSphere.toC_ne_zero hx2 hx1)
        exact Real.tendsto_log_nhdsWithin_zero.comp h1
      cylinder_tendsto_pos := by
        intro i
        simp only [cyl, ↓reduceIte]
        show Tendsto (fun x : AN.RiemannSphere => Real.log ‖AN.RiemannSphere.toC x‖)
          (𝓝[≠] (OnePoint.infty : AN.RiemannSphere)) atTop
        rw [OnePoint.nhdsWithin_compl_infty_eq, tendsto_map'_iff, coclosedCompact_eq_cocompact]
        exact Real.tendsto_log_atTop.comp tendsto_norm_cocompact_atTop }
  -- Step 7: Obtain presentation `P : FloerCurvePresentation tree` and build `Iso`
  obtain ⟨⟨P⟩, _⟩ := hTree k tree
  -- `Φ_N` matches the equivalence relations of `C_lim.val.curve.ν` and `tree.curveMk`
  have hΦ_neg_eq : ∀ i : Fin k, Φ_N (negBranch i) = tree.negPoint i := fun i =>
    Prod.ext (congrArg eComp (hnegBranch_mk i))
      ((hφ_eq (hnegBranch_mk i) (negBranch i) rfl (hnegBranch_mk i)).trans (hφ_neg i))
  have hΦ_pos_eq : ∀ i : Fin k, Φ_N (posBranch i) = tree.posPoint i := fun i =>
    Prod.ext (congrArg eComp (hposBranch_mk i))
      ((hφ_eq (hposBranch_mk i) (posBranch i) rfl (hposBranch_mk i)).trans (hφ_pos i))
  have hν_iff_mk : ∀ a b : C_lim.val.curve.N,
      C_lim.val.curve.ν a = C_lim.val.curve.ν b ↔ tree.curveMk (Φ_N a) = tree.curveMk (Φ_N b) := by
    intro a b
    constructor
    · intro hν
      by_cases hab : a = b
      · rw [hab]
      let c : C_lim.val.curve.nodes := ⟨C_lim.val.curve.ν a, a, b, hab, rfl, hν.symm⟩
      by_cases hc : c ∈ E_spine
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hc
        have hνj : C_lim.val.curve.ν (posPt j) = C_lim.val.curve.ν a := congrArg Subtype.val hj
        have hpj := C_lim.val.curve.paired_partner (posBr j)
        have hpair : (a = posPt j ∧ b = C_lim.val.curve.partner (posPt j)) ∨
            (a = C_lim.val.curve.partner (posPt j) ∧ b = posPt j) := by
          rcases C_lim.val.curve.fibre_le_two (posPt j) (C_lim.val.curve.partner (posPt j)) a
            hpj.2 hνj with h1 | h1 | h1
          · exact absurd h1 hpj.1
          · left
            refine ⟨h1.symm, ?_⟩
            exact (hpj.unique (h1 ▸ ⟨hab, hν⟩)).symm
          · right
            refine ⟨h1.symm, ?_⟩
            exact (hpj.symm.unique (h1 ▸ ⟨hab, hν⟩)).symm
        have hpos_j : posBranch ⟨j.val, by omega⟩ = posPt j := by
          simp only [posBranch, show j.val + 1 < k by omega, ↓reduceDIte]
        have hneg_j : negBranch ⟨j.val + 1, by omega⟩ = C_lim.val.curve.partner (posPt j) := by
          simp only [negBranch, show ¬(j.val + 1 = 0) by omega, ↓reduceDIte]
          congr 1
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [← hneg_j, ← hpos_j, hΦ_pos_eq, hΦ_neg_eq]
          exact tree.curveMk_posPoint_eq_negPoint ⟨j.val, by omega⟩ (by dsimp; omega)
        · rw [← hneg_j, ← hpos_j, hΦ_pos_eq, hΦ_neg_eq]
          exact (tree.curveMk_posPoint_eq_negPoint ⟨j.val, by omega⟩ (by dsimp; omega)).symm
      · have hcb : c ∈ E_bub := Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩
        let nd : Fin nBubble := eBub ⟨c, hcb⟩
        have hpair : (a = nodeBranch0 C_lim c ∧ b = nodeBranch1 C_lim c) ∨
            (a = nodeBranch1 C_lim c ∧ b = nodeBranch0 C_lim c) := by
          rcases C_lim.val.curve.fibre_le_two (nodeBranch0 C_lim c) (nodeBranch1 C_lim c) a
            (nodeBranch_paired C_lim c).2 (nodeBranch0_ν C_lim c) with h1 | h1 | h1
          · exact absurd h1 (nodeBranch_ne C_lim c)
          · left
            refine ⟨h1.symm, ((nodeBranch_paired C_lim c).unique (h1 ▸ ⟨hab, hν⟩)).symm⟩
          · right
            refine ⟨h1.symm, ((nodeBranch_paired C_lim c).symm.unique (h1 ▸ ⟨hab, hν⟩)).symm⟩
        have hb0 : tree.bubbleNode nd 0 = Φ_N (nodeBranch0 C_lim c) := by
          change bubbleNode nd 0 = _
          simp only [bubbleNode, ↓reduceIte, nd, Equiv.symm_apply_apply]
        have hb1 : tree.bubbleNode nd 1 = Φ_N (nodeBranch1 C_lim c) := by
          change bubbleNode nd 1 = _
          simp only [bubbleNode, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, nd, Equiv.symm_apply_apply]
        rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [ha, hb, ← hb0, ← hb1]; exact (tree.curveMk_bubbleNode nd 1).symm
        · rw [ha, hb, ← hb0, ← hb1]; exact tree.curveMk_bubbleNode nd 1
    · intro hmk
      rcases (curveMk_eq_iff tree _ _).mp hmk with heq | hrel | hrel
      · rw [Φ_N.injective heq]
      · rcases hrel with ⟨nd, h0, h1⟩ | ⟨j, hj, h0, h1⟩
        · have hb0' : tree.bubbleNode nd 0 = Φ_N (nodeBranch0 C_lim (eBub.symm nd).1) := by
            change bubbleNode nd 0 = _; simp only [bubbleNode, ↓reduceIte]
          have hb1' : tree.bubbleNode nd 1 = Φ_N (nodeBranch1 C_lim (eBub.symm nd).1) := by
            change bubbleNode nd 1 = _
            simp only [bubbleNode, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
          have ha : a = nodeBranch0 C_lim (eBub.symm nd).1 := Φ_N.injective (h0.trans hb0')
          have hb : b = nodeBranch1 C_lim (eBub.symm nd).1 := Φ_N.injective (h1.trans hb1')
          rw [ha, hb]; exact (nodeBranch_paired C_lim _).2
        · have ha : a = posBranch j := Φ_N.injective (h0.trans (hΦ_pos_eq j).symm)
          have hb : b = negBranch ⟨j.val + 1, hj⟩ := Φ_N.injective (h1.trans (hΦ_neg_eq _).symm)
          rw [ha, hb]
          simp only [posBranch, negBranch, hj, show ¬(j.val + 1 = 0) by omega, ↓reduceDIte]
          exact (C_lim.val.curve.paired_partner (posBr ⟨j.val, by omega⟩)).2
      · rcases hrel with ⟨nd, h0, h1⟩ | ⟨j, hj, h0, h1⟩
        · have hb0' : tree.bubbleNode nd 0 = Φ_N (nodeBranch0 C_lim (eBub.symm nd).1) := by
            change bubbleNode nd 0 = _; simp only [bubbleNode, ↓reduceIte]
          have hb1' : tree.bubbleNode nd 1 = Φ_N (nodeBranch1 C_lim (eBub.symm nd).1) := by
            change bubbleNode nd 1 = _
            simp only [bubbleNode, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
          have hb : b = nodeBranch0 C_lim (eBub.symm nd).1 := Φ_N.injective (h0.trans hb0')
          have ha : a = nodeBranch1 C_lim (eBub.symm nd).1 := Φ_N.injective (h1.trans hb1')
          rw [ha, hb]; exact (nodeBranch_paired C_lim _).2.symm
        · have hb : b = posBranch j := Φ_N.injective (h0.trans (hΦ_pos_eq j).symm)
          have ha : a = negBranch ⟨j.val + 1, hj⟩ := Φ_N.injective (h1.trans (hΦ_neg_eq _).symm)
          rw [ha, hb]
          simp only [posBranch, negBranch, hj, show ¬(j.val + 1 = 0) by omega, ↓reduceDIte]
          exact (C_lim.val.curve.paired_partner (posBr ⟨j.val, by omega⟩)).2.symm
  -- Build biholomorphism `lift : C_lim.val.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ P.marked.curve.N`
  let liftEquiv : C_lim.val.curve.N ≃ P.marked.curve.N :=
    Φ_N.trans P.normal.symm.toEquiv
  have hlift_smooth : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω liftEquiv := by
    intro x
    let K := ConnectedComponents.mk x
    let c := eComp K
    have hx_mem : x ∈ compOpen C_lim K := rfl
    have hfun : (fun y : ↥(compOpen C_lim K) => liftEquiv (y : C_lim.val.curve.N)) =
        fun y => P.normal.symm (c, φ K y) := by
      funext ⟨y, hy⟩
      show P.normal.symm (eComp (ConnectedComponents.mk y), φ (ConnectedComponents.mk y) ⟨y, rfl⟩) =
        P.normal.symm (eComp K, φ K ⟨y, hy⟩)
      have hK : ConnectedComponents.mk y = K := hy
      congr 1
      exact Prod.ext (congrArg eComp hK) (hφ_eq hK y rfl hy)
    have h : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun y : ↥(compOpen C_lim K) => liftEquiv (y : C_lim.val.curve.N)) ⟨x, hx_mem⟩ := by
      rw [hfun]
      exact (P.inverseHolomorphic c).contMDiffAt.comp ⟨x, hx_mem⟩ (φ K).contMDiff.contMDiffAt
    exact contMDiffAt_subtype_iff.1 h
  have hlift_inv_smooth : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω liftEquiv.symm := by
    intro p
    let c := (P.normal p).1
    let K := eComp.symm c
    let V : Set P.marked.curve.N := {q | (P.normal q).1 = c}
    have hV_open : IsOpen V :=
      (isOpen_discrete ({c} : Set _)).preimage
        (continuous_fst.comp P.normal.continuous)
    have hp_mem : p ∈ V := rfl
    have hEv : liftEquiv.symm =ᶠ[𝓝 p] fun q => ((φ K).symm (P.normal q).2 : C_lim.val.curve.N) := by
      filter_upwards [hV_open.mem_nhds hp_mem] with q hq
      apply liftEquiv.injective
      rw [liftEquiv.apply_symm_apply]
      show q = P.normal.symm (Φ_N (((φ K).symm (P.normal q).2).1))
      have hΦ_eq : Φ_N (((φ K).symm (P.normal q).2).1) = P.normal q := by
        have hmk : ConnectedComponents.mk (((φ K).symm (P.normal q).2).1) = K :=
          ((φ K).symm (P.normal q).2).2
        show (eComp (ConnectedComponents.mk _), φ (ConnectedComponents.mk _) ⟨_, rfl⟩) = P.normal q
        refine Prod.ext ?_ ?_
        · dsimp; rw [hmk, eComp.apply_symm_apply]; exact hq.symm
        · dsimp
          exact (hφ_eq hmk (((φ K).symm (P.normal q).2).1) rfl hmk).trans
            ((φ K).apply_symm_apply (P.normal q).2)
      rw [hΦ_eq, P.normal.symm_apply_apply]
    have hg : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun q => ((φ K).symm (P.normal q).2 : C_lim.val.curve.N)) p :=
      contMDiff_subtype_val.contMDiffAt.comp _
        ((φ K).symm.contMDiff.contMDiffAt.comp p
          ((P.forwardHolomorphic c).contMDiffAt (hV_open.mem_nhds hp_mem)))
    exact hg.congr_of_eventuallyEq hEv
  let lift : C_lim.val.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ P.marked.curve.N :=
    { toEquiv := liftEquiv
      contMDiff_toFun := hlift_smooth
      contMDiff_invFun := hlift_inv_smooth }
  -- Induced bijection `hom : C_lim.val.curve.C ≃ P.marked.curve.C`
  have hν_iff_lift : ∀ a b : C_lim.val.curve.N,
      C_lim.val.curve.ν a = C_lim.val.curve.ν b ↔
      P.marked.curve.ν (lift a) = P.marked.curve.ν (lift b) := by
    intro a b
    rw [hν_iff_mk a b]
    have hcomm : ∀ z : C_lim.val.curve.N,
        P.curve (P.marked.curve.ν (lift z)) = tree.curveMk (Φ_N z) := fun z => by
      rw [P.commute (lift z)]
      show tree.curveMk (P.normal (P.normal.symm (Φ_N z))) = tree.curveMk (Φ_N z)
      rw [P.normal.apply_symm_apply]
    rw [← hcomm a, ← hcomm b]
    exact P.curve.injective.eq_iff
  let homToFun : C_lim.val.curve.C → P.marked.curve.C := fun z =>
    P.marked.curve.ν (lift (C_lim.val.curve.ν_surjective z).choose)
  let homInvFun : P.marked.curve.C → C_lim.val.curve.C := fun w =>
    C_lim.val.curve.ν (lift.symm (P.marked.curve.ν_surjective w).choose)
  have hhom_ν : ∀ a : C_lim.val.curve.N,
      homToFun (C_lim.val.curve.ν a) = P.marked.curve.ν (lift a) := fun a =>
    (hν_iff_lift _ a).mp (C_lim.val.curve.ν_surjective (C_lim.val.curve.ν a)).choose_spec
  have hinv_ν : ∀ b : P.marked.curve.N,
      homInvFun (P.marked.curve.ν b) = C_lim.val.curve.ν (lift.symm b) := fun b => by
    apply (hν_iff_lift _ _).mpr
    rw [lift.apply_symm_apply, lift.apply_symm_apply]
    exact (P.marked.curve.ν_surjective (P.marked.curve.ν b)).choose_spec
  let hom : C_lim.val.curve.C ≃ P.marked.curve.C :=
    { toFun := homToFun
      invFun := homInvFun
      left_inv := fun z => by
        obtain ⟨a, rfl⟩ := C_lim.val.curve.ν_surjective z
        rw [hhom_ν, hinv_ν, lift.symm_apply_apply]
      right_inv := fun w => by
        obtain ⟨b, rfl⟩ := P.marked.curve.ν_surjective w
        rw [hinv_ν, hhom_ν, lift.apply_symm_apply] }
  -- Match the two distinguished marks `0` and `1`
  have hhom_m0 : hom (C_lim.val.mark m0) = P.marked.mark 0 := by
    apply P.curve.injective
    have hx0_neg : negBranch ⟨0, hk⟩ = x0 := by simp [negBranch]
    rw [← hx0_ν, ← hx0_neg]
    change P.curve (homToFun (C_lim.val.curve.ν (negBranch ⟨0, hk⟩))) = P.curve (P.marked.mark 0)
    rw [hhom_ν, P.commute, P.minus]
    show tree.curveMk (P.normal (P.normal.symm (Φ_N (negBranch ⟨0, hk⟩)))) = tree.markPoint 0
    rw [P.normal.apply_symm_apply, hΦ_neg_eq ⟨0, hk⟩]
    simp [AN.FloerCylinderTree.markPoint, show 0 < k by omega]
  have hhom_m1 : hom (C_lim.val.mark m1) = P.marked.mark 1 := by
    apply P.curve.injective
    have hx1_pos : posBranch ⟨k - 1, by omega⟩ = x1 := by
      simp [posBranch, show ¬(k - 1 + 1 < k) by omega]
    rw [← hx1_ν, ← hx1_pos]
    change P.curve (homToFun (C_lim.val.curve.ν (posBranch ⟨k - 1, by omega⟩))) =
      P.curve (P.marked.mark 1)
    rw [hhom_ν, P.commute, P.plus]
    show tree.curveMk (P.normal (P.normal.symm (Φ_N (posBranch ⟨k - 1, by omega⟩)))) =
      tree.markPoint (Fin.last k)
    rw [P.normal.apply_symm_apply, hΦ_pos_eq ⟨k - 1, by omega⟩]
    simp [AN.FloerCylinderTree.markPoint]
  -- Transport the `r` auxiliary marks to `P.marked`
  let y : Fin r → P.marked.curve.C := fun j => hom (C_lim.val.mark (finSumFinEquiv (Sum.inr j)))
  have hm_eq : (Sum.elim P.marked.mark y ∘ finSumFinEquiv.symm) = hom ∘ C_lim.val.mark := by
    funext i
    obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := 2) (n := r)).surjective i
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    cases z with
    | inl a =>
      fin_cases a
      · exact hhom_m0.symm
      · exact hhom_m1.symm
    | inr j => rfl
  have legal : GW.legalMarks P.marked.curve.ν
      (Sum.elim P.marked.mark y ∘ finSumFinEquiv.symm) := by
    rw [hm_eq]
    exact GW.legalMarks_map liftEquiv hom hhom_ν C_lim.val.legal
  -- Build the marked curve isomorphism `C_lim.val ≅ DM.addMarks P.marked r y legal`
  let eIso : GW.MarkedCurve.Iso C_lim.val (DM.addMarks P.marked r y legal) :=
    { lift := lift
      hom := hom
      hom_ν := hhom_ν
      hom_mark := fun i => (congrFun hm_eq i).symm }
  have hIso : DM.MarkedIso (DM.markedRelation 0 (2 + r))
      C_lim.val (DM.addMarks P.marked r y legal) :=
    DM.markedIso_iff_nonemptyIso.mpr ⟨eIso⟩
  have hStab : DM.IsStable (DM.markedRelation 0 (2 + r))
      (DM.addMarks P.marked r y legal) :=
    C_lim.property.congr (DM.markedRelation 0 (2 + r)) hIso
  let L : FloerAuxMarks tree r :=
    { positive := hr
      presentation := P
      y := y
      legal := legal
      stable := hStab }
  have hLRig : L.Rigid :=
    Function.Surjective.subsingleton (DM.conjugate_surjective (DM.markedRelation 0 (2 + r)) hIso)
  have hCoarse : DM.DMcoarsePoint (DM.markedRelation 0 (2 + r)) L.markedCurve =
      DM.DMcoarsePoint (DM.markedRelation 0 (2 + r)) C_lim :=
    (DM.DMcoarsePoint_eq (DM.markedRelation 0 (2 + r)) L.markedCurve C_lim).mpr
      (DM.markedIso_symm hIso)
  exact ⟨k, tree, L, hLRig, hCoarse⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitDomainTree.Uniformize
end
