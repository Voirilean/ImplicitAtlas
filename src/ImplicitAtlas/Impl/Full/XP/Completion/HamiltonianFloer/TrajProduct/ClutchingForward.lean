import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingForwardBase

set_option synthInstance.maxHeartbeats 200000

/-!
# Forward Stabilization Properties of Clutching (`ClutchingForward`)
Proves that for `W = clutchCurve X Y`:
1. Stabilizing to the left `2 + r_a` marks gives `≅ X`.
2. Stabilizing to the right `2 + r_b` marks gives `≅ Y`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Impl.Full.GW.GromovSeparated
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.DualTree
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutching
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutchingMap
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveSplitIso
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.Genus0ThreePoint
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingContr
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingForwardBase

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingForward

/-- Stabilizing `clutchCurve X Y` to the left `2 + r_a` marks yields `≅ X`. -/
theorem clutchCurve_stabilize_left {r_a r_b : ℕ} (hr_a : 1 ≤ r_a)
    (X : StableMarked 0 (2 + r_a)) (Y : StableMarked 0 (2 + r_b))
    (B : StableMarked 0 (2 + r_a)) {p : (clutchCurve X.val Y.val).curve.C → B.val.curve.C}
    (hp : Contraction (ClutchingContr.restrictMarks (clutchCurve X.val Y.val) (leftMarkEmb r_a r_b)) B.val p) :
    Nonempty (MarkedCurve.Iso X.val B.val) := by
  have c := contr_of_contraction hp
  obtain ⟨S, f, j, hS, hc, hf, hj, hs, hr⟩ := c.sect
  have hjν : ∀ y : B.val.curve.N, B.val.curve.ν y = p ((clutchNodalCurve X.val Y.val).ν (j y)) :=
    fun y => by have h1 := (hr (j y) (hs y).1).2; rwa [(hs y).2] at h1
  let rep : ConnectedComponents B.val.curve.N → B.val.curve.N :=
    Function.surjInv ConnectedComponents.surjective_coe
  have hrep : ∀ L, ConnectedComponents.mk (rep L) = L :=
    Function.surjInv_eq ConnectedComponents.surjective_coe
  let isL : ConnectedComponents B.val.curve.N → Bool := fun L => (j (rep L)).isLeft
  have hisL : ∀ y : B.val.curve.N, (j y).isLeft = isL (ConnectedComponents.mk y) := fun y =>
    section_isLeft_const hj.continuous (hrep _).symm
  haveI : LocallyConnectedSpace B.val.curve.N := ChartedSpace.locallyConnectedSpace ℂ _
  haveI := DM.Impl.ElementaryContraction.finite_connectedComponents B.val.curve.N
  haveI : Fintype (ConnectedComponents B.val.curve.N) := Fintype.ofFinite _
  let S_R : Finset (ConnectedComponents B.val.curve.N) := Finset.univ.filter (fun L => isL L = false)
  have hSR_empty : S_R = ∅ := by
    by_contra hne
    obtain ⟨L₀, hL₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hL₀F : isL L₀ = false := (Finset.mem_filter.mp hL₀).2
    have hnot_univ : ∃ L₁, isL L₁ = true := by
      by_contra hall; push_neg at hall
      have h02 : ∀ k : Fin (2 + r_a), k.val ≠ 1 → B.val.mark k = p (clutchNode X.val Y.val) := by
        intro k hk
        obtain ⟨y, hy⟩ := B.val.curve.ν_surjective (B.val.mark k)
        have hyF : (j y).isLeft = false := by
          rw [hisL]; exact Bool.eq_false_iff.mpr (hall (ConnectedComponents.mk y))
        have hmk : (clutchCurve X.val Y.val).mark (leftMarkEmb r_a r_b k) ∈
            Set.range (clutchInl X.val Y.val) := by
          unfold clutchCurve clutchMark leftMarkEmb; dsimp only [Function.Embedding.coeFn_mk]
          by_cases hk0 : k.val = 0
          · simp only [dif_pos hk0]; exact ⟨X.val.mark ⟨0, by omega⟩, rfl⟩
          · simp only [dif_neg hk0, dif_neg hk, dif_pos k.isLt]; exact ⟨X.val.mark k, rfl⟩
        have hpmk : p ((clutchCurve X.val Y.val).mark (leftMarkEmb r_a r_b k)) = B.val.mark k := hp.marks k
        have heq : p ((clutchCurve X.val Y.val).mark (leftMarkEmb r_a r_b k)) =
            p ((clutchNodalCurve X.val Y.val).ν (j y)) := by
          rw [hpmk, ← hy, hjν]
        exact hpmk.symm.trans (cross_hits_qStar c hmk (mem_range_inr_of_isLeft hyF) heq)
      have heq02 := (h02 ⟨0, by omega⟩ (by simp)).trans (h02 ⟨2, by omega⟩ (by simp)).symm
      have := congrArg Fin.val (B.val.legal.1 heq02); simp at this
    obtain ⟨L₁, hL₁⟩ := hnot_univ
    have hconn := (genusZero_tree_facts B.val.curve B.val.genus_eq).2.2.2.2.isConnected
    obtain ⟨La, Lb, hLa, hLb, hadj⟩ := exists_crossing_edge hconn isL hL₁ hL₀F
    obtain ⟨_, y'₀, y₀, hp0, hy'₀, hy₀⟩ := (dualGraph_adj_iff B.val.curve La Lb).mp hadj
    have hq_eq : B.val.curve.ν y₀ = p (clutchNode X.val Y.val) := by
      have hy'L : (j y'₀).isLeft = true := by rw [hisL, hy'₀, hLa]
      have hyR : (j y₀).isLeft = false := by rw [hisL, hy₀, hLb]
      rw [← hp0.2, hjν y'₀]
      exact cross_hits_qStar c (mem_range_inl_of_isLeft hy'L) (mem_range_inr_of_isLeft hyR)
        (by rw [← hjν y'₀, ← hjν y₀, hp0.2])
    have hq_node : p (clutchNode X.val Y.val) ∈ B.val.curve.nodes :=
      ⟨y'₀, y₀, hp0.1, by rw [hp0.2, hq_eq], hq_eq⟩
    let y₁ := (B.val.curve.ν_surjective (B.val.mark ⟨1, by omega⟩)).choose
    have hy₁ : B.val.curve.ν y₁ = B.val.mark ⟨1, by omega⟩ :=
      (B.val.curve.ν_surjective _).choose_spec
    refine hne (subset_empty_of_ext_le_two B S_R {y₀, y₁} Finset.card_le_two fun L hL y hy => ?_)
    have hLF : isL L = false := (Finset.mem_filter.mp hL).2
    rcases hy.2 with ⟨y', hne', hν'⟩ | ⟨k, hk⟩
    · cases hL' : isL (ConnectedComponents.mk y')
      · exact Or.inl ⟨y', hne', hν', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL'⟩⟩
      · right; simp only [Finset.mem_insert, Finset.mem_singleton]; left
        have hyL' : (j y').isLeft = true := by rw [hisL, hL']
        have hyR : (j y).isLeft = false := by rw [hisL, hy.1, hLF]
        have hνq : B.val.curve.ν y = B.val.curve.ν y₀ := by
          rw [hq_eq, hν', hjν y']
          exact cross_hits_qStar c (mem_range_inl_of_isLeft hyL') (mem_range_inr_of_isLeft hyR)
            (by rw [← hjν y', ← hjν y, hν'])
        rcases pair_eq_of_fibre_le_two hp0.1.symm hp0.2.symm hνq with rfl | rfl
        · rfl
        · exfalso
          have h1 : isL L = true := by rw [← hy.1, hy'₀]; exact hLa
          rw [hLF] at h1; exact absurd h1 (by decide)
    · right; simp only [Finset.mem_insert, Finset.mem_singleton]; right
      by_cases hk1 : k.val = 1
      · have heq : B.val.curve.ν y = B.val.curve.ν y₁ := by
          rw [hy₁, ← hk]; congr 1; exact Fin.ext hk1
        by_contra hny; exact B.val.mark_not_mem_nodes ⟨1, by omega⟩ ⟨y, y₁, hny, heq.trans hy₁, hy₁⟩
      · exfalso
        have hyR : (j y).isLeft = false := by rw [hisL, hy.1, hLF]
        have hmk : (clutchCurve X.val Y.val).mark (leftMarkEmb r_a r_b k) ∈
            Set.range (clutchInl X.val Y.val) := by
          unfold clutchCurve clutchMark leftMarkEmb; dsimp only [Function.Embedding.coeFn_mk]
          by_cases hk0 : k.val = 0
          · simp only [dif_pos hk0]; exact ⟨X.val.mark ⟨0, by omega⟩, rfl⟩
          · simp only [dif_neg hk0, dif_neg hk1, dif_pos k.isLt]; exact ⟨X.val.mark k, rfl⟩
        have hpmk : p ((clutchCurve X.val Y.val).mark (leftMarkEmb r_a r_b k)) = B.val.mark k := hp.marks k
        have hq : B.val.mark k = p (clutchNode X.val Y.val) :=
          hpmk.symm.trans (cross_hits_qStar c hmk (mem_range_inr_of_isLeft hyR)
            (by rw [hpmk, hk, hjν]))
        exact B.val.mark_not_mem_nodes k (hq ▸ hq_node)
  have hcolL : ∀ x, Collapsed (clutchNodalCurve X.val Y.val) X.val.curve (clutchCollapseLeft X.val Y.val) x →
      Collapsed (clutchNodalCurve X.val Y.val) B.val.curve p x := by
    rintro (a | b) hcol
    · exact absurd hcol (not_collapsed_of_section (S := Set.range Sum.inr) (f := Sum.elim id (fun _ => a))
        (j := Sum.inl) ⟨isClosed_range_inr, isOpen_range_inr⟩
        (fun x hx => by cases x with | inl a' => exact ⟨rfl, rfl⟩ | inr b' => exact absurd ⟨b', rfl⟩ hx)
        (by simp))
    · have hbS : (Sum.inr b : X.val.curve.N ⊕ Y.val.curve.N) ∈ S := by
        by_contra hnot
        have h1 := (hr (Sum.inr b) hnot).1
        have hL : isL (ConnectedComponents.mk (f (Sum.inr b))) = false := by
          rw [← hisL, h1]; rfl
        have hmem : ConnectedComponents.mk (f (Sum.inr b)) ∈ S_R :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩
        rw [hSR_empty] at hmem; exact Finset.not_mem_empty _ hmem
      exact hc _ hbS
  have hmL : ∀ k : Fin (2 + r_a),
      clutchCollapseLeft X.val Y.val ((ClutchingContr.restrictMarks (clutchCurve X.val Y.val) (leftMarkEmb r_a r_b)).mark k) =
        X.val.mark k := fun k => by
    unfold ClutchingContr.restrictMarks clutchCurve clutchMark leftMarkEmb; dsimp only [Function.Embedding.coeFn_mk]
    by_cases hk0 : k.val = 0
    · simp only [dif_pos hk0]
      obtain ⟨a, ha⟩ := X.val.curve.ν_surjective (X.val.mark ⟨0, by omega⟩)
      rw [← ha, clutchInl_ν]; change X.val.curve.ν a = X.val.mark k
      rw [ha]; congr 1; exact Fin.ext hk0.symm
    · by_cases hk1 : k.val = 1
      · simp only [dif_neg hk0, dif_pos hk1]
        obtain ⟨b, hb⟩ := Y.val.curve.ν_surjective (Y.val.mark ⟨1, by omega⟩)
        rw [← hb, clutchInr_ν]; change X.val.mark ⟨1, by omega⟩ = X.val.mark k
        congr 1; exact Fin.ext hk1.symm
      · simp only [dif_neg hk0, dif_neg hk1, dif_pos k.isLt]
        obtain ⟨a, ha⟩ := X.val.curve.ν_surjective (X.val.mark k)
        rw [← ha, clutchInl_ν]; rfl
  have hcolR := collapsed_of_contraction hp X.val (clutchCollapseLeft X.val Y.val)
    (clutchLeftContr X.val Y.val) hmL (fun _ => ()) (noConst_unit X) (fun _ => ()) (fun _ => rfl)
  exact iso_of_contr_same_collapsed (clutchLeftContr X.val Y.val) c hmL hp.marks
    (fun x => ⟨hcolL x, hcolR x⟩)

/-- Stabilizing `clutchCurve X Y` to the right `2 + r_b` marks yields `≅ Y`. -/
theorem clutchCurve_stabilize_right {r_a r_b : ℕ} (hr_b : 1 ≤ r_b)
    (X : StableMarked 0 (2 + r_a)) (Y : StableMarked 0 (2 + r_b))
    (B : StableMarked 0 (2 + r_b)) {p : (clutchCurve X.val Y.val).curve.C → B.val.curve.C}
    (hp : Contraction (ClutchingContr.restrictMarks (clutchCurve X.val Y.val) (rightMarkEmb r_a r_b)) B.val p) :
    Nonempty (MarkedCurve.Iso Y.val B.val) := by
  have c := contr_of_contraction hp
  obtain ⟨S, f, j, hS, hc, hf, hj, hs, hr⟩ := c.sect
  have hjν : ∀ y : B.val.curve.N, B.val.curve.ν y = p ((clutchNodalCurve X.val Y.val).ν (j y)) :=
    fun y => by have h1 := (hr (j y) (hs y).1).2; rwa [(hs y).2] at h1
  let rep : ConnectedComponents B.val.curve.N → B.val.curve.N :=
    Function.surjInv ConnectedComponents.surjective_coe
  have hrep : ∀ L, ConnectedComponents.mk (rep L) = L :=
    Function.surjInv_eq ConnectedComponents.surjective_coe
  let isL : ConnectedComponents B.val.curve.N → Bool := fun L => (j (rep L)).isLeft
  have hisL : ∀ y : B.val.curve.N, (j y).isLeft = isL (ConnectedComponents.mk y) := fun y =>
    section_isLeft_const hj.continuous (hrep _).symm
  haveI : LocallyConnectedSpace B.val.curve.N := ChartedSpace.locallyConnectedSpace ℂ _
  haveI := DM.Impl.ElementaryContraction.finite_connectedComponents B.val.curve.N
  haveI : Fintype (ConnectedComponents B.val.curve.N) := Fintype.ofFinite _
  let S_L : Finset (ConnectedComponents B.val.curve.N) := Finset.univ.filter (fun L => isL L = true)
  have hSL_empty : S_L = ∅ := by
    by_contra hne
    obtain ⟨L₀, hL₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hL₀T : isL L₀ = true := (Finset.mem_filter.mp hL₀).2
    have hnot_univ : ∃ L₁, isL L₁ = false := by
      by_contra hall; push_neg at hall
      have h12 : ∀ k : Fin (2 + r_b), k.val ≠ 0 → B.val.mark k = p (clutchNode X.val Y.val) := by
        intro k hk
        obtain ⟨y, hy⟩ := B.val.curve.ν_surjective (B.val.mark k)
        have hyT : (j y).isLeft = true := by
          rw [hisL]; exact Bool.eq_true_of_not_eq_false (hall (ConnectedComponents.mk y))
        have hmk : (clutchCurve X.val Y.val).mark (rightMarkEmb r_a r_b k) ∈
            Set.range (clutchInr X.val Y.val) := by
          unfold clutchCurve clutchMark rightMarkEmb; dsimp only [Function.Embedding.coeFn_mk]
          by_cases hk1 : k.val = 1
          · simp only [show k.val < 2 by omega, ↓reduceIte, hk1, Nat.one_ne_zero, ↓reduceDIte]
            exact ⟨Y.val.mark ⟨1, by omega⟩, rfl⟩
          · have hge : ¬ k.val < 2 := by omega
            have hne0 : ¬ k.val + r_a = 0 := by omega
            have hne1 : ¬ k.val + r_a = 1 := by omega
            have hlt : ¬ k.val + r_a < 2 + r_a := by omega
            simp only [if_neg hge, dif_neg hne0, dif_neg hne1, dif_neg hlt]
            exact ⟨Y.val.mark ⟨k.val + r_a - r_a, by omega⟩, rfl⟩
        have hpmk : p ((clutchCurve X.val Y.val).mark (rightMarkEmb r_a r_b k)) = B.val.mark k := hp.marks k
        have heq : p ((clutchNodalCurve X.val Y.val).ν (j y)) =
            p ((clutchCurve X.val Y.val).mark (rightMarkEmb r_a r_b k)) := by
          rw [hpmk, ← hy, hjν]
        exact (hy.symm.trans (hjν y)).trans (cross_hits_qStar c (mem_range_inl_of_isLeft hyT) hmk heq)
      have heq12 := (h12 ⟨1, by omega⟩ (by simp)).trans (h12 ⟨2, by omega⟩ (by simp)).symm
      have := congrArg Fin.val (B.val.legal.1 heq12); simp at this
    obtain ⟨L₁, hL₁⟩ := hnot_univ
    have hconn := (genusZero_tree_facts B.val.curve B.val.genus_eq).2.2.2.2.isConnected
    obtain ⟨La, Lb, hLa, hLb, hadj⟩ := exists_crossing_edge hconn isL hL₀T hL₁
    obtain ⟨_, y₀, y'₀, hp0, hy₀, hy'₀⟩ := (dualGraph_adj_iff B.val.curve La Lb).mp hadj
    have hq_eq : B.val.curve.ν y₀ = p (clutchNode X.val Y.val) := by
      have hyL : (j y₀).isLeft = true := by rw [hisL, hy₀, hLa]
      have hy'R : (j y'₀).isLeft = false := by rw [hisL, hy'₀, hLb]
      rw [hjν y₀]
      exact cross_hits_qStar c (mem_range_inl_of_isLeft hyL) (mem_range_inr_of_isLeft hy'R)
        (by rw [← hjν y₀, ← hjν y'₀, hp0.2])
    have hq_node : p (clutchNode X.val Y.val) ∈ B.val.curve.nodes :=
      ⟨y₀, y'₀, hp0.1, hq_eq, by rw [← hp0.2, hq_eq]⟩
    let y₁ := (B.val.curve.ν_surjective (B.val.mark ⟨0, by omega⟩)).choose
    have hy₁ : B.val.curve.ν y₁ = B.val.mark ⟨0, by omega⟩ :=
      (B.val.curve.ν_surjective _).choose_spec
    refine hne (subset_empty_of_ext_le_two B S_L {y₀, y₁} Finset.card_le_two fun L hL y hy => ?_)
    have hLT : isL L = true := (Finset.mem_filter.mp hL).2
    rcases hy.2 with ⟨y', hne', hν'⟩ | ⟨k, hk⟩
    · cases hL' : isL (ConnectedComponents.mk y')
      · right; simp only [Finset.mem_insert, Finset.mem_singleton]; left
        have hyL : (j y).isLeft = true := by rw [hisL, hy.1, hLT]
        have hy'R : (j y').isLeft = false := by rw [hisL, hL']
        have hνq : B.val.curve.ν y = B.val.curve.ν y₀ := by
          rw [hq_eq, hjν y]
          exact cross_hits_qStar c (mem_range_inl_of_isLeft hyL) (mem_range_inr_of_isLeft hy'R)
            (by rw [← hjν y, ← hjν y', hν'])
        rcases pair_eq_of_fibre_le_two hp0.1 hp0.2 hνq with rfl | rfl
        · rfl
        · exfalso
          have h1 : isL L = false := by rw [← hy.1, hy'₀]; exact hLb
          rw [hLT] at h1; exact absurd h1 (by decide)
      · exact Or.inl ⟨y', hne', hν', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL'⟩⟩
    · right; simp only [Finset.mem_insert, Finset.mem_singleton]; right
      by_cases hk0 : k.val = 0
      · have heq : B.val.curve.ν y = B.val.curve.ν y₁ := by
          rw [hy₁, ← hk]; congr 1; exact Fin.ext hk0
        by_contra hny; exact B.val.mark_not_mem_nodes ⟨0, by omega⟩ ⟨y, y₁, hny, heq.trans hy₁, hy₁⟩
      · exfalso
        have hyL : (j y).isLeft = true := by rw [hisL, hy.1, hLT]
        have hmk : (clutchCurve X.val Y.val).mark (rightMarkEmb r_a r_b k) ∈
            Set.range (clutchInr X.val Y.val) := by
          unfold clutchCurve clutchMark rightMarkEmb; dsimp only [Function.Embedding.coeFn_mk]
          by_cases hk1 : k.val = 1
          · simp only [show k.val < 2 by omega, ↓reduceIte, hk1, Nat.one_ne_zero, ↓reduceDIte]
            exact ⟨Y.val.mark ⟨1, by omega⟩, rfl⟩
          · have hge : ¬ k.val < 2 := by omega
            have hne0 : ¬ k.val + r_a = 0 := by omega
            have hne1 : ¬ k.val + r_a = 1 := by omega
            have hlt : ¬ k.val + r_a < 2 + r_a := by omega
            simp only [if_neg hge, dif_neg hne0, dif_neg hne1, dif_neg hlt]
            exact ⟨Y.val.mark ⟨k.val + r_a - r_a, by omega⟩, rfl⟩
        have hpmk : p ((clutchCurve X.val Y.val).mark (rightMarkEmb r_a r_b k)) = B.val.mark k := hp.marks k
        have hq : B.val.mark k = p (clutchNode X.val Y.val) :=
          (hk.trans (hjν y)).trans (cross_hits_qStar c (mem_range_inl_of_isLeft hyL) hmk
            (by rw [hpmk, hk, hjν]))
        exact B.val.mark_not_mem_nodes k (hq ▸ hq_node)
  have hcolR : ∀ x, Collapsed (clutchNodalCurve X.val Y.val) Y.val.curve (clutchCollapseRight X.val Y.val) x →
      Collapsed (clutchNodalCurve X.val Y.val) B.val.curve p x := by
    rintro (a | b) hcol
    · have haS : (Sum.inl a : X.val.curve.N ⊕ Y.val.curve.N) ∈ S := by
        by_contra hnot
        have h1 := (hr (Sum.inl a) hnot).1
        have hL : isL (ConnectedComponents.mk (f (Sum.inl a))) = true := by
          rw [← hisL, h1]; rfl
        have hmem : ConnectedComponents.mk (f (Sum.inl a)) ∈ S_L :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩
        rw [hSL_empty] at hmem; exact Finset.not_mem_empty _ hmem
      exact hc _ haS
    · exact absurd hcol (not_collapsed_of_section (S := Set.range Sum.inl) (f := Sum.elim (fun _ => b) id)
        (j := Sum.inr) ⟨isClosed_range_inl, isOpen_range_inl⟩
        (fun x hx => by cases x with | inl a' => exact absurd ⟨a', rfl⟩ hx | inr b' => exact ⟨rfl, rfl⟩)
        (by simp))
  have hmR : ∀ k : Fin (2 + r_b),
      clutchCollapseRight X.val Y.val ((ClutchingContr.restrictMarks (clutchCurve X.val Y.val) (rightMarkEmb r_a r_b)).mark k) =
        Y.val.mark k := fun k => by
    unfold ClutchingContr.restrictMarks clutchCurve clutchMark rightMarkEmb; dsimp only [Function.Embedding.coeFn_mk]
    by_cases hk0 : k.val = 0
    · simp only [show k.val < 2 by omega, ↓reduceIte, hk0, ↓reduceDIte]
      obtain ⟨a, ha⟩ := X.val.curve.ν_surjective (X.val.mark ⟨0, by omega⟩)
      rw [← ha, clutchInl_ν]; change Y.val.mark ⟨0, by omega⟩ = Y.val.mark k
      congr 1; exact Fin.ext hk0.symm
    · by_cases hk1 : k.val = 1
      · simp only [show k.val < 2 by omega, ↓reduceIte, hk1, Nat.one_ne_zero, ↓reduceDIte]
        obtain ⟨b, hb⟩ := Y.val.curve.ν_surjective (Y.val.mark ⟨1, by omega⟩)
        rw [← hb, clutchInr_ν]; change Y.val.curve.ν b = Y.val.mark k
        rw [hb]; congr 1; exact Fin.ext hk1.symm
      · have hge : ¬ k.val < 2 := by omega
        have hne0 : ¬ k.val + r_a = 0 := by omega
        have hne1 : ¬ k.val + r_a = 1 := by omega
        have hlt : ¬ k.val + r_a < 2 + r_a := by omega
        simp only [if_neg hge, dif_neg hne0, dif_neg hne1, dif_neg hlt]
        obtain ⟨b, hb⟩ := Y.val.curve.ν_surjective (Y.val.mark ⟨k.val + r_a - r_a, by omega⟩)
        rw [← hb, clutchInr_ν]; change Y.val.curve.ν b = Y.val.mark k
        rw [hb]; congr 1; exact Fin.ext (by dsimp; omega)
  have hcolL := collapsed_of_contraction hp Y.val (clutchCollapseRight X.val Y.val)
    (clutchRightContr X.val Y.val) hmR (fun _ => ()) (noConst_unit Y) (fun _ => ()) (fun _ => rfl)
  exact iso_of_contr_same_collapsed (clutchRightContr X.val Y.val) c hmR hp.marks
    (fun x => ⟨hcolR x, hcolL x⟩)

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingForward
end
