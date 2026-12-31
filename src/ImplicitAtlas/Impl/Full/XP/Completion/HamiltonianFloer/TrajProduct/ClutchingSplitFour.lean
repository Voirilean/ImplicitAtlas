import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingSplitTree

set_option synthInstance.maxHeartbeats 200000

/-!
# Four-Point Delta Edge Separation (`ClutchingSplitFour`)
Extracts the strict dual-tree edge separation on `path(K_0, K_1)` from a 4-point contraction
to `delta02_13`.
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
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.Genus0ThreePoint
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingContr
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingForwardBase
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingSplitTree

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingSplitFour

/-- From a 4-point contraction to `delta02_13`, extract the edge-separation on the dual tree. -/
theorem four_delta_edge_sep {r_a r_b : ℕ} (W : StableMarked 0 (2 + (r_a + r_b)))
    (i : Fin r_a) (j : Fin r_b) {p : W.val.curve.C → delta02_13.val.curve.C}
    (hp : Contraction (ClutchingContr.restrictMarks W.val (fourMarkEmb r_a r_b i j)) delta02_13.val p)
    {x₀ x₁ x₂ x₃ : W.val.curve.N}
    (hx₀ : W.val.curve.ν x₀ = W.val.mark ⟨0, by omega⟩)
    (hx₁ : W.val.curve.ν x₁ = W.val.mark ⟨1, by omega⟩)
    (hx₂ : W.val.curve.ν x₂ = W.val.mark ⟨2 + i.val, by omega⟩)
    (hx₃ : W.val.curve.ν x₃ = W.val.mark ⟨2 + r_a + j.val, by omega⟩) :
    let hTree := (genusZero_tree_facts W.val.curve W.val.genus_eq).2.2.2.2
    let P := (treePath hTree (ConnectedComponents.mk x₀) (ConnectedComponents.mk x₁)).1
    let PA := (treePath hTree (ConnectedComponents.mk x₀) (ConnectedComponents.mk x₂)).1
    let PB := (treePath hTree (ConnectedComponents.mk x₀) (ConnectedComponents.mk x₃)).1
    (∀ e ∈ P.edges, e ∈ PA.edges → e ∈ PB.edges) ∧
    (∃ e ∈ P.edges, e ∉ PA.edges ∧ e ∈ PB.edges) := by
  intro hTree P PA PB
  have c := contr_of_contraction hp
  obtain ⟨S, f, j_sec, hS, hc, hf, hj, hs, hr⟩ := c.sect
  have hjν : ∀ y : delta02_13.val.curve.N,
      delta02_13.val.curve.ν y = p (W.val.curve.ν (j_sec y)) :=
    fun y => by have h1 := (hr (j_sec y) (hs y).1).2; rwa [(hs y).2] at h1
  let z0 := j_sec (Sum.inl (P1_3.val.mark ⟨0, by omega⟩))
  let z2 := j_sec (Sum.inl (P1_3.val.mark ⟨2, by omega⟩))
  let zL := j_sec (Sum.inl (P1_3.val.mark ⟨1, by omega⟩))
  let zR := j_sec (Sum.inr (P1_3.val.mark ⟨0, by omega⟩))
  let z1 := j_sec (Sum.inr (P1_3.val.mark ⟨1, by omega⟩))
  let z3 := j_sec (Sum.inr (P1_3.val.mark ⟨2, by omega⟩))
  haveI : ConnectedSpace P1_3.val.curve.N := inferInstanceAs (ConnectedSpace (OnePoint ℂ))
  have hmk_inl : ∀ a b : P1_3.val.curve.N,
      ConnectedComponents.mk (j_sec (Sum.inl a)) = ConnectedComponents.mk (j_sec (Sum.inl b)) := fun a b => by
    have hcont : Continuous (fun t : P1_3.val.curve.N => j_sec (Sum.inl t)) :=
      hj.continuous.comp continuous_inl
    have hpre : IsPreconnected (Set.range fun t : P1_3.val.curve.N => j_sec (Sum.inl t)) := by
      rw [← Set.image_univ]; exact isPreconnected_univ.image _ hcont.continuousOn
    exact ConnectedComponents.coe_eq_coe'.mpr (hpre.subset_connectedComponent ⟨b, rfl⟩ ⟨a, rfl⟩)
  have hmk_inr : ∀ a b : P1_3.val.curve.N,
      ConnectedComponents.mk (j_sec (Sum.inr a)) = ConnectedComponents.mk (j_sec (Sum.inr b)) := fun a b => by
    have hcont : Continuous (fun t : P1_3.val.curve.N => j_sec (Sum.inr t)) :=
      hj.continuous.comp continuous_inr
    have hpre : IsPreconnected (Set.range fun t : P1_3.val.curve.N => j_sec (Sum.inr t)) := by
      rw [← Set.image_univ]; exact isPreconnected_univ.image _ hcont.continuousOn
    exact ConnectedComponents.coe_eq_coe'.mpr (hpre.subset_connectedComponent ⟨b, rfl⟩ ⟨a, rfl⟩)
  let KL := ConnectedComponents.mk zL
  let KR := ConnectedComponents.mk zR
  have hKL_ne_KR : KL ≠ KR := by
    intro heq
    have hzL_notS : zL ∉ S := (hs _).1
    have hzR_in : zR ∈ connectedComponent zL := ConnectedComponents.coe_eq_coe'.mp heq.symm
    have h1 : IsClosed (Sᶜ ∩ f ⁻¹' Set.range Sum.inl) :=
      hf.continuousOn.preimage_isClosed_of_isClosed hS.compl.isClosed isClosed_range_inl
    have h2 : IsOpen (Sᶜ ∩ f ⁻¹' Set.range Sum.inl) := by
      simpa [Set.inter_comm] using hf.continuousOn.isOpen_inter_preimage hS.compl.isOpen isOpen_range_inl
    have hcl_inl : IsClopen (Sᶜ ∩ f ⁻¹' Set.range Sum.inl) := ⟨h1, h2⟩
    have hzL_mem : zL ∈ Sᶜ ∩ f ⁻¹' Set.range Sum.inl :=
      ⟨hzL_notS, P1_3.val.mark ⟨1, by omega⟩, by rw [(hs _).2]⟩
    have hzR_mem := isPreconnected_connectedComponent.subset_isClopen hcl_inl
      ⟨zL, mem_connectedComponent, hzL_mem⟩ hzR_in
    obtain ⟨a, ha⟩ := hzR_mem.2
    rw [(hs _).2] at ha; exact Sum.inl_ne_inr ha
  have hedge_val : ∀ {a b : W.val.curve.N} {y : delta02_13.val.curve.C},
      p (W.val.curve.ν a) = y → p (W.val.curve.ν b) = y →
      ∀ e ∈ (treePath hTree (ConnectedComponents.mk a) (ConnectedComponents.mk b)).1.edges,
        ∃ u v, e = s(u, v) ∧ (dualGraph W.val.curve).Adj u v ∧
          ∃ au av, ConnectedComponents.mk au = u ∧ ConnectedComponents.mk av = v ∧
            W.val.curve.ν au = W.val.curve.ν av ∧ p (W.val.curve.ν au) = y := by
    intro a b y ha hb e he
    obtain ⟨u, v, rfl, hadj⟩ := exists_adj_of_mem_edges he
    obtain ⟨_, au, av, hpair, hau, hav⟩ := (dualGraph_adj_iff W.val.curve u v).mp hadj
    have hmem := edge_maps_to_of_fibre W.val.genus_eq (c.conn y) ha hb hadj he hau hav hpair.2
    exact ⟨u, v, rfl, hadj, au, av, hau, hav, hpair.2, hmem⟩
  let qNode : delta02_13.val.curve.C := @clutchNode 1 1 P1_3.val P1_3.val
  have hp_z0 : p (W.val.curve.ν z0) = delta02_13.val.mark ⟨0, by omega⟩ := by
    rw [← hjν]; exact (@clutchInl_ν 1 1 P1_3.val P1_3.val _).symm
  have hp_z2 : p (W.val.curve.ν z2) = delta02_13.val.mark ⟨2, by omega⟩ := by
    rw [← hjν]; unfold delta02_13 clutchStable clutchCurve clutchMark; dsimp only
    rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
    exact (@clutchInl_ν 1 1 P1_3.val P1_3.val _).symm
  have hp_z1 : p (W.val.curve.ν z1) = delta02_13.val.mark ⟨1, by omega⟩ := by
    rw [← hjν]; exact (@clutchInr_ν 1 1 P1_3.val P1_3.val _).symm
  have hp_z3 : p (W.val.curve.ν z3) = delta02_13.val.mark ⟨3, by omega⟩ := by
    rw [← hjν]; unfold delta02_13 clutchStable clutchCurve clutchMark; dsimp only
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
    exact (@clutchInr_ν 1 1 P1_3.val P1_3.val _).symm
  have hp_zL : p (W.val.curve.ν zL) = qNode := by
    rw [← hjν]; exact (@clutchInl_ν 1 1 P1_3.val P1_3.val _).symm
  have hp_zR : p (W.val.curve.ν zR) = qNode := by
    rw [← hjν]; exact ((@clutchInr_ν 1 1 P1_3.val P1_3.val _).symm).trans
      (@clutchNode_eq_inr 1 1 P1_3.val P1_3.val).symm
  have hp_x0 : p (W.val.curve.ν x₀) = delta02_13.val.mark ⟨0, by omega⟩ := by
    rw [hx₀]; exact hp.marks ⟨0, by omega⟩
  have hp_x1 : p (W.val.curve.ν x₁) = delta02_13.val.mark ⟨1, by omega⟩ := by
    rw [hx₁]; exact hp.marks ⟨1, by omega⟩
  have hp_x2 : p (W.val.curve.ν x₂) = delta02_13.val.mark ⟨2, by omega⟩ := by
    rw [hx₂]; exact hp.marks ⟨2, by omega⟩
  have hp_x3 : p (W.val.curve.ν x₃) = delta02_13.val.mark ⟨3, by omega⟩ := by
    rw [hx₃]; exact hp.marks ⟨3, by omega⟩
  have hq_ne_mark : ∀ k : Fin 4, qNode ≠ delta02_13.val.mark k := by
    intro k h
    exact delta02_13.val.legal.2 k ⟨Sum.inl (P1_3.val.mark ⟨1, by omega⟩),
      Sum.inr (P1_3.val.mark ⟨0, by omega⟩), Sum.inl_ne_inr,
      ((@clutchInl_ν 1 1 P1_3.val P1_3.val _).symm.trans h),
      ((@clutchInr_ν 1 1 P1_3.val P1_3.val _).symm.trans
        ((@clutchNode_eq_inr 1 1 P1_3.val P1_3.val).symm.trans h))⟩
  let q0 := (treePath hTree (ConnectedComponents.mk x₀) KL).1
  let q2 := (treePath hTree KL (ConnectedComponents.mk x₂)).1
  let qS := (treePath hTree KL KR).1
  let q1 := (treePath hTree KR (ConnectedComponents.mk x₁)).1
  let q3 := (treePath hTree KR (ConnectedComponents.mk x₃)).1
  have hval_uniq : ∀ {e y₁ y₂},
      (∃ u v, e = s(u, v) ∧ (dualGraph W.val.curve).Adj u v ∧
        ∃ au av, ConnectedComponents.mk au = u ∧ ConnectedComponents.mk av = v ∧
          W.val.curve.ν au = W.val.curve.ν av ∧ p (W.val.curve.ν au) = y₁) →
      (∃ u v, e = s(u, v) ∧ (dualGraph W.val.curve).Adj u v ∧
        ∃ au av, ConnectedComponents.mk au = u ∧ ConnectedComponents.mk av = v ∧
          W.val.curve.ν au = W.val.curve.ν av ∧ p (W.val.curve.ν au) = y₂) →
      y₁ = y₂ := by
    rintro e y₁ y₂ ⟨u₁, v₁, he1, hadj1, a₁, b₁, ha₁, hb₁, hν₁, hp₁⟩
      ⟨u₂, v₂, he2, hadj2, a₂, b₂, ha₂, hb₂, hν₂, hp₂⟩
    have hne1 : a₁ ≠ b₁ := fun h => hadj1.ne (by rw [← ha₁, ← hb₁, h])
    have hne2 : a₂ ≠ b₂ := fun h => hadj2.ne (by rw [← ha₂, ← hb₂, h])
    rcases Sym2.eq_iff.mp (he1.symm.trans he2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have ⟨hEq, _⟩ := genusZero_unique_node_between W.val.genus_eq
        ⟨hne1, hν₁⟩ ⟨hne2, hν₂⟩ (ha₁.trans ha₂.symm) (hb₁.trans hb₂.symm)
      rw [← hp₁, hEq, hp₂]
    · have ⟨hEq, _⟩ := genusZero_unique_node_between W.val.genus_eq
        ⟨hne1, hν₁⟩ ⟨hne2.symm, hν₂.symm⟩ (ha₁.trans hb₂.symm) (hb₁.trans ha₂.symm)
      rw [← hp₁, hEq, ← hν₂, hp₂]
  have hmk0 : KL = ConnectedComponents.mk z0 := hmk_inl _ _
  have hmk2 : KL = ConnectedComponents.mk z2 := hmk_inl _ _
  have hmk1 : KR = ConnectedComponents.mk z1 := hmk_inr _ _
  have hmk3 : KR = ConnectedComponents.mk z3 := hmk_inr _ _
  have hedge_r : ∀ {a b b' : ConnectedComponents W.val.curve.N}, b = b' →
      (treePath hTree a b).1.edges = (treePath hTree a b').1.edges := by
    rintro a b _ rfl; rfl
  have hedge_l : ∀ {a a' b : ConnectedComponents W.val.curve.N}, a = a' →
      (treePath hTree a b).1.edges = (treePath hTree a' b).1.edges := by
    rintro a _ b rfl; rfl
  have hq0_val : ∀ e ∈ q0.edges, ∃ u v, e = s(u, v) ∧ (dualGraph W.val.curve).Adj u v ∧
      ∃ au av, ConnectedComponents.mk au = u ∧ ConnectedComponents.mk av = v ∧
        W.val.curve.ν au = W.val.curve.ν av ∧ p (W.val.curve.ν au) = delta02_13.val.mark ⟨0, by omega⟩ :=
    fun e he => hedge_val hp_x0 hp_z0 e (hedge_r hmk0 ▸ he)
  have hq2_val : ∀ e ∈ q2.edges, ∃ u v, e = s(u, v) ∧ (dualGraph W.val.curve).Adj u v ∧
      ∃ au av, ConnectedComponents.mk au = u ∧ ConnectedComponents.mk av = v ∧
        W.val.curve.ν au = W.val.curve.ν av ∧ p (W.val.curve.ν au) = delta02_13.val.mark ⟨2, by omega⟩ :=
    fun e he => hedge_val hp_z2 hp_x2 e (hedge_l hmk2 ▸ he)
  have hqS_val : ∀ e ∈ qS.edges, ∃ u v, e = s(u, v) ∧ (dualGraph W.val.curve).Adj u v ∧
      ∃ au av, ConnectedComponents.mk au = u ∧ ConnectedComponents.mk av = v ∧
        W.val.curve.ν au = W.val.curve.ν av ∧ p (W.val.curve.ν au) = qNode :=
    fun e he => hedge_val hp_zL hp_zR e he
  have hq1_val : ∀ e ∈ q1.edges, ∃ u v, e = s(u, v) ∧ (dualGraph W.val.curve).Adj u v ∧
      ∃ au av, ConnectedComponents.mk au = u ∧ ConnectedComponents.mk av = v ∧
        W.val.curve.ν au = W.val.curve.ν av ∧ p (W.val.curve.ν au) = delta02_13.val.mark ⟨1, by omega⟩ :=
    fun e he => hedge_val hp_z1 hp_x1 e (hedge_l hmk1 ▸ he)
  have hq3_val : ∀ e ∈ q3.edges, ∃ u v, e = s(u, v) ∧ (dualGraph W.val.curve).Adj u v ∧
      ∃ au av, ConnectedComponents.mk au = u ∧ ConnectedComponents.mk av = v ∧
        W.val.curve.ν au = W.val.curve.ν av ∧ p (W.val.curve.ν au) = delta02_13.val.mark ⟨3, by omega⟩ :=
    fun e he => hedge_val hp_z3 hp_x3 e (hedge_l hmk3 ▸ he)
  have hdisj0S : List.Disjoint q0.edges qS.edges := fun e h0 hS' =>
    hq_ne_mark ⟨0, by omega⟩ (hval_uniq (hqS_val e hS') (hq0_val e h0))
  have hdisj01 : List.Disjoint q0.edges q1.edges := fun e h0 h1 => by
    have := congrArg Fin.val (delta02_13.val.legal.1 (hval_uniq (hq0_val e h0) (hq1_val e h1))); simp at this
  have hdisjS1 : List.Disjoint qS.edges q1.edges := fun e hS' h1 =>
    hq_ne_mark ⟨1, by omega⟩ (hval_uniq (hqS_val e hS') (hq1_val e h1))
  have hdisj02 : List.Disjoint q0.edges q2.edges := fun e h0 h2 => by
    have := congrArg Fin.val (delta02_13.val.legal.1 (hval_uniq (hq0_val e h0) (hq2_val e h2))); simp at this
  have hdisjS2 : List.Disjoint qS.edges q2.edges := fun e hS' h2 =>
    hq_ne_mark ⟨2, by omega⟩ (hval_uniq (hqS_val e hS') (hq2_val e h2))
  have hdisj12 : List.Disjoint q1.edges q2.edges := fun e h1 h2 => by
    have := congrArg Fin.val (delta02_13.val.legal.1 (hval_uniq (hq1_val e h1) (hq2_val e h2))); simp at this
  have hdisj03 : List.Disjoint q0.edges q3.edges := fun e h0 h3 => by
    have := congrArg Fin.val (delta02_13.val.legal.1 (hval_uniq (hq0_val e h0) (hq3_val e h3))); simp at this
  have hdisjS3 : List.Disjoint qS.edges q3.edges := fun e hS' h3 =>
    hq_ne_mark ⟨3, by omega⟩ (hval_uniq (hqS_val e hS') (hq3_val e h3))
  have hndP : (q0.append (qS.append q1)).edges.Nodup := by
    simp only [SimpleGraph.Walk.edges_append, List.nodup_append]
    exact ⟨(treePath hTree _ _).2.edges_nodup,
      ⟨(treePath hTree _ _).2.edges_nodup, (treePath hTree _ _).2.edges_nodup, hdisjS1⟩,
      fun a ha hb => by
        rw [List.mem_append] at hb; rcases hb with hb | hb
        · exact hdisj0S ha hb
        · exact hdisj01 ha hb⟩
  have hndPA : (q0.append q2).edges.Nodup := by
    simp only [SimpleGraph.Walk.edges_append, List.nodup_append]
    exact ⟨(treePath hTree _ _).2.edges_nodup, (treePath hTree _ _).2.edges_nodup, hdisj02⟩
  have hndPB : (q0.append (qS.append q3)).edges.Nodup := by
    simp only [SimpleGraph.Walk.edges_append, List.nodup_append]
    exact ⟨(treePath hTree _ _).2.edges_nodup,
      ⟨(treePath hTree _ _).2.edges_nodup, (treePath hTree _ _).2.edges_nodup, hdisjS3⟩,
      fun a ha hb => by
        rw [List.mem_append] at hb; rcases hb with hb | hb
        · exact hdisj0S ha hb
        · exact hdisj03 ha hb⟩
  constructor
  · intro e heP hePA
    obtain ⟨u, v, rfl, hadj⟩ := exists_adj_of_mem_edges heP
    have h1 := (mem_treePath_edges_iff_of_nodup hTree (q0.append (qS.append q1)) hndP hadj).mp heP
    have h2 := (mem_treePath_edges_iff_of_nodup hTree (q0.append q2) hndPA hadj).mp hePA
    rw [SimpleGraph.Walk.edges_append, List.mem_append] at h2
    have hq0 : s(u, v) ∈ q0.edges := h2.resolve_right fun hq2 => by
      simp only [SimpleGraph.Walk.edges_append, List.mem_append] at h1
      rcases h1 with h | h | h
      · exact hdisj02 h hq2
      · exact hdisjS2 h hq2
      · exact hdisj12 h hq2
    exact (mem_treePath_edges_iff_of_nodup hTree (q0.append (qS.append q3)) hndPB hadj).mpr
      (by simp [SimpleGraph.Walk.edges_append, hq0])
  · have hwalk_nil : ∀ {u v : ConnectedComponents W.val.curve.N}
        (w : (dualGraph W.val.curve).Walk u v), w.edges = [] → u = v := by
      intro u v w; cases w <;> simp
    have hqS_ne : qS.edges ≠ [] := fun hemp => hKL_ne_KR (hwalk_nil qS hemp)
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hqS_ne
    obtain ⟨u, v, rfl, hadj⟩ := exists_adj_of_mem_edges he
    refine ⟨s(u, v),
      (mem_treePath_edges_iff_of_nodup hTree (q0.append (qS.append q1)) hndP hadj).mpr
        (by simp [SimpleGraph.Walk.edges_append, he]),
      fun hPA => ?_,
      (mem_treePath_edges_iff_of_nodup hTree (q0.append (qS.append q3)) hndPB hadj).mpr
        (by simp [SimpleGraph.Walk.edges_append, he])⟩
    have h2 := (mem_treePath_edges_iff_of_nodup hTree (q0.append q2) hndPA hadj).mp hPA
    rw [SimpleGraph.Walk.edges_append, List.mem_append] at h2
    rcases h2 with h | h
    · exact hdisj0S h he
    · exact hdisjS2 he h

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingSplitFour
end
