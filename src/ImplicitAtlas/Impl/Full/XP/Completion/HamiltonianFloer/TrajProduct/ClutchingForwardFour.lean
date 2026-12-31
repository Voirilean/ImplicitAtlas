import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingForward

set_option synthInstance.maxHeartbeats 200000

/-!
# Four-Point Stabilization of Clutched Curves (`ClutchingForwardFour`)
Proves that stabilizing `clutchCurve X Y` to any 4 marks `(0, 1, 2 + i, 2 + r_a + j)` yields
`≅ delta02_13`.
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
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingForward

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingForwardFour

/-- Stabilizing `clutchCurve X Y` to any 4 marks `(0, 1, 2 + i, 2 + r_a + j)` yields `≅ delta02_13`. -/
theorem clutchCurve_stabilize_four {r_a r_b : ℕ}
    (X : StableMarked 0 (2 + r_a)) (Y : StableMarked 0 (2 + r_b))
    (i : Fin r_a) (j : Fin r_b) (B : StableMarked 0 4)
    {p : (clutchCurve X.val Y.val).curve.C → B.val.curve.C}
    (hp : Contraction (ClutchingContr.restrictMarks (clutchCurve X.val Y.val) (fourMarkEmb r_a r_b i j)) B.val p) :
    Nonempty (MarkedCurve.Iso B.val delta02_13.val) := by
  have c := contr_of_contraction hp
  obtain ⟨S, f, j_sec, hS, hc, hf, hj, hs, hr⟩ := c.sect
  have hjν : ∀ y : B.val.curve.N, B.val.curve.ν y = p ((clutchNodalCurve X.val Y.val).ν (j_sec y)) :=
    fun y => by have h1 := (hr (j_sec y) (hs y).1).2; rwa [(hs y).2] at h1
  let rep : ConnectedComponents B.val.curve.N → B.val.curve.N :=
    Function.surjInv ConnectedComponents.surjective_coe
  have hrep : ∀ L, ConnectedComponents.mk (rep L) = L :=
    Function.surjInv_eq ConnectedComponents.surjective_coe
  let isL : ConnectedComponents B.val.curve.N → Bool := fun L => (j_sec (rep L)).isLeft
  have hisL : ∀ y : B.val.curve.N, (j_sec y).isLeft = isL (ConnectedComponents.mk y) := fun y =>
    section_isLeft_const hj.continuous (hrep _).symm
  have hmk0 : (clutchCurve X.val Y.val).mark (fourMarkEmb r_a r_b i j ⟨0, by omega⟩) ∈
      Set.range (clutchInl X.val Y.val) := ⟨X.val.mark ⟨0, by omega⟩, by simp [clutchCurve, clutchMark, fourMarkEmb]⟩
  have hmk2 : (clutchCurve X.val Y.val).mark (fourMarkEmb r_a r_b i j ⟨2, by omega⟩) ∈
      Set.range (clutchInl X.val Y.val) := by
    refine ⟨X.val.mark ⟨2 + i.val, by omega⟩, ?_⟩
    unfold clutchCurve clutchMark fourMarkEmb; dsimp only [Function.Embedding.coeFn_mk]
    have h1 : ¬ 2 + i.val = 0 := by omega
    have h2 : ¬ 2 + i.val = 1 := by omega
    have h3 : 2 + i.val < 2 + r_a := by omega
    simp only [dif_neg h1, dif_neg h2, dif_pos h3]
  have hmk1 : (clutchCurve X.val Y.val).mark (fourMarkEmb r_a r_b i j ⟨1, by omega⟩) ∈
      Set.range (clutchInr X.val Y.val) := ⟨Y.val.mark ⟨1, by omega⟩, by simp [clutchCurve, clutchMark, fourMarkEmb]⟩
  have hmk3 : (clutchCurve X.val Y.val).mark (fourMarkEmb r_a r_b i j ⟨3, by omega⟩) ∈
      Set.range (clutchInr X.val Y.val) := by
    refine ⟨Y.val.mark ⟨2 + r_a + j.val - r_a, by omega⟩, ?_⟩
    unfold clutchCurve clutchMark fourMarkEmb; dsimp only [Function.Embedding.coeFn_mk]
    have h1 : ¬ 2 + r_a + j.val = 0 := by omega
    have h2 : ¬ 2 + r_a + j.val = 1 := by omega
    have h3 : ¬ 2 + r_a + j.val < 2 + r_a := by omega
    simp only [dif_neg h1, dif_neg h2, dif_neg h3]
  have hexL : ∃ L, isL L = true := by
    by_contra hall; push_neg at hall
    have h0 : B.val.mark ⟨0, by omega⟩ = p (clutchNode X.val Y.val) := by
      obtain ⟨y, hy⟩ := B.val.curve.ν_surjective (B.val.mark ⟨0, by omega⟩)
      have hyF : (j_sec y).isLeft = false := by rw [hisL]; exact Bool.eq_false_iff.mpr (hall _)
      have hpm : p ((clutchCurve X.val Y.val).mark (fourMarkEmb r_a r_b i j ⟨0, by omega⟩)) = B.val.mark ⟨0, by omega⟩ :=
        hp.marks ⟨0, by omega⟩
      exact hpm.symm.trans (cross_hits_qStar c hmk0 (mem_range_inr_of_isLeft hyF) (by rw [hpm, ← hy, hjν]))
    have h2 : B.val.mark ⟨2, by omega⟩ = p (clutchNode X.val Y.val) := by
      obtain ⟨y, hy⟩ := B.val.curve.ν_surjective (B.val.mark ⟨2, by omega⟩)
      have hyF : (j_sec y).isLeft = false := by rw [hisL]; exact Bool.eq_false_iff.mpr (hall _)
      have hpm : p ((clutchCurve X.val Y.val).mark (fourMarkEmb r_a r_b i j ⟨2, by omega⟩)) = B.val.mark ⟨2, by omega⟩ :=
        hp.marks ⟨2, by omega⟩
      exact hpm.symm.trans (cross_hits_qStar c hmk2 (mem_range_inr_of_isLeft hyF) (by rw [hpm, ← hy, hjν]))
    have := congrArg Fin.val (B.val.legal.1 (h0.trans h2.symm)); simp at this
  have hexR : ∃ L, isL L = false := by
    by_contra hall; push_neg at hall
    have h1 : B.val.mark ⟨1, by omega⟩ = p (clutchNode X.val Y.val) := by
      obtain ⟨y, hy⟩ := B.val.curve.ν_surjective (B.val.mark ⟨1, by omega⟩)
      have hyT : (j_sec y).isLeft = true := by rw [hisL]; exact Bool.eq_true_of_not_eq_false (hall _)
      have hpm : p ((clutchCurve X.val Y.val).mark (fourMarkEmb r_a r_b i j ⟨1, by omega⟩)) = B.val.mark ⟨1, by omega⟩ :=
        hp.marks ⟨1, by omega⟩
      exact (hy.symm.trans (hjν y)).trans
        (cross_hits_qStar c (mem_range_inl_of_isLeft hyT) hmk1 (by rw [hpm, ← hy, hjν]))
    have h3 : B.val.mark ⟨3, by omega⟩ = p (clutchNode X.val Y.val) := by
      obtain ⟨y, hy⟩ := B.val.curve.ν_surjective (B.val.mark ⟨3, by omega⟩)
      have hyT : (j_sec y).isLeft = true := by rw [hisL]; exact Bool.eq_true_of_not_eq_false (hall _)
      have hpm : p ((clutchCurve X.val Y.val).mark (fourMarkEmb r_a r_b i j ⟨3, by omega⟩)) = B.val.mark ⟨3, by omega⟩ :=
        hp.marks ⟨3, by omega⟩
      exact (hy.symm.trans (hjν y)).trans
        (cross_hits_qStar c (mem_range_inl_of_isLeft hyT) hmk3 (by rw [hpm, ← hy, hjν]))
    have := congrArg Fin.val (B.val.legal.1 (h1.trans h3.symm)); simp at this
  obtain ⟨L₁, hL₁⟩ := hexL; obtain ⟨L₀, hL₀⟩ := hexR
  have hconn := (genusZero_tree_facts B.val.curve B.val.genus_eq).2.2.2.2.isConnected
  obtain ⟨La, Lb, hLa, hLb, hadj⟩ := exists_crossing_edge hconn isL hL₁ hL₀
  obtain ⟨_, aL, aR, hp0, haL, haR⟩ := (dualGraph_adj_iff B.val.curve La Lb).mp hadj
  have haL' : isL (ConnectedComponents.mk aL) = true := by rw [haL]; exact hLa
  have haR' : isL (ConnectedComponents.mk aR) = false := by rw [haR]; exact hLb
  have hq_eq : B.val.curve.ν aL = p (clutchNode X.val Y.val) := by
    have h1 : (j_sec aL).isLeft = true := by rw [hisL, haL']
    have h2 : (j_sec aR).isLeft = false := by rw [hisL, haR']
    rw [hjν aL]; exact cross_hits_qStar c (mem_range_inl_of_isLeft h1) (mem_range_inr_of_isLeft h2)
      (by rw [← hjν aL, ← hjν aR, hp0.2])
  have hq_node : p (clutchNode X.val Y.val) ∈ B.val.curve.nodes :=
    ⟨aL, aR, hp0.1, hq_eq, by rw [← hp0.2, hq_eq]⟩
  have hcross : ∀ x y : B.val.curve.N,
      isL (ConnectedComponents.mk x) = true → isL (ConnectedComponents.mk y) = false →
      B.val.curve.ν x = B.val.curve.ν y → x = aL ∧ y = aR := fun x y hx hy hxy => by
    have h1 : (j_sec x).isLeft = true := by rw [hisL, hx]
    have h2 : (j_sec y).isLeft = false := by rw [hisL, hy]
    have hxq : B.val.curve.ν x = B.val.curve.ν aL := by
      rw [hq_eq, hjν x]; exact cross_hits_qStar c (mem_range_inl_of_isLeft h1) (mem_range_inr_of_isLeft h2)
        (by rw [← hjν x, ← hjν y, hxy])
    have hx' : x = aL := (pair_eq_of_fibre_le_two hp0.1 hp0.2 hxq).resolve_right (fun h => by
      rw [h, haR'] at hx; exact absurd hx (by decide))
    have hy' : y = aR := (pair_eq_of_fibre_le_two hp0.1 hp0.2 (hxy.symm.trans hxq)).resolve_left (fun h => by
      rw [h, haL'] at hy; exact absurd hy (by decide))
    exact ⟨hx', hy'⟩
  let D : NodeSplitData (r_a := 1) (r_b := 1) B :=
    { isLeft := isL, aL := aL, aR := aR, haL := haL', haR := haR', hν_eq := hp0.2
      hcross := hcross
      hconnL := preconnected_side_of_unique_crossing B.val.genus_eq isL aL aR haL' haR' hcross true
      hconnR := preconnected_side_of_unique_crossing B.val.genus_eq isL aL aR haL' haR' hcross false
      hmarkL := fun k hk => by
        obtain ⟨x, hx⟩ := B.val.curve.ν_surjective (B.val.mark ⟨k.val, by omega⟩)
        refine ⟨x, ?_, hx⟩
        cases h : isL (ConnectedComponents.mk x)
        · exfalso
          have hxR : (j_sec x).isLeft = false := by rw [hisL, h]
          have hmk : (clutchCurve X.val Y.val).mark (fourMarkEmb r_a r_b i j ⟨k.val, by omega⟩) ∈
              Set.range (clutchInl X.val Y.val) := by
            fin_cases k
            · exact hmk0
            · exact absurd rfl hk
            · exact hmk2
          have hpm : p ((clutchCurve X.val Y.val).mark (fourMarkEmb r_a r_b i j ⟨k.val, by omega⟩)) =
              B.val.mark ⟨k.val, by omega⟩ := hp.marks ⟨k.val, by omega⟩
          have hq : B.val.mark ⟨k.val, by omega⟩ = p (clutchNode X.val Y.val) :=
            hpm.symm.trans (cross_hits_qStar c hmk (mem_range_inr_of_isLeft hxR) (by rw [hpm, ← hx, hjν]))
          exact B.val.mark_not_mem_nodes _ (hq ▸ hq_node)
        · rfl
      hmarkR := fun k hk => by
        obtain ⟨y, hy⟩ := B.val.curve.ν_surjective (B.val.mark ⟨if k.val = 1 then 1 else k.val + 1, by split_ifs <;> omega⟩)
        refine ⟨y, ?_, hy⟩
        cases h : isL (ConnectedComponents.mk y)
        · rfl
        · exfalso
          have hyL : (j_sec y).isLeft = true := by rw [hisL, h]
          have hmk : (clutchCurve X.val Y.val).mark (fourMarkEmb r_a r_b i j
              ⟨if k.val = 1 then 1 else k.val + 1, by split_ifs <;> omega⟩) ∈
              Set.range (clutchInr X.val Y.val) := by
            fin_cases k
            · exact absurd rfl hk
            · exact hmk1
            · exact hmk3
          have hpm : p ((clutchCurve X.val Y.val).mark (fourMarkEmb r_a r_b i j
              ⟨if k.val = 1 then 1 else k.val + 1, by split_ifs <;> omega⟩)) =
              B.val.mark ⟨if k.val = 1 then 1 else k.val + 1, by split_ifs <;> omega⟩ :=
            hp.marks ⟨if k.val = 1 then 1 else k.val + 1, by split_ifs <;> omega⟩
          have hq : B.val.mark ⟨if k.val = 1 then 1 else k.val + 1, by split_ifs <;> omega⟩ =
              p (clutchNode X.val Y.val) :=
            (hy.symm.trans (hjν y)).trans
              (cross_hits_qStar c (mem_range_inl_of_isLeft hyL) hmk (by rw [hpm, ← hy, hjν]))
          exact B.val.mark_not_mem_nodes _ (hq ▸ hq_node) }
  obtain ⟨eL⟩ := stableMarked_0_3_iso_P1_3 (splitLeft D)
  obtain ⟨eR⟩ := stableMarked_0_3_iso_P1_3 (splitRight D)
  exact ⟨(splitIso D).trans (clutchIso eL eR)⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingForwardFour
end
