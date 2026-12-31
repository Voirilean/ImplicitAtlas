import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj.TreeCriteria

/-!
# Node-Pairing Criterion from Complementary Mark-Fibres

Characterizes when two points on distinct median components are paired branches of a node
purely in terms of their mark-fibres under `tripleMap`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.HF.TrajDMUniqueSplit

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj

/-- Two points `a ∈ K₁ = tripleMedian M t₁` and `b ∈ K₂ = tripleMedian M t₂` are paired branches
of a node iff `K₁ ≠ K₂` and their mark-fibres under `tripleMap M t₁` and `tripleMap M t₂` are
complements of each other in `Fin n` with at least two marks on each side. -/
lemma paired_iff_mark_fibres_compl {n : ℕ} (M : DM.StableMarked 0 n) (t₁ t₂ : MarkTriple n)
    (a : (⟨compSet M.val.curve (tripleMedian M.val t₁), (isClopen_compSet M.val.curve _).2⟩ :
      TopologicalSpace.Opens M.val.curve.N))
    (b : (⟨compSet M.val.curve (tripleMedian M.val t₂), (isClopen_compSet M.val.curve _).2⟩ :
      TopologicalSpace.Opens M.val.curve.N)) :
    M.val.curve.Paired a.1 b.1 ↔
      tripleMedian M.val t₁ ≠ tripleMedian M.val t₂ ∧
      (∃ l₁ l₂ : Fin n, l₁ ≠ l₂ ∧
        tripleMap M.val t₁ (M.val.mark l₁) = tripleChart M.val t₁ a ∧
        tripleMap M.val t₁ (M.val.mark l₂) = tripleChart M.val t₁ a) ∧
      (∃ l₁ l₂ : Fin n, l₁ ≠ l₂ ∧
        tripleMap M.val t₂ (M.val.mark l₁) = tripleChart M.val t₂ b ∧
        tripleMap M.val t₂ (M.val.mark l₂) = tripleChart M.val t₂ b) ∧
      ∀ l : Fin n,
        (tripleMap M.val t₁ (M.val.mark l) = tripleChart M.val t₁ a) ↔
          (tripleMap M.val t₂ (M.val.mark l) ≠ tripleChart M.val t₂ b) := by
  have hgen : M.val.curve.arithmeticGenus = 0 := by simpa using M.val.genus_eq
  constructor
  · intro hpair
    have ha : a.1 ∈ M.val.curve.branchPoints := ⟨b.1, hpair⟩
    have hb : b.1 ∈ M.val.curve.branchPoints := ⟨a.1, hpair.symm⟩
    have hpa : M.val.curve.partner a.1 = b.1 := M.val.curve.partner_eq hpair
    have hKne : tripleMedian M.val t₁ ≠ tripleMedian M.val t₂ := by
      have hne0 := genus0_no_self_loop hgen ha
      rw [hpa] at hne0
      have haK : ConnectedComponents.mk a.1 = tripleMedian M.val t₁ := a.2
      have hbK : ConnectedComponents.mk b.1 = tripleMedian M.val t₂ := b.2
      rwa [haK, hbK] at hne0
    obtain ⟨l₁, l₂, hl12, hl1, hl2⟩ := exists_two_marks_in_side M ha
    obtain ⟨r₁, r₂, hr12, hr1, hr2⟩ := exists_two_marks_in_side M hb
    refine ⟨hKne,
      ⟨l₁, l₂, hl12, (mark_maps_to_branch_iff M t₁ ha a.2 l₁).2 hl1,
        (mark_maps_to_branch_iff M t₁ ha a.2 l₂).2 hl2⟩,
      ⟨r₁, r₂, hr12, (mark_maps_to_branch_iff M t₂ hb b.2 r₁).2 hr1,
        (mark_maps_to_branch_iff M t₂ hb b.2 r₂).2 hr2⟩,
      fun l => ?_⟩
    have hma := mark_maps_to_branch_iff M t₁ ha a.2 l
    have hmb := mark_maps_to_branch_iff M t₂ hb b.2 l
    rw [show (a : _) = ⟨a.1, a.2⟩ from rfl, show (b : _) = ⟨b.1, b.2⟩ from rfl, ne_eq, hma, hmb]
    have hsp : side hgen hb = (side hgen ha)ᶜ := by
      have hcongr : ∀ x (hx : x ∈ M.val.curve.branchPoints), x = b.1 →
          side hgen hx = side hgen hb := by rintro _ _ rfl; rfl
      exact (hcongr _ (partner_mem_branchPoints ha) hpa).symm.trans (side_partner hgen ha)
    rw [hsp]
    simp only [Set.mem_compl_iff, not_not]
  · rintro ⟨hKne, ⟨l₁, l₂, hl12, hl1, hl2⟩, ⟨r₁, r₂, hr12, hr1, hr2⟩, hcompl⟩
    have ha_br : a.1 ∈ M.val.curve.branchPoints := by
      have hs1 := congrArg Subtype.val ((tripleChart M.val t₁).toEquiv.injective
        ((tripleMap_mark_eq M.val t₁ l₁).symm.trans hl1))
      have hs2 := congrArg Subtype.val ((tripleChart M.val t₁).toEquiv.injective
        ((tripleMap_mark_eq M.val t₁ l₂).symm.trans hl2))
      dsimp only at hs1 hs2
      by_cases h1 : ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes l₁)) =
          tripleMedian M.val t₁
      · rw [specialPointOn_of_eq hgen h1] at hs1
        by_cases h2 : ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes l₂)) =
            tripleMedian M.val t₁
        · rw [specialPointOn_of_eq hgen h2] at hs2
          exact False.elim (hl12 (M.val.legal.1 ((smoothLift_ν _).symm.trans
            ((congrArg M.val.curve.ν (hs1.trans hs2.symm)).trans (smoothLift_ν _)))))
        · rw [specialPointOn_of_ne hgen h2] at hs2
          exact hs2 ▸ dir_mem_branchPoints hgen (Ne.symm h2)
      · rw [specialPointOn_of_ne hgen h1] at hs1
        exact hs1 ▸ dir_mem_branchPoints hgen (Ne.symm h1)
    have hb_br : b.1 ∈ M.val.curve.branchPoints := by
      have hs1 := congrArg Subtype.val ((tripleChart M.val t₂).toEquiv.injective
        ((tripleMap_mark_eq M.val t₂ r₁).symm.trans hr1))
      have hs2 := congrArg Subtype.val ((tripleChart M.val t₂).toEquiv.injective
        ((tripleMap_mark_eq M.val t₂ r₂).symm.trans hr2))
      dsimp only at hs1 hs2
      by_cases h1 : ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes r₁)) =
          tripleMedian M.val t₂
      · rw [specialPointOn_of_eq hgen h1] at hs1
        by_cases h2 : ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes r₂)) =
            tripleMedian M.val t₂
        · rw [specialPointOn_of_eq hgen h2] at hs2
          exact False.elim (hr12 (M.val.legal.1 ((smoothLift_ν _).symm.trans
            ((congrArg M.val.curve.ν (hs1.trans hs2.symm)).trans (smoothLift_ν _)))))
        · rw [specialPointOn_of_ne hgen h2] at hs2
          exact hs2 ▸ dir_mem_branchPoints hgen (Ne.symm h2)
      · rw [specialPointOn_of_ne hgen h1] at hs1
        exact hs1 ▸ dir_mem_branchPoints hgen (Ne.symm h1)
    have hside_compl : ∀ l : Fin n,
        ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes l)) ∈ side hgen ha_br ↔
          ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes l)) ∉ side hgen hb_br := by
      intro l
      rw [← mark_maps_to_branch_iff M t₁ ha_br a.2 l, ← mark_maps_to_branch_iff M t₂ hb_br b.2 l]
      exact hcompl l
    suffices hpa : M.val.curve.partner a.1 = b.1 by
      rw [← hpa]; exact M.val.curve.paired_partner ha_br
    have hdisj : Disjoint (side hgen ha_br) (side hgen hb_br) := by
      by_contra hnot
      rw [Set.not_disjoint_iff] at hnot
      obtain ⟨K, hKa, hKb⟩ := hnot
      by_cases hba : ConnectedComponents.mk b.1 ∈ side hgen ha_br
      · by_cases hab : ConnectedComponents.mk a.1 ∈ side hgen hb_br
        · by_cases hpa_b : ConnectedComponents.mk (M.val.curve.partner a.1) ∈ side hgen hb_br
          · set K₀ := ConnectedComponents.mk (M.val.curve.partner a.1)
            have hK0_ne_b : K₀ ≠ ConnectedComponents.mk b.1 := fun h => (side_spec hgen hb_br).1 (h ▸ hpa_b)
            obtain ⟨hfin0, h30⟩ := specialOn_finite_and_three_le M K₀
            let bad : Set M.val.curve.N := {M.val.curve.partner a.1, dir hgen hK0_ne_b}
            have hbad_le : bad.ncard ≤ 2 :=
              (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
            have hex_q : ∃ q ∈ DM.specialOn M.val K₀, q ∉ bad := by
              by_contra hall
              push_neg at hall
              have hle := Set.ncard_le_ncard hall (Set.toFinite bad)
              omega
            obtain ⟨q, ⟨hqK, hqsp⟩, hqnot⟩ := hex_q
            have hq_ne_pa : q ≠ M.val.curve.partner a.1 := fun h => hqnot (Or.inl h)
            have hq_ne_d : q ≠ dir hgen hK0_ne_b := fun h => hqnot (Or.inr h)
            have hm_both : ∃ m : Fin n,
                ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes m)) ∈ side hgen ha_br ∧
                ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes m)) ∈ side hgen hb_br := by
              rcases hqsp with hq_br | ⟨m, hm⟩
              · obtain ⟨m, _, _, hm_in, _⟩ := exists_two_marks_in_side M hq_br
                refine ⟨m, ?_, ?_⟩
                · exact (side_ssubset_of_adjacent hgen ha_br hq_br hqK hq_ne_pa).1 hm_in
                · have hdisj_qd := side_disjoint_of_same_comp hgen hq_br
                    (dir_mem_branchPoints hgen hK0_ne_b) (hqK.trans (dir_mk hgen hK0_ne_b).symm) hq_ne_d
                  have hmb_not_q : ConnectedComponents.mk b.1 ∉ side hgen hq_br := fun h =>
                    Set.disjoint_left.1 hdisj_qd h (mem_side_dir hgen hK0_ne_b)
                  exact (side_ssubset_of_mem_of_not_mem hgen hb_br hq_br (hqK ▸ hpa_b) hmb_not_q).1 hm_in
              · refine ⟨m, ?_, ?_⟩
                · have hqm : smoothLift (M.val.mark_not_mem_nodes m) = q :=
                    (smoothLift_unique (M.val.mark_not_mem_nodes m) hm.symm).symm
                  rw [hqm, hqK]; exact (side_spec hgen ha_br).2.1
                · have hqm : smoothLift (M.val.mark_not_mem_nodes m) = q :=
                    (smoothLift_unique (M.val.mark_not_mem_nodes m) hm.symm).symm
                  rw [hqm, hqK]; exact hpa_b
            obtain ⟨m, hma, hmb⟩ := hm_both
            exact ((hside_compl m).1 hma) hmb
          · have ha_eq : a.1 = M.val.curve.partner b.1 :=
              (side_spec hgen hb_br).2.2 a.1 ha_br hab hpa_b
            have hside_eq : side hgen ha_br = (side hgen hb_br)ᶜ := by
              have hcongr : ∀ x (hx : x ∈ M.val.curve.branchPoints), x = a.1 →
                  side hgen hx = side hgen ha_br := by rintro _ _ rfl; rfl
              exact (hcongr _ (partner_mem_branchPoints hb_br) ha_eq.symm).symm.trans
                (side_partner hgen hb_br)
            rw [hside_eq] at hKa
            exact hKa hKb
        · have hsub := (side_ssubset_of_mem_of_not_mem hgen ha_br hb_br hba hab).1
          obtain ⟨m, _, _, hm_in, _⟩ := exists_two_marks_in_side M hb_br
          exact ((hside_compl m).1 (hsub hm_in)) hm_in
      · by_cases hab : ConnectedComponents.mk a.1 ∈ side hgen hb_br
        · have hsub := (side_ssubset_of_mem_of_not_mem hgen hb_br ha_br hab hba).1
          obtain ⟨m, _, _, hm_in, _⟩ := exists_two_marks_in_side M ha_br
          exact ((hside_compl m).1 hm_in) (hsub hm_in)
        · let D : Set (ConnectedComponents M.val.curve.N) := side hgen ha_br ∩ side hgen hb_br
          have hDne : D.Nonempty := ⟨K, hKa, hKb⟩
          have hDcne : Dᶜ.Nonempty := ⟨ConnectedComponents.mk a.1, fun h => (side_spec hgen ha_br).1 h.1⟩
          obtain ⟨x, hx_br, hxD, hpxD⟩ := exists_node_crossing_cut M.val.curve D hDne hDcne
          by_cases hpxa : ConnectedComponents.mk (M.val.curve.partner x) ∈ side hgen ha_br
          · have hpxb : ConnectedComponents.mk (M.val.curve.partner x) ∉ side hgen hb_br :=
              fun h => hpxD ⟨hpxa, h⟩
            have hx_eq : x = M.val.curve.partner b.1 := (side_spec hgen hb_br).2.2 x hx_br hxD.2 hpxb
            have hpx_eq : M.val.curve.partner x = b.1 := by rw [hx_eq, M.val.curve.partner_partner]
            exact hba (hpx_eq ▸ hpxa)
          · have hx_eq : x = M.val.curve.partner a.1 := (side_spec hgen ha_br).2.2 x hx_br hxD.1 hpxa
            have hpx_eq : M.val.curve.partner x = a.1 := by rw [hx_eq, M.val.curve.partner_partner]
            by_cases hpxb : ConnectedComponents.mk (M.val.curve.partner x) ∈ side hgen hb_br
            · exact hab (hpx_eq ▸ hpxb)
            · have hx_eq2 : x = M.val.curve.partner b.1 := (side_spec hgen hb_br).2.2 x hx_br hxD.2 hpxb
              have hab_eq : a.1 = b.1 := by
                have := congrArg M.val.curve.partner (hx_eq.symm.trans hx_eq2)
                rwa [M.val.curve.partner_partner, M.val.curve.partner_partner] at this
              exact hKne (a.2.symm.trans ((congrArg ConnectedComponents.mk hab_eq).trans b.2))
    have ha_in_b : ConnectedComponents.mk a.1 ∈ side hgen hb_br := by
      by_contra ha_not_b
      set Ka := ConnectedComponents.mk a.1
      have hKa_ne_b : Ka ≠ ConnectedComponents.mk b.1 := fun h => hKne (a.2.symm.trans (h.trans b.2))
      obtain ⟨hfinA, h3A⟩ := specialOn_finite_and_three_le M Ka
      let bad : Set M.val.curve.N := {a.1, dir hgen hKa_ne_b}
      have hbad_le : bad.ncard ≤ 2 :=
        (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
      have hex_q : ∃ q ∈ DM.specialOn M.val Ka, q ∉ bad := by
        by_contra hall; push_neg at hall
        have hle := Set.ncard_le_ncard hall (Set.toFinite bad); omega
      obtain ⟨q, ⟨hqK, hqsp⟩, hqnot⟩ := hex_q
      have hq_ne_a : q ≠ a.1 := fun h => hqnot (Or.inl h)
      have hq_ne_d : q ≠ dir hgen hKa_ne_b := fun h => hqnot (Or.inr h)
      have hm_neither : ∃ m : Fin n,
          ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes m)) ∉ side hgen ha_br ∧
          ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes m)) ∉ side hgen hb_br := by
        rcases hqsp with hq_br | ⟨m, hm⟩
        · obtain ⟨m, _, _, hm_in, _⟩ := exists_two_marks_in_side M hq_br
          refine ⟨m, ?_, ?_⟩
          · exact Set.disjoint_left.1 (side_disjoint_of_same_comp hgen hq_br ha_br hqK hq_ne_a) hm_in
          · have hdisj_qd := side_disjoint_of_same_comp hgen hq_br (dir_mem_branchPoints hgen hKa_ne_b)
              (hqK.trans (dir_mk hgen hKa_ne_b).symm) hq_ne_d
            have hsub_bd := (side_ssubset_of_mem_of_not_mem hgen (dir_mem_branchPoints hgen hKa_ne_b) hb_br
              (mem_side_dir hgen hKa_ne_b) (by rw [dir_mk hgen hKa_ne_b]; exact ha_not_b)).1
            exact fun h => Set.disjoint_left.1 hdisj_qd hm_in (hsub_bd h)
        · refine ⟨m, ?_, ?_⟩
          · have hqm : smoothLift (M.val.mark_not_mem_nodes m) = q :=
              (smoothLift_unique (M.val.mark_not_mem_nodes m) hm.symm).symm
            rw [hqm, hqK]; exact (side_spec hgen ha_br).1
          · have hqm : smoothLift (M.val.mark_not_mem_nodes m) = q :=
              (smoothLift_unique (M.val.mark_not_mem_nodes m) hm.symm).symm
            rw [hqm, hqK]; exact ha_not_b
      obtain ⟨m, hma, hmb⟩ := hm_neither
      exact hma ((hside_compl m).2 hmb)
    have hpa_not_b : ConnectedComponents.mk (M.val.curve.partner a.1) ∉ side hgen hb_br :=
      Set.disjoint_left.1 hdisj (side_spec hgen ha_br).2.1
    have ha_eq : a.1 = M.val.curve.partner b.1 := (side_spec hgen hb_br).2.2 a.1 ha_br ha_in_b hpa_not_b
    rw [ha_eq, M.val.curve.partner_partner]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj
