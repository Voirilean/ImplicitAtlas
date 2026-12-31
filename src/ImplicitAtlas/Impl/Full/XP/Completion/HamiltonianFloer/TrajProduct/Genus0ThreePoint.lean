import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutchingMap
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereGenus.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Sphere

set_option synthInstance.maxHeartbeats 200000

/-!
# Tree Double-Counting & Canonical `M_{0, 3}` / `δ_{02|13}` (`Genus0ThreePoint`)

1. `tree_subset_sum_deg_le`: for any nonempty vertex subset `U` of a finite tree `G`,
   `∑ v ∈ U, G.degree v ≤ 2 * (U.card - 1) + #{cross edges between U and Uᶜ}`.
2. `P1_3 : StableMarked 0 3`, `stableMarked_0_3_iso_P1_3`, and
   `delta02_13 : StableMarked 0 4 := clutchStable (r_a := 1) (r_b := 1) P1_3 P1_3`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.AN.RiemannSphere
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.DualTree
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.Genus0Rigidity
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutching
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutchingMap

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.Genus0ThreePoint

section TreeCounting

/-- An acyclic finite simple graph on `V` has `|E| + 1 ≤ |V|` when `V` is nonempty.
(Equivalently, `|E| ≤ |V| - 1`.) -/
theorem acyclic_edgeFinset_card_le {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hA : G.IsAcyclic) (hne : Nonempty V) :
    G.edgeFinset.card + 1 ≤ Fintype.card V := by
  classical
  suffices h : ∀ (n : ℕ) (W : Type u) [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj],
      H.IsAcyclic → Fintype.card W = n → 1 ≤ n → H.edgeFinset.card + 1 ≤ n from
    h (Fintype.card V) V G hA rfl Fintype.card_pos
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ h1; omega
  | succ m ih =>
    intro W _ _ H _ hH hcard _
    by_cases hm : m = 0
    · subst hm
      have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hemp : H.edgeFinset = ∅ := by
        ext e; simp only [SimpleGraph.mem_edgeFinset, Finset.not_mem_empty, iff_false]
        induction e using Sym2.ind with
        | _ x y => exact fun hadj => hadj.ne (Subsingleton.elim x y)
      rw [hemp]; simp
    · -- In an acyclic graph on `m + 1 ≥ 2` vertices, there exists a vertex `v` of degree `≤ 1`
      have hleaf : ∃ v : W, H.degree v ≤ 1 := by
        by_contra hall; push_neg at hall
        -- Longest path starting at any `v₀` must end at a vertex of degree ≤ 1, contradiction
        obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
        let S : Finset ℕ := (Finset.range (Fintype.card W + 1)).filter fun k =>
          ∃ (w : W) (p : H.Walk v₀ w), p.IsPath ∧ p.length = k
        have hS0 : 0 ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), v₀, SimpleGraph.Walk.nil,
            SimpleGraph.Walk.IsPath.nil, rfl⟩
        let k := S.max' ⟨0, hS0⟩
        obtain ⟨w, p, hp, hplen⟩ := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, hS0⟩)).2
        have hdeg : 2 ≤ H.degree w := hall w
        rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
        -- Pick a neighbor `x` of `w` different from the penultimate vertex of `p`
        have hex : ∃ x : W, H.Adj w x ∧ s(w, x) ∉ p.edges := by
          cases hrev : p.reverse with
          | nil =>
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset v₀).card)
            refine ⟨x, (SimpleGraph.mem_neighborFinset H v₀ x).mp hx, ?_⟩
            have hp0 : p = SimpleGraph.Walk.nil := by
              rw [← SimpleGraph.Walk.reverse_reverse p, hrev]; rfl
            rw [hp0]; simp
          | @cons _ u _ hwu q' =>
            have hu : u ∈ H.neighborFinset w := (SimpleGraph.mem_neighborFinset H w u).mpr hwu
            have hpos : 0 < ((H.neighborFinset w).erase u).card := by
              rw [Finset.card_erase_of_mem hu]; omega
            obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
            have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
            have hwx : H.Adj w x := (SimpleGraph.mem_neighborFinset H w x).mp (Finset.mem_erase.mp hx).2
            refine ⟨x, hwx, fun hmem => ?_⟩
            have hmem' : s(w, x) ∈ p.reverse.edges := by
              rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]; exact hmem
            rw [hrev, SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem'
            rcases hmem' with heq | hq'
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨_, rfl⟩ | ⟨_, h2⟩
              · exact hxu rfl
              · exact hwx.ne h2.symm
            · have hp_rev : p.reverse.IsPath := hp.reverse
              rw [hrev] at hp_rev
              have hw_mem : w ∈ q'.support :=
                SimpleGraph.Walk.fst_mem_support_of_mem_edges q' (by simpa [Sym2.eq_swap] using hq')
              exact ((SimpleGraph.Walk.cons_isPath_iff _ _).mp hp_rev).2 hw_mem
        obtain ⟨x, hwx, hne_e⟩ := hex
        by_cases hx_mem : x ∈ p.support
        · -- `x` is already in `p.support`, creating a cycle!
          let sub := p.dropUntil x hx_mem
          have hsub_path : sub.IsPath := hp.dropUntil hx_mem
          let cyc : H.Walk w w := SimpleGraph.Walk.cons hwx sub
          have hsub_ne : s(w, x) ∉ sub.edges := fun hm =>
            hne_e (by
              have hsub_e : sub.edges ⊆ p.edges := by
                intro e he
                have hspec := SimpleGraph.Walk.take_spec p hx_mem
                have := congrArg SimpleGraph.Walk.edges hspec
                rw [SimpleGraph.Walk.edges_append] at this
                rw [← this]; exact List.mem_append_right _ he
              exact hsub_e hm)
          have hcyc : cyc.IsCycle := by
            rw [SimpleGraph.Walk.cons_isCycle_iff]
            exact ⟨hsub_path, hsub_ne⟩
          exact hH cyc hcyc
        · -- Extend `p` by `hwx` to a longer path!
          let p' : H.Walk v₀ x := p.concat hwx
          have hp' : p'.IsPath := by
            rw [← SimpleGraph.Walk.isPath_reverse_iff]
            change (p.concat hwx).reverse.IsPath
            rw [SimpleGraph.Walk.reverse_concat]
            exact hp.reverse.cons (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse])
          have hlt : p'.length < Fintype.card W + 1 := by
            have hc := List.Nodup.length_le_card hp'.support_nodup
            rw [SimpleGraph.Walk.length_support] at hc; omega
          have hle : p'.length ≤ k :=
            Finset.le_max' S p'.length (Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hlt, x, p', hp', rfl⟩)
          rw [SimpleGraph.Walk.length_concat] at hle; omega
      obtain ⟨v, hv⟩ := hleaf
      let W' := {w : W // w ≠ v}
      let H' : SimpleGraph W' := H.comap Subtype.val
      have hH' : H'.IsAcyclic := fun u c hc =>
        hH (c.map (SimpleGraph.Hom.comap Subtype.val H))
          (hc.map (f := SimpleGraph.Hom.comap Subtype.val H) Subtype.val_injective)
      have hcard' : Fintype.card W' = m := by
        rw [Fintype.card_subtype_compl, hcard, Fintype.card_unique]; omega
      have hih := ih W' H' hH' hcard' (by omega)
      -- Every edge of `H` is either incident to `v` (at most `H.degree v ≤ 1`) or in `H'`
      let inc : Finset (Sym2 W) := (H.neighborFinset v).image (fun w => s(v, w))
      let emb : Finset (Sym2 W) := H'.edgeFinset.image (Sym2.map Subtype.val)
      have hcov : H.edgeFinset ⊆ inc ∪ emb := by
        intro e he; rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ x y =>
          by_cases hx : x = v
          · subst hx; exact Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨y, (SimpleGraph.mem_neighborFinset H x y).mpr he, rfl⟩)
          · by_cases hy : y = v
            · subst hy; exact Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨x, (SimpleGraph.mem_neighborFinset H y x).mpr he.symm,
                  Sym2.eq_swap⟩)
            · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, rfl⟩)
              rw [SimpleGraph.mem_edgeFinset]; exact he
      have h1 : H.edgeFinset.card ≤ inc.card + emb.card :=
        (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      have h2 : inc.card ≤ 1 := by
        calc inc.card ≤ (H.neighborFinset v).card := Finset.card_image_le
          _ = H.degree v := SimpleGraph.card_neighborFinset_eq_degree H v
          _ ≤ 1 := hv
      have h3 : emb.card ≤ H'.edgeFinset.card := Finset.card_image_le
      omega

/-- Double-counting on any nonempty subset `U` of vertices in a finite acyclic graph `G`:
`∑ v ∈ U, G.degree v ≤ 2 * (U.card - 1) + #{cross edges between U and Uᶜ}`. -/
theorem tree_subset_sum_deg_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hA : G.IsAcyclic)
    (U : Finset V) (hU : U.Nonempty) :
    ∑ v ∈ U, G.degree v ≤
      2 * (U.card - 1) + ((G.edgeFinset.filter fun e => ∃ u ∈ U, ∃ w ∉ U, e = s(u, w)).card) := by
  classical
  let H : SimpleGraph U := G.comap Subtype.val
  have hHA : H.IsAcyclic := fun u c hc =>
    hA (c.map (SimpleGraph.Hom.comap Subtype.val G))
      (hc.map (f := SimpleGraph.Hom.comap Subtype.val G) Subtype.val_injective)
  have hne : Nonempty U := ⟨⟨hU.choose, hU.choose_spec⟩⟩
  have hedge := acyclic_edgeFinset_card_le H hHA hne
  rw [Fintype.card_coe] at hedge
  have hhand : ∑ v : U, H.degree v = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
  let cross : Finset (Sym2 V) := G.edgeFinset.filter fun e => ∃ u ∈ U, ∃ w ∉ U, e = s(u, w)
  have hdeg_split : ∀ v : U, G.degree v.1 =
      H.degree v + ((G.neighborFinset v.1).filter fun w => w ∉ U).card := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree G v.1,
      ← SimpleGraph.card_neighborFinset_eq_degree H v]
    have hsplit := (Finset.filter_card_add_filter_neg_card_eq_card (s := G.neighborFinset v.1) (p := fun w => w ∈ U)).symm
    rw [hsplit]; congr 1
    refine Finset.card_bij (fun w _ => (⟨w, by
      have := (Finset.mem_filter.mp ‹_›).2; exact this⟩ : U)) ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset]
      exact (SimpleGraph.mem_neighborFinset G v.1 w).mp (Finset.mem_filter.mp hw).1
    · intro w₁ _ w₂ _ h; exact congrArg Subtype.val h
    · intro w hw
      refine ⟨w.1, Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G v.1 w.1).mpr
        ((SimpleGraph.mem_neighborFinset H v w).mp hw), w.2⟩, rfl⟩
  have hsum_eq : ∑ v ∈ U, G.degree v =
      (∑ v : U, H.degree v) + ∑ v : U, ((G.neighborFinset v.1).filter fun w => w ∉ U).card := by
    rw [← Finset.sum_attach U (fun v => G.degree v), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => hdeg_split v
  have hcross : (∑ v : U, ((G.neighborFinset v.1).filter fun w => w ∉ U).card) ≤ cross.card := by
    let pairs : Finset (U × V) := Finset.univ.sigma (fun v : U => (G.neighborFinset v.1).filter fun w => w ∉ U)
      |>.map ⟨fun p => (p.1, p.2), fun a b h => by cases a; cases b; cases h; rfl⟩
    have hcard_pairs : pairs.card = ∑ v : U, ((G.neighborFinset v.1).filter fun w => w ∉ U).card := by
      rw [Finset.card_map, Finset.card_sigma]
    rw [← hcard_pairs]
    refine Finset.card_le_card_of_injOn (fun p => s(p.1.1, p.2)) ?_ ?_
    · intro p hp
      obtain ⟨⟨v, w⟩, hvw, rfl⟩ := Finset.mem_map.mp hp
      have ⟨_, hw⟩ := Finset.mem_sigma.mp hvw
      have ⟨hadj, hwU⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset G v.1 w).mp hadj),
        v.1, v.2, w, hwU, rfl⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨⟨v₁, w₁⟩, h₁, rfl⟩ := Finset.mem_map.mp hp₁
      obtain ⟨⟨v₂, w₂⟩, h₂, rfl⟩ := Finset.mem_map.mp hp₂
      have hw₁ : w₁ ∉ U := (Finset.mem_filter.mp (Finset.mem_sigma.mp h₁).2).2
      have hw₂ : w₂ ∉ U := (Finset.mem_filter.mp (Finset.mem_sigma.mp h₂).2).2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hv, hw⟩ | ⟨h1, h2⟩
      · exact Prod.ext (Subtype.ext hv) hw
      · have h1' : v₁.1 = w₂ := h1
        exact absurd (h1' ▸ v₁.2) hw₂
  change ∑ v ∈ U, G.degree v ≤ 2 * (U.card - 1) + cross.card
  omega

end TreeCounting

section CanonicalCurves

/-- The smooth Riemann sphere as a nodal curve. -/
def P1NodalCurve : NodalCurve where
  N := RiemannSphere
  C := RiemannSphere
  ν := id
  isQuotientMap := Topology.IsQuotientMap.id
  connected := inferInstance
  fibre_le_two := fun a b c hab _ => Or.inl hab
  nodes_finite := by
    have : {c : RiemannSphere | ∃ a b : RiemannSphere, a ≠ b ∧ a = c ∧ b = c} = ∅ := by
      ext c; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨a, b, hne, rfl, h⟩; exact hne h.symm
    change ({c : RiemannSphere | ∃ a b : RiemannSphere, a ≠ b ∧ a = c ∧ b = c}).Finite
    rw [this]; exact Set.finite_empty

private theorem P1NodalCurve_nodes : P1NodalCurve.nodes = ∅ := by
  ext c; simp only [NodalCurve.nodes, P1NodalCurve, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨a, b, hne, rfl, h⟩; exact hne h.symm

private theorem P1NodalCurve_arithmeticGenus : P1NodalCurve.arithmeticGenus = 0 := by
  haveI : Unique (ConnectedComponents RiemannSphere) :=
    ⟨⟨ConnectedComponents.mk OnePoint.infty⟩, fun K => by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
      exact ConnectedComponents.coe_eq_coe'.mpr (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)⟩
  have h0 : P1NodalCurve.numNodes = 0 := by
    unfold NodalCurve.numNodes; rw [P1NodalCurve_nodes, Set.ncard_empty]
  have h1 : P1NodalCurve.numComponents = 1 := by
    change Nat.card (ConnectedComponents RiemannSphere) = 1
    exact Nat.card_unique
  have hgen : ∀ K : ConnectedComponents P1NodalCurve.N, P1NodalCurve.componentGenus K = 0 := by
    intro K; unfold NodalCurve.componentGenus
    have hK : ∀ x : RiemannSphere, ConnectedComponents.mk x = K := fun _ => Subsingleton.elim _ _
    let homeo : ↥(ConnectedComponents.mk ⁻¹' {K} : Set RiemannSphere) ≃ₜ RiemannSphere :=
      { toEquiv := ⟨Subtype.val, fun x => ⟨x, hK x⟩, fun x => Subtype.ext rfl, fun _ => rfl⟩
        continuous_toFun := continuous_subtype_val
        continuous_invFun := continuous_id.subtype_mk _ }
    rw [WT.finrank_HQ_congr homeo,
      ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereGenus.riemannSphere_genus_zero]
  unfold NodalCurve.arithmeticGenus
  simp only [hgen, Nat.cast_zero, finsum_zero, h0, h1, Nat.cast_zero, Nat.cast_one]
  omega

/-- Canonical 3-pointed Riemann sphere `(ℙ¹, 0, 1, ∞)`. -/
def P1_3_curve : MarkedCurve 0 3 where
  curve := P1NodalCurve
  mark i := match i with
    | ⟨0, _⟩ => OnePoint.some (0 : ℂ)
    | ⟨1, _⟩ => OnePoint.some (1 : ℂ)
    | ⟨2, _⟩ => (OnePoint.infty : RiemannSphere)
  legal := by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd (Option.some.inj hij) zero_ne_one
      · exact absurd hij (Option.some_ne_none _)
      · exact absurd (Option.some.inj hij) one_ne_zero
      · rfl
      · exact absurd hij (Option.some_ne_none _)
      · exact absurd hij.symm (Option.some_ne_none _)
      · exact absurd hij.symm (Option.some_ne_none _)
      · rfl
    · intro i hnode
      have : P1NodalCurve.nodes = ∅ := P1NodalCurve_nodes
      change _ ∈ P1NodalCurve.nodes at hnode
      rw [this] at hnode; exact hnode
  genus_eq := P1NodalCurve_arithmeticGenus

/-- The unique (up to isomorphism) 3-pointed stable genus-0 curve `P1_3 : StableMarked 0 3`. -/
def P1_3 : StableMarked 0 3 := ⟨P1_3_curve, by
  refine genusZero_isStable_of_noUnstable P1_3_curve fun K h => ?_
  haveI : ConnectedSpace P1_3_curve.curve.N := inferInstanceAs (ConnectedSpace RiemannSphere)
  have hsub : Set.range P1_3_curve.mark ⊆ specialOn P1_3_curve K := by
    rintro _ ⟨i, rfl⟩
    refine ⟨?_, Or.inr ⟨i, rfl⟩⟩
    obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe K
    rw [← hx]
    exact ConnectedComponents.coe_eq_coe'.mpr (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
  have hfin : (specialOn P1_3_curve K).Finite := by
    refine (Set.finite_range P1_3_curve.mark).subset ?_
    rintro x ⟨_, ⟨a', hne, hν⟩ | ⟨i, hi⟩⟩
    · exact absurd (show x = a' from hν) hne
    · exact ⟨i, hi⟩
  have hle := Set.ncard_le_ncard hsub hfin
  have hcard : (Set.range P1_3_curve.mark).ncard = 3 := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ P1_3_curve.legal.1, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have h2 := h.2.2
  omega⟩

/-- Every 3-pointed stable genus-0 curve is isomorphic to `P1_3`. -/
theorem stableMarked_0_3_iso_P1_3 (A : StableMarked 0 3) :
    Nonempty (MarkedCurve.Iso A.val P1_3.val) :=
  ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.sphere_iso A P1_3

/-- The boundary curve `δ_{02|13} ∈ M̄_{0, 4}`: two `ℙ¹` components glued at a node,
with marks `0, 2` on the left component and `1, 3` on the right component. -/
def delta02_13 : StableMarked 0 4 :=
  clutchStable (r_a := 1) (r_b := 1) P1_3 P1_3

end CanonicalCurves

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.Genus0ThreePoint
end
