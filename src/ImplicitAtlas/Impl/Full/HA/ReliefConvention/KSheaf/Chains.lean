import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ChainAxioms.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ReliefStalks.Proof

/-!
# Chain-level vanishing of relative singular homology in high degrees

`Van R d Z` says that every relative `j`-cycle of `(Y, Y ∖ Z)` bounds for `j > d`.
It is stable under unions of closed sets when it also holds for the intersection
(Mayer–Vietoris raises the degree on the intersection), passes through excision and
homeomorphisms, and propagates from compacta to closed sets.
-/

noncomputable section
set_option linter.unusedSectionVars false

open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.XP.ReliefStalks
open scoped Topology

namespace ImplicitAtlas.Impl.Full.HA.ReliefConvention.KSheafAux

variable (R : Type) [CommRing R]
variable {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y']

/-! ## Supported chains -/

theorem mem_supp_iff (S : Set Y) (n : ℕ) (c : singularChain R Y n) :
    c ∈ supp R S n ↔ ∀ σ ∈ (show C(Pt n, Y) →₀ R from c).support, Set.range σ ⊆ S :=
  Iff.rfl

theorem supp_top {n : ℕ} (c : singularChain R Y n) : c ∈ supp R (Set.univ : Set Y) n :=
  (mem_supp_iff R _ _ _).2 fun _ _ => Set.subset_univ _

theorem supp_mono' {S T : Set Y} (h : S ⊆ T) {n : ℕ} {c : singularChain R Y n}
    (hc : c ∈ supp R S n) : c ∈ supp R T n :=
  (mem_supp_iff R _ _ _).2 fun σ hσ => ((mem_supp_iff R _ _ _).1 hc σ hσ).trans h

theorem push_mapsTo (f : C(Y, Y')) {S : Set Y} {T : Set Y'} (h : Set.MapsTo f S T) {n : ℕ}
    {c : singularChain R Y n} (hc : c ∈ supp R S n) : push R n f c ∈ supp R T n := by
  have hle : supp R S n ≤ (supp R T n).comap (push R n f) := by
    refine supp_le_of_single R _ fun σ hσ => ?_
    rw [Submodule.mem_comap, push_single]
    refine single_mem_supp R ?_ 1
    rintro _ ⟨u, rfl⟩
    exact h (hσ ⟨u, rfl⟩)
  exact hle hc

theorem exists_lift (S : Set Y) {n : ℕ} {c : singularChain R Y n} (hc : c ∈ supp R S n) :
    ∃ c' : singularChain R ↥S n, push R n (incl S) c' = c :=
  supp_le_range R S n hc

theorem push_id_apply (n : ℕ) (c : singularChain R Y n) :
    push R n (ContinuousMap.id Y) c = c := by
  refine chain_induction R n (P := fun c => push R n (ContinuousMap.id Y) c = c) ?_ ?_ ?_ c
  · simp only [map_zero]
  · intro x y hx hy
    simp only [map_add, hx, hy]
  · intro σ a
    rw [push_single]
    rfl

/-- Small simplices for a two member open cover of the support. -/
theorem small_two {U V : Set Y} (hU : IsOpen U) (hV : IsOpen V) (k : ℕ)
    (z : singularChain R Y (k+1)) (hz : z ∈ supp R (U ∪ V) (k+1))
    {p q : singularChain R Y k} (hp : p ∈ supp R U k) (hq : q ∈ supp R V k)
    (h : bd R k z = p + q) :
    ∃ u ∈ supp R U (k+1), ∃ v ∈ supp R V (k+1), ∃ w ∈ supp R (U ∪ V) (k+2),
      z = u + v + bd R (k+1) w := by
  obtain ⟨z', hz'⟩ := exists_lift R (U ∪ V) hz
  obtain ⟨a, ha⟩ := exists_lift R U hp
  obtain ⟨b, hb⟩ := exists_lift R V hq
  have e : bd R k z' =
      push R k (OpenMV.openIncl (Set.subset_union_left (s := U) (t := V))) a -
        push R k (OpenMV.openIncl (Set.subset_union_right (s := U) (t := V))) (-b) := by
    apply push_injective k (f := incl (U ∪ V)) Subtype.val_injective
    rw [← push_bd, hz', h, map_sub, ← push_comp, ← push_comp, map_neg, sub_neg_eq_add,
      ← ha, ← hb]
    rfl
  obtain ⟨u, v, w, huvw⟩ := OpenMV.cover_step R U V hU hV k z' a (-b) e
  refine ⟨push R (k+1) (incl U) u, push_mem_supp R U _ u,
    -push R (k+1) (incl V) v, neg_mem (push_mem_supp R V _ v),
    push R (k+2) (incl (U ∪ V)) w, push_mem_supp R _ _ w, ?_⟩
  rw [← hz', huvw, map_add, map_sub, ← push_comp, ← push_comp, ← push_bd, ← sub_eq_add_neg]
  rfl

/-! ## Relative vanishing -/

/-- Every relative `j`-cycle of `(Y, Y ∖ Z)` bounds, for all `j > d`. -/
def Van (d : ℕ) (Z : Set Y) : Prop :=
  ∀ k, d ≤ k → ∀ c : singularChain R Y (k+1), bd R k c ∈ supp R Zᶜ k →
    ∃ t : singularChain R Y (k+2), ∃ a ∈ supp R Zᶜ (k+1), c = bd R (k+1) t + a

theorem van_empty (d : ℕ) : Van R d (∅ : Set Y) := fun _ _ c _ =>
  ⟨0, c, by rw [Set.compl_empty]; exact supp_top R c, by rw [map_zero, zero_add]⟩

theorem van_glue {A B : Set Y} (hA : IsClosed A) (hB : IsClosed B) {d k : ℕ} (hk : d ≤ k)
    (hAB : Van R d (A ∩ B)) (c : singularChain R Y (k+1))
    (t1 t2 : singularChain R Y (k+2)) (a1 a2 : singularChain R Y (k+1))
    (ha1 : a1 ∈ supp R Aᶜ (k+1)) (ha2 : a2 ∈ supp R Bᶜ (k+1))
    (h1 : c = bd R (k+1) t1 + a1) (h2 : c = bd R (k+1) t2 + a2) :
    ∃ t : singularChain R Y (k+2), ∃ a ∈ supp R (A ∪ B)ᶜ (k+1), c = bd R (k+1) t + a := by
  have hAc : Aᶜ ⊆ (A ∩ B)ᶜ := Set.compl_subset_compl.2 Set.inter_subset_left
  have hBc : Bᶜ ⊆ (A ∩ B)ᶜ := Set.compl_subset_compl.2 Set.inter_subset_right
  have h12 : bd R (k+1) (t1 - t2) = a2 - a1 := by
    rw [map_sub, sub_eq_sub_iff_add_eq_add]
    exact (h1.symm.trans h2).trans (add_comm _ _)
  have hrel : bd R (k+1) (t1 - t2) ∈ supp R (A ∩ B)ᶜ (k+1) := by
    rw [h12]
    exact sub_mem (supp_mono' R hBc ha2) (supp_mono' R hAc ha1)
  obtain ⟨s, e, he, hse⟩ := hAB (k+1) (by omega) (t1 - t2) hrel
  have hbe : bd R (k+1) e = -a1 + a2 := by
    have h3 := congrArg (bd R (k+1)) hse
    rw [map_add, bd_bd, zero_add] at h3
    rw [← h3, h12]
    abel
  rw [Set.compl_inter] at he
  obtain ⟨u, hu, v, hv, w, _, huv⟩ := small_two R hA.isOpen_compl hB.isOpen_compl (k+1) e he
    (p := -a1) (q := a2) (neg_mem ha1) ha2 hbe
  refine ⟨t1 - u, c - bd R (k+1) (t1 - u), ?_, by abel⟩
  rw [Set.compl_union]
  refine OpenMV.mem_supp_inter R ?_ ?_
  · have h4 : c - bd R (k+1) (t1 - u) = a1 + bd R (k+1) u := by
      rw [map_sub, h1]
      abel
    rw [h4]
    exact add_mem ha1 (bd_mem_supp R hu)
  · have ht1 : t1 - u = t2 + bd R (k+2) s + v + bd R (k+2) w := by
      have h5 : t1 - t2 = bd R (k+2) s + (u + v + bd R (k+2) w) := by rw [hse, huv]
      rw [sub_eq_iff_eq_add] at h5
      rw [h5]
      abel
    have h6 : c - bd R (k+1) (t1 - u) = a2 - bd R (k+1) v := by
      rw [ht1]
      simp only [map_add, bd_bd, add_zero]
      rw [h2]
      abel
    rw [h6]
    exact sub_mem ha2 (bd_mem_supp R hv)

theorem van_union {A B : Set Y} (hA : IsClosed A) (hB : IsClosed B) {d : ℕ}
    (h1 : Van R d A) (h2 : Van R d B) (h3 : Van R d (A ∩ B)) : Van R d (A ∪ B) := by
  intro k hk c hc
  have hcA : bd R k c ∈ supp R Aᶜ k :=
    supp_mono' R (Set.compl_subset_compl.2 Set.subset_union_left) hc
  have hcB : bd R k c ∈ supp R Bᶜ k :=
    supp_mono' R (Set.compl_subset_compl.2 Set.subset_union_right) hc
  obtain ⟨t1, a1, ha1, e1⟩ := h1 k hk c hcA
  obtain ⟨t2, a2, ha2, e2⟩ := h2 k hk c hcB
  exact van_glue R hA hB hk h3 c t1 t2 a1 a2 ha1 ha2 e1 e2

/-- Compacta control all closed sets. -/
theorem van_closed_of_compact [T2Space Y] [LocallyCompactSpace Y] {d : ℕ}
    (h : ∀ K : Set Y, IsCompact K → Van R d K) (Z : Set Y) (hZ : IsClosed Z) : Van R d Z := by
  intro k hk c hc
  set S : Set Y := ⋃ σ ∈ (show C(Pt (k+1), Y) →₀ R from c).support, Set.range σ with hSdef
  have hS : IsCompact S := by
    haveI : CompactSpace (Pt (k+1)) := ImplicitAtlas.Full.HA.compactSpace_simplex (k+1)
    exact (Finset.isCompact_biUnion _ fun σ _ => isCompact_range σ.continuous)
  obtain ⟨F, hF, hSF⟩ := exists_compact_superset hS
  have hA : IsCompact (Z ∩ F) := hF.inter_left hZ
  have hB : IsClosed (Z \ interior F) := hZ.sdiff isOpen_interior
  have hAB : IsCompact ((Z ∩ F) ∩ (Z \ interior F)) := hA.inter_right hB
  have hU : (Z ∩ F) ∪ (Z \ interior F) = Z := by
    ext y
    constructor
    · rintro (hy | hy)
      exacts [hy.1, hy.1]
    · intro hy
      by_cases h' : y ∈ interior F
      exacts [Or.inl ⟨hy, interior_subset h'⟩, Or.inr ⟨hy, h'⟩]
  have hcB : c ∈ supp R (Z \ interior F)ᶜ (k+1) := by
    refine (mem_supp_iff R _ _ _).2 fun σ hσ y hy hyB => hyB.2 (hSF ?_)
    exact Set.mem_biUnion hσ hy
  have hcA : bd R k c ∈ supp R (Z ∩ F)ᶜ k :=
    supp_mono' R (Set.compl_subset_compl.2 Set.inter_subset_left) hc
  obtain ⟨t1, a1, ha1, e1⟩ := h _ hA k hk c hcA
  have h7 := van_glue R hA.isClosed hB hk (h _ hAB) c t1 0 a1 c ha1 hcB e1
    (by rw [map_zero, zero_add])
  rwa [hU] at h7

/-- Local vanishing for compacta implies vanishing for all compacta. -/
theorem van_compact_of_local [T2Space Y] {d : ℕ}
    (loc : ∀ y : Y, ∃ L : Set Y, IsCompact L ∧ L ∈ 𝓝 y ∧
      ∀ K : Set Y, K ⊆ L → IsCompact K → Van R d K)
    (K : Set Y) (hK : IsCompact K) : Van R d K := by
  choose L hLc hLn hL using loc
  obtain ⟨t, _, ht⟩ := hK.elim_nhds_subcover L (fun x _ => hLn x)
  have key : ∀ t : Finset Y, ∀ K : Set Y, IsCompact K → K ⊆ ⋃ x ∈ t, L x → Van R d K := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty =>
      intro K _ h
      simp only [Finset.not_mem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
        Set.subset_empty_iff] at h
      subst h
      exact van_empty R d
    | @insert a s _ ih =>
      intro K hK h
      rw [Finset.set_biUnion_insert] at h
      have h1 : IsCompact (K ∩ L a) := hK.inter_right (hLc a).isClosed
      have h2 : IsCompact (K ∩ ⋃ x ∈ s, L x) :=
        hK.inter_right (isClosed_biUnion_finset fun x _ => (hLc x).isClosed)
      have h3 : IsCompact ((K ∩ L a) ∩ (K ∩ ⋃ x ∈ s, L x)) := h1.inter_right h2.isClosed
      have hU : (K ∩ L a) ∪ (K ∩ ⋃ x ∈ s, L x) = K := by
        rw [← Set.inter_union_distrib_left, Set.inter_eq_left.2 h]
      have h4 := van_union R h1.isClosed h2.isClosed (d := d)
        (hL a _ Set.inter_subset_right h1) (ih _ h2 Set.inter_subset_right)
        (hL a _ (Set.inter_subset_left.trans Set.inter_subset_right) h3)
      rwa [hU] at h4
  exact key t K hK ht

/-! ## Excision and transport -/

theorem van_of_open {W K : Set Y} (hW : IsOpen W) (hK : IsClosed K) (hKW : K ⊆ W) {d : ℕ}
    (h : Van R d (Subtype.val ⁻¹' K : Set ↥W)) : Van R d K := by
  intro k hk c hc
  have hcov : c ∈ supp R (W ∪ Kᶜ) (k+1) := by
    refine (mem_supp_iff R _ _ _).2 fun σ _ y _ => ?_
    by_cases hy : y ∈ K
    exacts [Or.inl (hKW hy), Or.inr hy]
  obtain ⟨u, hu, v, hv, w, _, e⟩ := small_two R hW hK.isOpen_compl k c hcov
    (p := 0) (q := bd R k c) (zero_mem _) hc (zero_add _).symm
  obtain ⟨u', hu'⟩ := exists_lift R W hu
  have hbu : bd R k u' ∈ supp R (Subtype.val ⁻¹' K : Set ↥W)ᶜ k := by
    rw [← Set.preimage_compl]
    refine supp_reflect R W Kᶜ k _ ?_
    rw [← push_bd, hu']
    have h1 : bd R k u = bd R k c - bd R k v := by
      rw [e, map_add, map_add, bd_bd]
      abel
    rw [h1]
    exact sub_mem hc (bd_mem_supp R hv)
  obtain ⟨t, a, ha, e'⟩ := h k hk u' hbu
  refine ⟨push R (k+2) (incl W) t + w, push R (k+1) (incl W) a + v, add_mem ?_ hv, ?_⟩
  · exact push_mapsTo R (incl W) (S := (Subtype.val ⁻¹' K : Set ↥W)ᶜ) (fun x hx => hx) ha
  · rw [e, ← hu', e', map_add, map_add, ← push_bd]
    abel

theorem van_restrict {V K : Set Y} (hV : IsOpen V) (hK : IsClosed K) (hKV : K ⊆ V) {d : ℕ}
    (h : Van R d K) : Van R d (Subtype.val ⁻¹' K : Set ↥V) := by
  intro k hk c hc
  have hcY : bd R k (push R (k+1) (incl V) c) ∈ supp R Kᶜ k := by
    rw [push_bd]
    exact push_mapsTo R (incl V) (S := (Subtype.val ⁻¹' K : Set ↥V)ᶜ) (fun x hx => hx) hc
  obtain ⟨t, a, ha, e⟩ := h k hk _ hcY
  have htcov : t ∈ supp R (V ∪ Kᶜ) (k+2) := by
    refine (mem_supp_iff R _ _ _).2 fun σ _ y _ => ?_
    by_cases hy : y ∈ K
    exacts [Or.inl (hKV hy), Or.inr hy]
  have hbt : bd R (k+1) t = push R (k+1) (incl V) c + -a := by
    rw [e]
    abel
  obtain ⟨u, hu, v, hv, w, _, e2⟩ := small_two R hV hK.isOpen_compl (k+1) t htcov
    (p := push R (k+1) (incl V) c) (q := -a) (push_mem_supp R V (k+1) c) (neg_mem ha) hbt
  have hsplit : bd R (k+1) t = bd R (k+1) u + bd R (k+1) v := by
    rw [e2, map_add, map_add, bd_bd, add_zero]
  have hdiff : push R (k+1) (incl V) c - bd R (k+1) u = bd R (k+1) v + a := by
    rw [e, hsplit]
    abel
  have h1 : push R (k+1) (incl V) c - bd R (k+1) u ∈ supp R V (k+1) :=
    sub_mem (push_mem_supp R V _ c) (bd_mem_supp R hu)
  have h2 : push R (k+1) (incl V) c - bd R (k+1) u ∈ supp R Kᶜ (k+1) := by
    rw [hdiff]
    exact add_mem (bd_mem_supp R hv) ha
  obtain ⟨u', hu'⟩ := exists_lift R V hu
  obtain ⟨a', ha'⟩ := exists_lift R V h1
  refine ⟨u', a', ?_, ?_⟩
  · rw [← Set.preimage_compl]
    refine supp_reflect R V Kᶜ (k+1) a' ?_
    rw [ha']
    exact h2
  · apply push_injective (k+1) (f := incl V) Subtype.val_injective
    rw [map_add, ← push_bd, hu', ha']
    abel

theorem van_preimage (φ : Y ≃ₜ Y') (Z : Set Y') {d : ℕ} (h : Van R d Z) :
    Van R d (φ ⁻¹' Z) := by
  intro k hk c hc
  let f : C(Y, Y') := ⟨φ, φ.continuous⟩
  let g : C(Y', Y) := ⟨φ.symm, φ.symm.continuous⟩
  have h1 : bd R k (push R (k+1) f c) ∈ supp R Zᶜ k := by
    rw [push_bd]
    exact push_mapsTo R f (S := (φ ⁻¹' Z)ᶜ) (fun x hx => hx) hc
  obtain ⟨t, a, ha, e⟩ := h k hk _ h1
  refine ⟨push R (k+2) g t, push R (k+1) g a, ?_, ?_⟩
  · refine push_mapsTo R g (S := Zᶜ) (T := (φ ⁻¹' Z)ᶜ) (fun y hy hmem => hy ?_) ha
    exact φ.apply_symm_apply y ▸ (show φ (φ.symm y) ∈ Z from hmem)
  · have hgf : g.comp f = ContinuousMap.id Y := by
      ext x
      exact φ.symm_apply_apply x
    calc c = push R (k+1) g (push R (k+1) f c) := by rw [← push_comp, hgf, push_id_apply]
      _ = _ := by rw [e, map_add, ← push_bd]

end ImplicitAtlas.Impl.Full.HA.ReliefConvention.KSheafAux

end
