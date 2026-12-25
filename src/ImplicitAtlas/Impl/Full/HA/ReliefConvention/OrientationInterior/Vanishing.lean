import ImplicitAtlas.Impl.Full.HA.ReliefConvention.OrientationInterior.Prism
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.LocalModels.Proof

/-!
# Vanishing of `H_k(X, X ∖ K)` above the dimension (Hatcher, Lemma 3.27)

Mayer–Vietoris for relative homology is proved at chain level with the small simplices theorem.
For a compact convex set with interior the radial homotopy (using the gauge) reduces to a point,
thickenings give all compact convex sets, Mayer–Vietoris gives finite unions of them, and hence
all compact subsets of `ℝⁿ`; chart pieces then give every compact subset of an `n`-manifold.
-/

open CategoryTheory CategoryTheory.Limits Set Metric Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.GA.Impl.ReliefStalk

namespace ImplicitAtlas.Full.HA.Impl.ReliefConvention

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R]

/-! ### Relative classes -/

section Classes

variable {X : Type} [TopologicalSpace X]

theorem cl_eq_cl {A : Set X} {k : ℕ} {c c' : singularChain R X k} (h : Rel R A k c)
    (h' : Rel R A k c') (q : singularChain R X (k+1)) (hq : c - c' - bd R k q ∈ supp R A k) :
    cl R A k c = cl R A k c' := by
  have hs : Rel R A k (c - c') := by
    have := rel_add h (rel_smul (-1 : R) h')
    rwa [neg_one_smul, ← sub_eq_add_neg] at this
  have h0 : cl R A k (c - c') = 0 := (cl_eq_zero_iff hs).mpr ⟨q, hq⟩
  have e := cl_add hs h'
  rw [sub_add_cancel, h0, zero_add] at e
  exact e

theorem rs_rs {A B C : Set X} (h : A ⊆ B) (h' : B ⊆ C) (k : ℕ)
    (x : (singularPair R A).homology k) :
    rs B C h' k (rs A B h k x) = rs A C (h.trans h') k x := by
  obtain ⟨c, hc, rfl⟩ := cl_surj A k x
  rw [rs_cl h hc, rs_cl h' (rel_mono h hc), rs_cl (h.trans h') hc]

theorem rs_self {A : Set X} (h : A ⊆ A) (k : ℕ) (x : (singularPair R A).homology k) :
    rs A A h k x = x := by
  obtain ⟨c, hc, rfl⟩ := cl_surj A k x
  rw [rs_cl h hc]

theorem subsingleton_univ (k : ℕ) : Subsingleton ((singularPair R (Set.univ : Set X)).homology k) := by
  refine subsingleton_of_forall_eq 0 fun v => ?_
  obtain ⟨c, hc, rfl⟩ := cl_surj (Set.univ : Set X) k v
  refine (cl_eq_zero_iff hc).mpr ⟨0, ?_⟩
  rw [map_zero, sub_zero]
  have h : push R k (incl (Set.univ : Set X))
      (push R k (⟨fun x => ⟨x, Set.mem_univ x⟩, continuous_id.subtype_mk _⟩ :
        C(X, ↥(Set.univ : Set X))) c) = c := by
    rw [← push_comp]
    exact push_id k c
  rw [← h]
  exact push_mem_supp R _ _ _

theorem supp_inter {P Q : Set X} {n : ℕ} {c : singularChain R X n} (h1 : c ∈ supp R P n)
    (h2 : c ∈ supp R Q n) : c ∈ supp R (P ∩ Q) n := by
  have h := Submodule.mem_inf.mpr ⟨h1, h2⟩
  unfold supp at h ⊢
  have e : {σ : C(Pt n, X) | range σ ⊆ P ∩ Q} =
      {σ : C(Pt n, X) | range σ ⊆ P} ∩ {σ : C(Pt n, X) | range σ ⊆ Q} := by
    ext σ
    exact subset_inter_iff
  rw [e, Finsupp.supported_inter]
  exact h

/-! ### Mayer–Vietoris -/

/-- Small chains for a cover by two open sets. -/
theorem split_two (P Q : Set X) (hP : IsOpen P) (hQ : IsOpen Q) (m : ℕ)
    (s : singularChain R X (m+1)) (hs : s ∈ supp R (P ∪ Q) (m+1)) (x y : singularChain R X m)
    (hx : x ∈ supp R P m) (hy : y ∈ supp R Q m) (hb : bd R m s = x + y) :
    ∃ sP ∈ supp R P (m+1), ∃ sQ ∈ supp R Q (m+1), ∃ t : singularChain R X (m+2),
      s = sP + sQ + bd R (m+1) t := by
  let Y : Set X := P ∪ Q
  obtain ⟨s', rfl⟩ := supp_le_range R Y (m+1) hs
  have hxY : x ∈ supp R Y m := supp_mono subset_union_left _ hx
  have hyY : y ∈ supp R Y m := supp_mono subset_union_right _ hy
  obtain ⟨x', rfl⟩ := supp_le_range R Y m hxY
  obtain ⟨y', rfl⟩ := supp_le_range R Y m hyY
  have hx' := supp_reflect R Y P m x' hx
  have hy' := supp_reflect R Y Q m y' hy
  have hb' : bd R m s' = x' + y' := by
    apply push_inj (incl Y) Subtype.val_injective m
    rw [← push_bd, hb, map_add]
  let U : Bool → Set Y := fun b => bif b then Subtype.val ⁻¹' P else Subtype.val ⁻¹' Q
  have hopen : ∀ b, IsOpen (U b) := by
    intro b
    cases b
    · exact hQ.preimage continuous_subtype_val
    · exact hP.preimage continuous_subtype_val
  have hcov : ∀ z : Y, ∃ b, z ∈ U b := by
    intro z
    rcases z.2 with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  let Small (k : ℕ) : Submodule R (singularChain R Y k) :=
    Submodule.span R {y : singularChain R Y k | ∃ σ : C(stdSimplex k, Y),
      (∃ b, range σ ⊆ U b) ∧ y = Finsupp.single σ (1 : R)}
  have hsmall (k : ℕ) (b : Bool) : supp R (U b) k ≤ Small k :=
    supp_le_of_single R _ fun σ hσ => Submodule.subset_span ⟨σ, ⟨b, hσ⟩, rfl⟩
  have hbd : bd R m s' ∈ Small m := by
    rw [hb']
    exact add_mem (hsmall m true hx') (hsmall m false hy')
  obtain ⟨u, hu, t, hut⟩ := smallSimplices_boundary R Y Bool U hopen hcov m s' hbd
  have hle : Small (m+1) ≤ supp R (U true) (m+1) ⊔ supp R (U false) (m+1) := by
    refine Submodule.span_le.mpr ?_
    rintro z ⟨σ, ⟨b, hσ⟩, rfl⟩
    cases b
    · exact Submodule.mem_sup_right (single_mem_supp R hσ 1)
    · exact Submodule.mem_sup_left (single_mem_supp R hσ 1)
  obtain ⟨uP, huP, uQ, huQ, he⟩ := Submodule.mem_sup.mp (hle hu)
  refine ⟨push R (m+1) (incl Y) uP, push_supp (incl Y) (fun _ hz => hz) huP,
    push R (m+1) (incl Y) uQ, push_supp (incl Y) (fun _ hz => hz) huQ,
    push R (m+2) (incl Y) t, ?_⟩
  change s' = u + bd R (m+1) t at hut
  rw [push_bd, hut, ← he, map_add, map_add]

/-- Injectivity part of the Mayer–Vietoris sequence. -/
theorem mv_zero (P Q : Set X) (hP : IsOpen P) (hQ : IsOpen Q) (m : ℕ)
    (hvan : Subsingleton ((singularPair R (P ∪ Q)).homology (m+2)))
    (z : (singularPair R (P ∩ Q)).homology (m+1))
    (h1 : rs (P ∩ Q) P inter_subset_left (m+1) z = 0)
    (h2 : rs (P ∩ Q) Q inter_subset_right (m+1) z = 0) : z = 0 := by
  obtain ⟨c, hc, rfl⟩ := cl_surj (P ∩ Q) (m+1) z
  rw [rs_cl _ hc] at h1 h2
  have hcP : Rel R P (m+1) c := rel_mono inter_subset_left hc
  have hcQ : Rel R Q (m+1) c := rel_mono inter_subset_right hc
  obtain ⟨p, hp⟩ := (cl_eq_zero_iff hcP).mp h1
  obtain ⟨q, hq⟩ := (cl_eq_zero_iff hcQ).mp h2
  have hbd : bd R (m+1) (p - q) = (c - bd R (m+1) q) - (c - bd R (m+1) p) := by
    rw [map_sub]; abel
  have hrel : Rel R (P ∪ Q) (m+2) (p - q) := by
    rw [rel_succ, hbd]
    exact sub_mem (supp_mono subset_union_right _ hq) (supp_mono subset_union_left _ hp)
  obtain ⟨r, hr⟩ := (cl_eq_zero_iff hrel).mp (hvan.elim _ _)
  have hbds : bd R (m+1) (p - q - bd R (m+2) r) =
      -(c - bd R (m+1) p) + (c - bd R (m+1) q) := by
    rw [map_sub, bd_bd, sub_zero, hbd]; abel
  obtain ⟨sP, hsP, sQ, hsQ, t, ht⟩ :=
    split_two P Q hP hQ (m+1) _ hr _ _ (neg_mem hp) hq hbds
  have e := congrArg (bd R (m+1)) ht
  rw [map_sub, map_sub, bd_bd, sub_zero, map_add, map_add, bd_bd, add_zero] at e
  have e' : bd R (m+1) p = bd R (m+1) sP + bd R (m+1) sQ + bd R (m+1) q := eq_add_of_sub_eq e
  refine (cl_eq_zero_iff hc).mpr ⟨p - sP, supp_inter ?_ ?_⟩
  · have e1 : c - bd R (m+1) (p - sP) = (c - bd R (m+1) p) + bd R (m+1) sP := by
      rw [map_sub]; abel
    rw [e1]
    exact add_mem hp (bd_mem_supp R hsP)
  · have e1 : c - bd R (m+1) (p - sP) = (c - bd R (m+1) q) - bd R (m+1) sQ := by
      rw [map_sub, e']; abel
    rw [e1]
    exact sub_mem hq (bd_mem_supp R hsQ)

/-- Gluing part of the Mayer–Vietoris sequence. -/
theorem mv_glue (P Q : Set X) (hP : IsOpen P) (hQ : IsOpen Q) (m : ℕ)
    (a : (singularPair R P).homology (m+1)) (b : (singularPair R Q).homology (m+1))
    (h : rs P (P ∪ Q) subset_union_left (m+1) a = rs Q (P ∪ Q) subset_union_right (m+1) b) :
    ∃ z : (singularPair R (P ∩ Q)).homology (m+1),
      rs (P ∩ Q) P inter_subset_left (m+1) z = a ∧
      rs (P ∩ Q) Q inter_subset_right (m+1) z = b := by
  obtain ⟨ca, hca, rfl⟩ := cl_surj P (m+1) a
  obtain ⟨cb, hcb, rfl⟩ := cl_surj Q (m+1) b
  have hca' : Rel R (P ∪ Q) (m+1) ca := rel_mono subset_union_left hca
  have hcb' : Rel R (P ∪ Q) (m+1) cb := rel_mono subset_union_right hcb
  rw [rs_cl _ hca, rs_cl _ hcb] at h
  have hsub : Rel R (P ∪ Q) (m+1) (ca - cb) := by
    rw [rel_succ, map_sub]
    exact sub_mem ((rel_succ _ _ _).mp hca') ((rel_succ _ _ _).mp hcb')
  have h0 : cl R (P ∪ Q) (m+1) (ca - cb) = 0 := by
    have e := cl_add hsub hcb'
    rw [sub_add_cancel, h] at e
    exact add_left_eq_self.mp e.symm
  obtain ⟨p, hp⟩ := (cl_eq_zero_iff hsub).mp h0
  have hbds : bd R m (ca - cb - bd R (m+1) p) = bd R m ca + -(bd R m cb) := by
    rw [map_sub, bd_bd, sub_zero, map_sub, sub_eq_add_neg]
  obtain ⟨sP, hsP, sQ, hsQ, t, ht⟩ := split_two P Q hP hQ m _ hp _ _
    ((rel_succ _ _ _).mp hca) (neg_mem ((rel_succ _ _ _).mp hcb)) hbds
  have e : ca - sP = cb + sQ + bd R (m+1) (p + t) := by
    have e1 : ca = sP + sQ + bd R (m+1) t + cb + bd R (m+1) p := by
      rw [← ht]; abel
    rw [map_add, e1]; abel
  have hcP : Rel R (P ∩ Q) (m+1) (ca - sP) := by
    rw [rel_succ]
    refine supp_inter ?_ ?_
    · rw [map_sub]
      exact sub_mem ((rel_succ _ _ _).mp hca) (bd_mem_supp R hsP)
    · rw [e, map_add, map_add, bd_bd, add_zero]
      exact add_mem ((rel_succ _ _ _).mp hcb) (bd_mem_supp R hsQ)
  refine ⟨cl R (P ∩ Q) (m+1) (ca - sP), ?_, ?_⟩
  · rw [rs_cl _ hcP]
    refine cl_eq_cl (rel_mono inter_subset_left hcP) hca 0 ?_
    have e1 : ca - sP - ca - bd R (m+1) 0 = -sP := by rw [map_zero]; abel
    rw [e1]
    exact neg_mem hsP
  · rw [rs_cl _ hcP]
    refine cl_eq_cl (rel_mono inter_subset_right hcP) hcb (p + t) ?_
    have e1 : ca - sP - cb - bd R (m+1) (p + t) = sQ := by rw [e]; abel
    rw [e1]
    exact hsQ

end Classes

/-! ### Euclidean space -/

section Euclid

variable {n : ℕ} [NeZero n]

theorem van_point (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) (hk : k ≠ n) :
    Subsingleton ((singularPair R ({x}ᶜ : Set (EuclideanSpace ℝ (Fin n)))).homology k) :=
  ((ImplicitAtlas.Full.XP.local_models_proved R n).1 x).2 k hk

/-- A compact convex set with interior has the local homology of a point. -/
theorem van_convex_interior (C : Set (EuclideanSpace ℝ (Fin n))) (hC : Convex ℝ C)
    (hCc : IsCompact C) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ interior C) (m : ℕ)
    (hm : m+1 ≠ n) : Subsingleton ((singularPair R Cᶜ).homology (m+1)) := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := (fun v => x + v) ⁻¹' C
  have hK : Convex ℝ K := hC.translate_preimage_right x
  have h0 : K ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) := by
    have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin n) => x + v) :=
      continuous_const.add continuous_id
    exact hcont.continuousAt.preimage_mem_nhds (by
      rw [add_zero]
      exact mem_interior_iff_mem_nhds.mp hx)
  have hKcl : IsClosed K := hCc.isClosed.preimage (continuous_const.add continuous_id)
  have hKb : Bornology.IsVonNBounded ℝ K := by
    rw [NormedSpace.isVonNBounded_iff]
    obtain ⟨r, hr⟩ := hCc.isBounded.subset_closedBall 0
    refine (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := r + ‖x‖)).subset
      fun v hv => ?_
    have h1 := hr hv
    rw [mem_closedBall_zero_iff] at h1 ⊢
    have h2 := norm_sub_le (x + v) x
    rw [add_sub_cancel_left] at h2
    linarith
  have hpos : ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → 0 < gauge K v := fun v hv =>
    (gauge_pos (absorbent_nhds_zero h0) hKb).mpr hv
  have hout : ∀ v : EuclideanSpace ℝ (Fin n), 1 < gauge K v → x + v ∉ C := by
    intro v hv h
    exact absurd (gauge_le_one_of_mem (show v ∈ K from h)) (not_le.mpr hv)
  have hgt : ∀ z : EuclideanSpace ℝ (Fin n), z ∉ C → 1 < gauge K (z - x) := by
    intro z hz
    rw [← not_le]
    intro h
    have := (gauge_le_one_iff_mem_closure hK h0).mp h
    rw [hKcl.closure_eq] at this
    have h' : x + (z - x) ∈ C := this
    rw [add_sub_cancel] at h'
    exact hz h'
  have hxC : x ∈ C := interior_subset hx
  have hsub : (Cᶜ : Set (EuclideanSpace ℝ (Fin n))) ⊆ {x}ᶜ := fun y hy h => by
    rw [mem_singleton_iff] at h
    exact hy (h ▸ hxC)
  obtain ⟨mf, hmf, hmf2, hmfc⟩ : ∃ mf : EuclideanSpace ℝ (Fin n) → ℝ, (∀ y, 1 ≤ mf y) ∧
      (∀ y, 2 / gauge K (y - x) ≤ mf y) ∧
      (∀ (T : Type) [TopologicalSpace T] (f : T → EuclideanSpace ℝ (Fin n)), Continuous f →
        (∀ t, f t ≠ x) → Continuous (fun t => mf (f t))) := by
    refine ⟨fun y => max 1 (2 / gauge K (y - x)), fun y => le_max_left _ _,
      fun y => le_max_right _ _, fun T _ f hf hne => ?_⟩
    have hg : Continuous (fun t => gauge K (f t - x)) :=
      (continuous_gauge hK h0).comp (hf.sub continuous_const)
    exact continuous_const.max (continuous_const.div hg fun t =>
      (hpos _ (sub_ne_zero.mpr (hne t))).ne')
  have hne : ∀ y : ({x}ᶜ : Set (EuclideanSpace ℝ (Fin n))), y.1 - x ≠ 0 := fun y =>
    sub_ne_zero.mpr y.2
  have hZne : ∀ z : (Cᶜ : Set (EuclideanSpace ℝ (Fin n))), z.1 ≠ x := fun z h => z.2 (h ▸ hxC)
  have hrad : ∀ (y : EuclideanSpace ℝ (Fin n)), y ≠ x → ∀ l : ℝ, 1 ≤ l →
      x + l • (y - x) ≠ x := by
    intro y hy l hl h
    have h' : l • (y - x) = 0 := by
      have := congrArg (fun w => w - x) h
      simpa using this
    rcases smul_eq_zero.mp h' with h1 | h1
    · linarith
    · exact hy (sub_eq_zero.mp h1)
  have hscale : ∀ (v : EuclideanSpace ℝ (Fin n)) (l : ℝ), 0 ≤ l →
      gauge K (l • v) = l * gauge K v := by
    intro v l hl
    rw [gauge_smul_of_nonneg hl, smul_eq_mul]
  have hg : ∀ y : ({x}ᶜ : Set (EuclideanSpace ℝ (Fin n))),
      x + mf y.1 • (y.1 - x) ∈ (Cᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
    intro y
    refine hout _ ?_
    rw [hscale _ _ (le_trans zero_le_one (hmf y.1))]
    have hp := hpos _ (hne y)
    have h2 : 2 / gauge K (y.1 - x) ≤ mf y.1 := hmf2 _
    have h3 : 2 ≤ mf y.1 * gauge K (y.1 - x) := (div_le_iff₀ hp).mp h2
    linarith
  have hlam : ∀ (y : EuclideanSpace ℝ (Fin n)) (t : unitInterval),
      1 ≤ (1 - (t : ℝ)) + (t : ℝ) * mf y := by
    intro y t
    have h1 := t.2.1
    nlinarith [hmf y]
  have cg : Continuous (fun y : ({x}ᶜ : Set (EuclideanSpace ℝ (Fin n))) =>
      x + mf y.1 • (y.1 - x)) :=
    continuous_const.add ((hmfc _ Subtype.val continuous_subtype_val fun y => y.2).smul
      (continuous_subtype_val.sub continuous_const))
  obtain ⟨g, hgv⟩ : ∃ g : C(({x}ᶜ : Set (EuclideanSpace ℝ (Fin n))),
      (Cᶜ : Set (EuclideanSpace ℝ (Fin n)))), ∀ y, (g y).1 = x + mf y.1 • (y.1 - x) :=
    ⟨⟨fun y => ⟨x + mf y.1 • (y.1 - x), hg y⟩, cg.subtype_mk _⟩, fun _ => rfl⟩
  obtain ⟨ι, hιv⟩ : ∃ ι : C((Cᶜ : Set (EuclideanSpace ℝ (Fin n))),
      ({x}ᶜ : Set (EuclideanSpace ℝ (Fin n)))), ∀ z, (ι z).1 = z.1 :=
    ⟨⟨fun z => ⟨z.1, hsub z.2⟩, continuous_subtype_val.subtype_mk _⟩, fun _ => rfl⟩
  have radial : ∀ (T : Type) [TopologicalSpace T] (f : T → EuclideanSpace ℝ (Fin n))
      (τ : T → unitInterval), Continuous f → Continuous τ → (∀ t, f t ≠ x) →
      Continuous (fun t => x + ((1 - (τ t : ℝ)) + (τ t : ℝ) * mf (f t)) • (f t - x)) := by
    intro T _ f τ hf hτ hfne
    have ht : Continuous (fun t => (τ t : ℝ)) := continuous_subtype_val.comp hτ
    exact continuous_const.add (((continuous_const.sub ht).add
      (ht.mul (hmfc T f hf hfne))).smul (hf.sub continuous_const))
  have c1 := radial (({x}ᶜ : Set (EuclideanSpace ℝ (Fin n))) × unitInterval) (fun q => q.1.1)
    Prod.snd (continuous_subtype_val.comp continuous_fst) continuous_snd (fun q => q.1.2)
  have c2 := radial ((Cᶜ : Set (EuclideanSpace ℝ (Fin n))) × unitInterval) (fun q => q.1.1)
    Prod.snd (continuous_subtype_val.comp continuous_fst) continuous_snd (fun q => hZne q.1)
  obtain ⟨H1, hH1v⟩ : ∃ H1 : C(({x}ᶜ : Set (EuclideanSpace ℝ (Fin n))) × unitInterval,
      ({x}ᶜ : Set (EuclideanSpace ℝ (Fin n)))), ∀ q,
      (H1 q).1 = x + ((1 - (q.2 : ℝ)) + (q.2 : ℝ) * mf q.1.1) • (q.1.1 - x) :=
    ⟨⟨fun q => ⟨x + ((1 - (q.2 : ℝ)) + (q.2 : ℝ) * mf q.1.1) • (q.1.1 - x),
      hrad q.1.1 q.1.2 _ (hlam _ _)⟩, c1.subtype_mk _⟩, fun _ => rfl⟩
  have hH2 : ∀ q : (Cᶜ : Set (EuclideanSpace ℝ (Fin n))) × unitInterval,
      x + ((1 - (q.2 : ℝ)) + (q.2 : ℝ) * mf q.1.1) • (q.1.1 - x) ∈
        (Cᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
    intro q
    refine hout _ ?_
    rw [hscale _ _ (le_trans zero_le_one (hlam _ _))]
    have h1 := hgt _ q.1.2
    have h2 := hlam q.1.1 q.2
    nlinarith
  obtain ⟨H2, hH2v⟩ : ∃ H2 : C((Cᶜ : Set (EuclideanSpace ℝ (Fin n))) × unitInterval,
      (Cᶜ : Set (EuclideanSpace ℝ (Fin n)))), ∀ q,
      (H2 q).1 = x + ((1 - (q.2 : ℝ)) + (q.2 : ℝ) * mf q.1.1) • (q.1.1 - x) :=
    ⟨⟨fun q => ⟨x + ((1 - (q.2 : ℝ)) + (q.2 : ℝ) * mf q.1.1) • (q.1.1 - x), hH2 q⟩,
      c2.subtype_mk _⟩, fun _ => rfl⟩
  refine subsingleton_of_forall_eq 0 fun v => ?_
  obtain ⟨c, hc, rfl⟩ := cl_surj Cᶜ (m+1) v
  refine (cl_eq_zero_iff hc).mpr ?_
  have hc' : Rel R ({x}ᶜ : Set (EuclideanSpace ℝ (Fin n))) (m+1) c := rel_mono hsub hc
  obtain ⟨p0, hp0⟩ := (cl_eq_zero_iff hc').mp ((van_point x (m+1) hm).elim _ _)
  obtain ⟨s', hs'⟩ := supp_le_range R ({x}ᶜ : Set (EuclideanSpace ℝ (Fin n))) (m+1) hp0
  have hbds : bd R m (c - bd R (m+1) p0) = bd R m c := by rw [map_sub, bd_bd, sub_zero]
  obtain ⟨z', hz'⟩ := supp_le_range R (Cᶜ : Set (EuclideanSpace ℝ (Fin n))) m
    ((rel_succ _ _ _).mp hc)
  have hcomp : incl (Cᶜ : Set (EuclideanSpace ℝ (Fin n))) =
      (incl ({x}ᶜ : Set (EuclideanSpace ℝ (Fin n)))).comp ι :=
    ContinuousMap.ext fun z => (hιv z).symm
  have ei : ∀ (k : ℕ) (a : singularChain R (Cᶜ : Set (EuclideanSpace ℝ (Fin n))) k),
      push R k (incl (Cᶜ : Set (EuclideanSpace ℝ (Fin n)))) a =
        push R k (incl ({x}ᶜ : Set (EuclideanSpace ℝ (Fin n)))) (push R k ι a) := by
    intro k a
    rw [hcomp, push_comp]
  have hιz : push R m ι z' = bd R m s' := by
    apply push_inj (incl ({x}ᶜ : Set (EuclideanSpace ℝ (Fin n)))) Subtype.val_injective
    rw [← push_bd, hs', hbds, ← hz', ei]
  have hz'cyc : Rel R (∅ : Set (Cᶜ : Set (EuclideanSpace ℝ (Fin n)))) m z' := by
    cases m with
    | zero => exact rel_zero _ _
    | succ k =>
      rw [rel_succ]
      have : bd R k z' = 0 := by
        apply push_inj (incl (Cᶜ : Set (EuclideanSpace ℝ (Fin n)))) Subtype.val_injective
        rw [← push_bd, hz', bd_bd, map_zero]
      rw [this]
      exact zero_mem _
  have h20 : ∀ z, (ContinuousMap.id _ : C((Cᶜ : Set (EuclideanSpace ℝ (Fin n))), _)) z =
      H2 (z, 0) := fun z => Subtype.ext (by
    rw [hH2v]
    simp)
  have h21 : ∀ z, (g.comp ι) z = H2 (z, 1) := fun z => Subtype.ext (by
    rw [hH2v, ContinuousMap.comp_apply, hgv, hιv]
    simp)
  obtain ⟨w2, hw2⟩ := chain_homotopy R H2 (ContinuousMap.id _) (g.comp ι) h20 h21 m z' hz'cyc
  let t' := push R (m+1) g s' - w2
  have ht' : bd R m t' = z' := by
    show bd R m (push R (m+1) g s' - w2) = z'
    rw [map_sub, push_bd, ← hιz, ← push_comp, hw2, push_id]
    abel
  let u' := s' - push R (m+1) ι t'
  have hu' : bd R m u' = 0 := by
    show bd R m (s' - push R (m+1) ι t') = 0
    rw [map_sub, push_bd, ht', hιz, sub_self]
  have hu'cyc : Rel R (∅ : Set ({x}ᶜ : Set (EuclideanSpace ℝ (Fin n)))) (m+1) u' := by
    rw [rel_succ, hu']
    exact zero_mem _
  have h10 : ∀ y, (ContinuousMap.id _ : C(({x}ᶜ : Set (EuclideanSpace ℝ (Fin n))), _)) y =
      H1 (y, 0) := fun y => Subtype.ext (by
    rw [hH1v]
    simp)
  have h11 : ∀ y, (ι.comp g) y = H1 (y, 1) := fun y => Subtype.ext (by
    rw [hH1v, ContinuousMap.comp_apply, hιv, hgv]
    simp)
  obtain ⟨w1, hw1⟩ := chain_homotopy R H1 (ContinuousMap.id _) (ι.comp g) h10 h11 (m+1) u' hu'cyc
  refine ⟨p0 - push R (m+2) (incl ({x}ᶜ : Set (EuclideanSpace ℝ (Fin n)))) w1, ?_⟩
  have key1 : push R (m+1) (incl ({x}ᶜ : Set (EuclideanSpace ℝ (Fin n)))) u' =
      push R (m+1) (incl ({x}ᶜ : Set (EuclideanSpace ℝ (Fin n)))) s' -
        push R (m+1) (incl (Cᶜ : Set (EuclideanSpace ℝ (Fin n)))) t' := by
    show push R (m+1) _ (s' - push R (m+1) ι t') = _
    rw [map_sub, ← ei]
  have key2 : push R (m+1) (incl ({x}ᶜ : Set (EuclideanSpace ℝ (Fin n))))
        (push R (m+1) (ι.comp g) u') =
      push R (m+1) (incl (Cᶜ : Set (EuclideanSpace ℝ (Fin n)))) (push R (m+1) g u') := by
    rw [push_comp, ← ei]
  have e : c - bd R (m+1) (p0 - push R (m+2) (incl ({x}ᶜ : Set (EuclideanSpace ℝ (Fin n)))) w1) =
      push R (m+1) (incl (Cᶜ : Set (EuclideanSpace ℝ (Fin n)))) (push R (m+1) g u' + t') := by
    rw [map_sub, push_bd, hw1, push_id, map_sub, key1, key2, hs', map_add]
    abel
  rw [e]
  exact push_mem_supp R _ _ _

/-- Compact convex sets carry no local homology above the dimension. -/
theorem van_convex (C : Set (EuclideanSpace ℝ (Fin n))) (hC : Convex ℝ C) (hCc : IsCompact C)
    (m : ℕ) (hm : n ≤ m) : Subsingleton ((singularPair R Cᶜ).homology (m+1)) := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [compl_empty]
    exact subsingleton_univ _
  refine subsingleton_of_forall_eq 0 fun v => ?_
  obtain ⟨c, hc, rfl⟩ := cl_surj Cᶜ (m+1) v
  obtain ⟨C', hC', hC'c, hrel⟩ := compact_rel hc
  obtain ⟨δ, hδ, hsub⟩ := hCc.exists_cthickening_subset_open hC'c.isClosed.isOpen_compl
    (subset_compl_comm.mp hC')
  have hx' : x ∈ interior (cthickening δ C) :=
    interior_maximal (thickening_subset_cthickening δ C) isOpen_thickening
      (self_subset_thickening hδ C hx)
  have hv := van_convex_interior (R := R) (cthickening δ C) (hC.cthickening δ) hCc.cthickening x hx'
    m (by omega)
  have hrel' : Rel R (cthickening δ C)ᶜ (m+1) c := rel_mono (subset_compl_comm.mp hsub) hrel
  obtain ⟨q, hq⟩ := (cl_eq_zero_iff hrel').mp (hv.elim _ _)
  exact (cl_eq_zero_iff hc).mpr
    ⟨q, supp_mono (compl_subset_compl.mpr (self_subset_cthickening C)) _ hq⟩

/-- Finite unions of compact convex sets. -/
theorem van_union (k : ℕ) : ∀ (C : Fin k → Set (EuclideanSpace ℝ (Fin n))),
    (∀ i, IsCompact (C i) ∧ Convex ℝ (C i)) → ∀ m : ℕ, n ≤ m →
      Subsingleton ((singularPair R (⋃ i, C i)ᶜ).homology (m+1)) := by
  induction k with
  | zero =>
    intro C _ m _
    have e : (⋃ i, C i)ᶜ = Set.univ := by simp
    rw [e]
    exact subsingleton_univ _
  | succ k ih =>
    intro C hC m hm
    let A := C 0
    let B := ⋃ i : Fin k, C i.succ
    have hAB : (⋃ i, C i) = A ∪ B := by
      ext z
      simp only [mem_iUnion, mem_union, A, B]
      exact Fin.exists_fin_succ
    have hBc : IsCompact B := isCompact_iUnion fun i => (hC i.succ).1
    have hAc : IsCompact A := (hC 0).1
    have hI : A ∩ B = ⋃ i : Fin k, A ∩ C i.succ := inter_iUnion _ _
    rw [hAB, compl_union]
    refine subsingleton_of_forall_eq 0 fun z => ?_
    have hPQ : Aᶜ ∪ Bᶜ = (⋃ i : Fin k, A ∩ C i.succ)ᶜ := by rw [← hI, compl_inter]
    have hv : Subsingleton ((singularPair R (Aᶜ ∪ Bᶜ)).homology (m+2)) := by
      rw [hPQ]
      exact ih _ (fun i => ⟨hAc.inter_right (hC i.succ).1.isClosed, (hC 0).2.inter (hC i.succ).2⟩)
        (m+1) (by omega)
    refine mv_zero Aᶜ Bᶜ hAc.isClosed.isOpen_compl hBc.isClosed.isOpen_compl m hv z ?_ ?_
    · exact (van_convex A (hC 0).2 hAc m hm).elim _ _
    · exact (ih (fun i => C i.succ) (fun i => hC i.succ) m hm).elim _ _

/-- No compact subset of `ℝⁿ` carries local homology above the dimension. -/
theorem van_compact (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (m : ℕ) (hm : n ≤ m) :
    Subsingleton ((singularPair R Kᶜ).homology (m+1)) := by
  refine subsingleton_of_forall_eq 0 fun v => ?_
  obtain ⟨c, hc, rfl⟩ := cl_surj Kᶜ (m+1) v
  obtain ⟨C', hC', hC'c, hrel⟩ := compact_rel hc
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hC'c.isClosed.isOpen_compl
    (subset_compl_comm.mp hC')
  obtain ⟨t, ht, htfin, hcov⟩ := finite_cover_balls_of_compact hK hδ
  haveI := htfin.fintype
  let e := Fintype.equivFin t
  let C : Fin (Fintype.card t) → Set (EuclideanSpace ℝ (Fin n)) := fun i =>
    closedBall (e.symm i).1 δ
  have hF : (⋃ i, C i) ⊆ cthickening δ K := iUnion_subset fun i =>
    closedBall_subset_cthickening (ht (e.symm i).2) δ
  have hKF : K ⊆ ⋃ i, C i := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp (hcov hz)
    refine mem_iUnion.mpr ⟨e ⟨y, hy⟩, ?_⟩
    simp only [C, Equiv.symm_apply_apply]
    exact ball_subset_closedBall hzy
  have hv := van_union (R := R) (Fintype.card t) C
    (fun i => ⟨isCompact_closedBall _ _, convex_closedBall _ _⟩) m hm
  have hrel' : Rel R (⋃ i, C i)ᶜ (m+1) c :=
    rel_mono (subset_compl_comm.mp (hF.trans hsub)) hrel
  obtain ⟨q, hq⟩ := (cl_eq_zero_iff hrel').mp (hv.elim _ _)
  exact (cl_eq_zero_iff hc).mpr ⟨q, supp_mono (compl_subset_compl.mpr hKF) _ hq⟩

end Euclid

/-! ### Manifolds with Euclidean charts -/

section Manifold

variable {n : ℕ} [NeZero n] {X : Type} [TopologicalSpace X] [T2Space X]

theorem van_chart (ψ : C(EuclideanSpace ℝ (Fin n), X)) (hψ : IsOpenEmbedding ψ) (L : Set X)
    (hL : IsCompact L) (hr : L ⊆ range ψ) (m : ℕ) (hm : n ≤ m) :
    Subsingleton ((singularPair R Lᶜ).homology (m+1)) := by
  have h : MapsTo ψ (ψ ⁻¹' L)ᶜ Lᶜ := fun _ hz => hz
  have hb := emb_bij (R := R) ψ hψ L hL.isClosed hr (ψ ⁻¹' L)ᶜ (by rw [preimage_compl]) h (m+1)
  have hc : IsCompact (ψ ⁻¹' L) := hψ.isEmbedding.isInducing.isCompact_preimage' hL hr
  have hv := van_compact (R := R) (ψ ⁻¹' L) hc m hm
  refine subsingleton_of_forall_eq 0 fun v => ?_
  obtain ⟨w, rfl⟩ := hb.surjective v
  rw [hv.elim w 0, map_zero]

theorem van_pieces (k : ℕ) : ∀ (L : Fin k → Set X),
    (∀ i, IsCompact (L i) ∧ ∃ ψ : C(EuclideanSpace ℝ (Fin n), X),
      IsOpenEmbedding ψ ∧ L i ⊆ range ψ) → ∀ m : ℕ, n ≤ m →
      Subsingleton ((singularPair R (⋃ i, L i)ᶜ).homology (m+1)) := by
  induction k with
  | zero =>
    intro L _ m _
    have e : (⋃ i, L i)ᶜ = Set.univ := by simp
    rw [e]
    exact subsingleton_univ _
  | succ k ih =>
    intro L hL m hm
    let A := L 0
    let B := ⋃ i : Fin k, L i.succ
    have hAB : (⋃ i, L i) = A ∪ B := by
      ext z
      simp only [mem_iUnion, mem_union, A, B]
      exact Fin.exists_fin_succ
    have hBc : IsCompact B := isCompact_iUnion fun i => (hL i.succ).1
    have hAc : IsCompact A := (hL 0).1
    obtain ⟨ψ, hψ, hr⟩ := (hL 0).2
    rw [hAB, compl_union]
    refine subsingleton_of_forall_eq 0 fun z => ?_
    have hv : Subsingleton ((singularPair R (Aᶜ ∪ Bᶜ)).homology (m+2)) := by
      rw [← compl_inter]
      exact van_chart ψ hψ (A ∩ B) (hAc.inter_right hBc.isClosed) (inter_subset_left.trans hr)
        (m+1) (by omega)
    refine mv_zero Aᶜ Bᶜ hAc.isClosed.isOpen_compl hBc.isClosed.isOpen_compl m hv z ?_ ?_
    · exact (van_chart ψ hψ A hAc hr m hm).elim _ _
    · exact (ih (fun i => L i.succ) (fun i => hL i.succ) m hm).elim _ _

/-- `H_{m+1}(X, X ∖ K) = 0` for `m ≥ n` and `K` compact in a manifold with Euclidean charts. -/
theorem van_manifold (hX : ∀ x : X, ∃ ψ : C(EuclideanSpace ℝ (Fin n), X),
      IsOpenEmbedding ψ ∧ ψ 0 = x)
    (K : Set X) (hK : IsCompact K) (m : ℕ) (hm : n ≤ m) :
    Subsingleton ((singularPair R Kᶜ).homology (m+1)) := by
  choose ψ hψ h0 using hX
  have hN : ∀ x ∈ K, ψ x '' ball 0 1 ∈ 𝓝 x := by
    intro x _
    refine ((hψ x).isOpenMap _ isOpen_ball).mem_nhds ⟨0, mem_ball_self one_pos, h0 x⟩
  obtain ⟨t, ht, hcov⟩ := hK.elim_nhds_subcover (fun x => ψ x '' ball 0 1) hN
  let e := t.equivFin
  let L : Fin t.card → Set X := fun i => K ∩ ψ (e.symm i).1 '' closedBall 0 1
  have hKL : K = ⋃ i, L i := by
    refine Subset.antisymm (fun z hz => ?_) (iUnion_subset fun i => inter_subset_left)
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp (hcov hz)
    refine mem_iUnion.mpr ⟨e ⟨y, hy⟩, hz, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact image_subset _ ball_subset_closedBall hzy
  rw [hKL]
  refine van_pieces t.card L (fun i => ?_) m hm
  refine ⟨hK.inter_right ((isCompact_closedBall _ _).image (ψ _).continuous).isClosed,
    ψ (e.symm i).1, hψ _, fun z hz => ?_⟩
  obtain ⟨w, _, rfl⟩ := hz.2
  exact ⟨w, rfl⟩

end Manifold

end

end ImplicitAtlas.Full.HA.Impl.ReliefConvention
