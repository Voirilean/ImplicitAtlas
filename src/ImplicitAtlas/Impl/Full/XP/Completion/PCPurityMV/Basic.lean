import ImplicitAtlas.Specs.Full.XP.Completion.PurityParts
import ImplicitAtlas.Impl.Full.HA.ReliefConvention.OrientationInterior.Prism
import ImplicitAtlas.Impl.Full.HA.SmallChains.Main

/-!
# Mayer–Vietoris locality for relative singular homology

A map of pairs which induces isomorphisms on relative homology over every non-empty finite
intersection of a finite open cover of the target induces isomorphisms globally.  The two-set step
is a direct diagram chase at the chain level, using the small simplices theorem; the general case
is an induction on the number of sets.
-/

open CategoryTheory CategoryTheory.Limits Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.GA.Impl.ReliefStalk

namespace ImplicitAtlas.Impl.Full.XP.Completion.PCPurityMV

noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Chains supported in a set -/

/-- `c` has boundary supported in `S` (no condition in degree zero). -/
def Cyc (S : Set X) : (n : ℕ) → singularChain R X n → Prop
  | 0, _ => True
  | m+1, c => bd R m c ∈ supp R S m

theorem rel_of_cyc {S : Set X} : ∀ {n : ℕ} {c : singularChain R X n}, Cyc S n c → Rel R S n c
  | 0, c, _ => rel_zero S c
  | m+1, c, h => (rel_succ S m c).mpr h

theorem cyc_of_rel {S : Set X} : ∀ {n : ℕ} {c : singularChain R X n}, Rel R S n c → Cyc S n c
  | 0, _, _ => trivial
  | m+1, c, h => (rel_succ S m c).mp h

theorem supp_inter' {P Q : Set X} {n : ℕ} {c : singularChain R X n} (h1 : c ∈ supp R P n)
    (h2 : c ∈ supp R Q n) : c ∈ supp R (P ∩ Q) n := by
  have h := Submodule.mem_inf.mpr ⟨h1, h2⟩
  unfold supp at h ⊢
  have e : {σ : C(Pt n, X) | range σ ⊆ P ∩ Q} =
      {σ : C(Pt n, X) | range σ ⊆ P} ∩ {σ : C(Pt n, X) | range σ ⊆ Q} := by
    ext σ
    exact subset_inter_iff
  rw [e, Finsupp.supported_inter]
  exact h

theorem supp_univ' (n : ℕ) (c : singularChain R X n) : c ∈ supp R (Set.univ : Set X) n := by
  unfold supp
  have e : {σ : C(Pt n, X) | range σ ⊆ (Set.univ : Set X)} = Set.univ := by
    ext σ
    simp
  rw [e, Finsupp.supported_univ]
  trivial

theorem pt_zero_eq (a b : Pt 0) : a = b := by
  have h : ∀ c : Pt 0, ∀ i : Fin 1, c.val i = 1 := by
    intro c i
    have hc : ∑ j : Fin 1, c.val j = 1 := c.2
    rw [Fin.sum_univ_one] at hc
    rw [Subsingleton.elim i 0]
    exact hc
  refine Subtype.ext (funext fun i => ?_)
  exact (h a i).trans (h b i).symm

/-- Zero chains in a union split. -/
theorem split_zero {P Q : Set X} {c : singularChain R X 0} (hc : c ∈ supp R (P ∪ Q) 0) :
    c ∈ supp R P 0 ⊔ supp R Q 0 := by
  have h : supp R (P ∪ Q) 0 ≤ supp R P 0 ⊔ supp R Q 0 := by
    refine supp_le_of_single R _ fun σ hσ => ?_
    by_cases hP : range σ ⊆ P
    · exact Submodule.mem_sup_left (single_mem_supp R hP 1)
    · refine Submodule.mem_sup_right (single_mem_supp R ?_ 1)
      rw [range_subset_iff] at hP hσ ⊢
      push_neg at hP
      obtain ⟨u, hu⟩ := hP
      intro v
      rw [pt_zero_eq v u]
      exact (hσ u).resolve_left hu
  exact h hc

/-- Small chains for a cover of a set by two open sets, relative to a subspace `S`. -/
theorem small_split (S P Q : Set X) (hP : IsOpen P) (hQ : IsOpen Q) (n : ℕ)
    (s : singularChain R X n) (hs : s ∈ supp R (S ∩ (P ∪ Q)) n)
    (hbd : match n, s with
      | 0, _ => True
      | m+1, s => ∃ x ∈ supp R (S ∩ P) m, ∃ y ∈ supp R (S ∩ Q) m, bd R m s = x + y) :
    ∃ sP ∈ supp R (S ∩ P) n, ∃ sQ ∈ supp R (S ∩ Q) n,
      ∃ t ∈ supp R (S ∩ (P ∪ Q)) (n+1), s = sP + sQ + bd R n t := by
  cases n with
  | zero =>
    have e : S ∩ (P ∪ Q) = (S ∩ P) ∪ (S ∩ Q) := inter_union_distrib_left _ _ _
    rw [e] at hs
    obtain ⟨sP, hsP, sQ, hsQ, he⟩ := Submodule.mem_sup.mp (split_zero hs)
    exact ⟨sP, hsP, sQ, hsQ, 0, zero_mem _, by rw [map_zero, add_zero, he]⟩
  | succ m =>
    obtain ⟨x, hx, y, hy, hb⟩ := hbd
    let Z : Set X := S ∩ (P ∪ Q)
    obtain ⟨s', rfl⟩ := supp_le_range R Z (m+1) hs
    have hxZ : x ∈ supp R Z m := supp_mono (inter_subset_inter_right _ subset_union_left) _ hx
    have hyZ : y ∈ supp R Z m := supp_mono (inter_subset_inter_right _ subset_union_right) _ hy
    obtain ⟨x', rfl⟩ := supp_le_range R Z m hxZ
    obtain ⟨y', rfl⟩ := supp_le_range R Z m hyZ
    have hx' := supp_reflect R Z (S ∩ P) m x' hx
    have hy' := supp_reflect R Z (S ∩ Q) m y' hy
    have hb' : bd R m s' = x' + y' := by
      apply push_inj (incl Z) Subtype.val_injective m
      rw [← push_bd, hb, map_add]
    let U : Bool → Set Z := fun b => bif b then Subtype.val ⁻¹' P else Subtype.val ⁻¹' Q
    have hopen : ∀ b, IsOpen (U b) := by
      intro b
      cases b
      · exact hQ.preimage continuous_subtype_val
      · exact hP.preimage continuous_subtype_val
    have hcov : ∀ z : Z, ∃ b, z ∈ U b := by
      intro z
      rcases z.2.2 with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    let Small (k : ℕ) : Submodule R (singularChain R Z k) :=
      Submodule.span R {y : singularChain R Z k | ∃ σ : C(stdSimplex k, Z),
        (∃ b, range σ ⊆ U b) ∧ y = Finsupp.single σ (1 : R)}
    have hsmall (k : ℕ) (b : Bool) : supp R (U b) k ≤ Small k :=
      supp_le_of_single R _ fun σ hσ => Submodule.subset_span ⟨σ, ⟨b, hσ⟩, rfl⟩
    have hbd' : bd R m s' ∈ Small m := by
      rw [hb']
      refine add_mem (hsmall m true ?_) (hsmall m false ?_)
      · exact supp_mono (fun z hz => hz.2) _ hx'
      · exact supp_mono (fun z hz => hz.2) _ hy'
    obtain ⟨u, hu, t, hut⟩ := smallSimplices_boundary R Z Bool U hopen hcov m s' hbd'
    have hle : Small (m+1) ≤ supp R (U true) (m+1) ⊔ supp R (U false) (m+1) := by
      refine Submodule.span_le.mpr ?_
      rintro z ⟨σ, ⟨b, hσ⟩, rfl⟩
      cases b
      · exact Submodule.mem_sup_right (single_mem_supp R hσ 1)
      · exact Submodule.mem_sup_left (single_mem_supp R hσ 1)
    obtain ⟨uP, huP, uQ, huQ, he⟩ := Submodule.mem_sup.mp (hle hu)
    have mP : MapsTo (incl Z) (U true) (S ∩ P) := fun z hz => ⟨z.2.1, hz⟩
    have mQ : MapsTo (incl Z) (U false) (S ∩ Q) := fun z hz => ⟨z.2.1, hz⟩
    refine ⟨push R (m+1) (incl Z) uP, push_supp (incl Z) mP huP,
      push R (m+1) (incl Z) uQ, push_supp (incl Z) mQ huQ,
      push R (m+2) (incl Z) t, push_mem_supp R Z (m+2) t, ?_⟩
    change s' = u + bd R (m+1) t at hut
    rw [push_bd, hut, ← he, map_add, map_add]

/-- The boundary of a decomposed relative cycle splits over the two sets. -/
def SplitBd (S P Q : Set X) : (n : ℕ) → singularChain R X n → singularChain R X n → Prop
  | 0, _, _ => True
  | m+1, a, b => ∃ s ∈ supp R (S ∩ P) m, ∃ t ∈ supp R (S ∩ Q) m, bd R m (a + b) = s + t

/-- A relative cycle of a union of two open sets is homologous to a small one. -/
theorem decomp (S P Q : Set X) (hP : IsOpen P) (hQ : IsOpen Q) (n : ℕ)
    (c : singularChain R X n) (hc : c ∈ supp R (P ∪ Q) n) (hcyc : Cyc S n c) :
    ∃ z1 ∈ supp R P n, ∃ z2 ∈ supp R Q n, ∃ b ∈ supp R (P ∪ Q) (n+1),
      ∃ e ∈ supp R (S ∩ (P ∪ Q)) n, c = z1 + z2 + bd R n b + e ∧ SplitBd S P Q n z1 z2 := by
  have huniv : ∀ T : Set X, Set.univ ∩ T = T := univ_inter
  cases n with
  | zero =>
    obtain ⟨z1, h1, z2, h2, t, ht, he⟩ := small_split Set.univ P Q hP hQ 0 c
      (by rw [huniv]; exact hc) trivial
    rw [huniv] at h1 h2 ht
    exact ⟨z1, h1, z2, h2, t, ht, 0, zero_mem _, by rw [add_zero]; exact he, trivial⟩
  | succ m =>
    have hd : bd R m c ∈ supp R (S ∩ (P ∪ Q)) m := supp_inter' hcyc (bd_mem_supp R hc)
    obtain ⟨d1, hd1, d2, hd2, g, hg, he⟩ := small_split S P Q hP hQ m (bd R m c) hd (by
      cases m with
      | zero => trivial
      | succ k =>
        exact ⟨0, zero_mem _, 0, zero_mem _, by rw [bd_bd, add_zero]⟩)
    have hg' : g ∈ supp R (P ∪ Q) (m+1) := supp_mono inter_subset_right _ hg
    have hbd' : bd R m (c - g) = d1 + d2 := by
      rw [map_sub, he]; abel
    obtain ⟨z1, h1, z2, h2, t, ht, he'⟩ := small_split Set.univ P Q hP hQ (m+1) (c - g)
      (by rw [huniv]; exact sub_mem hc hg')
      ⟨d1, by rw [huniv]; exact supp_mono inter_subset_right _ hd1,
        d2, by rw [huniv]; exact supp_mono inter_subset_right _ hd2, hbd'⟩
    rw [huniv] at h1 h2 ht
    refine ⟨z1, h1, z2, h2, t, ht, g, hg, ?_, d1, hd1, d2, hd2, ?_⟩
    · rw [← he']; abel
    · have e : z1 + z2 = c - g - bd R (m+1) t := by rw [he']; abel
      rw [e, map_sub, bd_bd, sub_zero, hbd']

/-! ### Surjectivity and injectivity over a subset of the target -/

variable (f : C(X,Y)) (A : Set X) (B : Set Y) (hf : MapsTo f A B)

/-- Relative homology of the preimage of `V` surjects onto that of `V`, at chain level. -/
def SurjAt (V : Set Y) (n : ℕ) : Prop :=
  ∀ y ∈ supp R V n, Cyc B n y → ∃ x ∈ supp R (f ⁻¹' V) n, Cyc A n x ∧
    ∃ b ∈ supp R V (n+1), ∃ e ∈ supp R (B ∩ V) n, push R n f x = y + bd R n b + e

/-- Relative homology of the preimage of `V` injects into that of `V`, at chain level. -/
def InjAt (V : Set Y) (n : ℕ) : Prop :=
  ∀ x ∈ supp R (f ⁻¹' V) n, Cyc A n x → ∀ b ∈ supp R V (n+1), ∀ e ∈ supp R (B ∩ V) n,
    push R n f x = bd R n b + e →
      ∃ a ∈ supp R (f ⁻¹' V) (n+1), ∃ g ∈ supp R (A ∩ f ⁻¹' V) n, x = bd R n a + g

def Good (V : Set Y) : Prop :=
  (∀ n, SurjAt (R := R) f A B V n) ∧ (∀ n, InjAt (R := R) f A B V n)

include hf

omit hf in
theorem pushV {V : Set Y} {n : ℕ} {x : singularChain R X n} (hx : x ∈ supp R (f ⁻¹' V) n) :
    push R n f x ∈ supp R V n :=
  push_supp f (mapsTo_preimage f V) hx

theorem pushAB {V : Set Y} {n : ℕ} {g : singularChain R X n} (hg : g ∈ supp R (A ∩ f ⁻¹' V) n) :
    push R n f g ∈ supp R (B ∩ V) n :=
  push_supp f (show Set.MapsTo f (A ∩ f ⁻¹' V) (B ∩ V) from fun _ h => ⟨hf h.1, h.2⟩) hg

theorem push_cyc {n : ℕ} {x : singularChain R X n} (hx : Cyc A n x) :
    Cyc B n (push R n f x) := by
  cases n with
  | zero => trivial
  | succ m =>
    show bd R m (push R (m+1) f x) ∈ supp R B m
    rw [push_bd]
    exact push_supp f hf hx

theorem surj_union (V1 V2 : Set Y) (h1 : IsOpen V1) (h2 : IsOpen V2)
    (g1 : Good (R := R) f A B V1) (g2 : Good (R := R) f A B V2)
    (g12 : Good (R := R) f A B (V1 ∩ V2)) (n : ℕ) : SurjAt (R := R) f A B (V1 ∪ V2) n := by
  intro y hy hcyc
  obtain ⟨z1, hz1, z2, hz2, b, hb, e, he, hy', hsplit⟩ := decomp B V1 V2 h1 h2 n y hy hcyc
  have m1 : supp R V1 (n+1) ≤ supp R (V1 ∪ V2) (n+1) := supp_mono subset_union_left _
  have m2 : supp R V2 (n+1) ≤ supp R (V1 ∪ V2) (n+1) := supp_mono subset_union_right _
  have i1 : supp R (B ∩ V1) n ≤ supp R (B ∩ (V1 ∪ V2)) n :=
    supp_mono (inter_subset_inter_right _ subset_union_left) _
  have i2 : supp R (B ∩ V2) n ≤ supp R (B ∩ (V1 ∪ V2)) n :=
    supp_mono (inter_subset_inter_right _ subset_union_right) _
  have w1 : supp R (f ⁻¹' V1) n ≤ supp R (f ⁻¹' (V1 ∪ V2)) n :=
    supp_mono (preimage_mono subset_union_left) _
  have w2 : supp R (f ⁻¹' V2) n ≤ supp R (f ⁻¹' (V1 ∪ V2)) n :=
    supp_mono (preimage_mono subset_union_right) _
  cases n with
  | zero =>
    obtain ⟨x1, hx1, -, b1, hb1, e1, he1, q1⟩ := g1.1 0 z1 hz1 trivial
    obtain ⟨x2, hx2, -, b2, hb2, e2, he2, q2⟩ := g2.1 0 z2 hz2 trivial
    refine ⟨x1 + x2, add_mem (w1 hx1) (w2 hx2), trivial, b1 + b2 - b,
      sub_mem (add_mem (m1 hb1) (m2 hb2)) hb, e1 + e2 - e,
      sub_mem (add_mem (i1 he1) (i2 he2)) he, ?_⟩
    rw [map_add, q1, q2, hy', map_sub, map_add]
    abel
  | succ m =>
    obtain ⟨s1, hs1, s2, hs2, hbd⟩ := hsplit
    set w := bd R m z1 - s1 with hw
    have hw' : w = -bd R m z2 + s2 := by
      rw [map_add] at hbd
      rw [hw, sub_eq_iff_eq_add]
      rw [eq_sub_of_add_eq hbd]
      abel
    have hwV1 : w ∈ supp R V1 m :=
      sub_mem (bd_mem_supp R hz1) (supp_mono inter_subset_right _ hs1)
    have hwV2 : w ∈ supp R V2 m := by
      rw [hw']
      exact add_mem (neg_mem (bd_mem_supp R hz2)) (supp_mono inter_subset_right _ hs2)
    have hwcyc : Cyc B m w := by
      cases m with
      | zero => trivial
      | succ k =>
        show bd R k w ∈ supp R B k
        rw [hw, map_sub, bd_bd, zero_sub]
        exact neg_mem (bd_mem_supp R (supp_mono inter_subset_left _ hs1))
    obtain ⟨x, hx, hxc, p, hp, q, hq, hfx⟩ := g12.1 m w (supp_inter' hwV1 hwV2) hwcyc
    have hpV1 : p ∈ supp R V1 (m+1) := supp_mono inter_subset_left _ hp
    have hpV2 : p ∈ supp R V2 (m+1) := supp_mono inter_subset_right _ hp
    have hq1 : q ∈ supp R (B ∩ V1) m :=
      supp_mono (inter_subset_inter_right _ inter_subset_left) _ hq
    have hq2 : q ∈ supp R (B ∩ V2) m :=
      supp_mono (inter_subset_inter_right _ inter_subset_right) _ hq
    have hxW1 : x ∈ supp R (f ⁻¹' V1) m := supp_mono (preimage_mono inter_subset_left) _ hx
    have hxW2 : x ∈ supp R (f ⁻¹' V2) m := supp_mono (preimage_mono inter_subset_right) _ hx
    obtain ⟨a1, ha1, c1, hc1, hxa1⟩ := g1.2 m x hxW1 hxc (z1 + p) (add_mem hz1 hpV1) (q - s1)
      (sub_mem hq1 hs1) (by rw [hfx, hw, map_add]; abel)
    obtain ⟨a2, ha2, c2, hc2, hxa2⟩ := g2.2 m x hxW2 hxc (p - z2) (sub_mem hpV2 hz2) (q + s2)
      (add_mem hq2 hs2) (by rw [hfx, hw', map_sub]; abel)
    have hbda1 : bd R m a1 = x - c1 := by rw [hxa1]; abel
    have hbda2 : bd R m a2 = x - c2 := by rw [hxa2]; abel
    have hc1A : c1 ∈ supp R A m := supp_mono inter_subset_left _ hc1
    have hc2A : c2 ∈ supp R A m := supp_mono inter_subset_left _ hc2
    set u1 := push R (m+1) f a1 - z1 - p with hu1
    set u2 := push R (m+1) f a2 - p + z2 with hu2
    have hu1V : u1 ∈ supp R V1 (m+1) := sub_mem (sub_mem (pushV f ha1) hz1) hpV1
    have hu2V : u2 ∈ supp R V2 (m+1) := add_mem (sub_mem (pushV f ha2) hpV2) hz2
    have hu1c : Cyc B (m+1) u1 := by
      show bd R m u1 ∈ supp R B m
      have e' : bd R m u1 = -s1 + q - push R m f c1 := by
        rw [hu1, map_sub, map_sub, push_bd, hbda1, map_sub, hfx, hw]; abel
      rw [e']
      exact sub_mem (add_mem (neg_mem (supp_mono inter_subset_left _ hs1))
        (supp_mono inter_subset_left _ hq)) (push_supp f hf hc1A)
    have hu2c : Cyc B (m+1) u2 := by
      show bd R m u2 ∈ supp R B m
      have e' : bd R m u2 = s2 + q - push R m f c2 := by
        rw [hu2, map_add, map_sub, push_bd, hbda2, map_sub, hfx, hw']; abel
      rw [e']
      exact sub_mem (add_mem (supp_mono inter_subset_left _ hs2)
        (supp_mono inter_subset_left _ hq)) (push_supp f hf hc2A)
    obtain ⟨x1, hx1, hx1c, b1, hb1, e1, he1, q1⟩ := g1.1 (m+1) u1 hu1V hu1c
    obtain ⟨x2, hx2, hx2c, b2, hb2, e2, he2, q2⟩ := g2.1 (m+1) u2 hu2V hu2c
    have haW1 := supp_mono (R := R) (preimage_mono (f := f)
      (subset_union_left (s := V1) (t := V2))) (m+1) ha1
    have haW2 := supp_mono (R := R) (preimage_mono (f := f)
      (subset_union_right (s := V1) (t := V2))) (m+1) ha2
    refine ⟨a1 - a2 - x1 + x2, add_mem (sub_mem (sub_mem haW1 haW2) (w1 hx1)) (w2 hx2), ?_,
      b2 - b1 - b, sub_mem (sub_mem (m2 hb2) (m1 hb1)) hb, e2 - e1 - e,
      sub_mem (sub_mem (i2 he2) (i1 he1)) he, ?_⟩
    · show bd R m (a1 - a2 - x1 + x2) ∈ supp R A m
      rw [map_add, map_sub, map_sub, hbda1, hbda2]
      have e' : x - c1 - (x - c2) - bd R m x1 + bd R m x2 =
          c2 - c1 - bd R m x1 + bd R m x2 := by abel
      rw [e']
      exact add_mem (sub_mem (sub_mem hc2A hc1A) hx1c) hx2c
    · rw [map_add, map_sub, map_sub, q1, q2, hy', hu1, hu2, map_sub, map_sub]
      abel

theorem inj_union (V1 V2 : Set Y) (h1 : IsOpen V1) (h2 : IsOpen V2)
    (g1 : Good (R := R) f A B V1) (g2 : Good (R := R) f A B V2)
    (g12 : Good (R := R) f A B (V1 ∩ V2)) (n : ℕ) : InjAt (R := R) f A B (V1 ∪ V2) n := by
  intro x hx hcyc b hb e he hfx
  have hW1 : IsOpen (f ⁻¹' V1) := h1.preimage f.continuous
  have hW2 : IsOpen (f ⁻¹' V2) := h2.preimage f.continuous
  have hx' : x ∈ supp R (f ⁻¹' V1 ∪ f ⁻¹' V2) n := by
    rw [← preimage_union]; exact hx
  obtain ⟨x1, hx1, x2, hx2, β, hβ, ε, hε, hxd, hsplit⟩ :=
    decomp A (f ⁻¹' V1) (f ⁻¹' V2) hW1 hW2 n x hx' hcyc
  rw [← preimage_union] at hβ hε
  -- the part of `f x` carried by the two pieces bounds
  set b0 := b - push R (n+1) f β with hb0
  set e0 := e - push R n f ε with he0
  have hb0V : b0 ∈ supp R (V1 ∪ V2) (n+1) := sub_mem hb (pushV f hβ)
  have he0V : e0 ∈ supp R (B ∩ (V1 ∪ V2)) n := sub_mem he (pushAB f A B hf hε)
  have hsum : push R n f x1 + push R n f x2 = bd R n b0 + e0 := by
    have h' := congrArg (push R n f) hxd
    rw [hfx, map_add, map_add, map_add, ← push_bd] at h'
    rw [hb0, he0, map_sub]
    rw [eq_sub_of_add_eq (eq_sub_of_add_eq h'.symm)]
    abel
  obtain ⟨e1, he1, e2, he2, h', hh', hed⟩ := small_split B V1 V2 h1 h2 n e0 he0V (by
    cases n with
    | zero => trivial
    | succ m =>
      obtain ⟨s1, hs1, s2, hs2, hbd⟩ := hsplit
      refine ⟨push R m f s1, pushAB f A B hf hs1, push R m f s2, pushAB f A B hf hs2, ?_⟩
      have h' := congrArg (bd R m) hsum
      rw [map_add, map_add, bd_bd, zero_add] at h'
      rw [← h', push_bd, push_bd, ← map_add, ← map_add, ← map_add, hbd])
  have hh'V : h' ∈ supp R (V1 ∪ V2) (n+1) := supp_mono inter_subset_right _ hh'
  have he1V : e1 ∈ supp R V1 n := supp_mono inter_subset_right _ he1
  have he2V : e2 ∈ supp R V2 n := supp_mono inter_subset_right _ he2
  have huniv : ∀ T : Set Y, Set.univ ∩ T = T := univ_inter
  have hbd0 : bd R n (b0 + h') = (push R n f x1 - e1) + (push R n f x2 - e2) := by
    have e3 : bd R n h' = e0 - e1 - e2 := by rw [hed]; abel
    have e4 : bd R n b0 = push R n f x1 + push R n f x2 - e0 := by rw [hsum]; abel
    rw [map_add, e3, e4]; abel
  obtain ⟨b1, hb1, b2, hb2, k, hk, hbd1⟩ := small_split Set.univ V1 V2 h1 h2 (n+1) (b0 + h')
    (by rw [huniv]; exact add_mem hb0V hh'V)
    ⟨push R n f x1 - e1, by rw [huniv]; exact sub_mem (pushV f hx1) he1V,
      push R n f x2 - e2, by rw [huniv]; exact sub_mem (pushV f hx2) he2V, hbd0⟩
  rw [huniv] at hb1 hb2
  have hsum' : push R n f x1 + push R n f x2 = bd R n b1 + bd R n b2 + e1 + e2 := by
    have e5 : bd R n (b0 + h') = bd R n b1 + bd R n b2 := by
      rw [hbd1, map_add, map_add, bd_bd, add_zero]
    rw [← e5, hbd0]; abel
  set r := push R n f x1 - bd R n b1 - e1 with hr
  have hr' : r = -(push R n f x2 - bd R n b2 - e2) := by
    rw [hr, eq_sub_of_add_eq hsum']; abel
  have hrV1 : r ∈ supp R V1 n := sub_mem (sub_mem (pushV f hx1) (bd_mem_supp R hb1)) he1V
  have hrV2 : r ∈ supp R V2 n := by
    rw [hr']
    exact neg_mem (sub_mem (sub_mem (pushV f hx2) (bd_mem_supp R hb2)) he2V)
  have hrV : r ∈ supp R (V1 ∩ V2) n := supp_inter' hrV1 hrV2
  -- lift the connecting cycle
  have key : ∃ a ∈ supp R (f ⁻¹' (V1 ∩ V2)) n, Cyc A n (x1 - a) ∧ Cyc A n (x2 + a) ∧
      Cyc B n (r - push R n f a) := by
    cases n with
    | zero => exact ⟨0, zero_mem _, trivial, trivial, trivial⟩
    | succ m =>
      obtain ⟨s1, hs1, s2, hs2, hbd⟩ := hsplit
      set w := bd R m x1 - s1 with hw
      have hw' : w = -bd R m x2 + s2 := by
        rw [map_add] at hbd
        rw [hw, sub_eq_iff_eq_add]
        rw [eq_sub_of_add_eq hbd]
        abel
      have hwW1 : w ∈ supp R (f ⁻¹' V1) m :=
        sub_mem (bd_mem_supp R hx1) (supp_mono inter_subset_right _ hs1)
      have hwW2 : w ∈ supp R (f ⁻¹' V2) m := by
        rw [hw']
        exact add_mem (neg_mem (bd_mem_supp R hx2)) (supp_mono inter_subset_right _ hs2)
      have hwW : w ∈ supp R (f ⁻¹' (V1 ∩ V2)) m := by
        rw [preimage_inter]; exact supp_inter' hwW1 hwW2
      have hwc : Cyc A m w := by
        cases m with
        | zero => trivial
        | succ j =>
          show bd R j w ∈ supp R A j
          rw [hw, map_sub, bd_bd, zero_sub]
          exact neg_mem (bd_mem_supp R (supp_mono inter_subset_left _ hs1))
      have hfs1 : push R m f s1 ∈ supp R B m :=
        supp_mono inter_subset_left _ (pushAB f A B hf hs1)
      have hfw : push R m f w = bd R m r + (bd R m e1 - push R m f s1) := by
        rw [hr, hw]; simp only [map_sub, bd_bd, sub_zero, push_bd]; abel
      have he'B : bd R m e1 - push R m f s1 ∈ supp R B m :=
        sub_mem (bd_mem_supp R (supp_mono inter_subset_left _ he1)) hfs1
      have he'V : bd R m e1 - push R m f s1 ∈ supp R (V1 ∩ V2) m := by
        have e6 : bd R m e1 - push R m f s1 = push R m f w - bd R m r := by rw [hfw]; abel
        rw [e6]
        exact sub_mem (pushV f hwW) (bd_mem_supp R hrV)
      obtain ⟨a, ha, q, hq, haq⟩ := g12.2 m w hwW hwc r hrV _ (supp_inter' he'B he'V) hfw
      have hbda : bd R m a = w - q := by rw [haq]; abel
      have hqA : q ∈ supp R A m := supp_mono inter_subset_left _ hq
      refine ⟨a, ha, ?_, ?_, ?_⟩
      · show bd R m (x1 - a) ∈ supp R A m
        have e7 : bd R m (x1 - a) = s1 + q := by rw [map_sub, hbda, hw]; abel
        rw [e7]
        exact add_mem (supp_mono inter_subset_left _ hs1) hqA
      · show bd R m (x2 + a) ∈ supp R A m
        have e8 : bd R m (x2 + a) = s2 - q := by rw [map_add, hbda, hw']; abel
        rw [e8]
        exact sub_mem (supp_mono inter_subset_left _ hs2) hqA
      · show bd R m (r - push R (m+1) f a) ∈ supp R B m
        have e9 : bd R m (r - push R (m+1) f a) =
            push R m f s1 + push R m f q - bd R m e1 := by
          have e10 : bd R m r = push R m f w - (bd R m e1 - push R m f s1) := by
            rw [hfw]; abel
          rw [map_sub, push_bd, hbda, e10]; simp only [map_sub]; abel
        rw [e9]
        exact sub_mem (add_mem hfs1 (push_supp f hf hqA))
          (bd_mem_supp R (supp_mono inter_subset_left _ he1))
  obtain ⟨a, ha, hc1, hc2, hcr⟩ := key
  have haW1 : a ∈ supp R (f ⁻¹' V1) n := supp_mono (preimage_mono inter_subset_left) _ ha
  have haW2 : a ∈ supp R (f ⁻¹' V2) n := supp_mono (preimage_mono inter_subset_right) _ ha
  obtain ⟨c, hcW, hcc, p, hp, q, hq, hfc⟩ := g12.1 n (r - push R n f a)
    (sub_mem hrV (pushV f ha)) hcr
  have hcW1 : c ∈ supp R (f ⁻¹' V1) n := supp_mono (preimage_mono inter_subset_left) _ hcW
  have hcW2 : c ∈ supp R (f ⁻¹' V2) n := supp_mono (preimage_mono inter_subset_right) _ hcW
  have hsubc : ∀ (u v : singularChain R X n), Cyc A n u → Cyc A n v → Cyc A n (u - v) := by
    intro u v hu hv
    refine cyc_of_rel (R := R) ?_
    have := rel_add (rel_of_cyc hu) (rel_smul (-1 : R) (rel_of_cyc hv))
    rwa [neg_one_smul, ← sub_eq_add_neg] at this
  have haddc : ∀ (u v : singularChain R X n), Cyc A n u → Cyc A n v → Cyc A n (u + v) :=
    fun u v hu hv => cyc_of_rel (rel_add (rel_of_cyc hu) (rel_of_cyc hv))
  obtain ⟨a1, ha1, g1', hg1, hx1a⟩ := g1.2 n (x1 - a - c) (sub_mem (sub_mem hx1 haW1) hcW1)
    (hsubc _ _ hc1 hcc) (b1 - p) (sub_mem hb1 (supp_mono inter_subset_left _ hp)) (e1 - q)
    (sub_mem he1 (supp_mono (inter_subset_inter_right _ inter_subset_left) _ hq)) (by
      rw [map_sub, map_sub, hfc, map_sub, hr]; abel)
  obtain ⟨a2, ha2, g2', hg2, hx2a⟩ := g2.2 n (x2 + a + c) (add_mem (add_mem hx2 haW2) hcW2)
    (haddc _ _ hc2 hcc) (b2 + p) (add_mem hb2 (supp_mono inter_subset_right _ hp)) (e2 + q)
    (add_mem he2 (supp_mono (inter_subset_inter_right _ inter_subset_right) _ hq)) (by
      have e11 : push R n f x2 = -r + bd R n b2 + e2 := by rw [hr']; abel
      rw [map_add, map_add, hfc, map_add, e11]; abel)
  have w1 : supp R (f ⁻¹' V1) (n+1) ≤ supp R (f ⁻¹' (V1 ∪ V2)) (n+1) :=
    supp_mono (preimage_mono subset_union_left) _
  have w2 : supp R (f ⁻¹' V2) (n+1) ≤ supp R (f ⁻¹' (V1 ∪ V2)) (n+1) :=
    supp_mono (preimage_mono subset_union_right) _
  have i1 : supp R (A ∩ f ⁻¹' V1) n ≤ supp R (A ∩ f ⁻¹' (V1 ∪ V2)) n :=
    supp_mono (inter_subset_inter_right _ (preimage_mono subset_union_left)) _
  have i2 : supp R (A ∩ f ⁻¹' V2) n ≤ supp R (A ∩ f ⁻¹' (V1 ∪ V2)) n :=
    supp_mono (inter_subset_inter_right _ (preimage_mono subset_union_right)) _
  refine ⟨a1 + a2 + β, add_mem (add_mem (w1 ha1) (w2 ha2)) hβ, g1' + g2' + ε,
    add_mem (add_mem (i1 hg1) (i2 hg2)) hε, ?_⟩
  have e12 : x = (x1 - a - c) + (x2 + a + c) + bd R n β + ε := by rw [hxd]; abel
  rw [e12, hx1a, hx2a, map_add, map_add]
  abel

theorem good_union (V1 V2 : Set Y) (h1 : IsOpen V1) (h2 : IsOpen V2)
    (g1 : Good (R := R) f A B V1) (g2 : Good (R := R) f A B V2)
    (g12 : Good (R := R) f A B (V1 ∩ V2)) : Good (R := R) f A B (V1 ∪ V2) :=
  ⟨surj_union f A B hf V1 V2 h1 h2 g1 g2 g12, inj_union f A B hf V1 V2 h1 h2 g1 g2 g12⟩

omit hf

theorem good_empty : Good (R := R) f A B (∅ : Set Y) := by
  constructor
  · intro n y hy _
    have h0 : y = 0 := ImplicitAtlas.Full.HA.Impl.ReliefConvention.eq_zero_of_supp_empty R n y hy
    subst h0
    refine ⟨0, zero_mem _, ?_, 0, zero_mem _, 0, zero_mem _, by simp⟩
    cases n with
    | zero => trivial
    | succ m =>
      show bd R m 0 ∈ supp R A m
      rw [map_zero]; exact zero_mem _
  · intro n x hx _ b _ e _ _
    rw [preimage_empty] at hx
    have h0 : x = 0 := ImplicitAtlas.Full.HA.Impl.ReliefConvention.eq_zero_of_supp_empty R n x hx
    exact ⟨0, zero_mem _, 0, zero_mem _, by rw [h0, map_zero, add_zero]⟩

include hf

theorem good_biUnion {κ : Type} (U : κ → Set Y) (hU : ∀ i, IsOpen (U i)) (s : Finset κ) :
    ∀ T : Set Y, IsOpen T →
      (∀ Q : Finset κ, Q ⊆ s → Q.Nonempty → Good (R := R) f A B (T ∩ ⋂ i ∈ Q, U i)) →
      Good (R := R) f A B (T ∩ ⋃ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro T _ _
    have e : T ∩ ⋃ i ∈ (∅ : Finset κ), U i = ∅ := by simp
    rw [e]
    exact good_empty f A B
  | @insert a s ha ih =>
    intro T hT h
    have hs : IsOpen (⋃ i ∈ s, U i) := isOpen_biUnion fun i _ => hU i
    have e : T ∩ ⋃ i ∈ insert a s, U i = (T ∩ ⋃ i ∈ s, U i) ∪ (T ∩ U a) := by
      rw [Finset.set_biUnion_insert, union_comm, inter_union_distrib_left]
    have e' : (T ∩ ⋃ i ∈ s, U i) ∩ (T ∩ U a) = (T ∩ U a) ∩ ⋃ i ∈ s, U i := by
      ext y
      simp only [mem_inter_iff]
      tauto
    rw [e]
    refine good_union f A B hf _ _ (hT.inter hs) (hT.inter (hU a)) ?_ ?_ ?_
    · exact ih T hT fun Q hQ hne => h Q (hQ.trans (Finset.subset_insert _ _)) hne
    · have := h {a} (by simp) (Finset.singleton_nonempty a)
      rwa [Finset.set_biInter_singleton] at this
    · rw [e']
      refine ih (T ∩ U a) (hT.inter (hU a)) fun Q hQ hne => ?_
      have := h (insert a Q) (Finset.insert_subset_insert a hQ) (Finset.insert_nonempty _ _)
      rwa [Finset.set_biInter_insert, ← inter_assoc] at this

/-! ### Translation from and to homology -/

theorem good_of_bijective (V : Set Y)
    (h : ∀ q : ℕ, Function.Bijective (pm (R := R)
      (Subtype.val ⁻¹' A : Set ↥(f ⁻¹' V)) (Subtype.val ⁻¹' B : Set ↥V)
      ⟨Set.MapsTo.restrict f (f ⁻¹' V) V (Set.mapsTo_preimage _ _),
        f.continuous.restrict (Set.mapsTo_preimage _ _)⟩ (fun _ hx => hf hx) q)) :
    Good (R := R) f A B V := by
  set g : C(↥(f ⁻¹' V), ↥V) := ⟨Set.MapsTo.restrict f (f ⁻¹' V) V (Set.mapsTo_preimage _ _),
    f.continuous.restrict (Set.mapsTo_preimage _ _)⟩ with hg
  have hgm : MapsTo g (Subtype.val ⁻¹' A : Set ↥(f ⁻¹' V)) (Subtype.val ⁻¹' B : Set ↥V) :=
    fun _ hx => hf hx
  have hcomm : ∀ (n : ℕ) (x : singularChain R ↥(f ⁻¹' V) n),
      push R n (incl V) (push R n g x) = push R n f (push R n (incl (f ⁻¹' V)) x) := by
    intro n x
    rw [← push_comp, ← push_comp]
    rfl
  have liftA : ∀ (n : ℕ) (x : singularChain R ↥(f ⁻¹' V) n),
      Cyc A n (push R n (incl (f ⁻¹' V)) x) →
        Cyc (Subtype.val ⁻¹' A : Set ↥(f ⁻¹' V)) n x := by
    intro n x hx
    cases n with
    | zero => trivial
    | succ m =>
      refine supp_reflect R (f ⁻¹' V) A m (bd R m x) ?_
      rw [← push_bd]
      exact hx
  have incA : MapsTo (incl (f ⁻¹' V)) (Subtype.val ⁻¹' A : Set ↥(f ⁻¹' V)) A := fun _ h => h
  have incAV : MapsTo (incl (f ⁻¹' V)) (Subtype.val ⁻¹' A : Set ↥(f ⁻¹' V)) (A ∩ f ⁻¹' V) :=
    fun z h => ⟨h, z.2⟩
  have incBV : MapsTo (incl V) (Subtype.val ⁻¹' B : Set ↥V) (B ∩ V) := fun z h => ⟨h, z.2⟩
  constructor
  · intro n y hy hcyc
    obtain ⟨y', rfl⟩ := supp_le_range R V n hy
    have hy' : Cyc (Subtype.val ⁻¹' B : Set ↥V) n y' := by
      cases n with
      | zero => trivial
      | succ m =>
        refine supp_reflect R V B m (bd R m y') ?_
        rw [← push_bd]
        exact hcyc
    have hrel := rel_of_cyc hy'
    obtain ⟨ξ, hξ⟩ := (h n).2 (cl R (Subtype.val ⁻¹' B : Set ↥V) n y')
    obtain ⟨x', hx', rfl⟩ := cl_surj (Subtype.val ⁻¹' A : Set ↥(f ⁻¹' V)) n ξ
    obtain ⟨hpr, hpm⟩ := pm_cl g hgm hx'
    rw [hpm] at hξ
    have hsub : Rel R (Subtype.val ⁻¹' B : Set ↥V) n (push R n g x' - y') := by
      have := rel_add hpr (rel_smul (-1 : R) hrel)
      rwa [neg_one_smul, ← sub_eq_add_neg] at this
    have h0 : cl R (Subtype.val ⁻¹' B : Set ↥V) n (push R n g x' - y') = 0 := by
      have e1 := cl_add hsub hrel
      rw [sub_add_cancel, hξ] at e1
      exact add_left_eq_self.mp e1.symm
    obtain ⟨q, hq⟩ := (cl_eq_zero_iff hsub).mp h0
    refine ⟨push R n (incl (f ⁻¹' V)) x', push_mem_supp R _ n x', ?_,
      push R (n+1) (incl V) q, push_mem_supp R V (n+1) q,
      push R n (incl V) (push R n g x' - y' - bd R n q), push_supp (incl V) incBV hq, ?_⟩
    · cases n with
      | zero => trivial
      | succ m =>
        show bd R m (push R (m+1) (incl (f ⁻¹' V)) x') ∈ supp R A m
        rw [push_bd]
        exact push_supp _ incA (cyc_of_rel hx')
    · rw [← hcomm, push_bd, ← map_add, ← map_add]
      congr 1
      abel
  · intro n x hx hcyc b hb e he hfx
    obtain ⟨x', rfl⟩ := supp_le_range R (f ⁻¹' V) n hx
    obtain ⟨b', rfl⟩ := supp_le_range R V (n+1) hb
    have heV : e ∈ supp R V n := supp_mono inter_subset_right _ he
    obtain ⟨e', rfl⟩ := supp_le_range R V n heV
    have he' := supp_reflect R V B n e' (supp_mono inter_subset_left _ he)
    have hx' := rel_of_cyc (liftA n x' hcyc)
    have hgx : push R n g x' = bd R n b' + e' := by
      apply push_inj (incl V) Subtype.val_injective n
      rw [hcomm, hfx, map_add, push_bd]
    obtain ⟨hpr, hpm⟩ := pm_cl g hgm hx'
    have h0 : cl R (Subtype.val ⁻¹' B : Set ↥V) n (push R n g x') = 0 :=
      (cl_eq_zero_iff hpr).mpr ⟨b', by rw [hgx, add_sub_cancel_left]; exact he'⟩
    have hcl : cl R (Subtype.val ⁻¹' A : Set ↥(f ⁻¹' V)) n x' = 0 := by
      apply (h n).1
      rw [hpm, h0, map_zero]
    obtain ⟨a, ha⟩ := (cl_eq_zero_iff hx').mp hcl
    refine ⟨push R (n+1) (incl (f ⁻¹' V)) a, push_mem_supp R _ (n+1) a,
      push R n (incl (f ⁻¹' V)) (x' - bd R n a), push_supp _ incAV ha, ?_⟩
    rw [push_bd, ← map_add]
    congr 1
    abel

theorem bijective_of_good (h : Good (R := R) f A B (Set.univ : Set Y)) (n : ℕ) :
    Function.Bijective (pm (R := R) A B f hf n) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun ξ hξ => ?_
    obtain ⟨x, hx, rfl⟩ := cl_surj A n ξ
    obtain ⟨hpr, hpm⟩ := pm_cl f hf hx
    rw [hpm] at hξ
    obtain ⟨b, hb⟩ := (cl_eq_zero_iff hpr).mp hξ
    have hbu : push R n f x - bd R n b ∈ supp R (B ∩ Set.univ) n := by rwa [inter_univ]
    obtain ⟨a, -, g, hg, hxa⟩ := h.2 n x (by rw [preimage_univ]; exact supp_univ' n x)
      (cyc_of_rel hx) b (supp_univ' (n+1) b) _ hbu (by abel)
    refine (cl_eq_zero_iff hx).mpr ⟨a, ?_⟩
    have e1 : x - bd R n a = g := by rw [hxa]; abel
    rw [e1]
    exact supp_mono inter_subset_left _ hg
  · intro ξ
    obtain ⟨y, hy, rfl⟩ := cl_surj B n ξ
    obtain ⟨x, -, hxc, b, -, e, he, hfx⟩ := h.1 n y (supp_univ' n y) (cyc_of_rel hy)
    have hx := rel_of_cyc hxc
    obtain ⟨hpr, hpm⟩ := pm_cl f hf hx
    refine ⟨cl R A n x, ?_⟩
    rw [hpm]
    have hsub : Rel R B n (push R n f x - y) := by
      have := rel_add hpr (rel_smul (-1 : R) hy)
      rwa [neg_one_smul, ← sub_eq_add_neg] at this
    have h0 : cl R B n (push R n f x - y) = 0 := by
      refine (cl_eq_zero_iff hsub).mpr ⟨b, ?_⟩
      have e1 : push R n f x - y - bd R n b = e := by rw [hfx]; abel
      rw [e1]
      exact supp_mono inter_subset_left _ he
    have e2 := cl_add hsub hy
    rw [sub_add_cancel, h0, zero_add] at e2
    exact e2

omit hf [TopologicalSpace X] [TopologicalSpace Y] in
theorem proved : ImplicitAtlas.Full.XP.PurityParts.RelativeHomologyLocalStatement := by
  intro X Y _ _ f A B hf κ _ U hU hcov h q
  classical
  have hgood : Good (R := ℚ) f A B (Set.univ ∩ ⋃ i ∈ (Finset.univ : Finset κ), U i) := by
    refine good_biUnion f A B hf U hU Finset.univ Set.univ isOpen_univ fun Q _ hQ => ?_
    rw [univ_inter]
    exact good_of_bijective f A B hf _ (h Q hQ)
  have e : (Set.univ : Set Y) ∩ ⋃ i ∈ (Finset.univ : Finset κ), U i = Set.univ := by
    rw [univ_inter]
    simpa using hcov
  rw [e] at hgood
  exact bijective_of_good f A B hf hgood q

end

end ImplicitAtlas.Impl.Full.XP.Completion.PCPurityMV
