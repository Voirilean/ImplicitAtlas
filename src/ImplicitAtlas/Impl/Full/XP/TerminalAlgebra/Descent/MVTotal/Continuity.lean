import ImplicitAtlas.Impl.Full.HA.HomotopyDescent.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.MVTotal.Systems

/-!
# Compact continuity as acyclicity of restriction cones

For a compactum `K`, the cones of the restriction maps `F(L) → F(K)` over the
compact neighbourhoods `L` of `K` form a system of complexes. Pardon A.2.5
compact continuity at `K` says exactly that this system is acyclic.
-/

noncomputable section
open CategoryTheory HomologicalComplex Set
namespace ImplicitAtlas.Full.HA

variable {R X : Type} [CommRing R] [TopologicalSpace X]

theorem res_res_apply (F : KComplex R X) (A B C : KSet X) (h : B.1 ⊆ A.1) (g : C.1 ⊆ B.1)
    (n : ℤ) (x : (F.obj A).X n) :
    (F.res B C g).f n ((F.res A B h).f n x) = (F.res A C (g.trans h)).f n x :=
  congrArg (fun f : F.obj A ⟶ F.obj C => f.f n x) (F.res_comp A B C h g)

theorem res_self_apply (F : KComplex R X) (A : KSet X) (h : A.1 ⊆ A.1) (n : ℤ)
    (x : (F.obj A).X n) : (F.res A A h).f n x = x :=
  congrArg (fun f : F.obj A ⟶ F.obj A => f.f n x) (F.res_id A)

theorem arrow_res_apply {F G : KComplex R X} (u : KArrow F G) (K L : KSet X) (h : L.1 ⊆ K.1)
    (n : ℤ) (x : (F.obj K).X n) :
    (G.res K L h).f n ((u.app K).f n x) = (u.app L).f n ((F.res K L h).f n x) :=
  (congrArg (fun f : F.obj K ⟶ G.obj L => f.f n x) (u.naturality K L h)).symm

theorem class_zero_succ (A : ComplexOf R) (k : ℤ) (z : A.cycles (k+1)) :
    A.homologyπ (k+1) z = 0 ↔ ∃ x : A.X k, A.d k (k+1) x = A.iCycles (k+1) z := by
  rw [DR.HomProduct.kernel_iff]
  rw [show k+1-1 = k by omega]

theorem resH_class_zero (F : KComplex R X) (L M : KSet X) (g : M.1 ⊆ L.1) (k : ℤ)
    (c : (F.obj L).cycles (k+1)) :
    resH F (k+1) L M g ((F.obj L).homologyπ (k+1) c) = 0 ↔
      ∃ t : (F.obj M).X k,
        (F.res L M g).f (k+1) ((F.obj L).iCycles (k+1) c) = (F.obj M).d k (k+1) t := by
  unfold resH
  rw [map_class_int, class_zero_succ]
  refine exists_congr fun t => ?_
  rw [map_cycle_int]
  exact eq_comm

/-- Surjectivity of the class comparison, on representatives. -/
theorem class_surj_cycles (F : KComplex R X) (K : KSet X) (S : Set (KSet X)) (k : ℤ) :
    (∀ a : (F.obj K).homology (k+1), ∃ (L : KSet X) (_ : L ∈ S) (h : K.1 ⊆ L.1)
      (b : (F.obj L).homology (k+1)), resH F (k+1) L K h b = a) ↔
    ∀ z : (F.obj K).X (k+1), (F.obj K).d (k+1) (k+1+1) z = 0 →
      ∃ (L : KSet X) (_ : L ∈ S) (h : K.1 ⊆ L.1) (w : (F.obj L).X (k+1)),
        (F.obj L).d (k+1) (k+1+1) w = 0 ∧ ∃ t : (F.obj K).X k,
          (F.res L K h).f (k+1) w = z + (F.obj K).d k (k+1) t := by
  constructor
  · intro hs z hz
    obtain ⟨c, hc⟩ := DR.HomProduct.lift_exists (F.obj K) (k+1) z hz
    obtain ⟨L, hL, h, b, hb⟩ := hs ((F.obj K).homologyπ (k+1) c)
    obtain ⟨w, hw⟩ := class_surj_int (F.obj L) (k+1) b
    have h0 : (F.obj K).homologyπ (k+1) (cyclesMap (F.res L K h) (k+1) w - c) = 0 := by
      rw [map_sub, ← map_class_int, hw]
      exact sub_eq_zero.mpr hb
    obtain ⟨t, ht⟩ := (class_zero_succ _ k _).mp h0
    rw [map_sub, map_cycle_int, hc] at ht
    refine ⟨L, hL, h, (F.obj L).iCycles (k+1) w, cycle_closed_int _ _ w, t, ?_⟩
    rw [ht]
    abel
  · intro hs a
    obtain ⟨c, hc⟩ := class_surj_int (F.obj K) (k+1) a
    obtain ⟨L, hL, h, w, hw, t, ht⟩ := hs _ (cycle_closed_int _ _ c)
    obtain ⟨v, hv⟩ := DR.HomProduct.lift_exists (F.obj L) (k+1) w hw
    refine ⟨L, hL, h, (F.obj L).homologyπ (k+1) v, ?_⟩
    have h0 : (F.obj K).homologyπ (k+1) (cyclesMap (F.res L K h) (k+1) v - c) = 0 := by
      apply (class_zero_succ _ k _).mpr
      refine ⟨t, ?_⟩
      rw [map_sub, map_cycle_int, hv, ht]
      abel
    rw [map_sub, sub_eq_zero] at h0
    unfold resH
    rw [map_class_int, h0, hc]

/-- The zero-kernel condition of the class comparison, on representatives. -/
theorem class_inj_cycles (F : KComplex R X) (K : KSet X) (S : Set (KSet X)) (k : ℤ) :
    (∀ (L : KSet X), L ∈ S → ∀ (h : K.1 ⊆ L.1) (b : (F.obj L).homology (k+1)),
      resH F (k+1) L K h b = 0 →
      ∃ (M : KSet X) (_ : M ∈ S) (g : M.1 ⊆ L.1), resH F (k+1) L M g b = 0) ↔
    ∀ (L : KSet X), L ∈ S → ∀ (h : K.1 ⊆ L.1) (w : (F.obj L).X (k+1)),
      (F.obj L).d (k+1) (k+1+1) w = 0 →
      (∃ t : (F.obj K).X k, (F.res L K h).f (k+1) w = (F.obj K).d k (k+1) t) →
      ∃ (M : KSet X) (_ : M ∈ S) (g : M.1 ⊆ L.1) (s : (F.obj M).X k),
        (F.res L M g).f (k+1) w = (F.obj M).d k (k+1) s := by
  constructor
  · intro hi L hL h w hw ht
    obtain ⟨c, hc⟩ := DR.HomProduct.lift_exists (F.obj L) (k+1) w hw
    obtain ⟨M, hM, g, hg⟩ := hi L hL h ((F.obj L).homologyπ (k+1) c)
      ((resH_class_zero F L K h k c).mpr (by rw [hc]; exact ht))
    obtain ⟨s, hs⟩ := (resH_class_zero F L M g k c).mp hg
    rw [hc] at hs
    exact ⟨M, hM, g, s, hs⟩
  · intro hi L hL h b hb
    obtain ⟨c, rfl⟩ := class_surj_int (F.obj L) (k+1) b
    obtain ⟨M, hM, g, s, hs⟩ := hi L hL h _ (cycle_closed_int _ _ c)
      ((resH_class_zero F L K h k c).mp hb)
    exact ⟨M, hM, g, (resH_class_zero F L M g k c).mpr ⟨s, hs⟩⟩

/-- The map of mapping cones induced by a commutative square. -/
def coneMapC {A B A' B' : ComplexOf R} (u : A ⟶ B) (u' : A' ⟶ B') (f : A ⟶ A') (g : B ⟶ B')
    (h : ∀ (n : ℤ) (x : A.X n), u'.f n (f.f n x) = g.f n (u.f n x)) : cone u ⟶ cone u' where
  f n := ModuleCat.ofHom (LinearMap.prodMap (f.f (n+1)).hom (g.f n).hom)
  comm' := by
    intro i j hij
    rw [ComplexShape.up_Rel] at hij
    subst j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a, b⟩
    change (cone u').d i (i+1) ((f.f (i+1) a, g.f i b) : A'.X (i+1) × B'.X i) =
      ((f.f (i+1+1) (((cone u).d i (i+1) ((a, b) : A.X (i+1) × B.X i) :
          A.X (i+1+1) × B.X (i+1))).1,
        g.f (i+1) (((cone u).d i (i+1) ((a, b) : A.X (i+1) × B.X i) :
          A.X (i+1+1) × B.X (i+1))).2) : A'.X (i+1+1) × B'.X (i+1))
    refine (cone_d_pair u' i _ _).trans (Eq.trans ?_
      (congrArg (fun p : A.X (i+1+1) × B.X (i+1) =>
        ((f.f (i+1+1) p.1, g.f (i+1) p.2) : A'.X (i+1+1) × B'.X (i+1)))
        (cone_d_pair u i a b)).symm)
    refine Prod.ext ?_ ?_
    · change -(A'.d (i+1) (i+1+1) (f.f (i+1) a)) = f.f (i+1+1) (-(A.d (i+1) (i+1+1) a))
      rw [map_neg, differential_map_int]
    · change u'.f (i+1) (f.f (i+1) a) + B'.d i (i+1) (g.f i b) =
        g.f (i+1) (u.f (i+1) a + B.d i (i+1) b)
      rw [map_add, h, differential_map_int]

theorem coneMapC_degExact {A1 B1 A2 B2 A3 B3 : ComplexOf R}
    {u1 : A1 ⟶ B1} {u2 : A2 ⟶ B2} {u3 : A3 ⟶ B3}
    {f1 : A1 ⟶ A2} {g1 : B1 ⟶ B2} {f2 : A2 ⟶ A3} {g2 : B2 ⟶ B3}
    (h1 : ∀ (n : ℤ) (x : A1.X n), u2.f n (f1.f n x) = g1.f n (u1.f n x))
    (h2 : ∀ (n : ℤ) (x : A2.X n), u3.f n (f2.f n x) = g2.f n (u2.f n x))
    (hA : DegExact f1 f2) (hB : DegExact g1 g2) :
    DegExact (coneMapC u1 u2 f1 g1 h1) (coneMapC u2 u3 f2 g2 h2) := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    have e1 := congrArg (fun p : A2.X (n+1) × B2.X n => p.1) h
    have e2 := congrArg (fun p : A2.X (n+1) × B2.X n => p.2) h
    exact Prod.ext ((hA (n+1)).1 e1) ((hB n).1 e2)
  · rintro ⟨a, b⟩
    change ((f2.f (n+1) a, g2.f n b) : A3.X (n+1) × B3.X n) = 0 ↔
      ∃ y : A1.X (n+1) × B1.X n, ((f1.f (n+1) y.1, g1.f n y.2) : A2.X (n+1) × B2.X n) = (a, b)
    constructor
    · intro h
      obtain ⟨c, hc⟩ := ((hA (n+1)).2.1 a).mp
        (congrArg (fun p : A3.X (n+1) × B3.X n => p.1) h)
      obtain ⟨d, hd⟩ := ((hB n).2.1 b).mp (congrArg (fun p : A3.X (n+1) × B3.X n => p.2) h)
      exact ⟨(c, d), Prod.ext hc hd⟩
    · rintro ⟨⟨c, d⟩, e⟩
      have e1 := congrArg (fun p : A2.X (n+1) × B2.X n => p.1) e
      have e2 := congrArg (fun p : A2.X (n+1) × B2.X n => p.2) e
      exact Prod.ext (((hA (n+1)).2.1 a).mpr ⟨c, e1⟩) (((hB n).2.1 b).mpr ⟨d, e2⟩)
  · rintro ⟨a, b⟩
    obtain ⟨c, hc⟩ := (hA (n+1)).2.2 a
    obtain ⟨d, hd⟩ := (hB n).2.2 b
    exact ⟨((c, d) : A2.X (n+1) × B2.X n), Prod.ext hc hd⟩

/-- Compact neighbourhoods of `K`. -/
abbrev Nbhd (K : KSet X) : Type := {L : KSet X // K.1 ⊆ interior L.1}

/-- The restriction cones over the compact neighbourhoods of `K`. -/
def contSys (F : KComplex R X) (K : KSet X) : CSystem R (Nbhd K) where
  obj L := cone (F.res L.1 K (L.2.trans interior_subset))
  res {L M} h := coneMapC _ _ (F.res L.1 M.1 h) (𝟙 (F.obj K))
    (fun n x => res_res_apply F L.1 M.1 K h (M.2.trans interior_subset) n x)
  res_res {L M N} h g n x := by
    obtain ⟨a, b⟩ := x
    exact Prod.ext (res_res_apply F L.1 M.1 N.1 h g (n+1) a) rfl

theorem contSys_acyclic_iff (F : KComplex R X) (K : KSet X) : (contSys F K).Acyclic ↔
    ∀ (m : ℤ) (L : Nbhd K) (a : (F.obj L.1).X (m+1+1)) (b : (F.obj K).X (m+1)),
      (F.obj L.1).d (m+1+1) (m+1+1+1) a = 0 →
      (F.res L.1 K (L.2.trans interior_subset)).f (m+1+1) a +
        (F.obj K).d (m+1) (m+1+1) b = 0 →
      ∃ (M : Nbhd K) (g : M.1.1 ⊆ L.1.1) (y1 : (F.obj M.1).X (m+1)) (y2 : (F.obj K).X m),
        -((F.obj M.1).d (m+1) (m+1+1) y1) = (F.res L.1 M.1 g).f (m+1+1) a ∧
        (F.res M.1 K (M.2.trans interior_subset)).f (m+1) y1 + (F.obj K).d m (m+1) y2 = b := by
  constructor
  · intro h m L a b ha hab
    have hz : ((contSys F K).obj L).d (m+1) (m+1+1)
        ((a, b) : (F.obj L.1).X (m+1+1) × (F.obj K).X (m+1)) = 0 := by
      refine (cone_d_pair (F.res L.1 K (L.2.trans interior_subset)) (m+1) a b).trans ?_
      refine Prod.ext ?_ hab
      change -((F.obj L.1).d (m+1+1) (m+1+1+1) a) = 0
      rw [ha, neg_zero]
    obtain ⟨M, hM, ⟨y1, y2⟩, hy⟩ := h m L _ hz
    have e := (cone_d_pair (F.res M.1 K (M.2.trans interior_subset)) m y1 y2).symm.trans hy
    exact ⟨M, hM, y1, y2, congrArg Prod.fst e, congrArg Prod.snd e⟩
  · intro h m L z hz
    obtain ⟨a, b⟩ := z
    have e := (cone_d_pair (F.res L.1 K (L.2.trans interior_subset)) (m+1) a b).symm.trans hz
    obtain ⟨M, g, y1, y2, h1, h2⟩ := h m L a b
      (neg_eq_zero.mp (congrArg Prod.fst e)) (congrArg Prod.snd e)
    refine ⟨M, g, ((y1, y2) : (F.obj M.1).X (m+1) × (F.obj K).X m), ?_⟩
    exact (cone_d_pair (F.res M.1 K (M.2.trans interior_subset)) m y1 y2).trans (Prod.ext h1 h2)

theorem compactContinuity_iff [T2Space X] [LocallyCompactSpace X] (F : KComplex R X) :
    compactContinuity F ↔ ∀ K, (contSys F K).Acyclic := by
  unfold compactContinuity classComparison
  refine forall_congr' fun K => ?_
  rw [contSys_acyclic_iff]
  constructor
  · intro hc m L a b ha hab
    have hi := (class_inj_cycles F K _ (m+1)).mp (hc (m+1+1)).2
    have hs := (class_surj_cycles F K _ m).mp (hc (m+1)).1
    obtain ⟨M, hM, g, s, hs'⟩ := hi L.1 L.2 (L.2.trans interior_subset) a ha
      ⟨-b, by rw [map_neg]; exact eq_neg_of_add_eq_zero_left hab⟩
    have hKM : K.1 ⊆ M.1 := Set.Subset.trans hM interior_subset
    have hc0 : (F.obj K).d (m+1) (m+1+1) ((F.res M K hKM).f (m+1) s + b) = 0 := by
      rw [map_add, differential_map_int, ← hs', res_res_apply]
      exact hab
    obtain ⟨N, hN, h, w, hw, t, ht⟩ := hs _ hc0
    have hKI : K.1 ⊆ interior (M.1 ∩ N.1) := by
      rw [interior_inter]
      exact subset_inter hM hN
    let P : Nbhd K := ⟨⟨M.1 ∩ N.1, M.2.inter_right N.2.isClosed⟩, hKI⟩
    have hPM : P.1.1 ⊆ M.1 := inter_subset_left
    have hPN : P.1.1 ⊆ N.1 := inter_subset_right
    refine ⟨P, hPM.trans g, (F.res N P.1 hPN).f (m+1) w - (F.res M P.1 hPM).f (m+1) s, -t,
      ?_, ?_⟩
    · rw [map_sub, differential_map_int, differential_map_int, hw, map_zero, zero_sub,
        neg_neg, ← hs', res_res_apply]
    · rw [map_sub, res_res_apply, res_res_apply, ht, map_neg]
      abel
  · intro h i
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, i = m+1+1 := ⟨i-1-1, by omega⟩
    refine ⟨(class_surj_cycles F K _ (m+1)).mpr ?_, (class_inj_cycles F K _ (m+1)).mpr ?_⟩
    · intro z hz
      obtain ⟨L0, hL0c, hL0, _⟩ := exists_compact_between K.2 isOpen_univ (subset_univ K.1)
      let L : Nbhd K := ⟨⟨L0, hL0c⟩, hL0⟩
      obtain ⟨M, g, y1, y2, h1, h2⟩ := h (m+1) L 0 z (map_zero _)
        (by rw [map_zero, zero_add]; exact hz)
      refine ⟨M.1, M.2, M.2.trans interior_subset, y1, ?_, -y2, ?_⟩
      · exact neg_eq_zero.mp (h1.trans (map_zero _))
      · rw [map_neg, ← h2]
        abel
    · rintro L hL hKL w hw ⟨t, ht⟩
      obtain ⟨M, g, y1, y2, h1, _⟩ := h m ⟨L, hL⟩ w (-t) hw
        (by rw [map_neg, ← ht]; exact add_neg_cancel _)
      exact ⟨M.1, M.2, g, -y1, by rw [map_neg]; exact h1.symm⟩

end ImplicitAtlas.Full.HA
end
