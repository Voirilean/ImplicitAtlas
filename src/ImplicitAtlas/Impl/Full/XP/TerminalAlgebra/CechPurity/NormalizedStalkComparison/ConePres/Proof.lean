import ImplicitAtlas.Specs.Full.HA.CompactCechComparison
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.MVTotal.Continuity

/-!
# Mapping cones preserve the descent conditions

Pardon, arXiv:1309.2370, A.0.2 (the mapping cone) and A.2.5, A.2.10–11: the objectwise cone of a
map of `K`-presheaves of complexes satisfies the empty-set condition, compact continuity and
bounded-below vanishing when the two ends do, and has acyclic stalks when the map is a stalkwise
quasi-isomorphism.  All four are chain-level diagram chases.
-/

noncomputable section
open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Full.XP.ConePres

variable {R : Type} [CommRing R]

private theorem acyclicAt_succ (C : ComplexOf R) (m : ℤ) : AcyclicAt C (m+1) ↔
    ∀ z : C.X (m+1), C.d (m+1) (m+1+1) z = 0 → ∃ y : C.X m, C.d m (m+1) y = z := by
  unfold AcyclicAt
  have h : ∀ k, k = m →
      ((∀ z : C.X (m+1), C.d (m+1) (m+1+1) z = 0 → ∃ y : C.X k, C.d k (m+1) y = z) ↔
      (∀ z : C.X (m+1), C.d (m+1) (m+1+1) z = 0 → ∃ y : C.X m, C.d m (m+1) y = z)) := by
    rintro k rfl
    rfl
  exact h _ (by omega)

/-- The cone is acyclic in a degree where its two ends are. -/
private theorem cone_acyclicAt {A B : ComplexOf R} (u : A ⟶ B) (m : ℤ)
    (hA : AcyclicAt A (m+1+1)) (hB : AcyclicAt B (m+1)) : AcyclicAt (cone u) (m+1) := by
  rw [acyclicAt_succ]
  intro z hz
  obtain ⟨a, b⟩ := z
  have e := (cone_d_pair u (m+1) a b).symm.trans hz
  have ha : A.d (m+1+1) (m+1+1+1) a = 0 := neg_eq_zero.mp (congrArg Prod.fst e)
  have hab : u.f (m+1+1) a + B.d (m+1) (m+1+1) b = 0 := congrArg Prod.snd e
  obtain ⟨p, hp⟩ := (acyclicAt_succ A (m+1)).1 hA a ha
  have hc : B.d (m+1) (m+1+1) (b + u.f (m+1) p) = 0 := by
    rw [map_add, differential_map_int, hp]
    exact (add_comm _ _).trans hab
  obtain ⟨q, hq⟩ := (acyclicAt_succ B m).1 hB _ hc
  refine ⟨((-p, q) : A.X (m+1) × B.X m), ?_⟩
  refine (cone_d_pair u m (-p) q).trans (Prod.ext ?_ ?_)
  · show -(A.d (m+1) (m+1+1) (-p)) = a
    rw [map_neg, neg_neg, hp]
  · show u.f (m+1) (-p) + B.d m (m+1) q = b
    rw [map_neg, hq]
    abel

/-- The cone of a quasi-isomorphism is acyclic. -/
private theorem cone_acyclicAt_of_quasiIso {A B : ComplexOf R} (u : A ⟶ B) (hu : isQuasiIso u)
    (m : ℤ) : AcyclicAt (cone u) (m+1) := by
  obtain ⟨hinj, hsur⟩ := (quasi_iff_cycle_criteria u).1 hu
  rw [acyclicAt_succ]
  intro z hz
  obtain ⟨a, b⟩ := z
  have e := (cone_d_pair u (m+1) a b).symm.trans hz
  have ha : A.d (m+1+1) (m+1+1+1) a = 0 := neg_eq_zero.mp (congrArg Prod.fst e)
  have hab : u.f (m+1+1) a + B.d (m+1) (m+1+1) b = 0 := congrArg Prod.snd e
  have h1 := hinj (m+1+1) a ha
  rw [show m+1+1-1 = m+1 by omega] at h1
  obtain ⟨p, hp⟩ := h1 ⟨-b, by
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left hab).symm⟩
  have hc : B.d (m+1) (m+1+1) (b + u.f (m+1) p) = 0 := by
    rw [map_add, differential_map_int, hp]
    exact (add_comm _ _).trans hab
  have h2 := hsur (m+1) _ hc
  rw [show m+1-1 = m by omega] at h2
  obtain ⟨a', ha', q, hq⟩ := h2
  refine ⟨((a' - p, q) : A.X (m+1) × B.X m), ?_⟩
  refine (cone_d_pair u m (a' - p) q).trans (Prod.ext ?_ ?_)
  · show -(A.d (m+1) (m+1+1) (a' - p)) = a
    rw [map_sub, ha', hp, zero_sub, neg_neg]
  · show u.f (m+1) (a' - p) + B.d m (m+1) q = b
    rw [map_sub, sub_add_eq_add_sub, hq, add_sub_cancel_right]

variable {X : Type} [TopologicalSpace X] {F G : KComplex R X}

private theorem subsingleton_of_acyclicAt (C : ComplexOf R) (q : ℤ) (h : AcyclicAt C q) :
    Subsingleton ↥(C.homology q) := by
  have hz := (acyclicAt_iff_zero C q).1 h
  have h0 : 𝟙 (C.homology q) = 0 := hz.eq_of_src _ _
  exact ⟨fun x y => (congrArg (fun f : C.homology q ⟶ C.homology q => f x) h0).trans
    (congrArg (fun f : C.homology q ⟶ C.homology q => f y) h0).symm⟩

private theorem acyclicAt_of_subsingleton (C : ComplexOf R) (q : ℤ)
    (h : Subsingleton ↥(C.homology q)) : AcyclicAt C q := by
  refine (acyclicAt_iff_zero C q).2 ((Limits.IsZero.iff_id_eq_zero _).2 ?_)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subsingleton.elim _ _

theorem emptyDescent_kCone (u : KArrow F G) (hF : emptyDescent F) (hG : emptyDescent G) :
    emptyDescent (kCone u) := by
  intro q
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, q = m+1 := ⟨q-1, by omega⟩
  exact cone_acyclicAt _ m (hF _) (hG _)

theorem lowerVanishing_kCone (u : KArrow F G) (hF : CompactCech.lowerVanishing F)
    (hG : CompactCech.lowerVanishing G) : CompactCech.lowerVanishing (kCone u) := by
  obtain ⟨N1, h1⟩ := hF
  obtain ⟨N2, h2⟩ := hG
  refine ⟨min (N1 - 1) N2, fun K i hi => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, i = m+1 := ⟨i-1, by omega⟩
  refine subsingleton_of_acyclicAt _ _ (cone_acyclicAt (u.app K) m ?_ ?_)
  · exact acyclicAt_of_subsingleton _ _ (h1 K _ (by omega))
  · exact acyclicAt_of_subsingleton _ _ (h2 K _ (by omega))

theorem acyclicStalks_kCone (u : KArrow F G) (hu : stalkQuasiIso u) :
    CompactCech.acyclicStalks (kCone u) := by
  intro x q
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, q = m+1 := ⟨q-1, by omega⟩
  exact subsingleton_of_acyclicAt _ _
    (cone_acyclicAt_of_quasiIso (u.app ⟨{x}, isCompact_singleton⟩) (fun q => hu x q) m)

theorem compactContinuity_kCone [T2Space X] [LocallyCompactSpace X] (u : KArrow F G)
    (hF : compactContinuity F) (hG : compactContinuity G) : compactContinuity (kCone u) := by
  rw [compactContinuity_iff] at hF hG ⊢
  intro K
  have hF' := (contSys_acyclic_iff F K).1 (hF K)
  have hG' := (contSys_acyclic_iff G K).1 (hG K)
  rw [contSys_acyclic_iff]
  intro m L a b ha hab
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  have hKL : K.1 ⊆ L.1.1 := L.2.trans interior_subset
  -- the cocycle equations
  have e1 := (cone_d_pair (u.app L.1) (m+1+1) a1 a2).symm.trans ha
  have da1 : (F.obj L.1).d (m+1+1+1) (m+1+1+1+1) a1 = 0 :=
    neg_eq_zero.mp (congrArg Prod.fst e1)
  have da2 : (u.app L.1).f (m+1+1+1) a1 + (G.obj L.1).d (m+1+1) (m+1+1+1) a2 = 0 :=
    congrArg Prod.snd e1
  have e2 := (cone_d_pair (u.app K) (m+1) b1 b2).symm
  have hab1 : (F.res L.1 K hKL).f (m+1+1+1) a1 + -((F.obj K).d (m+1+1) (m+1+1+1) b1) = 0 :=
    (congrArg (HAdd.hAdd ((F.res L.1 K hKL).f (m+1+1+1) a1))
        (congrArg Prod.fst e2.symm).symm).trans (congrArg Prod.fst hab)
  have hab2 : (G.res L.1 K hKL).f (m+1+1) a2 +
      ((u.app K).f (m+1+1) b1 + (G.obj K).d (m+1) (m+1+1) b2) = 0 :=
    (congrArg (HAdd.hAdd ((G.res L.1 K hKL).f (m+1+1) a2))
        (congrArg Prod.snd e2.symm).symm).trans (congrArg Prod.snd hab)
  -- the first component
  obtain ⟨M, g, p0, s, hp0, hs⟩ := hF' (m+1) L a1 (-b1) da1 (by rw [map_neg]; exact hab1)
  have hKM : K.1 ⊆ M.1.1 := M.2.trans interior_subset
  set p := -p0 with hp
  have dp : (F.obj M.1).d (m+1+1) (m+1+1+1) p = (F.res L.1 M.1 g).f (m+1+1+1) a1 := by
    rw [hp, map_neg]
    exact hp0
  have rp : (F.res M.1 K hKM).f (m+1+1) p = b1 + (F.obj K).d (m+1) (m+1+1) s := by
    rw [hp, map_neg]
    have h : (F.res M.1 K hKM).f (m+1+1) p0 =
        -b1 - (F.obj K).d (m+1) (m+1+1) s := eq_sub_of_add_eq hs
    rw [h]
    abel
  -- the second component
  set a' := (G.res L.1 M.1 g).f (m+1+1) a2 + (u.app M.1).f (m+1+1) p with ha'
  have da' : (G.obj M.1).d (m+1+1) (m+1+1+1) a' = 0 := by
    rw [ha', map_add, differential_map_int, differential_map_int, dp,
      ← arrow_res_apply u L.1 M.1 g, ← map_add]
    refine Eq.trans (congrArg ((G.res L.1 M.1 g).f (m+1+1+1)) ((add_comm _ _).trans da2))
      (map_zero _)
  set b' := b2 - (u.app K).f (m+1) s with hb'
  have hab' : (G.res M.1 K hKM).f (m+1+1) a' + (G.obj K).d (m+1) (m+1+1) b' = 0 := by
    have h : (G.res M.1 K hKM).f (m+1+1) a' = (G.res L.1 K hKL).f (m+1+1) a2 +
        ((u.app K).f (m+1+1) b1 + (u.app K).f (m+1+1) ((F.obj K).d (m+1) (m+1+1) s)) := by
      rw [ha', map_add, res_res_apply, arrow_res_apply u M.1 K hKM, rp, map_add]
    rw [h, hb', map_sub, differential_map_int, ← hab2]
    abel
  obtain ⟨M', g', q, t, hq, ht⟩ := hG' m M a' b' da' hab'
  have hKM' : K.1 ⊆ M'.1.1 := M'.2.trans interior_subset
  set p' := (F.res M.1 M'.1 g').f (m+1+1) p with hp'
  refine ⟨M', g'.trans g, ((p', q) : (F.obj M'.1).X (m+1+1) × (G.obj M'.1).X (m+1)),
    ((s, t) : (F.obj K).X (m+1) × (G.obj K).X m), ?_, ?_⟩
  · have dp' : (F.obj M'.1).d (m+1+1) (m+1+1+1) p' =
        (F.res L.1 M'.1 (g'.trans g)).f (m+1+1+1) a1 := by
      rw [hp', differential_map_int, dp, res_res_apply]
    have dq : -((u.app M'.1).f (m+1+1) p' + (G.obj M'.1).d (m+1) (m+1+1) q) =
        (G.res L.1 M'.1 (g'.trans g)).f (m+1+1) a2 := by
      have h : (G.obj M'.1).d (m+1) (m+1+1) q = -((G.res M.1 M'.1 g').f (m+1+1) a') := by
        rw [← hq, neg_neg]
      rw [h, ha', map_add, res_res_apply, arrow_res_apply u M.1 M'.1 g', ← hp']
      abel
    refine (congrArg Neg.neg (cone_d_pair (u.app M'.1) (m+1) p' q)).trans (Prod.ext ?_ dq)
    show -(-((F.obj M'.1).d (m+1+1) (m+1+1+1) p')) = _
    rw [neg_neg, dp']
    rfl
  · have rp' : (F.res M'.1 K hKM').f (m+1+1) p' = (F.res M.1 K hKM).f (m+1+1) p := by
      rw [hp', res_res_apply]
    refine (congrArg (HAdd.hAdd (α := (F.obj K).X (m+1+1) × (G.obj K).X (m+1))
      (β := (F.obj K).X (m+1+1) × (G.obj K).X (m+1))
      ((F.res M'.1 K hKM').f (m+1+1) p', (G.res M'.1 K hKM').f (m+1) q))
      (cone_d_pair (u.app K) m s t)).trans (Prod.ext ?_ ?_)
    · show (F.res M'.1 K hKM').f (m+1+1) p' + -((F.obj K).d (m+1) (m+1+1) s) = b1
      rw [rp', rp]
      abel
    · show (G.res M'.1 K hKM').f (m+1) q +
        ((u.app K).f (m+1) s + (G.obj K).d m (m+1) t) = b2
      rw [add_left_comm, ht, hb', add_sub_cancel]

end ImplicitAtlas.Full.XP.ConePres

namespace ImplicitAtlas.Full.XP

/-- Mapping cones preserve the empty-set condition, compact continuity and lower vanishing, and
the cone of a stalkwise quasi-isomorphism has acyclic stalks. -/
theorem cech_norm_cone_preserved :
    ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (F G : KComplex R X) (u : KArrow F G),
      (emptyDescent F → emptyDescent G → emptyDescent (kCone u)) ∧
      (compactContinuity F → compactContinuity G → compactContinuity (kCone u)) ∧
      (CompactCech.lowerVanishing F → CompactCech.lowerVanishing G →
        CompactCech.lowerVanishing (kCone u)) ∧
      (stalkQuasiIso u → CompactCech.acyclicStalks (kCone u)) :=
  fun _ _ _ _ _ _ _ _ u =>
    ⟨ConePres.emptyDescent_kCone u, ConePres.compactContinuity_kCone u,
      ConePres.lowerVanishing_kCone u, ConePres.acyclicStalks_kCone u⟩

end ImplicitAtlas.Full.XP

end
