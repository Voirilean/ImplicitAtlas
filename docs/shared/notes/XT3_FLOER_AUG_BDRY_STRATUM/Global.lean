import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.Detect

/-!
# A cocycle below the top stratum with vanishing residues is a coboundary

Only the saturated flags carry cochains of relative degree zero; all other flags carry cochains
of negative relative degree.  So a degree one cocycle below the top stratum is a coboundary as
soon as its values on the saturated flags are coboundaries at the points of the open strata, and
this holds when all its residues on the closed codimension one strata vanish.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum Classical

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Full.FA.AugBoundaryStratum

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Impl.Full.XP.HocolimFiltration
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass

theorem primitive_of_eq_add {R : Type} [CommRing R] {C D : HA.ComplexOf R} (Φ : C ⟶ D)
    {i j : ℤ} (s : R) (bv : C.X i) (yv hor ver : C.X j) (hy : yv = hor + ver)
    (hver : ver = s • C.d i j bv) (hhor : Φ.f j hor = 0) :
    ∃ Y : D.X i, D.d i j Y = Φ.f j yv := by
  refine ⟨s • Φ.f i bv, ?_⟩
  have hc : D.d i j (Φ.f i bv) = Φ.f j (C.d i j bv) :=
    ConcreteCategory.congr_hom (Φ.comm i j) bv
  simp only [hy, hver, map_add, map_smul, hhor, zero_add, hc]

variable (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)

/-- At the points of the open stratum of its first vertex, the value of `κ` on a saturated flag
is a coboundary. -/
def PointExact (κ : flagSum (c.below t h) (0 + 1)) : Prop :=
  ∀ (m : ℕ) (τ : BarFlag (Proper c.F.X h) m), (τ 0).1.codim = m + 1 →
    ∀ (hab : (τ 0).1 ≤ (τ (Fin.last m)).1) (hne : ¬ IsTopPair (τ 0).1 (τ (Fin.last m)).1)
      (x : ↥(closedStratum (c.subB.atlas t (τ 0).1).baseStrata ⟨(τ 0).1, le_refl _⟩)),
      (c.subB.atlas t (τ 0).1).baseStrata.level x.val = ⟨(τ 0).1, le_refl _⟩ →
      ∃ Y : (shiftCx ((τ 0).1.codim : ℤ) ((virtualRel (closedA c.data t (le_refl (τ 0).1)) c.R
          (c.data.units t (τ 0).1)).obj (pointK x))).X (0 + (m : ℤ)),
        (shiftCx ((τ 0).1.codim : ℤ) ((virtualRel (closedA c.data t (le_refl (τ 0).1)) c.R
          (c.data.units t (τ 0).1)).obj (pointK x))).d (0 + (m : ℤ)) (0 + 1 + (m : ℤ)) Y =
          (evalAt c t hab hne x).f (0 + 1 + (m : ℤ)) (flagComp (c.below t h) (0 + 1) τ κ)

attribute [local irreducible] ImplicitAtlas.Full.VA.virtualRel
  ImplicitAtlas.Full.FA.AugmentedFlow.extendMap in
set_option maxHeartbeats 2000000 in
/-- The horizontal part of a degree zero cochain vanishes at the points of the open stratum of a
saturated flag. -/
theorem evalAt_flagHor {T : Type} [PartialOrder T] [Fintype T] (e : T ↪o Proper c.F.X h)
    {m : ℕ} (τ : BarFlag T m) (hsat : (e (τ 0)).1.codim = m + 1)
    (hab : (e (τ 0)).1 ≤ (e (τ (Fin.last m))).1)
    (hne : ¬ IsTopPair (e (τ 0)).1 (e (τ (Fin.last m))).1)
    (b : flagSum (restrictDiagram (c.below t h) e) 0)
    (x : ↥(closedStratum (c.subB.atlas t (e (τ 0)).1).baseStrata ⟨(e (τ 0)).1, le_refl _⟩))
    (hx : (c.subB.atlas t (e (τ 0)).1).baseStrata.level x.val = ⟨(e (τ 0)).1, le_refl _⟩) :
    (evalAt c t hab hne x).f (0 + 1 + (m : ℤ))
      (flagComp (restrictDiagram (c.below t h) e) (0 + 1) τ
        (flagHor (restrictDiagram (c.below t h) e) 0 b)) = 0 := by
  letI : ∀ p : ℕ, Fintype (BarFlag T p) := fun p => @Fintype.ofFinite _ (Finite.of_injective
    (fun σ : BarFlag T p => (σ : Fin (p + 1) → T)) DFunLike.coe_injective)
  refine flagComp_flagHor_zero (restrictDiagram (c.below t h) e) 0 τ b
    ((evalAt c t hab hne x).f (0 + 1 + (m : ℤ))).hom fun σ i e4 => ?_
  by_cases h0 : i = 0
  · subst h0
    subst e4
    rw [flagComp_gen_self]
    have hlt : σ 0 < σ (Fin.succ 0) := σ.strictMono (Fin.succ_pos 0)
    have hlt' : (e (σ 0)).1 < (e (σ (Fin.succ 0))).1 := e.lt_iff_lt.2 hlt
    refine apply_XIso_eq_zero (flagFaceMap (restrictDiagram (c.below t h) e) σ 0)
      (evalAt c t hab hne x) ?_ _ _
    exact bdMap_evalAt c t _ hab _ _ (ne_of_lt hlt') hne
      (not_isTopPair_proper c t h _ _ (e (σ 0)).2) x hx
  · exfalso
    have e6 : σ 0 = τ 0 := by
      rw [← e4]
      change σ 0 = σ (i.succAbove 0)
      rw [Fin.succAbove_ne_zero_zero h0]
    have h1 := codim_add_le (h := h) (σ.trans e)
    have h2 := codim_pos_of_proper (e (σ (Fin.last (m + 1))))
    have h3 : (e (σ (Fin.last (m + 1)))).1.codim + (m + 1) ≤ (e (σ 0)).1.codim := h1
    rw [e6] at h3
    omega

attribute [local irreducible] ImplicitAtlas.Full.VA.virtualRel
  ImplicitAtlas.Full.FA.AugmentedFlow.extendMap in
set_option maxHeartbeats 2000000 in
/-- Vanishing residues give point exactness. -/
theorem pointExact_of_residueZero (κ : flagSum (c.below t h) (0 + 1))
    (hres : ∀ s : {a : c.F.X.Strata t // a ≠ c.top t h}, s.1.codim = 1 →
      ResidueZero (c.below t h) s κ) : PointExact c t h κ := by
  intro m τ hsat hab hne x hx
  have hlast : (τ (Fin.last m)).1.codim = 1 := by
    have h1 := codim_add_le τ
    have h2 := codim_pos_of_proper (τ (Fin.last m))
    omega
  obtain ⟨s, hs⟩ : ∃ s : Proper c.F.X h, s = τ (Fin.last m) := ⟨_, rfl⟩
  rw [← hs] at hlast
  obtain ⟨a, b, hres'⟩ := hres s hlast
  have hP : ∀ ⦃y z : Proper c.F.X h⦄, y ≤ z → z ≤ s → y ≤ s := fun _ _ h1 h2 => h1.trans h2
  let τ' : BarFlag {y : Proper c.F.X h // y ≤ s} m :=
    OrderEmbedding.ofStrictMono (fun i => ⟨τ i, (τ.monotone (Fin.le_last i)).trans hs.ge⟩)
      (fun _ _ hij => τ.strictMono hij)
  have hnf : ∀ z, frontierInP (fun y : Proper c.F.X h => y ≤ s) z ≠ ⟨s, le_refl s⟩ := by
    intro z e
    have e1 : z.1 = s := congrArg Subtype.val e
    obtain ⟨-, v, hv, hlt⟩ := z.2
    rw [e1] at hlt
    exact hv (proper_max (h := h) s hlast hlt.le).le
  have hsplit : flagComp (c.below t h) (0 + 1) (τ'.trans (inP (fun y => y ≤ s))) κ =
      flagComp (restrictDiagram (c.below t h) (inP (fun y => y ≤ s))) (0 + 1) τ'
          (flagHor (restrictDiagram (c.below t h) (inP (fun y => y ≤ s))) 0 b) +
        flagComp (restrictDiagram (c.below t h) (inP (fun y => y ≤ s))) (0 + 1) τ'
          (flagVer (restrictDiagram (c.below t h) (inP (fun y => y ≤ s))) 0 b) := by
    have hτ' : τ' (Fin.last m) = ⟨s, le_refl s⟩ := Subtype.ext hs.symm
    rw [← flagComp_resInr (c.below t h) (fun y => y ≤ s) hP, hres', map_add,
      flagComp_inclSum_top (restrictDiagram (c.below t h) (inP (fun y => y ≤ s)))
        (frontierInP (fun y => y ≤ s)) ⟨s, le_refl s⟩ hnf _ a τ' hτ']
    exact (zero_add _).trans (by rw [flagD_apply, map_add])
  have hhor := evalAt_flagHor c t h (inP (fun y => y ≤ s)) τ' hsat hab hne b x hx
  exact primitive_of_eq_add (C := flagValue (c.below t h) τ) (evalAt c t hab hne x)
    ((-1 : c.R) ^ m)
    (flagComp (restrictDiagram (c.below t h) (inP (fun y => y ≤ s))) 0 τ' b)
    (flagComp (c.below t h) (0 + 1) τ κ)
    (flagComp (restrictDiagram (c.below t h) (inP (fun y => y ≤ s))) (0 + 1) τ'
      (flagHor (restrictDiagram (c.below t h) (inP (fun y => y ≤ s))) 0 b))
    (flagComp (restrictDiagram (c.below t h) (inP (fun y => y ≤ s))) (0 + 1) τ'
      (flagVer (restrictDiagram (c.below t h) (inP (fun y => y ≤ s))) 0 b))
    hsplit (flagComp_flagVer (restrictDiagram (c.below t h) (inP (fun y => y ≤ s))) 0 τ' b) hhor

attribute [local irreducible] ImplicitAtlas.Full.VA.virtualRel
  ImplicitAtlas.Full.FA.AugmentedFlow.extendMap in
set_option maxHeartbeats 2000000 in
/-- A point exact cocycle below the top stratum is a coboundary. -/
theorem exists_flagD_of_pointExact (κ : flagSum (c.below t h) (0 + 1))
    (hκ : flagD (c.below t h) (0 + 1) κ = 0) (hpt : PointExact c t h κ) :
    ∃ w : flagSum (c.below t h) 0, κ = flagD (c.below t h) 0 w := by
  letI : ∀ p : ℕ, Fintype (BarFlag (Proper c.F.X h) p) := fun p =>
    @Fintype.ofFinite _ (Finite.of_injective
      (fun σ : BarFlag (Proper c.F.X h) p => (σ : Fin (p + 1) → Proper c.F.X h))
      DFunLike.coe_injective)
  have step : ∀ (m : ℕ) (b : flagSum (c.below t h) 0),
      (∀ k, m < k → ∀ τ : BarFlag (Proper c.F.X h) k,
        flagComp (c.below t h) (0 + 1) τ (κ - flagD (c.below t h) 0 b) = 0) →
      ∃ b' : flagSum (c.below t h) 0, ∀ k, m ≤ k → ∀ τ : BarFlag (Proper c.F.X h) k,
        flagComp (c.below t h) (0 + 1) τ (κ - flagD (c.below t h) 0 b') = 0 := by
    intro m b hb
    have hw : ∀ τ : BarFlag (Proper c.F.X h) m,
        ∃ w : (flagValue (c.below t h) τ).X (0 + (m : ℤ)),
          (flagValue (c.below t h) τ).d (0 + (m : ℤ)) (0 + 1 + (m : ℤ)) w =
            flagComp (c.below t h) (0 + 1) τ (κ - flagD (c.below t h) 0 b) := by
      intro τ
      have hcl : flagComp (c.below t h) (0 + 1 + 1) τ
          (flagVer (c.below t h) (0 + 1) (κ - flagD (c.below t h) 0 b)) = 0 := by
        have h1 : flagComp (c.below t h) (0 + 1 + 1) τ
            (flagD (c.below t h) (0 + 1) (κ - flagD (c.below t h) 0 b)) = 0 := by
          rw [map_sub, hκ, flagD_sq, sub_zero, map_zero]
        have h2 : flagComp (c.below t h) (0 + 1 + 1) τ
            (flagHor (c.below t h) (0 + 1) (κ - flagD (c.below t h) 0 b)) = 0 := by
          refine flagComp_flagHor_zero (c.below t h) (0 + 1) τ _ LinearMap.id fun σ i _ => ?_
          rw [hb (m + 1) (by omega) σ]
          simp only [map_zero, flagGen]
        rw [flagD_apply, map_add, h2] at h1
        exact (zero_add _).symm.trans h1
      have hv : (flagValue (c.below t h) τ).d (0 + 1 + (m : ℤ)) (0 + 1 + 1 + (m : ℤ))
          (flagComp (c.below t h) (0 + 1) τ (κ - flagD (c.below t h) 0 b)) = 0 := by
        rw [flagComp_flagVer] at hcl
        exact (IsUnit.smul_eq_zero (isUnit_one.neg.pow m)).1 hcl
      have hab : (τ 0).1 ≤ (τ (Fin.last m)).1 := τ.monotone (Fin.zero_le _)
      have hne : ¬ IsTopPair (τ 0).1 (τ (Fin.last m)).1 :=
        not_isTopPair_proper c t h _ _ (τ 0).2
      have hcod : m + 1 ≤ (τ 0).1.codim := by
        have h1 := codim_add_le τ
        have h2 := codim_pos_of_proper (τ (Fin.last m))
        omega
      rcases hcod.lt_or_eq with hlt | heq
      · exact bdTerm_exact_neg c t hab hne (0 + (m : ℤ)) (0 + 1 + (m : ℤ)) (0 + 1 + 1 + (m : ℤ))
          (by omega) (by omega) (by omega) _ hv
      · refine bdTerm_exact_sat c t hab hne (0 + (m : ℤ)) (0 + 1 + (m : ℤ)) (0 + 1 + 1 + (m : ℤ))
          (by omega) (by omega) (by omega) _ hv fun x hx => ?_
        obtain ⟨Y, hY⟩ := hpt m τ heq.symm hab hne x hx
        have hhor := evalAt_flagHor c t h (RelEmbedding.refl _) τ heq.symm hab hne b x hx
        exact primitive_of_hor (C := flagValue (c.below t h) τ) (evalAt c t hab hne x)
          ((-1 : c.R) ^ m) (flagComp (c.below t h) 0 τ b)
          (flagComp (c.below t h) (0 + 1) τ (κ - flagD (c.below t h) 0 b))
          (flagComp (c.below t h) (0 + 1) τ κ)
          (flagComp (c.below t h) (0 + 1) τ (flagHor (c.below t h) 0 b))
          (flagComp (c.below t h) (0 + 1) τ (flagVer (c.below t h) 0 b)) Y
          (by rw [map_sub, flagD_apply, map_add]) (flagComp_flagVer (c.below t h) 0 τ b) hY hhor
    choose w hw using hw
    refine ⟨b + ∑ τ : BarFlag (Proper c.F.X h) m,
      flagGen (c.below t h) 0 τ (((-1 : c.R) ^ m) • w τ), fun k hk τ' => ?_⟩
    have e3 : ∀ B : flagSum (c.below t h) 0,
        κ - flagD (c.below t h) 0 (b + B) =
          (κ - flagD (c.below t h) 0 b) - flagD (c.below t h) 0 B :=
      fun B => by rw [map_add, sub_add_eq_sub_sub]
    rw [e3, map_sub, sub_eq_zero, map_sum, map_sum]
    rcases hk.lt_or_eq with hlt | heq
    · rw [hb k hlt τ']
      symm
      exact Finset.sum_eq_zero fun τ _ => flagComp_flagD_gen_lt (c.below t h) 0 hlt τ' τ _
    · subst heq
      rw [Finset.sum_eq_single τ']
      · rw [flagComp_flagD_gen_self, map_smul, smul_smul, ← mul_pow, neg_one_mul, neg_neg,
          one_pow, one_smul]
        exact (hw τ').symm
      · intro τ _ hτne
        exact flagComp_flagD_gen_ne (c.below t h) 0 τ' τ hτne _
      · exact fun hm => absurd (Finset.mem_univ _) hm
  have fin : ∀ n m : ℕ, m + n = Fintype.card (Proper c.F.X h) →
      ∃ b : flagSum (c.below t h) 0, ∀ k, m ≤ k → ∀ τ : BarFlag (Proper c.F.X h) k,
        flagComp (c.below t h) (0 + 1) τ (κ - flagD (c.below t h) 0 b) = 0 := by
    intro n
    induction n with
    | zero =>
      intro m hm
      refine ⟨0, fun k hk τ => ?_⟩
      have h1 := Fintype.card_le_of_injective τ τ.injective
      rw [Fintype.card_fin] at h1
      omega
    | succ n ih =>
      intro m hm
      obtain ⟨b, hb⟩ := ih (m + 1) (by omega)
      exact step m b fun k hk => hb k hk
  obtain ⟨b, hb⟩ := fin _ 0 (zero_add _)
  refine ⟨b, ?_⟩
  have h0 : κ - flagD (c.below t h) 0 b = 0 :=
    flagSum_ext (c.below t h) fun k τ => by rw [hb k (Nat.zero_le _) τ, map_zero]
  exact sub_eq_zero.1 h0

/-- The second half of statement C: a cocycle below the top stratum whose residues on all closed
codimension one strata vanish is a coboundary. -/
theorem exists_flagD_of_residueZero (κ : flagSum (c.below t h) (0 + 1))
    (hκ : flagD (c.below t h) (0 + 1) κ = 0)
    (hres : ∀ s : {a : c.F.X.Strata t // a ≠ c.top t h}, s.1.codim = 1 →
      ResidueZero (c.below t h) s κ) :
    ∃ w : flagSum (c.below t h) 0, κ = flagD (c.below t h) 0 w :=
  exists_flagD_of_pointExact c t h κ hκ (pointExact_of_residueZero c t h κ hres)

end ImplicitAtlas.Full.FA.AugBoundaryStratum

end
