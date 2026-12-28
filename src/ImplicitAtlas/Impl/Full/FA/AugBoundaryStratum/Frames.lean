import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.Boolean
import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.Detect
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Anticommute

/-!
# Incidence signs and orientation frames of the strata below the top one

The strata below the top stratum, ordered by inclusion, form a Boolean lattice locally.  We record
the incidence signs, assemble the cellular data of the proper strata, and choose trivializations of
the orientation lines of the corner atlas of the top stratum in which the coboundary maps are given
by these signs.
-/

noncomputable section

open CategoryTheory
open scoped Classical

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Full.FA.AugBoundaryStratum

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass

attribute [local instance] featureOrder

section Signs

universe v u

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] {W : FModule C P}

/-- The incidence sign of the strata `a ≤ b` of codimension difference one. -/
def sgn (a b : W.Strata t) : ℤˣ := (-1) ^ below (feats a.1) (feats b.1)

theorem feats_top (h : W.Supp t) : feats (FModule.Strata.top W t h).1 = ∅ := by
  rw [← Finset.card_eq_zero, strata_card_feats W]
  exact (FModule.Strata.codim_eq_zero_iff W t h _).2 rfl

theorem below_empty (F : Finset (Feature t)) : below F ∅ = 0 := by
  rw [below, Finset.card_eq_zero, Finset.eq_empty_iff_forall_not_mem]
  intro x hx
  simp only [Finset.mem_filter] at hx
  exact lt_irrefl x (hx.2 x (by rw [Finset.sdiff_empty]; exact hx.1))

theorem sgn_top (h : W.Supp t) (a : W.Strata t) : sgn a (FModule.Strata.top W t h) = 1 := by
  rw [sgn, feats_top, below_empty, pow_zero]

theorem sgn_sq (a b : W.Strata t) : sgn a b * sgn a b = 1 := Int.units_mul_self _

/-- A stratum of codimension one larger lies below some stratum. -/
theorem exists_cover (a : W.Strata t) (n : ℕ) (ha : a.codim = n + 1) :
    ∃ b : W.Strata t, a ≤ b ∧ b.codim = n := by
  have hne : (feats a.1).Nonempty := by
    rw [← Finset.card_pos, strata_card_feats W, ha]
    omega
  obtain ⟨x, hx⟩ := hne
  obtain ⟨b, hab, hb⟩ := strata_exists_feats W a _ (Finset.erase_subset x (feats a.1))
  refine ⟨b, hab, ?_⟩
  rw [← strata_card_feats W b, hb, Finset.card_erase_of_mem hx, strata_card_feats W a, ha]
  omega

/-- Exactly two strata lie strictly between two strata of codimension difference two, and their
signs cancel. -/
theorem two_between {a b : W.Strata t} (hab : a ≤ b) (hc : a.codim = b.codim + 2) :
    ∃ m₁ m₂ : W.Strata t, m₁ ≠ m₂ ∧
      (∀ m, (a ≤ m ∧ m ≤ b ∧ m.codim = b.codim + 1) ↔ (m = m₁ ∨ m = m₂)) ∧
      ((sgn a m₁ * sgn m₁ b : ℤˣ) : ℤ) + ((sgn a m₂ * sgn m₂ b : ℤˣ) : ℤ) = 0 := by
  have hsub : feats b.1 ⊆ feats a.1 := (strata_le_iff W a b).1 hab
  have hD : (feats a.1 \ feats b.1).card = 2 := by
    rw [Finset.card_sdiff hsub, strata_card_feats W a, strata_card_feats W b, hc]
    omega
  obtain ⟨f, g, hfg, hD'⟩ : ∃ f g, f < g ∧ feats a.1 \ feats b.1 = {f, g} := by
    obtain ⟨x, y, hxy, e⟩ := Finset.card_eq_two.1 hD
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · exact ⟨x, y, hlt, e⟩
    · exact ⟨y, x, hlt, e.trans (Finset.pair_comm x y)⟩
  have hfD : f ∈ feats a.1 \ feats b.1 := by
    rw [hD']
    exact Finset.mem_insert_self _ _
  have hgD : g ∈ feats a.1 \ feats b.1 := by
    rw [hD']
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨hf, hfb⟩ := Finset.mem_sdiff.1 hfD
  obtain ⟨hg, hgb⟩ := Finset.mem_sdiff.1 hgD
  have hG : feats b.1 = ((feats a.1).erase f).erase g := by
    ext x
    rw [Finset.mem_erase, Finset.mem_erase]
    constructor
    · intro hx
      exact ⟨fun e => hgb (e ▸ hx), fun e => hfb (e ▸ hx), hsub hx⟩
    · rintro ⟨h1, h2, h3⟩
      by_contra hx
      have : x ∈ feats a.1 \ feats b.1 := Finset.mem_sdiff.2 ⟨h3, hx⟩
      rw [hD', Finset.mem_insert, Finset.mem_singleton] at this
      exact this.elim h2 h1
  obtain ⟨m₁, ha₁, h₁⟩ := strata_exists_feats W a _ (Finset.erase_subset f (feats a.1))
  obtain ⟨m₂, ha₂, h₂⟩ := strata_exists_feats W a _ (Finset.erase_subset g (feats a.1))
  have hcard : ∀ (x : Feature t), x ∈ feats a.1 → ∀ m : W.Strata t,
      feats m.1 = (feats a.1).erase x → m.codim = b.codim + 1 := by
    intro x hx m hm
    rw [← strata_card_feats W m, hm, Finset.card_erase_of_mem hx, strata_card_feats W a, hc]
    omega
  have hle : ∀ (x : Feature t), x ∉ feats b.1 → ∀ m : W.Strata t,
      feats m.1 = (feats a.1).erase x → m ≤ b := by
    intro x hx m hm
    rw [strata_le_iff, hm]
    exact fun y hy => Finset.mem_erase.2 ⟨fun e => hx (e ▸ hy), hsub hy⟩
  refine ⟨m₁, m₂, ?_, fun m => ⟨?_, ?_⟩, ?_⟩
  · intro e
    rw [e, h₂] at h₁
    have : f ∈ (feats a.1).erase g := Finset.mem_erase.2 ⟨hfg.ne, hf⟩
    rw [h₁] at this
    exact Finset.not_mem_erase f _ this
  · rintro ⟨ham, hmb, hm⟩
    have h1 : feats m.1 ⊆ feats a.1 := (strata_le_iff W a m).1 ham
    have h2 : feats b.1 ⊆ feats m.1 := (strata_le_iff W m b).1 hmb
    have h3 : (feats a.1 \ feats m.1).card = 1 := by
      rw [Finset.card_sdiff h1, strata_card_feats W a, strata_card_feats W m, hc, hm]
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h3
    have hxm : feats m.1 = (feats a.1).erase x := by
      rw [Finset.erase_eq, ← hx, Finset.sdiff_sdiff_eq_self h1]
    have hxD : x ∈ feats a.1 \ feats b.1 := by
      have : x ∈ feats a.1 \ feats m.1 := by
        rw [hx]
        exact Finset.mem_singleton_self _
      obtain ⟨u1, u2⟩ := Finset.mem_sdiff.1 this
      exact Finset.mem_sdiff.2 ⟨u1, fun u => u2 (h2 u)⟩
    rw [hD', Finset.mem_insert, Finset.mem_singleton] at hxD
    rcases hxD with rfl | rfl
    · exact Or.inl (strata_feats_injective W (hxm.trans h₁.symm))
    · exact Or.inr (strata_feats_injective W (hxm.trans h₂.symm))
  · rintro (rfl | rfl)
    · exact ⟨ha₁, hle f hfb _ h₁, hcard f hf _ h₁⟩
    · exact ⟨ha₂, hle g hgb _ h₂, hcard g hg _ h₂⟩
  · have := eps_cancel hf hg hfg hG
    unfold sgn
    rw [h₁, h₂]
    push_cast
    push_cast at this
    exact this

end Signs

section Cellular

universe v u

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] (W : FModule C P) (h : W.Supp t)
  [Fintype (W.Strata t)]

omit [Fintype (W.Strata t)] in
theorem codim_of_rank (a : Proper W h) : a.1.codim = rank a + 1 := by
  have := codim_pos_of_proper a
  rw [rank]
  omega

theorem sum_between {a : W.Strata t} {b : W.Strata t} (hab : a ≤ b) (hc : a.codim = b.codim + 2)
    (P' : Proper W h → Prop) [DecidablePred P']
    (hP : ∀ m : Proper W h, P' m ↔ a ≤ m.1 ∧ m.1 ≤ b ∧ m.1.codim = b.codim + 1) :
    (∑ m : Proper W h, if P' m then ((sgn a m.1 * sgn m.1 b : ℤˣ) : ℤ) else 0) = 0 := by
  obtain ⟨m₁, m₂, hne, hm, hs⟩ := two_between hab hc
  have hproper : ∀ m : W.Strata t, m = m₁ ∨ m = m₂ → m ≠ FModule.Strata.top W t h := by
    intro m e hm'
    have := ((hm m).2 e).2.2
    rw [(FModule.Strata.codim_eq_zero_iff W t h m).2 hm'] at this
    omega
  let n₁ : Proper W h := ⟨m₁, hproper m₁ (Or.inl rfl)⟩
  let n₂ : Proper W h := ⟨m₂, hproper m₂ (Or.inr rfl)⟩
  have h₁ : P' n₁ := (hP n₁).2 ((hm m₁).2 (Or.inl rfl))
  have h₂ : P' n₂ := (hP n₂).2 ((hm m₂).2 (Or.inr rfl))
  rw [Finset.sum_eq_add n₁ n₂ (fun e => hne (congrArg Subtype.val e)) ?_
    (fun u => absurd (Finset.mem_univ _) u) (fun u => absurd (Finset.mem_univ _) u),
    if_pos h₁, if_pos h₂]
  · exact hs
  · rintro m - ⟨u1, u2⟩
    refine if_neg fun hm' => ?_
    rcases (hm m.1).1 ((hP m).1 hm') with e | e
    · exact u1 (Subtype.ext e)
    · exact u2 (Subtype.ext e)

/-- The cellular data of the strata below the top one. -/
def cellB : BoolStrata (Proper W h) where
  rank := rank
  boolean := boolean
  ε a b := sgn a.1 b.1
  εTop _ := 1
  diamond a b hab hr := by
    have hc : a.1.codim = b.1.codim + 2 := by
      rw [codim_of_rank W h a, codim_of_rank W h b, hr]
    refine sum_between W h (a := a.1) (b := b.1) hab.le hc (fun m => a < m ∧ m < b) fun m => ?_
    constructor
    · rintro ⟨u1, u2⟩
      have c1 := FModule.Strata.codim_strictAnti (show a.1 < m.1 from u1)
      have c2 := FModule.Strata.codim_strictAnti (show m.1 < b.1 from u2)
      exact ⟨u1.le, u2.le, by omega⟩
    · rintro ⟨u1, u2, u3⟩
      refine ⟨lt_of_le_of_ne u1 fun e => ?_, lt_of_le_of_ne u2 fun e => ?_⟩
      · rw [e] at hc
        omega
      · rw [e] at u3
        omega
  diamondTop a hr := by
    have htop : (FModule.Strata.top W t h).codim = 0 :=
      (FModule.Strata.codim_eq_zero_iff W t h _).2 rfl
    have hc : a.1.codim = (FModule.Strata.top W t h).codim + 2 := by
      rw [codim_of_rank W h a, htop, hr]
    have key := sum_between W h (a := a.1) (FModule.Strata.le_top W t h a.1) hc (fun m => a < m)
      fun m => by
        have hm := codim_pos_of_proper m
        constructor
        · intro u
          have c1 := FModule.Strata.codim_strictAnti (show a.1 < m.1 from u)
          exact ⟨u.le, FModule.Strata.le_top W t h m.1, by omega⟩
        · rintro ⟨u1, -, u3⟩
          refine lt_of_le_of_ne u1 fun e => ?_
          rw [e] at hc
          omega
    simpa only [sgn_top] using key

end Cellular

section Frames

variable (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)

/-- The corner atlas of the top stratum. -/
abbrev topAtlas := c.subB.atlas t (c.top t h)

/-- A stratum as a stratum of the corner atlas of the top stratum. -/
abbrev cs (a : c.F.X.Strata t) : {u : c.F.X.Strata t // u ≤ c.top t h} :=
  ⟨a, FModule.Strata.le_top _ _ _ a⟩

theorem cs_dim {a b : c.F.X.Strata t} (hab : a ≤ b) :
    (topAtlas c t h).baseStrata.dim (cs c t h b) =
      (topAtlas c t h).baseStrata.dim (cs c t h a) + ((a.codim : ℤ) - b.codim) :=
  codim_dim (A := c.subB) t hab (FModule.Strata.le_top _ _ _ b)

theorem cs_dim_cover {a b : c.F.X.Strata t} (hab : a ≤ b) (hc : b.codim + 1 = a.codim) :
    (topAtlas c t h).baseStrata.dim (cs c t h b) =
      (topAtlas c t h).baseStrata.dim (cs c t h a) + 1 := by
  rw [cs_dim c t h hab]
  omega

/-- The coboundary map of a codimension one incidence. -/
def cob {a b : c.F.X.Strata t} (hab : a ≤ b) (hc : b.codim + 1 = a.codim) :
    ((topAtlas c t h).orientData.line (cs c t h a)).carrier ≃ₗ[ℤ]
      ((topAtlas c t h).orientData.line (cs c t h b)).carrier :=
  (topAtlas c t h).orientData.coboundary (s := cs c t h a) (t := cs c t h b) hab
    (cs_dim_cover c t h hab hc)

variable (lam : ((topAtlas c t h).orientData.line (cs c t h (c.top t h))).carrier ≃ₗ[ℤ] ℤ)

/-- The trivializations of the orientation lines, by induction on the codimension. -/
def frameAux : (n : ℕ) → (a : c.F.X.Strata t) → a.codim = n →
    (((topAtlas c t h).orientData.line (cs c t h a)).carrier ≃ₗ[ℤ] ℤ)
  | 0, a, ha => by
    obtain rfl : a = c.top t h := (FModule.Strata.codim_eq_zero_iff _ t h a).1 ha
    exact lam
  | n+1, a, ha =>
    let b := (exists_cover a n ha).choose
    have hb : a ≤ b ∧ b.codim = n := (exists_cover a n ha).choose_spec
    (cob c t h hb.1 (by rw [hb.2, ha])).trans
      ((frameAux n b hb.2).trans
        (LinearEquiv.smulOfUnit ((-1 : ℤˣ) ^ n * sgn a b)))

/-- The trivialization of the orientation line of a stratum. -/
def frame (a : c.F.X.Strata t) :
    ((topAtlas c t h).orientData.line (cs c t h a)).carrier ≃ₗ[ℤ] ℤ :=
  frameAux c t h lam a.codim a rfl

theorem frameAux_eq (n : ℕ) (a : c.F.X.Strata t) (ha : a.codim = n) :
    frameAux c t h lam n a ha = frame c t h lam a := by
  subst ha
  rfl

/-- The basis vector of the orientation line. -/
def basis (a : c.F.X.Strata t) : ((topAtlas c t h).orientData.line (cs c t h a)).carrier :=
  (frame c t h lam a).symm 1

theorem frame_smul_basis (a : c.F.X.Strata t)
    (v : ((topAtlas c t h).orientData.line (cs c t h a)).carrier) :
    frame c t h lam a v • basis c t h lam a = v := by
  rw [basis, ← map_zsmul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]

/-- A stratum whose closed subspace meets a regular locus. -/
def Reg (a : c.F.X.Strata t) : Prop :=
  ∃ (J : Finset _) (x : (topAtlas c t h).atlas.charts.space J),
    x ∈ (topAtlas c t h).atlas.charts.reg J ∧ (topAtlas c t h).chartLevel J x ≤ cs c t h a

theorem Reg.mono {a b : c.F.X.Strata t} (hr : Reg c t h a) (hab : a ≤ b) : Reg c t h b := by
  obtain ⟨J, x, hx, hl⟩ := hr
  exact ⟨J, x, hx, le_trans hl (show cs c t h a ≤ cs c t h b from hab)⟩

/-- The coordinate of the coboundary of a basis vector when the codimension of `a` is `n + 1`. -/
theorem frame_cob_aux (n : ℕ) :
    ∀ (a : c.F.X.Strata t), a.codim = n + 1 → Reg c t h a →
      ∀ (b : c.F.X.Strata t) (hab : a ≤ b) (hc : b.codim + 1 = a.codim),
        frame c t h lam b (cob c t h hab hc (basis c t h lam a)) =
          (((-1 : ℤˣ) ^ n * sgn a b : ℤˣ) : ℤ) := by
  induction n with
  | zero =>
    intro a ha _ b hab hc
    have key : ∀ (m : ℕ) (a' : c.F.X.Strata t) (ha' : a'.codim = m + 1),
        ∃ (b' : c.F.X.Strata t) (hab' : a' ≤ b') (hb' : b'.codim = m),
          frame c t h lam a' = (cob c t h hab' (by rw [hb', ha'])).trans
            ((frame c t h lam b').trans
              (LinearEquiv.smulOfUnit ((-1 : ℤˣ) ^ m * sgn a' b'))) := by
      intro m a' ha'
      refine ⟨(exists_cover a' m ha').choose, (exists_cover a' m ha').choose_spec.1,
        (exists_cover a' m ha').choose_spec.2, ?_⟩
      rw [← frameAux_eq c t h lam (m+1) a' ha', ← frameAux_eq c t h lam m _
        (exists_cover a' m ha').choose_spec.2]
      rfl
    obtain ⟨b', hab', hb', e⟩ := key 0 a ha
    obtain rfl : b = c.top t h := (FModule.Strata.codim_eq_zero_iff _ t h b).1 (by omega)
    obtain rfl : b' = c.top t h := (FModule.Strata.codim_eq_zero_iff _ t h b').1 hb'
    have e1 := congrArg (fun φ => φ (basis c t h lam a)) e
    have e2 : frame c t h lam a (basis c t h lam a) = 1 := LinearEquiv.apply_symm_apply _ _
    simp only [LinearEquiv.trans_apply, LinearEquiv.smulOfUnit, DistribMulAction.toLinearEquiv_apply,
      Units.smul_def, smul_eq_mul] at e1
    rw [e2] at e1
    set s : ℤˣ := (-1) ^ 0 * sgn a (c.top t h) with hs
    have e3 : (s : ℤ) * s = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    have e4 := congrArg ((s : ℤ) * ·) e1
    simp only [mul_one, ← mul_assoc, e3, one_mul] at e4
    exact e4.symm
  | succ n ih =>
    intro a ha hr b hab hc
    have key : ∃ (b' : c.F.X.Strata t) (hab' : a ≤ b') (hb' : b'.codim = n + 1),
        frame c t h lam a = (cob c t h hab' (by rw [hb', ha])).trans
          ((frame c t h lam b').trans
            (LinearEquiv.smulOfUnit ((-1 : ℤˣ) ^ (n+1) * sgn a b'))) := by
      refine ⟨(exists_cover a (n+1) ha).choose, (exists_cover a (n+1) ha).choose_spec.1,
        (exists_cover a (n+1) ha).choose_spec.2, ?_⟩
      rw [← frameAux_eq c t h lam (n+1+1) a ha, ← frameAux_eq c t h lam (n+1) _
        (exists_cover a (n+1) ha).choose_spec.2]
      rfl
    obtain ⟨b', hab', hb', e⟩ := key
    have hc' : b'.codim + 1 = a.codim := by omega
    have hbase : frame c t h lam b' (cob c t h hab' hc' (basis c t h lam a)) =
        (((-1 : ℤˣ) ^ (n+1) * sgn a b' : ℤˣ) : ℤ) := by
      have e1 := congrArg (fun φ => φ (basis c t h lam a)) e
      have e2 : frame c t h lam a (basis c t h lam a) = 1 := LinearEquiv.apply_symm_apply _ _
      simp only [LinearEquiv.trans_apply, LinearEquiv.smulOfUnit,
        DistribMulAction.toLinearEquiv_apply, Units.smul_def, smul_eq_mul] at e1
      rw [e2] at e1
      set s : ℤˣ := (-1) ^ (n+1) * sgn a b' with hs
      have e3 : (s : ℤ) * s = 1 := by
        rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
      have e4 := congrArg ((s : ℤ) * ·) e1
      simp only [mul_one, ← mul_assoc, e3, one_mul] at e4
      exact e4.symm
    by_cases hbb : b = b'
    · subst hbb
      exact hbase
    -- the join of the two covers
    have hsub : feats b.1 ∩ feats b'.1 ⊆ feats a.1 :=
      Finset.inter_subset_left.trans ((strata_le_iff _ a b).1 hab)
    obtain ⟨d, had, hd⟩ := strata_exists_feats _ a _ hsub
    have hbd : b ≤ d := by
      rw [strata_le_iff, hd]
      exact Finset.inter_subset_left
    have hb'd : b' ≤ d := by
      rw [strata_le_iff, hd]
      exact Finset.inter_subset_right
    have hbc : b.codim = n + 1 := by omega
    have hdlt : d.codim < n + 1 := by
      have hlt : b < d := by
        refine lt_of_le_of_ne hbd fun e' => hbb ?_
        have h1 : feats b.1 ⊆ feats b'.1 := by
          rw [e', hd]
          exact Finset.inter_subset_right
        refine strata_feats_injective _ (Finset.eq_of_subset_of_card_le h1 ?_)
        rw [strata_card_feats, strata_card_feats, hbc, hb']
      have := FModule.Strata.codim_strictAnti hlt
      omega
    have hdc : d.codim = n := by
      have h1 := Finset.card_union_add_card_inter (feats b.1) (feats b'.1)
      have h2 : (feats b.1 ∪ feats b'.1).card ≤ (feats a.1).card :=
        Finset.card_le_card (Finset.union_subset ((strata_le_iff _ a b).1 hab)
          ((strata_le_iff _ a b').1 hab'))
      rw [← hd, strata_card_feats, strata_card_feats, strata_card_feats] at h1
      rw [strata_card_feats] at h2
      omega
    have had2 : a.codim = d.codim + 2 := by omega
    obtain ⟨m₁, m₂, hne, hm, hs⟩ := two_between had had2
    have hbm : b = m₁ ∨ b = m₂ := (hm b).1 ⟨hab, hbd, by omega⟩
    have hb'm : b' = m₁ ∨ b' = m₂ := (hm b').1 ⟨hab', hb'd, by omega⟩
    have hsum0 : ((sgn a b * sgn b d : ℤˣ) : ℤ) + ((sgn a b' * sgn b' d : ℤˣ) : ℤ) = 0 := by
      rcases hbm with e1 | e1 <;> rcases hb'm with e2 | e2
      · exact absurd (e1.trans e2.symm) hbb
      · rw [e1, e2]
        exact hs
      · rw [e1, e2, add_comm]
        exact hs
      · exact absurd (e1.trans e2.symm) hbb
    have hbd1 : d.codim + 1 = b.codim := by omega
    have hb'd1 : d.codim + 1 = b'.codim := by omega
    have hA := ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.coboundaryAnticommute
      (topAtlas c t h) (cs c t h a) (cs c t h d) (by
        rw [cs_dim c t h had]
        omega) hr (basis c t h lam a)
    have hiff : ∀ τ : {u : c.F.X.Strata t // u ≤ c.top t h},
        ((cs c t h a ≤ τ ∧ (topAtlas c t h).baseStrata.dim τ =
            (topAtlas c t h).baseStrata.dim (cs c t h a) + 1) ∧
          (τ ≤ cs c t h d ∧ (topAtlas c t h).baseStrata.dim (cs c t h d) =
            (topAtlas c t h).baseStrata.dim τ + 1)) ↔ (τ.1 = b ∨ τ.1 = b') := by
      rintro ⟨τ, hτ⟩
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, -⟩
        have h1' : a ≤ τ := h1
        have h3' : τ ≤ d := h3
        have hdim := cs_dim c t h h1'
        have hτc : τ.codim = d.codim + 1 := by
          have : (topAtlas c t h).baseStrata.dim (cs c t h τ) =
              (topAtlas c t h).baseStrata.dim (cs c t h a) + 1 := h2
          rw [hdim] at this
          have := FModule.Strata.codim_antitone h1'
          omega
        have hmem : τ = m₁ ∨ τ = m₂ := (hm τ).1 ⟨h1', h3', hτc⟩
        show τ = b ∨ τ = b'
        rcases hbm with e1 | e1 <;> rcases hb'm with e2 | e2
        · exact absurd (e1.trans e2.symm) hbb
        · rw [e1, e2]
          exact hmem
        · rw [e1, e2]
          exact hmem.symm
        · exact absurd (e1.trans e2.symm) hbb
      · rintro (e1 | e1)
        · obtain rfl : τ = b := e1
          exact ⟨⟨hab, cs_dim_cover c t h hab hc⟩, hbd, cs_dim_cover c t h hbd hbd1⟩
        · obtain rfl : τ = b' := e1
          exact ⟨⟨hab', cs_dim_cover c t h hab' hc'⟩, hb'd, cs_dim_cover c t h hb'd hb'd1⟩
    rw [Finset.sum_eq_add (cs c t h b) (cs c t h b') (fun e' => hbb (congrArg Subtype.val e')) ?_
      (fun u => absurd (Finset.mem_univ _) u) (fun u => absurd (Finset.mem_univ _) u),
      dif_pos ((hiff (cs c t h b)).2 (Or.inl rfl)),
      dif_pos ((hiff (cs c t h b')).2 (Or.inr rfl))] at hA
    swap
    · rintro τ - ⟨u1, u2⟩
      refine dif_neg fun hτ => ?_
      rcases (hiff τ).1 hτ with e' | e'
      · exact u1 (Subtype.ext e')
      · exact u2 (Subtype.ext e')
    have hcomp : ∀ (m : c.F.X.Strata t) (ham : a ≤ m) (hmd : m ≤ d)
        (h1 : m.codim + 1 = a.codim) (h2 : d.codim + 1 = m.codim), m.codim = n + 1 →
        frame c t h lam d (cob c t h hmd h2 (cob c t h ham h1 (basis c t h lam a))) =
          frame c t h lam m (cob c t h ham h1 (basis c t h lam a)) *
            (((-1 : ℤˣ) ^ n * sgn m d : ℤˣ) : ℤ) := by
      intro m ham hmd h1 h2 hmc
      conv_lhs => rw [← frame_smul_basis c t h lam m (cob c t h ham h1 (basis c t h lam a))]
      rw [map_zsmul, map_zsmul, smul_eq_mul, ih m hmc (hr.mono c t h ham) d hmd h2]
    have hA' := congrArg (frame c t h lam d) hA
    rw [map_add, map_zero] at hA'
    have e1 := hcomp b hab hbd hc hbd1 hbc
    have e2 := hcomp b' hab' hb'd hc' hb'd1 hb'
    rw [hbase] at e2
    have hA'' : frame c t h lam b (cob c t h hab hc (basis c t h lam a)) *
          (((-1 : ℤˣ) ^ n * sgn b d : ℤˣ) : ℤ) +
        (((-1 : ℤˣ) ^ (n+1) * sgn a b' : ℤˣ) : ℤ) *
          (((-1 : ℤˣ) ^ n * sgn b' d : ℤˣ) : ℤ) = 0 := by
      rw [← e1, ← e2]
      exact hA'
    set κ := frame c t h lam b (cob c t h hab hc (basis c t h lam a)) with hκ
    have hsq : ∀ x : ℤˣ, (x : ℤ) * x = 1 := fun x => by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    have hn : (((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) * (((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) = 1 := hsq _
    have hpow : (((-1 : ℤˣ) ^ (n+1) : ℤˣ) : ℤ) = -(((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) := by
      rw [pow_succ, Units.val_mul, Units.val_neg, Units.val_one, mul_neg_one]
    simp only [Units.val_mul, hpow] at hA'' hsum0 ⊢
    linear_combination
      (((( -1 : ℤˣ) ^ n : ℤˣ) : ℤ) * (sgn b d : ℤ)) * hA'' +
        ((((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) ^ 3 * (sgn b d : ℤ)) * hsum0 -
        ((κ + (((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) * (sgn a b : ℤ)) * (sgn b d : ℤ) ^ 2) * hn -
        (κ + (((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) * (sgn a b : ℤ)) * hsq (sgn b d)

theorem frame_cob (a b : c.F.X.Strata t) (hr : Reg c t h a) (hab : a ≤ b)
    (hc : b.codim + 1 = a.codim) :
    cob c t h hab hc (basis c t h lam a) =
      (((-1 : ℤˣ) ^ (a.codim - 1) * sgn a b : ℤˣ) : ℤ) • basis c t h lam b := by
  have := frame_cob_aux c t h lam (a.codim - 1) a (by omega) hr b hab hc
  rw [← this]
  exact (frame_smul_basis c t h lam b _).symm

end Frames

end ImplicitAtlas.Full.FA.AugBoundaryStratum

end
