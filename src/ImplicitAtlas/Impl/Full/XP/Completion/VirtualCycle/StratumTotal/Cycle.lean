import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Solve
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.SheafStage
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Orientable
import ImplicitAtlas.Impl.Full.VA.SliceQuasiIso.Basic
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Basic

/-! Closed cochains of the stratified complex built from cycles on the diagonal slices of the
closed strata. -/

open CategoryTheory
open scoped DirectSum TensorProduct Classical
noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
  ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.PureGluingProof

/-! ## An inductive construction on a finite poset -/

theorem poset_cycles {S R : Type} [Fintype S] [PartialOrder S] [CommRing R]
    (A B C : S → Type) [∀ s, AddCommGroup (A s)] [∀ s, Module R (A s)]
    [∀ s, AddCommGroup (B s)] [∀ s, Module R (B s)] [∀ s, AddCommGroup (C s)]
    [∀ s, Module R (C s)]
    (rk : S → ℕ) (rk_mono : ∀ s t : S, s ≤ t → rk s ≤ rk t) (rk_inj : Function.Injective rk)
    (N : ℕ) (rk_lt : ∀ s, rk s < N)
    (d0 : ∀ s, A s →ₗ[R] B s) (d1 : ∀ s, B s →ₗ[R] C s)
    (p : ∀ s t, A s →ₗ[R] B t) (p' : ∀ s t, B s →ₗ[R] C t)
    (hp : ∀ s t, ¬ s < t → p s t = 0) (hp' : ∀ s t, ¬ s < t → p' s t = 0)
    (hpd : ∀ s t x, d1 t (p s t x) = p' s t (d0 s x))
    (r : S) (hsq : ∀ u t, r ≤ u → ∀ x : A u, ∑ s, p' s t (p u s x) = 0)
    (hex : ∀ t, r < t → ∀ z : B t, d1 t z = 0 → ∃ x : A t, d0 t x = z)
    (wr : A r) (hwr : d0 r wr = 0) :
    ∃ w : ∀ s, A s, w r = wr ∧ (∀ s, ¬ r ≤ s → w s = 0) ∧
      ∀ t, d0 t (w t) + ∑ s, p s t (w s) = 0 := by
  have main : ∀ n, ∃ w : ∀ s, A s, w r = wr ∧ (∀ s, ¬ r ≤ s → w s = 0) ∧
      ∀ t, rk t < n → d0 t (w t) + ∑ s, p s t (w s) = 0 := by
    intro n
    induction n with
    | zero =>
      refine ⟨Function.update (fun s => (0 : A s)) r wr, Function.update_self _ _ _,
        fun s hs => ?_, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
      rw [Function.update_of_ne]
      rintro rfl
      exact hs le_rfl
    | succ n ih =>
      obtain ⟨w, hwr', hw0, hw⟩ := ih
      have vanish : ∀ t, (t = r ∨ ¬ r ≤ t) → ∀ s, p s t (w s) = 0 := by
        intro t ht s
        by_cases hst : s < t
        · rw [hw0 s, map_zero]
          intro h
          rcases ht with ht | ht
          · exact absurd (lt_of_le_of_lt h (ht ▸ hst)) (lt_irrefl _)
          · exact ht (h.trans hst.le)
        · rw [hp s t hst, LinearMap.zero_apply]
      have zero_out : ∀ t, (t = r ∨ ¬ r ≤ t) → d0 t (w t) + ∑ s, p s t (w s) = 0 := by
        intro t ht
        rw [Finset.sum_eq_zero (fun s _ => vanish t ht s), add_zero]
        rcases ht with ht | ht
        · subst ht
          rw [hwr', hwr]
        · rw [hw0 t ht, map_zero]
      by_cases h : ∃ s0, rk s0 = n ∧ r < s0
      · obtain ⟨s0, hs0, hr0⟩ := h
        have hz : d1 s0 (∑ s, p s s0 (w s)) = 0 := by
          have e : ∀ s, d1 s0 (p s s0 (w s)) = -(∑ u, p' s s0 (p u s (w u))) := by
            intro s
            rw [hpd]
            by_cases hst : s < s0
            · have hn : rk s < n := by
                rw [← hs0]
                exact lt_of_le_of_ne (rk_mono _ _ hst.le) (fun e => hst.ne (rk_inj e))
              rw [eq_neg_of_add_eq_zero_left (hw s hn), map_neg, map_sum]
            · rw [hp' s s0 hst]
              simp only [LinearMap.zero_apply, Finset.sum_const_zero, neg_zero]
          rw [map_sum, Finset.sum_congr rfl (fun s _ => e s), Finset.sum_neg_distrib,
            Finset.sum_comm, Finset.sum_eq_zero, neg_zero]
          intro u _
          by_cases hu : r ≤ u
          · exact hsq u s0 hu (w u)
          · rw [hw0 u hu]
            simp only [map_zero, Finset.sum_const_zero]
        obtain ⟨x, hx⟩ := hex s0 hr0 (-(∑ s, p s s0 (w s))) (by rw [map_neg, hz, neg_zero])
        have hne : s0 ≠ r := hr0.ne'
        refine ⟨Function.update w s0 x, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne hne.symm, hwr']
        · intro s hs
          rw [Function.update_of_ne, hw0 s hs]
          intro e
          exact hs (e ▸ hr0.le)
        · intro t ht
          rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h1 | h1
          · have ht0 : t ≠ s0 := fun e => by
              rw [e, hs0] at h1
              exact lt_irrefl _ h1
            rw [Function.update_of_ne ht0]
            have : ∀ s, p s t (Function.update w s0 x s) = p s t (w s) := by
              intro s
              by_cases hs : s = s0
              · have h2 : ¬ s < t := fun h => by
                  have := rk_mono _ _ h.le
                  rw [hs, hs0] at this
                  omega
                rw [hp s t h2]
                simp only [LinearMap.zero_apply]
              · rw [Function.update_of_ne hs]
            rw [Finset.sum_congr rfl (fun s _ => this s)]
            exact hw t h1
          · have ht0 : t = s0 := rk_inj (h1.trans hs0.symm)
            subst ht0
            rw [Function.update_self]
            have : ∀ s, p s t (Function.update w t x s) = p s t (w s) := by
              intro s
              by_cases hs : s = t
              · have h2 : ¬ s < t := fun h => h.ne hs
                rw [hp s t h2]
                simp only [LinearMap.zero_apply]
              · rw [Function.update_of_ne hs]
            rw [Finset.sum_congr rfl (fun s _ => this s), hx, neg_add_cancel]
      · refine ⟨w, hwr', hw0, fun t ht => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h1 | h1
        · exact hw t h1
        · refine zero_out t ?_
          by_cases h2 : r ≤ t
          · exact Or.inl ((lt_or_eq_of_le h2).resolve_left (fun h3 => h ⟨t, h1, h3⟩)).symm
          · exact Or.inr h2
  obtain ⟨w, h1, h2, h3⟩ := main N
  exact ⟨w, h1, h2, fun t => h3 t (rk_lt t)⟩

/-! ## Vertex inclusions -/

section Vertex
variable {R : Type} [CommRing R] {T : Type} [PartialOrder T] [Fintype T]

theorem flagD_vertex (F : HA.Diagram R T) (s : T) (q : ℤ) (x : (F.obj s s le_rfl).X q) :
    HA.flagD F q (HA.vertexInclAux F s q x) =
      HA.vertexInclAux F s (q+1) ((F.obj s s le_rfl).d q (q+1) x) := by
  have := ConcreteCategory.congr_hom ((HA.vertexIncl F s).comm q (q+1)) x
  rw [HA.totalDiagram_d] at this
  exact this

theorem flagShift_vertex (F G : HA.Diagram R T) (k : ℤ)
    (f : ∀ (a b : T) (h : a ≤ b) (m m' : ℤ), m' = m + k →
      ((F.obj a b h).X m →ₗ[R] (G.obj a b h).X m'))
    (q q' : ℤ) (hq : q' = q + k) (s : T) (x : (F.obj s s le_rfl).X q) :
    flagShift F G k f q q' hq (HA.vertexInclAux F s q x) =
      HA.vertexInclAux G s q' (f s s le_rfl q q' hq x) := by
  have key : ∀ (a b : ℤ) (ha : q = a) (hb : q' = b) (e : b = a + k),
      f s s le_rfl a b e (HA.castX (F.obj s s le_rfl) ha x) =
        HA.castX (G.obj s s le_rfl) hb (f s s le_rfl q q' hq x) := by
    intro a b ha hb e
    subst ha hb
    rfl
  unfold HA.vertexInclAux
  simp only [LinearMap.comp_apply]
  erw [flagShift_in]
  exact congrArg _ (congrArg _ (key _ _ _ _ _))

end Vertex

/-! ## The coefficients of the coboundary maps -/

variable {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)

/-- The chosen generator of the orientation line of `s`. -/
def lineGen (s : S) : (SA.orientData.line s).carrier := (lineTriv SA s).symm 1

theorem lineTriv_lineGen (s : S) : lineTriv SA s (lineGen SA s) = 1 :=
  (lineTriv SA s).apply_symm_apply 1

/-- The coefficient of a codimension one coboundary map in the chosen generators. -/
def cc (s t : S) : ℤ :=
  if h : s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1 then
    lineTriv SA t (SA.orientData.coboundary h.1 h.2 (lineGen SA s)) else 0

theorem coboundary_lineGen {s t : S} (hst : s ≤ t)
    (hd : SA.baseStrata.dim t = SA.baseStrata.dim s + 1) :
    SA.orientData.coboundary hst hd (lineGen SA s) = cc SA s t • lineGen SA t := by
  apply (lineTriv SA t).injective
  rw [map_zsmul, lineTriv_lineGen, smul_eq_mul, mul_one]
  unfold cc
  rw [dif_pos ⟨hst, hd⟩]

theorem cc_isUnit {s t : S} (hst : s ≤ t) (hd : SA.baseStrata.dim t = SA.baseStrata.dim s + 1) :
    IsUnit (cc SA s t) := by
  let e : ℤ ≃ₗ[ℤ] ℤ :=
    ((lineTriv SA s).symm.trans (SA.orientData.coboundary hst hd)).trans (lineTriv SA t)
  have h1 : cc SA s t = e 1 := by
    unfold cc
    rw [dif_pos ⟨hst, hd⟩]
    rfl
  have h4 : e (e.symm 1 • (1 : ℤ)) = e.symm 1 • e 1 := map_zsmul e _ _
  rw [smul_eq_mul, mul_one, smul_eq_mul, e.apply_symm_apply] at h4
  rw [h1]
  exact isUnit_of_mul_eq_one (e 1) (e.symm 1) (by rw [mul_comm]; exact h4.symm)

theorem cc_sq (hA : CoboundaryAnticommute SA) (u t : S)
    (hne : ∃ (J : Finset ι) (x : SA.atlas.charts.space J),
      x ∈ SA.atlas.charts.reg J ∧ SA.chartLevel J x ≤ u) :
    ∑ s : S, cc SA u s * cc SA s t = 0 := by
  by_cases hd : SA.baseStrata.dim t = SA.baseStrata.dim u + 2
  swap
  · refine Finset.sum_eq_zero fun s _ => ?_
    by_cases h1 : u ≤ s ∧ SA.baseStrata.dim s = SA.baseStrata.dim u + 1
    · have h2 : ¬ (s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1) := fun h2 =>
        hd (by rw [h2.2, h1.2]; ring)
      rw [show cc SA s t = 0 from dif_neg h2, mul_zero]
    · rw [show cc SA u s = 0 from dif_neg h1, zero_mul]
  have key := congrArg (lineTriv SA t) (hA u t hd hne (lineGen SA u))
  rw [map_sum, map_zero] at key
  refine (Finset.sum_congr rfl fun s _ => ?_).trans key
  by_cases h : (u ≤ s ∧ SA.baseStrata.dim s = SA.baseStrata.dim u + 1) ∧
      (s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1)
  · rw [dif_pos h, coboundary_lineGen SA h.1.1 h.1.2, map_zsmul,
      coboundary_lineGen SA h.2.1 h.2.2, map_zsmul, map_zsmul, lineTriv_lineGen,
      smul_eq_mul, smul_eq_mul, mul_one]
  · rw [dif_neg h, map_zero]
    rcases not_and_or.1 h with h1 | h1
    · rw [show cc SA u s = 0 from dif_neg h1, zero_mul]
    · rw [show cc SA s t = 0 from dif_neg h1, mul_zero]

/-! ## Pushforwards of slice chains with coefficients -/

variable (hv : ClosedStratumValid SA) (I : Finset ι) (R : Type) [CommRing R] (K : KSet X)

theorem slPush_trans {s t u : S} (hst : s ≤ t) (htu : t ≤ u) :
    slPush SA hv I R K hst ≫ slPush SA hv I R K htu = slPush SA hv I R K (hst.trans htu) := by
  unfold slPush
  erw [fixedMap_comp]
  apply RelativePartial.fixedCongr
  unfold rawSlicePush
  erw [HA.pairMap_comp]
  exact RelativePartial.pairCongr fun p => rfl

theorem slicePush_trans {s t u : S} (hst : s ≤ t) (htu : t ≤ u) (hsu : s ≤ u) (k k' k'' : ℤ)
    (hk : SA.baseStrata.dim t = SA.baseStrata.dim s + k)
    (hk' : SA.baseStrata.dim u = SA.baseStrata.dim t + k')
    (hk'' : SA.baseStrata.dim u = SA.baseStrata.dim s + k'') (q q' q'' : ℤ) (hq : q' = q + k)
    (hq' : q'' = q' + k') (hq'' : q'' = q + k'') (x : (sliceC SA hv I R K s).X q) :
    slicePush SA hv I R K htu k' hk' q' q'' hq' (slicePush SA hv I R K hst k hk q q' hq x) =
      slicePush SA hv I R K hsu k'' hk'' q q'' hq'' x := by
  unfold slicePush
  refine regradeShift_comp _ _ _ (fun i z => ?_) _ _ _ _ _ _ _ _ _ x
  exact ConcreteCategory.congr_hom
    (congrArg (fun φ => φ.f i) (slPush_trans SA hv I R K hst htu)) z

/-- The codimension one pushforward times the coboundary coefficient. -/
def pC (s t : S) (q q' : ℤ) (hq : q' = q + 1) :
    (sliceC SA hv I R K s).X q →ₗ[R] (sliceC SA hv I R K t).X q' :=
  if h : s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1 then
    ((cc SA s t : ℤ) : R) • slicePush SA hv I R K h.1 1 h.2 q q' hq
  else 0

theorem pC_of_not_lt (s t : S) (q q' : ℤ) (hq : q' = q + 1) (hst : ¬ s < t) :
    pC SA hv I R K s t q q' hq = 0 := by
  refine dif_neg fun h => hst (lt_of_le_of_ne h.1 fun e => ?_)
  have := h.2
  rw [e] at this
  omega

theorem pC_d (s t : S) (q q' q1 q1' : ℤ) (hq : q' = q + 1) (hq1 : q1' = q1 + 1)
    (h1 : q1 = q + 1) (x : (sliceC SA hv I R K s).X q) :
    (sliceC SA hv I R K t).d q' q1' (pC SA hv I R K s t q q' hq x) =
      pC SA hv I R K s t q1 q1' hq1 ((sliceC SA hv I R K s).d q q1 x) := by
  unfold pC
  split_ifs with h
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
      slicePush_d SA hv I R K h.1 1 h.2 q q' q1 q1' hq hq1 h1]
  · simp only [LinearMap.zero_apply, map_zero]

theorem sum_pC_pC (hA : CoboundaryAnticommute SA) (u t : S)
    (hne : ∃ (J : Finset ι) (x : SA.atlas.charts.space J),
      x ∈ SA.atlas.charts.reg J ∧ SA.chartLevel J x ≤ u)
    (q q1 q2 : ℤ) (h1 : q1 = q + 1) (h2 : q2 = q1 + 1) (x : (sliceC SA hv I R K u).X q) :
    ∑ s, pC SA hv I R K s t q1 q2 h2 (pC SA hv I R K u s q q1 h1 x) = 0 := by
  by_cases h : ∃ s, (u ≤ s ∧ SA.baseStrata.dim s = SA.baseStrata.dim u + 1) ∧
      (s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1)
  swap
  · refine Finset.sum_eq_zero fun s _ => ?_
    by_cases h3 : u ≤ s ∧ SA.baseStrata.dim s = SA.baseStrata.dim u + 1
    · rw [show pC SA hv I R K s t q1 q2 h2 = 0 from dif_neg (fun h4 => h ⟨s, h3, h4⟩),
        LinearMap.zero_apply]
    · rw [show pC SA hv I R K u s q q1 h1 = 0 from dif_neg h3, LinearMap.zero_apply, map_zero]
  obtain ⟨s0, ha, hb⟩ := h
  have hut : u ≤ t := ha.1.trans hb.1
  have hd : SA.baseStrata.dim t = SA.baseStrata.dim u + 2 := by rw [hb.2, ha.2]; ring
  have e : ∀ s, pC SA hv I R K s t q1 q2 h2 (pC SA hv I R K u s q q1 h1 x) =
      (((cc SA u s * cc SA s t : ℤ)) : R) •
        slicePush SA hv I R K hut 2 hd q q2 (by omega) x := by
    intro s
    unfold pC
    by_cases h3 : u ≤ s ∧ SA.baseStrata.dim s = SA.baseStrata.dim u + 1
    · by_cases h4 : s ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1
      · rw [dif_pos h3, dif_pos h4, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
          smul_smul, slicePush_trans SA hv I R K h3.1 h4.1 hut 1 1 2 h3.2 h4.2 hd q q1 q2 h1 h2
            (by omega), Int.cast_mul, mul_comm]
      · rw [dif_neg h4, show cc SA s t = 0 from dif_neg h4]
        simp only [LinearMap.zero_apply, mul_zero, Int.cast_zero, zero_smul]
    · rw [dif_neg h3, show cc SA u s = 0 from dif_neg h3]
      simp only [LinearMap.zero_apply, map_zero, zero_mul, Int.cast_zero, zero_smul]
  rw [Finset.sum_congr rfl (fun s _ => e s), ← Finset.sum_smul, ← Int.cast_sum,
    cc_sq SA hA u t hne, Int.cast_zero, zero_smul]

/-! ## Exactness of the slice complexes at a point -/

theorem slice_exact (hlo : GA.LocallyOrientable SA.atlas) (h : GA.UnitsAt SA.atlas.lab R) (t : S)
    (y : X) (hy : SA.baseStrata.level y ≤ t)
    (z : (sliceC SA hv I R (⟨{y}, isCompact_singleton⟩ : KSet X) t).X 1)
    (hz : (sliceC SA hv I R (⟨{y}, isCompact_singleton⟩ : KSet X) t).d 1 (1+1) z = 0) :
    ∃ x : (sliceC SA hv I R (⟨{y}, isCompact_singleton⟩ : KSet X) t).X 0,
      (sliceC SA hv I R (⟨{y}, isCompact_singleton⟩ : KSet X) t).d 0 1 x = z := by
  have hlo' := closed_orientable SA hv hlo t
  let K0 : KSet X := ⟨{y}, isCompact_singleton⟩
  have hKy : closedK SA K0 t = ⟨{⟨y, hy⟩}, isCompact_singleton⟩ :=
    Subtype.ext (Set.ext fun w => by
      show w.val = y ↔ w = ⟨y, hy⟩
      exact ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩)
  have hpure := ((ImplicitAtlas.Impl.Full.VA.PartialPurity.proved _ ι _
    (closedAtlas SA hv t) R h hlo') I I (le_refl I)).1
  have sub : Subsingleton
      (((partialRel (closedAtlas SA hv t) R I I).obj (closedK SA K0 t)).homology 1) := by
    rw [hKy]
    exact hpure.2.1 ⟨y, hy⟩ 1 one_ne_zero
  have hq : QuasiIso (sliceChainMap (closedAtlas SA hv t) R I (closedK SA K0 t)) :=
    ((ImplicitAtlas.Impl.Full.VA.SliceQuasiIso.proved _ ι _ (closedAtlas SA hv t) R) h hlo' I
      (closedK SA K0 t)).1
  have hq' : QuasiIso (sliceToVertex SA hv I R K0 t) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ _
      (sliceChainMap (closedAtlas SA hv t) R I (closedK SA K0 t))
      (ImplicitAtlas.chainIndex (sdeg SA t))).2 hq
  have inj : Function.Injective
      (HomologicalComplex.homologyMap (sliceToVertex SA hv I R K0 t) 1).hom := by
    have : IsIso (HomologicalComplex.homologyMap (sliceToVertex SA hv I R K0 t) 1) :=
      (quasiIsoAt_iff_isIso_homologyMap _ _).1 (hq'.quasiIsoAt 1)
    exact ((ConcreteCategory.isIso_iff_bijective _).1 this).1
  have hz' : ((partialRel (closedAtlas SA hv t) R I I).obj (closedK SA K0 t)).d 1 (1+1)
      ((sliceToVertex SA hv I R K0 t).f 1 z) = 0 := by
    have := ConcreteCategory.congr_hom ((sliceToVertex SA hv I R K0 t).comm 1 (1+1)) z
    refine this.trans ?_
    exact (congrArg (fun a => (sliceToVertex SA hv I R K0 t).f (1+1) a) hz).trans (map_zero _)
  obtain ⟨b, hb⟩ := ex_get
    (ex_of_subsingleton (C := (partialRel (closedAtlas SA hv t) R I I).obj (closedK SA K0 t)) 1)
    0 (1+1) (by norm_num) rfl _ hz'
  exact exact_of_injective_homology (sliceToVertex SA hv I R K0 t) 1 0 (by norm_num) inj z hz b hb

/-! ## The family of slice cochains -/

theorem level_chart (y : X) : ∃ (J : Finset ι) (x : SA.atlas.charts.space J),
    x ∈ SA.atlas.charts.reg J ∧ SA.chartLevel J x = SA.baseStrata.level y := by
  obtain ⟨J, x, hx, hf⟩ := SA.atlas.cover y
  exact ⟨J, x, hx, level_of_base SA J x y hf⟩

theorem slice_family (hlo : GA.LocallyOrientable SA.atlas) (h : GA.UnitsAt SA.atlas.lab R)
    (hA : CoboundaryAnticommute SA) (y : X)
    (wr : (sliceC SA hv I R (⟨{y}, isCompact_singleton⟩ : KSet X) (SA.baseStrata.level y)).X 0)
    (hwr : (sliceC SA hv I R (⟨{y}, isCompact_singleton⟩ : KSet X)
      (SA.baseStrata.level y)).d 0 1 wr = 0) :
    ∃ w : ∀ s, (sliceC SA hv I R (⟨{y}, isCompact_singleton⟩ : KSet X) s).X 0,
      w (SA.baseStrata.level y) = wr ∧ (∀ s, ¬ SA.baseStrata.level y ≤ s → w s = 0) ∧
      ∀ t, (sliceC SA hv I R (⟨{y}, isCompact_singleton⟩ : KSet X) t).d 0 1 (w t) +
        ∑ s, pC SA hv I R (⟨{y}, isCompact_singleton⟩ : KSet X) s t 0 1 (zero_add 1).symm (w s)
          = 0 := by
  let K0 : KSet X := ⟨{y}, isCompact_singleton⟩
  refine poset_cycles (R := R) (fun s => (sliceC SA hv I R K0 s).X 0)
    (fun s => (sliceC SA hv I R K0 s).X 1) (fun s => (sliceC SA hv I R K0 s).X (1+1))
    (rank (S := S)) (fun _ _ => rank_mono) rank_injective (Fintype.card S) rank_lt
    (fun s => ((sliceC SA hv I R K0 s).d 0 1).hom)
    (fun s => ((sliceC SA hv I R K0 s).d 1 (1+1)).hom)
    (fun s t => pC SA hv I R K0 s t 0 1 (zero_add 1).symm)
    (fun s t => pC SA hv I R K0 s t 1 (1+1) rfl)
    (fun s t hst => pC_of_not_lt SA hv I R K0 s t _ _ _ hst)
    (fun s t hst => pC_of_not_lt SA hv I R K0 s t _ _ _ hst)
    (fun s t x => pC_d SA hv I R K0 s t 0 1 1 (1+1) _ _ (zero_add 1).symm x)
    (SA.baseStrata.level y) (fun u t hu x => ?_) (fun t ht z hz => ?_) wr hwr
  · obtain ⟨J, p, hp, hl⟩ := level_chart SA y
    exact sum_pC_pC SA hv I R K0 hA u t ⟨J, p, hp, hl.le.trans hu⟩ 0 1 (1+1) _ _ x
  · exact slice_exact SA hv I R hlo h t y ht.le z hz

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
end
