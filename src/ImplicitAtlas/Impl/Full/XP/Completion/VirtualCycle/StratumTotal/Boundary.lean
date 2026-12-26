import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Interior

/-! At a boundary point the image of the stratified cycle built from the slice data generates
the local cohomology of the virtual fundamental cochains. -/

open CategoryTheory TopologicalSpace Topology
open scoped TensorProduct Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.GA.Impl.ReliefStalk ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.StratumTotal ImplicitAtlas.Full.HA.PureGluingProof
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata
noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

theorem weightAt_sum_mul {R : Type} [CommRing R] {Y T : Type} [TopologicalSpace Y] [Fintype T]
    (a : T → R) (c : T → Y → R) (k : ℕ) (z : singularChain R Y k) :
    (weightAt (fun p => ∑ t, a t * c t p) k).hom z = ∑ t, a t • (weightAt (c t) k).hom z := by
  refine chain_induction R k
    (P := fun z => (weightAt (fun p => ∑ t, a t * c t p) k).hom z =
      ∑ t, a t • (weightAt (c t) k).hom z) ?_ ?_ ?_ z
  · simp only [map_zero, smul_zero, Finset.sum_const_zero]
  · intro x y hx hy
    simp only [map_add, hx, hy, smul_add, Finset.sum_add_distrib]
  · intro σ r
    change (weightAt (fun p => ∑ t, a t * c t p) k).hom (Finsupp.single σ r) =
      ∑ t, a t • (weightAt (c t) k).hom (Finsupp.single σ r)
    rw [weightAt_single, Finset.mul_sum, Finsupp.single_finset_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [weightAt_single, Finsupp.smul_single, smul_eq_mul, mul_left_comm]

variable {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)

/-! ## Dimensions of strata through boundary points -/

theorem boundarySliceMap_inj {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (I : Finset ι) :
    Function.Injective (boundarySliceMap A I) := by
  intro m m' e
  have e' := sliceMap_injective A I (congrArg Subtype.val e)
  have e1 := congrArg (fun z => z.1.val) e'
  have e3 := congrArg Prod.snd e'
  exact Prod.ext (Subtype.ext (Subtype.ext e1)) e3

theorem chart_model_bd (J : Finset ι) (p : SA.atlas.charts.space J)
    (hp : p ∈ SA.atlas.charts.reg J) :
    ∃ (M : Type) (_ : TopologicalSpace M) (τ : Stratification M S) (q : M),
      IsCellLike τ (d + (GA.dimE SA.atlas.lab J : ℤ)) ∧ τ.boundary = SA.baseStrata.boundary ∧
      (∀ s, τ.dim s = SA.baseStrata.dim s + (GA.dimE SA.atlas.lab J : ℤ)) ∧
      τ.level q = SA.chartLevel J p := by
  have hf : GA.Foot SA.atlas.transitions J J p p := (SA.atlas.compatible.1 J p p).2 rfl
  rcases SA.stratified_lifts J J (Finset.Subset.refl J) p p hf hp with
    ⟨m, hm, e, hpe, -, τ, hτb, hτd, hτ, hu⟩ | ⟨m, hm, e, hpe, -, -, τ, hτb, hτd, hτ, hu⟩
  · rw [hm] at hτ
    exact ⟨_, inferInstance, τ, (e p).1, hτ, hτb, hτd, (hu p hpe).symm⟩
  · rw [hm] at hτ
    exact ⟨_, inferInstance, τ, (e p).1, hτ, hτb, hτd, (hu p hpe).symm⟩

theorem chart_dim_bd (J : Finset ι) (p : SA.atlas.charts.space J) (hp : p ∈ SA.atlas.charts.reg J)
    {s : S} (hs : SA.chartLevel J p = s) (hsB : s ∈ SA.baseStrata.boundary) :
    SA.baseStrata.dim s ≤ d - 1 := by
  obtain ⟨M, _, τ, q, hτ, hb, hd, hq⟩ := chart_model_bd SA J p hp
  have hsB' : s ∈ τ.boundary := by rw [hb]; exact hsB
  have hq' : τ.level q = s := hq.trans hs
  have hq1 : q ∈ boundarySet τ := show τ.level q ∈ τ.boundary by rw [hq']; exact hsB'
  have hσ := cellLike_restrictBoundary τ _ hτ
  have := dim_le τ.restrictBoundary _ hσ (s := (⟨s, hsB'⟩ : τ.boundary))
    ⟨(⟨q, hq1⟩ : boundarySet τ), Subtype.ext hq'⟩
  change τ.dim s ≤ d + (GA.dimE SA.atlas.lab J : ℤ) - 1 at this
  rw [hd] at this
  omega

/-- A codimension one boundary stratum lies under exactly one stratum, of top dimension. -/
theorem chart_unique_top (J : Finset ι) (p : SA.atlas.charts.space J)
    (hp : p ∈ SA.atlas.charts.reg J) {u : S} (hs : SA.chartLevel J p = u)
    (huB : u ∈ SA.baseStrata.boundary) (hud : SA.baseStrata.dim u = d - 1) :
    ∃ t₀ : S, u < t₀ ∧ SA.baseStrata.dim t₀ = d ∧ ∀ t, u < t → t = t₀ := by
  obtain ⟨M, _, τ, q, hτ, hb, hd, hq⟩ := chart_model_bd SA J p hp
  obtain ⟨t₀, h0, huniq⟩ := unique_above τ _ hτ (s := u) (by rw [hd, hud]; ring)
    (by rw [hb]; exact huB) ⟨q, hq.trans hs⟩
  refine ⟨t₀, h0, ?_, huniq⟩
  obtain ⟨z, -, hz⟩ := near_level τ _ hτ h0 (hq.trans hs) isOpen_univ trivial
  have h1 := dim_le τ _ hτ (s := t₀) ⟨z, hz⟩
  rw [hd] at h1
  have h2 := chart_dim_lt SA J p hp hs h0
  omega

variable (hv : ClosedStratumValid SA) (I : Finset ι) (R : Type) [CommRing R] (K : KSet X)
  (h : GA.UnitsAt SA.atlas.lab R) (F : StratumFrames SA)

scoped instance bsl_t2 : T2Space (BoundarySliceSpace SA.atlas I) := by
  have h0 : T2Space (SA.atlas.Regular I) :=
    inferInstanceAs (T2Space {p // p ∈ SA.atlas.charts.reg I})
  have h1 : T2Space (GA.BoundaryRegular SA.atlas I) :=
    inferInstanceAs (T2Space {y : SA.atlas.Regular I // y.val ∈ SA.atlas.charts.bd I})
  have h2 : T2Space (GA.E SA.atlas.lab (Finset.univ \ I)) := obs_t2 _ _
  exact @Prod.t2Space _ _ _ h1 _ h2

theorem sliceInclBdy_isEmbedding (u : S) (hu : u ∈ SA.baseStrata.boundary) :
    IsEmbedding (sliceInclBdy SA hv I hu) := by
  have e1 : IsEmbedding (fun y : (closedAtlas SA hv u).Regular I =>
      (⟨y.val.val, y.property⟩ : SA.atlas.Regular I)) := by
    refine IsEmbedding.codRestrict ?_ _ _
    exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have e2 : IsEmbedding (fun y : (closedAtlas SA hv u).Regular I =>
      (⟨⟨y.val.val, y.property⟩, mem_bd_of_boundary SA I hu _ y.val.property⟩ :
        GA.BoundaryRegular SA.atlas I)) :=
    IsEmbedding.codRestrict e1 {y : SA.atlas.Regular I | y.val ∈ SA.atlas.charts.bd I}
      (fun y => mem_bd_of_boundary SA I hu _ y.val.property)
  exact e2.prodMap IsEmbedding.id

theorem bdy_isOpenEmbedding (u : S) (hu : u ∈ SA.baseStrata.boundary)
    (hud : SA.baseStrata.dim u = d - 1) (p0 : slS SA hv I u) (hp0 : slev SA hv I u p0 = u) :
    IsOpenEmbedding (fun p : {p : slS SA hv I u | u ≤ slev SA hv I u p} =>
      sliceInclBdy SA hv I hu p.1) := by
  refine ⟨(sliceInclBdy_isEmbedding SA hv I u hu).comp IsEmbedding.subtypeVal, ?_⟩
  have e : Set.range (fun p : {p : slS SA hv I u | u ≤ slev SA hv I u p} =>
      sliceInclBdy SA hv I hu p.1) =
      {q : BoundarySliceSpace SA.atlas I | u ≤ SA.chartLevel I q.1.val.val} := by
    ext q
    constructor
    · rintro ⟨p, rfl⟩
      exact p.2
    · intro hq
      have hle : SA.chartLevel I q.1.val.val ≤ u := by
        refine le_of_eq (eq_of_le_of_not_lt hq fun hlt => ?_).symm
        have hbd : SA.chartLevel I q.1.val.val ∈ SA.baseStrata.boundary := by
          exact (Set.ext_iff.1 (SA.chart_bd I) q.1.val.val).2 q.1.property
        have d2 := chart_dim_bd SA I q.1.val.val q.1.val.property rfl hbd
        have d3 : SA.baseStrata.dim u < SA.baseStrata.dim (SA.chartLevel I q.1.val.val) :=
          chart_dim_lt SA I p0.1.val.val p0.1.property hp0 hlt
        omega
      let p : slS SA hv I u := (⟨⟨q.1.val.val, hle⟩, q.1.val.property⟩, q.2)
      exact ⟨⟨p, show u ≤ SA.chartLevel I q.1.val.val from hq⟩, rfl⟩
  rw [e]
  exact (SA.chart_lsc I u).preimage
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))

/-! ## The boundary chain -/

/-- The weight of a top stratum restricted to the boundary stratum `s`. -/
def bdyW1 (s t : S) : slS SA hv I s → R :=
  if h' : s ≤ t ∧ SA.baseStrata.dim t = d then
    sliceWeight SA hv I R (StratumWeight.restrict h'.1 (F.weight SA t h'.2 (lineGen SA t)))
  else 0

theorem bdyW1_lc (s t : S) : IsLocallyConstant (bdyW1 SA hv I R F s t) := by
  unfold bdyW1
  split_ifs
  · exact sliceWeight_lc SA hv I R _
  · exact IsLocallyConstant.const 0

/-- The total weight of the boundary stratum `s`. -/
def bdyWeight (s : S) (p : slS SA hv I s) : R :=
  ∑ t : S, ((cc SA s t : ℤ) : R) * bdyW1 SA hv I R F s t p

theorem bdyWeight_lc (s : S) : IsLocallyConstant (bdyWeight SA hv I R F s) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have : ∀ t, ∀ᶠ y in 𝓝 x, bdyW1 SA hv I R F s t y = bdyW1 SA hv I R F s t x :=
    fun t => (bdyW1_lc SA hv I R F s t).eventually_eq x
  filter_upwards [Filter.eventually_all.2 this] with y hy
  exact Finset.sum_congr rfl fun t _ => by rw [hy t]

theorem bdyWeight_unit (s : S) (p : slS SA hv I s) (hs : slev SA hv I s p = s)
    (hsB : s ∈ SA.baseStrata.boundary) (hsd : SA.baseStrata.dim s = d - 1) :
    IsUnit (bdyWeight SA hv I R F s p) := by
  obtain ⟨t₀, h0, hd0, huniq⟩ :=
    chart_unique_top SA I p.1.val.val p.1.property hs hsB hsd
  have h' : s ≤ t₀ ∧ SA.baseStrata.dim t₀ = d := ⟨h0.le, hd0⟩
  have e : bdyWeight SA hv I R F s p =
      ((cc SA s t₀ : ℤ) : R) * bdyW1 SA hv I R F s t₀ p := by
    unfold bdyWeight
    refine Finset.sum_eq_single t₀ (fun t _ ht => ?_) (fun hn => absurd (Finset.mem_univ _) hn)
    have : ¬ (s ≤ t ∧ SA.baseStrata.dim t = d) := by
      rintro ⟨hst, htd⟩
      have hne : s ≠ t := by
        intro e
        rw [← e] at htd
        omega
      exact ht (huniq t (lt_of_le_of_ne hst hne))
    unfold bdyW1
    rw [dif_neg this, Pi.zero_apply, mul_zero]
  rw [e]
  refine IsUnit.mul ((cc_isUnit SA h0.le (by omega)).map (Int.castRingHom R)) ?_
  unfold bdyW1
  rw [dif_pos h']
  exact (frame_unit SA F t₀ h'.2 I _).map (Int.castRingHom R)

/-- The chain representing the boundary part of the image of the family. -/
def bdyChain (ω : GA.ObsLine SA.atlas.lab Finset.univ R)
    (w : ∀ s, (sliceC SA hv I R K s).X 0) (N : ℕ) :
    singularChain R (BoundarySliceSpace SA.atlas I) N :=
  ∑ s : {s : S // s ∈ SA.baseStrata.boundary ∧ SA.baseStrata.dim s = d - 1},
    push R N (sliceInclBdy SA hv I s.2.1)
      ((weightAt (bdyWeight SA hv I R F s.1) N).hom (zetaS SA hv I R K ω w s.1 N))

theorem bdyG_hom (s : S) (hs : s ∈ SA.baseStrata.boundary) (w : StratumWeight SA s)
    (hk : SA.baseStrata.dim s + 1 + 0 = d) (N : ℕ) (hi : sdeg SA s - (N:ℤ) = 0)
    (hN : (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) - (N:ℤ) = 0+1)
    (g : (sliceC SA hv I R K s).X 0) :
    ((boundarySliceChains SA.atlas R I K).extendXIso
        (ImplicitAtlas.chainIndex (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)))
        (i := N) (i' := 0+1) hN).hom.hom (bdyG SA hv I R K s hs w hk g) =
      ((slBdy SA hv I R K w hs).f N).hom (liftS SA hv I R K s N hi g) := by
  unfold bdyG liftS
  rw [regradeShift_eq _ _ _ _ _ _ N hi]
  exact extendXIso_inv_hom R _ _ _ _ _ _

theorem pr_bdyChain (ω : GA.ObsLine SA.atlas.lab Finset.univ R)
    (w : ∀ s, (sliceC SA hv I R K s).X 0) (N : ℕ)
    (hN : (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) - (N:ℤ) = 0+1) :
    pr R (boundarySliceSupport SA.atlas I K)ᶜ N (bdyChain SA hv I R K F ω w N) =
      ((evalChains SA.atlas.lab Finset.univ _ (boundarySliceChainAct SA.atlas R I K) ω).f N).hom
        (((boundarySliceChains SA.atlas R I K).extendXIso
          (ImplicitAtlas.chainIndex (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)))
          (i := N) (i' := 0+1) hN).hom.hom (∑ s, projA SA hv I R K F w s)) := by
  have hsum : ∑ s : S, projA SA hv I R K F w s =
      ∑ s : {s : S // s ∈ SA.baseStrata.boundary ∧ SA.baseStrata.dim s = d - 1},
        projA SA hv I R K F w s.1 := by
    have e : ∑ s ∈ Finset.univ.filter
          (fun s => s ∈ SA.baseStrata.boundary ∧ SA.baseStrata.dim s = d - 1),
          projA SA hv I R K F w s =
        ∑ s : {s : S // s ∈ SA.baseStrata.boundary ∧ SA.baseStrata.dim s = d - 1},
          projA SA hv I R K F w s.1 :=
      Finset.sum_subtype _ (by simp) _
    rw [← e, Finset.sum_filter_of_ne]
    intro s _ hs
    by_contra hc
    exact hs (dif_neg hc)
  unfold bdyChain
  rw [hsum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hi : sdeg SA s.1 - (N:ℤ) = 0 := by
    have := s.2.2
    unfold sdeg
    omega
  have eW : bdyWeight SA hv I R F s.1 =
      fun p => ∑ t : S, ((cc SA s.1 t : ℤ) : R) * bdyW1 SA hv I R F s.1 t p := rfl
  unfold projA
  rw [dif_pos s.2, eW, weightAt_sum_mul, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul, map_smul]
  split_ifs with h'
  · rw [map_smul, map_smul, bdyG_hom SA hv I R K s.1 s.2.1 _ _ N hi hN]
    refine congrArg _ ?_
    have e := ConcreteCategory.congr_hom (congrArg (fun g => g.f N)
      (ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.evalChains_fixedMap R
        SA.atlas.lab Finset.univ _ (sliceChainAct (closedAtlas SA hv s.1) R I (closedK SA K s.1))
        _ (boundarySliceChainAct SA.atlas R I K)
        (rawSliceBdy SA hv I R K
          (StratumWeight.restrict h'.1 (F.weight SA t h'.2 (lineGen SA t))) s.2.1)
        (rawSliceBdy_equivariant SA hv I R K
          (StratumWeight.restrict h'.1 (F.weight SA t h'.2 (lineGen SA t))) s.2.1) ω))
      (liftS SA hv I R K s.1 N hi (w s.1))
    refine Eq.trans ?_ e.symm
    change _ = ((rawSliceBdy SA hv I R K
      (StratumWeight.restrict h'.1 (F.weight SA t h'.2 (lineGen SA t))) s.2.1).f N).hom
        (etaS SA hv I R K ω s.1 N hi (w s.1))
    rw [← pr_zetaS SA hv I R K ω w s.1 N hi]
    unfold bdyW1 rawSliceBdy
    rw [dif_pos h']
    exact (weightedPush_pr R _ _ _ _ _ _ _ _).symm
  · rw [map_zero, map_zero]
    unfold bdyW1
    rw [dif_neg h', weightAt_zero, map_zero, map_zero, smul_zero]

set_option maxHeartbeats 8000000 in
include h in
/-- The boundary part of the image of a closed family is a relative cycle at every point of the
support. -/
theorem bdyChain_rel (hA : CoboundaryAnticommute SA) (hI : InteriorFacesCancel SA F)
    (ω : GA.ObsLine SA.atlas.lab Finset.univ R)
    (w : ∀ s, (sliceC SA hv I R K s).X 0)
    (hw : ∀ t, (sliceC SA hv I R K t).d 0 (0+1) (w t) +
      ∑ s, pC SA hv I R K s t 0 (0+1) rfl (w s) = 0)
    (N : ℕ) (hN : (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) - (N:ℤ) = 0+1)
    (q : BoundarySliceSpace SA.atlas I) (hq : q ∈ boundarySliceSupport SA.atlas I K) :
    Rel R ({q}ᶜ : Set (BoundarySliceSpace SA.atlas I)) N (bdyChain SA hv I R K F ω w N) := by
  rcases N with _ | M
  · exact rel_zero _ _
  have hM : (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) - (M:ℤ) = 0+1+1 := by
    push_cast at hN
    omega
  have hc := pr_bdyChain SA hv I R K F ω w (M+1) hN
  have hcyc := projG_cycle SA hv I R K h F hA hI w hw
  have h1 : (((HA.regradeFunctor R (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ))).obj
        (boundaryChains SA.atlas R I I K)).d (0+1) (0+1+1)).hom
      ((((HA.regradeFunctor R (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ))).map
        (boundarySliceChainMap SA.atlas R I K)).f (0+1)).hom
          (∑ s, projA SA hv I R K F w s)) = 0 := by
    have := congrArg Prod.fst ((partialAbs_d SA.atlas R I I K 0 _ _).symm.trans hcyc)
    exact neg_eq_zero.1 this
  set a := ((boundarySliceChains SA.atlas R I K).extendXIso
    (ImplicitAtlas.chainIndex (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)))
    (i := M+1) (i' := 0+1) hN).hom.hom (∑ s, projA SA hv I R K F w s) with ha
  rw [regrade_map_apply R (boundarySliceChainMap SA.atlas R I K) _ (M+1) (0+1) hN, ← ha,
    regrade_d_apply R (boundaryChains SA.atlas R I I K) _ (M+1) M (0+1) (0+1+1) hN hM,
    extendXIso_inv_hom R] at h1
  have h3 := congrArg (((boundaryChains SA.atlas R I I K).extendXIso
    (ImplicitAtlas.chainIndex (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)))
    (i := M) (i' := 0+1+1) hM).hom.hom) h1
  erw [extendXIso_inv_hom R, map_zero] at h3
  set evD := evalChains SA.atlas.lab Finset.univ
    (HA.singularPair R (boundarySupport SA.atlas I I K)ᶜ)
    (boundaryChainAct SA.atlas R I I K) ω with hevD
  set evB := evalChains SA.atlas.lab Finset.univ
    (HA.singularPair R (boundarySliceSupport SA.atlas I K)ᶜ)
    (boundarySliceChainAct SA.atlas R I K) ω with hevB
  have e2 : (evD.f (M+1)).hom (((boundarySliceChainMap SA.atlas R I K).f (M+1)).hom a) =
      ((boundarySliceRawMap SA.atlas R I K).f (M+1)).hom ((evB.f (M+1)).hom a) :=
    ConcreteCategory.congr_hom (congrArg (fun g => g.f (M+1))
      (ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.evalChains_fixedMap R
        SA.atlas.lab Finset.univ _ (boundarySliceChainAct SA.atlas R I K)
        _ (boundaryChainAct SA.atlas R I I K) (boundarySliceRawMap SA.atlas R I K)
        (boundarySliceRawMap_equivariant SA.atlas R I K) ω)) a
  have h4 : ((boundarySliceRawMap SA.atlas R I K).f M).hom
      (((HA.singularPair R (boundarySliceSupport SA.atlas I K)ᶜ).d (M+1) M).hom
        ((evB.f (M+1)).hom a)) = 0 := by
    have c1 := ConcreteCategory.congr_hom (evD.comm (M+1) M)
      (((boundarySliceChainMap SA.atlas R I K).f (M+1)).hom a)
    have c2 := ConcreteCategory.congr_hom ((boundarySliceRawMap SA.atlas R I K).comm (M+1) M)
      ((evB.f (M+1)).hom a)
    refine c2.symm.trans ?_
    refine (congrArg ((HA.singularPair R (boundarySupport SA.atlas I I K)ᶜ).d (M+1) M).hom
      e2.symm).trans ?_
    refine c1.trans ?_
    exact (congrArg (evD.f M).hom h3).trans (map_zero _)
  have h5 : ((HA.singularPair R (boundarySliceSupport SA.atlas I K)ᶜ).d (M+1) M).hom
      ((evB.f (M+1)).hom a) = 0 := by
    have inj : Function.Injective ((boundarySliceRawMap SA.atlas R I K).f M).hom :=
      pairMap_f_injective R (boundarySliceSupport SA.atlas I K)ᶜ (boundarySupport SA.atlas I I K)ᶜ
        (boundarySliceMap SA.atlas I) (fun _ hm h' => hm h') (boundarySliceMap_inj SA.atlas I)
        (fun _ hm => hm) M
    exact inj (h4.trans (map_zero _).symm)
  unfold ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel
  rw [ChainComplex.next_nat_succ]
  have tp : pr R ({q}ᶜ : Set (BoundarySliceSpace SA.atlas I)) (M+1)
        (bdyChain SA hv I R K F ω w (M+1)) =
      ((toPoint (R := R) (boundarySliceSupport SA.atlas I K) q hq).f (M+1)).hom
        (pr R (boundarySliceSupport SA.atlas I K)ᶜ (M+1)
          (bdyChain SA hv I R K F ω w (M+1))) := by
    unfold toPoint
    rw [pairMap_pr, push_id]
  rw [tp, hc]
  have cm := ConcreteCategory.congr_hom
    ((toPoint (R := R) (boundarySliceSupport SA.atlas I K) q hq).comm (M+1) M) ((evB.f (M+1)).hom a)
  refine cm.trans ?_
  exact (congrArg ((toPoint (R := R) (boundarySliceSupport SA.atlas I K) q hq).f M).hom h5).trans
    (map_zero _)

/-! ## The boundary case -/

set_option maxHeartbeats 8000000 in
include h in
/-- At a boundary point the comparison map hits a generator of the local cohomology. -/
theorem boundary_gen (hlo : GA.LocallyOrientable SA.atlas) (hA : CoboundaryAnticommute SA)
    (hI : InteriorFacesCancel SA F) (y : X) (hy : y ∈ SA.atlas.boundary) :
    ∃ a : (stratumTotal SA hv R h ⟨{y}, isCompact_singleton⟩ hA).homology 0,
      Gen (R := R) ((HomologicalComplex.homologyMap
        (stratumProjectionMap SA hv R h ⟨{y}, isCompact_singleton⟩ F hA hI) 0).hom a) := by
  let K0 : KSet X := ⟨{y}, isCompact_singleton⟩
  obtain ⟨O, e, he, ⟨ul⟩⟩ := orient_data SA.atlas h hlo
  obtain ⟨-, j0, hj0, -⟩ :=
    ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.proved X ι d SA.atlas R h O hlo ul e he
  obtain ⟨hZ, -, hint⟩ := hj0
  obtain ⟨I, z0, hz0, p⟩ := SA.atlas.cover y
  let y0 : SA.atlas.Regular I := ⟨z0, hz0⟩
  have hy0 : y0.val ∈ SA.atlas.charts.bd I :=
    (SA.atlas.compatible.2.2.2.2.2.2 ∅ I _ _ p).2 hy
  have hlev : SA.chartLevel I y0.val = SA.baseStrata.level y := level_of_base SA I y0.val y p
  let r : S := SA.baseStrata.level y
  have hrB : r ∈ SA.baseStrata.boundary := by
    have : y ∈ SA.baseStrata.level ⁻¹' SA.baseStrata.boundary := SA.agree.1.symm ▸ hy
    exact this
  -- the closed stratum of the point
  let yr : ↥(closedStratum SA.baseStrata r) := ⟨y, le_refl r⟩
  have hyr : yr ∉ (closedAtlas SA hv r).boundary := by
    change ¬ SA.chartLevel ∅ (SA.atlas.base y) < r
    rw [SA.agree.2.1]
    exact lt_irrefl _
  let y0r : (closedAtlas SA hv r).Regular I := ⟨⟨y0.val, le_of_eq hlev⟩, hz0⟩
  have pr' : GA.Foot (closedAtlas SA hv r).transitions ∅ I y0r.val
      ((closedAtlas SA hv r).base yr) := (foot_closed SA hv r ∅ I _ _).2 p
  have hlo_r : GA.LocallyOrientable (closedAtlas SA hv r) := closed_orientable SA hv hlo r
  obtain ⟨fw⟩ := ImplicitAtlas.Full.GA.Impl.LineRank.obs_rank R SA.atlas.lab I
  obtain ⟨fv⟩ := ImplicitAtlas.Full.GA.Impl.LineRank.obs_rank R SA.atlas.lab (Finset.univ \ I)
  have genw : Gen (R := R) (fw 1) := gen_map fw.toLinearMap fw.surjective gen_self
  have genv : Gen (R := R) (fv 1) := gen_map fv.toLinearMap fv.surjective gen_self
  let ω : GA.ObsLine SA.atlas.lab Finset.univ R := obsCross SA.atlas R ul I (fw 1) (fv 1)
  have hω : Gen (R := R) ω := by
    change Gen (R := R) (obsCross SA.atlas R ul I (fw 1) (fv 1))
    unfold obsCross
    exact gen_map (GA.obsDecomposition SA.atlas R ul I Finset.univ
        (Finset.subset_univ I)).symm.toLinearMap
      (GA.obsDecomposition SA.atlas R ul I Finset.univ (Finset.subset_univ I)).symm.surjective
      (gen_tmul genw genv)
  -- degrees
  let m : ℕ := GA.regDim (closedAtlas SA hv r) I + GA.dimE SA.atlas.lab (Finset.univ \ I)
  have h4 : GA.dimE SA.atlas.lab Finset.univ =
      GA.dimE SA.atlas.lab I + GA.dimE SA.atlas.lab (Finset.univ \ I) := by
    unfold GA.dimE
    rw [add_comm]
    exact (Finset.sum_sdiff (Finset.subset_univ I)).symm
  have regr : (GA.regDim (closedAtlas SA hv r) I : ℤ) =
      SA.baseStrata.dim r + (GA.dimE SA.atlas.lab I : ℤ) :=
    Int.toNat_of_nonneg ((closedAtlas SA hv r).regular_dimension I y0r.val y0r.property).1
  have regA : (GA.regDim SA.atlas I : ℤ) = d + (GA.dimE SA.atlas.lab I : ℤ) :=
    Int.toNat_of_nonneg (SA.atlas.regular_dimension I y0.val y0.property).1
  have hreg1 : 1 ≤ GA.regDim SA.atlas I := by
    have := (SA.atlas.regular_dimension I y0.val y0.property).2 hy0
    omega
  have hm0 : sdeg SA r - (m:ℤ) = 0 := by
    have hm : (m:ℤ) = (GA.regDim (closedAtlas SA hv r) I : ℤ) +
        (GA.dimE SA.atlas.lab (Finset.univ \ I) : ℤ) := Nat.cast_add _ _
    unfold sdeg
    omega
  -- the starting cycle
  have hK : closedK SA K0 r = ⟨{yr}, isCompact_singleton⟩ := by
    apply Subtype.ext
    ext x
    change x.val ∈ ({y} : Set X) ↔ x ∈ ({yr} : Set _)
    rw [Set.mem_singleton_iff, Set.mem_singleton_iff, Subtype.ext_iff]
  have start : ∃ zc : (sliceChains (closedAtlas SA hv r) R I (closedK SA K0 r)).cycles m,
      ∀ ζ : singularChain R (SliceSpace (closedAtlas SA hv r) I) m,
        pr R (sliceSupport (closedAtlas SA hv r) I (closedK SA K0 r))ᶜ m ζ =
          ((evalChains SA.atlas.lab Finset.univ _
              (sliceChainAct (closedAtlas SA hv r) R I (closedK SA K0 r)) ω).f m).hom
            (((sliceChains (closedAtlas SA hv r) R I (closedK SA K0 r)).iCycles m).hom zc) →
        Rel R ({(y0r, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ :
            Set (SliceSpace (closedAtlas SA hv r) I)) m ζ ∧
          Gen (R := R) (cl R ({(y0r, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ :
            Set (SliceSpace (closedAtlas SA hv r) I)) m ζ) := by
    rw [hK]
    exact start_gen (closedAtlas SA hv r) R h hlo_r I yr hyr y0r pr' ω hω
  obtain ⟨zc, hzc⟩ := start
  let wr : (sliceC SA hv I R K0 r).X 0 :=
    ((sliceChains (closedAtlas SA hv r) R I (closedK SA K0 r)).extendXIso
      (ImplicitAtlas.chainIndex (sdeg SA r)) (i := m) (i' := 0) hm0).inv.hom
      (((sliceChains (closedAtlas SA hv r) R I (closedK SA K0 r)).iCycles m).hom zc)
  have hwr : (sliceC SA hv I R K0 r).d 0 1 wr = 0 := regrade_cycle R _ _ m hm0 zc
  obtain ⟨w, hwr_eq, -, hw⟩ := slice_family SA hv I R hlo h hA y wr hwr
  obtain ⟨N, hNo, hNs, hNr⟩ := exists_relS_nhd SA hv I R K0 ω w hw
  -- the degrees of the boundary component
  let M : ℕ := GA.regDim SA.atlas I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I)
  have hMc : (M:ℤ) = (GA.regDim SA.atlas I : ℤ) - 1 +
      (GA.dimE SA.atlas.lab (Finset.univ \ I) : ℤ) := by
    show (((GA.regDim SA.atlas I - 1) + GA.dimE SA.atlas.lab (Finset.univ \ I) : ℕ) : ℤ) = _
    rw [Nat.cast_add, Nat.cast_sub hreg1, Nat.cast_one]
  have hM0 : (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) - (M:ℤ) = 0+1 := by omega
  have hN0 : (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) - ((M+1 : ℕ):ℤ) = 0 := by
    push_cast
    omega
  have hrd : SA.baseStrata.dim r ≤ d - 1 := chart_dim_bd SA I y0.val y0.property hlev hrB
  let n : ℕ := (d - 1 - SA.baseStrata.dim r).toNat
  have hn : (n:ℤ) = d - 1 - SA.baseStrata.dim r := Int.toNat_of_nonneg (by omega)
  have hmn : m + n = M := by
    have hm : (m:ℤ) = (GA.regDim (closedAtlas SA hv r) I : ℤ) +
        (GA.dimE SA.atlas.lab (Finset.univ \ I) : ℤ) := Nat.cast_add _ _
    have : ((m + n : ℕ) : ℤ) = (M : ℤ) := by
      rw [Nat.cast_add]
      omega
    exact_mod_cast this
  let y0b : GA.BoundaryRegular SA.atlas I := ⟨y0, hy0⟩
  have hq : (y0b, (0 : GA.E SA.atlas.lab (Finset.univ \ I))) ∈
      boundarySliceSupport SA.atlas I K0 :=
    boundarySlice_point_mem SA.atlas I K0 y rfl y0b p
  -- the chart of the boundary slice
  obtain ⟨ec, hec⟩ := ImplicitAtlas.Full.GA.Impl.LineRank.boundary_chart SA.atlas I y0 hy0
  obtain ⟨fE⟩ := obs_homeo SA.atlas.lab (Finset.univ \ I)
  obtain ⟨gE⟩ := eu_prod_homeo (GA.regDim SA.atlas I - 1)
    (GA.dimE SA.atlas.lab (Finset.univ \ I)) M rfl
  let chart : PartialHomeomorph (BoundarySliceSpace SA.atlas I) (EuclideanSpace ℝ (Fin M)) :=
    (ec.prod fE.toPartialHomeomorph).trans gE.toPartialHomeomorph
  have hchart : (y0b, (0 : GA.E SA.atlas.lab (Finset.univ \ I))) ∈ chart.source :=
    ⟨⟨hec, trivial⟩, trivial⟩
  -- the generator of the boundary slice homology
  have hrel := bdyChain_rel SA hv I R K0 h F hA hI ω w hw M hM0 (y0b, 0) hq
  have gencl : Gen (R := R) (cl R ({(y0b, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ :
      Set (BoundarySliceSpace SA.atlas I)) M (bdyChain SA hv I R K0 F ω w M)) := by
    refine gen_of_family R chart (y0b, 0) hchart
      (T := {s : S // s ∈ SA.baseStrata.boundary ∧ SA.baseStrata.dim s = d - 1})
      (fun s => slS SA hv I s.1) (fun s => sliceInclBdy SA hv I s.2.1)
      (fun s => (sliceInclBdy_isEmbedding SA hv I s.1 s.2.1).injective)
      M (fun s => zetaS SA hv I R K0 ω w s.1 M)
      (fun s => bdyWeight SA hv I R F s.1)
      (fun s => bdyWeight_lc SA hv I R F s.1) _ rfl hrel (fun V hV hyV => ?_)
    have hemb : IsEmbedding (boundarySliceIncl SA.atlas I) :=
      IsEmbedding.subtypeVal.prodMap IsEmbedding.id
    obtain ⟨V', hV', hVV⟩ := hemb.toIsInducing.isOpen_iff.1 hV
    let c := (cycleData SA hv I R K0 ω w N hNr).restrict
      (show V' ∩ N ⊆ N from Set.inter_subset_right)
    let p0 : slS SA hv I r := (y0r, 0)
    have hg : GenAt c r m p0 := by
      refine hzc (zetaS SA hv I R K0 ω w r m) ?_
      rw [pr_zetaS SA hv I R K0 ω w r m hm0]
      unfold etaS liftS
      rw [LinearMap.comp_apply, hwr_eq]
      exact congrArg _ (extendXIso_inv_hom R _ _ _ _ _ _)
    have habove : ∀ (s : S) (w' : slS SA hv I s), slev SA hv I s w' = s →
        s ∈ SA.baseStrata.boundary → SA.baseStrata.dim s < d - 1 →
        ∃ t : S, t ∈ SA.baseStrata.boundary ∧ s < t ∧
          SA.baseStrata.dim t = SA.baseStrata.dim s + 1 :=
      fun s w' hs hsB hlt => chart_above_bd I w'.1.val.val w'.1.property hs hsB hlt
    have hmemV : sliceInclTop SA hv I r p0 ∈ V' := by
      have : (y0b, (0 : GA.E SA.atlas.lab (Finset.univ \ I))) ∈
          boundarySliceIncl SA.atlas I ⁻¹' V' := by
        rw [hVV]
        exact hyV
      exact this
    obtain ⟨u, y1, hu, huB, hyN, hdu, hg1⟩ := walk (hV'.inter hNo) c
      (fun t => t ∈ SA.baseStrata.boundary) (d - 1) habove n r m p0 hlev hrB
      (show sliceInclTop SA hv I r p0 ∈ V' ∩ N from ⟨hmemV, hNs hq⟩)
      (by unfold sdeg at hm0; omega) (by omega) hg
    rw [hmn] at hg1
    have hjV : sliceInclBdy SA hv I huB y1 ∈ V := by
      rw [← hVV]
      exact hyN.1
    refine ⟨⟨u, huB, hdu⟩, y1, {p | u ≤ slev SA hv I u p}, hjV, isOpen_slev_ge SA hv I u u,
      le_of_eq hu.symm, bdy_isOpenEmbedding SA hv I u huB hdu y1 hu, ?_,
      bdyWeight_unit SA hv I R F u y1 hu huB hdu, hg1.1, hg1.2⟩
    rintro t ht ⟨p', hp'⟩
    have e1 : slev SA hv I t.1 p' = slev SA hv I u y1 :=
      congrArg (fun q : BoundarySliceSpace SA.atlas I => SA.chartLevel I q.1.val.val) hp'
    have hle : u ≤ t.1 := by
      have := slev_le SA hv I t.1 p'
      rwa [e1, hu] at this
    have hne : u ≠ t.1 := fun e => ht (Subtype.ext e.symm)
    have d1 := chart_dim_lt SA I y1.1.val.val y1.1.property hu (lt_of_le_of_ne hle hne)
    have d2 := t.2.2
    omega
  -- the cycles of the absolute diagonal vertex
  have hcyc := projG_cycle SA hv I R K0 h F hA hI w hw
  obtain ⟨zA, hzA⟩ := exists_cycle (R := R) (C := (partialAbs SA.atlas R I I).obj K0) 0
    (projG SA hv I R K0 h F w) hcyc
  set a := ((boundarySliceChains SA.atlas R I K0).extendXIso
    (ImplicitAtlas.chainIndex (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)))
    (i := M) (i' := 0+1) hM0).hom.hom (∑ s, projA SA hv I R K0 F w s) with ha
  set b := ((sliceChains SA.atlas R I K0).extendXIso
    (ImplicitAtlas.chainIndex (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)))
    (i := M+1) (i' := 0) hN0).hom.hom (∑ s, projB SA hv I R K0 F w s) with hb
  have htop : ((topToVertex SA I R K0).f 0).hom (∑ s, projB SA hv I R K0 F w s) =
      ((twistedChains SA.atlas R I I K0).extendXIso
        (ImplicitAtlas.chainIndex (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)))
        (i := M+1) (i' := 0) hN0).inv.hom (((sliceChainMap SA.atlas R I K0).f (M+1)).hom b) :=
    regrade_map_apply R (sliceChainMap SA.atlas R I K0) _ (M+1) 0 hN0 _
  have hbdy : ((bdyToVertex SA I R K0).f (0+1)).hom (∑ s, projA SA hv I R K0 F w s) =
      ((boundaryChains SA.atlas R I I K0).extendXIso
        (ImplicitAtlas.chainIndex (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)))
        (i := M) (i' := 0+1) hM0).inv.hom
          (((boundarySliceChainMap SA.atlas R I K0).f M).hom a) :=
    regrade_map_apply R (boundarySliceChainMap SA.atlas R I K0) _ M (0+1) hM0 _
  have hzA' : (((partialAbs SA.atlas R I I).obj K0).iCycles 0).hom zA =
      ((((boundaryChains SA.atlas R I I K0).extendXIso
          (ImplicitAtlas.chainIndex (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)))
          (i := M) (i' := 0+1) hM0).inv.hom
            (((boundarySliceChainMap SA.atlas R I K0).f M).hom a),
        ((twistedChains SA.atlas R I I K0).extendXIso
          (ImplicitAtlas.chainIndex (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)))
          (i := M+1) (i' := 0) hN0).inv.hom (((sliceChainMap SA.atlas R I K0).f (M+1)).hom b)) :
        ↥(((boundaryK SA.atlas R I I).obj K0).X (0 + 1)) ×
          ↥(((partialRel SA.atlas R I I).obj K0).X 0)) :=
    hzA.trans (Prod.ext hbdy htop)
  obtain ⟨ζ, hζ⟩ := lift_cycle (boundarySlicePair SA.atlas R I y0b) M
    (pr R ({(y0b, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ :
      Set (BoundarySliceSpace SA.atlas I)) M (bdyChain SA hv I R K0 F ω w M)) hrel
  have hζ' : ((boundarySlicePair SA.atlas R I y0b).iCycles M).hom ζ =
      ((evalChains SA.atlas.lab Finset.univ _ (boundarySliceChainAct SA.atlas R I K0) ω ≫
        toPoint (boundarySliceSupport SA.atlas I K0) (y0b, 0) hq).f M).hom a := by
    rw [hζ, HomologicalComplex.comp_f, ModuleCat.comp_apply]
    have tp : pr R ({(y0b, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ :
          Set (BoundarySliceSpace SA.atlas I)) M (bdyChain SA hv I R K0 F ω w M) =
        ((toPoint (R := R) (boundarySliceSupport SA.atlas I K0) (y0b, 0) hq).f M).hom
          (pr R (boundarySliceSupport SA.atlas I K0)ᶜ M (bdyChain SA hv I R K0 F ω w M)) := by
      unfold toPoint
      rw [pairMap_pr, push_id]
    rw [tp, pr_bdyChain SA hv I R K0 F ω w M hM0]
  have key := hint I K0 (M+1) M hN0 hM0 zA a b hzA' y rfl y0b p rfl (fw 1) (fv 1) ζ a
    HEq.rfl hζ'
  have gπ : Gen (R := R) (((boundarySlicePair SA.atlas R I y0b).homologyπ M).hom ζ) := by
    have e1 := chainClass_eq (boundarySlicePair SA.atlas R I y0b) M _ hrel ζ hζ
    rw [cl_of hrel] at gencl
    exact e1 ▸ gencl
  rw [key] at gπ
  -- descend to the orientation fibre
  obtain ⟨ec', hec'⟩ := ImplicitAtlas.Full.GA.Impl.LineRank.boundary_chart SA.atlas I y0 hy0
  haveI : T2Space (GA.BoundaryRegular SA.atlas I) := by
    have h0 : T2Space (SA.atlas.Regular I) :=
      inferInstanceAs (T2Space {p // p ∈ SA.atlas.charts.reg I})
    exact inferInstanceAs (T2Space {y : SA.atlas.Regular I // y.val ∈ SA.atlas.charts.bd I})
  haveI : T2Space (GA.E SA.atlas.lab (Finset.univ \ I)) := obs_t2 _ _
  have bij : Function.Bijective (HA.pointCross R ul.leibniz y0b
      (0 : GA.E SA.atlas.lab (Finset.univ \ I)) (GA.regDim SA.atlas I - 1)
      (GA.dimE SA.atlas.lab (Finset.univ \ I))) :=
    ImplicitAtlas.Full.HA.Impl.LocalCross.pointCrossLocalIso R ul.leibniz y0b
      (0 : GA.E SA.atlas.lab (Finset.univ \ I)) _ _ ec'
      fE.toPartialHomeomorph hec' trivial
  have g1 := gen_of_map (HA.pointCross R ul.leibniz y0b (0 : GA.E SA.atlas.lab (Finset.univ \ I))
    (GA.regDim SA.atlas I - 1) (GA.dimE SA.atlas.lab (Finset.univ \ I))) bij.1 gπ
  have g2 := gen_left_of_gen_tmul fv g1
  have g3 := gen_of_map _ ((ConcreteCategory.isIso_iff_bijective
    (eqToHom (GA.chartLine_of_bd SA.atlas I y0 hy0 R))).1 inferInstance).1 g2
  have g4 := gen_of_gen_apply fw _ g3
  have g5 := gen_of_map (e I y y0 p).toLinearMap (e I y y0 p).injective g4
  have g6 := gen_of_map _
    (ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.valueAt_bijective O y).1 g5
  have g7 := gen_of_map _ (hZ K0).1 g6
  -- the class of the stratified cycle
  obtain ⟨zx, hzx⟩ := exists_cycle (R := R) (C := stratumTotal SA hv R h K0 hA) 0
    (∑ s, liftT SA hv I R K0 h s 0 (w s)) (by
      rw [stratumTotal_d]
      exact stratumD_sum SA hv I R K0 h w hw)
  refine ⟨((stratumTotal SA hv R h K0 hA).homologyπ 0).hom zx, ?_⟩
  have h1 : (HomologicalComplex.cyclesMap (stratumProjectionMap SA hv R h K0 F hA hI) 0).hom zx =
      (HomologicalComplex.cyclesMap (HA.vertexIncl (absDiagram SA.atlas R h K0) I) 0).hom zA := by
    apply (ModuleCat.mono_iff_injective
      (((virtualAbs SA.atlas R h).obj K0).iCycles 0)).1 inferInstance
    have a1 := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (stratumProjectionMap SA hv R h K0 F hA hI) 0) zx
    have a2 := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (HA.vertexIncl (absDiagram SA.atlas R h K0) I) 0) zA
    refine a1.trans (Eq.trans ?_ a2.symm)
    change stratumProjection SA hv R h K0 F 0
        (((stratumTotal SA hv R h K0 hA).iCycles 0).hom zx) =
      HA.vertexInclAux (absDiagram SA.atlas R h K0) I 0
        ((((partialAbs SA.atlas R I I).obj K0).iCycles 0).hom zA)
    rw [hzx, hzA]
    exact stratumProjection_sum SA hv I R K0 h F w
  have b1 := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (stratumProjectionMap SA hv R h K0 F hA hI) 0) zx
  have b2 := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (HA.vertexIncl (absDiagram SA.atlas R h K0) I) 0) zA
  have e2 : (HomologicalComplex.homologyMap (stratumProjectionMap SA hv R h K0 F hA hI) 0).hom
        (((stratumTotal SA hv R h K0 hA).homologyπ 0).hom zx) =
      (HomologicalComplex.homologyMap (HA.vertexIncl (absDiagram SA.atlas R h K0) I) 0).hom
        ((((partialAbs SA.atlas R I I).obj K0).homologyπ 0).hom zA) := by
    refine b1.trans (Eq.trans ?_ b2.symm)
    exact congrArg (((virtualAbs SA.atlas R h).obj K0).homologyπ 0).hom h1
  rw [e2]
  exact g7

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
end
