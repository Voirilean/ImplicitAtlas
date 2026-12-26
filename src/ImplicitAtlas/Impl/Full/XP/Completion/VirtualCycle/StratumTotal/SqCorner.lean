import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.SqChain

/-!
# Generation at points of the lower strata of a closed stratum

At a point of `X_{< s₀}` the image of the stratified cycle built from the slice data generates
the local cohomology of the virtual fundamental cochains of `X_{≤ s₀}`.
-/

noncomputable section

open CategoryTheory TopologicalSpace Topology
open scoped TensorProduct Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.GA.Impl.ReliefStalk ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.StratumTotal ImplicitAtlas.Full.HA.PureGluingProof
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

theorem weightAt_const {R : Type} [CommRing R] {Y : Type} [TopologicalSpace Y] (a : R) (k : ℕ)
    (z : singularChain R Y k) : (weightAt (fun _ => a) k).hom z = a • z := by
  refine chain_induction R k
    (P := fun z => (weightAt (fun _ => a) k).hom z = a • z) ?_ ?_ ?_ z
  · simp only [map_zero, smul_zero]
  · intro x y hx hy
    simp only [map_add, hx, hy, smul_add]
  · intro σ r
    change (weightAt (fun _ => a) k).hom (Finsupp.single σ r) =
      a • (show singularChain R Y k from Finsupp.single σ r)
    refine (weightAt_single _ _ _ _).trans ?_
    change Finsupp.single σ (r * a) = a • Finsupp.single σ r
    rw [Finsupp.smul_single, smul_eq_mul, mul_comm]

theorem valueAt_bij_of_eq {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {R : Type} [CommRing R] (O : GA.OrientationSystem X R) (y : X) (K : KSet X)
    (hK : K = ⟨{y}, isCompact_singleton⟩) (hx : y ∈ K.1) :
    Function.Bijective (valueAt O ∅ K y hx).hom := by
  subst hK
  exact ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.valueAt_bijective O y

set_option maxHeartbeats 8000000 in
/-- A chain lifting a slice cochain which is closed in the boundary virtual cochains is a
relative cycle at every point of the support. -/
theorem rel_of_bdy_cycle {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (I : Finset ι) (K : KSet X) (ω : GA.ObsLine A.lab Finset.univ R) (N : ℕ)
    (hN : (d + (GA.dimE A.lab Finset.univ : ℤ)) - (N:ℤ) = 0+1)
    (b : ((HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).obj
      (boundarySliceChains A R I K)).X (0+1))
    (c : singularChain R (BoundarySliceSpace A I) N)
    (hc : pr R (boundarySliceSupport A I K)ᶜ N c =
      ((evalChains A.lab Finset.univ _ (boundarySliceChainAct A R I K) ω).f N).hom
        (((boundarySliceChains A R I K).extendXIso
          (ImplicitAtlas.chainIndex (d + (GA.dimE A.lab Finset.univ : ℤ)))
          (i := N) (i' := 0+1) hN).hom.hom b))
    (h1 : (((HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).obj
          (boundaryChains A R I I K)).d (0+1) (0+1+1)).hom
        ((((HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).map
          (boundarySliceChainMap A R I K)).f (0+1)).hom b) = 0)
    (q : BoundarySliceSpace A I) (hq : q ∈ boundarySliceSupport A I K) :
    Rel R ({q}ᶜ : Set (BoundarySliceSpace A I)) N c := by
  rcases N with _ | M
  · exact rel_zero _ _
  have hM : (d + (GA.dimE A.lab Finset.univ : ℤ)) - (M:ℤ) = 0+1+1 := by
    push_cast at hN
    omega
  set a := ((boundarySliceChains A R I K).extendXIso
    (ImplicitAtlas.chainIndex (d + (GA.dimE A.lab Finset.univ : ℤ)))
    (i := M+1) (i' := 0+1) hN).hom.hom b with ha
  rw [regrade_map_apply R (boundarySliceChainMap A R I K) _ (M+1) (0+1) hN, ← ha,
    regrade_d_apply R (boundaryChains A R I I K) _ (M+1) M (0+1) (0+1+1) hN hM,
    extendXIso_inv_hom R] at h1
  have h3 := congrArg (((boundaryChains A R I I K).extendXIso
    (ImplicitAtlas.chainIndex (d + (GA.dimE A.lab Finset.univ : ℤ)))
    (i := M) (i' := 0+1+1) hM).hom.hom) h1
  erw [extendXIso_inv_hom R, map_zero] at h3
  set evD := evalChains A.lab Finset.univ
    (HA.singularPair R (boundarySupport A I I K)ᶜ)
    (boundaryChainAct A R I I K) ω with hevD
  set evB := evalChains A.lab Finset.univ
    (HA.singularPair R (boundarySliceSupport A I K)ᶜ)
    (boundarySliceChainAct A R I K) ω with hevB
  have e2 : (evD.f (M+1)).hom (((boundarySliceChainMap A R I K).f (M+1)).hom a) =
      ((boundarySliceRawMap A R I K).f (M+1)).hom ((evB.f (M+1)).hom a) :=
    ConcreteCategory.congr_hom (congrArg (fun g => g.f (M+1))
      (ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.evalChains_fixedMap R
        A.lab Finset.univ _ (boundarySliceChainAct A R I K)
        _ (boundaryChainAct A R I I K) (boundarySliceRawMap A R I K)
        (boundarySliceRawMap_equivariant A R I K) ω)) a
  have h4 : ((boundarySliceRawMap A R I K).f M).hom
      (((HA.singularPair R (boundarySliceSupport A I K)ᶜ).d (M+1) M).hom
        ((evB.f (M+1)).hom a)) = 0 := by
    have c1 := ConcreteCategory.congr_hom (evD.comm (M+1) M)
      (((boundarySliceChainMap A R I K).f (M+1)).hom a)
    have c2 := ConcreteCategory.congr_hom ((boundarySliceRawMap A R I K).comm (M+1) M)
      ((evB.f (M+1)).hom a)
    refine c2.symm.trans ?_
    refine (congrArg ((HA.singularPair R (boundarySupport A I I K)ᶜ).d (M+1) M).hom
      e2.symm).trans ?_
    refine c1.trans ?_
    exact (congrArg (evD.f M).hom h3).trans (map_zero _)
  have h5 : ((HA.singularPair R (boundarySliceSupport A I K)ᶜ).d (M+1) M).hom
      ((evB.f (M+1)).hom a) = 0 := by
    have inj : Function.Injective ((boundarySliceRawMap A R I K).f M).hom :=
      pairMap_f_injective R (boundarySliceSupport A I K)ᶜ (boundarySupport A I I K)ᶜ
        (boundarySliceMap A I) (fun _ hm h' => hm h') (boundarySliceMap_inj A I)
        (fun _ hm => hm) M
    exact inj (h4.trans (map_zero _).symm)
  unfold ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel
  rw [ChainComplex.next_nat_succ]
  have tp : pr R ({q}ᶜ : Set (BoundarySliceSpace A I)) (M+1) c =
      ((toPoint (R := R) (boundarySliceSupport A I K) q hq).f (M+1)).hom
        (pr R (boundarySliceSupport A I K)ᶜ (M+1) c) := by
    unfold toPoint
    rw [pairMap_pr, push_id]
  rw [tp, hc]
  have cm := ConcreteCategory.congr_hom
    ((toPoint (R := R) (boundarySliceSupport A I K) q hq).comm (M+1) M) ((evB.f (M+1)).hom a)
  refine cm.trans ?_
  exact (congrArg ((toPoint (R := R) (boundarySliceSupport A I K) q hq).f M).hom h5).trans
    (map_zero _)

variable {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
  (hv : ClosedStratumValid SA) (R : Type) [CommRing R] (h : GA.UnitsAt SA.atlas.lab R)

/-! ## Embeddings of the slices of the faces -/

section Emb
variable (I : Finset ι) (s₀ : S)

theorem sliceBdyS_isEmbedding {t : S} (hts : t < s₀) :
    IsEmbedding (sliceBdyS SA hv I s₀ hts) := by
  refine IsEmbedding.of_comp (g := fun b => sliceInclTop SA hv I s₀
      (boundarySliceIncl (closedAtlas SA hv s₀) I b))
    (sliceBdyS SA hv I s₀ hts).continuous
    ((sliceInclTop SA hv I s₀).continuous.comp
      (boundarySliceIncl (closedAtlas SA hv s₀) I).continuous) ?_
  exact sliceInclTop_isEmbedding SA hv I t

theorem sliceBdyS_isOpenEmbedding {t : S} (hts : t < s₀)
    (htd : SA.baseStrata.dim s₀ = SA.baseStrata.dim t + 1)
    (p0 : slS SA hv I t) (hp0 : slev SA hv I t p0 = t) :
    IsOpenEmbedding (fun p : {p : slS SA hv I t | t ≤ slev SA hv I t p} =>
      sliceBdyS SA hv I s₀ hts p.1) := by
  refine ⟨(sliceBdyS_isEmbedding SA hv I s₀ hts).comp IsEmbedding.subtypeVal, ?_⟩
  have e : Set.range (fun p : {p : slS SA hv I t | t ≤ slev SA hv I t p} =>
      sliceBdyS SA hv I s₀ hts p.1) =
      {q : BoundarySliceSpace (closedAtlas SA hv s₀) I |
        t ≤ SA.chartLevel I q.1.val.val.val} := by
    ext q
    constructor
    · rintro ⟨p, rfl⟩
      exact p.2
    · intro hq
      have hlt : SA.chartLevel I q.1.val.val.val < s₀ := q.1.property
      have hle : SA.chartLevel I q.1.val.val.val ≤ t := by
        refine le_of_eq (eq_of_le_of_not_lt hq fun h' => ?_).symm
        have d1 := chart_dim_lt SA I p0.1.val.val p0.1.property hp0 h'
        have d2 := chart_dim_lt SA I q.1.val.val.val q.1.val.property rfl hlt
        omega
      let p : slS SA hv I t := (⟨⟨q.1.val.val.val, hle⟩, q.1.val.property⟩, q.2)
      exact ⟨⟨p, show t ≤ SA.chartLevel I q.1.val.val.val from hq⟩, rfl⟩
  rw [e]
  exact (SA.chart_lsc I t).preimage
    (continuous_subtype_val.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_fst)))

end Emb

/-! ## The image of the family is closed -/

theorem pairS_cycle (I : Finset ι) (K : KSet X) (s₀ : S) (hA : CoboundaryAnticommute SA)
    (lam : (SA.orientData.line s₀).carrier ≃ₗ[ℤ] ℤ)
    (w : ∀ s, (sliceC SA hv I R K s).X 0)
    (hw : ∀ t, (sliceC SA hv I R K t).d 0 (0+1) (w t) +
      ∑ s, pC SA hv I R K s t 0 (0+1) rfl (w s) = 0) :
    (((partialAbs (closedAtlas SA hv s₀) R I I).obj (closedK SA K s₀)).d 0 (0+1)).hom
      (pairS SA hv I R K h s₀ w) = 0 := by
  set x := ∑ t, liftT SA hv I R K h t 0 (w t) with hxdef
  have hx : ((stratumTotal SA hv R h K hA).d 0 (0+1)).hom x = 0 := by
    rw [stratumTotal_d]
    exact stratumD_sum SA hv I R K h w hw
  have c := ConcreteCategory.congr_hom ((gHom SA hv R h K s₀ lam hA).comm 0 (0+1)) x
  change (((virtualAbs (closedAtlas SA hv s₀) R h).obj (closedK SA K s₀)).d 0 (0+1)).hom
    (((gHom SA hv R h K s₀ lam hA).f 0).hom x) =
    ((gHom SA hv R h K s₀ lam hA).f (0+1)).hom
      (((stratumTotal SA hv R h K hA).d 0 (0+1)).hom x) at c
  rw [hx, map_zero] at c
  change (((virtualAbs (closedAtlas SA hv s₀) R h).obj (closedK SA K s₀)).d 0 (0+1)).hom
    (gMap SA hv R h K s₀ lam 0 x) = 0 at c
  rw [hxdef, gMap_sum, map_smul, (lamUnit_isUnit SA R s₀ lam).smul_eq_zero] at c
  have n := ConcreteCategory.congr_hom ((HA.vertexIncl
    (absDiagram (closedAtlas SA hv s₀) R h (closedK SA K s₀)) I).comm 0 (0+1))
    (pairS SA hv I R K h s₀ w)
  change (((virtualAbs (closedAtlas SA hv s₀) R h).obj (closedK SA K s₀)).d 0 (0+1)).hom
      (((HA.vertexIncl (absDiagram (closedAtlas SA hv s₀) R h (closedK SA K s₀)) I).f 0).hom
        (pairS SA hv I R K h s₀ w)) =
    ((HA.vertexIncl (absDiagram (closedAtlas SA hv s₀) R h (closedK SA K s₀)) I).f (0+1)).hom
      ((((partialAbs (closedAtlas SA hv s₀) R I I).obj (closedK SA K s₀)).d 0 (0+1)).hom
        (pairS SA hv I R K h s₀ w)) at n
  apply vertexInclAux_injective
    (absDiagram (closedAtlas SA hv s₀) R h (closedK SA K s₀)) I (0+1)
  rw [map_zero]
  exact n.symm.trans c

/-! ## The corner case -/

set_option maxHeartbeats 8000000 in
include h in
/-- At a point of a lower stratum the comparison map hits a generator of the local
cohomology of `X_{≤ s₀}`. -/
theorem corner_gen (s₀ : S) (hlo : GA.LocallyOrientable SA.atlas)
    (hA : CoboundaryAnticommute SA)
    (lam : (SA.orientData.line s₀).carrier ≃ₗ[ℤ] ℤ) (y : X)
    (hlt : SA.baseStrata.level y < s₀) :
    ∃ a : (stratumTotal SA hv R h ⟨{y}, isCompact_singleton⟩ hA).homology 0,
      Gen (R := R) ((HomologicalComplex.homologyMap
        (gHom SA hv R h ⟨{y}, isCompact_singleton⟩ s₀ lam hA) 0).hom a) := by
  let K0 : KSet X := ⟨{y}, isCompact_singleton⟩
  have hlo_s : GA.LocallyOrientable (closedAtlas SA hv s₀) := closed_orientable SA hv hlo s₀
  obtain ⟨O, e, he, ⟨ul⟩⟩ := orient_data (closedAtlas SA hv s₀) h hlo_s
  obtain ⟨-, j0, hj0, -⟩ :=
    ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.proved _ ι _ (closedAtlas SA hv s₀) R h O
      hlo_s ul e he
  obtain ⟨hZ, -, hint⟩ := hj0
  obtain ⟨I, z0, hz0, p⟩ := SA.atlas.cover y
  let r : S := SA.baseStrata.level y
  have hlev : SA.chartLevel I z0 = r := level_of_base SA I z0 y p
  have hz0s : SA.chartLevel I z0 < s₀ := by rw [hlev]; exact hlt
  let y0s : (closedAtlas SA hv s₀).Regular I := ⟨⟨z0, hz0s.le⟩, hz0⟩
  have hy0s : y0s.val ∈ (closedAtlas SA hv s₀).charts.bd I := hz0s
  let ys : ↥(closedStratum SA.baseStrata s₀) := ⟨y, hlt.le⟩
  have ps : GA.Foot (closedAtlas SA hv s₀).transitions ∅ I y0s.val
      ((closedAtlas SA hv s₀).base ys) := (foot_closed SA hv s₀ ∅ I _ _).2 p
  -- the closed stratum of the point
  let yr : ↥(closedStratum SA.baseStrata r) := ⟨y, le_refl r⟩
  have hyr : yr ∉ (closedAtlas SA hv r).boundary := by
    change ¬ SA.chartLevel ∅ (SA.atlas.base y) < r
    rw [SA.agree.2.1]
    exact lt_irrefl _
  let y0r : (closedAtlas SA hv r).Regular I := ⟨⟨z0, le_of_eq hlev⟩, hz0⟩
  have pr' : GA.Foot (closedAtlas SA hv r).transitions ∅ I y0r.val
      ((closedAtlas SA hv r).base yr) := (foot_closed SA hv r ∅ I _ _).2 p
  have hlo_r : GA.LocallyOrientable (closedAtlas SA hv r) := closed_orientable SA hv hlo r
  obtain ⟨fw⟩ := ImplicitAtlas.Full.GA.Impl.LineRank.obs_rank R SA.atlas.lab I
  obtain ⟨fv⟩ := ImplicitAtlas.Full.GA.Impl.LineRank.obs_rank R SA.atlas.lab (Finset.univ \ I)
  have genw : Gen (R := R) (fw 1) := gen_map fw.toLinearMap fw.surjective gen_self
  have genv : Gen (R := R) (fv 1) := gen_map fv.toLinearMap fv.surjective gen_self
  let ω : GA.ObsLine SA.atlas.lab Finset.univ R :=
    obsCross (closedAtlas SA hv s₀) R ul I (fw 1) (fv 1)
  have hω : Gen (R := R) ω := by
    change Gen (R := R) (obsCross (closedAtlas SA hv s₀) R ul I (fw 1) (fv 1))
    unfold obsCross
    exact gen_map (GA.obsDecomposition (closedAtlas SA hv s₀) R ul I Finset.univ
        (Finset.subset_univ I)).symm.toLinearMap
      (GA.obsDecomposition (closedAtlas SA hv s₀) R ul I Finset.univ
        (Finset.subset_univ I)).symm.surjective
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
  have regs : (GA.regDim (closedAtlas SA hv s₀) I : ℤ) =
      SA.baseStrata.dim s₀ + (GA.dimE SA.atlas.lab I : ℤ) :=
    Int.toNat_of_nonneg ((closedAtlas SA hv s₀).regular_dimension I y0s.val y0s.property).1
  have hreg1 : 1 ≤ GA.regDim (closedAtlas SA hv s₀) I := by
    have : 0 < SA.baseStrata.dim s₀ + (GA.dimE SA.atlas.lab I : ℤ) :=
      ((closedAtlas SA hv s₀).regular_dimension I y0s.val y0s.property).2 hy0s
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
        ImplicitAtlas.Full.GA.Impl.ReliefStalk.pr R
            (sliceSupport (closedAtlas SA hv r) I (closedK SA K0 r))ᶜ m ζ =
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
  let M : ℕ := GA.regDim (closedAtlas SA hv s₀) I - 1 +
    GA.dimE SA.atlas.lab (Finset.univ \ I)
  have hMc : (M:ℤ) = (GA.regDim (closedAtlas SA hv s₀) I : ℤ) - 1 +
      (GA.dimE SA.atlas.lab (Finset.univ \ I) : ℤ) := by
    show (((GA.regDim (closedAtlas SA hv s₀) I - 1) +
      GA.dimE SA.atlas.lab (Finset.univ \ I) : ℕ) : ℤ) = _
    rw [Nat.cast_add, Nat.cast_sub hreg1, Nat.cast_one]
  have hM0 : (SA.baseStrata.dim s₀ + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) - (M:ℤ) = 0+1 := by
    omega
  have hN0 : (SA.baseStrata.dim s₀ + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) -
      ((M+1 : ℕ):ℤ) = 0 := by
    push_cast
    omega
  have hrs : SA.baseStrata.dim r < SA.baseStrata.dim s₀ :=
    chart_dim_lt SA I z0 hz0 hlev hlt
  let n : ℕ := (SA.baseStrata.dim s₀ - 1 - SA.baseStrata.dim r).toNat
  have hn : (n:ℤ) = SA.baseStrata.dim s₀ - 1 - SA.baseStrata.dim r :=
    Int.toNat_of_nonneg (by omega)
  have hmn : m + n = M := by
    have hm : (m:ℤ) = (GA.regDim (closedAtlas SA hv r) I : ℤ) +
        (GA.dimE SA.atlas.lab (Finset.univ \ I) : ℤ) := Nat.cast_add _ _
    have : ((m + n : ℕ) : ℤ) = (M : ℤ) := by
      rw [Nat.cast_add]
      omega
    exact_mod_cast this
  let y0b : GA.BoundaryRegular (closedAtlas SA hv s₀) I := ⟨y0s, hy0s⟩
  have hq : (y0b, (0 : GA.E SA.atlas.lab (Finset.univ \ I))) ∈
      boundarySliceSupport (closedAtlas SA hv s₀) I (closedK SA K0 s₀) :=
    boundarySlice_point_mem (closedAtlas SA hv s₀) I (closedK SA K0 s₀) ys rfl y0b ps
  -- the chart of the boundary slice
  obtain ⟨ec, hec⟩ :=
    ImplicitAtlas.Full.GA.Impl.LineRank.boundary_chart (closedAtlas SA hv s₀) I y0s hy0s
  obtain ⟨fE⟩ := obs_homeo SA.atlas.lab (Finset.univ \ I)
  obtain ⟨gE⟩ := eu_prod_homeo (GA.regDim (closedAtlas SA hv s₀) I - 1)
    (GA.dimE SA.atlas.lab (Finset.univ \ I)) M rfl
  let chart : PartialHomeomorph (BoundarySliceSpace (closedAtlas SA hv s₀) I)
      (EuclideanSpace ℝ (Fin M)) :=
    (ec.prod fE.toPartialHomeomorph).trans gE.toPartialHomeomorph
  have hchart : (y0b, (0 : GA.E SA.atlas.lab (Finset.univ \ I))) ∈ chart.source :=
    ⟨⟨hec, trivial⟩, trivial⟩
  -- the generator of the boundary slice homology
  have hcyc := pairS_cycle SA hv R h I K0 s₀ hA lam w hw
  have h1cyc : (((boundaryK (closedAtlas SA hv s₀) R I I).obj (closedK SA K0 s₀)).d
        (0+1) (0+1+1)).hom
      ((bdyToVertexS SA hv I R K0 s₀).f (0+1) (projAS SA hv I R K0 s₀ w)) = 0 := by
    have := congrArg Prod.fst ((partialAbs_d (closedAtlas SA hv s₀) R I I (closedK SA K0 s₀) 0
      _ _).symm.trans hcyc)
    exact neg_eq_zero.1 this
  have hrel := rel_of_bdy_cycle (closedAtlas SA hv s₀) R I (closedK SA K0 s₀) ω M hM0
    (projAS SA hv I R K0 s₀ w) (bdyChainS SA hv I R K0 s₀ ω w M)
    (pr_bdyChainS SA hv I R K0 s₀ ω w M hM0) h1cyc (y0b, 0) hq
  have hltT : ∀ t : {t : S // t ≤ s₀ ∧ SA.baseStrata.dim s₀ = SA.baseStrata.dim t + 1},
      t.1 < s₀ := fun t => lt_of_le_of_ne t.2.1 (by
    intro e
    have h2 := t.2.2
    rw [e] at h2
    omega)
  have hsum : bdyChainS SA hv I R K0 s₀ ω w M =
      ∑ t : {t : S // t ≤ s₀ ∧ SA.baseStrata.dim s₀ = SA.baseStrata.dim t + 1},
        push R M (sliceBdyS SA hv I s₀ (hltT t))
          ((weightAt (fun _ => ((cc SA t.1 s₀ : ℤ) : R)) M).hom
            (zetaS SA hv I R K0 ω w t.1 M)) := by
    unfold bdyChainS
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [weightAt_const, map_smul]
  haveI : T2Space (BoundarySliceSpace (closedAtlas SA hv s₀) I) := by
    have h0 : T2Space ((closedAtlas SA hv s₀).Regular I) :=
      inferInstanceAs (T2Space {p // p ∈ (closedAtlas SA hv s₀).charts.reg I})
    have h1 : T2Space (GA.BoundaryRegular (closedAtlas SA hv s₀) I) :=
      inferInstanceAs (T2Space {y : (closedAtlas SA hv s₀).Regular I //
        y.val ∈ (closedAtlas SA hv s₀).charts.bd I})
    have h2 : T2Space (GA.E SA.atlas.lab (Finset.univ \ I)) := obs_t2 _ _
    exact @Prod.t2Space _ _ _ h1 _ h2
  have gencl : Gen (R := R) (cl R ({(y0b, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ :
      Set (BoundarySliceSpace (closedAtlas SA hv s₀) I)) M
      (bdyChainS SA hv I R K0 s₀ ω w M)) := by
    refine gen_of_family R chart (y0b, 0) hchart
      (T := {t : S // t ≤ s₀ ∧ SA.baseStrata.dim s₀ = SA.baseStrata.dim t + 1})
      (fun t => slS SA hv I t.1) (fun t => sliceBdyS SA hv I s₀ (hltT t))
      (fun t => (sliceBdyS_isEmbedding SA hv I s₀ (hltT t)).injective)
      M (fun t => zetaS SA hv I R K0 ω w t.1 M)
      (fun t _ => ((cc SA t.1 s₀ : ℤ) : R))
      (fun t => IsLocallyConstant.const _) _ hsum hrel (fun V hV hyV => ?_)
    have e1 : IsEmbedding (fun b : GA.BoundaryRegular (closedAtlas SA hv s₀) I =>
        (⟨b.val.val.val, b.val.property⟩ : SA.atlas.Regular I)) := by
      refine IsEmbedding.codRestrict ?_ _ _
      exact (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal
    have hemb := e1.prodMap (IsEmbedding.id (X := GA.E SA.atlas.lab (Finset.univ \ I)))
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
    have habove : ∀ (s : S) (w' : slS SA hv I s), slev SA hv I s w' = s → s < s₀ →
        SA.baseStrata.dim s < SA.baseStrata.dim s₀ - 1 →
        ∃ t : S, t < s₀ ∧ s < t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1 :=
      fun s w' hs hss hlt' =>
        chart_above_closed SA I w'.1.val.val w'.1.property hs hss hlt'
    have hmemV : sliceInclTop SA hv I r p0 ∈ V' := by
      have : (y0b, (0 : GA.E SA.atlas.lab (Finset.univ \ I))) ∈
          Prod.map (fun b : GA.BoundaryRegular (closedAtlas SA hv s₀) I =>
            (⟨b.val.val.val, b.val.property⟩ : SA.atlas.Regular I)) id ⁻¹' V' := by
        rw [hVV]
        exact hyV
      exact this
    have hNmem : sliceInclTop SA hv I r p0 ∈ N :=
      hNs (slice_point_mem SA.atlas I K0 y rfl ⟨z0, hz0⟩ p)
    obtain ⟨u, y1, hu, hus, hyN, hdu, hg1⟩ := walk (hV'.inter hNo) c
      (fun t => t < s₀) (SA.baseStrata.dim s₀ - 1) habove n r m p0 hlev hlt
      (show sliceInclTop SA hv I r p0 ∈ V' ∩ N from ⟨hmemV, hNmem⟩)
      (by unfold sdeg at hm0; omega) (by omega) hg
    rw [hmn] at hg1
    have huT : u ≤ s₀ ∧ SA.baseStrata.dim s₀ = SA.baseStrata.dim u + 1 := ⟨hus.le, by omega⟩
    have hjV : sliceBdyS SA hv I s₀ hus y1 ∈ V := by
      rw [← hVV]
      exact hyN.1
    refine ⟨⟨u, huT⟩, y1, {p | u ≤ slev SA hv I u p}, hjV, isOpen_slev_ge SA hv I u u,
      le_of_eq hu.symm, sliceBdyS_isOpenEmbedding SA hv I s₀ hus huT.2 y1 hu, ?_,
      (cc_isUnit SA hus.le huT.2).map (Int.castRingHom R), hg1.1, hg1.2⟩
    rintro t ht ⟨p', hp'⟩
    have e1' : slev SA hv I t.1 p' = slev SA hv I u y1 :=
      congrArg (fun q : BoundarySliceSpace (closedAtlas SA hv s₀) I =>
        SA.chartLevel I q.1.val.val.val) hp'
    have hle : u ≤ t.1 := by
      have := slev_le SA hv I t.1 p'
      rwa [e1', hu] at this
    have hne : u ≠ t.1 := fun e => ht (Subtype.ext e.symm)
    have d1 := chart_dim_lt SA I y1.1.val.val y1.1.property hu (lt_of_le_of_ne hle hne)
    have d2 := t.2.2
    omega
  -- the cycles of the absolute diagonal vertex
  obtain ⟨zA, hzA⟩ := exists_cycle (R := R)
    (C := (partialAbs (closedAtlas SA hv s₀) R I I).obj (closedK SA K0 s₀)) 0
    (pairS SA hv I R K0 h s₀ w) hcyc
  set a := ((boundarySliceChains (closedAtlas SA hv s₀) R I (closedK SA K0 s₀)).extendXIso
    (ImplicitAtlas.chainIndex
      (SA.baseStrata.dim s₀ + (GA.dimE SA.atlas.lab Finset.univ : ℤ)))
    (i := M) (i' := 0+1) hM0).hom.hom (projAS SA hv I R K0 s₀ w) with ha
  set b := ((sliceChains (closedAtlas SA hv s₀) R I (closedK SA K0 s₀)).extendXIso
    (ImplicitAtlas.chainIndex
      (SA.baseStrata.dim s₀ + (GA.dimE SA.atlas.lab Finset.univ : ℤ)))
    (i := M+1) (i' := 0) hN0).hom.hom (w s₀) with hb
  have htop : ((sliceToVertex SA hv I R K0 s₀).f 0).hom (w s₀) =
      ((twistedChains (closedAtlas SA hv s₀) R I I (closedK SA K0 s₀)).extendXIso
        (ImplicitAtlas.chainIndex
          (SA.baseStrata.dim s₀ + (GA.dimE SA.atlas.lab Finset.univ : ℤ)))
        (i := M+1) (i' := 0) hN0).inv.hom
          (((sliceChainMap (closedAtlas SA hv s₀) R I (closedK SA K0 s₀)).f (M+1)).hom b) :=
    regrade_map_apply R (sliceChainMap (closedAtlas SA hv s₀) R I (closedK SA K0 s₀)) _
      (M+1) 0 hN0 _
  have hbdy : ((bdyToVertexS SA hv I R K0 s₀).f (0+1)).hom (projAS SA hv I R K0 s₀ w) =
      ((boundaryChains (closedAtlas SA hv s₀) R I I (closedK SA K0 s₀)).extendXIso
        (ImplicitAtlas.chainIndex
          (SA.baseStrata.dim s₀ + (GA.dimE SA.atlas.lab Finset.univ : ℤ)))
        (i := M) (i' := 0+1) hM0).inv.hom
          (((boundarySliceChainMap (closedAtlas SA hv s₀) R I (closedK SA K0 s₀)).f M).hom a) :=
    regrade_map_apply R (boundarySliceChainMap (closedAtlas SA hv s₀) R I (closedK SA K0 s₀)) _
      M (0+1) hM0 _
  have hzA' : (((partialAbs (closedAtlas SA hv s₀) R I I).obj (closedK SA K0 s₀)).iCycles 0).hom
        zA =
      ((((boundaryChains (closedAtlas SA hv s₀) R I I (closedK SA K0 s₀)).extendXIso
          (ImplicitAtlas.chainIndex
            (SA.baseStrata.dim s₀ + (GA.dimE SA.atlas.lab Finset.univ : ℤ)))
          (i := M) (i' := 0+1) hM0).inv.hom
            (((boundarySliceChainMap (closedAtlas SA hv s₀) R I (closedK SA K0 s₀)).f M).hom a),
        ((twistedChains (closedAtlas SA hv s₀) R I I (closedK SA K0 s₀)).extendXIso
          (ImplicitAtlas.chainIndex
            (SA.baseStrata.dim s₀ + (GA.dimE SA.atlas.lab Finset.univ : ℤ)))
          (i := M+1) (i' := 0) hN0).inv.hom
            (((sliceChainMap (closedAtlas SA hv s₀) R I (closedK SA K0 s₀)).f (M+1)).hom b)) :
        ↥(((boundaryK (closedAtlas SA hv s₀) R I I).obj (closedK SA K0 s₀)).X (0 + 1)) ×
          ↥(((partialRel (closedAtlas SA hv s₀) R I I).obj (closedK SA K0 s₀)).X 0)) :=
    hzA.trans (Prod.ext hbdy htop)
  obtain ⟨ζ, hζ⟩ := lift_cycle (boundarySlicePair (closedAtlas SA hv s₀) R I y0b) M
    (ImplicitAtlas.Full.GA.Impl.ReliefStalk.pr R
      ({(y0b, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ :
        Set (BoundarySliceSpace (closedAtlas SA hv s₀) I)) M
      (bdyChainS SA hv I R K0 s₀ ω w M)) hrel
  have hζ' : ((boundarySlicePair (closedAtlas SA hv s₀) R I y0b).iCycles M).hom ζ =
      ((evalChains SA.atlas.lab Finset.univ _
          (boundarySliceChainAct (closedAtlas SA hv s₀) R I (closedK SA K0 s₀)) ω ≫
        toPoint (boundarySliceSupport (closedAtlas SA hv s₀) I (closedK SA K0 s₀))
          (y0b, 0) hq).f M).hom a := by
    rw [hζ, HomologicalComplex.comp_f, ModuleCat.comp_apply]
    have tp : ImplicitAtlas.Full.GA.Impl.ReliefStalk.pr R
          ({(y0b, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ :
          Set (BoundarySliceSpace (closedAtlas SA hv s₀) I)) M
          (bdyChainS SA hv I R K0 s₀ ω w M) =
        ((toPoint (R := R) (boundarySliceSupport (closedAtlas SA hv s₀) I (closedK SA K0 s₀))
          (y0b, 0) hq).f M).hom
          (ImplicitAtlas.Full.GA.Impl.ReliefStalk.pr R
            (boundarySliceSupport (closedAtlas SA hv s₀) I (closedK SA K0 s₀))ᶜ M
            (bdyChainS SA hv I R K0 s₀ ω w M)) := by
      unfold toPoint
      rw [pairMap_pr, push_id]
    rw [tp, pr_bdyChainS SA hv I R K0 s₀ ω w M hM0]
  have key := hint I (closedK SA K0 s₀) (M+1) M hN0 hM0 zA a b hzA' ys rfl y0b ps rfl
    (fw 1) (fv 1) ζ a HEq.rfl hζ'
  have gπ : Gen (R := R)
      (((boundarySlicePair (closedAtlas SA hv s₀) R I y0b).homologyπ M).hom ζ) := by
    have e1 := chainClass_eq (boundarySlicePair (closedAtlas SA hv s₀) R I y0b) M _ hrel ζ hζ
    rw [cl_of hrel] at gencl
    exact e1 ▸ gencl
  replace gπ := (congrArg (fun z => Gen (R := R) z) key).mp gπ
  -- descend to the orientation fibre
  obtain ⟨ec', hec'⟩ :=
    ImplicitAtlas.Full.GA.Impl.LineRank.boundary_chart (closedAtlas SA hv s₀) I y0s hy0s
  haveI : T2Space (GA.BoundaryRegular (closedAtlas SA hv s₀) I) := by
    have h0 : T2Space ((closedAtlas SA hv s₀).Regular I) :=
      inferInstanceAs (T2Space {p // p ∈ (closedAtlas SA hv s₀).charts.reg I})
    exact inferInstanceAs (T2Space {y : (closedAtlas SA hv s₀).Regular I //
      y.val ∈ (closedAtlas SA hv s₀).charts.bd I})
  haveI : T2Space (GA.E SA.atlas.lab (Finset.univ \ I)) := obs_t2 _ _
  have bij : Function.Bijective (HA.pointCross R ul.leibniz y0b
      (0 : GA.E SA.atlas.lab (Finset.univ \ I)) (GA.regDim (closedAtlas SA hv s₀) I - 1)
      (GA.dimE SA.atlas.lab (Finset.univ \ I))) :=
    ImplicitAtlas.Full.HA.Impl.LocalCross.pointCrossLocalIso R ul.leibniz y0b
      (0 : GA.E SA.atlas.lab (Finset.univ \ I)) _ _ ec'
      fE.toPartialHomeomorph hec' trivial
  have g1 := gen_of_map (HA.pointCross R ul.leibniz y0b
    (0 : GA.E SA.atlas.lab (Finset.univ \ I))
    (GA.regDim (closedAtlas SA hv s₀) I - 1) (GA.dimE SA.atlas.lab (Finset.univ \ I))) bij.1 gπ
  have g2 := gen_left_of_gen_tmul fv g1
  have g3 := gen_of_map _ ((ConcreteCategory.isIso_iff_bijective
    (eqToHom (GA.chartLine_of_bd (closedAtlas SA hv s₀) I y0s hy0s R))).1 inferInstance).1 g2
  have g4 := gen_of_gen_apply fw _ g3
  have g5 := gen_of_map (e I ys y0s ps).toLinearMap (e I ys y0s ps).injective g4
  have hK' : closedK SA K0 s₀ = ⟨{ys}, isCompact_singleton⟩ := by
    apply Subtype.ext
    ext x
    change x.val ∈ ({y} : Set X) ↔ x ∈ ({ys} : Set _)
    rw [Set.mem_singleton_iff, Set.mem_singleton_iff, Subtype.ext_iff]
  have g6 := gen_of_map _ (valueAt_bij_of_eq O ys (closedK SA K0 s₀) hK' rfl).1 g5
  have g7 := gen_of_map _ (hZ (closedK SA K0 s₀)).1 g6
  -- the class of the stratified cycle
  obtain ⟨zx, hzx⟩ := exists_cycle (R := R) (C := stratumTotal SA hv R h K0 hA) 0
    (∑ s, liftT SA hv I R K0 h s 0 (w s)) (by
      rw [stratumTotal_d]
      exact stratumD_sum SA hv I R K0 h w hw)
  refine ⟨((stratumTotal SA hv R h K0 hA).homologyπ 0).hom zx, ?_⟩
  have h1 : (HomologicalComplex.cyclesMap (gHom SA hv R h K0 s₀ lam hA) 0).hom zx =
      lamUnit SA R s₀ lam • (HomologicalComplex.cyclesMap (HA.vertexIncl
        (absDiagram (closedAtlas SA hv s₀) R h (closedK SA K0 s₀)) I) 0).hom zA := by
    apply (ModuleCat.mono_iff_injective
      (((virtualAbs (closedAtlas SA hv s₀) R h).obj (closedK SA K0 s₀)).iCycles 0)).1 inferInstance
    have a1 := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (gHom SA hv R h K0 s₀ lam hA) 0) zx
    have a2 := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (HA.vertexIncl
        (absDiagram (closedAtlas SA hv s₀) R h (closedK SA K0 s₀)) I) 0) zA
    rw [map_smul]
    refine a1.trans (Eq.trans ?_ (congrArg (lamUnit SA R s₀ lam • ·) a2).symm)
    change gMap SA hv R h K0 s₀ lam 0 (((stratumTotal SA hv R h K0 hA).iCycles 0).hom zx) =
      lamUnit SA R s₀ lam •
        HA.vertexInclAux (absDiagram (closedAtlas SA hv s₀) R h (closedK SA K0 s₀)) I 0
          ((((partialAbs (closedAtlas SA hv s₀) R I I).obj (closedK SA K0 s₀)).iCycles 0).hom zA)
    rw [hzx, hzA]
    exact gMap_sum SA hv I R K0 h s₀ lam w
  have b1 := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (gHom SA hv R h K0 s₀ lam hA) 0) zx
  have b2 := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (HA.vertexIncl
      (absDiagram (closedAtlas SA hv s₀) R h (closedK SA K0 s₀)) I) 0) zA
  have e2 : (HomologicalComplex.homologyMap (gHom SA hv R h K0 s₀ lam hA) 0).hom
        (((stratumTotal SA hv R h K0 hA).homologyπ 0).hom zx) =
      lamUnit SA R s₀ lam • (HomologicalComplex.homologyMap (HA.vertexIncl
        (absDiagram (closedAtlas SA hv s₀) R h (closedK SA K0 s₀)) I) 0).hom
        ((((partialAbs (closedAtlas SA hv s₀) R I I).obj (closedK SA K0 s₀)).homologyπ 0).hom
          zA) := by
    refine b1.trans ?_
    change (((virtualAbs (closedAtlas SA hv s₀) R h).obj (closedK SA K0 s₀)).homologyπ 0).hom
      ((HomologicalComplex.cyclesMap (gHom SA hv R h K0 s₀ lam hA) 0).hom zx) = _
    rw [h1, map_smul]
    exact congrArg _ b2.symm
  rw [e2]
  exact gen_unit_smul (lamUnit_isUnit SA R s₀ lam) g7

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

end
