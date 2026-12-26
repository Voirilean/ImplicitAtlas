import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Data
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Gen
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Start
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.RelAbs
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.EuChart

/-! At an interior point the image of the stratified cycle built from the slice data generates
the local cohomology of the virtual fundamental cochains. -/

open CategoryTheory TopologicalSpace Topology
open scoped TensorProduct Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.GA.Impl.ReliefStalk ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.StratumTotal ImplicitAtlas.Full.HA.PureGluingProof
noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

/-! ## Chain level lemmas -/

section Raw

variable (R : Type) [CommRing R] {Y B : Type} [TopologicalSpace Y] [TopologicalSpace B]

theorem weightAt_zero (k : ℕ) (z : singularChain R Y k) :
    (weightAt (0 : Y → R) k).hom z = 0 := by
  refine chain_induction R k (P := fun z => (weightAt (0 : Y → R) k).hom z = 0) ?_ ?_ ?_ z
  · exact map_zero _
  · intro x y hx hy
    rw [map_add, hx, hy, add_zero]
  · intro σ r
    change (weightAt (0 : Y → R) k).hom (Finsupp.single σ r) = 0
    rw [weightAt_single, Pi.zero_apply, mul_zero, Finsupp.single_zero]

theorem pairMap_pr (A : Set Y) (Bs : Set B) (f : C(Y,B)) (hf : Set.MapsTo f A Bs) (k : ℕ)
    (z : singularChain R Y k) :
    ((HA.pairMap R A Bs f hf).f k).hom (pr R A k z) = pr R Bs k (push R k f z) :=
  congrArg (fun g : (HA.singularFunctor R).obj (TopCat.of Y) ⟶ HA.singularPair R Bs =>
    (g.f k).hom z) (HA.pairMap_proj R A Bs f hf)

theorem pairMap_f_injective (A : Set Y) (Bs : Set B) (f : C(Y,B)) (hf : Set.MapsTo f A Bs)
    (hinj : Function.Injective f) (hAB : ∀ y, f y ∈ Bs → y ∈ A) (k : ℕ) :
    Function.Injective ((HA.pairMap R A Bs f hf).f k).hom := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z, rfl⟩ := pr_surj (R := R) A k x
  rw [pairMap_pr, pr_eq_zero] at hx
  rw [pr_eq_zero]
  have hp : ∀ z : singularChain R Y k, push R k f z =
      (Finsupp.mapDomain (fun σ : C(Pt k, Y) => f.comp σ) (z : C(Pt k, Y) →₀ R) :
        C(Pt k, B) →₀ R) := by
    intro z
    refine chain_induction R k (P := fun z => push R k f z =
      (Finsupp.mapDomain (fun σ : C(Pt k, Y) => f.comp σ) (z : C(Pt k, Y) →₀ R) :
        C(Pt k, B) →₀ R)) ?_ ?_ ?_ z
    · change push R k f 0 = Finsupp.mapDomain (fun σ : C(Pt k, Y) => f.comp σ)
        (0 : C(Pt k, Y) →₀ R)
      exact (map_zero (push R k f)).trans Finsupp.mapDomain_zero.symm
    · intro a b ha hb
      change push R k f (a + b) = Finsupp.mapDomain (fun σ : C(Pt k, Y) => f.comp σ)
        ((a : C(Pt k, Y) →₀ R) + (b : C(Pt k, Y) →₀ R))
      rw [map_add, Finsupp.mapDomain_add]
      exact congrArg₂ (· + ·) ha hb
    · intro σ r
      rw [push_single]
      exact Finsupp.mapDomain_single.symm
  have hg : Function.Injective (fun σ : C(Pt k, Y) => f.comp σ) := fun a b e =>
    ContinuousMap.ext fun t => hinj (DFunLike.congr_fun e t)
  refine (Finsupp.mem_supported R _).2 fun σ hσ => ?_
  have mem : f.comp σ ∈ (Finsupp.mapDomain (fun σ : C(Pt k, Y) => f.comp σ)
      (z : C(Pt k, Y) →₀ R)).support := by
    rw [Finsupp.mem_support_iff]
    refine fun h0 => Finsupp.mem_support_iff.1 hσ ?_
    exact (Finsupp.mapDomain_apply hg (z : C(Pt k, Y) →₀ R) σ).symm.trans h0
  have hx' : (Finsupp.mapDomain (fun σ : C(Pt k, Y) => f.comp σ) (z : C(Pt k, Y) →₀ R)) ∈
      Finsupp.supported R R {τ : C(Pt k, B) | Set.range τ ⊆ Bs} := by
    rw [← hp z]
    exact hx
  have h2 := (Finsupp.mem_supported R _).1 hx' mem
  rintro _ ⟨t, rfl⟩
  exact hAB _ (h2 ⟨t, rfl⟩)

theorem weightedPush_pr (A : Set Y) (Bs : Set B) (f : C(Y,B)) (hf : Set.MapsTo f A Bs)
    (c : Y → R) (hc : IsLocallyConstant c) (k : ℕ) (z : singularChain R Y k) :
    ((weightedPush A Bs f hf c hc).f k).hom (pr R A k z) =
      pr R Bs k (push R k f ((weightAt c k).hom z)) := by
  have e : HA.singularPairProj R A ≫ weightedPush A Bs f hf c hc =
      weightChain c hc ≫ (HA.singularFunctor R).map (X := TopCat.of Y) (Y := TopCat.of B) f ≫
        HA.singularPairProj R Bs := by
    unfold weightedPush
    rw [← Category.assoc, weightPair_proj, Category.assoc, HA.pairMap_proj]
  exact congrArg (fun g : (HA.singularFunctor R).obj (TopCat.of Y) ⟶ HA.singularPair R Bs =>
    (g.f k).hom z) e

theorem regrade_map_apply {C D : ChainComplex (ModuleCat.{0} R) ℕ} (f : C ⟶ D) (n : ℤ) (i : ℕ)
    (i' : ℤ) (hi : n - (i:ℤ) = i') (x : ((HA.regradeFunctor R n).obj C).X i') :
    (((HA.regradeFunctor R n).map f).f i').hom x =
      (D.extendXIso (ImplicitAtlas.chainIndex n) (i := i) (i' := i') hi).inv.hom
        ((f.f i).hom ((C.extendXIso (ImplicitAtlas.chainIndex n) (i := i) (i' := i') hi).hom.hom x)) := by
  have e := HomologicalComplex.extendMap_f f (ImplicitAtlas.chainIndex n) (i := i) (i' := i') hi
  exact ConcreteCategory.congr_hom e x

theorem regrade_d_apply (C : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℤ) (i j : ℕ) (i' j' : ℤ)
    (hi : n - (i:ℤ) = i') (hj : n - (j:ℤ) = j') (x : ((HA.regradeFunctor R n).obj C).X i') :
    (((HA.regradeFunctor R n).obj C).d i' j').hom x =
      (C.extendXIso (ImplicitAtlas.chainIndex n) (i := j) (i' := j') hj).inv.hom
        ((C.d i j).hom ((C.extendXIso (ImplicitAtlas.chainIndex n) (i := i) (i' := i') hi).hom.hom x)) :=
  ConcreteCategory.congr_hom
    (HomologicalComplex.extend_d_eq C (ImplicitAtlas.chainIndex n) hi hj) x

theorem regrade_cycle (C : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℤ) (i : ℕ)
    (h : n - (i:ℤ) = 0) (z : C.cycles i) :
    (((HA.regradeFunctor R n).obj C).d 0 1).hom
      ((C.extendXIso (ImplicitAtlas.chainIndex n) (i := i) (i' := 0) h).inv.hom
        ((C.iCycles i).hom z)) = 0 := by
  rcases i with _ | k
  · have hz : Limits.IsZero (((HA.regradeFunctor R n).obj C).X 1) :=
      HomologicalComplex.isZero_extend_X C (ImplicitAtlas.chainIndex n) 1 (fun j hj => by
        change n - (j:ℤ) = 1 at hj
        omega)
    exact (subsingleton_of_isZero' hz).elim _ _
  · have h1 : n - (k:ℤ) = 1 := by push_cast at h; omega
    rw [regrade_d_apply R C n (k+1) k 0 1 h h1, extendXIso_inv_hom R]
    have : (C.d (k+1) k).hom ((C.iCycles (k+1)).hom z) = 0 :=
      ConcreteCategory.congr_hom (C.iCycles_d (k+1) k) z
    rw [this, map_zero]

theorem extend_add_zero (C : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℤ) (i : ℕ) (i' : ℤ)
    (h : (ImplicitAtlas.chainIndex n).f i = i') (x y : C.X i)
    (h0 : (C.extendXIso (ImplicitAtlas.chainIndex n) h).inv.hom x +
      (C.extendXIso (ImplicitAtlas.chainIndex n) h).inv.hom y = 0) : x + y = 0 := by
  have h1 := congrArg (C.extendXIso (ImplicitAtlas.chainIndex n) h).hom.hom h0
  rw [map_add, map_zero, extendXIso_inv_hom R, extendXIso_inv_hom R] at h1
  exact h1

theorem gen_left_of_gen_tmul {R M V : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (f : R ≃ₗ[R] V) {a : M}
    (ha : Gen (R := R) (a ⊗ₜ[R] f 1)) : Gen (R := R) a := by
  let c : M ⊗[R] V →ₗ[R] M :=
    (TensorProduct.rid R M).toLinearMap ∘ₗ TensorProduct.map LinearMap.id f.symm.toLinearMap
  have hc : ∀ b : M, c (b ⊗ₜ[R] f 1) = b := by
    intro b
    simp [c]
  intro b
  obtain ⟨r, hr⟩ := ha (b ⊗ₜ[R] f 1)
  have := congrArg c hr
  rw [map_smul, hc, hc] at this
  exact ⟨r, this⟩

theorem gen_of_gen_apply {R M V : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] (f : R ≃ₗ[R] V) (φ : V →ₗ[R] M)
    (hφ : Gen (R := R) (φ (f 1))) : Gen (R := R) φ := by
  intro g
  obtain ⟨r, hr⟩ := hφ (g (f 1))
  refine ⟨r, LinearMap.ext fun x => ?_⟩
  have hx : x = f.symm x • f 1 := by
    rw [← map_smul, smul_eq_mul, mul_one, f.apply_symm_apply]
  rw [hx, map_smul, map_smul, LinearMap.smul_apply, hr]

end Raw

/-! ## The image of the family and its values on the slice -/

variable {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
  (hv : ClosedStratumValid SA) (I : Finset ι) (R : Type) [CommRing R] (K : KSet X)
  (h : GA.UnitsAt SA.atlas.lab R) (F : StratumFrames SA)

theorem frame_unit (s : S) (ht : SA.baseStrata.dim s = d) (J : Finset ι)
    (x : {x : SA.atlas.charts.space J // x ∈ SA.atlas.charts.reg J ∧ SA.chartLevel J x ≤ s}) :
    IsUnit (F.frame s ht J x (lineGen SA s)) := by
  let e : ℤ ≃ₗ[ℤ] ℤ := (lineTriv SA s).symm.trans (F.frame s ht J x)
  have h1 : e 1 * e.symm 1 = 1 := by
    have := e.symm.map_smul (e 1) (1:ℤ)
    rw [show (e 1) • (1:ℤ) = e 1 by simp, e.symm_apply_apply] at this
    simpa [smul_eq_mul] using this.symm
  exact isUnit_of_mul_eq_one _ _ h1

theorem sliceWeight_unit (s : S) (ht : SA.baseStrata.dim s = d) (p : slS SA hv I s) :
    IsUnit (sliceWeight SA hv I R (F.weight SA s ht (lineGen SA s)) p) := by
  exact (frame_unit SA F s ht I _).map (Int.castRingHom R)

theorem sliceMap_injective (A : GA.Atlas X ι d) (J : Finset ι) :
    Function.Injective (sliceMap A J) := by
  intro m m' e
  have h1 : m.1.val = m'.1.val := congrArg (fun p => p.val.2.2) e
  have h2 : sliceVec A J m.1 m.2 = sliceVec A J m'.1 m'.2 := congrArg (fun p => p.val.1) e
  refine Prod.ext (Subtype.ext h1) (funext fun a => ?_)
  have ha := Finset.mem_sdiff.1 a.2
  have := congrFun h2 ⟨a.val, ha.1⟩
  simpa only [sliceVec, dif_neg ha.2] using this

theorem topG_hom (s : S) (w : StratumWeight SA s) (hk : SA.baseStrata.dim s + 0 = d) (N : ℕ)
    (hi : sdeg SA s - (N:ℤ) = 0) (hN : (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) - (N:ℤ) = 0)
    (g : (sliceC SA hv I R K s).X 0) :
    ((sliceChains SA.atlas R I K).extendXIso
        (ImplicitAtlas.chainIndex (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)))
        (i := N) (i' := 0) hN).hom.hom (topG SA hv I R K s w hk g) =
      ((slTop SA hv I R K w).f N).hom (liftS SA hv I R K s N hi g) := by
  unfold topG liftS
  rw [regradeShift_eq _ _ _ _ _ _ N hi]
  exact extendXIso_inv_hom R _ _ _ _ _ _

/-- The chain representing the top-dimensional part of the image of the family. -/
def topChain (ω : GA.ObsLine SA.atlas.lab Finset.univ R)
    (w : ∀ s, (sliceC SA hv I R K s).X 0) (N : ℕ) :
    singularChain R (SliceSpace SA.atlas I) N :=
  ∑ s : {s : S // SA.baseStrata.dim s = d},
    push R N (sliceInclTop SA hv I s.1)
      ((weightAt (sliceWeight SA hv I R (F.weight SA s.1 s.2 (lineGen SA s.1))) N).hom
        (zetaS SA hv I R K ω w s.1 N))

theorem pr_topChain (ω : GA.ObsLine SA.atlas.lab Finset.univ R)
    (w : ∀ s, (sliceC SA hv I R K s).X 0) (N : ℕ)
    (hN : (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) - (N:ℤ) = 0) :
    pr R (sliceSupport SA.atlas I K)ᶜ N (topChain SA hv I R K F ω w N) =
      ((evalChains SA.atlas.lab Finset.univ _ (sliceChainAct SA.atlas R I K) ω).f N).hom
        (((sliceChains SA.atlas R I K).extendXIso
          (ImplicitAtlas.chainIndex (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)))
          (i := N) (i' := 0) hN).hom.hom (∑ s, projB SA hv I R K F w s)) := by
  have hsum : ∑ s : S, projB SA hv I R K F w s =
      ∑ s : {s : S // SA.baseStrata.dim s = d}, projB SA hv I R K F w s.1 := by
    have e : ∑ s ∈ Finset.univ.filter (fun s => SA.baseStrata.dim s = d),
          projB SA hv I R K F w s =
        ∑ s : {s : S // SA.baseStrata.dim s = d}, projB SA hv I R K F w s.1 :=
      Finset.sum_subtype _ (by simp) _
    rw [← e, Finset.sum_filter_of_ne]
    intro s _ hs
    by_contra hc
    exact hs (dif_neg hc)
  unfold topChain
  rw [hsum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hi : sdeg SA s.1 - (N:ℤ) = 0 := by
    have := s.2
    unfold sdeg
    omega
  unfold projB
  rw [dif_pos s.2, topG_hom SA hv I R K s.1 _ _ N hi hN]
  have e := ConcreteCategory.congr_hom (congrArg (fun g => g.f N)
    (ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.evalChains_fixedMap R
      SA.atlas.lab Finset.univ _ (sliceChainAct (closedAtlas SA hv s.1) R I (closedK SA K s.1))
      _ (sliceChainAct SA.atlas R I K)
      (rawSliceTop SA hv I R K (F.weight SA s.1 s.2 (lineGen SA s.1)))
      (rawSliceTop_equivariant SA hv I R K (F.weight SA s.1 s.2 (lineGen SA s.1))) ω))
    (liftS SA hv I R K s.1 N hi (w s.1))
  refine Eq.trans ?_ e.symm
  change _ = ((rawSliceTop SA hv I R K (F.weight SA s.1 s.2 (lineGen SA s.1))).f N).hom
    (etaS SA hv I R K ω s.1 N hi (w s.1))
  rw [← pr_zetaS SA hv I R K ω w s.1 N hi]
  unfold rawSliceTop
  exact (weightedPush_pr R _ _ _ _ _ _ _ _).symm

set_option maxHeartbeats 8000000 in
include h in
/-- The image of a closed family is a relative cycle at interior points of the slice. -/
theorem topChain_rel (hA : CoboundaryAnticommute SA) (hI : InteriorFacesCancel SA F)
    (ω : GA.ObsLine SA.atlas.lab Finset.univ R)
    (w : ∀ s, (sliceC SA hv I R K s).X 0)
    (hw : ∀ t, (sliceC SA hv I R K t).d 0 (0+1) (w t) +
      ∑ s, pC SA hv I R K s t 0 (0+1) rfl (w s) = 0)
    (N : ℕ) (hN : (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) - (N:ℤ) = 0)
    (q : SliceSpace SA.atlas I) (hq : q ∈ sliceSupport SA.atlas I K)
    (hqb : q.1.val ∉ SA.atlas.charts.bd I) :
    Rel R ({q}ᶜ : Set (SliceSpace SA.atlas I)) N (topChain SA hv I R K F ω w N) := by
  rcases N with _ | M
  · exact rel_zero _ _
  have hM : (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) - (M:ℤ) = 0+1 := by
    push_cast at hN
    omega
  have hc := pr_topChain SA hv I R K F ω w (M+1) hN
  have hcyc := projG_cycle SA hv I R K h F hA hI w hw
  have h2 : (((HA.regradeFunctor R (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ))).map
        (boundaryChainIncl SA.atlas R I I K)).f (0+1)).hom
        ((((HA.regradeFunctor R (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ))).map
          (boundarySliceChainMap SA.atlas R I K)).f (0+1)).hom (∑ s, projA SA hv I R K F w s)) +
      (((HA.regradeFunctor R (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ))).obj
        (twistedChains SA.atlas R I I K)).d 0 (0+1)).hom
        ((((HA.regradeFunctor R (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ))).map
          (sliceChainMap SA.atlas R I K)).f 0).hom (∑ s, projB SA hv I R K F w s)) = 0 :=
    congrArg Prod.snd ((partialAbs_d SA.atlas R I I K 0 _ _).symm.trans hcyc)
  set a := ((boundarySliceChains SA.atlas R I K).extendXIso
    (ImplicitAtlas.chainIndex (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)))
    (i := M) (i' := 0+1) hM).hom.hom (∑ s, projA SA hv I R K F w s) with ha
  set b := ((sliceChains SA.atlas R I K).extendXIso
    (ImplicitAtlas.chainIndex (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)))
    (i := M+1) (i' := 0) hN).hom.hom (∑ s, projB SA hv I R K F w s) with hb
  rw [regrade_map_apply R (boundarySliceChainMap SA.atlas R I K) _ M (0+1) hM,
    regrade_map_apply R (boundaryChainIncl SA.atlas R I I K) _ M (0+1) hM,
    extendXIso_inv_hom R, ← ha,
    regrade_map_apply R (sliceChainMap SA.atlas R I K) _ (M+1) 0 hN, ← hb,
    regrade_d_apply R (twistedChains SA.atlas R I I K) _ (M+1) M 0 (0+1) hN hM,
    extendXIso_inv_hom R] at h2
  have h3 := extend_add_zero R (twistedChains SA.atlas R I I K)
    (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) M (0+1) hM _ _ h2
  set evD := evalChains SA.atlas.lab Finset.univ (HA.singularPair R (supp SA.atlas I I K)ᶜ)
    (deformChainAct SA.atlas R I I K) ω with hevD
  set evS := evalChains SA.atlas.lab Finset.univ (HA.singularPair R (sliceSupport SA.atlas I K)ᶜ)
    (sliceChainAct SA.atlas R I K) ω with hevS
  set evB := evalChains SA.atlas.lab Finset.univ
    (HA.singularPair R (boundarySliceSupport SA.atlas I K)ᶜ)
    (boundarySliceChainAct SA.atlas R I K) ω with hevB
  have bsi_maps : Set.MapsTo (boundarySliceIncl SA.atlas I) (boundarySliceSupport SA.atlas I K)ᶜ
      (sliceSupport SA.atlas I K)ᶜ := fun _ hm h' => hm h'
  set P := HA.pairMap R _ _ (boundarySliceIncl SA.atlas I) bsi_maps with hP
  have square : boundarySliceRawMap SA.atlas R I K ≫ rawBoundaryIncl SA.atlas R I I K =
      P ≫ sliceRawMap SA.atlas R I K := by
    rw [hP]
    unfold boundarySliceRawMap rawBoundaryIncl sliceRawMap
    rw [HA.pairMap_comp, HA.pairMap_comp]
    exact RelativePartial.pairCongr fun m => rfl
  have s1 : (evD.f M).hom (((boundaryChainIncl SA.atlas R I I K).f M).hom
        (((boundarySliceChainMap SA.atlas R I K).f M).hom a)) =
      ((sliceRawMap SA.atlas R I K).f M).hom ((P.f M).hom ((evB.f M).hom a)) := by
    have e1 := ConcreteCategory.congr_hom (congrArg (fun g => g.f M)
      (ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.evalChains_fixedMap R
        SA.atlas.lab Finset.univ _ (boundaryChainAct SA.atlas R I I K)
        _ (deformChainAct SA.atlas R I I K) (rawBoundaryIncl SA.atlas R I I K)
        (rawBoundaryIncl_equivariant SA.atlas R I I K) ω))
      (((boundarySliceChainMap SA.atlas R I K).f M).hom a)
    have e2 := ConcreteCategory.congr_hom (congrArg (fun g => g.f M)
      (ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.evalChains_fixedMap R
        SA.atlas.lab Finset.univ _ (boundarySliceChainAct SA.atlas R I K)
        _ (boundaryChainAct SA.atlas R I I K) (boundarySliceRawMap SA.atlas R I K)
        (boundarySliceRawMap_equivariant SA.atlas R I K) ω)) a
    have e3 := ConcreteCategory.congr_hom (congrArg (fun g => g.f M) square) ((evB.f M).hom a)
    refine e1.trans ?_
    refine (congrArg ((rawBoundaryIncl SA.atlas R I I K).f M).hom e2).trans ?_
    exact e3
  have s2 : (evD.f M).hom (((twistedChains SA.atlas R I I K).d (M+1) M).hom
        (((sliceChainMap SA.atlas R I K).f (M+1)).hom b)) =
      ((sliceRawMap SA.atlas R I K).f M).hom
        (((HA.singularPair R (sliceSupport SA.atlas I K)ᶜ).d (M+1) M).hom ((evS.f (M+1)).hom b)) := by
    have c1 := ConcreteCategory.congr_hom (evD.comm (M+1) M)
      (((sliceChainMap SA.atlas R I K).f (M+1)).hom b)
    have e1 := ConcreteCategory.congr_hom (congrArg (fun g => g.f (M+1))
      (ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.evalChains_fixedMap R
        SA.atlas.lab Finset.univ _ (sliceChainAct SA.atlas R I K)
        _ (deformChainAct SA.atlas R I I K) (sliceRawMap SA.atlas R I K)
        (sliceRawMap_equivariant SA.atlas R I K) ω)) b
    have c2 := ConcreteCategory.congr_hom ((sliceRawMap SA.atlas R I K).comm (M+1) M)
      ((evS.f (M+1)).hom b)
    refine c1.symm.trans ?_
    refine (congrArg ((HA.singularPair R (supp SA.atlas I I K)ᶜ).d (M+1) M).hom e1).trans ?_
    exact c2
  have h4 := congrArg ((evD.f M).hom) h3
  rw [map_add, map_zero, s1, s2, ← map_add] at h4
  have h5 : (P.f M).hom ((evB.f M).hom a) +
      ((HA.singularPair R (sliceSupport SA.atlas I K)ᶜ).d (M+1) M).hom ((evS.f (M+1)).hom b) = 0 := by
    have inj : Function.Injective ((sliceRawMap SA.atlas R I K).f M).hom :=
      pairMap_f_injective R (sliceSupport SA.atlas I K)ᶜ (supp SA.atlas I I K)ᶜ
        (sliceMap SA.atlas I) (fun _ hm h' => hm h') (sliceMap_injective SA.atlas I)
        (fun _ hm => hm) M
    exact inj (h4.trans (map_zero _).symm)
  unfold ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel
  rw [ChainComplex.next_nat_succ]
  have tp : pr R ({q}ᶜ : Set (SliceSpace SA.atlas I)) (M+1) (topChain SA hv I R K F ω w (M+1)) =
      ((toPoint (R := R) (sliceSupport SA.atlas I K) q hq).f (M+1)).hom
        (pr R (sliceSupport SA.atlas I K)ᶜ (M+1) (topChain SA hv I R K F ω w (M+1))) := by
    unfold toPoint
    rw [pairMap_pr, push_id]
  rw [tp, hc]
  have cm := ConcreteCategory.congr_hom ((toPoint (R := R) (sliceSupport SA.atlas I K) q hq).comm (M+1) M)
    ((evS.f (M+1)).hom b)
  refine cm.trans ?_
  change ((toPoint (R := R) (sliceSupport SA.atlas I K) q hq).f M).hom
    (((HA.singularPair R (sliceSupport SA.atlas I K)ᶜ).d (M+1) M).hom ((evS.f (M+1)).hom b)) = 0
  rw [eq_neg_of_add_eq_zero_right h5, map_neg, neg_eq_zero]
  obtain ⟨z, hz⟩ := pr_surj (R := R) (boundarySliceSupport SA.atlas I K)ᶜ M ((evB.f M).hom a)
  rw [← hz, hP, pairMap_pr]
  unfold toPoint
  rw [pairMap_pr, push_id, pr_eq_zero]
  refine push_supp (boundarySliceIncl SA.atlas I) (A := Set.univ)
    (B := ({q}ᶜ : Set (SliceSpace SA.atlas I))) (fun m _ e => hqb ?_)
    (mem_supp_univ _)
  have e' : m.1.val.val = q.1.val := congrArg (fun p => p.1.val) (Set.mem_singleton_iff.1 e)
  rw [← e']
  exact m.1.property

/-! ## The open embedding of the top slices -/

theorem top_isOpenEmbedding (u : S) (hu : SA.baseStrata.dim u = d) (p0 : slS SA hv I u)
    (hp0 : slev SA hv I u p0 = u) :
    IsOpenEmbedding (fun p : {p : slS SA hv I u | u ≤ slev SA hv I u p} =>
      sliceInclTop SA hv I u p.1) := by
  have htop : IsEmbedding (fun p : slS SA hv I u => sliceInclTop SA hv I u p) := by
    have e1 : IsEmbedding (fun y : (closedAtlas SA hv u).Regular I =>
        (⟨y.val.val, y.property⟩ : SA.atlas.Regular I)) := by
      refine IsEmbedding.codRestrict ?_ _ _
      exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    exact e1.prodMap IsEmbedding.id
  refine ⟨htop.comp IsEmbedding.subtypeVal, ?_⟩
  have e : Set.range (fun p : {p : slS SA hv I u | u ≤ slev SA hv I u p} =>
      sliceInclTop SA hv I u p.1) =
      {q : SliceSpace SA.atlas I | u ≤ SA.chartLevel I q.1.val} := by
    ext q
    constructor
    · rintro ⟨p, rfl⟩
      exact p.2
    · intro hq
      have hle : SA.chartLevel I q.1.val ≤ u := by
        refine le_of_eq (eq_of_le_of_not_lt hq fun hlt => ?_).symm
        have d2 := chart_dim_le SA I q.1.val q.1.property (s := SA.chartLevel I q.1.val) rfl
        have d3 : SA.baseStrata.dim u < SA.baseStrata.dim (SA.chartLevel I q.1.val) :=
          chart_dim_lt SA I p0.1.val.val p0.1.property hp0 hlt
        omega
      let p : slS SA hv I u := (⟨⟨q.1.val, hle⟩, q.1.property⟩, q.2)
      exact ⟨⟨p, show u ≤ SA.chartLevel I q.1.val from hq⟩, rfl⟩
  rw [e]
  exact (SA.chart_lsc I u).preimage (continuous_subtype_val.comp continuous_fst)

/-! ## The interior case -/

set_option maxHeartbeats 8000000 in
include h in
/-- At an interior point the comparison map hits a generator of the local cohomology. -/
theorem interior_gen (hlo : GA.LocallyOrientable SA.atlas) (hA : CoboundaryAnticommute SA)
    (hI : InteriorFacesCancel SA F) (y : X) (hy : y ∉ SA.atlas.boundary) :
    ∃ a : (stratumTotal SA hv R h ⟨{y}, isCompact_singleton⟩ hA).homology 0,
      Gen (R := R) ((HomologicalComplex.homologyMap
        (stratumProjectionMap SA hv R h ⟨{y}, isCompact_singleton⟩ F hA hI) 0).hom a) := by
  let K0 : KSet X := ⟨{y}, isCompact_singleton⟩
  obtain ⟨O, e, he, ⟨ul⟩⟩ := orient_data SA.atlas h hlo
  obtain ⟨-, j0, hj0, -⟩ :=
    ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.proved X ι d SA.atlas R h O hlo ul e he
  obtain ⟨hZ, hint, -⟩ := hj0
  obtain ⟨I, z0, hz0, p⟩ := SA.atlas.cover y
  let y0 : SA.atlas.Regular I := ⟨z0, hz0⟩
  have hy0 : y0.val ∉ SA.atlas.charts.bd I := fun h' =>
    hy ((SA.atlas.compatible.2.2.2.2.2.2 ∅ I _ _ p).1 h')
  have hlev : SA.chartLevel I y0.val = SA.baseStrata.level y := level_of_base SA I y0.val y p
  -- the closed stratum of the point
  let r : S := SA.baseStrata.level y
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
  -- the total degree
  let N0 : ℕ := GA.regDim SA.atlas I + GA.dimE SA.atlas.lab (Finset.univ \ I)
  have hN0c : (N0:ℤ) = (GA.regDim SA.atlas I : ℤ) +
      (GA.dimE SA.atlas.lab (Finset.univ \ I) : ℤ) := Nat.cast_add _ _
  have hN0 : (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) - (N0:ℤ) = 0 := by omega
  have hrd : SA.baseStrata.dim r ≤ d := chart_dim_le SA I y0.val y0.property hlev
  let n : ℕ := (d - SA.baseStrata.dim r).toNat
  have hn : (n:ℤ) = d - SA.baseStrata.dim r := Int.toNat_of_nonneg (by omega)
  have hmn : m + n = N0 := by
    have hm : (m:ℤ) = (GA.regDim (closedAtlas SA hv r) I : ℤ) +
        (GA.dimE SA.atlas.lab (Finset.univ \ I) : ℤ) := Nat.cast_add _ _
    have : ((m + n : ℕ) : ℤ) = (N0 : ℤ) := by
      rw [Nat.cast_add]
      omega
    exact_mod_cast this
  have hq : (y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I))) ∈ sliceSupport SA.atlas I K0 :=
    slice_point_mem SA.atlas I K0 y rfl y0 p
  -- the chart of the slice
  obtain ⟨ec, hec⟩ := ImplicitAtlas.Full.GA.Impl.LineRank.interior_chart SA.atlas I y0 hy0
  obtain ⟨fE⟩ := obs_homeo SA.atlas.lab (Finset.univ \ I)
  obtain ⟨gE⟩ := eu_prod_homeo (GA.regDim SA.atlas I)
    (GA.dimE SA.atlas.lab (Finset.univ \ I)) N0 rfl
  let chart : PartialHomeomorph (SliceSpace SA.atlas I) (EuclideanSpace ℝ (Fin N0)) :=
    (ec.prod fE.toPartialHomeomorph).trans gE.toPartialHomeomorph
  have hchart : (y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I))) ∈ chart.source :=
    ⟨⟨hec, trivial⟩, trivial⟩
  -- the generator of the slice homology
  have hrel := topChain_rel SA hv I R K0 h F hA hI ω w hw N0 hN0 (y0, 0) hq hy0
  have gencl : Gen (R := R) (cl R ({(y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ :
      Set (SliceSpace SA.atlas I)) N0 (topChain SA hv I R K0 F ω w N0)) := by
    refine gen_of_family R chart (y0, 0) hchart (T := {s : S // SA.baseStrata.dim s = d})
      (fun s => slS SA hv I s.1) (fun s => sliceInclTop SA hv I s.1) (fun s a b hab => ?_)
      N0 (fun s => zetaS SA hv I R K0 ω w s.1 N0)
      (fun s => sliceWeight SA hv I R (F.weight SA s.1 s.2 (lineGen SA s.1)))
      (fun s => sliceWeight_lc SA hv I R _) _ rfl hrel (fun V hV hyV => ?_)
    · have h1 := congrArg (fun z => z.1.val) hab
      have h2 := congrArg Prod.snd hab
      exact Prod.ext (Subtype.ext (Subtype.ext h1)) h2
    · let c := (cycleData SA hv I R K0 ω w N hNr).restrict
        (show V ∩ N ⊆ N from Set.inter_subset_right)
      let p0 : slS SA hv I r := (y0r, 0)
      have hg : GenAt c r m p0 := by
        refine hzc (zetaS SA hv I R K0 ω w r m) ?_
        rw [pr_zetaS SA hv I R K0 ω w r m hm0]
        unfold etaS liftS
        rw [LinearMap.comp_apply, hwr_eq]
        exact congrArg _ (extendXIso_inv_hom R _ _ _ _ _ _)
      have habove : ∀ (s : S) (w' : slS SA hv I s), slev SA hv I s w' = s → True →
          SA.baseStrata.dim s < d →
          ∃ t : S, True ∧ s < t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1 := by
        intro s w' hs _ hlt
        obtain ⟨M', _, τ, q, hτ, hdτ, hq'⟩ := chart_model SA I w'.1.val.val w'.1.property
        have hqs : τ.level q = s := hq'.trans hs
        obtain ⟨t, hst, ht⟩ := exists_above (d - SA.baseStrata.dim s - 1).toNat M' S τ _ hτ s q
          hqs (by
            rw [hdτ]
            have := Int.toNat_of_nonneg (show 0 ≤ d - SA.baseStrata.dim s - 1 by omega)
            omega)
        refine ⟨t, trivial, hst, ?_⟩
        rw [hdτ, hdτ] at ht
        omega
      obtain ⟨u, y1, hu, -, hyN, hdu, hg1⟩ := walk (hV.inter hNo) c
        (fun _ => True) d habove n r m p0 hlev trivial
        (show sliceInclTop SA hv I r p0 ∈ V ∩ N from ⟨hyV, hNs hq⟩)
        (by unfold sdeg at hm0; omega) (by omega) hg
      rw [hmn] at hg1
      refine ⟨⟨u, hdu⟩, y1, {p | u ≤ slev SA hv I u p}, hyN.1, isOpen_slev_ge SA hv I u u,
        le_of_eq hu.symm, top_isOpenEmbedding SA hv I u hdu y1 hu, ?_,
        sliceWeight_unit SA hv I R F u hdu y1, hg1.1, hg1.2⟩
      rintro t ht ⟨p', hp'⟩
      have e1 : slev SA hv I t.1 p' = slev SA hv I u y1 :=
        congrArg (fun q : SliceSpace SA.atlas I => SA.chartLevel I q.1.val) hp'
      have hle : u ≤ t.1 := by
        have := slev_le SA hv I t.1 p'
        rwa [e1, hu] at this
      have hne : u ≠ t.1 := fun e => ht (Subtype.ext e.symm)
      have d1 := chart_dim_lt SA I y1.1.val.val y1.1.property hu (lt_of_le_of_ne hle hne)
      have d2 := t.2
      omega
  -- the cycles of the absolute diagonal vertex
  have hcyc := projG_cycle SA hv I R K0 h F hA hI w hw
  obtain ⟨zA, hzA⟩ := exists_cycle (R := R) (C := (partialAbs SA.atlas R I I).obj K0) 0
    (projG SA hv I R K0 h F w) hcyc
  set b := ((sliceChains SA.atlas R I K0).extendXIso
    (ImplicitAtlas.chainIndex (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)))
    (i := N0) (i' := 0) hN0).hom.hom (∑ s, projB SA hv I R K0 F w s) with hb
  have htop : ((topToVertex SA I R K0).f 0).hom (∑ s, projB SA hv I R K0 F w s) =
      ((twistedChains SA.atlas R I I K0).extendXIso
        (ImplicitAtlas.chainIndex (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)))
        (i := N0) (i' := 0) hN0).inv.hom (((sliceChainMap SA.atlas R I K0).f N0).hom b) :=
    regrade_map_apply R (sliceChainMap SA.atlas R I K0) _ N0 0 hN0 _
  have hzA' : (((partialAbs SA.atlas R I I).obj K0).iCycles 0).hom zA =
      ((((bdyToVertex SA I R K0).f (0+1)).hom (∑ s, projA SA hv I R K0 F w s),
        ((twistedChains SA.atlas R I I K0).extendXIso
          (ImplicitAtlas.chainIndex (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)))
          (i := N0) (i' := 0) hN0).inv.hom (((sliceChainMap SA.atlas R I K0).f N0).hom b)) :
        ↥(((boundaryK SA.atlas R I I).obj K0).X (0 + 1)) ×
          ↥(((partialRel SA.atlas R I I).obj K0).X 0)) :=
    hzA.trans (Prod.ext rfl htop)
  obtain ⟨ζ, hζ⟩ := lift_cycle (slicePair SA.atlas R I y0) N0
    (pr R ({(y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set (SliceSpace SA.atlas I)) N0
      (topChain SA hv I R K0 F ω w N0)) hrel
  have hζ' : ((slicePair SA.atlas R I y0).iCycles N0).hom ζ =
      ((evalChains SA.atlas.lab Finset.univ _ (sliceChainAct SA.atlas R I K0) ω ≫
        toPoint (R := R) (sliceSupport SA.atlas I K0) (y0, 0) hq).f N0).hom b := by
    rw [hζ, HomologicalComplex.comp_f, ModuleCat.comp_apply]
    have tp : pr R ({(y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ :
          Set (SliceSpace SA.atlas I)) N0 (topChain SA hv I R K0 F ω w N0) =
        ((toPoint (R := R) (sliceSupport SA.atlas I K0) (y0, 0) hq).f N0).hom
          (pr R (sliceSupport SA.atlas I K0)ᶜ N0 (topChain SA hv I R K0 F ω w N0)) := by
      unfold toPoint
      rw [pairMap_pr, push_id]
    rw [tp, pr_topChain SA hv I R K0 F ω w N0 hN0]
  have key := hint I K0 N0 hN0 zA _ b hzA' y rfl y0 p hy0 rfl (fw 1) (fv 1) ζ b HEq.rfl hζ'
  have gπ : Gen (R := R) (((slicePair SA.atlas R I y0).homologyπ N0).hom ζ) := by
    have e1 := chainClass_eq (slicePair SA.atlas R I y0) N0 _ hrel ζ hζ
    rw [cl_of hrel] at gencl
    exact e1 ▸ gencl
  rw [key] at gπ
  -- descend to the orientation fibre
  have g1 := gen_of_map (HA.pointCross R ul.leibniz y0 (0 : GA.E SA.atlas.lab (Finset.univ \ I))
      (GA.regDim SA.atlas I) (GA.dimE SA.atlas.lab (Finset.univ \ I)))
    (ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.pointCross_reg_bijective
      R ul.leibniz SA.atlas I (Finset.univ \ I) y0 hy0).1 gπ
  have g2 := gen_left_of_gen_tmul fv g1
  have g3 := gen_of_map _ ((ConcreteCategory.isIso_iff_bijective
    (eqToHom (GA.chartLine_of_not_bd SA.atlas I y0 hy0 R))).1 inferInstance).1 g2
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
