import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.StrataFaces
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.ActAll
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.LeftGrow

/-!
# Stratified local sheet and obstruction action for `StepCorner`
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Set
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.PartialPurity ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.HA.PureGluingProof
open ImplicitAtlas.Impl.Full.VA.PartialPurity
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso
open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.StrataFaces
open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.ActAll
open scoped Classical TensorProduct

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.QuotSheet

variable {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [PartialOrder S] [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ}
  (SA : StratifiedAtlas X S ι d) (hv : ClosedStratumValid SA) (s1 : S)
  (R : Type) [CommRing R]

/-- Slice-point projection on `strataSlice D I K`. -/
def stratSlicePoint (D : Set S) (I K : Finset ι)
    (w : ↥(strataSlice SA hv s1 D I K)) : (closedAtlas SA hv s1).charts.space K :=
  slicePoint (closedAtlas SA hv s1) I K ⟨w.val.val, w.property⟩

theorem continuous_stratSlicePoint (D : Set S) (I K : Finset ι) :
    Continuous (stratSlicePoint SA hv s1 D I K) :=
  (continuous_slicePoint (closedAtlas SA hv s1) I K).comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)

/-- `zset` inside `strataSlice D I K`. -/
def stratZset (D : Set S) (I K : Finset ι) (x1 : ↥(closedStratum SA.baseStrata s1)) :
    Set ↥(strataSlice SA hv s1 D I K) :=
  iotaStrata SA hv s1 D I K ⁻¹' strataSupport SA hv s1 D I K (ptK x1)

theorem isClosed_stratZset (D : Set S) (I K : Finset ι) (x1 : ↥(closedStratum SA.baseStrata s1)) :
    IsClosed (stratZset SA hv s1 D I K x1) :=
  (isClosed_supp_point (closedAtlas SA hv s1) I K x1).preimage
    (continuous_subtype_val.comp continuous_subtype_val)

/-- Obstruction-vector action `epsS` restricted to `strataSlice D I K`. -/
def stratEpsS (D : Set S) (I J K : Finset ι) (g : GA.Gamma (closedAtlas SA hv s1).lab (J \ I)) :
    C(↥(strataSlice SA hv s1 D I K), ↥(strataSlice SA hv s1 D I K)) where
  toFun w := ⟨⟨(epsS (closedAtlas SA hv s1) I J K g ⟨w.val.val, w.property⟩).val, w.val.property⟩,
    (epsS (closedAtlas SA hv s1) I J K g ⟨w.val.val, w.property⟩).property⟩
  continuous_toFun :=
    Continuous.subtype_mk (Continuous.subtype_mk
      (continuous_subtype_val.comp ((epsS (closedAtlas SA hv s1) I J K g).continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))) _) _

theorem tauS_mem_strataDeform (D : Set S) (I J : Finset ι)
    (g : GA.Gamma (closedAtlas SA hv s1).lab (J \ I))
    (w : ↥(strataSlice SA hv s1 D I J)) :
    (tauS (closedAtlas SA hv s1) I J g ⟨w.val.val, w.property⟩).val ∈
      strataDeform SA hv s1 D I J := by
  change SA.chartLevel J (SA.atlas.charts.act J
    (GA.gammaRes SA.atlas.lab (Finset.subset_univ J)
      (gext (closedAtlas SA hv s1).lab (J \ I) g)) w.val.val.val.2.2.val) ∈ D
  rw [SA.chart_inv]
  exact w.val.property

/-- Chart-point action `tauS` restricted to `strataSlice D I J`. -/
def stratTauS (D : Set S) (I J : Finset ι) (g : GA.Gamma (closedAtlas SA hv s1).lab (J \ I)) :
    C(↥(strataSlice SA hv s1 D I J), ↥(strataSlice SA hv s1 D I J)) where
  toFun w := ⟨⟨(tauS (closedAtlas SA hv s1) I J g ⟨w.val.val, w.property⟩).val,
      tauS_mem_strataDeform SA hv s1 D I J g w⟩,
    (tauS (closedAtlas SA hv s1) I J g ⟨w.val.val, w.property⟩).property⟩
  continuous_toFun :=
    Continuous.subtype_mk (Continuous.subtype_mk
      (continuous_subtype_val.comp ((tauS (closedAtlas SA hv s1) I J g).continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))) _) _

/-- Slice projection `piS` restricted to `strataSlice D I J → strataSlice D I I`. -/
def stratPiS (D : Set S) (I J : Finset ι) (hIJ : I ⊆ J) :
    C(↥(strataSlice SA hv s1 D I J), ↥(strataSlice SA hv s1 D I I)) where
  toFun w := ⟨⟨(piS (closedAtlas SA hv s1) I J hIJ ⟨w.val.val, w.property⟩).val,
      (strataDeform_map_mem SA hv s1 D I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ w.val.val).mpr
        w.val.property⟩,
    (piS (closedAtlas SA hv s1) I J hIJ ⟨w.val.val, w.property⟩).property⟩
  continuous_toFun :=
    Continuous.subtype_mk (Continuous.subtype_mk
      (continuous_subtype_val.comp ((piS (closedAtlas SA hv s1) I J hIJ).continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))) _) _

/-- `epsOn` on `{w : strataSlice D I K | stratSlicePoint w ∈ W}`. -/
def stratEpsOn (D : Set S) (I J K : Finset ι)
    (g : GA.Gamma (closedAtlas SA hv s1).lab (J \ I))
    (W : Set ((closedAtlas SA hv s1).charts.space K)) :
    C({w : ↥(strataSlice SA hv s1 D I K) | stratSlicePoint SA hv s1 D I K w ∈ W},
      {w : ↥(strataSlice SA hv s1 D I K) | stratSlicePoint SA hv s1 D I K w ∈ W}) :=
  ⟨fun w => ⟨stratEpsS SA hv s1 D I J K g w.val, w.property⟩,
    ((stratEpsS SA hv s1 D I J K g).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem mapsTo_stratEpsOn (D : Set S) (I J K : Finset ι)
    (g : GA.Gamma (closedAtlas SA hv s1).lab (J \ I))
    (W : Set ((closedAtlas SA hv s1).charts.space K))
    (x1 : ↥(closedStratum SA.baseStrata s1)) :
    Set.MapsTo (stratEpsOn SA hv s1 D I J K g W)
      (Subtype.val ⁻¹' (stratZset SA hv s1 D I K x1)ᶜ)
      (Subtype.val ⁻¹' (stratZset SA hv s1 D I K x1)ᶜ) :=
  fun w hw h => hw ((eps_mem_zset (closedAtlas SA hv s1) I J K x1 g ⟨w.val.val.val, w.val.property⟩).1 h)

/-- Local lift of a point of `zset A1 I I x1` without requiring `x1 ∉ A1.boundary`. -/
private theorem exists_lift_closed (I J : Finset ι) (hIJ : I ⊆ J)
    (x1 : ↥(closedStratum SA.baseStrata s1))
    (hxJ : x1 ∈ (closedAtlas SA hv s1).regularImage J)
    (z : Slice (closedAtlas SA hv s1) I I) (hz : z ∈ zset (closedAtlas SA hv s1) I I x1) :
    ∃ (v : (closedAtlas SA hv s1).charts.space J)
      (hv' : v ∈ GA.extraZero (closedAtlas SA hv s1).charts I J),
      ((closedAtlas SA hv s1).transitions.psi I J hIJ ⟨v, hv'⟩).val =
        slicePoint (closedAtlas SA hv s1) I I z ∧
      v ∈ (closedAtlas SA hv s1).charts.reg J := by
  let A1 := closedAtlas SA hv s1
  obtain ⟨y1, hy1, hf1⟩ := hxJ
  obtain ⟨y', hf2, hf3⟩ :=
    (A1.compatible.2.1 ∅ I J (Finset.empty_subset I) hIJ y1 (A1.base x1)).1 hf1
  obtain ⟨x0, hx0, hf4⟩ := hz.2
  rw [Set.mem_singleton_iff.1 hx0] at hf4
  obtain ⟨h5, e5, p5⟩ := hf3
  obtain ⟨h6, e6, p6⟩ := hf4
  obtain ⟨g, _, hg⟩ := (A1.transitions.orbit ∅ I h5 ⟨y', e5⟩ ⟨_, e6⟩).1
    (Subtype.ext (p5.trans p6.symm))
  let g' : GA.Gamma A1.lab J := GA.gammaExtend A1.lab hIJ g
  have hres : GA.gammaRes A1.lab hIJ g' = g := by
    funext a
    show GA.gammaExtend A1.lab hIJ g ⟨a.val, hIJ a.2⟩ = g a
    unfold GA.gammaExtend; rw [dif_pos a.2]
  have hf5 := GA.Foot.act (P := A1.transitions) hIJ hf2 g'
  have e7 : A1.charts.resAct hIJ g' y' = slicePoint A1 I I z := by
    show A1.charts.act I (GA.gammaRes A1.lab hIJ g') y' = _
    rw [hres]; exact hg
  rw [e7] at hf5
  obtain ⟨_, hv', hp⟩ := hf5
  exact ⟨_, hv', hp, A1.charts.reg_act J g' y1 hy1⟩

/-- Stratified analogue of `Off.Nbhd`, using a stratified chart `Y0_s × E_{J\I}`. -/
structure StratNbhd (I J : Finset ι) (hIJ : I ⊆ J)
    (y0 : (closedAtlas SA hv s1).charts.space I) where
  Y0 : Type
  instM : MetricSpace Y0
  τ : Stratification Y0 S
  V : Set ((closedAtlas SA hv s1).charts.space J)
  isOpen : IsOpen V
  e : PartialHomeomorph ((closedAtlas SA hv s1).charts.space J)
    ({w : Y0 | τ.level w ≤ s1} × GA.E (closedAtlas SA hv s1).lab (J \ I))
  sub : V ⊆ e.source
  added : ∀ z ∈ e.source, (e z).2 = GA.added (closedAtlas SA hv s1).charts I J z
  hlev : ∀ z ∈ e.source, SA.chartLevel J z.val = τ.level (e z).1.val
  v : (closedAtlas SA hv s1).charts.space J
  mem : v ∈ V
  zero : v ∈ GA.extraZero (closedAtlas SA hv s1).charts I J
  foot : ((closedAtlas SA hv s1).transitions.psi I J hIJ ⟨v, zero⟩).val = y0
  reg : V ⊆ (closedAtlas SA hv s1).charts.reg J
  regfoot : ∀ z ∈ V, ∀ hz : z ∈ GA.extraZero (closedAtlas SA hv s1).charts I J,
    ((closedAtlas SA hv s1).transitions.psi I J hIJ ⟨z, hz⟩).val ∈
      (closedAtlas SA hv s1).charts.reg I
  free : ∀ g : GA.Gamma (closedAtlas SA hv s1).lab J,
    GA.gammaRes (closedAtlas SA hv s1).lab hIJ g = 1 →
    ∀ z ∈ V, (closedAtlas SA hv s1).charts.act J g z ∈ V → g = 1

private theorem exists_stratNbhd (I J : Finset ι) (hIJ : I ⊆ J)
    (x1 : ↥(closedStratum SA.baseStrata s1))
    (hxJ : x1 ∈ (closedAtlas SA hv s1).regularImage J)
    (z : Slice (closedAtlas SA hv s1) I I) (hz : z ∈ zset (closedAtlas SA hv s1) I I x1) :
    Nonempty (StratNbhd SA hv s1 I J hIJ (slicePoint (closedAtlas SA hv s1) I I z)) := by
  let A1 := closedAtlas SA hv s1
  obtain ⟨v, hv', hp, hr⟩ := exists_lift_closed SA hv s1 I J hIJ x1 hxJ z hz
  let zl : Slice A1 I J := ⟨⟨_, lift_mem A1 I J hIJ z v hv' hr hp⟩, z.property⟩
  obtain ⟨_, _, U, hUo, hvU, hUr, hUf⟩ := exists_shrunk A1 I J hIJ zl
  have hy0 : slicePoint A1 I I z ∈ A1.charts.reg I := VA.deform_reg A1 I I z.val
  obtain ⟨_, _, hfree⟩ := A1.lifts I J hIJ v _ ⟨hIJ, hv', hp⟩ hy0
  have hsep : ∀ g : GA.Gamma A1.lab J, ∃ S0 : Set (A1.charts.space J), IsOpen S0 ∧ v ∈ S0 ∧
      (GA.gammaRes A1.lab hIJ g = 1 → ∀ y ∈ S0, A1.charts.act J g y ∈ S0 → g = 1) := by
    intro g
    by_cases hg : GA.gammaRes A1.lab hIJ g = 1 ∧ g ≠ 1
    · have hne : v ≠ A1.charts.act J g v := fun h => hg.2 (hfree g hg.1 h.symm)
      haveI := A1.charts.hausdorff J
      obtain ⟨P, Q, hP, hQ, hvP, hvQ, hd⟩ := t2_separation hne
      refine ⟨P ∩ A1.charts.act J g ⁻¹' Q, hP.inter (hQ.preimage (A1.charts.act_continuous J g)),
        ⟨hvP, hvQ⟩, fun _ y hy hgy => ?_⟩
      exact absurd (hd.le_bot (⟨hgy.1, hy.2⟩ : A1.charts.act J g y ∈ P ∩ Q)) (fun h => h)
    · refine ⟨univ, isOpen_univ, mem_univ _, fun h y _ _ => ?_⟩
      by_contra hne; exact hg ⟨h, hne⟩
  choose S0 hSo hvS hS using hsep
  have hfoot_SA : GA.Foot SA.atlas.transitions I J v.val (slicePoint A1 I I z).val :=
    (foot_closed SA hv s1 I J _ _).mp ⟨hIJ, hv', hp⟩
  have hmk : ∀ {Y0 : Type} [MetricSpace Y0]
      (e0 : PartialHomeomorph (SA.atlas.charts.space J) (Y0 × GA.E SA.atlas.lab (J \ I)))
      (hve0 : v.val ∈ e0.source)
      (hadd0 : ∀ y ∈ e0.source, (e0 y).2 = GA.added SA.atlas.charts I J y)
      (τ : Stratification Y0 S)
      (hlev0 : ∀ y ∈ e0.source, SA.chartLevel J y = τ.level (e0 y).1),
      Nonempty (StratNbhd SA hv s1 I J hIJ (slicePoint A1 I I z)) := by
    intro Y0 _ e0 hve0 hadd0 τ hlev0
    let e := restrictChartToClosed SA hv s1 I J e0 τ hlev0 v hve0
    refine ⟨{
      Y0 := Y0
      instM := inferInstance
      τ := τ
      V := (⋂ g, S0 g) ∩ U ∩ e.source
      isOpen := ((isOpen_iInter_of_finite hSo).inter hUo).inter e.open_source
      e := e
      sub := inter_subset_right
      added := fun y hy => by
        rw [restrictChartToClosed_snd SA hv s1 I J e0 τ hlev0 v hve0 y hy]
        exact hadd0 y.val hy
      hlev := fun y hy => by
        rw [restrictChartToClosed_fst SA hv s1 I J e0 τ hlev0 v hve0 y hy]
        exact hlev0 y.val hy
      v := v
      mem := ⟨⟨mem_iInter.2 hvS, hvU⟩, hve0⟩
      zero := hv'
      foot := hp
      reg := fun y hy => hUr hy.1.2
      regfoot := fun y hy hy' => hUf y hy.1.2 hy'
      free := fun g hg y hy hgy => hS g hg y (mem_iInter.1 hy.1.1 g) (mem_iInter.1 hgy.1.1 g) }⟩
  rcases SA.stratified_lifts I J hIJ v.val (slicePoint A1 I I z).val hfoot_SA hy0 with
    ⟨n0, _, e0, hve0, hadd0, τ, _, _, _, hlev0⟩ |
    ⟨n0, _, e0, hve0, _, hadd0, τ, _, _, _, hlev0⟩
  · exact hmk e0 hve0 (fun y hy => (hadd0 y hy).1) τ hlev0
  · exact hmk e0 hve0 (fun y hy => (hadd0 y hy).1) τ hlev0

/-- Splitting `W_base × E_{univ \ I}` into `(W_base × E_{univ \ J}) × E_{J \ I}`. -/
private def splitStratM {W_base : Type} [TopologicalSpace W_base]
    (L : GA.Labels.{0,0} ι) (I J : Finset ι) (hIJ : I ⊆ J) :
    ((W_base × GA.E L (Finset.univ \ J)) × GA.E L (J \ I)) ≃ₜ
      (W_base × GA.E L (Finset.univ \ I)) where
  toFun p := (p.1.1, fun b =>
    if h : b.val ∈ J then p.2 ⟨b.val, Finset.mem_sdiff.2 ⟨h, (Finset.mem_sdiff.1 b.2).2⟩⟩
    else p.1.2 ⟨b.val, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h⟩⟩)
  invFun q := ((q.1, fun b => q.2 ⟨b.val, Finset.mem_sdiff.2 ⟨Finset.mem_univ _,
      fun h => (Finset.mem_sdiff.1 b.2).2 (hIJ h)⟩⟩),
    fun b => q.2 ⟨b.val, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, (Finset.mem_sdiff.1 b.2).2⟩⟩)
  left_inv p := by
    refine Prod.ext (Prod.ext rfl (funext fun b => ?_)) (funext fun b => ?_)
    · show dite _ _ _ = p.1.2 b; rw [dif_neg (Finset.mem_sdiff.1 b.2).2]
    · show dite _ _ _ = p.2 b; rw [dif_pos (Finset.mem_sdiff.1 b.2).1]
  right_inv q := by
    refine Prod.ext rfl (funext fun b => ?_)
    by_cases h : b.val ∈ J
    · simp only [dif_pos h]
    · simp only [dif_neg h]
  continuous_toFun := by
    refine Continuous.prod_mk (continuous_fst.comp continuous_fst) (continuous_pi fun b => ?_)
    by_cases h : b.val ∈ J
    · simp only [dif_pos h]; exact (continuous_apply _).comp continuous_snd
    · simp only [dif_neg h]; exact (continuous_apply _).comp (continuous_snd.comp continuous_fst)
  continuous_invFun :=
    (continuous_fst.prod_mk (continuous_pi fun _ => (continuous_apply _).comp continuous_snd)).prod_mk
      (continuous_pi fun _ => (continuous_apply _).comp continuous_snd)

/-- On a stratified neighbourhood `N.V`, `stratEpsOn` acts by `obsC R A1.lab (J \ I) g`
in EVERY degree `n : ℕ` (via `ActAll.acts_idProd_rhoMap`). -/
private theorem acts_chart_strata (D : Set S) (I J : Finset ι) (hIJ : I ⊆ J)
    (y0 : (closedAtlas SA hv s1).charts.space I)
    (N : StratNbhd SA hv s1 I J hIJ y0)
    (u0 : {w : ↥(strataSlice SA hv s1 D I J) | stratSlicePoint SA hv s1 D I J w ∈ N.V})
    (hu1 : u0.val.val.val.val.1 = 0)
    (g : GA.Gamma (closedAtlas SA hv s1).lab (J \ I)) (n : ℕ)
    (hmt : Set.MapsTo (stratEpsOn SA hv s1 D I J J g N.V) {u0}ᶜ {u0}ᶜ) :
    Acts R {u0}ᶜ (stratEpsOn SA hv s1 D I J J g N.V) hmt n
      (obsC R (closedAtlas SA hv s1).lab (J \ I) g) := by
  let A1 := closedAtlas SA hv s1
  letI : MetricSpace N.Y0 := N.instM
  let Y0_s := {w : N.Y0 | N.τ.level w ≤ s1}
  let W_base := {w : Y0_s | N.τ.level w.val ∈ D}
  let M := W_base × GA.E A1.lab (Finset.univ \ I)
  let U_chart : Set M :=
    {q | (q.1.val, (0 : GA.E A1.lab (J \ I))) ∈ N.e.target ∧
         N.e.symm (q.1.val, (0 : GA.E A1.lab (J \ I))) ∈ N.V}
  have hU_open' : IsOpen U_chart := by
    let f : M → ({w : N.Y0 | N.τ.level w ≤ s1} × GA.E A1.lab (J \ I)) :=
      fun q => (q.1.val, (0 : GA.E A1.lab (J \ I)))
    have hf : Continuous f :=
      (continuous_subtype_val.comp continuous_fst).prod_mk continuous_const
    have hset : U_chart = f ⁻¹' (N.e.target ∩ N.e.symm ⁻¹' N.V) := rfl
    rw [hset]
    exact (N.e.isOpen_inter_preimage_symm N.isOpen).preimage hf
  let toM : {w : ↥(strataSlice SA hv s1 D I J) | stratSlicePoint SA hv s1 D I J w ∈ N.V} → U_chart :=
    fun w =>
      ⟨(⟨(N.e (stratSlicePoint SA hv s1 D I J w.val)).1, by
          change N.τ.level (N.e (stratSlicePoint SA hv s1 D I J w.val)).1.val ∈ D
          rw [← N.hlev _ (N.sub w.property)]
          exact w.val.val.property⟩,
        fun b => w.val.val.val.val.1 ⟨b.val, Finset.mem_univ _⟩), by
        have hz : (N.e (stratSlicePoint SA hv s1 D I J w.val)).2 = 0 := by
          rw [N.added _ (N.sub w.property)]
          exact added_eq_zero A1 I J (slice_extraZero A1 I J ⟨w.val.val.val, w.val.property⟩)
        have heq : ((N.e (stratSlicePoint SA hv s1 D I J w.val)).1, (0 : GA.E A1.lab (J \ I))) =
            N.e (stratSlicePoint SA hv s1 D I J w.val) := Prod.ext rfl hz.symm
        refine ⟨?_, ?_⟩
        · change ((N.e _).1, (0 : GA.E A1.lab (J \ I))) ∈ N.e.target
          rw [heq]; exact N.e.map_source (N.sub w.property)
        · change N.e.symm ((N.e _).1, (0 : GA.E A1.lab (J \ I))) ∈ N.V
          rw [heq, N.e.left_inv (N.sub w.property)]; exact w.property⟩
  let invPt : U_chart → A1.charts.space J :=
    fun q => N.e.symm (q.val.1.val, (0 : GA.E A1.lab (J \ I)))
  have hinv_cont : Continuous invPt :=
    N.e.continuousOn_symm.comp_continuous
      (((continuous_subtype_val.comp continuous_fst).comp continuous_subtype_val).prod_mk continuous_const)
      (fun q => q.property.1)
  have hinv_ez : ∀ q : U_chart, invPt q ∈ GA.extraZero A1.charts I J := by
    intro q
    refine extraZero_of_added A1 I J ?_
    rw [← N.added _ (N.e.map_target q.property.1), N.e.right_inv q.property.1]
  have hinv_mem : ∀ q : U_chart,
      (fun a : ↥(Finset.univ : Finset ι) =>
          if h : a.val ∈ I then A1.charts.coord J ⟨a.val, hIJ h⟩ (invPt q)
          else q.val.2 ⟨a.val, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h⟩⟩,
        timeOne I, invPt q) ∈ VA.deform A1 I J := by
    intro q
    refine (VA.mem_deform A1 I J).2 ⟨hIJ, N.reg q.property.2, fun a => ?_, fun a ha => if_neg ha,
      fun a => ?_, ?_⟩
    · dsimp only [timeOne]; split_ifs <;> [exact zero_le_one; exact le_refl _]
    · dsimp only [timeOne]
      by_cases ha : a.val ∈ I
      · rw [if_pos ha, dif_pos ha, one_smul]
      · rw [if_neg ha, zero_smul]; exact hinv_ez q a ha
    · have key : ∀ K, K = I → ∃ y ∈ A1.charts.reg K, GA.Foot A1.transitions K J (invPt q) y := by
        intro K hK; subst hK
        exact ⟨_, N.regfoot _ q.property.2 (hinv_ez q), ⟨hIJ, hinv_ez q, rfl⟩⟩
      exact key _ (positiveIndex_timeOne I)
  have hinv_D : ∀ q : U_chart, (⟨_, hinv_mem q⟩ : ↥(VA.deform A1 I J)) ∈ strataDeform SA hv s1 D I J := by
    intro q
    change SA.chartLevel J (invPt q).val ∈ D
    rw [N.hlev _ (N.e.map_target q.property.1), N.e.right_inv q.property.1]
    exact q.val.1.property
  let invM : U_chart → {w : ↥(strataSlice SA hv s1 D I J) | stratSlicePoint SA hv s1 D I J w ∈ N.V} :=
    fun q => ⟨⟨⟨⟨_, hinv_mem q⟩, hinv_D q⟩, fun _ ha => if_pos ha⟩, q.property.2⟩
  have hcont_toM : Continuous toM := by
    dsimp only [toM]
    have hec : Continuous fun w : {w : ↥(strataSlice SA hv s1 D I J) | stratSlicePoint SA hv s1 D I J w ∈ N.V} =>
        N.e (stratSlicePoint SA hv s1 D I J w.val) :=
      N.e.continuousOn.comp_continuous ((continuous_stratSlicePoint SA hv s1 D I J).comp continuous_subtype_val)
        (fun w => N.sub w.property)
    have hf1 : Continuous fun w : {w : ↥(strataSlice SA hv s1 D I J) | stratSlicePoint SA hv s1 D I J w ∈ N.V} =>
        (N.e (stratSlicePoint SA hv s1 D I J w.val)).1 :=
      continuous_fst.comp hec
    have hf2 : Continuous fun w : {w : ↥(strataSlice SA hv s1 D I J) | stratSlicePoint SA hv s1 D I J w ∈ N.V} =>
        fun b : ↥(Finset.univ \ I) => w.val.val.val.val.1 ⟨b.val, Finset.mem_univ _⟩ :=
      continuous_pi fun b => (continuous_apply _).comp
        (continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
          (continuous_subtype_val.comp continuous_subtype_val))))
    exact ((hf1.subtype_mk _).prod_mk hf2).subtype_mk _
  have hcont_invM : Continuous invM := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk
      ((continuous_pi fun a => ?_).prod_mk (continuous_const.prod_mk hinv_cont)) _) _) _) _
    by_cases h : a.val ∈ I
    · simp only [dif_pos h]; exact (A1.charts.continuous_coord J ⟨a.val, hIJ h⟩).comp hinv_cont
    · simp only [dif_neg h]
      exact (continuous_apply _).comp (continuous_snd.comp continuous_subtype_val)
  let h : {w : ↥(strataSlice SA hv s1 D I J) | stratSlicePoint SA hv s1 D I J w ∈ N.V} ≃ₜ U_chart :=
    { toFun := toM
      invFun := invM
      left_inv := fun w => by
        have hpt : invPt (toM w) = stratSlicePoint SA hv s1 D I J w.val := by
          have hz : (N.e (stratSlicePoint SA hv s1 D I J w.val)).2 = 0 := by
            rw [N.added _ (N.sub w.property)]
            exact added_eq_zero A1 I J (slice_extraZero A1 I J ⟨w.val.val.val, w.val.property⟩)
          have heq : ((N.e (stratSlicePoint SA hv s1 D I J w.val)).1, (0 : GA.E A1.lab (J \ I))) =
              N.e (stratSlicePoint SA hv s1 D I J w.val) := Prod.ext rfl hz.symm
          change N.e.symm ((N.e _).1, 0) = _
          rw [heq, N.e.left_inv (N.sub w.property)]
        refine Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ hpt)))))
        · funext a
          dsimp only [invM]
          by_cases ha : a.val ∈ I
          · simp only [dif_pos ha, hpt]
            exact slice_coord A1 I J ⟨w.val.val.val, w.val.property⟩ ⟨a.val, hIJ ha⟩ ha
          · simp only [dif_neg ha]; rfl
        · exact (slice_time A1 I J ⟨w.val.val.val, w.val.property⟩).symm
      right_inv := fun q => by
        refine Subtype.ext (Prod.ext (Subtype.ext ?_) (funext fun b => ?_))
        · change (N.e (invPt q)).1 = q.val.1.val
          rw [N.e.right_inv q.property.1]
        · change dite _ _ _ = q.val.2 b
          rw [dif_neg (Finset.mem_sdiff.1 b.2).2]
      continuous_toFun := hcont_toM
      continuous_invFun := hcont_invM }
  let ρ : C(GA.E A1.lab (Finset.univ \ I), GA.E A1.lab (Finset.univ \ I)) :=
    GA.rhoMap A1.lab (Finset.univ \ I)
      (GA.gammaRes A1.lab (Finset.subset_univ (Finset.univ \ I)) (gext A1.lab (J \ I) g))
  have hρ : ∀ (e : GA.E A1.lab (Finset.univ \ I)) (b : ↥(Finset.univ \ I)),
      ρ e b = A1.lab.ρ b.val (gext A1.lab (J \ I) g ⟨b.val, Finset.mem_univ _⟩) (e b) :=
    fun _ _ => rfl
  let a0 : W_base := (h u0).val.1
  have hq0 : (h u0).val = (a0, 0) := by
    refine Prod.ext rfl (funext fun b => ?_)
    exact congrFun hu1 ⟨b.val, Finset.mem_univ _⟩
  have hρ0 : ρ 0 = 0 := map_zero (GA.rhoI A1.lab _ _)
  have hρinj : Function.Injective ρ := GA.rhoMap_injective _ _ _
  have hfM : Set.MapsTo (idProd W_base ρ)
      {((a0, 0) : M)}ᶜ {((a0, 0) : M)}ᶜ := by
    intro q hq e
    refine hq ?_
    have e' : (q.1, ρ q.2) = (a0, 0) := Set.mem_singleton_iff.1 e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e'
    exact Prod.ext e1 (hρinj (e2.trans hρ0.symm))
  let T := splitStratM A1.lab I J hIJ (W_base := W_base)
  let Z : Set (W_base × GA.E A1.lab (Finset.univ \ J)) := {(a0, 0)}
  have hZ : IsClosed Z := isClosed_singleton
  have hvec := ActAll.acts_idProd_rhoMap (R := R) A1.lab (J \ I) Z hZ g n
  have hTmem : ∀ p, T p ∈ ({((a0, 0) : M)}ᶜ : Set M) ↔
      p ∈ ((Z ×ˢ ({0} : Set (GA.E A1.lab (J \ I))))ᶜ : Set _) := by
    intro p
    have hT0 : T ((a0, 0), 0) = (a0, 0) := by
      refine Prod.ext rfl (funext fun b => ?_)
      change dite _ _ _ = (0 : GA.E A1.lab (Finset.univ \ I)) b
      by_cases hb : b.val ∈ J
      · rw [dif_pos hb]; rfl
      · rw [dif_neg hb]; rfl
    have heq : T p = (a0, 0) ↔ p = ((a0, 0), 0) :=
      ⟨fun hp => T.injective (hp.trans hT0.symm), fun hp => hp ▸ hT0⟩
    simp only [mem_compl_iff, mem_singleton_iff, mem_prod, Z, heq]
    constructor
    · rintro hp ⟨h1, h2⟩; exact hp (Prod.ext h1 h2)
    · rintro hp h; exact hp ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hTc : ∀ p, T (idProd (W_base × GA.E A1.lab (Finset.univ \ J))
      (GA.rhoMap A1.lab (J \ I) g) p) = idProd W_base ρ (T p) := by
    intro p
    refine Prod.ext rfl (funext fun b => ?_)
    show dite _ _ _ = ρ (T p).2 b
    rw [hρ]
    show dite _ _ _ = A1.lab.ρ b.val (gext A1.lab (J \ I) g ⟨b.val, Finset.mem_univ _⟩) (dite _ _ _)
    by_cases hb : b.val ∈ J
    · have hb' : b.val ∈ J \ I := Finset.mem_sdiff.2 ⟨hb, (Finset.mem_sdiff.1 b.2).2⟩
      rw [dif_pos hb, dif_pos hb, gext_in A1.lab (J \ I) g ⟨b.val, Finset.mem_univ _⟩ hb']; rfl
    · have hb' : b.val ∉ J \ I := fun c => hb (Finset.mem_sdiff.1 c).1
      rw [dif_neg hb, dif_neg hb, gext_out A1.lab (J \ I) g ⟨b.val, Finset.mem_univ _⟩ hb',
        map_one, ContinuousLinearMap.one_apply]; rfl
  have hM : Acts R {((a0, 0) : M)}ᶜ (idProd W_base ρ) hfM n (obsC R A1.lab (J \ I) g) :=
    acts_homeo _ _ _ (idProd W_base ρ) T _ hfM hTmem hTc n _ hvec
  exact acts_chartlike U_chart hU_open' h (stratEpsOn SA hv s1 D I J J g N.V)
    (idProd W_base ρ) u0 (a0, 0) hq0 hfM hmt (fun w => Prod.ext rfl (funext fun b => rfl)) n _ hM

/-- Global sheet over a neighbourhood of `stratZset D I I x1`, with `stratEpsOn` acting by
`obsC` in EVERY degree `n : ℕ`. -/
theorem exists_sheet_strata (D : Set S) (I J : Finset ι) (hIJ : I ⊆ J)
    (x1 : ↥(closedStratum SA.baseStrata s1))
    (hxI : x1 ∈ (closedAtlas SA hv s1).regularImage I)
    (hxJ : x1 ∈ (closedAtlas SA hv s1).regularImage J) :
    ∃ (W : Set ((closedAtlas SA hv s1).charts.space I)) (_ : IsOpen W)
      (lam : C({w : ↥(strataSlice SA hv s1 D I I) | stratSlicePoint SA hv s1 D I I w ∈ W},
               ↥(strataSlice SA hv s1 D I J))),
      (∀ w ∈ stratZset SA hv s1 D I I x1, stratSlicePoint SA hv s1 D I I w ∈ W) ∧
      (∀ w, stratPiS SA hv s1 D I J hIJ (lam w) = w.val) ∧
      (∀ g w, lam (stratEpsOn SA hv s1 D I J I g W w) =
        stratEpsS SA hv s1 D I J J g (lam w)) ∧
      (∀ (g : GA.Gamma (closedAtlas SA hv s1).lab (J \ I)) (n : ℕ),
        Acts R (Subtype.val ⁻¹' (stratZset SA hv s1 D I I x1)ᶜ)
          (stratEpsOn SA hv s1 D I J I g W)
          (mapsTo_stratEpsOn SA hv s1 D I J I g W x1) n
          (obsC R (closedAtlas SA hv s1).lab (J \ I) g)) := by
  let A1 := closedAtlas SA hv s1
  have hfin : (stratZset SA hv s1 D I I x1).Finite := by
    let toSl : ↥(strataSlice SA hv s1 D I I) → Slice A1 I I := fun w => ⟨w.val.val, w.property⟩
    have hinj : Function.Injective toSl := fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun x : Slice A1 I I => x.val) h))
    exact ((finite_slice_supp A1 I I x1).preimage (fun a _ b _ h => hinj h)).subset (fun _ hw => hw)
  haveI := hfin.fintype
  haveI := A1.charts.hausdorff I
  obtain ⟨Tsep, hTsep, hTd⟩ := (hfin.image (stratSlicePoint SA hv s1 D I I)).t2_separation
  have hN : ∀ z : ↥(stratZset SA hv s1 D I I x1),
      ∃ N : StratNbhd SA hv s1 I J hIJ (stratSlicePoint SA hv s1 D I I z.val),
        ∀ v ∈ N.V, ∀ hv' : v ∈ GA.extraZero A1.charts I J,
          (A1.transitions.psi I J hIJ ⟨v, hv'⟩).val ∈ Tsep (stratSlicePoint SA hv s1 D I I z.val) := by
    intro z
    obtain ⟨N⟩ := exists_stratNbhd SA hv s1 I J hIJ x1 hxJ ⟨z.val.val.val, z.val.property⟩ z.property
    have hc : Continuous fun p : GA.extraZero A1.charts I J =>
        (A1.transitions.psi I J hIJ p).val :=
      continuous_subtype_val.comp (A1.transitions.cont I J hIJ)
    obtain ⟨W0, hWo, hW0⟩ := isOpen_induced_iff.1 ((hTsep (stratSlicePoint SA hv s1 D I I z.val)).2.preimage hc)
    have hvW : N.v ∈ W0 := by
      have h1 : (⟨N.v, N.zero⟩ : GA.extraZero A1.charts I J) ∈
          (fun p : GA.extraZero A1.charts I J => (A1.transitions.psi I J hIJ p).val) ⁻¹'
            Tsep (stratSlicePoint SA hv s1 D I I z.val) := by
        show (A1.transitions.psi I J hIJ ⟨N.v, N.zero⟩).val ∈ Tsep (stratSlicePoint SA hv s1 D I I z.val)
        rw [N.foot]; exact (hTsep _).1
      exact (Set.ext_iff.mp hW0 ⟨N.v, N.zero⟩).mpr h1
    refine ⟨{ N with
      V := N.V ∩ W0
      isOpen := N.isOpen.inter hWo
      sub := inter_subset_left.trans N.sub
      mem := ⟨N.mem, hvW⟩
      reg := fun y hy => N.reg hy.1
      regfoot := fun y hy => N.regfoot y hy.1
      free := fun g hg y hy hgy => N.free g hg y hy.1 hgy.1 }, fun v hv hvz => ?_⟩
    have h1 : (⟨v, hvz⟩ : GA.extraZero A1.charts I J) ∈ Subtype.val ⁻¹' W0 := hv.2
    rwa [hW0] at h1
  choose N hNT using hN
  let V : Set (A1.charts.space J) := ⋃ z, (N z).V
  have hVo : IsOpen V := isOpen_iUnion fun z => (N z).isOpen
  have huniq : ∀ (z z' : ↥(stratZset SA hv s1 D I I x1)) (p : A1.charts.space I),
      p ∈ Tsep (stratSlicePoint SA hv s1 D I I z.val) →
      p ∈ Tsep (stratSlicePoint SA hv s1 D I I z'.val) → z = z' := by
    intro z z' p h1 h2
    have e : stratSlicePoint SA hv s1 D I I z.val = stratSlicePoint SA hv s1 D I I z'.val := by
      by_contra hne
      exact (hTd (mem_image_of_mem _ z.property) (mem_image_of_mem _ z'.property) hne).le_bot ⟨h1, h2⟩
    have e' := zset_point_injective A1 I x1 ⟨z.val.val.val, z.val.property⟩
      ⟨z'.val.val.val, z'.val.property⟩ z.property z'.property e
    exact Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun x : Slice A1 I I => x.val) e')))
  let f : {p : GA.extraZero A1.charts I J | p.val ∈ V} → A1.charts.space I :=
    fun p => (A1.transitions.psi I J hIJ p.val).val
  have hfc : Continuous f :=
    continuous_subtype_val.comp ((A1.transitions.cont I J hIJ).comp continuous_subtype_val)
  have hfo : IsOpenMap f :=
    ((A1.charts.foot_open I J hIJ).isOpenMap_subtype_val.comp
      (A1.transitions.opn I J hIJ)).comp (hVo.preimage continuous_subtype_val).isOpenMap_subtype_val
  have hfi : Function.Injective f := by
    intro p q h
    obtain ⟨z, hz⟩ := mem_iUnion.1 p.property
    obtain ⟨z', hz'⟩ := mem_iUnion.1 q.property
    have h1 := hNT z _ hz p.val.property
    have h2 := hNT z' _ hz' q.val.property
    change f p ∈ Tsep _ at h1; change f q ∈ Tsep _ at h2
    rw [← h] at h2
    obtain rfl := huniq z z' _ h1 h2
    obtain ⟨g, hg, hact⟩ := (A1.transitions.orbit I J hIJ p.val q.val).1 (Subtype.ext h)
    have hg1 : g = 1 := (N z).free g hg _ hz (by rw [hact]; exact hz')
    refine Subtype.ext (Subtype.ext ?_)
    rw [← hact, hg1, A1.charts.act_one]
  let e0 := Equiv.ofInjective f hfi
  let h0 : {p : GA.extraZero A1.charts I J | p.val ∈ V} ≃ₜ range f :=
    { e0 with
      continuous_toFun := hfc.subtype_mk _
      continuous_invFun := by
        rw [continuous_def]
        intro U0 hU0
        show IsOpen (e0.symm ⁻¹' U0)
        rw [← e0.image_eq_preimage]
        have e : e0 '' U0 = Subtype.val ⁻¹' (f '' U0) := by
          ext w; constructor
          · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
          · rintro ⟨a, ha, haw⟩; exact ⟨a, ha, Subtype.ext haw⟩
        rw [e]; exact (hfo U0 hU0).preimage continuous_subtype_val }
  have h0s : ∀ w : range f, f (h0.symm w) = w.val := fun w => congrArg Subtype.val (h0.apply_symm_apply w)
  have hWo : IsOpen (range f) := hfo.isOpen_range
  let lam0 : range f → A1.charts.space J := fun w => (h0.symm w).val.val
  have hl0 : Continuous lam0 :=
    continuous_subtype_val.comp (continuous_subtype_val.comp h0.symm.continuous)
  have hmem : ∀ w : {w : ↥(strataSlice SA hv s1 D I I) | stratSlicePoint SA hv s1 D I I w ∈ range f},
      (w.val.val.val.val.1, w.val.val.val.val.2.1, lam0 ⟨_, w.property⟩) ∈ VA.deform A1 I J := by
    intro w
    obtain ⟨z, hz⟩ := mem_iUnion.1 (h0.symm ⟨_, w.property⟩).property
    exact lift_mem A1 I J hIJ ⟨w.val.val.val, w.val.property⟩ _ (h0.symm ⟨_, w.property⟩).val.property
      ((N z).reg hz) (h0s ⟨_, w.property⟩)
  have hmemD : ∀ w : {w : ↥(strataSlice SA hv s1 D I I) | stratSlicePoint SA hv s1 D I I w ∈ range f},
      (⟨_, hmem w⟩ : ↥(VA.deform A1 I J)) ∈ strataDeform SA hv s1 D I J := by
    intro w
    have hfoot : GA.Foot SA.atlas.transitions I J (lam0 ⟨_, w.property⟩).val
        (stratSlicePoint SA hv s1 D I I w.val).val :=
      (foot_closed SA hv s1 I J _ _).mp ⟨hIJ, (h0.symm ⟨_, w.property⟩).val.property, h0s ⟨_, w.property⟩⟩
    change SA.chartLevel J (lam0 ⟨_, w.property⟩).val ∈ D
    rw [SA.agree.2.2 I J _ _ hfoot]
    exact w.val.val.property
  have hpc : Continuous fun w : {w : ↥(strataSlice SA hv s1 D I I) | stratSlicePoint SA hv s1 D I I w ∈ range f} =>
      (⟨stratSlicePoint SA hv s1 D I I w.val, w.property⟩ : range f) :=
    ((continuous_stratSlicePoint SA hv s1 D I I).comp continuous_subtype_val).subtype_mk _
  have hv_c : Continuous fun w : {w : ↥(strataSlice SA hv s1 D I I) | stratSlicePoint SA hv s1 D I I w ∈ range f} =>
      w.val.val.val.val :=
    continuous_subtype_val.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_subtype_val))
  let lam : C({w : ↥(strataSlice SA hv s1 D I I) | stratSlicePoint SA hv s1 D I I w ∈ range f},
              ↥(strataSlice SA hv s1 D I J)) :=
    ⟨fun w => ⟨⟨⟨_, hmem w⟩, hmemD w⟩, w.val.property⟩,
      Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk
        ((continuous_fst.comp hv_c).prod_mk
          ((continuous_fst.comp (continuous_snd.comp hv_c)).prod_mk (hl0.comp hpc))) _) _) _⟩
  have hpl : ∀ w, stratPiS SA hv s1 D I J hIJ (lam w) = w.val := fun w =>
    Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl (h0s ⟨_, w.property⟩)))))
  have heq : ∀ g w, lam (stratEpsOn SA hv s1 D I J I g (range f) w) =
      stratEpsS SA hv s1 D I J J g (lam w) := fun _ _ => rfl
  have hzW : ∀ w ∈ stratZset SA hv s1 D I I x1, stratSlicePoint SA hv s1 D I I w ∈ range f := fun w hw =>
    ⟨⟨⟨_, (N ⟨w, hw⟩).zero⟩, mem_iUnion.2 ⟨_, (N ⟨w, hw⟩).mem⟩⟩, (N ⟨w, hw⟩).foot⟩
  refine ⟨range f, hWo, lam, hzW, hpl, heq, fun g n => ?_⟩
  have hj : ∀ (z : ↥(stratZset SA hv s1 D I I x1))
      (u : {w : ↥(strataSlice SA hv s1 D I J) | stratSlicePoint SA hv s1 D I J w ∈ (N z).V}),
      stratSlicePoint SA hv s1 D I I (stratPiS SA hv s1 D I J hIJ u.val) ∈ range f := fun z u =>
    ⟨⟨⟨_, slice_extraZero A1 I J ⟨u.val.val.val, u.val.property⟩⟩, mem_iUnion.2 ⟨z, u.property⟩⟩, rfl⟩
  let jm : ∀ z : ↥(stratZset SA hv s1 D I I x1),
      C({w : ↥(strataSlice SA hv s1 D I J) | stratSlicePoint SA hv s1 D I J w ∈ (N z).V},
        {w : ↥(strataSlice SA hv s1 D I I) | stratSlicePoint SA hv s1 D I I w ∈ range f}) := fun z =>
    ⟨fun u => ⟨stratPiS SA hv s1 D I J hIJ u.val, hj z u⟩,
      ((stratPiS SA hv s1 D I J hIJ).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hlj : ∀ (z : ↥(stratZset SA hv s1 D I I x1))
      (u : {w : ↥(strataSlice SA hv s1 D I J) | stratSlicePoint SA hv s1 D I J w ∈ (N z).V}),
      lam (jm z u) = u.val := by
    intro z u
    let a : {p : GA.extraZero A1.charts I J | p.val ∈ V} :=
      ⟨⟨_, slice_extraZero A1 I J ⟨u.val.val.val, u.val.property⟩⟩, mem_iUnion.2 ⟨z, u.property⟩⟩
    have e1 : (⟨stratSlicePoint SA hv s1 D I I (jm z u).val, (jm z u).property⟩ : range f) = h0 a :=
      Subtype.ext rfl
    have e2 : lam0 ⟨_, (jm z u).property⟩ = stratSlicePoint SA hv s1 D I J u.val := by
      show (h0.symm ⟨_, (jm z u).property⟩).val.val = _
      rw [e1, h0.symm_apply_apply]; rfl
    exact Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl e2))))
  have hjT : ∀ (z : ↥(stratZset SA hv s1 D I I x1))
      (u : {w : ↥(strataSlice SA hv s1 D I J) | stratSlicePoint SA hv s1 D I J w ∈ (N z).V}),
      stratSlicePoint SA hv s1 D I I (jm z u).val ∈ Tsep (stratSlicePoint SA hv s1 D I I z.val) :=
    fun z u => hNT z _ u.property (slice_extraZero A1 I J ⟨u.val.val.val, u.val.property⟩)
  have hrange : ∀ (z : ↥(stratZset SA hv s1 D I I x1))
      (w : {w : ↥(strataSlice SA hv s1 D I I) | stratSlicePoint SA hv s1 D I I w ∈ range f}),
      w ∈ range (jm z) ↔ stratSlicePoint SA hv s1 D I I w.val ∈ Tsep (stratSlicePoint SA hv s1 D I I z.val) := by
    intro z w
    constructor
    · rintro ⟨u, rfl⟩; exact hjT z u
    · intro hw
      obtain ⟨z', hz'⟩ := mem_iUnion.1 (h0.symm ⟨_, w.property⟩).property
      have h1 : stratSlicePoint SA hv s1 D I I w.val ∈ Tsep (stratSlicePoint SA hv s1 D I I z'.val) := by
        have := hNT z' _ hz' (h0.symm ⟨_, w.property⟩).val.property
        change f (h0.symm ⟨_, w.property⟩) ∈ Tsep _ at this
        rwa [h0s] at this
      obtain rfl := huniq z z' _ hw h1
      exact ⟨⟨lam w, hz'⟩, Subtype.ext (hpl w)⟩
  have hrm : ∀ (z : ↥(stratZset SA hv s1 D I I x1)) (w : range (jm z)),
      stratSlicePoint SA hv s1 D I J (lam w.val) ∈ (N z).V := by
    intro z w; obtain ⟨u, hu⟩ := w.property; rw [← hu, hlj]; exact u.property
  let qm : ∀ z : ↥(stratZset SA hv s1 D I I x1),
      C(range (jm z), {w : ↥(strataSlice SA hv s1 D I J) | stratSlicePoint SA hv s1 D I J w ∈ (N z).V}) :=
    fun z => ⟨fun w => ⟨lam w.val, hrm z w⟩, (lam.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hcov : ∀ w : {w : ↥(strataSlice SA hv s1 D I I) | stratSlicePoint SA hv s1 D I I w ∈ range f},
      ∃ z, w ∈ range (jm z) := by
    intro w
    obtain ⟨z, hz⟩ := mem_iUnion.1 (h0.symm ⟨_, w.property⟩).property
    refine ⟨z, (hrange z w).2 ?_⟩
    have := hNT z _ hz (h0.symm ⟨_, w.property⟩).val.property
    change f (h0.symm ⟨_, w.property⟩) ∈ Tsep _ at this
    rwa [h0s] at this
  have hro : ∀ z : ↥(stratZset SA hv s1 D I I x1), IsOpen (range (jm z)) := by
    intro z
    have e : range (jm z) =
        (fun w : {w : ↥(strataSlice SA hv s1 D I I) | stratSlicePoint SA hv s1 D I I w ∈ range f} =>
          stratSlicePoint SA hv s1 D I I w.val) ⁻¹' Tsep (stratSlicePoint SA hv s1 D I I z.val) :=
      Set.ext fun w => hrange z w
    rw [e]; exact (hTsep _).2.preimage ((continuous_stratSlicePoint SA hv s1 D I I).comp continuous_subtype_val)
  have hdisj : ∀ (s t : ↥(stratZset SA hv s1 D I I x1))
      (w : {w : ↥(strataSlice SA hv s1 D I I) | stratSlicePoint SA hv s1 D I I w ∈ range f}),
      w ∈ range (jm s) → w ∈ range (jm t) → s = t := fun s t w hs ht =>
    huniq s t _ ((hrange s w).1 hs) ((hrange t w).1 ht)
  let P : Pieces {w : ↥(strataSlice SA hv s1 D I I) | stratSlicePoint SA hv s1 D I I w ∈ range f}
      ↥(stratZset SA hv s1 D I I x1)
      (fun z => {w : ↥(strataSlice SA hv s1 D I J) | stratSlicePoint SA hv s1 D I J w ∈ (N z).V}) :=
    { j := jm
      q := qm
      jq := fun z w => Subtype.ext (hpl w.val)
      qj := fun z u => Subtype.ext (hlj z u)
      closed := fun z => by
        rw [← isOpen_compl_iff]
        have e : (range (jm z))ᶜ = ⋃ t ∈ ({z}ᶜ : Set ↥(stratZset SA hv s1 D I I x1)), range (jm t) := by
          ext w
          simp only [mem_compl_iff, mem_iUnion, mem_singleton_iff, exists_prop]
          constructor
          · intro h; obtain ⟨t, ht⟩ := hcov w; exact ⟨t, fun e => h (e ▸ ht), ht⟩
          · rintro ⟨t, ht, h⟩ h'; exact ht (hdisj t z w h h')
        rw [e]; exact isOpen_biUnion fun t _ => hro t
      disj := hdisj
      cover := hcov }
  refine P.acts _ (stratEpsOn SA hv s1 D I J I g (range f))
    (mapsTo_stratEpsOn SA hv s1 D I J I g (range f) x1)
    (fun z => stratEpsOn SA hv s1 D I J J g (N z).V)
    (fun z u hu h => hu ((eps_mem_zset A1 I J I x1 g ⟨(stratPiS SA hv s1 D I J hIJ u.val).val.val,
      (stratPiS SA hv s1 D I J hIJ u.val).property⟩).1 h))
    (fun z u => rfl) n _ (fun z => ?_)
  have hz1 : (N z).v ∈ (N z).V := (N z).mem
  have hu0_mem : (z.val.val.val.val.1, z.val.val.val.val.2.1, (N z).v) ∈ VA.deform A1 I J :=
    lift_mem A1 I J hIJ ⟨z.val.val.val, z.val.property⟩ (N z).v (N z).zero ((N z).reg hz1) (N z).foot
  have hu0_D : (⟨_, hu0_mem⟩ : ↥(VA.deform A1 I J)) ∈ strataDeform SA hv s1 D I J := by
    have hfoot : GA.Foot SA.atlas.transitions I J (N z).v.val (stratSlicePoint SA hv s1 D I I z.val).val :=
      (foot_closed SA hv s1 I J _ _).mp ⟨hIJ, (N z).zero, (N z).foot⟩
    change SA.chartLevel J (N z).v.val ∈ D
    rw [SA.agree.2.2 I J _ _ hfoot]
    exact z.val.val.property
  let u0 : {w : ↥(strataSlice SA hv s1 D I J) | stratSlicePoint SA hv s1 D I J w ∈ (N z).V} :=
    ⟨⟨⟨⟨_, hu0_mem⟩, hu0_D⟩, z.val.property⟩, hz1⟩
  have hset : jm z ⁻¹' (Subtype.val ⁻¹' (stratZset SA hv s1 D I I x1)ᶜ) = {u0}ᶜ := by
    ext u
    simp only [mem_preimage, mem_compl_iff, mem_singleton_iff]
    refine not_congr ⟨fun hu => ?_, fun hu => by
      rw [hu]
      have : stratPiS SA hv s1 D I J hIJ u0.val = z.val :=
        Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl (N z).foot))))
      show stratPiS SA hv s1 D I J hIJ u0.val ∈ stratZset SA hv s1 D I I x1
      rw [this]; exact z.property⟩
    have hz' : stratPiS SA hv s1 D I J hIJ u.val = z.val := by
      have h1 : stratSlicePoint SA hv s1 D I I (jm z u).val ∈
          Tsep (stratSlicePoint SA hv s1 D I I z.val) := hjT z u
      have h2 : stratSlicePoint SA hv s1 D I I (jm z u).val ∈
          Tsep (stratSlicePoint SA hv s1 D I I (⟨stratPiS SA hv s1 D I J hIJ u.val, hu⟩ :
            ↥(stratZset SA hv s1 D I I x1)).val) := (hTsep _).1
      exact congrArg Subtype.val (huniq ⟨stratPiS SA hv s1 D I J hIJ u.val, hu⟩ z _ h2 h1)
    have hpt : stratSlicePoint SA hv s1 D I J u.val = (N z).v := by
      have hpsi : (A1.transitions.psi I J hIJ ⟨stratSlicePoint SA hv s1 D I J u.val,
            slice_extraZero A1 I J ⟨u.val.val.val, u.val.property⟩⟩).val =
          (A1.transitions.psi I J hIJ ⟨(N z).v, (N z).zero⟩).val := by
        rw [(N z).foot]
        exact congrArg (stratSlicePoint SA hv s1 D I I) hz'
      obtain ⟨k, hk, hact⟩ := (A1.transitions.orbit I J hIJ
        ⟨stratSlicePoint SA hv s1 D I J u.val, slice_extraZero A1 I J ⟨u.val.val.val, u.val.property⟩⟩
        ⟨(N z).v, (N z).zero⟩).1 (Subtype.ext hpsi)
      have hk1 : k = 1 := (N z).free k hk _ u.property (by rw [hact]; exact hz1)
      have : A1.charts.act J k (stratSlicePoint SA hv s1 D I J u.val) = (N z).v := hact
      rwa [hk1, A1.charts.act_one] at this
    exact Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext
      (Prod.ext (congrArg (fun w : ↥(strataSlice SA hv s1 D I I) => w.val.val.val.1) hz')
        (Prod.ext (congrArg (fun w : ↥(strataSlice SA hv s1 D I I) => w.val.val.val.2.1) hz') hpt)))))
  have hmt0 : Set.MapsTo (stratEpsOn SA hv s1 D I J J g (N z).V) {u0}ᶜ {u0}ᶜ := by
    rw [← hset]
    intro u hu h
    exact hu ((eps_mem_zset A1 I J I x1 g ⟨(stratPiS SA hv s1 D I J hIJ u.val).val.val,
      (stratPiS SA hv s1 D I J hIJ u.val).property⟩).1 h)
  exact acts_congr_set hset (hB := hmt0)
    (acts_chart_strata SA hv s1 R D I J hIJ _ (N z) u0 z.property.1 g n hmt0)

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.QuotSheet

end
