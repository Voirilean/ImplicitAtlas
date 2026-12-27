import Mathlib
import ImplicitAtlas.Specs.Full.GA.OrientationBaseChange
import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Specs.Full.VA.RegularPointCount
import ImplicitAtlas.Specs.Full.FA.ResolutionData
import ImplicitAtlas.Specs.Full.FA.RegularCounting
import ImplicitAtlas.Specs.Full.FA.RegularAugmented
import ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Reduce.Main
import ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Augmented.Basic
import ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Count.Points
import ImplicitAtlas.Impl.Full.VA.RegularPointCount.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualInput.Basic

/-!
Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6), (7.8.2),
second step: on the augmented complex `[X]^vir = [X]`, so the coefficient of `s_* λ` against the
fundamental cycle is the signed count of the points of the moduli space.
-/

noncomputable section

namespace ImplicitAtlas.Full.FA.RegularMatrixCoefficient

open CategoryTheory
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
  ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Count
open scoped Classical TensorProduct

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

/-- The point of `X(f σ, p, q)` below a point of the top closed stratum of the pulled back atlas,
read through an identification of the pullback. -/
abbrev basePoint {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
    {ω : CornerAtlas.EquivariantCoherentOrientation E A}
    {Y : SemiBase.{0}} {f : SemiBase.Hom Y Z}
    {F : EquivariantFlowCategoryDiagram Y (Generators.pullback f P) H}
    {B : EquivariantCornerAtlas F} {c : CornerAtlas.EquivariantCoherentOrientation F B}
    (pid : PullbackIdentification A ω f B c) (t : FlowTriple (Generators.pullback f P))
    (s : F.X.Strata t) (x : CornerSpace F.toFlowCategoryDiagram t s) :
    E.X.obj (t.along f) :=
  (pid.e t s x).val

/-- The remaining input of the parent card: a functional on the orientation fibres of `ω`, built
from `E`, `A`, `ω` only, which is the coefficient read by `IntValue` at interior points. -/
def OrientEvalStatement : Prop :=
  ∀ (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type) [Group H]
    (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
    (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (R : Type) [CommRing R], IsEverywhereRegular A.toCornerAtlas →
    ∃ orientEval : ∀ (t : FlowTriple P) (h : E.X.Supp t)
        (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
        ↥((ω.O t (FModule.Strata.top E.X t h)).fiber x) →ₗ[ℤ] ℤ,
    ∀ {n : ℕ} (ρ : ResolutionData E A ω R n)
      (pid : PullbackIdentification A ω ρ.toSemiMap.toHom ρ.pullbackAtlas ρ.pullbackOrientation)
      (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) (ht : t.vdim = 0)
      (hs : ρ.pullbackDiagram.toFlowCategoryDiagram.X.Supp t)
      (hE : E.X.Supp (t.along ρ.toSemiMap.toHom)),
      letI : ∀ t, Finite (ρ.subAtlasB.index t) :=
        Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
      let top := FModule.Strata.top ρ.pullbackDiagram.toFlowCategoryDiagram.X t hs
      let B := closedA ρ.augData t (le_refl top)
      (ρ.subAtlasB.atlas t top).baseStrata.dim ⟨top, le_refl top⟩ = 0 →
      B.charts.reg ∅ = Set.univ → B.boundary = ∅ →
      ∀ x : ↥(VA.closedStratum (ρ.subAtlasB.atlas t top).baseStrata ⟨top, le_refl top⟩),
        ∃ (y : B.Regular ∅) (p : GA.Foot B.transitions ∅ ∅ y.val (B.base x))
          (hy : y.val ∉ B.charts.bd ∅) (w : GA.ObsLine B.lab ∅ R)
          (c : GA.interiorLine B ∅ y R),
          IsPtClass R (0 : GA.E B.lab ∅) (GA.dimE B.lab ∅) w ∧
          IsPtClass R y (GA.regDim B ∅) c ∧
          ResolutionPinning.IntValue ρ.augData top
            (ρ.pullbackAtlas.atlas t top).atlas (ρ.pullbackOrientation.O t top)
            (ρ.pullbackOrientation.isOrientation t top)
            (fun a => ⟨a.1, (ρ.subAtlasB_index a.1.1.triple a.2).val⟩)
            (fun J => ⟨fun z => ρ.subAtlasB_chartHomeo t top J z.val,
              (ρ.subAtlasB_chartHomeo t top J).continuous.comp continuous_subtype_val⟩)
            x ((1 : R) ⊗ₜ[ℤ] ρ.pullbackOrientation.ω t hs x.val) ∅ y hy w
            (((orientWeight E ω orientEval (t.along ρ.toSemiMap.toHom) hE
              (basePoint pid t top x.val) : ℤ) : R) • c)

section Coeff

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
  (E : EquivariantFlowCategoryDiagram Z P H) (A : EquivariantCornerAtlas E)
  (ω : CornerAtlas.EquivariantCoherentOrientation E A)

/-- The coefficient of the orientation identification of a stratum atlas at the empty chart, with
respect to the point classes.  It depends only on `A` and `ω`. -/
def coeff (t : FlowTriple P) (s : E.X.Strata t)
    (x : CornerSpace E.toFlowCategoryDiagram t s) : ↥((ω.O t s).fiber x) →ₗ[ℤ] ℤ :=
  ptCoeff (A.atlas t s).atlas (ω.O t s) (ω.isOrientation t s) x

theorem coeff_congr (t : FlowTriple P) {s s' : E.X.Strata t} (h : s = s')
    (a : CornerSpace E.toFlowCategoryDiagram t s)
    (b : CornerSpace E.toFlowCategoryDiagram t s')
    (u : (ω.O t s).fiber a) (v : (ω.O t s').fiber b) (hab : a.val = b.val) (huv : HEq u v) :
    coeff E A ω t s a u = coeff E A ω t s' b v := by
  subst h
  obtain rfl : a = b := Subtype.ext hab
  rw [eq_of_heq huv]

end Coeff

/-- A map of regular loci carries the point class to the point class. -/
theorem interiorLineMap_pt {X X' ι κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace X'] [CompactSpace X'] [T2Space X'] [DecidableEq ι] [DecidableEq κ]
    {d d' : ℤ} (𝔄 : GA.Atlas X ι d) (𝔅 : GA.Atlas X' κ d') {I : Finset ι} {J : Finset κ}
    {y : 𝔄.Regular I} {y' : 𝔅.Regular J} (χ : C(𝔄.Regular I, 𝔅.Regular J))
    (hχ : Set.MapsTo χ {y}ᶜ {y'}ᶜ) (hb : y.val ∉ 𝔄.charts.bd I) (hb' : y'.val ∉ 𝔅.charts.bd J)
    (hn : GA.regDim 𝔄 I = GA.regDim 𝔅 J) (hy : χ y = y') (c : GA.interiorLine 𝔄 I y ℤ)
    (hc : IsPtClass ℤ y (GA.regDim 𝔄 I) c) :
    ∃ c' : GA.interiorLine 𝔅 J y' ℤ, IsPtClass ℤ y' (GA.regDim 𝔅 J) c' ∧
      (interiorLineMap 𝔄 𝔅 χ hχ hb hb' hn).hom
          ((eqToHom (GA.chartLine_of_not_bd 𝔄 I y hb ℤ).symm).hom c) =
        (eqToHom (GA.chartLine_of_not_bd 𝔅 J y' hb' ℤ).symm).hom c' := by
  have e : (HA.singularPair ℤ ({y'}ᶜ : Set (𝔅.Regular J))).homology (GA.regDim 𝔄 I) =
      GA.interiorLine 𝔅 J y' ℤ := by
    unfold GA.interiorLine
    rw [hn]
  refine ⟨(eqToHom e).hom ((HomologicalComplex.homologyMap (HA.pairMap ℤ _ _ χ hχ)
    (GA.regDim 𝔄 I)).hom c), isPt_eqToHom ℤ y' hn (isPt_map ℤ y y' χ hy hχ hc) e, ?_⟩
  have key : eqToHom (GA.chartLine_of_not_bd 𝔄 I y hb ℤ).symm ≫
        interiorLineMap 𝔄 𝔅 χ hχ hb hb' hn =
      HomologicalComplex.homologyMap (HA.pairMap ℤ _ _ χ hχ) (GA.regDim 𝔄 I) ≫ eqToHom e ≫
        eqToHom (GA.chartLine_of_not_bd 𝔅 J y' hb' ℤ).symm := by
    unfold interiorLineMap
    rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact ConcreteCategory.congr_hom key c

/-- A map of obstruction spaces keeping the origin carries the point class to the point class. -/
theorem obsLineMap_pt {ι κ : Type} {L : GA.Labels.{0, 0} ι} {M : GA.Labels.{0, 0} κ}
    {I : Finset ι} {J : Finset κ} (φ : C(GA.E L I, GA.E M J)) (hφ : Set.MapsTo φ {0}ᶜ {0}ᶜ)
    (hd : GA.dimE L I = GA.dimE M J) (h0 : φ 0 = 0) (c : GA.ObsLine L I ℤ)
    (hc : IsPtClass ℤ (0 : GA.E L I) (GA.dimE L I) c) :
    IsPtClass ℤ (0 : GA.E M J) (GA.dimE M J) ((obsLineMap φ hφ hd).hom c) := by
  have key : ∀ e : (HA.singularPair ℤ ({0}ᶜ : Set (GA.E M J))).homology (GA.dimE L I) =
        GA.ObsLine M J ℤ,
      IsPtClass ℤ (0 : GA.E M J) (GA.dimE M J)
        ((HomologicalComplex.homologyMap (HA.pairMap ℤ ({0}ᶜ : Set (GA.E L I))
          ({0}ᶜ : Set (GA.E M J)) φ hφ) (GA.dimE L I) ≫ eqToHom e).hom c) := fun e =>
    isPt_eqToHom ℤ (0 : GA.E M J) hd (isPt_map ℤ (0 : GA.E L I) (0 : GA.E M J) φ h0 hφ hc) e
  exact key _

theorem eqToHom_cancel {M N : ModuleCat.{0} ℤ} (e : M = N) (x : M) :
    (eqToHom e.symm).hom ((eqToHom e).hom x) = x := by
  subst e
  rfl

theorem eqToHom_cancel' {M N : ModuleCat.{0} ℤ} (e : M = N) (x : N) :
    (eqToHom e).hom ((eqToHom e.symm).hom x) = x := by
  subst e
  rfl

/-- The coefficient built from `A` and `ω` is the value read by `IntValue`. -/
theorem orientEval_proved : OrientEvalStatement := by
  intro X P H _ E A ω R _ hreg
  refine ⟨fun t h x => coeff E A ω t (FModule.Strata.top E.X t h) x, ?_⟩
  intro n ρ pid t ht hs hE
  letI : ∀ t, Finite (ρ.subAtlasB.index t) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  intro top B hdB hregB hbdB x
  have htE : (t.along ρ.toSemiMap.toHom).vdim = 0 := (vdim_along _ t).trans ht
  -- the point of the closed stratum atlas
  let y : B.Regular ∅ := ⟨B.base x, by rw [hregB]; trivial⟩
  have p : GA.Foot B.transitions ∅ ∅ y.val (B.base x) := (B.compatible.1 ∅ _ _).2 rfl
  have hy : y.val ∉ B.charts.bd ∅ := by
    intro h
    have : x ∈ B.boundary := h
    rw [hbdB] at this
    exact this
  -- the same point in the pulled back atlas
  set pA := (ρ.pullbackAtlas.atlas t top).atlas with hpA_def
  let f : cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index t top →
      cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.pullbackAtlas.index t top :=
    fun a => ⟨a.1, (ρ.subAtlasB_index a.1.1.triple a.2).val⟩
  obtain ⟨-, -, -, -, -, hregR, hbdR, -, -, -, hbaseR⟩ := ρ.subAtlasB_isRestriction t top
  set hh := ρ.subAtlasB_chartHomeo t top ∅ with hhh
  let y' : pA.Regular (Finset.image f ∅) := ⟨hh y.val.val, (hregR ∅ y.val.val).1 y.2⟩
  have hJ₁ : ∀ b, b ∉ Finset.image f ∅ := fun b h => by
    obtain ⟨a, ha, -⟩ := Finset.mem_image.1 h
    exact Finset.not_mem_empty a ha
  have hy' : y'.val ∉ pA.charts.bd (Finset.image f ∅) := by
    intro h
    apply hy
    have h1 : y.val.val ∈ (ρ.subAtlasB.atlas t top).atlas.charts.bd ∅ := (hbdR ∅ y.val.val).2 h
    have h2 : (ρ.subAtlasB.atlas t top).chartLevel ∅ y.val.val ∈
        (ρ.subAtlasB.atlas t top).baseStrata.boundary :=
      (Set.ext_iff.1 ((ρ.subAtlasB.atlas t top).chart_bd ∅) y.val.val).2 h1
    have hb : (ρ.subAtlasB.atlas t top).baseStrata.boundary =
        ((ρ.pullbackDiagram.toFlowCategoryDiagram.stratification t).restrictClosed top).boundary :=
      congrArg (fun σ => σ.boundary) (ρ.subAtlasB.baseStrata_eq t top)
    exact (Set.ext_iff.1 hb _).1 h2
  have hb0 : pA.base x.val = y'.val := (eq_of_heq (hbaseR x.val x.val rfl)).symm
  have hf' : GA.Foot pA.transitions ∅ (Finset.image f ∅) y'.val (pA.base x.val) :=
    (pA.compatible.1 ∅ (pA.base x.val) y'.val).2 hb0
  -- the maps of obstruction spaces and of regular loci
  let φ : C(GA.E B.lab ∅, GA.E pA.lab (Finset.image f ∅)) := ContinuousMap.const _ 0
  have hφ : Set.MapsTo φ {0}ᶜ {0}ᶜ := fun v hv =>
    absurd (show v = 0 from funext fun a => absurd a.2 (Finset.not_mem_empty _)) hv
  have hd : GA.dimE B.lab ∅ = GA.dimE pA.lab (Finset.image f ∅) := by simp [GA.dimE]
  let χ : C(B.Regular ∅, pA.Regular (Finset.image f ∅)) :=
    ⟨fun z => ⟨hh z.val.val, (hregR ∅ z.val.val).1 z.2⟩,
      Continuous.subtype_mk (hh.continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)) _⟩
  have hχy : χ y = y' := rfl
  have hχ : Set.MapsTo χ {y}ᶜ {y'}ᶜ := by
    intro z hz h
    apply hz
    have h1 : hh z.val.val = hh y.val.val := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext (hh.injective h1))
  have htop0 : top.codim = 0 :=
    (FModule.Strata.codim_eq_zero_iff ρ.pullbackDiagram.toFlowCategoryDiagram.X t hs top).2 rfl
  have hdA : cornerDim ρ.pullbackDiagram.toFlowCategoryDiagram t top = 0 := by
    unfold cornerDim
    rw [htop0, ht]
    simp
  have hn : GA.regDim B ∅ = GA.regDim pA (Finset.image f ∅) := by
    unfold GA.regDim
    exact congrArg₂ (fun a b : ℤ => (a + b).toNat) (hdB.trans hdA.symm)
      (congrArg (Nat.cast : ℕ → ℤ) hd)
  -- the stratum of `(fσ,p,q)` below the top one
  have htop' : pid.κ t top = FModule.Strata.top E.X (t.along ρ.toSemiMap.toHom) hE :=
    le_antisymm (FModule.Strata.le_top E.X _ hE _) (by
      have := (pid.κ t).monotone (FModule.Strata.le_top ρ.pullbackDiagram.toFlowCategoryDiagram.X
        t hs ((pid.κ t).symm (FModule.Strata.top E.X (t.along ρ.toSemiMap.toHom) hE)))
      rwa [OrderIso.apply_symm_apply] at this)
  have hdE : cornerDim E.toFlowCategoryDiagram (t.along ρ.toSemiMap.toHom) (pid.κ t top) = 0 := by
    have : (pid.κ t top).codim = 0 := by
      rw [htop']
      exact (FModule.Strata.codim_eq_zero_iff E.X _ hE _).2 rfl
    unfold cornerDim
    rw [this, htE]
    simp
  set aE := (A.atlas (t.along ρ.toSemiMap.toHom) (pid.κ t top)).atlas with haE
  have hregE : ∀ z : aE.charts.space ∅, z ∈ aE.charts.reg ∅ := fun z =>
    hreg (t.along ρ.toSemiMap.toHom) (pid.κ t top) ∅ z
  have hdiscE : DiscreteTopology (aE.charts.space ∅) := discrete_empty aE hdE hregE
  obtain ⟨-, -, -, -, -, hregP, hbdP, -, -, -, hbaseP⟩ := pid.h_restriction t top
  set J₂ := Finset.image (pid.r t top) (Finset.image f ∅) with hJ₂
  have hJ₂0 : J₂ = ∅ := by rw [hJ₂, Finset.image_empty, Finset.image_empty]
  set hp := pid.h t top (Finset.image f ∅) with hhp
  set xE := pid.e t top x.val with hxE
  let yE : aE.Regular J₂ := ⟨hp y'.val, (hregP (Finset.image f ∅) y'.val).1 y'.2⟩
  have hbE : yE.val ∉ aE.charts.bd J₂ := fun h => hy' ((hbdP (Finset.image f ∅) y'.val).2 h)
  have hfE : GA.Foot aE.transitions ∅ J₂ yE.val (aE.base xE) := by
    have h1 : HEq (pid.h t top ∅ (pA.base x.val)) (aE.base xE) :=
      hbaseP x.val xE (pid.e_point t top x.val)
    have h2 : aE.base xE = pid.h t top ∅ y'.val :=
      (eq_of_heq h1).symm.trans (congrArg (pid.h t top ∅) hb0)
    exact (aE.compatible.1 ∅ (aE.base xE) yE.val).2 h2
  let φ₂ : C(GA.E pA.lab (Finset.image f ∅), GA.E aE.lab J₂) := ContinuousMap.const _ 0
  have hφ₂ : Set.MapsTo φ₂ {0}ᶜ {0}ᶜ := fun v hv =>
    absurd (show v = 0 from funext fun a => absurd a.2 (hJ₁ a.1)) hv
  have hd₂ : GA.dimE pA.lab (Finset.image f ∅) = GA.dimE aE.lab J₂ := by
    rw [hJ₂0]
    simp [GA.dimE]
  let χ₂ : C(pA.Regular (Finset.image f ∅), aE.Regular J₂) :=
    ⟨fun z => ⟨hp z.val, (hregP (Finset.image f ∅) z.val).1 z.2⟩,
      Continuous.subtype_mk (hp.continuous.comp continuous_subtype_val) _⟩
  have hχ₂y : χ₂ y' = yE := rfl
  have hχ₂ : Set.MapsTo χ₂ {y'}ᶜ {yE}ᶜ := by
    intro z hz h
    apply hz
    have h1 : hp z.val = hp y'.val := congrArg Subtype.val h
    exact Subtype.ext (hp.injective h1)
  have hn₂ : GA.regDim pA (Finset.image f ∅) = GA.regDim aE J₂ := by
    unfold GA.regDim
    exact congrArg₂ (fun a b : ℤ => (a + b).toNat) (hdA.trans hdE.symm)
      (congrArg (Nat.cast : ℕ → ℤ) hd₂)
  have htheta := pid.θ_interior t top (Finset.image f ∅) x.val y' hf' yE hfE rfl hy' hbE φ₂
    (fun v a => absurd a.2 (hJ₁ a.1)) hφ₂ χ₂ (fun z => rfl) hχ₂ hd₂ hn₂
    (ρ.pullbackOrientation.ω t hs x.val)
  -- point classes
  have hE0 : GA.dimE B.lab ∅ = 0 := by simp [GA.dimE]
  have hnB : GA.regDim B ∅ = 0 := by
    unfold GA.regDim
    rw [hE0, hdB]
    rfl
  obtain ⟨wB, hwB⟩ := exists_isPt ℤ (0 : GA.E B.lab ∅) (GA.dimE B.lab ∅) hE0
  obtain ⟨cB, hcB⟩ := exists_isPt ℤ y (GA.regDim B ∅) hnB
  obtain ⟨wR, hwR⟩ := exists_isPt R (0 : GA.E B.lab ∅) (GA.dimE B.lab ∅) hE0
  obtain ⟨cR, hcR⟩ := exists_isPt R y (GA.regDim B ∅) hnB
  have hw₁ : IsPtClass ℤ (0 : GA.E pA.lab (Finset.image f ∅)) (GA.dimE pA.lab (Finset.image f ∅))
      ((obsLineMap φ hφ hd).hom wB) := obsLineMap_pt φ hφ hd rfl wB hwB
  have hw₂ : IsPtClass ℤ (0 : GA.E aE.lab J₂) (GA.dimE aE.lab J₂)
      ((obsLineMap φ₂ hφ₂ hd₂).hom ((obsLineMap φ hφ hd).hom wB)) :=
    obsLineMap_pt φ₂ hφ₂ hd₂ rfl _ hw₁
  obtain ⟨c₁, hc₁, hχc⟩ := interiorLineMap_pt B pA χ hχ hy hy' hn hχy cB hcB
  obtain ⟨c₂, hc₂, hχ₂c⟩ := interiorLineMap_pt pA aE χ₂ hχ₂ hy' hbE hn₂ hχ₂y c₁ hc₁
  have hspec := ptCoeff_spec aE (ω.O (t.along ρ.toSemiMap.toHom) (pid.κ t top))
    (ω.isOrientation (t.along ρ.toSemiMap.toHom) (pid.κ t top)) xE hdE hregE J₂ hJ₂0 yE hfE hbE
    (pid.θ t top x.val (ρ.pullbackOrientation.ω t hs x.val)) _ hw₂ c₂ hc₂
  set m := coeff E A ω (t.along ρ.toSemiMap.toHom) (pid.κ t top) xE
    (pid.θ t top x.val (ρ.pullbackOrientation.ω t hs x.val)) with hm
  set a := (ρ.pullbackOrientation.isOrientation t top (Finset.image f ∅) x.val y' hf'
    (ρ.pullbackOrientation.ω t hs x.val)) ((obsLineMap φ hφ hd).hom wB) with ha
  obtain ⟨r, hr⟩ := isPt_generates_int y' hc₁
    ((eqToHom (GA.chartLine_of_not_bd pA (Finset.image f ∅) y' hy' ℤ)).hom a)
  have har : a = (eqToHom (GA.chartLine_of_not_bd pA (Finset.image f ∅) y' hy' ℤ).symm).hom
      (r • c₁) := by
    rw [← hr]
    exact (eqToHom_cancel (GA.chartLine_of_not_bd pA (Finset.image f ∅) y' hy' ℤ) a).symm
  have hrm : r = m := by
    have h1 := htheta ((obsLineMap φ hφ hd).hom wB)
    have h2 := hspec.symm.trans h1
    rw [← ha, har] at h2
    simp only [map_zsmul] at h2
    rw [hχ₂c] at h2
    have h3 := congrArg (eqToHom (GA.chartLine_of_not_bd aE J₂ yE hbE ℤ)).hom h2
    simp only [map_zsmul, eqToHom_cancel'] at h3
    have : DiscreteTopology (aE.Regular J₂) := by
      have : DiscreteTopology (aE.charts.space J₂) := by
        rw [hJ₂0]
        exact hdiscE
      infer_instance
    exact (isPt_zsmul_injective yE hc₂ h3).symm
  have hweight : orientWeight E ω (fun t h x => coeff E A ω t (FModule.Strata.top E.X t h) x)
      (t.along ρ.toSemiMap.toHom) hE (basePoint pid t top x.val) = m := by
    refine (coeff_congr E A ω (t.along ρ.toSemiMap.toHom) htop' xE
      (topCornerPoint E.toFlowCategoryDiagram (t.along ρ.toSemiMap.toHom) hE
        (basePoint pid t top x.val)) _ _ rfl ?_).symm
    exact pid.θ_ω t hs hE x.val _ (pid.e_point t top x.val)
  -- assemble the value
  refine ⟨y, p, hy, wR, cR, hwR, hcR, ρ.pullbackOrientation.ω t hs x.val, 1, rfl, y', rfl, hf',
    hy', φ, fun v a => absurd a.2 (Finset.not_mem_empty _), hφ, hd, χ, fun z => rfl, hχ, hn, wB,
    (eqToHom (GA.chartLine_of_not_bd B ∅ y hy ℤ).symm).hom (m • cB), (m : R) • cR, ?_, ?_, ?_, ?_⟩
  · simp only [map_zsmul]
    rw [hχc, ← map_zsmul, ← hrm]
    exact har.symm
  · have h := isCoeffClass_pt R (0 : GA.E B.lab ∅) 1 hwB hwR
    rwa [one_zsmul, Int.cast_one, one_smul] at h
  · rw [eqToHom_cancel']
    exact isCoeffClass_pt R y m hcB hcR
  · rw [hweight, one_smul]

/-- A multiple of the fundamental cycle which is a boundary is zero. -/
theorem fund_injective {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
    {ω : CornerAtlas.EquivariantCoherentOrientation E A} {n : ℕ} {R : Type} [CommRing R]
    (ρ : ResolutionData E A ω R n)
    (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (hs : ρ.pullbackDiagram.toFlowCategoryDiagram.X.Supp t) (a : R)
    (u : (ρ.obstruction.obj t).X (-1))
    (h : a • ρ.fundamentalCycle t = ((ρ.obstruction.obj t).d (-1) 0).hom u) : a = 0 := by
  let W := ρ.obstruction.obj t
  set Q := ρ.replacement.Q.obj t with hQdef
  set π := ρ.replacement.π.app t with hπdef
  have hqis : ∀ i, Function.Bijective (HomologicalComplex.homologyMap π i).hom := by
    intro i
    have : IsIso (HomologicalComplex.homologyMap π i) := ρ.replacement.qis t i
    exact ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap π i)
  have hsurj : ∀ i, Function.Surjective (π.f i).hom := fun i => ρ.replacement.surj t i
  set Ef : W.X 0 := ρ.fundamentalCycle t with hEf
  obtain ⟨cE, hcE⟩ := exists_cycle0 W Ef (ρ.fundamentalCycle_closed t)
  obtain ⟨b, hb⟩ := (hqis 0).2 ((W.homologyπ 0).hom cE)
  obtain ⟨cw, rfl⟩ := homologyπ_surj Q 0 b
  rw [homologyMap_class] at hb
  have h0 : (W.homologyπ 0).hom ((HomologicalComplex.cyclesMap π 0).hom cw - cE) = 0 := by
    rw [map_sub, hb, sub_self]
  obtain ⟨u1, hu1⟩ := boundary_of_class_zero _ _ h0
  obtain ⟨b1, hb1⟩ := hsurj (-1) u1
  set w : Q.X 0 := (Q.iCycles 0).hom cw - (Q.d (-1) 0).hom b1 with hw
  have hπw : (π.f 0).hom w = Ef := by
    rw [hw, map_sub, ← comm_apply, hb1, hu1, map_sub, iCycles_cyclesMap, hcE]
    abel
  have hdw : (Q.d 0 1).hom w = 0 := by
    rw [hw, map_sub, d_iCycles0, d_d_apply, sub_zero]
  obtain ⟨b2, hb2⟩ := hsurj (-1) u
  set v : Q.X 0 := a • w - (Q.d (-1) 0).hom b2 with hv
  have hdv : (Q.d 0 1).hom v = 0 := by
    rw [hv, map_sub, map_smul, hdw, d_d_apply, smul_zero, sub_zero]
  have hπv : (π.f 0).hom v = 0 := by
    rw [hv, map_sub, map_smul, hπw, ← comm_apply, hb2]
    exact sub_eq_zero.mpr h
  obtain ⟨cv, hcv⟩ := exists_cycle0 Q v hdv
  have hcls : (Q.homologyπ 0).hom cv = 0 := by
    apply (hqis 0).1
    rw [map_zero, homologyMap_class]
    have : (HomologicalComplex.cyclesMap π 0).hom cv = 0 := by
      apply (ModuleCat.mono_iff_injective (W.iCycles 0)).mp inferInstance
      rw [iCycles_cyclesMap, hcv, hπv, map_zero]
    rw [this, map_zero]
  obtain ⟨u2, hu2⟩ := boundary_of_class_zero _ _ hcls
  rw [hcv] at hu2
  set μ := ρ.fundamentalMap.app t with hμ
  have hμd : ∀ x : Q.X (-1), (μ.f 0).hom ((Q.d (-1) 0).hom x) = 0 := by
    intro x
    rw [← comm_apply]
    have : Subsingleton ↥((ρ.const.obj t).X (-1)) := ρ.const_vanish t (-1) (by omega)
    rw [Subsingleton.elim ((μ.f (-1)).hom x) 0, map_zero]
  have hμw : (μ.f 0).hom w = (ρ.constIso t) 1 := ρ.fundamental_to_one t hs w hdw hπw
  have hμa : (ρ.constIso t) a = 0 := by
    have e : a • w = (Q.d (-1) 0).hom b2 + (Q.d (-1) 0).hom u2 := by
      rw [hu2, hv]
      abel
    have := congrArg (μ.f 0).hom e
    rwa [map_add, map_smul, hμd, hμd, add_zero, hμw, ← map_smul, smul_eq_mul, mul_one] at this
  exact (ρ.constIso t).map_eq_zero_iff.mp hμa

/-- The parent card from its two children and the orientation functional. -/
theorem assembly
    (h1 : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
      (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R), VA.RegularPointCountStatement A R h)
    (h2 : RegularAugmentedStatement) (h3 : OrientEvalStatement) :
    ∀ (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type) [Group H]
    (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
    (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (R : Type) [CommRing R] (hfin : ZeroVirtualDimensionFinite E),
    IsEverywhereRegular A.toCornerAtlas →
    ∃ orientEval : ∀ (t : FlowTriple P) (h : E.X.Supp t)
        (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
        ↥((ω.O t (FModule.Strata.top E.X t h)).fiber x) →ₗ[ℤ] ℤ,
      ∀ {n : ℕ} (ρ : ResolutionData E A ω R n)
        (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) (ht : t.vdim = 0),
        ρ.pullbackDiagram.toFlowCategoryDiagram.X.Supp t →
        ∀ (c : R) (y : (ρ.obstruction.obj t).X (-1)),
          ((ρ.obstruction.obj t).XIsoOfEq
              (show FreeResolution.cochainDegree t = 0 by
                unfold FreeResolution.cochainDegree; omega)).hom.hom
            (((ρ.sStarData.app t).f (FreeResolution.cochainDegree t)).hom
              (ρ.chainSystem.chain t)) - c • ρ.fundamentalCycle t =
            ((ρ.obstruction.obj t).d (-1) 0).hom y →
          c = (regularTripleCount E ω orientEval hfin (t.along ρ.toSemiMap.toHom) : R) := by
  intro X P H _ E A ω R _ hfin hreg
  obtain ⟨orientEval, h3'⟩ := h3 X P H E A ω R hreg
  refine ⟨orientEval, ?_⟩
  intro n ρ t ht hs c y hc
  letI : ∀ t, Finite (ρ.subAtlasB.index t) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  obtain ⟨pid⟩ := ρ.pullback_pinned
  have htE : (t.along ρ.toSemiMap.toHom).vdim = 0 := (vdim_along _ t).trans ht
  set top := FModule.Strata.top ρ.pullbackDiagram.toFlowCategoryDiagram.X t hs with htop
  set B := closedA ρ.augData t (le_refl top) with hB
  have hE : E.X.Supp (t.along ρ.toSemiMap.toHom) :=
    (FModule.Strata.nonempty_iff E.X _).1 ⟨pid.κ t top⟩
  obtain ⟨hd, hregB, hbd, hlo, u, W, zW, cv, y1, hz, hcone, hcv, heq⟩ :=
    h2 X P H E A ω R hreg ρ t ht hs
  set r : ↥(VA.closedStratum (ρ.subAtlasB.atlas t top).baseStrata ⟨top, le_refl top⟩) → R :=
    fun x => ((orientWeight E ω orientEval (t.along ρ.toSemiMap.toHom) hE
      (basePoint pid t top x.val) : ℤ) : R) with hr
  have hu : GA.UnitsAt B.lab R := ρ.augData.units t top
  obtain ⟨τ, hτ⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualInput.exists_trace R B.lab hu
  have hcount := h1 B R (ρ.augData.units t top) hd hregB hbd hlo u W _ _ r hcone
    (h3' ρ pid t ht hs hE hd hregB hbd) zW hz τ hτ
  rw [← hcv] at hcount
  -- the class of `cv` is `N` times the class of the fundamental cycle
  set v0 := ρ.topVectorCycle t hs with hv0
  have hfc : IsFundCycle B.lab Finset.univ v0.val :=
    isFundCycle_of_vectorCycle (R := R) B.lab Finset.univ v0
  obtain ⟨cx, hcx, hbij⟩ := fund_class B.lab Finset.univ hu v0.val hfc
  have hτx : τ (((vectorMinus R B.lab Finset.univ).homologyπ 0).hom cx) = 1 :=
    ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.trace_fundCycle B.lab τ hτ v0.val
      hfc cx hcx
  set N : R := ∑ᶠ x, r x with hN
  have hclass : ((vectorMinus R B.lab Finset.univ).homologyπ 0).hom (cv - N • cx) = 0 := by
    obtain ⟨s, hsx⟩ := hbij.2 (((vectorMinus R B.lab Finset.univ).homologyπ 0).hom cv)
    have hs' : s = N := by
      have := congrArg τ hsx
      rw [map_smul, hτx, smul_eq_mul, mul_one, hcount] at this
      exact this
    rw [map_sub, map_smul, ← hs']
    exact sub_eq_zero.mpr hsx.symm
  obtain ⟨b, hb⟩ := boundary_of_class_zero _ _ hclass
  rw [map_sub, map_smul, hcx] at hb
  -- transport to the obstruction complex
  set inc := HA.vertexIncl (Resolution.obsDiagB (ρ.augObsCoh t)) top with hinc
  have hfund : ((ρ.obsIso t).inv.f 0).hom ((inc.f 0).hom v0.val) = ρ.fundamentalCycle t := by
    rw [hinc, hv0, ← ρ.fundamentalCycle_eq t hs]
    have := congrArg (fun m => (m.f 0).hom (ρ.fundamentalCycle t)) (ρ.obsIso t).hom_inv_id
    exact this
  have hpush : ((ρ.obsIso t).inv.f 0).hom
        ((inc.f 0).hom (((vectorMinus R B.lab Finset.univ).iCycles 0).hom cv)) -
      N • ρ.fundamentalCycle t =
      ((ρ.obstruction.obj t).d (-1) 0).hom (((ρ.obsIso t).inv.f (-1)).hom ((inc.f (-1)).hom b)) := by
    rw [comm_apply, comm_apply]
    erw [hb, map_sub, map_sub, map_smul, map_smul, hfund]
  have hfin' : (N - c) • ρ.fundamentalCycle t = ((ρ.obstruction.obj t).d (-1) 0).hom
      (y - y1 - ((ρ.obsIso t).inv.f (-1)).hom ((inc.f (-1)).hom b)) := by
    rw [map_sub, map_sub, ← hc, ← heq, ← hpush, sub_smul]
    abel
  have hNc : N = c := sub_eq_zero.mp (fund_injective ρ t hs _ _ hfin')
  rw [← hNc]
  -- the sum over the pulled back stratum is the count of `X(f σ, p, q)`
  have htop' : pid.κ t top = FModule.Strata.top E.X (t.along ρ.toSemiMap.toHom) hE :=
    le_antisymm (FModule.Strata.le_top E.X _ hE _) (by
      have := (pid.κ t).monotone (FModule.Strata.le_top ρ.pullbackDiagram.toFlowCategoryDiagram.X
        t hs ((pid.κ t).symm (FModule.Strata.top E.X (t.along ρ.toSemiMap.toHom) hE)))
      rwa [OrderIso.apply_symm_apply] at this)
  have hbij' : Function.Bijective
      (fun x : ↥(VA.closedStratum (ρ.subAtlasB.atlas t top).baseStrata ⟨top, le_refl top⟩) =>
        basePoint pid t top x.val) := by
    constructor
    · intro x x' h
      have e1 : pid.e t top x.val = pid.e t top x'.val := Subtype.ext h
      exact Subtype.ext ((pid.e t top).injective e1)
    · intro ξ
      have hmem : (E.toFlowCategoryDiagram.stratification (t.along ρ.toSemiMap.toHom)).level ξ ≤
          pid.κ t top := by
        rw [htop']
        exact FModule.Strata.le_top E.X _ hE _
      set z := (pid.e t top).symm ⟨ξ, hmem⟩ with hz'
      refine ⟨⟨z, ((ρ.subAtlasB.atlas t top).baseStrata.level z).2⟩, ?_⟩
      show (pid.e t top z).val = ξ
      rw [hz', Homeomorph.apply_symm_apply]
  have hfinite : Finite (E.X.obj (t.along ρ.toSemiMap.toHom)) := hfin _ htE
  have hsum : (regularTripleCount E ω orientEval hfin (t.along ρ.toSemiMap.toHom) : R) = N := by
    unfold regularTripleCount
    rw [dif_pos hE]
    unfold regularFlowCountOfZeroDim
    rw [dif_pos (by unfold FlowTriple.vdim at htE; omega)]
    letI := Fintype.ofFinite (E.X.obj (t.along ρ.toSemiMap.toHom))
    rw [Int.cast_sum, hN, ← finsum_eq_sum_of_fintype]
    exact (finsum_comp_equiv (Equiv.ofBijective _ hbij')
      (f := fun ξ => ((orientWeight E ω orientEval (t.along ρ.toSemiMap.toHom) hE ξ : ℤ) : R))).symm
  exact hsum.symm

/-- **(7.8.2), second step.**  The coefficient of `s_* λ` against the fundamental cycle is the
signed count of the points of the moduli space. -/
theorem starDegree_eq_count :
    ∀ (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type) [Group H]
    (E : EquivariantFlowCategoryDiagram X.toSemiBase P H)
    (A : EquivariantCornerAtlas E) (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (R : Type) [CommRing R] (hfin : ZeroVirtualDimensionFinite E),
    IsEverywhereRegular A.toCornerAtlas →
    ∃ orientEval : ∀ (t : FlowTriple P) (h : E.X.Supp t)
        (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
        ↥((ω.O t (FModule.Strata.top E.X t h)).fiber x) →ₗ[ℤ] ℤ,
      ∀ {n : ℕ} (ρ : ResolutionData E A ω R n)
        (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) (ht : t.vdim = 0),
        ρ.pullbackDiagram.toFlowCategoryDiagram.X.Supp t →
        ∀ (c : R) (y : (ρ.obstruction.obj t).X (-1)),
          ((ρ.obstruction.obj t).XIsoOfEq
              (show FreeResolution.cochainDegree t = 0 by
                unfold FreeResolution.cochainDegree; omega)).hom.hom
            (((ρ.sStarData.app t).f (FreeResolution.cochainDegree t)).hom
              (ρ.chainSystem.chain t)) - c • ρ.fundamentalCycle t =
            ((ρ.obstruction.obj t).d (-1) 0).hom y →
          c = (regularTripleCount E ω orientEval hfin (t.along ρ.toSemiMap.toHom) : R) :=
  assembly (@ImplicitAtlas.Impl.Full.VA.RegularPointCount.proved)
    ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Augmented.proved orientEval_proved

end ImplicitAtlas.Full.FA.RegularMatrixCoefficient

end

