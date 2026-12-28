import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugAction.Iso
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugAction.Mono
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.OddOmega.Action
import ImplicitAtlas.Specs.Full.FA.ResolutionPinning
import ImplicitAtlas.Specs.Full.FA.ResolutionChainData

/-!
The chart maps pinned by `IsChartAct` form, on the top closed stratum, an isomorphism of atlases
over the action homeomorphism.  This gives the action on the boundary cochains: it is the unique
lift of the action on the relative cochains along the injective boundary arrow.
-/

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugAction

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex
open ImplicitAtlas.Full.FA.AugmentedCoherence.OddOmega (spaceCongr spaceCongr_heq actHomeo actPt
  actHomeo_apply)

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

theorem reg_spaceCongr {ι X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [DecidableEq ι] {d : ℤ} (B : GA.Atlas X ι d) {I J : Finset ι} (h : I = J)
    (y : B.charts.space I) : spaceCongr B h y ∈ B.charts.reg J ↔ y ∈ B.charts.reg I := by
  subst h
  exact Iff.rfl

theorem foot_spaceCongr {ι X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [DecidableEq ι] {d : ℤ} (B : GA.Atlas X ι d) {I J I' J' : Finset ι} (h1 : I = I')
    (h2 : J = J') (y : B.charts.space J) (x : B.charts.space I) :
    GA.Foot B.transitions I' J' (spaceCongr B h2 y) (spaceCongr B h1 x) ↔
      GA.Foot B.transitions I J y x := by
  subst h1 h2
  exact Iff.rfl

theorem toShift_natural {R : Type} [CommRing R] {C D : HA.ComplexOf R} (f : C ⟶ D) (k k' : ℤ)
    (hk : k = 0) (hk' : k' = 0) (e : shiftCx k D = shiftCx k' D) :
    f ≫ toShift k' hk' D = toShift k hk C ≫ shiftMap f k ≫ eqToHom e := by
  subst hk hk'
  rw [eqToHom_refl, Category.comp_id]
  refine HomologicalComplex.hom_ext _ _ fun q => ?_
  have key : ∀ (m : ℤ) (hm : q = m),
      f.f q ≫ (D.XIsoOfEq hm).hom = (C.XIsoOfEq hm).hom ≫ f.f m := by
    intro m hm
    subst hm
    simp
  exact key (q - 0) (by omega)

section Chart

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
  {F : EquivariantFlowCategoryDiagram Z P H} (Atl : EquivariantCornerAtlas F)
  {subB : CornerAtlas F.toFlowCategoryDiagram} [∀ t, Finite (subB.index t)]
  (inc : ∀ (t : FlowTriple P) (u : F.X.Strata t),
    cornerIndex F.toFlowCategoryDiagram subB.index t u →
      cornerIndex F.toFlowCategoryDiagram Atl.index t u)
  (hc : ∀ (t : FlowTriple P) (u : F.X.Strata t)
    (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t u)),
    (subB.atlas t u).atlas.charts.space I ≃ₜ
      (Atl.atlas t u).atlas.charts.space (I.image (inc t u)))
  (hR : ∀ (t : FlowTriple P) (s : F.X.Strata t),
    IsRestriction (subB.atlas t s).atlas.toPre (Atl.atlas t s).atlas.toPre (inc t s)
      (fun x y => x = y) (hc t s))
  (hL : ∀ (t : FlowTriple P) (s : F.X.Strata t)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s))
      (y : (subB.atlas t s).atlas.charts.space I),
      ((subB.atlas t s).chartLevel I y).1 = ((Atl.atlas t s).chartLevel _ (hc t s I y)).1)

section Psi

variable (g : H) (t : FlowTriple P) (u : F.X.Strata t)

/-- The identification of the thickenings over `t` and `g t` through the large atlas. -/
def psi0 (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t u))
    (K : Finset (cornerIndex F.toFlowCategoryDiagram subB.index (F.gen.triple g t)
      (F.strataAct g u)))
    (h1 : (I.image (inc t u)).image (Atl.lift g t u) =
      K.image (inc (F.gen.triple g t) (F.strataAct g u))) :
    (subB.atlas t u).atlas.charts.space I ≃ₜ
      (subB.atlas (F.gen.triple g t) (F.strataAct g u)).atlas.charts.space K :=
  (hc t u I).trans ((Atl.chartAct g t u (I.image (inc t u))).trans
    ((spaceCongr (Atl.atlas (F.gen.triple g t) (F.strataAct g u)).atlas h1).trans
      (hc (F.gen.triple g t) (F.strataAct g u) K).symm))

theorem hc_psi0 (I K h1) (x : (subB.atlas t u).atlas.charts.space I) :
    hc (F.gen.triple g t) (F.strataAct g u) K (psi0 Atl inc hc g t u I K h1 x) =
      spaceCongr (Atl.atlas (F.gen.triple g t) (F.strataAct g u)).atlas h1
        (Atl.chartAct g t u (I.image (inc t u)) (hc t u I x)) :=
  (hc (F.gen.triple g t) (F.strataAct g u) K).apply_symm_apply _

include hR in
theorem psi0_reg (I K h1) (x : (subB.atlas t u).atlas.charts.space I) :
    psi0 Atl inc hc g t u I K h1 x ∈
        (subB.atlas (F.gen.triple g t) (F.strataAct g u)).atlas.charts.reg K ↔
      x ∈ (subB.atlas t u).atlas.charts.reg I := by
  have e1 := (hR t u).2.2.2.2.2.1 I x
  have e2 := (Atl.chartAct_isRestriction g t u).2.2.2.2.2.1 (I.image (inc t u)) (hc t u I x)
  have e3 := reg_spaceCongr (Atl.atlas (F.gen.triple g t) (F.strataAct g u)).atlas h1
    (Atl.chartAct g t u (I.image (inc t u)) (hc t u I x))
  have e4 : psi0 Atl inc hc g t u I K h1 x ∈
        (subB.atlas (F.gen.triple g t) (F.strataAct g u)).atlas.charts.reg K ↔
      hc (F.gen.triple g t) (F.strataAct g u) K (psi0 Atl inc hc g t u I K h1 x) ∈
        (Atl.atlas (F.gen.triple g t) (F.strataAct g u)).atlas.charts.reg
          (K.image (inc (F.gen.triple g t) (F.strataAct g u))) :=
    (hR (F.gen.triple g t) (F.strataAct g u)).2.2.2.2.2.1 K (psi0 Atl inc hc g t u I K h1 x)
  rw [hc_psi0] at e4
  exact e4.trans (e3.trans (e2.symm.trans e1.symm))

include hL in
theorem psi0_level (I K h1) (x : (subB.atlas t u).atlas.charts.space I) :
    ((subB.atlas (F.gen.triple g t) (F.strataAct g u)).chartLevel K
        (psi0 Atl inc hc g t u I K h1 x)).1 =
      F.strataAct g ((subB.atlas t u).chartLevel I x).1 := by
  rw [hL (F.gen.triple g t) (F.strataAct g u), hc_psi0, hL t u]
  have e : ∀ {A B : Finset (cornerIndex F.toFlowCategoryDiagram Atl.index (F.gen.triple g t)
        (F.strataAct g u))} (h : A = B)
      (y : (Atl.atlas (F.gen.triple g t) (F.strataAct g u)).atlas.charts.space A),
      (Atl.atlas (F.gen.triple g t) (F.strataAct g u)).chartLevel B
          (spaceCongr (Atl.atlas (F.gen.triple g t) (F.strataAct g u)).atlas h y) =
        (Atl.atlas (F.gen.triple g t) (F.strataAct g u)).chartLevel A y := by
    intro A B h y
    subst h
    rfl
  rw [e]
  exact Atl.chartAct_level g t u _ _

include hR in
theorem psi0_foot (I J K L h1 h2) (y : (subB.atlas t u).atlas.charts.space J)
    (x : (subB.atlas t u).atlas.charts.space I) :
    GA.Foot (subB.atlas (F.gen.triple g t) (F.strataAct g u)).atlas.transitions K L
        (psi0 Atl inc hc g t u J L h2 y) (psi0 Atl inc hc g t u I K h1 x) ↔
      GA.Foot (subB.atlas t u).atlas.transitions I J y x := by
  have e1 := (hR t u).2.2.2.2.2.2.2.1 I J y x
  have e2 := (Atl.chartAct_isRestriction g t u).2.2.2.2.2.2.2.1 (I.image (inc t u))
    (J.image (inc t u)) (hc t u J y) (hc t u I x)
  have e3 := foot_spaceCongr (Atl.atlas (F.gen.triple g t) (F.strataAct g u)).atlas h1 h2
    (Atl.chartAct g t u (J.image (inc t u)) (hc t u J y))
    (Atl.chartAct g t u (I.image (inc t u)) (hc t u I x))
  have e4 : GA.Foot (subB.atlas (F.gen.triple g t) (F.strataAct g u)).atlas.transitions K L
        (psi0 Atl inc hc g t u J L h2 y) (psi0 Atl inc hc g t u I K h1 x) ↔
      GA.Foot (Atl.atlas (F.gen.triple g t) (F.strataAct g u)).atlas.transitions
        (K.image (inc (F.gen.triple g t) (F.strataAct g u)))
        (L.image (inc (F.gen.triple g t) (F.strataAct g u)))
        (hc (F.gen.triple g t) (F.strataAct g u) L (psi0 Atl inc hc g t u J L h2 y))
        (hc (F.gen.triple g t) (F.strataAct g u) K (psi0 Atl inc hc g t u I K h1 x)) :=
    (hR (F.gen.triple g t) (F.strataAct g u)).2.2.2.2.2.2.2.1 K L
      (psi0 Atl inc hc g t u J L h2 y) (psi0 Atl inc hc g t u I K h1 x)
  rw [hc_psi0, hc_psi0] at e4
  exact e4.trans (e3.trans (e2.symm.trans e1.symm))

theorem chartAct_heq {I J : Finset (cornerIndex F.toFlowCategoryDiagram Atl.index t u)}
    (h : I = J) {y : (Atl.atlas t u).atlas.charts.space I}
    {y' : (Atl.atlas t u).atlas.charts.space J} (hy : HEq y y') :
    HEq (Atl.chartAct g t u I y) (Atl.chartAct g t u J y') := by
  subst h
  rw [eq_of_heq hy]

theorem img_eq (f : cornerIndex F.toFlowCategoryDiagram subB.index t u ≃
      cornerIndex F.toFlowCategoryDiagram subB.index (F.gen.triple g t) (F.strataAct g u))
    (hf : ∀ a, inc (F.gen.triple g t) (F.strataAct g u) (f a) = Atl.lift g t u (inc t u a))
    (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t u))
    (K : Finset (cornerIndex F.toFlowCategoryDiagram subB.index (F.gen.triple g t)
      (F.strataAct g u))) (h : ∀ a, a ∈ I ↔ f a ∈ K) :
    (I.image (inc t u)).image (Atl.lift g t u) =
      K.image (inc (F.gen.triple g t) (F.strataAct g u)) := by
  rw [Finset.image_image]
  ext b
  simp only [Finset.mem_image, Function.comp]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨f a, (h a).1 ha, hf a⟩
  · rintro ⟨c, hcK, rfl⟩
    obtain ⟨a, rfl⟩ := f.surjective c
    exact ⟨a, (h a).2 hcK, (hf a).symm⟩

end Psi

include Atl in
theorem strataAct_lt_iff (g : H) (t : FlowTriple P) {a s : F.X.Strata t} (ha : a ≤ s) :
    F.strataAct g a < F.strataAct g s ↔ a < s := by
  constructor
  · intro h
    refine lt_of_le_of_ne ha fun e => ?_
    rw [e] at h
    exact lt_irrefl _ h
  · exact fun h => strataAct_strictMono Atl g t h

variable {R : Type} [CommRing R] (data : AugmentationData subB R)

section Top

variable (g : H) (t : FlowTriple P) (s : F.X.Strata t)
  (φ : ChartActFamily data g t) (hφ : IsChartAct Atl inc hc data g t φ)

/-- The underlying point of a chart of a closed stratum. -/
abbrev cv {t : FlowTriple P} {s u : F.X.Strata t} {h : s ≤ u}
    {I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t u)}
    (y : (closedA data t h).charts.space I) : (subB.atlas t u).atlas.charts.space I :=
  Subtype.val y

include hφ in
theorem chart_val (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s)) (K)
    (hK : ∀ a, a ∈ I ↔ (φ s s le_rfl).idx a ∈ K)
    (y : (closedA data t (le_refl s)).charts.space I) :
    cv data ((φ s s le_rfl).chart I K hK y) =
      psi0 Atl inc hc g t s I K
        (img_eq Atl inc g t s (φ s s le_rfl).idx (hφ.idx s s le_rfl) I K hK) (cv data y) := by
  apply (hc (F.gen.triple g t) (F.strataAct g s) K).injective
  refine eq_of_heq ((hφ.chart s s le_rfl I K hK y).trans ?_)
  rw [hc_psi0]
  exact (spaceCongr_heq _ _ _).symm

/-- The level of any point is below the top. -/
theorem base_le (x : CornerSpace F.toFlowCategoryDiagram t s) :
    (subB.atlas t s).baseStrata.level x ≤ ⟨s, le_rfl⟩ :=
  ((subB.atlas t s).baseStrata.level x).2

theorem chart_le (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s))
    (y : (subB.atlas t s).atlas.charts.space I) :
    (subB.atlas t s).chartLevel I y ≤ ⟨s, le_rfl⟩ :=
  ((subB.atlas t s).chartLevel I y).2

/-- The action homeomorphism of the top closed strata. -/
def topHomeo :
    ↥(closedStratum (subB.atlas t s).baseStrata ⟨s, le_rfl⟩) ≃ₜ
      ↥(closedStratum (subB.atlas (F.gen.triple g t) (F.strataAct g s)).baseStrata
        ⟨F.strataAct g s, F.strataAct_mono g le_rfl⟩) where
  toFun x := ⟨actHomeo Atl g t s x.val, base_le _ _ _⟩
  invFun y := ⟨(actHomeo Atl g t s).symm y.val, base_le _ _ _⟩
  left_inv x := Subtype.ext ((actHomeo Atl g t s).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((actHomeo Atl g t s).apply_symm_apply y.val)
  continuous_toFun :=
    ((actHomeo Atl g t s).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((actHomeo Atl g t s).symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- The isomorphism of the atlases of the top closed strata. -/
def topIso : Iso (closedA data t (le_refl s))
    (closedA data (F.gen.triple g t) (F.strataAct_mono g (le_refl s))) where
  toAtlasMap := φ s s le_rfl
  σ := topHomeo Atl g t s
  inv I K h :=
    ⟨fun y => Subtype.mk ((psi0 Atl inc hc g t s I K
        (img_eq Atl inc g t s (φ s s le_rfl).idx (hφ.idx s s le_rfl) I K h)).symm (cv data y))
        (chart_le _ _ _ _), by
      refine Continuous.subtype_mk ?_ _
      exact (psi0 Atl inc hc g t s I K _).symm.continuous.comp continuous_subtype_val⟩
  inv_chart I K h x := by
    refine Subtype.ext ?_
    show (psi0 Atl inc hc g t s I K _).symm (cv data ((φ s s le_rfl).chart I K h x)) = cv data x
    rw [chart_val Atl inc hc data g t s φ hφ]
    exact Homeomorph.symm_apply_apply _ _
  chart_inv I K h y := by
    refine Subtype.ext ?_
    show cv data ((φ s s le_rfl).chart I K h _) = cv data y
    rw [chart_val Atl inc hc data g t s φ hφ]
    exact Homeomorph.apply_symm_apply _ _
  reg_of I K h x hx := by
    have hx' : cv data ((φ s s le_rfl).chart I K h x) ∈
        (subB.atlas (F.gen.triple g t) (F.strataAct g s)).atlas.charts.reg K := hx
    rw [chart_val Atl inc hc data g t s φ hφ, psi0_reg Atl inc hc hR] at hx'
    exact hx'
  bd_iff I K h x := by
    show (subB.atlas (F.gen.triple g t) (F.strataAct g s)).chartLevel K
          (cv data ((φ s s le_rfl).chart I K h x)) <
        ⟨F.strataAct g s, F.strataAct_mono g le_rfl⟩ ↔
      (subB.atlas t s).chartLevel I (cv data x) < ⟨s, le_rfl⟩
    rw [← Subtype.coe_lt_coe, ← Subtype.coe_lt_coe, chart_val Atl inc hc data g t s φ hφ]
    change ((subB.atlas (F.gen.triple g t) (F.strataAct g s)).chartLevel K
        (psi0 Atl inc hc g t s I K _ (cv data x))).1 < F.strataAct g s ↔
      ((subB.atlas t s).chartLevel I (cv data x)).1 < s
    rw [psi0_level Atl inc hc hL]
    exact strataAct_lt_iff Atl g t ((subB.atlas t s).chartLevel I (cv data x)).2
  foot_of I K h J L h' y x hF := by
    rw [StratumTotal.foot_closed] at hF ⊢
    change GA.Foot (subB.atlas (F.gen.triple g t) (F.strataAct g s)).atlas.transitions K L
      (cv data ((φ s s le_rfl).chart J L h' y)) (cv data ((φ s s le_rfl).chart I K h x)) at hF
    rw [chart_val Atl inc hc data g t s φ hφ, chart_val Atl inc hc data g t s φ hφ,
      psi0_foot Atl inc hc hR] at hF
    exact hF
  base h x := by
    refine Subtype.ext ?_
    show cv data ((φ s s le_rfl).chart ∅ ∅ h ((closedA data t (le_refl s)).base x)) =
      (subB.atlas (F.gen.triple g t) (F.strataAct g s)).atlas.base (actHomeo Atl g t s x.val)
    rw [chart_val Atl inc hc data g t s φ hφ]
    change psi0 Atl inc hc g t s ∅ ∅ _ ((subB.atlas t s).atlas.base x.val) =
      (subB.atlas (F.gen.triple g t) (F.strataAct g s)).atlas.base (actHomeo Atl g t s x.val)
    apply (hc (F.gen.triple g t) (F.strataAct g s) ∅).injective
    rw [hc_psi0]
    refine eq_of_heq ((spaceCongr_heq _ _ _).trans ?_)
    have e1 : HEq (hc t s ∅ ((subB.atlas t s).atlas.base x.val))
        ((Atl.atlas t s).atlas.base x.val) :=
      (hR t s).2.2.2.2.2.2.2.2.2.2 x.val x.val rfl
    have e2 := chartAct_heq Atl g t s (Finset.image_empty (inc t s)) e1
    have e3 : HEq (Atl.chartAct g t s ∅ ((Atl.atlas t s).atlas.base x.val))
        ((Atl.atlas (F.gen.triple g t) (F.strataAct g s)).atlas.base
          (actHomeo Atl g t s x.val)) :=
      (Atl.chartAct_isRestriction g t s).2.2.2.2.2.2.2.2.2.2 x.val (actHomeo Atl g t s x.val)
        (by rw [actHomeo_apply]; rfl)
    have e4 : HEq (hc (F.gen.triple g t) (F.strataAct g s) ∅
          ((subB.atlas (F.gen.triple g t) (F.strataAct g s)).atlas.base
            (actHomeo Atl g t s x.val)))
        ((Atl.atlas (F.gen.triple g t) (F.strataAct g s)).atlas.base
          (actHomeo Atl g t s x.val)) :=
      (hR (F.gen.triple g t) (F.strataAct g s)).2.2.2.2.2.2.2.2.2.2 _ _ rfl
    exact e2.trans (e3.trans e4.symm)

end Top

/-! ## The action on the boundary cochains -/

variable (g : H) (t : FlowTriple P)
  (φ : ChartActFamily data g t) (hφ : IsChartAct Atl inc hc data g t φ)

include Atl in
theorem not_top_act {a b : F.X.Strata t} (hab : ¬ IsTopPair a b) :
    ¬ IsTopPair (F.strataAct g a) (F.strataAct g b) := by
  unfold IsTopPair at hab ⊢
  rwa [codim_strataAct Atl, codim_strataAct Atl]

include Atl in
theorem top_act {a b : F.X.Strata t} (hab : IsTopPair a b) :
    IsTopPair (F.strataAct g a) (F.strataAct g b) := by
  unfold IsTopPair at hab ⊢
  rwa [codim_strataAct Atl, codim_strataAct Atl]

/-- The action on the boundary cochains of the top term. -/
def topBd (a b : F.X.Strata t) (h : a ≤ b) (e : a = b) :
    bdV data t h ⟶ bdV data (F.gen.triple g t) (F.strataAct_mono g h) := by
  subst e
  exact bdPhiZ (topIso Atl inc hc hR hL data g t a φ hφ) R (data.units t a)
    (data.units (F.gen.triple g t) (F.strataAct g a)) (fullSupport _) (fullSupport _)
    (fun _ => Iff.rfl)

theorem topBd_square (a b : F.X.Strata t) (h : a ≤ b) (e : a = b) (ha : a.codim = 0)
    (k : ℤ) (hk : k = 0) (k' : ℤ) (hk' : k' = 0)
    (es : shiftCx k (relV data (F.gen.triple g t) (F.strataAct_mono g h)) =
      shiftCx k' (relV data (F.gen.triple g t) (F.strataAct_mono g h))) :
    topBd Atl inc hc hR hL data g t φ hφ a b h e ≫
        (virtualBoundaryArrow (closedA data (F.gen.triple g t) (F.strataAct_mono g h)) R
          (data.units _ (F.strataAct g b))).app (fullSupport _) ≫
        toShift k' hk' (relV data (F.gen.triple g t) (F.strataAct_mono g h)) =
      (virtualBoundaryArrow (closedA data t h) R (data.units t b)).app (fullSupport _) ≫
        toShift k hk (relV data t h) ≫
          shiftMap (virtualTransport (φ a b h) R (data.units t b)
            (data.units (F.gen.triple g t) (F.strataAct g b))) k ≫ eqToHom es := by
  subst e
  have n := virtualArrow_natural (topIso Atl inc hc hR hL data g t a φ hφ) R (data.units t a)
    (data.units (F.gen.triple g t) (F.strataAct g a)) (fullSupport _) (fullSupport _)
    (fun _ => Iff.rfl)
  unfold topBd
  refine (Category.assoc _ _ _).symm.trans ((congrArg
    (fun m => m ≫ toShift k' hk' (relV data (F.gen.triple g t) (F.strataAct_mono g h)))
      n.symm).trans ((Category.assoc _ _ _).trans ?_))
  exact congrArg (fun m => (virtualBoundaryArrow (closedA data t h) R (data.units t a)).app
    (fullSupport _) ≫ m) (toShift_natural _ k k' hk hk' es)

/-- The map induced on the term `(s,u)` of (7.3.4). -/
def bdActApp (a b : F.X.Strata t) (h : a ≤ b) :
    bdTerm data t h ⟶ bdTerm data (F.gen.triple g t) (F.strataAct_mono g h) :=
  if hab : IsTopPair a b then
    eqToHom (bdTerm_top data t h hab) ≫
      topBd Atl inc hc hR hL data g t φ hφ a b h (top_eq hab.1 h) ≫
      eqToHom (bdTerm_top data _ (F.strataAct_mono g h) (top_act Atl g t hab)).symm
  else
    eqToHom (bdTerm_of_not data t h hab) ≫ relActApp Atl data φ a b h ≫
      eqToHom (bdTerm_of_not data _ (F.strataAct_mono g h) (not_top_act Atl g t hab)).symm

theorem bdAct_square (a b : F.X.Strata t) (h : a ≤ b) :
    bdActApp Atl inc hc hR hL data g t φ hφ a b h ≫
        bdArrowApp data (F.gen.triple g t) (F.strataAct_mono g h) =
      bdArrowApp data t h ≫ relActApp Atl data φ a b h := by
  by_cases hab : IsTopPair a b
  · have hab' := top_act Atl g t hab
    rw [bdActApp, dif_pos hab, bdArrowApp, bdArrowApp, dif_pos hab, dif_pos hab']
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    refine congrArg (fun m => eqToHom (bdTerm_top data t h hab) ≫ m) ?_
    unfold relActApp
    exact topBd_square Atl inc hc hR hL data g t φ hφ a b h (top_eq hab.1 h) hab.1 _ _ _ _ _
  · have hab' := not_top_act Atl g t hab
    rw [bdActApp, dif_neg hab, bdArrowApp, bdArrowApp, dif_neg hab, dif_neg hab']
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

theorem bdArrowApp_mono (t : FlowTriple P) {a b : F.X.Strata t} (h : a ≤ b) :
    Mono (bdArrowApp data t h) := by
  have : ∀ n, Mono ((bdArrowApp data t h).f n) := fun n =>
    (ModuleCat.mono_iff_injective _).2 (bdArrowApp_injective data t h n)
  exact HomologicalComplex.mono_of_mono_f _ this

variable (coh : ∀ t, Coherent data t) (nat : RelActNatural Atl data φ)

include coh nat in
theorem bdAct_natural (a b c d : F.X.Strata t) (h : a ≤ b) (i : c ≤ d) (l : a ≤ c) (r : d ≤ b) :
    bdMap data t h i l r ≫ bdActApp Atl inc hc hR hL data g t φ hφ c d i =
      bdActApp Atl inc hc hR hL data g t φ hφ a b h ≫
        bdMap data (F.gen.triple g t) (F.strataAct_mono g h) (F.strataAct_mono g i)
          (F.strataAct_mono g l) (F.strataAct_mono g r) := by
  have := bdArrowApp_mono data (F.gen.triple g t) (F.strataAct_mono g i)
  rw [← cancel_mono (bdArrowApp data (F.gen.triple g t) (F.strataAct_mono g i))]
  have n1 : bdMap data t h i l r ≫ bdArrowApp data t i =
      bdArrowApp data t h ≫ relMap data t h i l r :=
    (bdArrow (coh t)).naturality h i l r
  have n2 : bdMap data (F.gen.triple g t) (F.strataAct_mono g h) (F.strataAct_mono g i)
        (F.strataAct_mono g l) (F.strataAct_mono g r) ≫
        bdArrowApp data (F.gen.triple g t) (F.strataAct_mono g i) =
      bdArrowApp data (F.gen.triple g t) (F.strataAct_mono g h) ≫
        relMap data (F.gen.triple g t) (F.strataAct_mono g h) (F.strataAct_mono g i)
          (F.strataAct_mono g l) (F.strataAct_mono g r) :=
    (bdArrow (coh (F.gen.triple g t))).naturality _ _ _ _
  rw [Category.assoc, Category.assoc, bdAct_square, n2, ← Category.assoc, n1, Category.assoc,
    nat a b c d h i l r, ← Category.assoc, ← bdAct_square Atl inc hc hR hL data g t φ hφ,
    Category.assoc]

/-- The map `augBd t → augBd (g t)`. -/
def bdActOf : augBd (coh t) ⟶ augBd (coh (F.gen.triple g t)) :=
  HA.totalMap (F := bdDiag (coh t))
      (G := comapDiagram (F.strataAct g) (strataAct_strictMono Atl g t)
        (bdDiag (coh (F.gen.triple g t))))
      { app := fun a b h => bdActApp Atl inc hc hR hL data g t φ hφ a b h
        naturality := fun h i l r =>
          bdAct_natural Atl inc hc hR hL data g t φ hφ coh nat _ _ _ _ h i l r } ≫
    reindexTotal (F.strataAct g) (strataAct_strictMono Atl g t)
      (bdDiag (coh (F.gen.triple g t)))

theorem bdActOf_square :
    bdActOf Atl inc hc hR hL data g t φ hφ coh nat ≫ augArrow (coh (F.gen.triple g t)) =
      augArrow (coh t) ≫ relActOf Atl data coh φ nat := by
  let B : HA.DiagramHom (bdDiag (coh t))
      (comapDiagram (F.strataAct g) (strataAct_strictMono Atl g t)
        (bdDiag (coh (F.gen.triple g t)))) :=
    { app := fun a b h => bdActApp Atl inc hc hR hL data g t φ hφ a b h
      naturality := fun h i l r =>
        bdAct_natural Atl inc hc hR hL data g t φ hφ coh nat _ _ _ _ h i l r }
  let A : HA.DiagramHom (relDiag (coh t))
      (comapDiagram (F.strataAct g) (strataAct_strictMono Atl g t)
        (relDiag (coh (F.gen.triple g t)))) :=
    { app := fun a b h => relActApp Atl data φ a b h
      naturality := fun h i l r => nat _ _ _ _ h i l r }
  have key : HA.DiagramHom.comp B
      (comapHom (F.strataAct g) (strataAct_strictMono Atl g t)
        (bdArrow (coh (F.gen.triple g t)))) =
      HA.DiagramHom.comp (bdArrow (coh t)) A :=
    HA.DiagramHom.ext _ _ fun a b h => bdAct_square Atl inc hc hR hL data g t φ hφ a b h
  change (HA.totalMap B ≫ reindexTotal (F.strataAct g) (strataAct_strictMono Atl g t)
        (bdDiag (coh (F.gen.triple g t)))) ≫ HA.totalMap (bdArrow (coh (F.gen.triple g t))) =
    HA.totalMap (bdArrow (coh t)) ≫ HA.totalMap A ≫
      reindexTotal (F.strataAct g) (strataAct_strictMono Atl g t)
        (relDiag (coh (F.gen.triple g t)))
  rw [Category.assoc, ← reindexTotal_natural, ← Category.assoc, ← HA.totalMap_comp, key,
    HA.totalMap_comp, Category.assoc]

end Chart

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugAction

end
