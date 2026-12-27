import Mathlib
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Atlas.Slots
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Atlas.Restriction

/-!
Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6),
Definition 7.2.4 (last paragraph) and Remark 7.5.4: the atlases of the pullback `f*A`.
`Ā_{f*}(σ,p,q) = Ā(fσ,p,q)`, and the atlas of `(σ,p,q)` at `s` is that of `A` at `(fσ,p,q)`
and `κ s`, transported along the identification of closed strata, of stratum posets and of the
index sets (7.2.1).
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace ImplicitAtlas.Full.FA.ResolutionPullback.Atlas

open FlowFactors ImplicitAtlas.Full.FA.ResolutionPullback
open ImplicitAtlas.Full.FA.ResolutionPullback.Diagram

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
variable {E : EquivariantFlowCategoryDiagram Z P H} (A : EquivariantCornerAtlas E)
variable {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z)

/-- `Ā_{f*}(σ,p,q) = Ā(fσ,p,q)`. -/
def index (t : FlowTriple (Generators.pullback f P)) : Type := A.index (t.along f)

variable (E) in
/-- `(f*X)(σ,p,q)_{≤ s} = X(fσ,p,q)_{≤ κ s}`. -/
def cornerHomeo (t : FlowTriple (Generators.pullback f P)) (s : (diagram E f).X.Strata t) :
    CornerSpace (diagram E f).toFlowCategoryDiagram t s ≃ₜ
      CornerSpace E.toFlowCategoryDiagram (t.along f) (kappa E f t s) where
  toFun x := ⟨x.1, (kappa E f t).symm_apply_le.1 x.2⟩
  invFun y := ⟨y.1, (kappa E f t).symm_apply_le.2 y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

variable (E) in
/-- `S_{f*X}(σ,p,q)_{≤ s} ≃ S_X(fσ,p,q)_{≤ κ s}`. -/
def strataEquiv (t : FlowTriple (Generators.pullback f P)) (s : (diagram E f).X.Strata t) :
    CornerStrata (diagram E f).toFlowCategoryDiagram t s ≃o
      CornerStrata E.toFlowCategoryDiagram (t.along f) (kappa E f t s) where
  toFun u := ⟨kappa E f t u.1, (kappa E f t).monotone u.2⟩
  invFun u := ⟨(kappa E f t).symm u.1, (kappa E f t).symm_apply_le.2 u.2⟩
  left_inv u := Subtype.ext ((kappa E f t).symm_apply_apply _)
  right_inv u := Subtype.ext ((kappa E f t).apply_symm_apply _)
  map_rel_iff' := (kappa E f t).le_iff_le

variable (E) in
theorem cornerDim_eq (t : FlowTriple (Generators.pullback f P)) (s : (diagram E f).X.Strata t) :
    cornerDim (diagram E f).toFlowCategoryDiagram t s =
      cornerDim E.toFlowCategoryDiagram (t.along f) (kappa E f t s) :=
  ((diagram E f).stratification_dim t s).symm.trans
    (E.stratification_dim (t.along f) (kappa E f t s))

/-- The bijection of the index sets (7.2.1): factor positions are preserved. -/
def idxEquiv (t : FlowTriple (Generators.pullback f P)) (s : (diagram E f).X.Strata t) :
    cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) t s ≃
      cornerIndex E.toFlowCategoryDiagram A.index (t.along f) (kappa E f t s) :=
  Equiv.sigmaCongr (β₁ := fun x => index A f x.1.triple) (β₂ := fun x => A.index x.1.triple)
    (Equiv.subtypeEquiv (slotEquiv f t) (fun x => occursAbove_toSlot f E.X x s))
    (fun x => Equiv.cast (congrArg A.index (toSlot_triple f x.1).symm))

theorem idxEquiv_slot (t : FlowTriple (Generators.pullback f P)) (s : (diagram E f).X.Strata t)
    (a : cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) t s) :
    (idxEquiv A f t s a).1.1 = toSlot f a.1.1 := rfl

theorem idxEquiv_heq (t : FlowTriple (Generators.pullback f P)) (s : (diagram E f).X.Strata t)
    (a : cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) t s) :
    HEq (idxEquiv A f t s a).2 a.2 := cast_heq _ _

/-- The atlas of `f*A` at `(σ,p,q)` and `s`. -/
def chartAtlas (t : FlowTriple (Generators.pullback f P)) (s : (diagram E f).X.Strata t) :
    VA.StratifiedAtlas (CornerSpace (diagram E f).toFlowCategoryDiagram t s)
      (CornerStrata (diagram E f).toFlowCategoryDiagram t s)
      (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) t s)
      (cornerDim (diagram E f).toFlowCategoryDiagram t s) :=
  transportAtlas (A.atlas (t.along f) (kappa E f t s)) (cornerHomeo E f t s)
    (strataEquiv E f t s) (idxEquiv A f t s) (fun I => I.image (idxEquiv A f t s)) rfl
    (cornerDim_eq E f t s)

/-- The thickenings of `f*A` are those of `A`. -/
def chartSpace (t : FlowTriple (Generators.pullback f P)) (s : (diagram E f).X.Strata t)
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) t s)) :
    (chartAtlas A f t s).atlas.charts.space I ≃ₜ
      (A.atlas (t.along f) (kappa E f t s)).atlas.charts.space (I.image (idxEquiv A f t s)) :=
  transportSpace (A.atlas (t.along f) (kappa E f t s)) (cornerHomeo E f t s)
    (strataEquiv E f t s) (idxEquiv A f t s) (fun I => I.image (idxEquiv A f t s)) rfl
    (cornerDim_eq E f t s) I

theorem chartSpace_facts (t : FlowTriple (Generators.pullback f P))
    (s : (diagram E f).X.Strata t) :
    (∀ I y, HEq (chartSpace A f t s I y) y) ∧
    IsRestriction (chartAtlas A f t s).atlas.toPre
      (A.atlas (t.along f) (kappa E f t s)).atlas.toPre (idxEquiv A f t s)
      (fun x y => y = cornerHomeo E f t s x) (chartSpace A f t s) ∧
    (∀ I y, (A.atlas (t.along f) (kappa E f t s)).chartLevel _ (chartSpace A f t s I y) =
      strataEquiv E f t s ((chartAtlas A f t s).chartLevel I y)) ∧
    (∀ x, (chartAtlas A f t s).baseStrata.level x = (strataEquiv E f t s).symm
      ((A.atlas (t.along f) (kappa E f t s)).baseStrata.level (cornerHomeo E f t s x))) ∧
    (chartAtlas A f t s).baseStrata.boundary =
      strataEquiv E f t s ⁻¹' (A.atlas (t.along f) (kappa E f t s)).baseStrata.boundary ∧
    (∀ u, (chartAtlas A f t s).baseStrata.dim u =
      (A.atlas (t.along f) (kappa E f t s)).baseStrata.dim (strataEquiv E f t s u)) := by
  have h := tatlas_proved.1 (A.atlas (t.along f) (kappa E f t s)) (cornerHomeo E f t s)
    (strataEquiv E f t s) (idxEquiv A f t s) (fun I => I.image (idxEquiv A f t s)) rfl
    (cornerDim_eq E f t s)
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

theorem chartSpace_heq (t : FlowTriple (Generators.pullback f P))
    (s : (diagram E f).X.Strata t)
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) t s))
    (y : (chartAtlas A f t s).atlas.charts.space I) : HEq (chartSpace A f t s I y) y :=
  (chartSpace_facts A f t s).1 I y

theorem chartSpace_isRestriction (t : FlowTriple (Generators.pullback f P))
    (s : (diagram E f).X.Strata t) :
    IsRestriction (chartAtlas A f t s).atlas.toPre
      (A.atlas (t.along f) (kappa E f t s)).atlas.toPre (idxEquiv A f t s)
      (fun x y => y = cornerHomeo E f t s x) (chartSpace A f t s) :=
  (chartSpace_facts A f t s).2.1

theorem chartSpace_level (t : FlowTriple (Generators.pullback f P))
    (s : (diagram E f).X.Strata t)
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) t s))
    (y : (chartAtlas A f t s).atlas.charts.space I) :
    (A.atlas (t.along f) (kappa E f t s)).chartLevel _ (chartSpace A f t s I y) =
      strataEquiv E f t s ((chartAtlas A f t s).chartLevel I y) :=
  (chartSpace_facts A f t s).2.2.1 I y

theorem chartSpace_level_val (t : FlowTriple (Generators.pullback f P))
    (s : (diagram E f).X.Strata t)
    (I : Finset (cornerIndex (diagram E f).toFlowCategoryDiagram (index A f) t s))
    (y : (chartAtlas A f t s).atlas.charts.space I) :
    ((A.atlas (t.along f) (kappa E f t s)).chartLevel _ (chartSpace A f t s I y)).1 =
      kappa E f t ((chartAtlas A f t s).chartLevel I y).1 :=
  congrArg Subtype.val (chartSpace_level A f t s I y)

theorem stratification_ext {X S : Type} [TopologicalSpace X] [PartialOrder S]
    {a b : VA.Stratification X S} (h1 : ∀ x, a.level x = b.level x)
    (h2 : a.boundary = b.boundary) (h3 : ∀ s, a.dim s = b.dim s) : a = b := by
  obtain ⟨l, _, bd, _, dm⟩ := a
  obtain ⟨l', _, bd', _, dm'⟩ := b
  obtain rfl : l = l' := funext h1
  obtain rfl : bd = bd' := h2
  obtain rfl : dm = dm' := funext h3
  rfl

theorem chartAtlas_baseStrata (t : FlowTriple (Generators.pullback f P))
    (s : (diagram E f).X.Strata t) :
    (chartAtlas A f t s).baseStrata = ((diagram E f).stratification t).restrictClosed s := by
  obtain ⟨_, _, _, hl, hb, hd⟩ := chartSpace_facts A f t s
  have he := A.baseStrata_eq (t.along f) (kappa E f t s)
  refine stratification_ext (fun x => ?_) ?_ (fun u => ?_)
  · rw [hl, he]
    exact Subtype.ext rfl
  · rw [hb, he]
    ext u
    exact (kappa E f t).lt_iff_lt
  · rw [hd, he]
    rfl

/-- The pulled back atlases, without the identifications. -/
def cornerAtlas : CornerAtlas (diagram E f).toFlowCategoryDiagram where
  index := index A f
  atlas := chartAtlas A f
  baseStrata_eq := chartAtlas_baseStrata A f

end ImplicitAtlas.Full.FA.ResolutionPullback.Atlas

end
