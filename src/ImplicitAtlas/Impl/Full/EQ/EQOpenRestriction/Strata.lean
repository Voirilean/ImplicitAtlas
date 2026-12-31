import ImplicitAtlas.Impl.Full.EQ.EQOpenRestriction.Basic
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Atlas.Equivariant
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActChart.Main

noncomputable section
namespace ImplicitAtlas.Full.EQ.HLift
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 4000
open FA FA.ResolutionPullback FA.ResolutionPullback.Atlas FA.ResolutionPullback.Diagram

variable {Z : SimpBase.{0}} {P : Generators.{0,0} Z.toSemiBase}
  {H : Type} [Group H] {E : EquivariantFlowCategoryDiagram Z.toSemiBase P H}
  {A : EquivariantCornerAtlas E} {C : CircleFlowStructure E A}
  {B : ClosedFlowPartition C} {E0 : EquivariantFlowCategoryDiagram Z.toSemiBase P H}

variable (i : ClosedFlowInclusion B E0)

include i in
theorem tripleEq (g : H) (t : FlowTriple P) : E.gen.triple g t = E0.gen.triple g t :=
  congrArg (fun ρ : GeneratorAction _ P H => ρ.triple g t) i.gen_eq.symm

/-- Support is transported at each position, including on unrealized strata. -/
theorem shift_exists (g : H) (t : FlowTriple P) (s : E0.X.Strata t) :
    ∃ u : E0.X.Strata (E0.gen.triple g t),
      HEq (i.stratum _ u) (E.strataAct g (i.stratum t s)) := by
  have aux : ∀ t', E.gen.triple g t = t' →
      ∃ u : E0.X.Strata t', HEq (i.stratum _ u) (E.strataAct g (i.stratum t s)) := by
    rintro _ rfl
    let v := E.strataAct g (i.stratum t s)
    have hv : IsTranslateStratum E.gen g s.1 v.1 := by
      rw [← i.stratum_factors t s]
      exact A.strataAct_translate g _ _
    have hs : ∀ j, E0.X.Supp (v.1.factor j) := by
      intro j
      let k : Fin s.1.m := Fin.cast hv.1 j
      have he := AugmentedCoherence.ActChart.triple_translate (F := E) g _ _ (hv.2.2 k j rfl)
      rw [FlowFactors.slot_triple, FlowFactors.slot_triple] at he
      rw [he, ← i.gen_eq]
      exact E0.suppAct g _ (s.2 k)
    exact ⟨⟨v.1,hs⟩, heq_of_eq (Subtype.ext (i.stratum_factors _ _))⟩
  exact aux _ (tripleEq i g t)

def shift (g : H) {t : FlowTriple P} (s : E0.X.Strata t) :
    E0.X.Strata (E0.gen.triple g t) := (shift_exists i g t s).choose

theorem shift_comm (g : H) {t : FlowTriple P} (s : E0.X.Strata t) :
    HEq (i.stratum _ (shift i g s)) (E.strataAct g (i.stratum t s)) :=
  (shift_exists i g t s).choose_spec

theorem shift_translate (g : H) (t : FlowTriple P) (s : E0.X.Strata t) :
    IsTranslateStratum E0.gen g s.1 (shift i g s).1 := by
  have aux : ∀ (ρ : GeneratorAction _ P H), ρ = E.gen →
      ∀ v : E.X.Strata (ρ.triple g t), HEq v (E.strataAct g (i.stratum t s)) →
        IsTranslateStratum ρ g s.1 v.1 := by
    rintro _ rfl v hv
    rw [eq_of_heq hv, ← i.stratum_factors t s]
    exact A.strataAct_translate _ _ _
  rw [← i.stratum_factors _ (shift i g s)]
  exact aux _ i.gen_eq _ (shift_comm i g s)

theorem reflect {t u : FlowTriple P} (h : t = u)
    {s : E0.X.Strata t} {v : E0.X.Strata u}
    (he : HEq (i.stratum t s) (i.stratum u v)) : HEq s v := by
  subst u
  exact heq_of_eq ((i.stratum t).injective (eq_of_heq he))

theorem shift_one {t : FlowTriple P} (s : E0.X.Strata t) :
    shift i 1 s = cast (congrArg E0.X.Strata (E0.gen.triple_one t).symm) s := by
  refine eq_of_heq ((reflect i (E0.gen.triple_one t) ?_).trans (cast_heq _ _).symm)
  exact (shift_comm i 1 s).trans ((heq_of_eq (E.strataAct_one _)).trans (cast_heq _ _))

theorem strAct_congr (g : H) {t u : FlowTriple P} (h : t = u)
    {s : E.X.Strata t} {v : E.X.Strata u} (he : HEq s v) :
    HEq (E.strataAct g s) (E.strataAct g v) := by
  subst u
  rw [eq_of_heq he]

theorem shift_mul (g h : H) {t : FlowTriple P} (s : E0.X.Strata t) :
    shift i (g*h) s = cast (congrArg E0.X.Strata (E0.gen.triple_mul g h t).symm)
      (shift i g (shift i h s)) := by
  refine eq_of_heq ((reflect i (E0.gen.triple_mul g h t) ?_).trans (cast_heq _ _).symm)
  exact (shift_comm i _ s).trans ((heq_of_eq (E.strataAct_mul g h _)).trans
    ((cast_heq _ _).trans ((strAct_congr (E := E) g (tripleEq i h t)
      (shift_comm i h s).symm).trans (shift_comm i g _).symm)))

theorem shift_level (g : H) (t : FlowTriple P) (x : ↥(E0.X.obj t)) :
    (E0.stratification _).level (E0.act g t x) =
      shift i g ((E0.stratification t).level x) := by
  have aux : ∀ u, u = E.gen.triple g t → ∀ y : ↥(E.X.obj u),
      HEq y (E.act g t (i.incl t x).1) →
      HEq ((E.stratification u).level y)
        (E.strataAct g ((E.stratification t).level (i.incl t x).1)) := by
    rintro _ rfl y hy
    rw [eq_of_heq hy,E.strataAct_level]
  apply (i.stratum _).injective
  rw [i.stratum_level]
  refine eq_of_heq ((aux _ (tripleEq i g t).symm _ (i.Hcomm g t x)).trans ?_)
  rw [← i.stratum_level]
  exact (shift_comm i g _).symm

theorem shift_mono (g : H) {t : FlowTriple P} {s v : E0.X.Strata t} (h : s ≤ v) :
    shift i g s ≤ shift i g v := by
  have aux : ∀ u, u = E.gen.triple g t → ∀ a b : E.X.Strata u,
      HEq a (E.strataAct g (i.stratum t s)) → HEq b (E.strataAct g (i.stratum t v)) →
      a ≤ b := by
    rintro _ rfl a b ha hb
    rw [eq_of_heq ha,eq_of_heq hb]
    exact E.strataAct_mono g ((i.stratum _).monotone h)
  exact (i.stratum _).le_iff_le.mp
    (aux _ (tripleEq i g t).symm _ _ (shift_comm i _ _) (shift_comm i _ _))

def newDiagram : EquivariantFlowCategoryDiagram Z.toSemiBase P H where
  toFlowCategoryDiagram := E0.toFlowCategoryDiagram
  gen := E0.gen
  act := E0.act
  act_one := E0.act_one
  act_mul := E0.act_mul
  act_face := E0.act_face
  act_prod := E0.act_prod
  strataAct := shift i
  strataAct_one := shift_one i
  strataAct_mul := shift_mul i
  strataAct_level := shift_level i
  strataAct_mono := shift_mono i

def newInclusion : ClosedFlowInclusion B (newDiagram i) :=
  ⟨i.gen_eq, i.incl, i.face, i.prod, i.Hcomm, i.stratum, i.stratum_factors,
    i.stratum_level, i.codim⟩

end ImplicitAtlas.Full.EQ.HLift
end

