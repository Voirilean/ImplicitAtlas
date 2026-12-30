import ImplicitAtlas.Impl.Full.GA.OpenRestriction.Reindex

noncomputable section

namespace ImplicitAtlas.Full.GA.OpenRestriction

set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 1000000

variable {X X₀ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι ι₀ : Type} [DecidableEq ι] {d : ℤ}
  (A : Atlas X ι d) (f : ι₀ ≃ ι) {j : X₀ → X}
  {V : ∀ I : Finset ι, Set (A.charts.space I)}
  (hV : IsSaturatedOpenFamily A j V)

/-- The chart spaces are the actual open subspaces, with the old action
transported through the isomorphism of product groups. -/
def charts : Charts.{0,0,0} (labels A.lab f) where
  space I := ↥(V (I.image f))
  act I g y := ⟨A.charts.act _ (up A.lab f I g) y.val, hV.2.1 _ _ _ y.property⟩
  act_continuous I g :=
    ((A.charts.act_continuous _ (up A.lab f I g)).comp continuous_subtype_val).subtype_mk _
  act_one I y := by
    apply Subtype.ext
    change A.charts.act _ (up A.lab f I 1) y.val = y.val
    rw [up_one]
    exact A.charts.act_one _ _
  act_mul I g k y := by
    apply Subtype.ext
    change A.charts.act _ (up A.lab f I (g * k)) y.val =
      A.charts.act _ (up A.lab f I g) (A.charts.act _ (up A.lab f I k) y.val)
    rw [up_mul]
    exact A.charts.act_mul _ _ _ _
  coord I a y := A.charts.coord _ (idx f I a) y.val
  continuous_coord I a := (A.charts.continuous_coord _ (idx f I a)).comp continuous_subtype_val
  coord_act I a g y := by
    have h := A.charts.coord_act _ (idx f I a) (up A.lab f I g) y.val
    rw [up_apply] at h
    exact h
  foot I J := Subtype.val ⁻¹' A.charts.foot (I.image f) (J.image f)
  foot_open I J h := (A.charts.foot_open _ _ (mono f h)).preimage continuous_subtype_val
  foot_act I J h g x hx := A.charts.foot_act _ _ (mono f h) (up A.lab f I g) x.val hx
  reg I := Subtype.val ⁻¹' A.charts.reg (I.image f)
  reg_act I g x hx := A.charts.reg_act _ (up A.lab f I g) x.val hx
  bd I := Subtype.val ⁻¹' A.charts.bd (I.image f)
  bd_closed I := (A.charts.bd_closed _).preimage continuous_subtype_val
  bd_act I g x hx := A.charts.bd_act _ (up A.lab f I g) x.val hx

/-- The added zero set pulls back exactly, even for incomparable index sets. -/
theorem zero_iff (I J : Finset ι₀) (y : (charts A f hV).space J) :
    y ∈ extraZero (charts A f hV) I J ↔
      y.val ∈ extraZero A.charts (I.image f) (J.image f) := by
  constructor
  · intro h b
    obtain ⟨a, rfl⟩ := (idx f J).surjective b
    intro ha
    exact h a (fun h' => ha ((mem f _ _).mpr h'))
  · intro h a ha
    exact h (idx f J a) (fun h' => ha ((mem f _ _).mp h'))

def includeZero (I J : Finset ι₀) (y : ↥(extraZero (charts A f hV) I J)) :
    ↥(extraZero A.charts (I.image f) (J.image f)) :=
  ⟨y.val.val, (zero_iff A f hV I J y.val).mp y.property⟩

def includeFoot (I J : Finset ι₀) (x : ↥((charts A f hV).foot I J)) :
    ↥(A.charts.foot (I.image f) (J.image f)) :=
  ⟨x.val.val, x.property⟩

include hV in
theorem psi_mem {I J : Finset ι} (h : I ⊆ J) (y : ↥(extraZero A.charts I J)) :
    y.val ∈ V J ↔ (A.transitions.psi I J h y).val ∈ V I :=
  hV.2.2.1 I J _ _ ⟨h, y.property, rfl⟩

def psi (I J : Finset ι₀) (h : I ⊆ J) (y : ↥(extraZero (charts A f hV) I J)) :
    ↥((charts A f hV).foot I J) :=
  let z := includeZero A f hV I J y
  let x := A.transitions.psi _ _ (mono f h) z
  ⟨⟨x.val, (psi_mem A hV (mono f h) z).mp y.val.property⟩, x.property⟩

theorem lift_zero {I J : Finset ι₀} (h : I ⊆ J)
    (y : ↥(extraZero A.charts (I.image f) (J.image f))) (x : ↥((charts A f hV).foot I J))
    (hy : A.transitions.psi _ _ (mono f h) y = includeFoot A f hV I J x) :
    ∃ z : ↥(extraZero (charts A f hV) I J), includeZero A f hV I J z = y ∧
      psi A f hV I J h z = x := by
  have hv : y.val ∈ V (J.image f) := by
    apply (psi_mem A hV (mono f h) y).mpr
    rw [hy]
    exact x.val.property
  refine ⟨⟨⟨y.val, hv⟩, (zero_iff A f hV I J _).mpr y.property⟩, rfl, ?_⟩
  exact Subtype.ext (Subtype.ext (congrArg (fun p : ↥(A.charts.foot (I.image f) (J.image f)) => p.val) hy))

end ImplicitAtlas.Full.GA.OpenRestriction

end
