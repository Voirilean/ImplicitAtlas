import Mathlib
import ImplicitAtlas.Specs.Full.GA.Thickenings

/-!
# Elementary consequences for the thickenings (card GA02, proofs)

The coordinates `s_I|X_J`, the action of `Γ J` on `X_I` through the restriction `Γ J → Γ I`, and the
invariance/closedness of the zero sets `fullZero`, `regularZero`, `boundaryZero`
(Pardon Def. 3.1.1 (iv), Def. 3.2.1 (i)).
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Full.GA

universe u v w

variable {ι : Type u} {L : Labels.{u, v} ι} (C : Charts.{u, v, w} L)

theorem Charts.resAct_one {I J : Finset ι} (h : I ⊆ J) (x : C.space I) : C.resAct h 1 x = x := by
  unfold Charts.resAct
  rw [map_one]
  exact C.act_one I x

theorem Charts.resAct_mul {I J : Finset ι} (h : I ⊆ J) (g k : Gamma L J) (x : C.space I) :
    C.resAct h (g * k) x = C.resAct h g (C.resAct h k x) := by
  unfold Charts.resAct
  rw [map_mul]
  exact C.act_mul I _ _ x

theorem Charts.continuous_resAct {I J : Finset ι} (h : I ⊆ J) (g : Gamma L J) :
    Continuous (C.resAct h g) :=
  C.act_continuous I _

theorem Charts.resAct_mem_foot {I J : Finset ι} (h : I ⊆ J) (g : Gamma L J) {x : C.space I}
    (hx : x ∈ C.foot I J) : C.resAct h g x ∈ C.foot I J :=
  C.foot_act I J h _ x hx

theorem Charts.continuous_obs {I J : Finset ι} (h : I ⊆ J) : Continuous (C.obs h) :=
  continuous_pi fun _ => C.continuous_coord J _

/-- `s_I : X_J → E I` is `Γ J`-equivariant for the restriction `Γ J → Γ I`. -/
theorem Charts.obs_act {I J : Finset ι} (h : I ⊆ J) (g : Gamma L J) (y : C.space J) :
    C.obs h (C.act J g y) = rhoI L I (gammaRes L h g) (C.obs h y) :=
  funext fun a => C.coord_act J ⟨a.val, h a.property⟩ g y

/-- `extraZero C I J` is `(s_{J \ I}|X_J)⁻¹(0)`. -/
theorem extraZero_iff_obs [DecidableEq ι] {I J : Finset ι} {y : C.space J} :
    y ∈ extraZero C I J ↔
      C.obs (fun _ ha => (Finset.mem_sdiff.1 ha).1 : J \ I ⊆ J) y = 0 := by
  constructor
  · intro hy
    funext b
    exact hy ⟨b.val, (Finset.mem_sdiff.1 b.property).1⟩ (Finset.mem_sdiff.1 b.property).2
  · intro h a ha
    exact congrFun h ⟨a.val, Finset.mem_sdiff.2 ⟨a.property, ha⟩⟩

theorem fullZero_subset_extraZero (I J : Finset ι) : fullZero C J ⊆ extraZero C I J :=
  extraZero_mono C (Finset.empty_subset I) J

theorem regularZero_subset_fullZero (I : Finset ι) : regularZero C I ⊆ fullZero C I :=
  Set.inter_subset_right

theorem boundaryZero_subset_bd (I J : Finset ι) : boundaryZero C I J ⊆ C.bd J :=
  Set.inter_subset_left

theorem act_mem_fullZero {I : Finset ι} (g : Gamma L I) {y : C.space I}
    (hy : y ∈ fullZero C I) : C.act I g y ∈ fullZero C I :=
  act_mem_extraZero C g hy

theorem act_mem_regularZero {I : Finset ι} (g : Gamma L I) {y : C.space I}
    (hy : y ∈ regularZero C I) : C.act I g y ∈ regularZero C I :=
  ⟨C.reg_act I g y hy.1, act_mem_extraZero C g hy.2⟩

theorem act_mem_boundaryZero {I J : Finset ι} (g : Gamma L J) {y : C.space J}
    (hy : y ∈ boundaryZero C I J) : C.act J g y ∈ boundaryZero C I J :=
  ⟨C.bd_act J g y hy.1, act_mem_extraZero C g hy.2⟩

theorem isClosed_fullZero (I : Finset ι) : IsClosed (fullZero C I) :=
  isClosed_extraZero C ∅ I

theorem isClosed_boundaryZero (I J : Finset ι) : IsClosed (boundaryZero C I J) :=
  (C.bd_closed J).inter (isClosed_extraZero C I J)

end ImplicitAtlas.Full.GA

end
