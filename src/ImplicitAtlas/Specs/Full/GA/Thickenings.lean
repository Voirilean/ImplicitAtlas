import Mathlib
import ImplicitAtlas.Specs.Full.GA.Labels

/-!
# Equivariant thickenings, coordinates, footprints, regular loci and boundaries (card GA02)

Pardon, *Implicit atlases and integral virtual fundamental classes*, arXiv:1309.2370v6:
Definition 3.1.1 (iii)–(v), (vii) (pp. 31–32) and Definition 3.2.1 (pp. 33), generalizing the
finite-subset layout of the project card D01 (`ImplicitAtlas.ChartData`) from trivial to arbitrary
covering groups.

* (iii) Thickenings: a Hausdorff `Γ I`-space `X_I` for every *finite* `I ⊆ A` (here
  `I : Finset ι`, the index set `ι` being arbitrary).  The empty index `I = ∅` is kept: `X_∅` is the
  base, and `Γ ∅` is the trivial group (`Gamma.empty_subsingleton`, `Charts.act_empty`).
  For each group element the action is continuous, `1` acts as the identity and the action is
  multiplicative.  Nothing requires `X_I` to be compact, countable, regular (the regular locus is
  an arbitrary invariant subset) or the action to be free.
* (iv) Kuranishi maps: continuous coordinates `s_a : X_I → E a` for `a ∈ I`, equivariant along the
  projection `Γ I → Γ a` (`coord_act`).  For `I ⊆ J` the map `s_I : X_J → E I` is `Charts.obs`; it is
  `Γ J`-equivariant for the restriction `Γ J → Γ I` (`Charts.obs_act`, proved in
  `Impl/Full/GA/Thickenings/Basic.lean`, together with the invariance and closedness of `fullZero`,
  `regularZero`, `boundaryZero`).
* (v) Footprints: `U_{IJ} ⊆ X_I`, open and `Γ I`-invariant when `I ⊆ J` (`foot`).
* (vii) Regular locus `X_I^reg ⊆ X_I`: a `Γ I`-invariant subset (`reg`); neither open nor non-empty
  is required here (the openness axiom is a transversality axiom).
* Def. 3.2.1: a `Γ I`-invariant *closed* subset `∂X_I ⊆ X_I` (`bd`).  An atlas without boundary is the
  case `bd I = ∅`.

Footprint maps `ψ_{IJ}` (vi) and the compatibility/transversality axioms are *not* part of this layer
(GA03, GA04).

## Zero sets of added coordinates

`extraZero C I J = {y ∈ X_J | s_a(y) = 0 for all a ∈ J \ I}` is `(s_{J \ I}|X_J)⁻¹(0)` (the domain
of `ψ_{IJ}`), `fullZero C I = extraZero C ∅ I = (s_I|X_I)⁻¹(0)`,
`regularZero C I = (s_I|X_I^reg)⁻¹(0)` (covering axiom (x)), and `boundaryZero C I J =
(s_{J\I}|∂X_J)⁻¹(0)` (Def. 3.2.1 (i)).

The continuity of the coordinates is the standing convention of D01 (`ChartData.continuous_coord`).
-/

noncomputable section

-- See `Labels.lean`: the monoid structure on `E a →L[ℝ] E a` needs room in instance synthesis.
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Full.GA

universe u v w

/-- **Definition 3.1.1 (iii)–(v), (vii) and 3.2.1**: equivariant thickenings with coordinates,
footprints, regular loci and boundaries over the labels `L`, indexed by finite sets of indices. -/
structure Charts {ι : Type u} (L : Labels.{u, v} ι) where
  /-- The thickening `X_I`, a Hausdorff `Γ I`-space (`I = ∅` is the base). -/
  space : Finset ι → Type w
  [topology : ∀ I : Finset ι, TopologicalSpace (space I)]
  [hausdorff : ∀ I : Finset ι, T2Space (space I)]
  /-- The action of `g : Γ I` on `X_I`. -/
  act : ∀ I : Finset ι, Gamma L I → space I → space I
  act_continuous : ∀ (I : Finset ι) (g : Gamma L I), Continuous (act I g)
  act_one : ∀ (I : Finset ι) (x : space I), act I 1 x = x
  act_mul : ∀ (I : Finset ι) (g h : Gamma L I) (x : space I),
    act I (g * h) x = act I g (act I h x)
  /-- The Kuranishi coordinate `s_a : X_I → E a`, for `a ∈ I`. -/
  coord : ∀ (I : Finset ι) (a : ↥I), space I → L.E a.val
  continuous_coord : ∀ (I : Finset ι) (a : ↥I), Continuous (coord I a)
  /-- Equivariance of `s_a` along the projection `Γ I → Γ a`. -/
  coord_act : ∀ (I : Finset ι) (a : ↥I) (g : Gamma L I) (x : space I),
    coord I a (act I g x) = L.ρ a.val (g a) (coord I a x)
  /-- The footprint `U_{IJ} ⊆ X_I` (only meaningful for `I ⊆ J`). -/
  foot : ∀ I : Finset ι, Finset ι → Set (space I)
  foot_open : ∀ (I J : Finset ι), I ⊆ J → IsOpen (foot I J)
  foot_act : ∀ (I J : Finset ι), I ⊆ J → ∀ (g : Gamma L I) (x : space I),
    x ∈ foot I J → act I g x ∈ foot I J
  /-- The regular locus `X_I^reg ⊆ X_I`. -/
  reg : ∀ I : Finset ι, Set (space I)
  reg_act : ∀ (I : Finset ι) (g : Gamma L I) (x : space I), x ∈ reg I → act I g x ∈ reg I
  /-- The boundary `∂X_I ⊆ X_I` (Def. 3.2.1). -/
  bd : ∀ I : Finset ι, Set (space I)
  bd_closed : ∀ I : Finset ι, IsClosed (bd I)
  bd_act : ∀ (I : Finset ι) (g : Gamma L I) (x : space I), x ∈ bd I → act I g x ∈ bd I

attribute [instance] Charts.topology Charts.hausdorff

variable {ι : Type u} {L : Labels.{u, v} ι} (C : Charts.{u, v, w} L)

/-- The set of points of `X_J` on which the coordinates of the added indices `J \ I` vanish:
`(s_{J \ I}|X_J)⁻¹(0)`, the domain of the footprint map `ψ_{IJ}`. -/
def extraZero (C : Charts.{u, v, w} L) (I J : Finset ι) : Set (C.space J) :=
  {y | ∀ a : ↥J, a.val ∉ I → C.coord J a y = 0}

/-- The zero set of *all* coordinates `(s_I|X_I)⁻¹(0)` (no coordinate is exempted). -/
def fullZero (C : Charts.{u, v, w} L) (I : Finset ι) : Set (C.space I) :=
  extraZero C ∅ I

/-- The regular zeros `(s_I|X_I^reg)⁻¹(0)`, whose images cover `X_∅` by the covering axiom. -/
def regularZero (C : Charts.{u, v, w} L) (I : Finset ι) : Set (C.space I) :=
  C.reg I ∩ extraZero C ∅ I

/-- The boundary meets the added zeros `(s_{J \ I}|∂X_J)⁻¹(0)` (Def. 3.2.1 (i)). -/
def boundaryZero (C : Charts.{u, v, w} L) (I J : Finset ι) : Set (C.space J) :=
  C.bd J ∩ extraZero C I J

/-- `s_I|X_J : X_J → E I` for `I ⊆ J` (Def. 3.1.1 (iv)): all coordinates indexed by `I`. -/
def Charts.obs {I J : Finset ι} (h : I ⊆ J) (y : C.space J) : E L I :=
  fun a => C.coord J ⟨a.val, h a.property⟩ y

/-- The action of `Γ J` on `X_I` for `I ⊆ J` through the restriction `Γ J → Γ I`. -/
def Charts.resAct {I J : Finset ι} (h : I ⊆ J) (g : Gamma L J) (x : C.space I) : C.space I :=
  C.act I (gammaRes L h g) x

/-! ### The base index `∅` -/

/-- `Γ ∅` is the trivial group: the product over the empty index set. -/
theorem Gamma.eq_one_of_empty (L : Labels.{u, v} ι) (g : Gamma L (∅ : Finset ι)) : g = 1 :=
  funext fun a => absurd a.property (Finset.not_mem_empty _)

/-- The base thickening `X_∅` carries the trivial action. -/
theorem Charts.act_empty (g : Gamma L (∅ : Finset ι)) (x : C.space ∅) : C.act ∅ g x = x := by
  rw [Gamma.eq_one_of_empty L g, C.act_one]

/-! ### The group acts by homeomorphisms -/

theorem Charts.act_inv_act (I : Finset ι) (g : Gamma L I) (x : C.space I) :
    C.act I g⁻¹ (C.act I g x) = x := by
  rw [← C.act_mul, inv_mul_cancel, C.act_one]

theorem Charts.act_act_inv (I : Finset ι) (g : Gamma L I) (x : C.space I) :
    C.act I g (C.act I g⁻¹ x) = x := by
  rw [← C.act_mul, mul_inv_cancel, C.act_one]

/-- Each group element acts by a homeomorphism of `X_I`. -/
def Charts.actHomeo (I : Finset ι) (g : Gamma L I) : C.space I ≃ₜ C.space I where
  toFun := C.act I g
  invFun := C.act I g⁻¹
  left_inv x := C.act_inv_act I g x
  right_inv x := C.act_act_inv I g x
  continuous_toFun := C.act_continuous I g
  continuous_invFun := C.act_continuous I g⁻¹

/-! ### Invariance of footprints, regular loci and boundaries (both directions) -/

theorem Charts.act_mem_foot_iff {I J : Finset ι} (h : I ⊆ J) (g : Gamma L I) (x : C.space I) :
    C.act I g x ∈ C.foot I J ↔ x ∈ C.foot I J :=
  ⟨fun hx => by simpa [C.act_inv_act] using C.foot_act I J h g⁻¹ _ hx, C.foot_act I J h g x⟩

theorem Charts.act_mem_reg_iff (I : Finset ι) (g : Gamma L I) (x : C.space I) :
    C.act I g x ∈ C.reg I ↔ x ∈ C.reg I :=
  ⟨fun hx => by simpa [C.act_inv_act] using C.reg_act I g⁻¹ _ hx, C.reg_act I g x⟩

theorem Charts.act_mem_bd_iff (I : Finset ι) (g : Gamma L I) (x : C.space I) :
    C.act I g x ∈ C.bd I ↔ x ∈ C.bd I :=
  ⟨fun hx => by simpa [C.act_inv_act] using C.bd_act I g⁻¹ _ hx, C.bd_act I g x⟩

/-! ### The action of `Γ J` on `X_I` through the restriction `Γ J → Γ I` -/

/-! ### The coordinates `s_I` and the zero sets -/

theorem mem_extraZero {I J : Finset ι} {y : C.space J} :
    y ∈ extraZero C I J ↔ ∀ a : ↥J, a.val ∉ I → C.coord J a y = 0 := Iff.rfl

theorem extraZero_self (J : Finset ι) : extraZero C J J = Set.univ :=
  Set.eq_univ_of_forall fun _ a ha => absurd a.property ha

theorem extraZero_mono {I I' : Finset ι} (h : I ⊆ I') (J : Finset ι) :
    extraZero C I J ⊆ extraZero C I' J :=
  fun _ hy a ha => hy a fun haI => ha (h haI)

theorem fullZero_eq (I : Finset ι) : fullZero C I = extraZero C ∅ I := rfl

theorem act_mem_extraZero {I J : Finset ι} (g : Gamma L J) {y : C.space J}
    (hy : y ∈ extraZero C I J) : C.act J g y ∈ extraZero C I J := by
  intro a ha
  rw [C.coord_act, hy a ha, map_zero]

theorem isClosed_extraZero (I J : Finset ι) : IsClosed (extraZero C I J) := by
  have : extraZero C I J = ⋂ a : ↥J, ⋂ _ : a.val ∉ I, C.coord J a ⁻¹' {0} := by
    ext y
    simp [extraZero]
  rw [this]
  exact isClosed_iInter fun a => isClosed_iInter fun _ =>
    isClosed_singleton.preimage (C.continuous_coord J a)

end ImplicitAtlas.Full.GA

end
