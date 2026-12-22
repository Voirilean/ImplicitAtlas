import ImplicitAtlas.Specs.Full.GA.StabilizerOrientation
import ImplicitAtlas.Specs.Full.GA.OrientationSystem
import ImplicitAtlas.Specs.Full.HA.PointTransport

/-! # Transport of the chart orientation line along the group action, and equivariance

Pardon, arXiv:1309.2370v6, Definition 4.1.2–3 (p. 34) and A.6.2 (p. 126).

* `chartTransport A R I y g : chartLine A I y R →ₗ[R] chartLine A I (g · y) R` is the map `g_*` on
  the orientation sheaf `o_{X_I^reg}` of the chart (A.6.2), induced by the actual homeomorphism
  `act g` of the regular locus: `HA.pointMap` on the local homology at the top degree `regDim` in
  the interior, and on the local homology of the boundary manifold `∂X_I^reg` in degree
  `regDim - 1` at a boundary point.  It is defined for *every* `g ∈ Γ I` and *every* regular point
  `y`, not only for elements fixing `y`.
* `ChartTransportId`, `ChartTransportComp`, `ChartTransportFixed` are the statements that this is an
  action of `Γ I` and that at a fixed point of `g` it is the stabilizer action `chartLineAction`
  of GA06 (Def 4.1.2).
* `EquivariantIdentification A R O e` is the `Γ I`-equivariance of the isomorphisms
  `ψ*_{∅I} o_X ≅ o_{X_I^reg} ⊗ o_{E_I}^∨ = Hom(o_{E_I}, o_{X_I^reg,·})` of Definition 4.1.3:
  for every `g ∈ Γ I` the identifications at `y` and at `g · y` (over the same base point) are
  intertwined by `g_*` on the chart line and `ρ_I(g)_*` on `o_{E_I}`; and, for a stabilizer
  element, the values of `e` commute with the two actions (Definition 4.1.2).

No map is chosen freely: every transport is induced by the actual maps of spaces. -/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.GA

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ}

/-! ### The action on the regular locus and on its boundary -/

section Action
variable (A : Atlas X ι d)

theorem regularAct_one (I : Finset ι) (y : A.Regular I) : A.regularAct I 1 y = y :=
  Subtype.ext (A.charts.act_one I y.val)

theorem regularAct_mul (I : Finset ι) (g h : Gamma A.lab I) (y : A.Regular I) :
    A.regularAct I g (A.regularAct I h y) = A.regularAct I (g * h) y :=
  Subtype.ext (A.charts.act_mul I g h y.val).symm

theorem regularAct_fixed (I : Finset ι) (y : A.Regular I) (g : Gamma A.lab I)
    (h : A.charts.act I g y.val = y.val) : A.regularAct I g y = y := Subtype.ext h

theorem regularAct_mem_bd_iff (I : Finset ι) (y : A.Regular I) (g : Gamma A.lab I) :
    (A.regularAct I g y).val ∈ A.charts.bd I ↔ y.val ∈ A.charts.bd I :=
  A.charts.act_mem_bd_iff I g y.val

/-- The action sends the complement of `y` into the complement of `g · y`. -/
theorem regCont_mapsTo_any (I : Finset ι) (y : A.Regular I) (g : Gamma A.lab I) :
    Set.MapsTo (regCont A I g) ({y}ᶜ : Set (A.Regular I))
      ({A.regularAct I g y}ᶜ : Set (A.Regular I)) := by
  intro z hz hyz
  exact hz (regCont_injective A I g (Set.mem_singleton_iff.mp hyz))

/-- The action on the boundary sends the complement of `y` into the complement of `g · y`. -/
theorem bdCont_mapsTo_any (I : Finset ι) (y : A.Regular I) (hy : y.val ∈ A.charts.bd I)
    (g : Gamma A.lab I) :
    Set.MapsTo (bdCont A I g) ({(⟨y, hy⟩ : BoundaryRegular A I)}ᶜ : Set (BoundaryRegular A I))
      ({(⟨A.regularAct I g y, A.charts.bd_act I g y.val hy⟩ : BoundaryRegular A I)}ᶜ) := by
  intro z hz hyz
  exact hz (bdCont_injective A I g (Set.mem_singleton_iff.mp hyz))

/-- `ψ_{∅I}` is `Γ I`-invariant (the base carries the trivial action), so a footprint over `x`
at `y` gives a footprint over `x` at `g · y`. -/
theorem footTransport (I : Finset ι) (y : A.Regular I) (x : X)
    (p : Foot A.transitions ∅ I y.val (A.base x)) (g : Gamma A.lab I) :
    Foot A.transitions ∅ I (A.regularAct I g y).val (A.base x) := by
  have h := Foot.act A.transitions (Finset.empty_subset I) p g
  rw [show A.charts.resAct (Finset.empty_subset I) g (A.base x) = A.base x from
    A.charts.act_empty _ _] at h
  exact h

end Action

/-! ### Transport of the orientation lines along the action -/

section Transport
variable (A : Atlas X ι d)

/-- Interior transport (A.6.2): the map `g_*` on the local homology `H_n(X_I^reg, X_I^reg ∖ y)`
induced by the homeomorphism `act g` of the regular locus, for any `g ∈ Γ I`. -/
def interiorTransport (R : Type) [CommRing R] (I : Finset ι) (y : A.Regular I)
    (g : Gamma A.lab I) : interiorLine A I y R →ₗ[R] interiorLine A I (A.regularAct I g y) R :=
  HA.pointMap R y (A.regularAct I g y) (regDim A I) (regCont A I g) (regCont_mapsTo_any A I y g)

/-- Boundary transport (A.6.2, (A.6.1)–(A.6.3)): the map `g_*` on the local homology of the
boundary manifold `H_{n-1}(∂X_I^reg, ∂X_I^reg ∖ y)`, induced by `act g` restricted to the boundary. -/
def boundaryTransport (R : Type) [CommRing R] (I : Finset ι) (y : A.Regular I)
    (hy : y.val ∈ A.charts.bd I) (g : Gamma A.lab I) :
    boundaryLine A I y hy R →ₗ[R]
      boundaryLine A I (A.regularAct I g y) (A.charts.bd_act I g y.val hy) R :=
  HA.pointMap R (⟨y, hy⟩ : BoundaryRegular A I)
    (⟨A.regularAct I g y, A.charts.bd_act I g y.val hy⟩ : BoundaryRegular A I)
    (regDim A I - 1) (bdCont A I g) (bdCont_mapsTo_any A I y hy g)

open Classical in
/-- **Transport along the group action** (Def 4.1.3, A.6.2): the map
`g_* : o_{X_I^reg, y} → o_{X_I^reg, g · y}` on the orientation line of the chart, for *every*
`g ∈ Γ I` and every regular point `y`.  In the interior it is the top local homology of
`X_I^reg`, at a boundary point the local homology of `∂X_I^reg` one degree lower; both are
induced by the actual homeomorphism `act g` of the chart (`HA.pointMap`). -/
def chartTransport (R : Type) [CommRing R] (I : Finset ι) (y : A.Regular I) (g : Gamma A.lab I) :
    chartLine A I y R →ₗ[R] chartLine A I (A.regularAct I g y) R :=
  if hy : y.val ∈ A.charts.bd I then
    (eqToHom (chartLine_of_bd A I (A.regularAct I g y) (A.charts.bd_act I g y.val hy) R).symm).hom ∘ₗ
      boundaryTransport A R I y hy g ∘ₗ (eqToHom (chartLine_of_bd A I y hy R)).hom
  else
    (eqToHom (chartLine_of_not_bd A I (A.regularAct I g y)
      ((regularAct_mem_bd_iff A I y g).not.mpr hy) R).symm).hom ∘ₗ
      interiorTransport A R I y g ∘ₗ (eqToHom (chartLine_of_not_bd A I y hy R)).hom

theorem chartTransport_of_bd (R : Type) [CommRing R] (I : Finset ι) (y : A.Regular I)
    (hy : y.val ∈ A.charts.bd I) (g : Gamma A.lab I) :
    chartTransport A R I y g =
      (eqToHom (chartLine_of_bd A I (A.regularAct I g y) (A.charts.bd_act I g y.val hy) R).symm).hom ∘ₗ
        boundaryTransport A R I y hy g ∘ₗ (eqToHom (chartLine_of_bd A I y hy R)).hom :=
  dif_pos hy

theorem chartTransport_of_not_bd (R : Type) [CommRing R] (I : Finset ι) (y : A.Regular I)
    (hy : y.val ∉ A.charts.bd I) (g : Gamma A.lab I) :
    chartTransport A R I y g =
      (eqToHom (chartLine_of_not_bd A I (A.regularAct I g y)
        ((regularAct_mem_bd_iff A I y g).not.mpr hy) R).symm).hom ∘ₗ
        interiorTransport A R I y g ∘ₗ (eqToHom (chartLine_of_not_bd A I y hy R)).hom :=
  dif_neg hy

end Transport

/-! ### Statements: the transport is an action and agrees with the stabilizer action -/

/-- The orientation line depends only on the point, as an object. -/
theorem chartLine_congr (A : Atlas X ι d) {R : Type} [CommRing R] (I : Finset ι)
    {y z : A.Regular I} (h : y = z) : chartLine A I y R = chartLine A I z R := by rw [h]

/-- Statement (to be proved): transport by the identity element is the canonical identification of
the line at `y` with the line at `1 · y = y`. -/
def ChartTransportId (A : Atlas X ι d) (R : Type) [CommRing R] (I : Finset ι) (y : A.Regular I) :
    Prop :=
  chartTransport A R I y 1 =
    (eqToHom (chartLine_congr A I (regularAct_one A I y)).symm).hom

/-- Statement (to be proved): transport is multiplicative, `(g h)_* = g_* ∘ h_*`. -/
def ChartTransportComp (A : Atlas X ι d) (R : Type) [CommRing R] (I : Finset ι) (y : A.Regular I)
    (g h : Gamma A.lab I) : Prop :=
  chartTransport A R I y (g * h) =
    (eqToHom (chartLine_congr A I (regularAct_mul A I g h y))).hom ∘ₗ
      (chartTransport A R I (A.regularAct I h y) g ∘ₗ chartTransport A R I y h)

/-- Statement (to be proved): at a point `y` fixed by `g`, the transport is the stabilizer action
`chartLineAction` of GA06 (Def 4.1.2), up to the canonical identification of `g · y` with `y`. -/
def ChartTransportFixed (A : Atlas X ι d) (R : Type) [CommRing R] (I : Finset ι) (y : A.Regular I)
    (g : Gamma A.lab I) (h : A.charts.act I g y.val = y.val) : Prop :=
  chartTransport A R I y g =
    (eqToHom (chartLine_congr A I (regularAct_fixed A I y g h)).symm).hom ∘ₗ
      (chartLineAction (R := R) A I y g h).hom

/-! ### Equivariance of the identifications (Def 4.1.3) -/

/-- **Equivariance under every group element** (Def 4.1.3: the isomorphisms
`ψ*_{∅I} o_X ≅ o_{X_I^reg} ⊗ o_{E_I}^∨` are `Γ I`-equivariant): for `y` over `x`, every `g ∈ Γ I`
and the transported footprint at `g · y`, the identification at `g · y` applied to the action
`ρ_I(g)_*` on `o_{E_I}` equals the transport `g_*` applied to the identification at `y`. -/
def EquivariantTransport (A : Atlas X ι d) (R : Type) [CommRing R] (O : OrientationSystem X R)
    (e : OrientationIdentification A R O) : Prop :=
  ∀ (I : Finset ι) (x : X) (y : A.Regular I) (p : Foot A.transitions ∅ I y.val (A.base x))
    (g : Gamma A.lab I) (p' : Foot A.transitions ∅ I (A.regularAct I g y).val (A.base x))
    (v : O.fiber x) (w : ObsLine A.lab I R),
    e I x (A.regularAct I g y) p' v ((obsLineAction A.lab I g).hom w) =
      chartTransport A R I y g (e I x y p v w)

/-- **Stabilizers commute with the values of `e`** (Def 4.1.2: the stabilizer `(Γ I)_y` acts
trivially on `o_{X_I^reg, y} ⊗ o_{E_I}^∨`): for `g` fixing `y`, the map
`e I x y p v : o_{E_I} → o_{X_I^reg, y}` intertwines `obsLineAction g` and `chartLineAction g`
(equivalently, it is fixed by `homLineAction`). -/
def EquivariantStabilizer (A : Atlas X ι d) (R : Type) [CommRing R] (O : OrientationSystem X R)
    (e : OrientationIdentification A R O) : Prop :=
  ∀ (I : Finset ι) (x : X) (y : A.Regular I) (p : Foot A.transitions ∅ I y.val (A.base x))
    (g : Gamma A.lab I) (h : A.charts.act I g y.val = y.val)
    (v : O.fiber x) (w : ObsLine A.lab I R),
    e I x y p v ((obsLineAction A.lab I g).hom w) = (chartLineAction (R := R) A I y g h).hom (e I x y p v w)

/-- The `Γ I`-equivariance of the identification `e` required in Definition 4.1.3: equivariance under
the transport by every group element, together with the stabilizer condition of Definition 4.1.2. -/
def EquivariantIdentification (A : Atlas X ι d) (R : Type) [CommRing R] (O : OrientationSystem X R)
    (e : OrientationIdentification A R O) : Prop :=
  EquivariantTransport A R O e ∧ EquivariantStabilizer A R O e

end ImplicitAtlas.Full.GA
end
