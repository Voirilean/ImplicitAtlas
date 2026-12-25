import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.ChartTransport
import ImplicitAtlas.Specs.Full.GA.NormalComparison

/-!
# The transport of homomorphisms is bijective, and trivial on stabilizers

Pardon, arXiv:1309.2370v6, Definition 4.1.2 (p. 34) and A.6.2 (p. 126).

For `I ⊆ A`, an element `g ∈ Γ I` and a regular point `y` of the chart `X_I`, a homomorphism
`f : o_{E_I} → o_{X_I^reg, y}` from the obstruction line to the chart line is transported to
`homTransport A R I y g f = g_* ∘ f ∘ ρ_I(g⁻¹)_* : o_{E_I} → o_{X_I^reg, g · y}`: on the chart
line by the map `chartTransport A R I y g` induced by the homeomorphism `act g` of the chart
(A.6.2), and on the obstruction line by the map `obsLineAction A.lab I g⁻¹` induced by the
linear map `ρ_I(g⁻¹)` of the obstruction space.

`TransportActionLaws` records the two facts needed about this transport:

* (i) it is bijective for every `g ∈ Γ I`, the inverse being the transport by `g⁻¹` composed with
  the canonical identification `g⁻¹ · g · y = y`; this is the action of `Γ I` on
  `Hom(o_{E_I}, o_{X_I^reg, ·})` (Pardon A.6.2), built from `ChartTransportComp` (in the form of
  `chartMap_mul`) and the group laws `obsLineAction_mul` / `obsLineAction_one`;
* (ii) at a regular zero `y` of the section `s_I` which is fixed by `g`, the transport is the
  identity: this is exactly the local orientability `LocallyOrientableOver A R` of Definition
  4.1.2 (the stabilizer `(Γ I)_y` acts trivially on `o_{X_I^reg, y} ⊗ o_{E_I}^∨ =
  Hom(o_{E_I}, o_{X_I^reg, y})`), combined with `ChartTransportFixed` and
  `obsLineAction (g * g⁻¹) = 𝟙`.

Both statements hold for every atlas, every coefficient ring `R` (Convention 4.0.1), every `I`
and every regular point `y`.
-/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence

open ImplicitAtlas.Full ImplicitAtlas.Full.GA

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R] (I : Finset ι)

/-! ### The inverse of a group element -/

/-- Transporting by `g` and then by `g⁻¹` returns the point: `g⁻¹ · (g · y) = y`. -/
theorem regularAct_inv_cancel (y : A.Regular I) (g : Gamma A.lab I) :
    A.regularAct I g⁻¹ (A.regularAct I g y) = y := by
  rw [regularAct_mul A I g⁻¹ g y, inv_mul_cancel]
  exact regularAct_one A I y

/-- `chartMap` at a group element equal to the identity is the identity. -/
theorem chartMap_one' (g : Gamma A.lab I) (e : g = 1) (y : A.Regular I)
    (h : A.regularAct I g y = y) : chartMap A R I g y y h = 𝟙 _ := by
  subst e
  exact chartMap_one A R I y

/-- The chart maps of `g` and of `g⁻¹` are mutually inverse, in both orders (the cases
`g⁻¹ * g = 1` and `g * g⁻¹ = 1` of `chartMap_mul`). -/
theorem chartMap_inv (g : Gamma A.lab I) (y z : A.Regular I) (hz : A.regularAct I g y = z)
    (hw : A.regularAct I g⁻¹ z = y) :
    (chartMap A R I g y z hz ≫ chartMap A R I g⁻¹ z y hw = 𝟙 _) ∧
      (chartMap A R I g⁻¹ z y hw ≫ chartMap A R I g y z hz = 𝟙 _) := by
  constructor
  · rw [← chartMap_mul A R I g⁻¹ g y z y hz hw
      (by rw [inv_mul_cancel]; exact regularAct_one A I y)]
    exact chartMap_one' A R I _ (inv_mul_cancel g) y _
  · rw [← chartMap_mul A R I g g⁻¹ z y z hw hz
      (by rw [mul_inv_cancel]; exact regularAct_one A I z)]
    exact chartMap_one' A R I _ (mul_inv_cancel g) z _

/-- The chart line part of the inverse of the transport: transporting the chart line by `g` and
then back by `g⁻¹` is the identity of the chart line at `y`. -/
theorem chartMap_inv_comp_transport (y : A.Regular I) (g : Gamma A.lab I) :
    (chartMap A R I g⁻¹ (A.regularAct I g y) y (regularAct_inv_cancel A I y g)).hom ∘ₗ
      chartTransport A R I y g =
        (LinearMap.id : ↥(chartLine A I y R) →ₗ[R] ↥(chartLine A I y R)) := by
  rw [chartTransport_eq_chartMap]
  exact congrArg ModuleCat.Hom.hom
    (chartMap_inv A R I g y (A.regularAct I g y) rfl (regularAct_inv_cancel A I y g)).1

/-- The chart line part of the inverse of the transport, in the other order: transporting the
chart line by `g⁻¹` and then by `g` is the identity of the chart line at `g · y`. -/
theorem chartTransport_comp_chartMap_inv (y : A.Regular I) (g : Gamma A.lab I) :
    chartTransport A R I y g ∘ₗ
      (chartMap A R I g⁻¹ (A.regularAct I g y) y (regularAct_inv_cancel A I y g)).hom =
        (LinearMap.id :
          ↥(chartLine A I (A.regularAct I g y) R) →ₗ[R] ↥(chartLine A I (A.regularAct I g y) R)) := by
  have hc : chartMap A R I g⁻¹ (A.regularAct I g y) y (regularAct_inv_cancel A I y g) ≫
      chartMap A R I g y (A.regularAct I g y) rfl = 𝟙 _ := by
    rw [← chartMap_mul A R I g g⁻¹ (A.regularAct I g y) y (A.regularAct I g y)
      (regularAct_inv_cancel A I y g) rfl (by rw [mul_inv_cancel]; exact regularAct_one A I _)]
    exact chartMap_one' A R I _ (mul_inv_cancel g) _ _
  rw [chartTransport_eq_chartMap]
  exact congrArg ModuleCat.Hom.hom hc

/-- The obstruction line part of the inverse of the transport: `ρ_I(g)_* ∘ ρ_I(g⁻¹)_* = 𝟙`. -/
theorem obsLineAction_inv_comp (g : Gamma A.lab I) :
    (obsLineAction (R := R) A.lab I g).hom ∘ₗ (obsLineAction (R := R) A.lab I g⁻¹).hom =
      (LinearMap.id : ↥(ObsLine A.lab I R) →ₗ[R] ↥(ObsLine A.lab I R)) := by
  have h1 : (obsLineAction (R := R) A.lab I g⁻¹ : ObsLine A.lab I R ⟶ ObsLine A.lab I R) ≫
      obsLineAction A.lab I g = 𝟙 _ := by
    rw [← obsLineAction_mul, mul_inv_cancel]
    exact obsLineAction_one A.lab I
  exact congrArg ModuleCat.Hom.hom h1

/-- The obstruction line part of the inverse of the transport, in the other order:
`ρ_I(g⁻¹)_* ∘ ρ_I(g)_* = 𝟙`. -/
theorem obsLineAction_inv_comp' (g : Gamma A.lab I) :
    (obsLineAction (R := R) A.lab I g⁻¹).hom ∘ₗ (obsLineAction (R := R) A.lab I g).hom =
      (LinearMap.id : ↥(ObsLine A.lab I R) →ₗ[R] ↥(ObsLine A.lab I R)) := by
  have h1 : (obsLineAction (R := R) A.lab I g : ObsLine A.lab I R ⟶ ObsLine A.lab I R) ≫
      obsLineAction A.lab I g⁻¹ = 𝟙 _ := by
    rw [← obsLineAction_mul, inv_mul_cancel]
    exact obsLineAction_one A.lab I
  exact congrArg ModuleCat.Hom.hom h1

/-! ### The inverse of the transport of homomorphisms -/

/-- The inverse of `homTransport A R I y g`: transport by `g⁻¹`, composed with the canonical
identification of `g⁻¹ · g · y = y`. -/
def homTransportSymm (y : A.Regular I) (g : Gamma A.lab I)
    (F : ObsLine A.lab I R →ₗ[R] chartLine A I (A.regularAct I g y) R) :
    ObsLine A.lab I R →ₗ[R] chartLine A I y R :=
  (chartMap A R I g⁻¹ (A.regularAct I g y) y (regularAct_inv_cancel A I y g)).hom ∘ₗ
    F ∘ₗ (obsLineAction (R := R) A.lab I g).hom

theorem homTransportSymm_comp_homTransport (y : A.Regular I) (g : Gamma A.lab I)
    (f : ObsLine A.lab I R →ₗ[R] chartLine A I y R) :
    homTransportSymm A R I y g (homTransport A R I y g f) = f := by
  have h1 := chartMap_inv_comp_transport A R I y g
  have h2 := obsLineAction_inv_comp' A R I g
  unfold homTransportSymm homTransport
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← LinearMap.comp_assoc]
  simp only [h1, h2, LinearMap.id_comp, LinearMap.comp_id]

theorem homTransport_comp_homTransportSymm (y : A.Regular I) (g : Gamma A.lab I)
    (F : ObsLine A.lab I R →ₗ[R] chartLine A I (A.regularAct I g y) R) :
    homTransport A R I y g (homTransportSymm A R I y g F) = F := by
  have h1 := chartTransport_comp_chartMap_inv A R I y g
  have h2 := obsLineAction_inv_comp A R I g
  unfold homTransportSymm homTransport
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← LinearMap.comp_assoc]
  simp only [h1, h2, LinearMap.id_comp, LinearMap.comp_id]

/-- **(i) The transport is bijective**, with inverse `homTransportSymm`. -/
theorem homTransport_bijective (y : A.Regular I) (g : Gamma A.lab I) :
    Function.Bijective (homTransport A R I y g) := by
  constructor
  · intro f f' h
    have h' := congrArg (homTransportSymm A R I y g) h
    rw [homTransportSymm_comp_homTransport, homTransportSymm_comp_homTransport] at h'
    exact h'
  · intro F
    exact ⟨homTransportSymm A R I y g F, homTransport_comp_homTransportSymm A R I y g F⟩

/-! ### (ii) The transport is trivial on stabilizers -/

/-- At a regular zero `y` of the section `s_I` which is fixed by `g`, the transport by `g` is the
identity on `Hom(o_{E_I}, o_{X_I^reg, y})`: the stabilizer `(Γ I)_y` acts trivially, which is the
local orientability `LocallyOrientableOver A R` of Definition 4.1.2. -/
theorem homTransport_fixed (y : A.Regular I) (g : Gamma A.lab I)
    (h : A.charts.act I g y.val = y.val) (hy : y.val ∈ ImplicitAtlas.Full.GA.extraZero A.charts ∅ I)
    (hO : LocallyOrientableOver A R) (f : ObsLine A.lab I R →ₗ[R] chartLine A I y R) :
    (eqToHom (chartLine_congr A I (regularAct_fixed A I y g h))).hom ∘ₗ
      homTransport A R I y g f = f := by
  have hfix : chartTransport A R I y g =
      (eqToHom (chartLine_congr A I (regularAct_fixed A I y g h)).symm).hom ∘ₗ
        (chartLineAction (R := R) A I y g h).hom := chartTransportFixed A R I y g h
  -- the stabilizer element `g` intertwines the two actions (Definition 4.1.2)
  have hint : ∀ w : ObsLine A.lab I R,
      f ((obsLineAction (R := R) A.lab I g).hom w) =
        (chartLineAction (R := R) A I y g h).hom (f w) := by
    intro w
    have hh := hO I y hy g h (ModuleCat.homEquiv.symm f)
    have hh' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hh) w
    simpa [ModuleCat.hom_comp, ModuleCat.hom_ofHom] using hh'
  -- `ρ_I(g)_* ∘ ρ_I(g⁻¹)_* = 𝟙`
  have hinv : ∀ w : ObsLine A.lab I R,
      (obsLineAction (R := R) A.lab I g).hom ((obsLineAction (R := R) A.lab I g⁻¹).hom w) = w := by
    intro w
    simpa using LinearMap.congr_fun (obsLineAction_inv_comp A R I g) w
  -- the canonical identifications of `g · y` and `y` cancel
  have heq : ∀ w : chartLine A I y R,
      (eqToHom (chartLine_congr A I (regularAct_fixed A I y g h))).hom
        ((eqToHom (chartLine_congr A I (regularAct_fixed A I y g h)).symm).hom w) = w := by
    intro w
    have hh : (eqToHom (chartLine_congr A I (regularAct_fixed A I y g h)).symm :
        chartLine A I y R ⟶ chartLine A I (A.regularAct I g y) R) ≫
        eqToHom (chartLine_congr A I (regularAct_fixed A I y g h)) = 𝟙 _ := by
      rw [eqToHom_trans]
      congr 1
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hh) w
  ext v
  simp only [LinearMap.comp_apply, homTransport, hfix]
  rw [heq, ← hint, hinv]

/-! ### The two laws -/

/-- **The two transport action laws** (Pardon, Definition 4.1.2, p. 34, and A.6.2, p. 126), for
every atlas, every coefficient ring, every `I` and every regular point `y`:

* (i) `homTransport A R I y g` is bijective for every `g ∈ Γ I` (the action of `Γ I` on
  `Hom(o_{E_I}, o_{X_I^reg, ·})`);
* (ii) at a regular zero `y` of `s_I` fixed by `g`, the transport is the identity, i.e. the
  stabilizer `(Γ I)_y` acts trivially on `Hom(o_{E_I}, o_{X_I^reg, y})` (`LocallyOrientableOver`,
  Definition 4.1.2, Convention 4.0.1). -/
def TransportActionLaws : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (d : ℤ) (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R] (I : Finset ι)
    (y : A.Regular I),
    (∀ g : Gamma A.lab I, Function.Bijective (homTransport A R I y g)) ∧
    (∀ (g : Gamma A.lab I) (h : A.charts.act I g y.val = y.val),
      y.val ∈ ImplicitAtlas.Full.GA.extraZero A.charts ∅ I → LocallyOrientableOver A R →
      ∀ f : ObsLine A.lab I R →ₗ[R] chartLine A I y R,
        (eqToHom (chartLine_congr A I (regularAct_fixed A I y g h))).hom ∘ₗ
          homTransport A R I y g f = f)

theorem transportActionLaws : TransportActionLaws := by
  intro ι _ X _ _ _ d A R _ I y
  exact ⟨fun g => homTransport_bijective A R I y g,
    fun g h hy hO f => homTransport_fixed A R I y g h hy hO f⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence

end
