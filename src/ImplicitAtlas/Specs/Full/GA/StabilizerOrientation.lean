import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GA.Restriction
import ImplicitAtlas.Specs.Full.HA.RelativeDuality
import ImplicitAtlas.Specs.Full.HA.GradedCoefficients

/-! # Orientation lines and the action of the stabilizers (card GA06)

Pardon, arXiv:1309.2370v6, §4.1.1–2 (p. 34) and A.6.2 (p. 126).

* `ObsLine L I R` is the local top homology at the origin of the obstruction space,
  `o_E = H_{dim E_I}(E_I, E_I ∖ 0; R)`, built from the relative singular chains of HA06.
* `chartLine A I x R` is the orientation line `o_reg` of the regular locus of the chart `X_I`
  at the regular point `x`: at an interior point it is the local homology `H_n(X^reg, X^reg ∖ x)`;
  at a point of the boundary `∂X_I` it is the local homology of the boundary manifold
  `H_{n-1}(∂X^reg, ∂X^reg ∖ x)` (the identification with the stalk of `j_* o_{X^reg ∖ ∂}` is
  the "outward normal first" isomorphism, recorded as a statement to be proved).
* The actions of a group element `g ∈ Γ I` on both lines are the maps induced by the actual
  maps of spaces (the linear map `ρ(g)` of `E_I` and the homeomorphism `act g` of the chart);
  they are never independent data.
* `LocallyOrientable A` says that at every regular zero `x` of the section, every stabilizer
  element `g` acts trivially on `o_reg ⊗ o_E^∨ = Hom(o_E, o_reg)`, i.e. every homomorphism
  `o_E → o_reg` intertwines the two actions.

Everything is first checked over `ℤ`; the relation to the version over a ring `R` satisfying
Convention 4.0.1 is a separate statement to be proved (`LocallyOrientableOver`,
`ScalarExtensionStatement`). Nothing of the geometric signs is assumed. -/

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.GA

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

/-! ### The orientation line of the obstruction space -/

section Obs
variable {ι : Type} (L : Labels.{0, 0} ι) (I : Finset ι)

/-- `o_E = H_{dim E_I}(E_I, E_I ∖ {0}; R)`: the local top homology of `E_I` at the origin. -/
def ObsLine (L : Labels.{0, 0} ι) (I : Finset ι) (R : Type) [CommRing R] : ModuleCat.{0} R :=
  (HA.singularPair R ({0}ᶜ : Set (E L I))).homology (dimE L I)

/-- The map `ρ(g) : E_I → E_I` as a continuous map. -/
def rhoMap (g : Gamma L I) : C(E L I, E L I) := ⟨rhoI L I g, (rhoI L I g).continuous⟩

theorem rhoMap_apply (g : Gamma L I) (e : E L I) : rhoMap L I g e = rhoI L I g e := rfl

theorem rhoMap_one : rhoMap L I 1 = ContinuousMap.id _ := by
  ext e a
  simp [rhoMap, map_one]

theorem rhoMap_mul (g h : Gamma L I) : rhoMap L I (g * h) = (rhoMap L I g).comp (rhoMap L I h) := by
  ext e a
  simp [rhoMap, map_mul]

theorem rhoMap_injective (g : Gamma L I) : Function.Injective (rhoMap L I g) := by
  intro e e' h
  have h' := congrArg (rhoMap L I g⁻¹) h
  have h1 : ∀ e : E L I, rhoMap L I g⁻¹ (rhoMap L I g e) = e := fun e => by
    have := congrArg (fun f : C(E L I, E L I) => f e) (rhoMap_mul L I g⁻¹ g)
    simpa [rhoMap_one] using this.symm
  rwa [h1, h1] at h'

theorem rhoMap_mapsTo (g : Gamma L I) : Set.MapsTo (rhoMap L I g) ({0}ᶜ) ({0}ᶜ) := by
  intro e he h0
  apply he
  apply rhoMap_injective L I g
  have : rhoMap L I g 0 = 0 := map_zero (rhoI L I g)
  rw [h0, this]

/-- The action of `g ∈ Γ I` on `o_E`, induced by the linear map `ρ(g)` of the pair
`(E_I, E_I ∖ 0)`. -/
def obsLineAction {R : Type} [CommRing R] (L : Labels.{0, 0} ι) (I : Finset ι) (g : Gamma L I) :
    ObsLine L I R ⟶ ObsLine L I R :=
  HomologicalComplex.homologyMap
    (HA.pairMap R ({0}ᶜ : Set (E L I)) ({0}ᶜ : Set (E L I)) (rhoMap L I g)
      (rhoMap_mapsTo L I g)) (dimE L I)

/-- The identity acts as the identity. -/
theorem obsLineAction_one {R : Type} [CommRing R] :
    (obsLineAction L I 1 : ObsLine L I R ⟶ ObsLine L I R) = 𝟙 _ := by
  unfold obsLineAction
  have : HA.pairMap R ({0}ᶜ : Set (E L I)) ({0}ᶜ : Set (E L I)) (rhoMap L I 1)
      (rhoMap_mapsTo L I 1) = 𝟙 _ := by
    have e := HA.pairMap_id R ({0}ᶜ : Set (E L I)) (fun x hx => hx)
    rw [← e]
    congr 1
    exact rhoMap_one L I
  rw [this]
  exact HomologicalComplex.homologyMap_id _ _

/-- The action is multiplicative (in the order of composition of the maps of spaces: the
map of `g * h` is the composite `ρ(g) ∘ ρ(h)`, first `h`). -/
theorem obsLineAction_mul {R : Type} [CommRing R] (g h : Gamma L I) :
    (obsLineAction L I (g * h) : ObsLine L I R ⟶ ObsLine L I R) =
      obsLineAction L I h ≫ obsLineAction L I g := by
  unfold obsLineAction
  rw [← HomologicalComplex.homologyMap_comp, HA.pairMap_comp]
  congr 1
  congr 1
  exact rhoMap_mul L I g h

end Obs

/-! ### The orientation line of the regular locus of a chart -/

section Chart
variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} (A : Atlas X ι d)

/-- The dimension `d + dim E_I` of the regular locus of the chart `X_I` (`Atlas.Model I`). -/
def regDim (I : Finset ι) : ℕ := (d + (dimE A.lab I : ℤ)).toNat

/-- The regular points of the chart `X_I` lying in the boundary `∂X_I`. -/
abbrev BoundaryRegular (I : Finset ι) := {y : A.Regular I // y.val ∈ A.charts.bd I}

/-- `o_reg` at an *interior* point: the local homology `H_n(X^reg, X^reg ∖ x; R)`. -/
def interiorLine (I : Finset ι) (x : A.Regular I) (R : Type) [CommRing R] : ModuleCat.{0} R :=
  (HA.singularPair R ({x}ᶜ : Set (A.Regular I))).homology (regDim A I)

/-- `o_reg` at a point `x` of the boundary `∂X_I`, identified (outward normal first) with the
local homology of the boundary manifold `H_{n-1}(∂X^reg, ∂X^reg ∖ x; R)`. -/
def boundaryLine (I : Finset ι) (x : A.Regular I) (hx : x.val ∈ A.charts.bd I) (R : Type)
    [CommRing R] : ModuleCat.{0} R :=
  (HA.singularPair R ({⟨x, hx⟩}ᶜ : Set (BoundaryRegular A I))).homology (regDim A I - 1)

open Classical in
/-- The orientation line `o_reg` of the regular locus at the regular point `x`: the local homology
of the regular locus in the interior, of its boundary on `∂X_I`. -/
def chartLine (I : Finset ι) (x : A.Regular I) (R : Type) [CommRing R] : ModuleCat.{0} R :=
  if hx : x.val ∈ A.charts.bd I then boundaryLine A I x hx R else interiorLine A I x R

theorem chartLine_of_bd (I : Finset ι) (x : A.Regular I) (hx : x.val ∈ A.charts.bd I)
    (R : Type) [CommRing R] : chartLine A I x R = boundaryLine A I x hx R := dif_pos hx

theorem chartLine_of_not_bd (I : Finset ι) (x : A.Regular I) (hx : x.val ∉ A.charts.bd I)
    (R : Type) [CommRing R] : chartLine A I x R = interiorLine A I x R := dif_neg hx

/-- The action of `g ∈ Γ I` on the regular locus of the chart as a continuous map. -/
def regCont (I : Finset ι) (g : Gamma A.lab I) : C(A.Regular I, A.Regular I) :=
  ⟨A.regularAct I g, ((A.charts.act_continuous I g).comp continuous_subtype_val).subtype_mk _⟩

theorem regCont_one (I : Finset ι) : regCont A I 1 = ContinuousMap.id _ := by
  ext y
  exact A.charts.act_one I y.val

theorem regCont_mul (I : Finset ι) (g h : Gamma A.lab I) :
    regCont A I (g * h) = (regCont A I g).comp (regCont A I h) := by
  ext y
  exact A.charts.act_mul I g h y.val

theorem regCont_injective (I : Finset ι) (g : Gamma A.lab I) :
    Function.Injective (regCont A I g) := by
  intro y z h
  have h1 : ∀ y : A.Regular I, regCont A I g⁻¹ (regCont A I g y) = y := fun y => by
    have := congrArg (fun f : C(A.Regular I, A.Regular I) => f y) (regCont_mul A I g⁻¹ g)
    simpa [regCont_one A] using this.symm
  have h' := congrArg (regCont A I g⁻¹) h
  rwa [h1, h1] at h'

/-- The action of `g` on the boundary points. -/
def bdCont (I : Finset ι) (g : Gamma A.lab I) : C(BoundaryRegular A I, BoundaryRegular A I) :=
  ⟨fun y => ⟨regCont A I g y.1, A.charts.bd_act I g y.1.val y.2⟩,
    ((regCont A I g).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem bdCont_one (I : Finset ι) : bdCont A I 1 = ContinuousMap.id _ := by
  ext y
  exact A.charts.act_one I y.1.val

theorem bdCont_mul (I : Finset ι) (g h : Gamma A.lab I) :
    bdCont A I (g * h) = (bdCont A I g).comp (bdCont A I h) := by
  ext y
  exact A.charts.act_mul I g h y.1.val

theorem bdCont_injective (I : Finset ι) (g : Gamma A.lab I) :
    Function.Injective (bdCont A I g) := by
  intro y z h
  exact Subtype.ext (regCont_injective A I g (congrArg (fun w : BoundaryRegular A I => w.1) h))

variable (I : Finset ι) (x : A.Regular I)

theorem regCont_mapsTo (g : Gamma A.lab I) (h : A.charts.act I g x.val = x.val) :
    Set.MapsTo (regCont A I g) ({x}ᶜ : Set (A.Regular I)) ({x}ᶜ : Set (A.Regular I)) := by
  intro y hy hyx
  apply hy
  apply regCont_injective A I g
  rw [Set.mem_singleton_iff.mp hyx]
  exact Subtype.ext h.symm

theorem bdCont_mapsTo (hx : x.val ∈ A.charts.bd I) (g : Gamma A.lab I)
    (h : A.charts.act I g x.val = x.val) :
    Set.MapsTo (bdCont A I g) ({⟨x, hx⟩}ᶜ : Set (BoundaryRegular A I))
      ({⟨x, hx⟩}ᶜ : Set (BoundaryRegular A I)) := by
  intro y hy hyx
  apply hy
  apply bdCont_injective A I g
  rw [Set.mem_singleton_iff.mp hyx]
  exact Subtype.ext (Subtype.ext h.symm)

/-- The action of a stabilizer element on the local homology at an interior point, induced by the
homeomorphism `act g` of the chart. -/
def interiorLineAction {R : Type} [CommRing R] (g : Gamma A.lab I)
    (h : A.charts.act I g x.val = x.val) : interiorLine A I x R ⟶ interiorLine A I x R :=
  HomologicalComplex.homologyMap
    (HA.pairMap R ({x}ᶜ : Set (A.Regular I)) ({x}ᶜ : Set (A.Regular I)) (regCont A I g)
      (regCont_mapsTo A I x g h)) (regDim A I)

/-- The action of a stabilizer element on the local homology of the boundary at a boundary point. -/
def boundaryLineAction {R : Type} [CommRing R] (hx : x.val ∈ A.charts.bd I) (g : Gamma A.lab I)
    (h : A.charts.act I g x.val = x.val) : boundaryLine A I x hx R ⟶ boundaryLine A I x hx R :=
  HomologicalComplex.homologyMap
    (HA.pairMap R ({⟨x, hx⟩}ᶜ : Set (BoundaryRegular A I))
      ({⟨x, hx⟩}ᶜ : Set (BoundaryRegular A I)) (bdCont A I g) (bdCont_mapsTo A I x hx g h))
    (regDim A I - 1)

open Classical in
/-- The action of a stabilizer element `g` of the regular point `x` on `o_reg`: the map induced on
the local homology by the homeomorphism `act g` of the chart (of the boundary at a boundary
point). -/
def chartLineAction {R : Type} [CommRing R] (g : Gamma A.lab I)
    (h : A.charts.act I g x.val = x.val) : chartLine A I x R ⟶ chartLine A I x R :=
  if hx : x.val ∈ A.charts.bd I then
    eqToHom (chartLine_of_bd A I x hx R) ≫ boundaryLineAction A I x hx g h ≫
      eqToHom (chartLine_of_bd A I x hx R).symm
  else
    eqToHom (chartLine_of_not_bd A I x hx R) ≫ interiorLineAction A I x g h ≫
      eqToHom (chartLine_of_not_bd A I x hx R).symm

end Chart

/-! ### Group action interface: identity and composition on the lines of the chart -/

section ActionLaws
variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} (A : Atlas X ι d) (I : Finset ι) (x : A.Regular I) {R : Type} [CommRing R]

theorem interiorLineAction_one (h : A.charts.act I 1 x.val = x.val) :
    (interiorLineAction A I x 1 h : interiorLine A I x R ⟶ _) = 𝟙 _ := by
  unfold interiorLineAction
  have e : HA.pairMap R ({x}ᶜ : Set (A.Regular I)) ({x}ᶜ : Set (A.Regular I)) (regCont A I 1)
      (regCont_mapsTo A I x 1 h) = 𝟙 _ := by
    have e0 := HA.pairMap_id R ({x}ᶜ : Set (A.Regular I)) (fun y hy => hy)
    rw [← e0]
    congr 1
    exact regCont_one A I
  rw [e]
  exact HomologicalComplex.homologyMap_id _ _

theorem interiorLineAction_mul (g g' : Gamma A.lab I) (hg : A.charts.act I g x.val = x.val)
    (hg' : A.charts.act I g' x.val = x.val) (hm : A.charts.act I (g * g') x.val = x.val) :
    (interiorLineAction A I x (g * g') hm : interiorLine A I x R ⟶ _) =
      interiorLineAction A I x g' hg' ≫ interiorLineAction A I x g hg := by
  unfold interiorLineAction
  rw [← HomologicalComplex.homologyMap_comp, HA.pairMap_comp]
  congr 1
  congr 1
  exact regCont_mul A I g g'

theorem boundaryLineAction_one (hx : x.val ∈ A.charts.bd I) (h : A.charts.act I 1 x.val = x.val) :
    (boundaryLineAction A I x hx 1 h : boundaryLine A I x hx R ⟶ _) = 𝟙 _ := by
  unfold boundaryLineAction
  have e : HA.pairMap R ({⟨x, hx⟩}ᶜ : Set (BoundaryRegular A I))
      ({⟨x, hx⟩}ᶜ : Set (BoundaryRegular A I)) (bdCont A I 1) (bdCont_mapsTo A I x hx 1 h) =
      𝟙 _ := by
    have e0 := HA.pairMap_id R ({⟨x, hx⟩}ᶜ : Set (BoundaryRegular A I)) (fun y hy => hy)
    rw [← e0]
    congr 1
    exact bdCont_one A I
  rw [e]
  exact HomologicalComplex.homologyMap_id _ _

theorem boundaryLineAction_mul (hx : x.val ∈ A.charts.bd I) (g g' : Gamma A.lab I)
    (hg : A.charts.act I g x.val = x.val) (hg' : A.charts.act I g' x.val = x.val)
    (hm : A.charts.act I (g * g') x.val = x.val) :
    (boundaryLineAction A I x hx (g * g') hm : boundaryLine A I x hx R ⟶ _) =
      boundaryLineAction A I x hx g' hg' ≫ boundaryLineAction A I x hx g hg := by
  unfold boundaryLineAction
  rw [← HomologicalComplex.homologyMap_comp, HA.pairMap_comp]
  congr 1
  congr 1
  exact bdCont_mul A I g g'

theorem chartLineAction_one (h : A.charts.act I 1 x.val = x.val) :
    (chartLineAction A I x 1 h : chartLine A I x R ⟶ _) = 𝟙 _ := by
  unfold chartLineAction
  by_cases hx : x.val ∈ A.charts.bd I
  · simp only [dif_pos hx, boundaryLineAction_one, Category.id_comp, eqToHom_trans, eqToHom_refl]
  · simp only [dif_neg hx, interiorLineAction_one, Category.id_comp, eqToHom_trans, eqToHom_refl]

theorem chartLineAction_mul (g g' : Gamma A.lab I) (hg : A.charts.act I g x.val = x.val)
    (hg' : A.charts.act I g' x.val = x.val) (hm : A.charts.act I (g * g') x.val = x.val) :
    (chartLineAction A I x (g * g') hm : chartLine A I x R ⟶ _) =
      chartLineAction A I x g' hg' ≫ chartLineAction A I x g hg := by
  unfold chartLineAction
  by_cases hx : x.val ∈ A.charts.bd I
  · simp only [dif_pos hx, boundaryLineAction_mul A I x hx g g' hg hg' hm, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  · simp only [dif_neg hx, interiorLineAction_mul A I x g g' hg hg' hm, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end ActionLaws

/-! ### Local orientability -/

section Orientability
variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ}

/-- **Local orientability over `ℤ`** (Pardon §4.1.1–2, pp. 34 and 126): at every regular point
`x` of the zero set of the section `s_I`, every element `g` of the stabilizer of `x` acts
trivially on `o_reg ⊗ o_E^∨ = Hom(o_E, o_reg)`, i.e. every homomorphism `f : o_E → o_reg` of the
two lines intertwines the action of `g` on `o_E` (induced by `ρ(g)`) and on `o_reg` (induced by
the homeomorphism `act g` of the chart).  The two actions are induced by the actual group
element; they are not independent data. -/
def LocallyOrientable (A : Atlas X ι d) : Prop :=
  ∀ (I : Finset ι) (x : ↥(A.charts.reg I)), x.val ∈ extraZero A.charts ∅ I →
    ∀ (g : Gamma A.lab I) (h : A.charts.act I g x.val = x.val)
      (f : ObsLine A.lab I ℤ ⟶ chartLine A I x ℤ),
      obsLineAction A.lab I g ≫ f = f ≫ chartLineAction A I x g h

/-- The same condition over a coefficient ring `R`. -/
def LocallyOrientableOver (A : Atlas X ι d) (R : Type) [CommRing R] : Prop :=
  ∀ (I : Finset ι) (x : ↥(A.charts.reg I)), x.val ∈ extraZero A.charts ∅ I →
    ∀ (g : Gamma A.lab I) (h : A.charts.act I g x.val = x.val)
      (f : ObsLine A.lab I R ⟶ chartLine A I x R),
      obsLineAction A.lab I g ≫ f = f ≫ chartLineAction A I x g h

/-- The action of a stabilizer element on a homomorphism `f : o_E → o_reg`, the action on
`Hom(o_E, o_reg) = o_reg ⊗ o_E^∨` (with the order of arguments `Hom ⊗ A → B` of HA01 and no
Koszul sign: the identification of `Hom` with the tensor product with the dual introduces the
sign `exchangeSign` of `A.0.3` only for odd lines, and is not used in this definition). -/
def homLineAction (A : Atlas X ι d) (I : Finset ι) (x : A.Regular I) (g : Gamma A.lab I)
    (h : A.charts.act I g x.val = x.val) {R : Type} [CommRing R]
    (f : ObsLine A.lab I R ⟶ chartLine A I x R) : ObsLine A.lab I R ⟶ chartLine A I x R :=
  obsLineAction A.lab I g⁻¹ ≫ f ≫ chartLineAction A I x g h

/-- The orientability condition is the triviality of the action on `Hom(o_E, o_reg)`. -/
theorem locallyOrientable_iff_homAction (A : Atlas X ι d) :
    LocallyOrientable A ↔
      ∀ (I : Finset ι) (x : ↥(A.charts.reg I)), x.val ∈ extraZero A.charts ∅ I →
        ∀ (g : Gamma A.lab I) (h : A.charts.act I g x.val = x.val)
          (f : ObsLine A.lab I ℤ ⟶ chartLine A I x ℤ), homLineAction A I x g h f = f := by
  have hinv : ∀ (I : Finset ι) (g : Gamma A.lab I), (obsLineAction A.lab I g⁻¹ ≫
      obsLineAction A.lab I g : ObsLine A.lab I ℤ ⟶ ObsLine A.lab I ℤ) = 𝟙 _ := fun I g => by
    rw [← obsLineAction_mul]
    simp [obsLineAction_one]
  have hinv' : ∀ (I : Finset ι) (g : Gamma A.lab I), (obsLineAction A.lab I g ≫
      obsLineAction A.lab I g⁻¹ : ObsLine A.lab I ℤ ⟶ ObsLine A.lab I ℤ) = 𝟙 _ := fun I g => by
    rw [← obsLineAction_mul]
    simp [obsLineAction_one]
  constructor
  · intro H I x hx g h f
    have e := congrArg (fun k => obsLineAction A.lab I g⁻¹ ≫ k) (H I x hx g h f)
    simp only [← Category.assoc, hinv, Category.id_comp] at e
    unfold homLineAction
    rw [← Category.assoc]
    exact e.symm
  · intro H I x hx g h f
    have e := congrArg (fun k => obsLineAction A.lab I g ≫ k) (H I x hx g h f)
    simp only [homLineAction, ← Category.assoc, hinv', Category.id_comp] at e
    exact e.symm

end Orientability

/-! ### Signs and parities (A.0.3) -/

section SignParity
variable {ι : Type} (L : Labels.{0, 0} ι) (I : Finset ι)

/-- The geometric sign `sign det ρ(g) ∈ {-1, 0, 1}` of the linear action of `g ∈ Γ I` on `E_I`
(it is `±1` since `ρ(g)` is invertible). -/
def obsSign (g : Gamma L I) : ℤ :=
  ((SignType.sign (LinearMap.det ((rhoI L I g : E L I →L[ℝ] E L I) : E L I →ₗ[ℝ] E L I)) :
    SignType) : ℤ)

/-- Statement (to be proved): the action of `g` on `o_E` over `ℤ` is multiplication by the
geometric sign `sign det ρ(g)`. -/
def ObsLineActionIsSign : Prop :=
  ∀ g : Gamma L I, (obsLineAction L I g : ObsLine L I ℤ ⟶ ObsLine L I ℤ) =
    obsSign L I g • 𝟙 (ObsLine L I ℤ)

/-- The `ℤ/2`-parity of the line `o_E`, of degree `dim E_I`.  This is the parity of the degree,
not an independent grading (Pardon A.0.3). -/
def obsParity : ZMod 2 := HA.parityOf (dimE L I : ℤ)

end SignParity

section ChartParity
variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} (A : Atlas X ι d) (I : Finset ι)

/-- The `ℤ/2`-parity of the line `o_reg` of the chart `X_I`, of degree `d + dim E_I`. -/
def regParity : ZMod 2 := HA.parityOf (d + (dimE A.lab I : ℤ))

theorem regParity_eq : regParity A I = HA.parityOf d + obsParity A.lab I := by
  simp [regParity, obsParity, HA.parityOf]

/-- The parity of `Hom(o_E, o_reg) = o_reg ⊗ o_E^∨` is the parity `d` of the index: the two
parities of `o_E` and `o_E^∨` coincide, so no Koszul sign appears in the action of `g` on this
line beyond the signs of the two actions themselves. -/
theorem homParity_eq : regParity A I + obsParity A.lab I = HA.parityOf d := by
  rw [regParity_eq, add_assoc, CharTwo.add_self_eq_zero, add_zero]

end ChartParity

/-! ### Identification of the chart line with a stalk of `j_* o_{X^reg ∖ ∂}` -/

section StalkIdentification
variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} (A : Atlas X ι d) (I : Finset ι) (x : A.Regular I) (R : Type) [CommRing R]

/-- The regular locus of the chart with the boundary removed, `X_I^reg ∖ ∂X_I`. -/
abbrev InteriorRegular := {y : A.Regular I // y.val ∉ A.charts.bd I}

/-- The open inclusion `j : X^reg ∖ ∂X → X^reg`. -/
def interiorIncl : C(InteriorRegular A I, A.Regular I) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The stalk at `x` of `o_{X^reg} = j_* o_{X^reg ∖ ∂X}` (Definition A.6.2). -/
def orientationStalk : ModuleCat.{0} R :=
  HA.openStalk (HA.directOpen (interiorIncl A I)
    (HA.orientationOpen R (regDim A I) (InteriorRegular A I))) x

/-- Statement (to be proved): at an interior point, the stalk of `j_* o_{X^reg ∖ ∂X}` is the
local homology `H_n(X^reg, X^reg ∖ x)`. -/
def InteriorStalkIdentification : Prop :=
  x.val ∉ A.charts.bd I → Nonempty (orientationStalk A I x R ≅ interiorLine A I x R)

/-- Statement (to be proved): at a point of the boundary, the stalk of `j_* o_{X^reg ∖ ∂X}` is
identified (outward normal first) with the local homology of the boundary manifold
`H_{n-1}(∂X^reg, ∂X^reg ∖ x)`. -/
def BoundaryStalkIdentification : Prop :=
  ∀ hx : x.val ∈ A.charts.bd I, Nonempty (orientationStalk A I x R ≅ boundaryLine A I x hx R)

end StalkIdentification

/-! ### Relation of the geometric condition over `ℤ` with the `R`-version -/

section ScalarExtension
variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ}

/-- Statement (to be proved): the geometric local orientability over `ℤ` implies the one over a
coefficient ring `R` satisfying Convention 4.0.1 (the lines are free of rank one over `ℤ` and the
actions are compatible with extension of scalars). -/
def ScalarExtensionStatement (A : Atlas X ι d) (R : Type) [CommRing R] : Prop :=
  UnitsAt A.lab R → LocallyOrientable A → LocallyOrientableOver A R

/-- For `R = ℤ` the two notions coincide by definition. -/
theorem locallyOrientableOver_int_iff (A : Atlas X ι d) :
    LocallyOrientableOver A ℤ ↔ LocallyOrientable A := Iff.rfl

end ScalarExtension

end ImplicitAtlas.Full.GA
end
