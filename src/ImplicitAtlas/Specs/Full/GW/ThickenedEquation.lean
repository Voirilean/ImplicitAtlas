import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GW.StableMaps
import ImplicitAtlas.Specs.Full.GW.ThickeningDatum
import ImplicitAtlas.Impl.Full.GW.ThickenedEquation.Residual
import ImplicitAtlas.Impl.Full.GW.ThickenedEquation.Pullback

/-!
# The thickened equation, covering group and forgetful maps (card GW05)

Pardon, *Implicit atlases and virtual fundamental cycles*, arXiv:1309.2370v6, p. 96–97:

* **Definition 9.2.3** (`I`-thickened maps): a quadruple `(C, u, {φ_α}, {e_α})` with `C` a marked
  nodal curve, `u : C → X` smooth, `φ_α` an identification of `C` (with the points `u⁻¹(D_α)`
  added) with a fibre of `C_α → M_α`, `e_α ∈ E_α`, satisfying `∂̄ u + ∑ (φ_α, u)^*λ_α(e_α) = 0`
  (9.2.1); isomorphisms preserve `u`, `φ_α`, `e_α`; stability.
* **Definition 9.2.4** (`M^β_{g,n}(X)_I`): the set of isomorphism classes of stable `I`-thickened
  maps, with the Gromov×parameter topology; the action of `Γ_I` on `φ_α`, `e_α` simultaneously;
  `s_α` picks `e_α`; the footprint `U_{IJ}`, the forgetful map `ψ_{IJ}` and the bijection
  `(s_{J∖I}|M_J)⁻¹(0)/Γ_{J∖I} → U_{IJ}`.

## Mapping to Lean

* `residual` (Impl) – the residual `b + ∑ Lᵢ eᵢ` of the equation (9.2.1).
* `ThickeningDatum.pulled` (Impl) – the pulled-back linear term `(φ_α, u)^*λ_α(e)`.
* `ThickenedMap`, `ThickenedMap.Iso`, `ThickenedMap.IsStable`, `ThickenedMapSpace` –
  Def. 9.2.3 and the set of Def. 9.2.4; `ThickenedMap.act` and the `MulAction` – the
  `Γ_I`-action; `sParam`, `sAll` – the maps `s_α`, `s_I`.
* `emptyEquiv` – "`I = ∅` recovers the original moduli space" (proved).
* `ThickenedMap.isStable_of_nonempty` – for `I ≠ ∅` stability is automatic (proved).
* `zeroLocus`, `gammaDiff`, `footprint`, `forget` (with `forget_mk`, `sParam_forget`,
  `forget_smul`) – `(s_{K∖I}|M_K)⁻¹(0)`, `Γ_{K∖I}`, `U_{IK}` and `ψ_{IK}`.
* `thickenedTopology`, `IsGromovParamTopology` – the topology (footnote 34).

## Proved here

Termwise equivariance of the equation (`pulledForm_smul`, hence `ThickenedMap.act`), the group
action, `emptyEquiv`, stability of nonempty thickened maps, injectivity of `φ_α`, equivariance
and well-definedness of the forgetful map, `Γ`-invariance of the zero locus, consistency with
GW04 (`pulledForm_eq_onBranch`).

## Stated, not proved (`def … : Prop`, nothing is assumed)

`ForgetStableStatement` / `ForgetStable` (forgetful maps preserve stability), `FootprintOpen`,
`ForgetBijection`, `ForgetQuotient` (the quotient is homeomorphic to the footprint),
`ForgetTransitive` (`ψ_{IK} = ψ_{IL} ∘ ψ_{LK}`), `ImageDetermines`.
The first four are the "elliptic regularity / checked directly" assertions after Def. 9.2.4.
-/

noncomputable section
open scoped Manifold ContDiff
namespace ImplicitAtlas.Full.GW
open DM

section Thickened
variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W}

/-- Stability of an `I`-thickened map: only finitely many descended automorphisms of the curve
fix the marks, `u` and every `φ_α`. -/
def thickenedStable {ι : Type} (α : ι → ThickeningDatum g n atlas J) (A : MarkedCurve g n)
    (u : A.curve.C → X) (φ : ∀ i, A.curve.C → (α i).C) : Prop :=
  {τ : Equiv.Perm A.curve.C | τ ∈ A.curve.analyticAut ∧ (∀ k, τ (A.mark k) = A.mark k) ∧
    (∀ z, u (τ z) = u z) ∧ ∀ i z, φ i (τ z) = φ i z}.Finite

variable (J) in
/-- An `I`-thickened stable map (Pardon, Def. 9.2.3), before dividing by isomorphism.  The data is
`(C, u, {φ_α}, {e_α})`: a marked nodal curve, a smooth map `u`, for each `α ∈ I` a fibre
identification `φ_α` (so that `u` meets `D_α` transversally in exactly `r_α` points and the
curve with these points added is a fibre of `C_α → M_α`), parameters `e_α ∈ E_α`, such that
`∂̄ u + ∑_α (φ_α, u)^*λ_α(e_α) = 0` (equation (9.2.1)) and `u` represents `β`.  Stability is
imposed separately (`ThickenedMap.IsStable`). -/
structure ThickenedMap (β : H₂ X) {ι : Type} [Fintype ι] (α : ι → ThickeningDatum g n atlas J) where
  /-- The marked nodal curve `C`. -/
  domain : MarkedCurve g n
  /-- The map `u : C → X`. -/
  u : domain.curve.C → X
  /-- `u` is smooth. -/
  smooth : domain.curve.IsSmooth 𝓘(ℝ, V) u
  /-- `u` is transverse to `D_α` and meets it in exactly `r_α` points. -/
  incident : ∀ i, (α i).incident domain u
  /-- The maps `φ_α : C → C_α`. -/
  φ : ∀ i, domain.curve.C → (α i).C
  /-- Each `φ_α` identifies `C` (with the added points) with a fibre of `C_α → M_α`. -/
  identifies : ∀ i, (α i).IsFibreIdentification domain u (incident i) (φ i)
  /-- The parameters `e_α ∈ E_α`. -/
  param : ∀ i, (α i).E
  /-- The thickened Cauchy–Riemann equation (9.2.1). -/
  equation : residual (normalizedDbar J domain.curve.surface domain.curve.ν u)
    (fun i => (α i).pulled domain u (φ i)) param = 0
  /-- `u` represents the class `β`. -/
  represents : PushesCurveClass domain.curve.surface domain.curve.ν u β

namespace ThickenedMap
variable {β : H₂ X} {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- Stability of an `I`-thickened map (`thickenedStable`). -/
def IsStable (a : ThickenedMap J β α) : Prop := thickenedStable α a.domain a.u a.φ

/-- An isomorphism of `I`-thickened maps (Def. 9.2.3): an isomorphism of the marked domain
curves intertwining `u` and every `φ_α` and preserving every `e_α`. -/
structure Iso (a b : ThickenedMap J β α) where
  /-- The isomorphism of marked domain curves. -/
  hom : MarkedCurve.Iso a.domain b.domain
  u_eq : ∀ x, a.u x = b.u (hom.hom x)
  φ_eq : ∀ i x, a.φ i x = b.φ i (hom.hom x)
  param_eq : ∀ i, a.param i = b.param i

/-- The identity isomorphism. -/
def Iso.refl (a : ThickenedMap J β α) : Iso a a where
  hom := MarkedCurve.Iso.refl _
  u_eq _ := rfl
  φ_eq _ _ := rfl
  param_eq _ := rfl

/-- The inverse isomorphism. -/
def Iso.symm {a b : ThickenedMap J β α} (e : Iso a b) : Iso b a where
  hom := e.hom.symm
  u_eq y := by
    show b.u y = a.u (e.hom.hom.symm y)
    rw [e.u_eq (e.hom.hom.symm y)]
    exact congrArg b.u (Equiv.apply_symm_apply e.hom.hom y).symm
  φ_eq i y := by
    show b.φ i y = a.φ i (e.hom.hom.symm y)
    rw [e.φ_eq i (e.hom.hom.symm y)]
    exact congrArg (b.φ i) (Equiv.apply_symm_apply e.hom.hom y).symm
  param_eq i := (e.param_eq i).symm

/-- Composition of isomorphisms. -/
def Iso.trans {a b c : ThickenedMap J β α} (e : Iso a b) (f : Iso b c) : Iso a c where
  hom := e.hom.trans f.hom
  u_eq x := (e.u_eq x).trans (f.u_eq _)
  φ_eq i x := (e.φ_eq i x).trans (f.φ_eq i _)
  param_eq i := (e.param_eq i).trans (f.param_eq i)


/-- The group `Γ_I = ∏_{α ∈ I} Γ_α`. -/
abbrev Gamma (α : ι → ThickeningDatum g n atlas J) := ∀ i, (α i).Γ

/-- The action `{g_α}·(u, {φ_α}, {e_α}) = (u, {g_α · φ_α}, {g_α · e_α})`. -/
def act (γ : Gamma α) (a : ThickenedMap J β α) : ThickenedMap J β α where
  domain := a.domain
  u := a.u
  smooth := a.smooth
  incident := a.incident
  φ i x := γ i • a.φ i x
  identifies i := (a.identifies i).smul (γ i)
  param i := (α i).obstruction.act (γ i) (a.param i)
  equation :=
    (residual_congr _ _ _ _ _ (fun i =>
      ThickeningDatum.pulledForm_smul (a.identifies i) (γ i) (a.param i))).trans a.equation
  represents := a.represents

/-- The `Γ_I`-action preserves stability (`γ_α · -` is injective on `C_α`). -/
theorem isStable_act_iff (γ : Gamma α) (a : ThickenedMap J β α) :
    (a.act γ).IsStable ↔ a.IsStable := by
  have hs : {τ : Equiv.Perm a.domain.curve.C | τ ∈ a.domain.curve.analyticAut ∧
        (∀ k, τ (a.domain.mark k) = a.domain.mark k) ∧ (∀ z, a.u (τ z) = a.u z) ∧
        ∀ i z, γ i • a.φ i (τ z) = γ i • a.φ i z} =
      {τ : Equiv.Perm a.domain.curve.C | τ ∈ a.domain.curve.analyticAut ∧
        (∀ k, τ (a.domain.mark k) = a.domain.mark k) ∧ (∀ z, a.u (τ z) = a.u z) ∧
        ∀ i z, a.φ i (τ z) = a.φ i z} := by
    ext τ
    simp only [Set.mem_setOf_eq]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨h1, h2, h3, fun i z => ?_⟩
    · exact MulAction.injective (γ i) (h4 i z)
    · rw [h4 i z]
  unfold IsStable thickenedStable
  exact Iff.of_eq (congrArg Set.Finite hs)

/-- The action of `Γ_I` is compatible with isomorphisms. -/
def Iso.act {a b : ThickenedMap J β α} (γ : Gamma α) (e : Iso a b) : Iso (a.act γ) (b.act γ) where
  hom := e.hom
  u_eq := e.u_eq
  φ_eq i x := congrArg (fun y => γ i • y) (e.φ_eq i x)
  param_eq i := congrArg (fun y => (α i).obstruction.act (γ i) y) (e.param_eq i)

end ThickenedMap

section Classes
variable {β : H₂ X} {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- Stable `I`-thickened maps (Def. 9.2.3), before dividing by isomorphisms. -/
abbrev StableThickened (J : TameJ W) (β : H₂ X) (α : ι → ThickeningDatum g n atlas J) :=
  {a : ThickenedMap J β α // a.IsStable}

/-- Isomorphism of stable `I`-thickened maps as a setoid. -/
def thickenedSetoid (J : TameJ W) (β : H₂ X) (α : ι → ThickeningDatum g n atlas J) :
    Setoid (StableThickened J β α) where
  r a b := Nonempty (ThickenedMap.Iso a.1 b.1)
  iseqv := ⟨fun a => ⟨ThickenedMap.Iso.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- `M^β_{g,n}(X)_I` (Def. 9.2.4), as a set. -/
abbrev ThickenedMapSpace (J : TameJ W) (β : H₂ X) (α : ι → ThickeningDatum g n atlas J) :=
  Quotient (thickenedSetoid J β α)

/-- The isomorphism class of a stable `I`-thickened map. -/
def StableThickened.classOf (a : StableThickened J β α) : ThickenedMapSpace J β α :=
  Quotient.mk (thickenedSetoid J β α) a

/-- The action of `Γ_I` on stable thickened maps. -/
def StableThickened.act (γ : ThickenedMap.Gamma α) (a : StableThickened J β α) :
    StableThickened J β α :=
  ⟨a.1.act γ, (ThickenedMap.isStable_act_iff γ a.1).2 a.2⟩

/-- `Γ_I` acts on `M^β_{g,n}(X)_I` by `{g_α}·(u, {φ_α}, {e_α}) = (u, {g_α φ_α}, {g_α e_α})`. -/
instance : MulAction (ThickenedMap.Gamma α) (ThickenedMapSpace J β α) where
  smul γ := Quotient.map (StableThickened.act γ) (fun _ _ ⟨e⟩ => ⟨e.act γ⟩)
  one_smul x := by
    induction x using Quotient.inductionOn with
    | _ a =>
      exact Quotient.sound (s := thickenedSetoid J β α) ⟨{
        hom := MarkedCurve.Iso.refl _
        u_eq := fun _ => rfl
        φ_eq := fun i x => one_smul _ _
        param_eq := fun i => ObstructionModule.act_one _ _ }⟩
  mul_smul γ δ x := by
    induction x using Quotient.inductionOn with
    | _ a =>
      exact Quotient.sound (s := thickenedSetoid J β α) ⟨{
        hom := MarkedCurve.Iso.refl _
        u_eq := fun _ => rfl
        φ_eq := fun i x => mul_smul _ _ _
        param_eq := fun i => ObstructionModule.act_mul _ _ _ _ }⟩


/-- The parameter `e_α` of the `i`-th entry; the map `s_α` of Def. 9.2.4. -/
def sParam (i : ι) : ThickenedMapSpace J β α → (α i).E :=
  Quotient.lift (fun a : StableThickened J β α => a.1.param i) (fun _ _ ⟨e⟩ => e.param_eq i)

@[simp] theorem sParam_mk (i : ι) (a : StableThickened J β α) : sParam i a.classOf = a.1.param i :=
  rfl

/-- `s_I = (s_α)_{α ∈ I}`. -/
def sAll (x : ThickenedMapSpace J β α) : ∀ i, (α i).E := fun i => sParam i x

/-- `s_α` is equivariant for `Γ_α`. -/
theorem sParam_smul (γ : ThickenedMap.Gamma α) (i : ι) (x : ThickenedMapSpace J β α) :
    sParam i (γ • x) = (α i).obstruction.act (γ i) (sParam i x) := by
  induction x using Quotient.inductionOn with
  | _ a => rfl

/-- Each `φ_α` is injective: it identifies `C` with a fibre. -/
theorem StableThickened.φ_injective (a : StableThickened J β α) (i : ι) : Function.Injective (a.1.φ i) := by
  obtain ⟨e, m, σ, κ, hx⟩ := a.1.identifies i
  intro x y hxy
  rw [hx x, hx y] at hxy
  exact κ.hom.injective (((α i).family.realise m).injective (Subtype.val_injective hxy))

end Classes

section Empty
variable {β : H₂ X} {ι : Type} [Fintype ι] [IsEmpty ι] {α : ι → ThickeningDatum g n atlas J}

/-- For `I = ∅` the equation (9.2.1) is `∂̄u = 0`, and the quotient is the space of stable maps
of Def. 9.1.3.  Here: a stable `∅`-thickened map is a stable map. -/
def emptyToStable (a : StableThickened J β α) : StableMap J β g n where
  domain := a.1.domain
  u := a.1.u
  hol := ⟨a.1.smooth, fun z v => by
    have h := a.1.equation
    rw [residual_of_isEmpty] at h
    exact congrFun (congrFun h z) v⟩
  represents := a.1.represents
  stable := by
    have h := a.2
    unfold ThickenedMap.IsStable thickenedStable at h
    unfold mapStable
    convert h using 2
    ext τ
    simp [IsEmpty.forall_iff]

/-- A stable map is a stable `∅`-thickened map. -/
def stableToEmpty (b : StableMap J β g n) : StableThickened J β α :=
  ⟨{ domain := b.domain
     u := b.u
     smooth := b.hol.1
     incident := fun i => isEmptyElim i
     φ := fun i => isEmptyElim i
     identifies := fun i => isEmptyElim i
     param := fun i => isEmptyElim i
     equation := by
       rw [residual_of_isEmpty]
       funext z v
       exact b.hol.2 z v
     represents := b.represents }, by
    have h := b.stable
    unfold mapStable at h
    unfold ThickenedMap.IsStable thickenedStable
    convert h using 2
    ext τ
    simp [IsEmpty.forall_iff]⟩

/-- "The empty set recovers the original moduli space": `M_∅ = M_{g,n}^β(X)` as sets. -/
def emptyEquiv : ThickenedMapSpace J β α ≃ StableMapSpace J β g n where
  toFun := Quotient.map emptyToStable (fun _ _ ⟨e⟩ => ⟨e.hom, e.u_eq⟩)
  invFun := Quotient.map stableToEmpty (fun _ _ ⟨e, h⟩ => ⟨{
    hom := e
    u_eq := h
    φ_eq := fun i => isEmptyElim i
    param_eq := fun i => isEmptyElim i }⟩)
  left_inv x := by
    induction x using Quotient.inductionOn with
    | _ a =>
      exact Quotient.sound (s := thickenedSetoid J β α) ⟨{
        hom := MarkedCurve.Iso.refl _
        u_eq := fun _ => rfl
        φ_eq := fun i => isEmptyElim i
        param_eq := fun i => isEmptyElim i }⟩
  right_inv x := by
    induction x using Quotient.inductionOn with
    | _ b => rfl

end Empty

section NonemptyStable
variable {β : H₂ X} {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- For `I ≠ ∅` the `φ_α` embed `C`, so the only automorphism is the identity and every
`I`-thickened map is stable. -/
theorem ThickenedMap.isStable_of_nonempty [Nonempty ι] (a : ThickenedMap J β α) : a.IsStable := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hinj : Function.Injective (a.φ i₀) := by
    obtain ⟨e, m, σ, κ, hx⟩ := a.identifies i₀
    intro x y hxy
    rw [hx x, hx y] at hxy
    exact κ.hom.injective (((α i₀).family.realise m).injective (Subtype.val_injective hxy))
  refine Set.Finite.subset (Set.finite_singleton (1 : Equiv.Perm a.domain.curve.C)) ?_
  rintro τ ⟨-, -, -, h4⟩
  refine Equiv.ext fun z => hinj ?_
  exact h4 i₀ z

end NonemptyStable


section Forget
variable {Idx : Type} (data : Idx → ThickeningDatum g n atlas J) (β : H₂ X)

/-- The family `{α}_{α ∈ I}` of a finite subset `I` of the index set. -/
abbrev FinFam (I : Finset Idx) : ↥I → ThickeningDatum g n atlas J := fun i => data i.1

variable {data}

/-- The inclusion `I ⊆ K` as a map of index types. -/
def inclEmb {I K : Finset Idx} (hIK : I ⊆ K) : ↥I ↪ ↥K :=
  ⟨fun i => ⟨i.1, hIK i.2⟩, fun x y h => by simpa [Subtype.ext_iff] using h⟩

variable {β}

/-- Forget the entries of `K \ I` of a `K`-thickened map whose parameters there vanish. -/
def ThickenedMap.restrict {I K : Finset Idx} (hIK : I ⊆ K)
    (b : ThickenedMap J β (FinFam data K)) (hz : ∀ k : ↥K, k.1 ∉ I → b.param k = 0) :
    ThickenedMap J β (FinFam data I) where
  domain := b.domain
  u := b.u
  smooth := b.smooth
  incident i := b.incident (inclEmb hIK i)
  φ i := b.φ (inclEmb hIK i)
  identifies i := b.identifies (inclEmb hIK i)
  param i := b.param (inclEmb hIK i)
  equation :=
    (residual_restrict (inclEmb hIK) _ (fun k => (FinFam data K k).pulled b.domain b.u (b.φ k))
      b.param (fun k hk => hz k (fun hI => hk ⟨⟨k.1, hI⟩, rfl⟩))).trans b.equation
  represents := b.represents

/-- Restriction is compatible with isomorphisms. -/
def ThickenedMap.Iso.restrict {I K : Finset Idx} (hIK : I ⊆ K) {a b : ThickenedMap J β (FinFam data K)}
    (ha : ∀ k : ↥K, k.1 ∉ I → a.param k = 0) (hb : ∀ k : ↥K, k.1 ∉ I → b.param k = 0)
    (e : ThickenedMap.Iso a b) : ThickenedMap.Iso (a.restrict hIK ha) (b.restrict hIK hb) where
  hom := e.hom
  u_eq := e.u_eq
  φ_eq i x := e.φ_eq _ x
  param_eq i := e.param_eq _

variable (data β)

/-- `(s_{K \ I} | M_K)⁻¹(0)`. -/
def zeroLocus (I K : Finset Idx) : Set (ThickenedMapSpace J β (FinFam data K)) :=
  {x | ∀ k : ↥K, k.1 ∉ I → sParam k x = 0}

/-- The subgroup `Γ_{K \ I} ⊆ Γ_K`: the factors indexed by `I` are trivial. -/
def gammaDiff (I K : Finset Idx) : Subgroup (ThickenedMap.Gamma (FinFam data K)) where
  carrier := {γ | ∀ k : ↥K, k.1 ∈ I → γ k = 1}
  mul_mem' := fun {a b} ha hb k hk => by
    rw [Pi.mul_apply, ha k hk, hb k hk, mul_one]
  one_mem' := fun k hk => rfl
  inv_mem' := fun {a} ha k hk => by
    rw [Pi.inv_apply, ha k hk, inv_one]

/-- The footprint `U_{IK} ⊆ M_I`: `u ⋔ D_α` with exactly `r_α` intersections for every
`α ∈ K \ I`, and adding the intersection points makes `C` isomorphic to a fibre of
`C_α → M_α` (Def. 9.2.4). -/
def footprint (I K : Finset Idx) : Set (ThickenedMapSpace J β (FinFam data I)) :=
  {x | ∃ a : StableThickened J β (FinFam data I), a.classOf = x ∧
    ∀ k : Idx, k ∈ K → k ∉ I → ∃ h : (data k).incident a.1.domain a.1.u,
      ∃ φ, (data k).IsFibreIdentification a.1.domain a.1.u h φ}

variable {data β}

/-- The forgetful maps preserve stability.  (To be proved: for `I` nonempty this is trivial
because the `φ_α` are injective; for `I = ∅` it uses the stability of the fibres of
`C_α → M_α`.) -/
def ForgetStable (β : H₂ X) (I K : Finset Idx) (hIK : I ⊆ K) : Prop :=
  ∀ (b : ThickenedMap J β (FinFam data K)) (hz : ∀ k : ↥K, k.1 ∉ I → b.param k = 0),
    b.IsStable → (b.restrict hIK hz).IsStable

variable {I K : Finset Idx} {hIK : I ⊆ K}

/-- `ψ_{IK} : (s_{K \ I} | M_K)⁻¹(0) → M_I`. -/
def forget (hst : ForgetStable (data := data) β I K hIK) (x : ThickenedMapSpace J β (FinFam data K))
    (hx : x ∈ zeroLocus data β I K) : ThickenedMapSpace J β (FinFam data I) :=
  let a := x.out
  have hz : ∀ k : ↥K, k.1 ∉ I → a.1.param k = 0 := fun k hk => by
    have h := hx k hk
    rwa [← Quotient.out_eq x] at h
  StableThickened.classOf ⟨a.1.restrict hIK hz, hst a.1 hz a.2⟩

/-- `forget` computed on a representative. -/
theorem forget_mk (hst : ForgetStable (data := data) β I K hIK) (a : StableThickened J β (FinFam data K))
    (hz : ∀ k : ↥K, k.1 ∉ I → a.1.param k = 0) (hx : a.classOf ∈ zeroLocus data β I K) :
    forget hst a.classOf hx = StableThickened.classOf ⟨a.1.restrict hIK hz, hst a.1 hz a.2⟩ := by
  have h : (a.classOf).out.classOf = a.classOf := Quotient.out_eq _
  obtain ⟨e⟩ := Quotient.exact h
  have ho : ∀ k : ↥K, k.1 ∉ I → (a.classOf).out.1.param k = 0 := fun k hk => by
    have h := hx k hk
    rwa [← Quotient.out_eq (a.classOf)] at h
  exact Quotient.sound (s := thickenedSetoid J β (FinFam data I))
    ⟨ThickenedMap.Iso.restrict hIK ho hz e⟩

/-- Forgetting does not change the remaining parameters. -/
theorem sParam_forget (hst : ForgetStable (data := data) β I K hIK) (x : ThickenedMapSpace J β (FinFam data K))
    (hx : x ∈ zeroLocus data β I K) (i : ↥I) :
    sParam i (forget hst x hx) = sParam (inclEmb hIK i) x := by
  induction x using Quotient.inductionOn with
  | _ a =>
    have hz : ∀ k : ↥K, k.1 ∉ I → a.1.param k = 0 := hx
    exact (congrArg (sParam i) (forget_mk hst a hz hx)).trans rfl


/-- The restriction `Γ_K → Γ_I`. -/
def gammaRestrict (hIK : I ⊆ K) (γ : ThickenedMap.Gamma (FinFam data K)) :
    ThickenedMap.Gamma (FinFam data I) := fun i => γ (inclEmb hIK i)

/-- The zero locus is invariant under `Γ_K`. -/
theorem zeroLocus_smul (γ : ThickenedMap.Gamma (FinFam data K))
    {y : ThickenedMapSpace J β (FinFam data K)} (hy : y ∈ zeroLocus data β I K) :
    γ • y ∈ zeroLocus data β I K := by
  intro k hk
  rw [sParam_smul, hy k hk]
  exact smul_zero _

/-- `ψ_{IK}` is equivariant for the restriction `Γ_K → Γ_I`. -/
theorem forget_smul (hst : ForgetStable (data := data) β I K hIK)
    (γ : ThickenedMap.Gamma (FinFam data K))
    (y : ThickenedMapSpace J β (FinFam data K)) (hy : y ∈ zeroLocus data β I K) :
    forget hst (γ • y) (zeroLocus_smul γ hy) =
      gammaRestrict hIK γ • forget hst y hy := by
  induction y using Quotient.inductionOn with
  | _ a =>
    have hz : ∀ k : ↥K, k.1 ∉ I → a.1.param k = 0 := hy
    have hz' : ∀ k : ↥K, k.1 ∉ I → (a.1.act γ).param k = 0 := fun k hk => by
      have h := zeroLocus_smul γ hy k hk
      exact h
    have h1 := forget_mk hst (StableThickened.act γ a) hz' (zeroLocus_smul γ hy)
    have h2 := forget_mk hst a hz hy
    refine h1.trans ?_
    refine Eq.trans ?_ (congrArg (fun x => gammaRestrict hIK γ • x) h2).symm
    exact Quotient.sound (s := thickenedSetoid J β (FinFam data I)) ⟨{
      hom := MarkedCurve.Iso.refl _
      u_eq := fun _ => rfl
      φ_eq := fun _ _ => rfl
      param_eq := fun _ => rfl }⟩

end Forget

section Topology
variable {β : H₂ X} {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- The image `(φ_α, u)(C) ⊆ (∏_α C_α) × X` (footnote 34). -/
def ThickenedMap.image (a : ThickenedMap J β α) : Set ((∀ i, (α i).C) × X) :=
  Set.range fun z : a.domain.curve.C => ((fun i => a.φ i z), a.u z)

/-- Isomorphic thickened maps have the same image. -/
theorem ThickenedMap.Iso.image_eq {a b : ThickenedMap J β α} (e : ThickenedMap.Iso a b) :
    a.image = b.image := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨e.hom.hom z, ?_⟩
    simp only [e.u_eq z, e.φ_eq _ z]
  · rintro ⟨z, rfl⟩
    obtain ⟨y, rfl⟩ := e.hom.hom.surjective z
    refine ⟨y, ?_⟩
    simp only [e.u_eq y, e.φ_eq _ y]

/-- The image is an invariant of the isomorphism class. -/
def imageOf : ThickenedMapSpace J β α → Set ((∀ i, (α i).C) × X) :=
  Quotient.lift (fun a : StableThickened J β α => a.1.image) (fun _ _ ⟨e⟩ => e.image_eq)

/-- "The obvious topology" on `E_α`: the module topology of the finite-dimensional real
vector space, and the product topology on `E_I = ∏_α E_α`. -/
def paramTopology (α : ι → ThickeningDatum g n atlas J) : TopologicalSpace (∀ i, (α i).E) :=
  @Pi.topologicalSpace ι (fun i => (α i).E) (fun i => moduleTopology ℝ (α i).E)

/-- The Gromov×parameter topology for `I ≠ ∅` (footnote 34): the Hausdorff distance between the
images `(φ_α, u)(C)` in `X × ∏_α C_α`, and the product topology on `e`. -/
def thickenedTopology (gm : AN.GraphMetric (∀ i, (α i).C) X) :
    TopologicalSpace (ThickenedMapSpace J β α) :=
  TopologicalSpace.induced imageOf gm.hausdorffTopology ⊓
    TopologicalSpace.induced sAll (paramTopology α)

/-- `t` presents the Gromov×parameter topology of Def. 9.2.4: for `I ≠ ∅` it is
`thickenedTopology`; for `I = ∅` it corresponds under `emptyEquiv` to a topology presenting the
Gromov topology of Def. 9.1.3. -/
def IsGromovParamTopology (D : GraphMetrics X) (gm : AN.GraphMetric (∀ i, (α i).C) X)
    (t : TopologicalSpace (ThickenedMapSpace J β α)) : Prop :=
  (Nonempty ι → t = thickenedTopology gm) ∧
    ∀ _ : IsEmpty ι, PresentsGromov D J β g n
      (TopologicalSpace.coinduced (emptyEquiv (J := J) (β := β) (α := α)) t)

/-- For `I ≠ ∅`, an isomorphism class is determined by the image: the `φ_α` identify `C` with a
curve inside `C_α`, so `(φ_α, u)` is an embedding. (To be proved.) -/
def ImageDetermines (J : TameJ W) (β : H₂ X) (α : ι → ThickeningDatum g n atlas J) : Prop :=
  Nonempty ι → Function.Injective (imageOf (J := J) (β := β) (α := α))

end Topology

/-! ### Statements still to be proved (Def. 9.2.4)

Nothing below is assumed anywhere.  They are the "evident" facts listed after Def. 9.2.4: the
footprint is open, the induced map from the quotient of the zero locus is a homeomorphism onto
it, and the forgetful maps are compatible. -/
section Statements
variable {Idx : Type} (data : Idx → ThickeningDatum g n atlas J) (β : H₂ X)

/-- The forgetful maps `ψ_{IK}` land in the stable `I`-thickened maps. -/
def ForgetStableStatement : Prop :=
  ∀ (I K : Finset Idx) (h : I ⊆ K), ForgetStable (data := data) β I K h

/-- `U_{IK} ⊆ M^β_{g,n}(X)_I` is open: "using elliptic regularity". -/
def FootprintOpen
    (t : ∀ I : Finset Idx, TopologicalSpace (ThickenedMapSpace J β (FinFam data I))) : Prop :=
  ∀ (I K : Finset Idx), I ⊆ K → @IsOpen _ (t I) (footprint data β I K)

variable {data β}

/-- The map `(s_{K \ I} | M_K)⁻¹(0) / Γ_{K \ I} → U_{IK}` induced by `ψ_{IK}` is a bijection:
the zero locus is `Γ_{K \ I}`-invariant, `ψ_{IK}` lands in the footprint, its fibres are exactly
the `Γ_{K \ I}`-orbits, and every point of the footprint is hit (a preimage must have
`e_α = 0`, and `φ_α` exists by definition of the footprint and is unique up to `Γ_α`). -/
def ForgetBijection (hst : ForgetStableStatement data β) : Prop :=
  ∀ (I K : Finset Idx) (h : I ⊆ K),
    (∀ y ∈ zeroLocus data β I K, ∀ γ ∈ gammaDiff data I K, γ • y ∈ zeroLocus data β I K) ∧
    (∀ y, ∀ hy : y ∈ zeroLocus data β I K, forget (hst I K h) y hy ∈ footprint data β I K) ∧
    (∀ y, ∀ hy : y ∈ zeroLocus data β I K, ∀ y', ∀ hy' : y' ∈ zeroLocus data β I K,
      forget (hst I K h) y hy = forget (hst I K h) y' hy' ↔
        ∃ γ ∈ gammaDiff data I K, γ • y = y') ∧
    ∀ x ∈ footprint data β I K, ∃ y, ∃ hy : y ∈ zeroLocus data β I K, forget (hst I K h) y hy = x

/-- The bijection of `ForgetBijection` is a homeomorphism from the quotient of the zero locus by
`Γ_{K \ I}` to the footprint: `ψ_{IK}` restricted to the zero locus is a quotient map onto
`U_{IK}` ("that the topologies coincide can be checked directly from their definition"). -/
def ForgetQuotient (hst : ForgetStableStatement data β)
    (t : ∀ I : Finset Idx, TopologicalSpace (ThickenedMapSpace J β (FinFam data I))) : Prop :=
  ∀ (I K : Finset Idx) (h : I ⊆ K),
    ∃ hmem : ∀ y, ∀ hy : y ∈ zeroLocus data β I K, forget (hst I K h) y hy ∈ footprint data β I K,
      letI := t K
      letI := t I
      Topology.IsQuotientMap (fun y : ↥(zeroLocus data β I K) =>
        (⟨forget (hst I K h) y.1 y.2, hmem y.1 y.2⟩ : ↥(footprint data β I K)))

/-- The compatibility conditions: `ψ_{IK} = ψ_{IL} ∘ ψ_{LK}` on the relevant zero loci. -/
def ForgetTransitive (hst : ForgetStableStatement data β) : Prop :=
  ∀ (I L K : Finset Idx) (hIL : I ⊆ L) (hLK : L ⊆ K) (y : ThickenedMapSpace J β (FinFam data K))
    (hy : y ∈ zeroLocus data β I K),
    ∃ (hy₁ : y ∈ zeroLocus data β L K),
      ∃ hy₂ : forget (hst L K hLK) y hy₁ ∈ zeroLocus data β I L,
        forget (hst I L hIL) (forget (hst L K hLK) y hy₁) hy₂ =
          forget (hst I K (hIL.trans hLK)) y hy

end Statements
end Thickened
end ImplicitAtlas.Full.GW
