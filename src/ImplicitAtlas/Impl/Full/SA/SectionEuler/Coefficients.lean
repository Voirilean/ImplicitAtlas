import Mathlib
import ImplicitAtlas.Specs.Full.SA.ThomEuler
import ImplicitAtlas.Specs.Full.HA.PointTransport

/-!
# SA06 · the coefficient system `o_B ⊗ o_E^∨` and its pairing with `o_E`

`o_B` is the orientation system of the tangent bundle, built with the construction of
Definition 5.3.2; `o_B ⊗ o_E^∨` is realised as `Hom(o_E, o_B)`: locally constant families of
linear maps of fibre orientations.  Evaluation gives the pairing `Hom(o_E, o_B) ⊗ o_E → o_B`.
-/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology

noncomputable section
namespace ImplicitAtlas.Full.SA

variable (R : Type) [CommRing R] (n r : ℕ)
  {B : Type} [TopologicalSpace B] [ChartedSpace (VFC.Rn n) B]
  [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]

/-- The orientation module of a vector space is the local homology at the origin. -/
theorem vectorOrientation_eq (V : Type) [AddCommGroup V] [TopologicalSpace V] :
    vectorOrientation R r V = HA.pointH R (0 : V) r := by
  unfold vectorOrientation HA.localOrientation originCompact
  rfl

/-- The fibres of the tangent bundle of `B`. -/
abbrev TangentFibre (n : ℕ) (B : Type) [TopologicalSpace B] [ChartedSpace (VFC.Rn n) B] :
    B → Type :=
  TangentSpace 𝓘(ℝ, VFC.Rn n)

/-- `g⁻¹ o_B`: the orientation system of the tangent bundle, pulled back along `g`. -/
abbrev baseOrientation {Z : Type} [TopologicalSpace Z] (g : C(Z, B)) : HA.OpenModule R Z :=
  orientationAlong R n (E := TangentFibre n B) g

/-- A family of maps `o_{E_{g z}} → o_{B, g z}` which is constant in all pairs of local
trivializations. -/
def IsHomFamily {Z : Type} [TopologicalSpace Z] (g : C(Z, B)) (U : Opens Z)
    (σ : ∀ z : U, vectorOrientation R r (E (g z.1)) →ₗ[R]
      vectorOrientation R n (TangentFibre n B (g z.1))) : Prop :=
  ∀ (e : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e]
    (e' : Trivialization (VFC.Rn n)
      (TotalSpace.proj : TotalSpace (VFC.Rn n) (TangentFibre n B) → B))
    [MemTrivializationAtlas e'] (z₀ : U), g z₀.1 ∈ e.baseSet → g z₀.1 ∈ e'.baseSet →
    ∃ f : modelOrientation R r →ₗ[R] modelOrientation R n,
      ∀ᶠ z : U in 𝓝 z₀, ∀ (h : g z.1 ∈ e.baseSet) (h' : g z.1 ∈ e'.baseSet)
        (w : vectorOrientation R r (E (g z.1))),
        (fibreTransport R n e' (g z.1) h').hom (σ z w) = f ((fibreTransport R r e (g z.1) h).hom w)

/-- The module of locally constant families of maps. -/
def homFamilies {Z : Type} [TopologicalSpace Z] (g : C(Z, B)) (U : Opens Z) :
    Submodule R (∀ z : U, vectorOrientation R r (E (g z.1)) →ₗ[R]
      vectorOrientation R n (TangentFibre n B (g z.1))) where
  carrier := {σ | IsHomFamily R n r g U σ}
  zero_mem' := by
    intro e _ e' _ z₀ _ _
    refine ⟨0, Filter.Eventually.of_forall fun z h h' w => ?_⟩
    exact map_zero (fibreTransport R n e' (g z.1) h').hom
  add_mem' := by
    intro σ τ hσ hτ e _ e' _ z₀ h₀ h₀'
    obtain ⟨f, hf⟩ := hσ e e' z₀ h₀ h₀'
    obtain ⟨f', hf'⟩ := hτ e e' z₀ h₀ h₀'
    refine ⟨f + f', ?_⟩
    filter_upwards [hf, hf'] with z h₁ h₂ h h' w
    exact (map_add (fibreTransport R n e' (g z.1) h').hom (σ z w) (τ z w)).trans
      (congrArg₂ (· + ·) (h₁ h h' w) (h₂ h h' w))
  smul_mem' := by
    intro a σ hσ e _ e' _ z₀ h₀ h₀'
    obtain ⟨f, hf⟩ := hσ e e' z₀ h₀ h₀'
    refine ⟨a • f, ?_⟩
    filter_upwards [hf] with z h₁ h h' w
    exact (map_smul (fibreTransport R n e' (g z.1) h').hom a (σ z w)).trans
      (congrArg (a • ·) (h₁ h h' w))

/-- `g⁻¹(o_B ⊗ o_E^∨)`, modelled as `Hom(o_E, o_B)`. -/
def homOrientation {Z : Type} [TopologicalSpace Z] (g : C(Z, B)) : HA.OpenModule R Z where
  obj U := ModuleCat.of R (homFamilies R n r (E := E) g U)
  res U V h := ModuleCat.ofHom
    { toFun := fun σ => ⟨fun z => σ.1 (Set.inclusion h z), by
        intro e _ e' _ z₀ h₀ h₀'
        obtain ⟨f, hf⟩ := σ.2 e e' (Set.inclusion h z₀) h₀ h₀'
        exact ⟨f, (continuous_inclusion h).continuousAt.eventually hf⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  res_id _ := rfl
  res_comp _ _ _ _ _ := rfl

/-- Evaluating a locally constant family of maps on a locally constant family of orientations of
`E` gives a locally constant family of orientations of `B`. -/
theorem isOrientationFamily_eval {Z : Type} [TopologicalSpace Z] (g : C(Z, B)) (U : Opens Z)
    (φ : homFamilies R n r (E := E) g U) (σ : orientationFamilies R r (E := E) g U) :
    IsOrientationFamily R n (E := TangentFibre n B) g U (fun z => φ.1 z (σ.1 z)) := by
  intro e' _ z₀ h₀'
  let e := trivializationAt (VFC.Rn r) E (g z₀.1)
  have h₀ : g z₀.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E (g z₀.1)
  obtain ⟨f, hf⟩ := φ.2 e e' z₀ h₀ h₀'
  obtain ⟨v, hv⟩ := σ.2 e z₀ h₀
  refine ⟨f v, ?_⟩
  have hmem : ∀ᶠ z : U in 𝓝 z₀, g z.1 ∈ e.baseSet :=
    (e.open_baseSet.preimage (g.continuous.comp continuous_subtype_val)).mem_nhds h₀
  filter_upwards [hf, hv, hmem] with z h₁ h₂ h₃ h'
  rw [h₁ h₃ h', h₂ h₃]

/-- The evaluation pairing `Hom(o_E, o_B) ⊗ o_E → o_B` on sections over `U`. -/
def orientationPairing {Z : Type} [TopologicalSpace Z] (g : C(Z, B)) (U : Opens Z) :
    (homOrientation R n r (E := E) g).obj U →ₗ[R]
      (orientationAlong R r (E := E) g).obj U →ₗ[R] (baseOrientation R n g).obj U :=
  show homFamilies R n r (E := E) g U →ₗ[R] orientationFamilies R r (E := E) g U →ₗ[R]
      orientationFamilies R n (E := TangentFibre n B) g U from
    LinearMap.mk₂ R
      (fun φ σ => ⟨fun z => φ.1 z (σ.1 z), isOrientationFamily_eval R n r g U φ σ⟩)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun φ σ τ => Subtype.ext (funext fun z => map_add (φ.1 z) (σ.1 z) (τ.1 z)))
      (fun a φ σ => Subtype.ext (funext fun z => map_smul (φ.1 z) a (σ.1 z)))

/-- The same cover, read as a cover of the pair `(Z, ∅)`. -/
def PairCover.forget {Z : Type} [TopologicalSpace Z] {A : Opens Z} (V : PairCover Z A) :
    PairCover Z ⊥ where
  cover := V.cover
  sub := ∅
  sub_le _ h := h.elim
  sub_covers _ h := h.elim

end ImplicitAtlas.Full.SA
end
