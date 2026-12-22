import ImplicitAtlas.Specs.Full.HA.RelativeDuality

/-! Pardon A.6.2 and 4.1.1–3. Point local homology, excision and chart maps.
We record excision as a proposition about *specified* maps; the transport uses
only their actual inverses. It never takes a freely chosen identification. -/
noncomputable section
open CategoryTheory
namespace ImplicitAtlas.Full.HA

variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev pointH (x : X) (n : ℕ) : ModuleCat.{0} R :=
  (singularPair R ({x}ᶜ : Set X)).homology n

def pointMap (x : X) (y : Y) (n : ℕ) (f : C(X,Y)) (h : Set.MapsTo f {x}ᶜ {y}ᶜ) :
    pointH R x n →ₗ[R] pointH R y n :=
  (HomologicalComplex.homologyMap (pairMap R {x}ᶜ {y}ᶜ f h) n).hom

def pointInclusion (U : Set X) (x : X) (hx : x ∈ U) (n : ℕ) :
    pointH R (⟨x,hx⟩ : U) n →ₗ[R] pointH R x n :=
  pointMap R _ _ n ⟨Subtype.val, continuous_subtype_val⟩
    (fun _ h he => h (Subtype.ext he))

/-- Excision for open neighbourhoods at closed points. -/
def PointExcision (R : Type) [CommRing R] : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] [T2Space Z] (U : Set Z), IsOpen U →
    ∀ (z : Z) (hz : z ∈ U) (n : ℕ), Function.Bijective (pointInclusion R U z hz n)

def pointHomeomorph (e : X ≃ₜ Y) (x : X) (n : ℕ) :
    pointH R x n ≃ₗ[R] pointH R (e x) n := by
  let f : C(X,Y) := ⟨e, e.continuous⟩
  let g : C(Y,X) := ⟨e.symm, e.symm.continuous⟩
  have hf : Set.MapsTo f {x}ᶜ {e x}ᶜ := fun _ h he => h (e.injective he)
  have hg : Set.MapsTo g {e x}ᶜ {x}ᶜ := fun z h he =>
    h (show z = e x from (e.symm_apply_eq.mp he))
  refine LinearEquiv.ofLinear (pointMap R x (e x) n f hf) (pointMap R (e x) x n g hg) ?_ ?_
  · have hfg : f.comp g = ContinuousMap.id Y := ContinuousMap.ext fun z => e.apply_symm_apply z
    have heq : pairMap R _ _ g hg ≫ pairMap R _ _ f hf = 𝟙 _ := by
      rw [pairMap_comp]
      convert pairMap_id R ({e x}ᶜ : Set Y) (fun _ h => h) using 1
      congr 1
    have hh := congrArg (fun u => HomologicalComplex.homologyMap u n) heq
    simp only [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at hh
    exact congrArg ModuleCat.Hom.hom hh
  · have hgf : g.comp f = ContinuousMap.id X := ContinuousMap.ext fun z => e.symm_apply_apply z
    have heq : pairMap R _ _ f hf ≫ pairMap R _ _ g hg = 𝟙 _ := by
      rw [pairMap_comp]
      convert pairMap_id R ({x}ᶜ : Set X) (fun _ h => h) using 1
      congr 1
    have hh := congrArg (fun u => HomologicalComplex.homologyMap u n) heq
    simp only [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at hh
    exact congrArg ModuleCat.Hom.hom hh

/-- Transport along a chart, via its actual source and target. -/
def pointTransport [T2Space X] [T2Space Y] (h : PointExcision R)
    (e : PartialHomeomorph X Y) (x : X) (hx : x ∈ e.source) (n : ℕ) :
    pointH R x n ≃ₗ[R] pointH R (e x) n :=
  ((LinearEquiv.ofBijective _ (h X e.source e.open_source x hx n)).symm.trans
    (pointHomeomorph R e.toHomeomorphSourceTarget ⟨x,hx⟩ n)).trans
    (LinearEquiv.ofBijective _ (h Y e.target e.open_target (e x) (e.map_source hx) n))

end ImplicitAtlas.Full.HA
end
