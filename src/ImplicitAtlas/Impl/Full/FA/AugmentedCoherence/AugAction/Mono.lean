import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Diagrams
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Boundary.Basic

/-!
The augmented boundary arrow is injective in every degree: it is the total map of a diagram map
whose components are the inclusions of boundary cochains (and identities).  Maps into the
boundary complexes are therefore determined by their composite with the arrow.
-/

noncomputable section

open CategoryTheory
open scoped DirectSum Classical

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugAction

variable {R : Type} [CommRing R]

section Total

variable {S : Type} [PartialOrder S] [Fintype S] {F G : HA.Diagram R S}

theorem flagColumnMap_injective (u : HA.DiagramHom F G)
    (hu : ∀ (a b : S) (h : a ≤ b) (n : ℤ), Function.Injective ((u.app a b h).f n))
    (p : ℕ) (a : ℤ) : Function.Injective (HA.flagColumnMap u p a) := by
  have key : ∀ σ : HA.BarFlag S p,
      (DirectSum.component R (HA.BarFlag S p) (fun τ => ↥((HA.flagValue G τ).X a)) σ).comp
          (HA.flagColumnMap u p a) =
        ((u.app (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).f a).hom.comp
          (DirectSum.component R (HA.BarFlag S p) (fun τ => ↥((HA.flagValue F τ).X a)) σ) := by
    intro σ
    refine DirectSum.linearMap_ext R fun τ => LinearMap.ext fun y => ?_
    show DirectSum.component R (HA.BarFlag S p) (fun τ => ↥((HA.flagValue G τ).X a)) σ
          (HA.flagColumnMap u p a (HA.flagIn F p a τ y)) =
        (u.app (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).f a
          (DirectSum.component R (HA.BarFlag S p) (fun τ => ↥((HA.flagValue F τ).X a)) σ
            (HA.flagIn F p a τ y))
    rw [HA.flagColumnMap_in]
    unfold HA.flagIn
    by_cases h : τ = σ
    · subst h
      rw [DirectSum.component.lof_self, DirectSum.component.lof_self]
    · rw [DirectSum.component.of, DirectSum.component.of, dif_neg h, dif_neg h, map_zero]
  intro x y h
  refine DirectSum.ext_component R fun σ =>
    hu (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)) a ?_
  have hx := LinearMap.congr_fun (key σ) x
  have hy := LinearMap.congr_fun (key σ) y
  exact hx.symm.trans ((congrArg
    (DirectSum.component R (HA.BarFlag S p) (fun τ => ↥((HA.flagValue G τ).X a)) σ) h).trans hy)

theorem flagSumMap_injective (u : HA.DiagramHom F G)
    (hu : ∀ (a b : S) (h : a ≤ b) (n : ℤ), Function.Injective ((u.app a b h).f n))
    (q : ℤ) : Function.Injective (HA.flagSumMap u q) := by
  have key : ∀ p : ℕ,
      (DirectSum.component R ℕ (fun r => HA.flagColumn G r (q + (r : ℤ))) p).comp
          (HA.flagSumMap u q) =
        (HA.flagColumnMap u p (q + (p : ℤ))).comp
          (DirectSum.component R ℕ (fun r => HA.flagColumn F r (q + (r : ℤ))) p) := by
    intro p
    refine DirectSum.linearMap_ext R fun r => LinearMap.ext fun y => ?_
    show DirectSum.component R ℕ (fun r => HA.flagColumn G r (q + (r : ℤ))) p
          (HA.flagSumMap u q (HA.flagSumIn F r q y)) =
        HA.flagColumnMap u p (q + (p : ℤ))
          (DirectSum.component R ℕ (fun r => HA.flagColumn F r (q + (r : ℤ))) p
            (HA.flagSumIn F r q y))
    rw [HA.flagSumMap_in]
    unfold HA.flagSumIn
    by_cases h : r = p
    · subst h
      rw [DirectSum.component.lof_self, DirectSum.component.lof_self]
    · rw [DirectSum.component.of, DirectSum.component.of, dif_neg h, dif_neg h, map_zero]
  intro x y h
  refine DirectSum.ext_component R fun p => flagColumnMap_injective u hu p (q + (p : ℤ)) ?_
  have hx := LinearMap.congr_fun (key p) x
  have hy := LinearMap.congr_fun (key p) y
  exact hx.symm.trans ((congrArg
    (DirectSum.component R ℕ (fun r => HA.flagColumn G r (q + (r : ℤ))) p) h).trans hy)

theorem totalMap_injective (u : HA.DiagramHom F G)
    (hu : ∀ (a b : S) (h : a ≤ b) (n : ℤ), Function.Injective ((u.app a b h).f n))
    (q : ℤ) : Function.Injective ((HA.totalMap u).f q) :=
  flagSumMap_injective u hu q

end Total

theorem iso_f_injective {C D : HA.ComplexOf R} (e : C ≅ D) (n : ℤ) :
    Function.Injective (e.hom.f n) := by
  intro x y h
  have key : ∀ z : C.X n, (e.inv.f n) ((e.hom.f n) z) = z := by
    intro z
    have := congrArg (fun m : C ⟶ C => m.f n) e.hom_inv_id
    exact ConcreteCategory.congr_hom this z
  have := congrArg (fun z => (e.inv.f n) z) h
  simpa only [key] using this

theorem eqToHom_f_injective {C D : HA.ComplexOf R} (p : C = D) (n : ℤ) :
    Function.Injective ((eqToHom p).f n) := by
  cases p
  intro x y h
  exact h

open AugmentedFlow ImplicitAtlas.Full.VA

theorem toShift_f_injective (k : ℤ) (hk : k = 0) (C : HA.ComplexOf R) (n : ℤ) :
    Function.Injective ((toShift k hk C).f n) := by
  have : Mono ((toShift k hk C).f n) := by
    change Mono ((C.XIsoOfEq (show n = n - k by omega)).hom)
    infer_instance
  exact (ModuleCat.mono_iff_injective _).1 this

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)]
  (data : AugmentationData A R) (t : FlowTriple P)

theorem bdArrowApp_injective {a b : D.X.Strata t} (h : a ≤ b) (n : ℤ) :
    Function.Injective ((bdArrowApp data t h).f n) := by
  unfold bdArrowApp
  split
  · rename_i hab
    intro x y hxy
    have h1 : Function.Injective
        (((virtualBoundaryArrow (closedA data t h) R (data.units t b)).app
          (fullSupport _)).f n) :=
      totalMap_injective (bdDiagramArrow (closedA data t h) R (data.units t b) (fullSupport _))
        (fun I J _ m => ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Boundary.boundaryArrow_injective
          (closedA data t h) R I J (fullSupport _) m) n
    have h2 : Function.Injective
        ((toShift (a.codim : ℤ) (by have := hab.1; omega) (relV data t h)).f n) :=
      toShift_f_injective _ _ _ _
    exact eqToHom_f_injective _ n (h1 (h2 hxy))
  · exact eqToHom_f_injective _ n

variable {data t} (coh : Coherent data t)

theorem augArrow_injective (n : ℤ) : Function.Injective ((augArrow coh).f n) :=
  totalMap_injective (bdArrow coh) (fun _ _ h m => bdArrowApp_injective data t h m) n

theorem augArrow_shift_mono (k : ℤ) : Mono (shiftMap (augArrow coh) k) := by
  have : ∀ n, Mono ((shiftMap (augArrow coh) k).f n) := fun n =>
    (ModuleCat.mono_iff_injective _).2 (augArrow_injective coh (n - k))
  exact HomologicalComplex.mono_of_mono_f _ this

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugAction
