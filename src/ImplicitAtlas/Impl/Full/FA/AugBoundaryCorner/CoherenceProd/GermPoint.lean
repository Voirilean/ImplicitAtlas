import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceProd.GermLeibniz

/-!
Point classes of the boundary chains of product relief cycles.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceProd

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Full.FA.AugmentedCoherence.OddOmega
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

section Product

variable {R : Type} [CommRing R]

variable {X₁ X₂ X₃ ι₁ ι₂ ι₃ : Type} [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁]
  [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂] [TopologicalSpace X₃] [CompactSpace X₃]
  [T2Space X₃] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃] {d₁ d₂ d₃ : ℤ}
  {A₁ : GA.Atlas X₁ ι₁ d₁} {A₂ : GA.Atlas X₂ ι₂ d₂} {A₃ : GA.Atlas X₃ ι₃ d₃}
  {I₁ : Finset ι₁} {I₂ : Finset ι₂} {I₃ : Finset ι₃}

variable (f : A₁.Regular I₁ × A₂.Regular I₂ ≃ₜ A₃.Regular I₃)
  (hbd : ∀ p, (f p).val ∈ A₃.charts.bd I₃ ↔ p.1.val ∈ A₁.charts.bd I₁ ∨ p.2.val ∈ A₂.charts.bd I₂)

variable {K₁ : KSet (A₁.Regular I₁)} {K₂ : KSet (A₂.Regular I₂)}

/-- The point restriction of the boundary chain of the left product cycle. -/
theorem prodCycleL_point (l : RelativeShuffleLeibniz R) (c₁ : GA.ReliefCycle A₁ I₁ R K₁)
    (c₂ : GA.ReliefCycle A₂ I₂ R K₂) (hK₂ : ∀ z ∈ K₂.1, z.val ∉ A₂.charts.bd I₂)
    {m q : ℕ} (h₁ : GA.regDim A₁ I₁ = m + 1) (h₁' : GA.regDim A₁ I₁ - 1 = m)
    (h₂ : GA.regDim A₂ I₂ = q) (e : m + 1 + q = GA.regDim A₃ I₃)
    (e' : m + q = GA.regDim A₃ I₃ - 1)
    (x₁ : A₁.Regular I₁) (x₂ : A₂.Regular I₂) (m₁ : x₁ ∈ K₁.1) (m₂ : x₂ ∈ K₂.1)
    (hb₁ : x₁.val ∈ A₁.charts.bd I₁)
    (mz : f (x₁, x₂) ∈ (kprod f K₁ K₂).1) (hb : (f (x₁, x₂)).val ∈ A₃.charts.bd I₃)
    (hF : Set.MapsTo (bdMapL f hbd) {((⟨x₁, hb₁⟩ : GA.BoundaryRegular A₁ I₁), x₂)}ᶜ
      {(⟨f (x₁, x₂), hb⟩ : GA.BoundaryRegular A₃ I₃)}ᶜ)
    (u : pointH R (⟨x₁, hb₁⟩ : GA.BoundaryRegular A₁ I₁) m) (v : pointH R x₂ q)
    (hu : GA.IsClassOf (singularPair R ({⟨x₁, hb₁⟩}ᶜ : Set (GA.BoundaryRegular A₁ I₁))) m
      (dcast (singularPair R ({⟨x₁, hb₁⟩}ᶜ : Set (GA.BoundaryRegular A₁ I₁))) h₁' (c₁.pointBdChain x₁ hb₁ m₁)) u)
    (hv : GA.IsClassOf (singularPair R ({x₂}ᶜ : Set (A₂.Regular I₂))) q
      (dcast (singularPair R ({x₂}ᶜ : Set (A₂.Regular I₂))) h₂ (c₂.pointChain x₂ m₂)) v) :
    GA.IsClassOf (singularPair R ({⟨f (x₁, x₂), hb⟩}ᶜ : Set (GA.BoundaryRegular A₃ I₃)))
      (GA.regDim A₃ I₃ - 1)
      ((prodCycleL f hbd l c₁ c₂ hK₂ h₁ h₁' h₂ e e').pointBdChain (f (x₁, x₂)) hb mz)
      (hcast (singularPair R ({⟨f (x₁, x₂), hb⟩}ᶜ : Set (GA.BoundaryRegular A₃ I₃))) e' (pointMap R ((⟨x₁, hb₁⟩ : GA.BoundaryRegular A₁ I₁), x₂)
        (⟨f (x₁, x₂), hb⟩ : GA.BoundaryRegular A₃ I₃) (m + q) (bdMapL f hbd) hF
        (pointCrossBilinear R l (⟨x₁, hb₁⟩ : GA.BoundaryRegular A₁ I₁) x₂ m q u v))) := by
  rw [prodCycleL_pointBdChain f hbd l c₁ c₂ hK₂ h₁ h₁' h₂ e e' x₁ x₂ m₁ m₂ hb₁ mz hb hF]
  have hp := push_cross l (bdMapL f hbd) (⟨x₁, hb₁⟩ : GA.BoundaryRegular A₁ I₁) x₂
    (⟨f (x₁, x₂), hb⟩ : GA.BoundaryRegular A₃ I₃) hF m q
    (dcast _ h₁' (c₁.pointBdChain x₁ hb₁ m₁)) (dcast _ h₂ (c₂.pointChain x₂ m₂)) u v hu hv
  exact isClassOf_dcast e' hp

/-- The point restriction of the boundary chain of the right product cycle. -/
theorem prodCycleR_point (l : RelativeShuffleLeibniz R) (c₁ : GA.ReliefCycle A₁ I₁ R K₁)
    (c₂ : GA.ReliefCycle A₂ I₂ R K₂) (hK₁ : ∀ z ∈ K₁.1, z.val ∉ A₁.charts.bd I₁)
    {p m : ℕ} (h₁ : GA.regDim A₁ I₁ = p) (h₂ : GA.regDim A₂ I₂ = m + 1)
    (h₂' : GA.regDim A₂ I₂ - 1 = m) (e : p + (m + 1) = GA.regDim A₃ I₃)
    (e' : p + m = GA.regDim A₃ I₃ - 1)
    (x₁ : A₁.Regular I₁) (x₂ : A₂.Regular I₂) (m₁ : x₁ ∈ K₁.1) (m₂ : x₂ ∈ K₂.1)
    (hb₂ : x₂.val ∈ A₂.charts.bd I₂)
    (mz : f (x₁, x₂) ∈ (kprod f K₁ K₂).1) (hb : (f (x₁, x₂)).val ∈ A₃.charts.bd I₃)
    (hF : Set.MapsTo (bdMapR f hbd) {(x₁, (⟨x₂, hb₂⟩ : GA.BoundaryRegular A₂ I₂))}ᶜ
      {(⟨f (x₁, x₂), hb⟩ : GA.BoundaryRegular A₃ I₃)}ᶜ)
    (u : pointH R x₁ p) (v : pointH R (⟨x₂, hb₂⟩ : GA.BoundaryRegular A₂ I₂) m)
    (hu : GA.IsClassOf (singularPair R ({x₁}ᶜ : Set (A₁.Regular I₁))) p
      (dcast (singularPair R ({x₁}ᶜ : Set (A₁.Regular I₁))) h₁ (c₁.pointChain x₁ m₁)) u)
    (hv : GA.IsClassOf (singularPair R ({⟨x₂, hb₂⟩}ᶜ : Set (GA.BoundaryRegular A₂ I₂))) m
      (dcast (singularPair R ({⟨x₂, hb₂⟩}ᶜ : Set (GA.BoundaryRegular A₂ I₂))) h₂' (c₂.pointBdChain x₂ hb₂ m₂)) v) :
    GA.IsClassOf (singularPair R ({⟨f (x₁, x₂), hb⟩}ᶜ : Set (GA.BoundaryRegular A₃ I₃)))
      (GA.regDim A₃ I₃ - 1)
      ((prodCycleR f hbd l c₁ c₂ hK₁ h₁ h₂ h₂' e e').pointBdChain (f (x₁, x₂)) hb mz)
      ((-1 : R) ^ p • hcast (singularPair R ({⟨f (x₁, x₂), hb⟩}ᶜ : Set (GA.BoundaryRegular A₃ I₃))) e' (pointMap R (x₁, (⟨x₂, hb₂⟩ : GA.BoundaryRegular A₂ I₂))
        (⟨f (x₁, x₂), hb⟩ : GA.BoundaryRegular A₃ I₃) (p + m)
        (bdMapR f hbd) hF (pointCrossBilinear R l x₁ (⟨x₂, hb₂⟩ : GA.BoundaryRegular A₂ I₂) p m u v))) := by
  rw [prodCycleR_pointBdChain f hbd l c₁ c₂ hK₁ h₁ h₂ h₂' e e' x₁ x₂ m₁ m₂ hb₂ mz hb hF]
  have hp := push_cross l (bdMapR f hbd) x₁ (⟨x₂, hb₂⟩ : GA.BoundaryRegular A₂ I₂)
    (⟨f (x₁, x₂), hb⟩ : GA.BoundaryRegular A₃ I₃) hF p m
    (dcast _ h₁ (c₁.pointChain x₁ m₁)) (dcast _ h₂' (c₂.pointBdChain x₂ hb₂ m₂)) u v hu hv
  have h := isClassOf_dcast e' hp
  obtain ⟨w, hw, hv'⟩ := (isClassOf_iff _ _ _).1 h
  rw [isClassOf_iff]
  exact ⟨(-1 : R) ^ p • w, by rw [map_smul, hw], by rw [map_smul, hv']⟩

end Product

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceProd

end
