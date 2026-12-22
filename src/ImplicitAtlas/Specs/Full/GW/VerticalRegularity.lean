import ImplicitAtlas.Impl.Full.GW.VerticalRegularity.Comparison

/-!
Pardon §9.2, pp.97–98 and Appendix B.1 pp.137–139, B.13 pp.163–164.
All assertions in RegularityPackage are proof obligations. No local projection,
smoothness of transitions or existence of incidence charts is postulated.
-/
noncomputable section
open scoped Manifold ContDiff
namespace ImplicitAtlas.Full.GW
open DM AN.SingHom
set_option maxHeartbeats 1600000

namespace Vertical

section Orient
variable {Y : Type} [TopologicalSpace Y] {L : Type} [AddCommGroup L]

abbrev localLine (m : ℕ) (y : Y) := relHomology m Y ({y}ᶜ)

/-- Local homology with the sheaf topology. On a neighbourhood of each
point, the germs of a fixed vector are represented by one relative cycle. -/
def continuousOrientation (m : ℕ) (S : Set Y)
    (e : ∀ x : ↥S, L ≃ₗ[ℤ] localLine m x.val) : Prop :=
  ∀ x : ↥S, ∀ v : L, ∃ U : Set Y, IsOpen U ∧ x.val ∈ U ∧ U ⊆ S ∧
    ∃ c : Chain m Y, c ∈ relCycles Uᶜ m ∧
      ∀ y : ↥S, y.val ∈ U → ∃ h : c ∈ relCycles ({y.val}ᶜ) m, relClass c h = e y v

/-- B.13 uses the comparison on the smooth stratum as normalization.
Uniqueness is relative to it, never uniqueness up to no choice of sign. -/
def canonicalExtension (m : ℕ) (S : Set Y) (L : Type) [AddCommGroup L] : Prop :=
  (∃ f : ∀ x : ↥S, L ≃ₗ[ℤ] localLine m x.val, continuousOrientation m S f) ∧
  ∀ f : ∀ x : ↥S, L ≃ₗ[ℤ] localLine m x.val, continuousOrientation m S f →
    ∃! F : ∀ y : Y, L ≃ₗ[ℤ] localLine m y,
      (∀ y : Y, ∀ v : L, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
        ∃ c : Chain m Y, c ∈ relCycles Uᶜ m ∧
          ∀ z ∈ U, ∃ h : c ∈ relCycles ({z}ᶜ) m, relClass c h = F z v) ∧
      ∀ x : ↥S, F x.val = f x

end Orient

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- If the moving identifications are displayed in coordinates, the
derivative used by Chart.regular contains their variation. -/
theorem Chart.moving_derivative {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}
    {M : Model a k p} (b : Chart M)
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : (M.U × M.E) × Z → M.Y) (φ : M.U → Z)
    (factor : ∀ q : M.U × M.E, q.1 ∈ b.radius → b.F q = B (q, φ q.1))
    (hb : DifferentiableAt ℝ B (b.center, φ b.center.1))
    (hφ : DifferentiableAt ℝ φ b.center.1) (v : M.U × M.E) :
    fderiv ℝ b.F b.center v =
      fderiv ℝ B (b.center, φ b.center.1) (v, 0) +
      fderiv ℝ B (b.center, φ b.center.1) (0, fderiv ℝ φ b.center.1 v.1) := by
  have he : Filter.EventuallyEq (nhds b.center) b.F (fun q => B (q, φ q.1)) := by
    have hs : b.radius ×ˢ (Set.univ : Set M.E) ∈ nhds b.center :=
      (b.isOpen.prod isOpen_univ).mem_nhds ⟨b.zero_mem, Set.mem_univ _⟩
    exact Filter.eventually_of_mem hs (fun q hq => factor q hq.1)
  rw [he.fderiv_eq]
  exact moving_linearization B φ b.center hb hφ v

def smoothPart (J : TameJ W) (β : H₂ X) (α : ι → ThickeningDatum g n atlas J) :
    Set ↥(locus J β α) :=
  {x | ∃ a : StableThickened J β α, a.classOf = x.val ∧ a.val.domain.curve.nodes = ∅}

/-- Prop. 9.2.6(i,iii) and the case E'=E of B.1.1. The integer dimension
need only be nonnegative when there is a regular point. -/
def OpenOriented (τ : TopologicalSpace (ThickenedMapSpace J β α)) (c : ℤ) : Prop :=
  letI := τ
  letI := paramTopology α
  let d := Module.finrank ℝ (Coeff α)
  let m := virtualDimension g n (Module.finrank ℝ V) c + d
  let R := locus J β α
  IsOpen R ∧ (∀ x ∈ R, localModel τ ⊤ x ∧ 0 ≤ m) ∧
    ∃ Y : Type, ∃ _ : TopologicalSpace Y, ∃ e : ↥R ≃ₜ Y,
      AN.LocallyEuclideanOfDimension (Set.univ : Set Y) m.toNat ∧
      canonicalExtension (Y := Y) m.toNat (e '' smoothPart J β α)
        (localLine (Y := Coeff α) d (0 : Coeff α))

variable {Idx : Type} [DecidableEq Idx] (data : Idx → ThickeningDatum g n atlas J)
  (I K : Finset Idx)

def sectionDiff (x : ThickenedMapSpace J β (FinFam data K)) :
    Coeff (FinFam data (K \ I)) := outside data I K (sAll x)

theorem sectionDiff_from_slice {a : ThickenedMap J β (FinFam data K)}
    (S : Slice a) {t : S.Solutions} {x : ThickenedMapSpace J β (FinFam data K)}
    (h : S.Same t x) :
    remainder data I K ((supported data I K).mkQ (S.coeff t.val.param)) =
      sectionDiff data I K x := by
  rw [S.same_coeff h]
  rfl

/-- B.1.1(iii) → (9.2.5). AN places the projected factor first.
This is only required over the inverse image of the regular locus via ψ. -/
def Projection (τ : TopologicalSpace (ThickenedMapSpace J β (FinFam data K)))
    (c : ℤ) (h : I ⊆ K) (hst : ForgetStable (data := data) β I K h) : Prop :=
  letI := τ
  letI := paramTopology (FinFam data (K \ I))
  let d := Module.finrank ℝ (Coeff (FinFam data (K \ I)))
  let m := virtualDimension g n (Module.finrank ℝ V) c +
    Module.finrank ℝ (Coeff (FinFam data I))
  ∀ x, ∀ hx : x ∈ zeroLocus data β I K,
    forget hst x hx ∈ locus J β (FinFam data I) →
      localModel τ (supported data I K) x ∧ 0 ≤ m ∧
        ∃ U : Set (ThickenedMapSpace J β (FinFam data K)), IsOpen U ∧ ∃ hU : x ∈ U,
        ∃ Y : Type, ∃ _ : TopologicalSpace Y, ∃ e : ↥U ≃ₜ Y,
          AN.TopologicalSubmersionAt (M := Y) (Z := Coeff (FinFam data (K \ I)))
            (fun y => sectionDiff data I K (e.symm y).val) Set.univ (e ⟨x,hU⟩) d m.toNat

/-- The metric in 9.2.4 is needed for nonempty thickenings. For the empty
family we use the graph presentations of GW03 directly. -/
def TopologyFor (D : GraphMetrics X) (τ : TopologicalSpace (ThickenedMapSpace J β α)) : Prop :=
  (Nonempty ι → ∃ gm : AN.GraphMetric (∀ i, (α i).C) X, τ = thickenedTopology gm) ∧
  ∀ _ : IsEmpty ι, PresentsGromov D J β g n
    (TopologicalSpace.coinduced (emptyEquiv (J := J) (β := β) (α := α)) τ)

/-- Quantify over the target and atlas through the family of indices.
The topology and Chern number are the geometric ones of GW03/05 and GW01.
Existence of stable forgetful maps is on the conclusion side. -/
def RegularityPackage (β : H₂ X) (D : GraphMetrics X) : Prop :=
  (∀ A : Finset Idx, ChartObligations J β (FinFam data A)) ∧
  ∀ c, FirstChernNumber J β c →
  ∀ τ : ∀ A : Finset Idx, TopologicalSpace (ThickenedMapSpace J β (FinFam data A)),
    (∀ A, TopologyFor D (τ A)) →
    (∀ A, OpenOriented (τ A) c) ∧
      ∀ A B : Finset Idx, ∀ h : A ⊆ B, ∃ hs : ForgetStable (data := data) β A B h,
        Projection data A B (τ B) c h hs

end Vertical
end ImplicitAtlas.Full.GW
end
