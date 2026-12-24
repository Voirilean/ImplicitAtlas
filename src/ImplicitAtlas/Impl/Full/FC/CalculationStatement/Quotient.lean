import ImplicitAtlas.Specs.Full.FC.CalculationStatement

noncomputable section
open scoped Classical DirectSum TensorProduct
namespace ImplicitAtlas.Full.FC
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 300000
attribute [local instance] coeffCommRing

variable (X : WT.ClosedTarget) (v : Vertex X) [Fintype (orbits X v)] (l : liftData X v)

local notation "d" => differentialLinear X v l
local notation "T" => TensorProduct ℤ (coeff X) (totalIntegral X)

theorem mem_boundaries_iff (x : LinearMap.ker d) :
    x ∈ boundaries X v l ↔ ∃ y, differential X v l y = x.val := Iff.rfl

theorem image_le_cycles (hd : ∀ c, differential X v l (differential X v l c) = 0) :
    LinearMap.range d ≤ LinearMap.ker d := by
  rintro _ ⟨y,rfl⟩
  exact hd y

theorem boundaries_eq_cycleBoundaries
    (hd : ∀ c, differential X v l (differential X v l c) = 0) :
    boundaries X v l = HF.cycleBoundaries (R := coeff X) (M := chains X v) d hd := by
  ext x
  exact (mem_boundaries_iff X v l x).trans
    (HF.mem_cycleBoundaries_iff (R := coeff X) (M := chains X v) d hd x).symm

/-- Identification with the HF07 quotient uses the very same differential,
not an independently selected square-zero map. -/
def floerH_eq_HF (hd : ∀ c, differential X v l (differential X v l c) = 0) :
    floerH X v l ≃ₗ[coeff X] HF.differentialHomology (R := coeff X) (M := chains X v) d hd :=
  Submodule.quotEquivOfEq _ _ (boundaries_eq_cycleBoundaries X v l hd)

/-- Actual cycle projection characterization. The remaining comparison
must construct a cycle map surjective onto the genuine HA tensor and
identify its kernel precisely with actual MF boundaries. -/
theorem floerH_equiv_iff
    (hd : ∀ c, differential X v l (differential X v l c) = 0) :
    Nonempty (floerH X v l ≃ₗ[coeff X] T) ↔
      ∃ q : LinearMap.ker d →ₗ[coeff X] T,
        Function.Surjective q ∧ ∀ x, q x = 0 ↔ ∃ y, differential X v l y = x.val := by
  constructor
  · rintro ⟨e⟩
    exact (HF.differentialHomology_equiv_iff (R := coeff X) (M := chains X v) (H := T) d hd).mp
      ⟨(floerH_eq_HF X v l hd).symm.trans e⟩
  · intro h
    obtain ⟨e⟩ := (HF.differentialHomology_equiv_iff (R := coeff X) (M := chains X v) (H := T) d hd).mpr h
    exact ⟨(floerH_eq_HF X v l hd).trans e⟩

omit [Fintype (orbits X v)] in
/-- Finiteness is supplied by the genuine geometric lift, not an extra
hypothesis of the theorem. -/
theorem fintype_orbits_of_lift (l : liftData X v) : Nonempty (Fintype (orbits X v)) := by
  letI := orbitFinite X v l
  exact ⟨Fintype.ofFinite _⟩

end ImplicitAtlas.Full.FC
end
