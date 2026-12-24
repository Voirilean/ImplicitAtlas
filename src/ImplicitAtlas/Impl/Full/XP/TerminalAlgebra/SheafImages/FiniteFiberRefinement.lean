import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberRefinement.CechMapNaturality
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberRefinement.RefinementIndependence

/-! Pardon, Appendix A.4.1 (remark): the Čech cochain maps induced by coefficient maps and cover
refinements commute with the differential, and two refinements of the same covers agree on
cocycles up to an alternating coboundary (standard prism homotopy). -/

open ImplicitAtlas.Full.HA
open scoped Topology DirectSum
open Classical

noncomputable section
namespace ImplicitAtlas.Full.XP.SheafImages

variable {R X : Type} [CommRing R] [TopologicalSpace X]

/-- Naturality of Čech cochain maps in coefficients and refinements. -/
theorem finiteFiber_cechMap {F G : OpenModule R X} (u : F.Hom G) {V W : OpenCechCover X}
    (r : CoverRefinement V W) (p : ℕ) : CechMapStatement u r p :=
  ImplicitAtlas.Full.HA.FiniteFiberRefinement.CechMapNaturality.cechMap_naturality u r p

/-- Independence of the choice of refinement map on cocycles. -/
theorem finiteFiber_refinement_independence (F : OpenModule R X) :
    RefinementIndependenceStatement F :=
  ImplicitAtlas.Full.HA.FiniteFiberRefinement.RefinementIndependence.refinement_independence F

end ImplicitAtlas.Full.XP.SheafImages
