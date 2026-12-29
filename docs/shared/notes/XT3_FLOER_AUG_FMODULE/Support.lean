import ImplicitAtlas.Specs.Full.FA.FlowCofibration
import ImplicitAtlas.Specs.Full.FA.ResolutionPinning
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.Freeness.Basic

/-! Support and degreewise projectivity of the augmented diagrams (Pardon §7.3). -/
noncomputable section

open CategoryTheory MonoidalCategory
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM
open AugmentedFlow ResolutionPinning

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  {data : AugmentationData A R}

open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.Freeness

/-- The unit condition supplies freeness of each invariant obstruction summand. -/
theorem obsFree {t : FlowTriple P} (oc : ObsCoherent data t) (q : ℤ) :
    Module.Free R ((augObs oc).X q) := by
  refine flagSum_free R (obsDiag oc) ?_ q
  intro s u h n
  exact (proved (A.atlas t u).atlas R (data.units t u) (data.units t u)).2.2.2 Finset.univ n

theorem obsCofibrant {t : FlowTriple P} (oc : ObsCoherent data t) :
    Cofibrant R (augObs oc) := by
  intro q
  haveI := obsFree oc q
  infer_instance

/-- The closure step is essential since support need not be pointwise nonvanishing. -/
theorem suppOfZero (W : FModule (SuperComplex R) P)
    (h : ∀ t, ¬ D.X.Supp t → Limits.IsZero (W.obj t)) :
    ∀ t, W.Supp t → D.X.Supp t :=
  FModule.Supp.minimal W D.X.Supp (fun t hn => by
    by_contra he
    exact hn ⟨(h t he).isInitial⟩)
    (fun t k q hl hr => FModule.Supp.prod t k q hl hr)
    (fun t k h0 hn => FModule.Supp.face t k h0 hn)

theorem finiteStrata (W : FModule (SuperComplex R) P)
    (h : ∀ t, W.Supp t → D.X.Supp t) (t : FlowTriple P) :
    Finite (W.Strata t) := by
  let f : W.Strata t → D.X.Strata t := fun s => ⟨s.val, fun i => h _ (s.property i)⟩
  haveI := D.strataFinite t
  exact Finite.of_injective f (fun _ _ e => Subtype.ext (congrArg (fun s : D.X.Strata t => s.val) e))

theorem shiftedZero {C : SuperComplex R} (k : ℤ) (h : Limits.IsZero C) :
    Limits.IsZero (shiftCx k C) :=
  (SuperComplex.isZero_iff_forall R _).2 fun n =>
    (SuperComplex.isZero_iff_forall R _).1 h (n - k)

end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end
