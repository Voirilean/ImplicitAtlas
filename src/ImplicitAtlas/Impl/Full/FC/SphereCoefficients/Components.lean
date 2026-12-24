import ImplicitAtlas.Specs.Full.FC.SphereCoefficients

noncomputable section
open scoped Classical Manifold ContDiff Topology
open CategoryTheory
namespace ImplicitAtlas.Full.FC
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

/-- The actual S² is path connected. -/
theorem globePathConnected : PathConnectedSpace globe := by
  change PathConnectedSpace ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  apply isPathConnected_iff_pathConnectedSpace.mp
  apply isPathConnected_sphere
  · rw [← Module.finrank_eq_rank]
    norm_num
  · norm_num

theorem componentPeriods_le (X : WT.ClosedTarget) (x : X.space) :
    componentPeriods X x ≤ periods X := by
  apply (AddSubgroup.closure_le _).2
  rintro a ⟨f,u,_,rfl⟩
  exact AddSubgroup.subset_closure ⟨f,u,rfl⟩

/-- Each actual sphere lies in a single path component. Taking the
additive supremum of those subgroups gives exactly the locked
global spherical subgroup, including when X is disconnected. -/
theorem periods_eq_iSup (X : WT.ClosedTarget) :
    periods X = ⨆ x : X.space, componentPeriods X x := by
  letI := globePathConnected
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).2
    rintro a ⟨f,u,rfl⟩
    let z₀ : globe := Classical.choice (inferInstance : Nonempty globe)
    have hj (z : globe) : Joined (f z₀) (f z) :=
      ⟨(PathConnectedSpace.joined z₀ z).somePath.map f.continuous⟩
    exact (le_iSup (componentPeriods X) (f z₀)) (AddSubgroup.subset_closure ⟨f,u,hj,rfl⟩)
  · exact iSup_le (componentPeriods_le X)

/-- On a connected manifold all sphere maps lie in the component
of any chosen basepoint. -/
theorem periods_eq_component (X : WT.ClosedTarget) [ConnectedSpace X.space] (x : X.space) :
    periods X = componentPeriods X x := by
  letI : LocPathConnectedSpace X.space :=
    ChartedSpace.locPathConnectedSpace (EuclideanSpace ℝ (Fin X.dim)) X.space
  letI : PathConnectedSpace X.space := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  apply le_antisymm _ (componentPeriods_le X x)
  apply (AddSubgroup.closure_le _).2
  rintro a ⟨f,u,rfl⟩
  exact AddSubgroup.subset_closure ⟨f,u,fun z => PathConnectedSpace.joined x (f z),rfl⟩

def componentToGlobal (X : WT.ClosedTarget) (x : X.space) : componentPeriods X x →+ periods X :=
  AddSubgroup.inclusion (componentPeriods_le X x)

theorem componentToGlobal_injective (X : WT.ClosedTarget) (x : X.space) :
    Function.Injective (componentToGlobal X x) := by
  intro a b h
  exact Subtype.ext (congrArg (fun c : periods X => c.val) h)

theorem periods_map_eq_iSup (X : WT.ClosedTarget) (h : SphereComparisonStatement X)
    (D : HF.DiskChain) :
    (periods X).map (periodToAN X) = ⨆ x : X.space, HF.sphereGroup D x := by
  rw [periods_eq_iSup, AddSubgroup.map_iSup]
  congr 1
  funext x
  exact h.2.2 D x

/-- Actual componentwise comparison to the based Hurewicz group
of HF01. The map is the restriction of the actual WT chain-model
comparison, never an arbitrary group isomorphism. -/
def componentPeriodEquiv (X : WT.ClosedTarget) (h : SphereComparisonStatement X)
    (D : HF.DiskChain) (x : X.space) : componentPeriods X x ≃+ HF.sphereGroup D x := by
  let f : componentPeriods X x →+ HF.sphereGroup D x :=
    { toFun := fun z => ⟨periodToAN X z.val, by
        rw [← h.2.2 D x]
        exact ⟨z.val,z.property,rfl⟩⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ _ _) }
  refine AddEquiv.ofBijective f ⟨?_,?_⟩
  · intro a b he
    exact Subtype.ext (h.2.1.1 (congrArg Subtype.val he))
  · intro a
    let z : GW.H₂ X.space := a.val
    have ha : z ∈ (componentPeriods X x).map (periodToAN X) := by
      rw [h.2.2 D x]
      exact a.property
    obtain ⟨b,hb,he⟩ := ha
    exact ⟨⟨b,hb⟩,Subtype.ext he⟩

/-- Connected case: the full group itself is the based HF01
Hurewicz image, through the same comparison. -/
def connectedPeriodEquiv (X : WT.ClosedTarget) [ConnectedSpace X.space]
    (h : SphereComparisonStatement X) (D : HF.DiskChain) (x : X.space) :
    periods X ≃+ HF.sphereGroup D x :=
  ({ toFun := fun z => ⟨z.val,by have hz := z.property; exact (periods_eq_component X x) ▸ hz⟩
     invFun := componentToGlobal X x
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     map_add' := fun _ _ => rfl } : periods X ≃+ componentPeriods X x).trans
    (componentPeriodEquiv X h D x)

end ImplicitAtlas.Full.FC
end
