import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.AfterBridge
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.DenseInverse
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.DropSmooth
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.LiftOrdinary
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.SmoothCollar

noncomputable section
open scoped Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

open ImplicitAtlas.Full.DM.Impl.TerminalAnalysis
variable {g n : ℕ} (h : stableRange g n)

theorem add_all :
    @Continuous _ _ (pointedTopology g n) (WT.dmTopology g (n+1)) (forgetLast h).symm := by
  have h' : stableRange g (n+1) := by unfold stableRange at h ⊢;omega
  letI := WT.dmTopology g (n+1)
  refine add_continuous h (versal_cover _ _ h) (versal_cover _ _ h')
    (all_changes g n 0 1 h h') ?_
  intro P hp b x _
  have hc : Continuous ((forgetLast h).symm ∘ P.total) := by
    refine continuous_of_within_dense
      (coarse_closed_neighbourhood h' (versal_cover _ _ h')) (dense_ordinary h P hp.1) ?_
    intro z
    obtain ⟨u,y,rfl⟩ := total_rep P z
    by_cases hy : y ∈ (P.obj u).val.curve.nodes ∪ range (P.obj u).val.mark
    · exact all_special g n h P hp u y hy
    exact (Label.add_regular h (forgetLast h) (forgetLast_apply h) (versal_cover _ _ h')
      (fun Q hq => all_changes g n 0 1 h h' P Q hp hq) u y
      (fun hn => hy (.inl hn)) (fun hm => hy (.inr hm))).continuousWithinAt
  exact hc.continuousAt

theorem forget_smooth :
    letI := WT.dmTopology g (n+1)
    letI := pointedTopology g n
    ∀ x ∈ smoothClasses g (n+1), ContinuousAt (forgetLast h) x := by
  letI := WT.dmTopology g (n+1)
  letI := pointedTopology g n
  have h' : stableRange g (n+1) := by unfold stableRange at h ⊢;omega
  intro x hx
  obtain ⟨Q,hQ,b,rfl⟩ := versal_cover _ _ h' x
  have hc := drop_in_family h Q hQ.1 b ((Bridge.smooth_at_class _).mp hx)
  intro U hu
  have hU : (forgetLast h ∘ Q.base) ⁻¹' U ∈ 𝓝 b := hc hu
  change (forgetLast h) ⁻¹' U ∈ 𝓝 (Q.base b)
  exact mem_of_superset ((versalBase_isOpenMap g (n+1) Q hQ).image_mem_nhds hU)
    (by rintro _ ⟨y,hy,rfl⟩;exact hy)

theorem forget_all :
    @Continuous _ _ (WT.dmTopology g (n+1)) (pointedTopology g n) (forgetLast h) := by
  letI := WT.dmTopology g (n+1)
  letI := pointedTopology g n
  have h' : stableRange g (n+1) := by unfold stableRange at h ⊢;omega
  haveI := (separated_all _ _ h').1
  exact inverse_of_dense (forgetLast h).symm (add_all h) (smoothClasses g (n+1))
    (local_pointed (versal_cover _ _ h)) (dense_classes h' (versal_cover _ _ h'))
    (dense_lift h (versal_cover _ _ h)) (Bridge.smooth_collar h') (forget_smooth h)

def universalHomeo :
    letI := WT.dmTopology g (n+1)
    letI := pointedTopology g n
    StableClasses g (n+1) ≃ₜ PointedClasses g n :=
  letI := WT.dmTopology g (n+1)
  letI := pointedTopology g n
  ⟨forgetLast h,forget_all h,add_all h⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
