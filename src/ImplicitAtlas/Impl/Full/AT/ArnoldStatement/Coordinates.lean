import ImplicitAtlas.Specs.Full.AT.ArnoldStatement
import ImplicitAtlas.Impl.Full.AT.HamiltonEquation.Basic
import ImplicitAtlas.Impl.Full.AT.ClosedSymplecticForm.Support

noncomputable section
open scoped Classical Manifold ContDiff Topology
namespace ImplicitAtlas.Full.AT
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

section Time
variable {X : Type} (H : ℝ → X → ℝ)

/-- A time-periodic lift is invariant under every integer shift,
including negative shifts. -/
theorem at_int_period (hp : ∀ t x, H (t+1) x = H t x) (n : ℤ) :
    ∀ t x, H (t+n) x = H t x := by
  apply Int.induction_on (p := fun n : ℤ => ∀ t x, H (t+n) x = H t x) n
  · intro t x
    simp
  · intro i ih t x
    push_cast
    rw [show t + ((i:ℝ)+1) = (t+i)+1 by ring, hp]
    simpa only [Int.cast_natCast] using ih t x
  · intro i ih t x
    simp only [Int.cast_neg, Int.cast_natCast] at ih
    push_cast
    have h := hp (t + -(i:ℝ) - 1) x
    rw [show t + -(i:ℝ) - 1 + 1 = t + -(i:ℝ) by ring] at h
    calc
      H (t + (-(i:ℝ)-1)) x = H (t + -(i:ℝ) - 1) x := by congr 1 <;> ring
      _ = H (t + -(i:ℝ)) x := h.symm
      _ = H t x := ih t x

/-- The negative Hamiltonian descended to the actual time circle. -/
def at_circleHamiltonian (x : X) (t : AN.FloerTime) : ℝ :=
  -H (AddCircle.equivIco (1 : ℝ) 0 t).val x

theorem at_circleHamiltonian_lift (hp : ∀ t x, H (t+1) x = H t x) (t : ℝ) (x : X) :
    at_circleHamiltonian H x (t : AN.FloerTime) = -H t x := by
  let r := (AddCircle.equivIco (1 : ℝ) 0 (t : AN.FloerTime)).val
  have hq : (r : AN.FloerTime) = (t : AN.FloerTime) :=
    (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (t : AN.FloerTime)
  have hz : ((r-t : ℝ) : AN.FloerTime) = 0 := by
    rw [AddCircle.coe_sub,hq,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp hz
  have hr : r = t+(n:ℝ) := by
    simp only [zsmul_eq_mul, mul_one] at hn
    linarith
  change -H r x = -H t x
  rw [hr,at_int_period H hp n]

end Time

section Match
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X]
  (form : LocalTwoForm E X) (H : ℝ → X → ℝ)
  {M : GW.ClosedSymplectic E X} (K : HF.Hamiltonian M)

/-- Actual sign conversion, on the same tangent bilinear form.
No arbitrary vector field equality is assumed. -/
theorem at_matchingField (hform : ArnoldFormMatch E form M)
    (hK : ArnoldHamiltonianMatch E H K) (t : ℝ) (x : X) (v : E) :
    form x (chartAt E x x) (AN.hamiltonianField M.symp (fun y => K.value y (t : AN.FloerTime)) x) v =
      -(fderiv ℝ (fun z => H t ((chartAt E x).symm z)) (chartAt E x x) v) := by
  rw [← hform.1 x, AN.hamiltonianField_spec]
  have hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞
      (fun y : X => K.value y (t : AN.FloerTime)) :=
    K.smooth.comp (contMDiff_id.prod_mk contMDiff_const)
  have hd : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ)
      (fun y : X => K.value y (t : AN.FloerTime)) x :=
    hs.contMDiffAt.mdifferentiableAt (by simp)
  simp only [mfderiv, hd, if_true, writtenInExtChartAt, extChartAt, Function.comp_def, mfld_simps, fderivWithin_univ]
  rw [show (fun z : E => K.value ((chartAt E x).symm z) (t : AN.FloerTime)) =
    fun z => -H t ((chartAt E x).symm z) from funext (fun z => hK t _)]
  simp only [fderiv_neg]
  rfl

/-- An AT solution has exactly the HF vector field at every time
in the chart centred at its actual position. -/
theorem at_centered_velocity (hsymp : symplecticInCharts E form)
    (hform : ArnoldFormMatch E form M) (hK : ArnoldHamiltonianMatch E H K)
    {flow : ℝ → X → X} (hf : solvesHamilton E form H flow) (t : ℝ) (x : X) :
    HasDerivAt (fun s : ℝ => chartAt E (flow t x) (flow s x))
      (AN.hamiltonianField M.symp (fun y => K.value y (t : AN.FloerTime)) (flow t x)) t := by
  let p := flow t x
  have hp : p ∈ (chartAt E p).source := mem_chart_source E p
  obtain ⟨v,hv,hcon⟩ := hf.2.2 t x p hp
  have he := hamiltonVectorUnique E (H := H) hsymp t p ((chartAt E p).map_source hp)
    hcon (at_matchingField form H K hform hK t p)
  simpa only [he] using hv

/-- The same trajectory is an intrinsic AN/HF ODE solution.
This does not change the sign by reversing time. -/
theorem at_solves_intrinsic (hsymp : symplecticInCharts E form)
    (hform : ArnoldFormMatch E form M) (hK : ArnoldHamiltonianMatch E H K)
    {flow : ℝ → X → X} (hf : solvesHamilton E form H flow) (t : ℝ) (x : X) :
    AN.IsFloerSolutionAt M.symp K.value (fun s => flow s x) t := by
  have hv := at_centered_velocity form H K hsymp hform hK hf t x
  have hc : Continuous (fun s : ℝ => flow s x) := (solvesHamilton.hamiltonCurve E form H hf x).1
  have hd : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun s => flow s x) t := by
    rw [mdifferentiableAt_iff]
    exact ⟨hc.continuousAt, by
      simpa [writtenInExtChartAt, extChartAt, Function.comp_def] using hv.differentiableAt.differentiableWithinAt⟩
  refine ⟨hd,?_⟩
  change (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun s => flow s x) t : ℝ →L[ℝ] E) (1 : ℝ) = _
  simp [mfderiv,hd,writtenInExtChartAt,extChartAt, Function.comp_def,hv.hasFDerivAt.fderiv]
  change (1 : ℝ) • AN.hamiltonianField M.symp (fun y => K.value y (t : AN.FloerTime)) (flow t x) = _
  exact one_smul _ _

end Match
end ImplicitAtlas.Full.AT
end
