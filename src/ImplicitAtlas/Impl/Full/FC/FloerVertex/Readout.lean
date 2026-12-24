import ImplicitAtlas.Specs.Full.FC.FloerVertex

noncomputable section
open scoped Classical Manifold ContDiff Topology
namespace ImplicitAtlas.Full.FC
open FA
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

theorem omegaCharts_apply (X : WT.ClosedTarget) (p : X.space) (y u w : VFC.Rn X.dim) :
    omegaCharts X p y u w = AN.chartTwoForm 𝓘(ℝ,VFC.Rn X.dim) X.space X.toClosed.symp.omega p y u w := rfl

attribute [local instance] VertexComponent.topY VertexComponent.chartY VertexComponent.connectedY
  VertexComponent.topB VertexComponent.topC VertexComponent.normB VertexComponent.realB
  VertexComponent.topHB VertexComponent.normC VertexComponent.realC VertexComponent.topHC
  VertexComponent.chartB VertexComponent.chartC liftData.finiteI

namespace VertexComponent
variable {X : WT.ClosedTarget} {v : Vertex X} {hs : SphereComparisonStatement X}
  (L : VertexComponent X v hs)

/-- The target is translated by the actual sphere class in the
capping torsor, not by an unrelated generator with equal periods. -/
theorem translateCap_actual (q : L.periodicOrbits) (b : L.sphere) :
    HF.Recaps L.B.disk b (L.capSection q).val
      (L.gen L.vertex (L.translateCap q b)).val := by
  have h := L.recaps (Multiplicative.ofAdd (L.capIso.symm b)) L.vertex (L.capGenerator q)
  change HF.Recaps L.B.disk (L.capIso (L.capIso.symm b))
    (L.gen L.vertex (L.capGenerator q)).val (L.gen L.vertex (L.translateCap q b)).val at h
  simpa only [L.capIso.apply_symm_apply,capGenerator,Equiv.apply_symm_apply] using h

/-- (7.7.3) for an actual translate: evaluation of [[E]] on
the very same lamTilde of the saturated MF zero-simplex. -/
theorem componentEntry_image (p q : L.periodicOrbits) (b : L.sphere) :
    (L.componentEntry p q).val (L.sphereInGlobal b) =
      EQ.mfCoefficientAt L.ρ (topStdSimplex 0)
        (mfSource L.mf L.ρ (L.capGenerator p))
        (mfTarget L.mf L.ρ (L.translateCap q b)) := by
  change extendReadout L.sphereInGlobal (L.translateCap q)
    (mfVertexRow L.mf L.ρ (L.capGenerator p)).val (L.sphereInGlobal b) = _
  rw [extendReadout_image _ _ L.sphereInGlobal_injective]
  exact mfVertexRow_apply L.mf L.ρ _ _

/-- A global class not represented in the actual component has
no real recapping action on its orbit: the coefficient is zero. -/
theorem componentEntry_outside (p q : L.periodicOrbits) (b : periods X)
    (hb : b ∉ Set.range L.sphereInGlobal) : (L.componentEntry p q).val b = 0 :=
  extendReadout_outside _ _ _ _ hb

/-- Degree and action shifts are fixed by the true capped bases. -/
theorem capSection_orbit (p : L.periodicOrbits) :
    (L.capSection p).val.base = p.val := rfl

theorem finite_periodicOrbits : Finite L.periodicOrbits :=
  HF.hfPeriodicFinite L.x (L.B.H L.vertex) (L.B.F L.vertex) (L.B.regular L.vertex) L.flow_statement
end VertexComponent

variable (X : WT.ClosedTarget) (v : Vertex X) (l : liftData X v)

include l in theorem orbitFinite : Finite (orbits X v) := by
  letI : ∀ i : l.I, Finite (l.component i).periodicOrbits :=
    fun i => (l.component i).finite_periodicOrbits
  exact Finite.of_injective l.orbitEquiv l.orbitEquiv.injective

theorem countEntry_otherComponent (p q : orbits X v)
    (h : (l.orbitEquiv p).1 ≠ (l.orbitEquiv q).1) :
    countEntry X v l p q = 0 := by
  unfold countEntry
  exact dif_neg h

theorem countEntry_sameComponent (p q : orbits X v)
    (h : (l.orbitEquiv p).1 = (l.orbitEquiv q).1) :
    countEntry X v l p q =
      (l.component (l.orbitEquiv p).1).componentEntry (l.orbitEquiv p).2
        (cast (congrArg (fun i => (l.component i).periodicOrbits) h.symm) (l.orbitEquiv q).2) := by
  unfold countEntry
  exact dif_pos h

/-- The actual finite matrix is linear over the genuine global
Novikov ring. This map is used for the kernel/image construction
of FC03, with no assumed square-zero equation. -/
def differentialLinear [Fintype (orbits X v)] : chains X v →ₗ[coeff X] chains X v where
  toFun := differential X v l
  map_add' := by
    intro c d
    funext q
    simp only [differential_eval,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro r c
    funext q
    simp only [differential_eval,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,Finset.mul_sum]

theorem differential_basis [Fintype (orbits X v)] (p q : orbits X v) :
    differential X v l (fun r => if r = p then 1 else 0) q = countEntry X v l p q := by
  rw [differential_eval]
  rw [Finset.sum_eq_single p]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

end ImplicitAtlas.Full.FC
end
