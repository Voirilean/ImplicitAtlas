import ImplicitAtlas.Specs.Full.HF.ArnoldRankComparison

noncomputable section
open scoped Classical Manifold Topology ContDiff TensorProduct
namespace ImplicitAtlas.Full.HF
open FA MC.Comparison
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

section Algebra
variable {R S : Type} [Ring R] [Ring S] (φ : R ≃+* S)
local instance : RingHomInvPair φ.toRingHom φ.symm.toRingHom := RingHomInvPair.of_ringEquiv φ
local instance : RingHomInvPair φ.symm.toRingHom φ.toRingHom := RingHomInvPair.of_ringEquiv φ.symm
variable {V : Type} [AddCommGroup V] [Module R V] {n : ℕ}

/-- Semilinear coordinates via a genuine ring equivalence can be
returned to ordinary coordinates over the original coefficient ring.
This does not change the ring or any underlying module operation. -/
def hf08_linearizeCoordinates (e : V ≃ₛₗ[φ.toRingHom] (Fin n → S)) :
    V ≃ₗ[R] (Fin n → R) where
  toFun x i := φ.symm (e x i)
  invFun y := e.symm (fun i => φ (y i))
  left_inv x := by
    have h : (fun i => φ (φ.symm (e x i))) = e x := by funext i; simp
    change e.symm (fun i => φ (φ.symm (e x i))) = x
    rw [h, e.symm_apply_apply]
  right_inv y := by
    funext i
    simp
  map_add' x y := by
    funext i
    change φ.symm (e (x+y) i) = φ.symm (e x i) + φ.symm (e y i)
    rw [map_add, Pi.add_apply, map_add]
  map_smul' r x := by
    funext i
    change φ.symm (e (r • x) i) = r * φ.symm (e x i)
    rw [map_smulₛₗ]
    change φ.symm (φ r * e x i) = r * φ.symm (e x i)
    rw [map_mul, φ.symm_apply_apply]

end Algebra

section Quotient
variable {R : Type} [CommRing R] {G : GradedRingStr R} (C : DgModule R G)
theorem hf08_boundaries_eq : hfBoundaries C = cycleBoundaries C.d.toLinearMap C.d_sq := by
  ext z
  exact (mem_cycleBoundaries_iff C.d.toLinearMap C.d_sq z).symm

def hf08_quotientComparison :
    differentialHomology C.d.toLinearMap C.d_sq ≃ₗ[R] HF08VertexHomology C :=
  Submodule.quotEquivOfEq _ _ (hf08_boundaries_eq C).symm

end Quotient

section Flow
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
  {H : Hamiltonian M} (F : Flow H) (x : X) (hf : FlowStatement M)

include F hf in
theorem hf08_periodic_start_injective :
    Function.Injective (fun p : Periodic H x => p.val.loop (turn 0)) := by
  intro p q h
  change p.val.loop (turn 0) = q.val.loop (turn 0) at h
  have he : p.val.loop = q.val.loop :=
    (((hf H).2.2 F x).1 p).trans ((congrArg (flowLoop F) h).trans (((hf H).2.2 F x).1 q).symm)
  apply Subtype.ext
  cases p with
  | mk p hp =>
    cases q with
    | mk q hq =>
      cases p
      cases q
      cases he
      rfl

/-- Without connectivity the orbit starts only in the path component
of the base point. This exact equivalence does not identify all of X
with the base point's component. -/
def hf08_periodic_component_equiv :
    Periodic H x ≃ {y : X // y ∈ fixedSet F ∧ Joined x y} :=
  Equiv.ofBijective
    (fun p => ⟨p.val.loop (turn 0), (((hf H).2.2 F x).2 _).mpr
      ⟨p,rfl,fun q h => hf08_periodic_start_injective F x hf h⟩⟩)
    ⟨fun _ _ h => hf08_periodic_start_injective F x hf (congrArg Subtype.val h), by
      rintro ⟨y, hy⟩
      obtain ⟨p,hp,_⟩ := (((hf H).2.2 F x).2 y).mp hy
      exact ⟨p,Subtype.ext hp⟩⟩

/-- On a connected charted manifold, local path connectedness gives
path connectedness, so the actual periodic-orbit evaluation covers
the entire contractible fixed-point set. -/
def hf08_periodic_fixed_equiv [ConnectedSpace X] :
    Periodic H x ≃ ↥(fixedSet F) := by
  letI : LocPathConnectedSpace X := ChartedSpace.locPathConnectedSpace E X
  letI : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  exact (hf08_periodic_component_equiv F x hf).trans
    { toFun := fun y => ⟨y.val,y.property.1⟩
      invFun := fun y => ⟨y.val,y.property,PathConnectedSpace.joined x y.val⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

include hf in
theorem hf08_periodic_card [ConnectedSpace X] :
    Nat.card (Periodic H x) = (fixedSet F).ncard := by
  exact Nat.card_congr (hf08_periodic_fixed_equiv F x hf)

include hf in
/-- The fixed points and associated null loops depend only on the actual
one-period flow, not arbitrary values of a Flow record outside [0,1]. -/
theorem hf08_fixedSet_flow_eq (F' : Flow H) : fixedSet F = fixedSet F' := by
  have ht : timeOne F = timeOne F' := (hf H).2.1 F F' 1 (by simp)
  have hl : flowLoop F = flowLoop F' := by
    funext y z
    unfold flowLoop
    have h := (AddCircle.equivIco (1 : ℝ) 0 (turn.symm z)).property
    have hi : (AddCircle.equivIco (1 : ℝ) 0 (turn.symm z)).val ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨h.1, by simpa using le_of_lt h.2⟩
    exact congrFun ((hf H).2.1 F F' _ hi) y
  unfold fixedSet
  rw [ht,hl]

end Flow

section Betti
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (X : Type) [TopologicalSpace X]
theorem hf08_betti_eq_mc04 : HF08BettiSum E X = bettiSum X (Module.finrank ℝ E) := by
  unfold HF08BettiSum bettiSum
  symm
  exact Fin.sum_univ_eq_sum_range (fun k => Module.finrank ℚ (VFC.HQ k X)) _
end Betti

end ImplicitAtlas.Full.HF
end
