import ImplicitAtlas.Specs.Full.HF.MFNovikovCalculation
import ImplicitAtlas.Impl.Full.HF.ArnoldFlow.FixedPoints

noncomputable section
open scoped Classical Manifold Topology ContDiff
namespace ImplicitAtlas.Full.HF
open FA

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
  (D : DiskChain) (x : X) (H : Hamiltonian M)

/-- The recapping relation is a torsor fibre, not a quotient by the periods.
Choosing a lift of each periodic orbit gives an actual equivalence. -/
def hfCappedOrbitEquiv (hc : CoverStatement M) :
    P_H D H x ≃ Periodic H x × sphereGroup D x := by
  classical
  let T := ((hc D x).2.2).choose
  obtain ⟨ht,_,_,_,_,_,hper⟩ := ((hc D x).2.2).choose_spec
  let lift : Periodic H x × sphereGroup D x → P_H D H x := fun z =>
    ⟨T z.2 (hfLift D x H z.1).val, (hper H z.2 _).mpr z.1.property⟩
  have hrec (z : Periodic H x × sphereGroup D x) :
      Recaps D z.2 (hfLift D x H z.1).val (lift z).val := (ht _ _ _).mp rfl
  have horbit (z : Periodic H x × sphereGroup D x) : hfOrbit D x H (lift z) = z.1 := by
    apply Subtype.ext
    obtain ⟨l,u,v,hp,hq,_⟩ := hrec z
    change (lift z).val.base = z.1.val
    have h₁ : (hfLift D x H z.1).val.base = l := congrArg CappedLoop.base hp
    have h₂ : (lift z).val.base = l := congrArg CappedLoop.base hq
    exact h₂.trans h₁.symm
  refine { toFun := fun p => (hfOrbit D x H p, hfShift D x H hc p)
           invFun := lift
           left_inv := ?_
           right_inv := ?_ }
  · intro p
    apply Subtype.ext
    exact (ht _ _ _).mpr (hfShift_recaps D x H hc p)
  · intro z
    apply Prod.ext
    · exact horbit z
    · apply (hfUniqueShift D x H (lift z) hc).unique (hfShift_recaps D x H hc (lift z))
      rw [horbit]
      exact hrec z

theorem hfPeriodicFinite [FiniteDimensional ℝ E] (F : Flow H) (hreg : Regular F) (hf : FlowStatement M) :
    Finite (Periodic H x) := by
  have hInj : Function.Injective (fun p : Periodic H x => p.val.loop (turn 0)) := by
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
  let f : Periodic H x → ↥(fixedSet F) := fun p =>
    ⟨p.val.loop (turn 0), (((hf H).2.2 F x).2 _).mpr
      ⟨p,rfl,fun q h => hInj h⟩ |>.1⟩
  letI : Fintype ↥(fixedSet F) := (contractibleFixed_finite F hreg).fintype
  letI : Finite ↥(fixedSet F) := Finite.of_fintype _
  exact Finite.of_injective f (fun p q h => hInj (congrArg Subtype.val h))

section Coordinates
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
variable (B : Ordinary.Parameter M) {E' : B.Diagram}
  {A : EquivariantCornerAtlas E'} {o : CornerAtlas.EquivariantCoherentOrientation E' A}
  (c : sphereGroup B.disk x →+ ℤ) (a : sphereGroup B.disk x →+ ℝ)
  (capIso : capChangeGroup X ≃+ sphereGroup B.disk x)
  (V : HF08MFModel (hfCapGrading B.disk x c a capIso) (hfCapGraded B.disk x c a capIso) E' A o)
  (gen : ∀ z, B.P.gen z ≃ P_H B.disk (B.H z) x)

local instance : RingHomInvPair (hfCapRingIso B.disk x c a capIso).symm.toRingHom
    (hfCapRingIso B.disk x c a capIso).toRingHom :=
  RingHomInvPair.of_ringEquiv (hfCapRingIso B.disk x c a capIso).symm
local instance : RingHomInvPair (hfCapRingIso B.disk x c a capIso).toRingHom
    (hfCapRingIso B.disk x c a capIso).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (hfCapRingIso B.disk x c a capIso)

/-- Coordinates of the actual ordinary MF chain module in the free
Novikov module on true periodic orbits. The coefficient is evaluated at
the actual recapping shift relative to hfLift; no chosen permutation or
identification by periods is permitted. -/
structure HF08OrbitCoordinates where
  cover : CoverStatement M
  flow : FlowStatement M
  coordinates : ∀ (v : (EQ.mfResolutionSemiBase V.F).cell 0),
    (V.Ht.obj v).carrier ≃ₛₗ[(hfCapRingIso B.disk x c a capIso).symm.toRingHom]
      HF08GeneratorModule B.disk x c a (B.H (v.toSemiMap.app 0 (topStdSimplex 0)))
  coefficient : ∀ (v : (EQ.mfResolutionSemiBase V.F).cell 0)
    (u : (V.Ht.obj v).carrier) (p : B.P.gen (v.toSemiMap.app 0 (topStdSimplex 0))),
    let z := v.toSemiMap.app 0 (topStdSimplex 0)
    let q := gen z p
    ((coordinates v u) (hfOrbit B.disk x (B.H z) q)).val
      (Multiplicative.ofAdd (hfShift B.disk x (B.H z) cover q)) = (V.carrier v u).val p

end Coordinates
end ImplicitAtlas.Full.HF
end
