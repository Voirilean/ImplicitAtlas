import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Bottom.Germ
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Bottom.Relief
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Bottom.Cycle

/-!
# The values of an orientation identification at and near a boundary point of a regular chart

At a boundary point `y` of the regular chart there is one class `α` on the boundary such that the
value of the identification on the germ of a local section at `y` is `α`, and its values at the interior points `GC (y, μ)` of a
collar `GC` near `y` are `(-1)^m GC_*(α × [γ]_μ)`, `m` the dimension of the boundary.
-/

open CategoryTheory TopologicalSpace Opposite Bundle Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.GA.Impl.ReliefStalk ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.HA.PointHomology
open scoped Manifold ContDiff TensorProduct
noncomputable section

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Bottom

theorem boundary_data (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {ι : Type} [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d)
    (O : GA.OrientationSystem X R) (e : GA.OrientationIdentification A R O)
    (hCompat : GA.CompatibleIdentification A R O e) (I : Finset ι) (U : Opens X)
    (a : O.openModule.obj U) (x : X) (hx : x ∈ U) (y : GA.BoundaryRegular A I)
    (p : GA.Foot A.transitions ∅ I y.val.val (A.base x)) (w : GA.ObsLine A.lab I R)
    (V : Set (GA.BoundaryRegular A I)) (hVo : IsOpen V) (yV : ↥V) (hyV : yV.1 = y)
    (GC : C(↥V × unitInterval, A.Regular I)) (hG0 : ∀ w : ↥V, GC (w, 0) = w.1.1)
    (σ : C(A.Regular I, ℝ)) (τ₁ : ℝ) (hτ : 0 < τ₁)
    (hσG : ∀ (w : ↥V) (s : unitInterval), σ (GC (w, s)) = τ₁ * s.1)
    (hσB : ∀ z ∈ bdSet A I, σ z = 0) (hinj : Function.Injective GC) :
    ∃ (m : ℕ) (hm : GA.regDim A I = m + 1) (W' : Opens (A.Regular I)), y.val ∈ W' ∧
      ∃ (α : HA.pointH R yV m),
        (∀ hjV : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ :
            C(↥V, GA.BoundaryRegular A I)) {yV}ᶜ {y}ᶜ,
          (eqToHom (GA.chartLine_of_bd A I y.val y.property R)).hom
              (e I x y.val p (HA.openGerm O.openModule U x hx a) w) =
            rc R y (show m = GA.regDim A I - 1 by omega)
              (HA.pointMap R yV y m ⟨Subtype.val, continuous_subtype_val⟩ hjV α)) ∧
        (∀ (μ : unitInterval), μ ≠ 0 → μ ≠ 1 → GC (yV, μ) ∈ W' →
          ∀ (x' : X) (hx' : x' ∈ U)
            (p' : GA.Foot A.transitions ∅ I (GC (yV, μ)).val (A.base x'))
            (hnb : (GC (yV, μ)).val ∉ A.charts.bd I),
            ∃ hG : Set.MapsTo GC {(yV, μ)}ᶜ {GC (yV, μ)}ᶜ,
              (eqToHom (GA.chartLine_of_not_bd A I (GC (yV, μ)) hnb R)).hom
                  (e I x' (GC (yV, μ)) p' (HA.openGerm O.openModule U x' hx' a) w) =
                rc R (GC (yV, μ)) (show m+1 = GA.regDim A I by omega)
                  ((-1 : R)^m • HA.pointMap R (yV, μ) (GC (yV, μ)) (m+1) GC hG
                    (HA.pointCross R (HA.Impl.ShuffleLeibniz.relativeShuffleLeibniz R) yV μ m 1
                      (α ⊗ₜ[R] (show HA.pointH R μ 1 from
                        cl R ({μ}ᶜ : Set unitInterval) 1 (gamma R)))))) := by
  obtain ⟨m, hm, χh, hyχ, hχh⟩ := half_chart A I y.val y.property
  obtain ⟨K, hyK, c, hc⟩ := boundary_germ R A O e hCompat I U a x hx y.val p w
  obtain ⟨a1, b1, hd, N, hKN, dN, rfl⟩ := cycle_data R A I K c
  have hrep_y : (mkCycle A I R K a1 b1 hd).Represents y.val (interior_subset hyK)
      (e I x y.val p (HA.openGerm O.openModule U x hx a) w) :=
    hc ⟨x, y.val, p⟩ hx (interior_subset hyK)
  have hα := rep_bd R A I K a1 b1 hd y.val (interior_subset hyK) _ hrep_y y.property
  obtain ⟨a1', b1', dN', hsa, hsb⟩ := shift_data R (bdSet A I) (N : Set (A.Regular I)) m
    (GA.regDim A I) hm a1 b1 dN
  subst hyV
  have hrelB : ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R ({yV.1}ᶜ : Set ↥(bdSet A I)) m a1' :=
    data_relB dN' yV.1 (hKN (interior_subset hyK))
  obtain ⟨aV, haV, hcl⟩ := exists_local_cycle R V hVo yV m a1'
  have hbIsCl : IsClosed (bdSet A I) := (A.charts.bd_closed I).preimage continuous_subtype_val
  obtain ⟨W', hyW', hval⟩ := interior_value R hbIsCl m χh hχh V yV hyχ GC hG0 σ τ₁ hτ hσG hσB
    hinj N (hKN (interior_subset hyK)) a1' b1' dN' aV haV (hcl hrelB)
  refine ⟨m, hm, ⟨interior K.1, isOpen_interior⟩ ⊓ W' ⊓ N,
    ⟨⟨hyK, hyW'⟩, hKN (interior_subset hyK)⟩,
    (show HA.pointH R yV m from cl R ({yV}ᶜ : Set ↥V) m aV), ?_, ?_⟩
  · intro hjV
    have hjα : HA.pointMap R yV yV.1 m ⟨Subtype.val, continuous_subtype_val⟩ hjV
        (show HA.pointH R yV m from cl R ({yV}ᶜ : Set ↥V) m aV) =
        (show HA.pointH R yV.1 m from cl R ({yV.1}ᶜ : Set (GA.BoundaryRegular A I)) m a1') := by
      have hrel : ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R ({yV}ᶜ : Set ↥V) m aV := haV
      have h := (cl_push R (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, ↥(bdSet A I)))
        (A := {yV}ᶜ) (B := {yV.1}ᶜ) (fun q hq h => hq (Subtype.ext h)) m aV hrel).2
      exact h.symm.trans (hcl hrelB)
    rw [hjα, ← hsa yV.1 (by omega), rc_rc]
    exact hα
  · intro μ hμ0 hμ1 hμU x' hx' p' hnb
    obtain ⟨hG', hval'⟩ := hval μ hμ0 hμ1 hμU.1.2
    refine ⟨hG', ?_⟩
    have hrep_y' : (mkCycle A I R K a1 b1 hd).Represents (GC (yV, μ))
        (interior_subset hμU.1.1) (e I x' (GC (yV, μ)) p'
          (HA.openGerm O.openModule U x' hx' a) w) :=
      hc ⟨x', GC (yV, μ), p'⟩ hx' (interior_subset hμU.1.1)
    have hαi := rep_int R A I K a1 b1 hd (GC (yV, μ)) (interior_subset hμU.1.1) _ hrep_y' hnb
    rw [← hval']
    refine hαi.trans ?_
    have e := congrArg (rc R (GC (yV, μ)) (show m+1 = GA.regDim A I by omega))
      (hsb (GC (yV, μ)) hm)
    rw [rc_rc] at e
    exact e

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Bottom
end
