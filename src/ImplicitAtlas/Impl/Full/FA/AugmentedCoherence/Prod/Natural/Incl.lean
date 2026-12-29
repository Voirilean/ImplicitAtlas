import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Grow
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Post
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]

open StratumTotal
variable {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
  (hv : ClosedStratumValid SA) {s t : S} (hst : s ≤ t)

def inclusion (I J : Finset ι) : Move (baseOf (closedAtlas SA hv s) I J)
    (baseOf (closedAtlas SA hv t) I J) :=
  ⟨inclStratum SA hv I J hst,
    fun p hp hq => hp ((mem_supp_inclStratum SA hv I J hst (fullSupport X) p).1 hq)⟩

theorem push_pcv (k : ℤ) (hk : SA.baseStrata.dim t = SA.baseStrata.dim s + k)
    (I J : Finset ι) (m m' : ℤ) (e : m' = m+k) (p : ℕ)
    (h : SA.baseStrata.dim s + (rank SA.atlas.lab : ℤ) - p = m)
    (h' : SA.baseStrata.dim t + (rank SA.atlas.lab : ℤ) - p = m')
    (x : (partialCx R (closedAtlas SA hv s) I J).X m) :
    pcv R (closedAtlas SA hv t) I J m' p h'
      (pushComp SA hv R (fullSupport X) hst k hk I J m m' e x) =
      (inclusion SA hv hst I J).map R SA.atlas.lab p
        (pcv R (closedAtlas SA hv s) I J m p h x) := by
  subst m m'
  unfold pushComp
  let D := twistedChains (closedAtlas SA hv t) R I J (fullSupport _)
  let C := twistedChains (closedAtlas SA hv s) R I J (fullSupport _)
  let a := HA.regradeIso R (SA.baseStrata.dim s + (rank SA.atlas.lab : ℤ)) C p
  let b := HA.regradeIso R (SA.baseStrata.dim t + (rank SA.atlas.lab : ℤ)) D p
  let u := fixStratum SA hv I J R (fullSupport X) hst
  erw [regradeShift_eq (C := C) (D := D) (fun i => (u.f i).hom)
    (SA.baseStrata.dim s + (rank SA.atlas.lab : ℤ))
    (SA.baseStrata.dim t + (rank SA.atlas.lab : ℤ)) _ _ _ p rfl]
  change fixedVal R SA.atlas.lab Finset.univ _
    (deformChainAct (closedAtlas SA hv t) R I J (fullSupport _)) p
    (b.hom (b.inv ((u.f p).hom (a.hom x)))) = _
  have cb (z : D.X p) : b.hom (b.inv z) = z := Iso.inv_hom_id_apply b z
  rw [cb]
  unfold u fixStratum
  erw [fixedMap_val]

theorem push_self (I J : Finset ι) (m : ℤ) (k : ℤ) (hk : SA.baseStrata.dim s =
    SA.baseStrata.dim s+k) (e : m=m+k) (x : (partialCx R (closedAtlas SA hv s) I J).X m) :
    pushComp SA hv R (fullSupport X) (le_refl s) k hk I J m m e x = x := by
  by_cases h : SA.baseStrata.dim s + (rank SA.atlas.lab : ℤ) < m
  · rw [pcv_zero R (closedAtlas SA hv s) I J m h x,map_zero]
  obtain ⟨p,hp⟩ : ∃ p : ℕ, SA.baseStrata.dim s + (rank SA.atlas.lab : ℤ) - p = m :=
    ⟨(SA.baseStrata.dim s + (rank SA.atlas.lab : ℤ) - m).toNat, by omega⟩
  apply pcv_injective R (closedAtlas SA hv s) I J m p hp
  rw [push_pcv R SA hv (le_refl s) k hk I J m m e p hp hp x]
  exact eq_of_heq (map_heq R (closedAtlas SA hv s) I J rfl rfl
    (inclusion SA hv (le_refl s) I J).f (inclusion SA hv (le_refl s) I J).hf
    (fun _ => HEq.rfl) p _)
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
