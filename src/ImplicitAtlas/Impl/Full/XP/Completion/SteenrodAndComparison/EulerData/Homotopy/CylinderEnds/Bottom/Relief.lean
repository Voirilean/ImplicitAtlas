import ImplicitAtlas.Specs.Full.SA.CylinderOrientation
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Bottom.Compare
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Basic

/-!
# Relative cycles of the regular chart and their absolute chains

The chains of a relative cycle near a boundary point, the values it represents at boundary and
interior points, and the rewriting of the degrees.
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

variable (R : Type) [CommRing R]

/-! ### Relative cycles and their absolute chains -/

theorem chainClass_congr (P : ChainComplex (ModuleCat.{0} R) ℕ) (k : ℕ) {b b' : ↥(P.X k)}
    (e : b = b') (h : P.d k ((ComplexShape.down ℕ).next k) b = 0)
    (h' : P.d k ((ComplexShape.down ℕ).next k) b' = 0) :
    GA.chainClass P k b h = GA.chainClass P k b' h' := by
  subst e
  rfl

section Cycles

variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} (A : GA.Atlas X ι d) (I : Finset ι)

theorem cycle_data (K : KSet (A.Regular I)) (c : ReliefCycle A I R K) :
    ∃ (a : singularChain R ↥(bdSet A I) (regDim A I - 1))
      (b : singularChain R (A.Regular I) (regDim A I)) (h : Data (regDim A I) K.1 a b)
      (N : Opens (A.Regular I)), K.1 ⊆ (N : Set (A.Regular I)) ∧
      Data (regDim A I) (N : Set (A.Regular I)) a b ∧ c = mkCycle A I R K a b h := by
  obtain ⟨bdC, chn, hclosed, hbdry⟩ := c
  obtain ⟨a₀, rfl⟩ := pr_surj (R := R) (reliefBdSet A I K)ᶜ (regDim A I - 1) bdC
  obtain ⟨b₀, rfl⟩ := pr_surj (R := R) (K.1ᶜ : Set (A.Regular I)) (regDim A I) chn
  have h2 : dd (regDim A I) b₀ + push R (regDim A I - 1) (jB (bdSet A I)) a₀ ∈
      supp R (K.1ᶜ : Set (A.Regular I)) (regDim A I - 1) := by
    have e1 : (singularPair R K.1ᶜ).d (regDim A I) (regDim A I - 1)
        (pr R K.1ᶜ (regDim A I) b₀) = pr R K.1ᶜ (regDim A I - 1) (dd (regDim A I) b₀) :=
      ConcreteCategory.congr_hom
        ((singularPairProj R K.1ᶜ).comm (regDim A I) (regDim A I - 1)) b₀
    have e2 := pairMap_pr R (reliefBdSet A I K)ᶜ K.1ᶜ (bdSetIncl A I) (fun _ hy => hy)
      (regDim A I - 1) a₀
    rw [e1, e2, eq_neg_iff_add_eq_zero, ← map_add, pr_eq_zero] at hbdry
    exact hbdry
  have h1 : ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R
      (Subtype.val ⁻¹' K.1ᶜ : Set ↥(bdSet A I)) (regDim A I - 1) a₀ := hclosed
  obtain ⟨C₁, hC₁, hC₁c, h1C⟩ := compact_rel h1
  obtain ⟨C₂, hC₂, hC₂c, h2C⟩ := compact_supp h2
  let N : Opens (A.Regular I) := ⟨(Subtype.val '' C₁ ∪ C₂)ᶜ,
    ((hC₁c.image continuous_subtype_val).union hC₂c).isClosed.isOpen_compl⟩
  have hKN : K.1 ⊆ (N : Set (A.Regular I)) := by
    intro x hx hmem
    rcases hmem with ⟨w, hw, rfl⟩ | hmem
    · exact hC₁ hw hx
    · exact hC₂ hmem hx
  have dN : Data (regDim A I) (N : Set (A.Regular I)) a₀ b₀ := by
    have hc : (N : Set (A.Regular I))ᶜ = Subtype.val '' C₁ ∪ C₂ := compl_compl _
    refine ⟨rel_mono (fun w hw => ?_) h1C, supp_mono (fun x hx => ?_) _ h2C⟩
    · show w.1 ∈ (N : Set (A.Regular I))ᶜ
      rw [hc]
      exact Or.inl ⟨w, hw, rfl⟩
    · rw [hc]
      exact Or.inr hx
  exact ⟨a₀, b₀, ⟨h1, h2⟩, N, hKN, dN, rfl⟩

theorem rep_bd (K : KSet (A.Regular I)) (a : singularChain R ↥(bdSet A I) (regDim A I - 1))
    (b : singularChain R (A.Regular I) (regDim A I)) (h : Data (regDim A I) K.1 a b)
    (z : A.Regular I) (hz : z ∈ K.1) (v : chartLine A I z R)
    (hv : (mkCycle A I R K a b h).Represents z hz v) (hb : z.val ∈ A.charts.bd I) :
    (eqToHom (chartLine_of_bd A I z hb R)).hom v =
      cl R ({⟨z, hb⟩}ᶜ : Set (BoundaryRegular A I)) (regDim A I - 1) a := by
  unfold ReliefCycle.Represents at hv
  rw [dif_pos hb] at hv
  have r : ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R
      ({⟨z, hb⟩}ᶜ : Set (BoundaryRegular A I)) (regDim A I - 1) a :=
    data_relB h ⟨z, hb⟩ hz
  have e : (mkCycle A I R K a b h).pointBdChain z hb hz =
      pr R ({⟨z, hb⟩}ᶜ : Set (BoundaryRegular A I)) (regDim A I - 1) a := by
    refine (pairMap_pr R (reliefBdSet A I K)ᶜ ({⟨z, hb⟩} : Set (BoundaryRegular A I))ᶜ
      (bdSetIdent A I) (mapsTo_bd_singleton z hb hz) (regDim A I - 1) a).trans ?_
    exact congrArg (pr R ({⟨z, hb⟩}ᶜ : Set (BoundaryRegular A I)) (regDim A I - 1))
      (push_id (R := R) (X := BoundaryRegular A I) (regDim A I - 1) a)
  obtain ⟨hc, hv⟩ := hv
  rw [hv, cl_of r]
  exact chainClass_congr R _ _ e _ _

theorem rep_int (K : KSet (A.Regular I)) (a : singularChain R ↥(bdSet A I) (regDim A I - 1))
    (b : singularChain R (A.Regular I) (regDim A I)) (h : Data (regDim A I) K.1 a b)
    (z : A.Regular I) (hz : z ∈ K.1) (v : chartLine A I z R)
    (hv : (mkCycle A I R K a b h).Represents z hz v) (hb : z.val ∉ A.charts.bd I) :
    (eqToHom (chartLine_of_not_bd A I z hb R)).hom v =
      cl R ({z}ᶜ : Set (A.Regular I)) (regDim A I) b := by
  unfold ReliefCycle.Represents at hv
  rw [dif_neg hb] at hv
  have r : ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R ({z}ᶜ : Set (A.Regular I))
      (regDim A I) b := data_relI h z hz hb
  have e : (mkCycle A I R K a b h).pointChain z hz =
      pr R ({z}ᶜ : Set (A.Regular I)) (regDim A I) b := by
    refine (pairMap_pr R K.1ᶜ ({z}ᶜ : Set (A.Regular I)) (ContinuousMap.id (A.Regular I))
      (mapsTo_compl_singleton z hz) (regDim A I) b).trans ?_
    exact congrArg (pr R ({z}ᶜ : Set (A.Regular I)) (regDim A I))
      (push_id (R := R) (regDim A I) b)
  obtain ⟨hc, hv⟩ := hv
  rw [hv, cl_of r]
  exact chainClass_congr R _ _ e _ _

end Cycles

/-- Rewriting the degrees of the two parts of a relative cycle as `m` and `m + 1`. -/
theorem shift_data {M : Type} [TopologicalSpace M] (Bd : Set M) (N : Set M) (m n' : ℕ)
    (hn : n' = m+1) (a : singularChain R ↥Bd (n'-1)) (b : singularChain R M n')
    (h : Data n' N a b) :
    ∃ (a' : singularChain R ↥Bd m) (b' : singularChain R M (m+1)), Data (m+1) N a' b' ∧
      (∀ (x : ↥Bd) (hm : n' - 1 = m),
        rc R x hm (show HA.pointH R x (n'-1) from cl R ({x}ᶜ : Set ↥Bd) (n'-1) a) =
          (show HA.pointH R x m from cl R ({x}ᶜ : Set ↥Bd) m a')) ∧
      (∀ (z : M) (hm : n' = m+1),
        rc R z hm (show HA.pointH R z n' from cl R ({z}ᶜ : Set M) n' b) =
          (show HA.pointH R z (m+1) from cl R ({z}ᶜ : Set M) (m+1) b')) := by
  subst hn
  exact ⟨a, b, h, fun _ _ => rfl, fun _ _ => rfl⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Bottom
end
