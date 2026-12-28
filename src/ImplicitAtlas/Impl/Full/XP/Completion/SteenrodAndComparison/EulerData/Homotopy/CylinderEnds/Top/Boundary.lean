import ImplicitAtlas.Specs.Full.SA.CylinderTopComparison
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Basic
import ImplicitAtlas.Impl.Full.HA.ShuffleLeibniz.Basic
import ImplicitAtlas.Impl.Full.HA.StandardShuffleRegression
import ImplicitAtlas.Specs.Full.HA.LocalHomologyProduct
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic
import ImplicitAtlas.Specs.Full.SA.CylinderOrientation
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Boundary.LocalCycle
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Boundary.InteriorPrism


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

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Boundary

open ImplicitAtlas.Specs.Full.SA.CylinderTopComparison (rc)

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

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Boundary
end


/-!
# The relative cycle of the germs of a local section near a chart point

For a compatible orientation identification, the values of the germs of one local section of the
orientation system are represented by a single relative cycle near a point of the regular chart.
-/

open CategoryTheory TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.GA
open scoped TensorProduct
noncomputable section

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Boundary

theorem boundary_germ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {ι : Type} [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d)
    (O : GA.OrientationSystem X R) (e : GA.OrientationIdentification A R O)
    (hCompat : GA.CompatibleIdentification A R O e) (I : Finset ι) (U : Opens X)
    (a : O.openModule.obj U) (x : X) (hx : x ∈ U) (y : A.Regular I)
    (p : GA.Foot A.transitions ∅ I y.val (A.base x)) (w : GA.ObsLine A.lab I R) :
    ∃ (K : KSet (A.Regular I)), y ∈ interior K.1 ∧
      ∃ c : GA.ReliefCycle A I R K,
        ∀ (z : GA.RegularZero A I) (hz : z.base ∈ U) (hzK : z.chart ∈ K.1),
          c.Represents z.chart hzK (e I z.base z.chart z.foot
            (HA.openGerm O.openModule U z.base hz a) w) := by
  have hS : IsOpen {z : GA.RegularZero A I | z.base ∈ U} :=
    U.isOpen.preimage (GA.RegularZero.pr₁ A I).continuous
  have hsec := GA.isPulledBackSection_germ O (fun z : GA.RegularZero A I => z.base) U a
  have hregS := (hCompat.1 I _ hS).1 _ hsec
  have hz₀mem : (⟨x, y, p⟩ : GA.RegularZero A I) ∈ {z : GA.RegularZero A I | z.base ∈ U} := hx
  obtain ⟨K, hyK, hK⟩ := hregS ⟨_, hz₀mem⟩
  obtain ⟨c, hc⟩ := hK w
  exact ⟨K, hyK, c, fun z hz hzK => hc ⟨z, hz⟩ hzK⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Boundary
end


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

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Boundary

open ImplicitAtlas.Specs.Full.SA.CylinderTopComparison (rc gamma)

variable (R : Type) [CommRing R] in
theorem rc_rc {X : Type} [TopologicalSpace X] (x : X) {m n k : ℕ} (h : m = n) (h' : n = k)
    (a : HA.pointH R x m) : rc R x h' (rc R x h a) = rc R x (h.trans h') a := by
  subst h
  subst h'
  rfl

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
  obtain ⟨aV, haV, hcl⟩ := Boundary.exists_local_cycle R V hVo yV m a1'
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
      have h := (localCycle_cl_push R (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, ↥(bdSet A I)))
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

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Boundary
end

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Boundary
theorem boundaryValues : ImplicitAtlas.Specs.Full.SA.CylinderTopComparison.BoundaryValues := boundary_data
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Boundary
