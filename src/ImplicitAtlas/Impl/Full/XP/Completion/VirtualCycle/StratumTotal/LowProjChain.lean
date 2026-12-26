import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.LowProj

/-!
# The comparison with a closed stratum is a cochain map

Pardon, arXiv:1309.2370v6, Proposition 6.2.3: the codimension two terms cancel by the
anticommutation of the coboundary maps, and the resulting cochain map is natural in `K`.
-/

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum TensorProduct Classical

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal

variable {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
variable (hv : ClosedStratumValid SA) (R : Type) [CommRing R] (h : GA.UnitsAt SA.atlas.lab R)
variable (K : KSet X)

variable (t : S) (lam : (SA.orientData.line t).carrier ≃ₗ[ℤ] ℤ)

/-- The coboundary of `v` through the intermediate stratum `u`. -/
def twoStep (r : S) (v : (SA.orientData.line r).carrier) (u : S) :
    (SA.orientData.line t).carrier :=
  if h' : (r ≤ u ∧ SA.baseStrata.dim u = SA.baseStrata.dim r + 1) ∧
      (u ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim u + 1) then
    SA.orientData.coboundary h'.2.1 h'.2.2 (SA.orientData.coboundary h'.1.1 h'.1.2 v)
  else 0

theorem gMap_codim2_term (q : ℤ) (r : S) (hlt : r < t)
    (h1 : ¬ (r ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim r + 1))
    (hd : SA.baseStrata.dim t = SA.baseStrata.dim r + (1+1))
    (γ : HA.flagSum (stratumDiagram SA hv R h K r) q) (v : (SA.orientData.line r).carrier)
    (u : S) (h' : r ≤ u ∧ SA.baseStrata.dim u = SA.baseStrata.dim r + 1) :
    gMap SA hv R h K t lam (q+1)
        (stratumIn SA hv R h K u (q+1) (pushOp SA hv R h K h'.1 1 h'.2 q (q+1) rfl γ ⊗ₜ[R]
          ((1 : R) ⊗ₜ[ℤ] SA.orientData.coboundary h'.1 h'.2 v))) =
      ((lam (twoStep SA t r v u) : ℤ) : R) •
        (- lowBdyOp2 SA hv R h K hlt hd q (q+1) rfl γ) := by
  have hut : u ≠ t := by
    rintro rfl
    exact h1 h'
  by_cases h'' : u ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim u + 1
  · have hult : u < t := lt_of_le_of_ne h''.1 hut
    have e1 : twoStep SA t r v u = SA.orientData.coboundary h''.1 h''.2
        (SA.orientData.coboundary h'.1 h'.2 v) := dif_pos ⟨h', h''⟩
    rw [e1, gMap_cover SA hv R h K t lam u h''.1 h''.2 hult,
      lowBdyOp_pushOp SA hv R h K h'.1 hult hlt h'.2 h''.2 hd]
  · have e0 : twoStep SA t r v u = 0 := dif_neg (fun hc => h'' hc.2)
    rw [e0, map_zero, Int.cast_zero, zero_smul]
    exact gMap_other SA hv R h K t lam u hut h'' _ _

theorem gMap_codim2_sum (hA : CoboundaryAnticommute SA) (q : ℤ) (r : S) (hlt : r < t)
    (h1 : ¬ (r ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim r + 1))
    (hd : SA.baseStrata.dim t = SA.baseStrata.dim r + (1+1))
    (hne : ∃ (J : Finset ι) (x : SA.atlas.charts.space J),
      x ∈ SA.atlas.charts.reg J ∧ SA.chartLevel J x ≤ r)
    (γ : HA.flagSum (stratumDiagram SA hv R h K r) q) (v : (SA.orientData.line r).carrier) :
    (∑ u : S, if h' : r ≤ u ∧ SA.baseStrata.dim u = SA.baseStrata.dim r + 1 then
        gMap SA hv R h K t lam (q+1)
          (stratumIn SA hv R h K u (q+1) (pushOp SA hv R h K h'.1 1 h'.2 q (q+1) rfl γ ⊗ₜ[R]
            ((1 : R) ⊗ₜ[ℤ] SA.orientData.coboundary h'.1 h'.2 v)))
      else 0) =
      ((lam (∑ u : S, twoStep SA t r v u) : ℤ) : R) •
        (- lowBdyOp2 SA hv R h K hlt hd q (q+1) rfl γ) := by
  rw [map_sum, Int.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h' : r ≤ u ∧ SA.baseStrata.dim u = SA.baseStrata.dim r + 1
  · rw [dif_pos h']
    exact gMap_codim2_term SA hv R h K t lam q r hlt h1 hd γ v u h'
  · have e0 : twoStep SA t r v u = 0 := dif_neg (fun hc => h' hc.1)
    rw [dif_neg h', e0, map_zero, Int.cast_zero, zero_smul]

theorem sum_twoStep (hA : CoboundaryAnticommute SA) (r : S)
    (hd : SA.baseStrata.dim t = SA.baseStrata.dim r + (1+1))
    (hne : ∃ (J : Finset ι) (x : SA.atlas.charts.space J),
      x ∈ SA.atlas.charts.reg J ∧ SA.chartLevel J x ≤ r)
    (v : (SA.orientData.line r).carrier) : ∑ u : S, twoStep SA t r v u = 0 :=
  hA r t (by omega) hne v

noncomputable def covSum (q : ℤ) (r : S)
    (γ : HA.flagSum (stratumDiagram SA hv R h K r) q) (v : (SA.orientData.line r).carrier) :=
  (∑ u : S, if h' : r ≤ u ∧ SA.baseStrata.dim u = SA.baseStrata.dim r + 1 then
        gMap SA hv R h K t lam (q+1)
          (stratumIn SA hv R h K u (q+1) (pushOp SA hv R h K h'.1 1 h'.2 q (q+1) rfl γ ⊗ₜ[R]
            ((1 : R) ⊗ₜ[ℤ] SA.orientData.coboundary h'.1 h'.2 v)))
      else 0)

theorem sum_far (q : ℤ) (r : S) (hrt : r ≠ t)
    (h1 : ¬ (r ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim r + 1))
    (h2 : ¬ (r ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim r + (1+1)))
    (γ : HA.flagSum (stratumDiagram SA hv R h K r) q) (v : (SA.orientData.line r).carrier) :
    covSum SA hv R h K t lam q r γ v = 0 := by
  unfold covSum
  refine Finset.sum_eq_zero fun u _ => ?_
  split_ifs with h'
  · by_cases hut : u = t
    · subst hut
      exact absurd h' h1
    refine gMap_other SA hv R h K t lam u hut ?_ _ _
    rintro ⟨c1, c2⟩
    exact h2 ⟨h'.1.trans c1, by omega⟩
  · rfl

theorem sum_empty (q : ℤ) (r : S)
    (hne : ¬ ∃ (J : Finset ι) (x : SA.atlas.charts.space J),
      x ∈ SA.atlas.charts.reg J ∧ SA.chartLevel J x ≤ r)
    (γ : HA.flagSum (stratumDiagram SA hv R h K r) q) (v : (SA.orientData.line r).carrier) :
    covSum SA hv R h K t lam q r γ v = 0 := by
  unfold covSum
  have hγ : γ = 0 := by
    refine flagSum_eq_zero (fun a b _ m y => ?_) q γ
    haveI : IsEmpty ↥(deform (closedAtlas SA hv r) a b) :=
      ⟨fun p => hne ⟨b, p.val.2.2.val, p.property.2.1, p.val.2.2.property⟩⟩
    exact partialRel_eq_zero_of_isEmpty (closedAtlas SA hv r) R a b (closedK SA K r) m y
  refine Finset.sum_eq_zero fun u _ => ?_
  split_ifs with h'
  · rw [hγ, map_zero, TensorProduct.zero_tmul, map_zero, map_zero]
  · rfl

theorem sum_mid (hA : CoboundaryAnticommute SA) (q : ℤ) (r : S) (hlt : r < t)
    (h1 : ¬ (r ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim r + 1))
    (hd : SA.baseStrata.dim t = SA.baseStrata.dim r + (1+1))
    (hne : ∃ (J : Finset ι) (x : SA.atlas.charts.space J),
      x ∈ SA.atlas.charts.reg J ∧ SA.chartLevel J x ≤ r)
    (γ : HA.flagSum (stratumDiagram SA hv R h K r) q) (v : (SA.orientData.line r).carrier) :
    covSum SA hv R h K t lam q r γ v = 0 := by
  unfold covSum
  refine (gMap_codim2_sum SA hv R h K t lam hA q r hlt h1 hd hne γ v).trans ?_
  rw [sum_twoStep SA t hA r hd hne v, map_zero, Int.cast_zero, zero_smul]

set_option maxHeartbeats 6400000 in
theorem sum_cover (hA : CoboundaryAnticommute SA) (q : ℤ) (r : S) (hrt : r ≠ t)
    (h1 : ¬ (r ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim r + 1))
    (γ : HA.flagSum (stratumDiagram SA hv R h K r) q) (v : (SA.orientData.line r).carrier) :
    covSum SA hv R h K t lam q r γ v = 0 := by
  by_cases h2 : r ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim r + (1+1)
  swap
  · exact sum_far SA hv R h K t lam q r hrt h1 h2 γ v
  rcases Classical.em (∃ (J : Finset ι) (x : SA.atlas.charts.space J),
      x ∈ SA.atlas.charts.reg J ∧ SA.chartLevel J x ≤ r) with hne | hne
  · exact sum_mid SA hv R h K t lam hA q r (lt_of_le_of_ne h2.1 hrt) h1 h2.2 hne γ v
  · exact sum_empty SA hv R h K t lam q r hne γ v

set_option maxHeartbeats 6400000 in
theorem gMap_d_other (hA : CoboundaryAnticommute SA) (q : ℤ) (r : S) (hrt : r ≠ t)
    (h1 : ¬ (r ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim r + 1))
    (γ : HA.flagSum (stratumDiagram SA hv R h K r) q) (v : (SA.orientData.line r).carrier) :
    HA.flagD (absDiagram (closedAtlas SA hv t) R h (closedK SA K t)) q
        (gMap SA hv R h K t lam q
          (stratumIn SA hv R h K r q (γ ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] v)))) =
      gMap SA hv R h K t lam (q+1) (stratumD SA hv R h K q
        (stratumIn SA hv R h K r q (γ ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] v)))) := by
  have e1 := gMap_other SA hv R h K t lam r hrt h1 q (γ ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] v))
  have e2 := gMap_stratumD SA hv R h K t lam q r γ v
  have e3 := gMap_other SA hv R h K t lam r hrt h1 (q+1)
    (HA.flagD (stratumDiagram SA hv R h K r) q γ ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] v))
  have e4 := sum_cover SA hv R h K t lam hA q r hrt h1 γ v
  refine (congrArg (HA.flagD (absDiagram (closedAtlas SA hv t) R h (closedK SA K t)) q) e1).trans
    ?_
  refine (LinearMap.map_zero _).trans (Eq.symm (e2.trans ?_))
  refine (congrArg₂ (· + ·) e3 (congrArg (HA.shiftSign R q • ·) e4)).trans ?_
  simp only [smul_zero, add_zero]

theorem gMap_d (hA : CoboundaryAnticommute SA) (q : ℤ) (x : StratumTerm SA hv R h K q) :
    HA.flagD (absDiagram (closedAtlas SA hv t) R h (closedK SA K t)) q
        (gMap SA hv R h K t lam q x) =
      gMap SA hv R h K t lam (q+1) (stratumD SA hv R h K q x) := by
  have key : (HA.flagD (absDiagram (closedAtlas SA hv t) R h (closedK SA K t)) q).comp
        (gMap SA hv R h K t lam q) =
      (gMap SA hv R h K t lam (q+1)).comp (stratumD SA hv R h K q) := by
    refine DirectSum.linearMap_ext R fun r => ?_
    refine line_ext fun γ v => ?_
    simp only [LinearMap.comp_apply]
    by_cases hrt : r = t
    · subst hrt
      exact gMap_d_self SA hv R h K r lam q γ v
    by_cases h1 : r ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim r + 1
    · exact gMap_d_cover SA hv R h K t lam q r h1.1 h1.2 (lt_of_le_of_ne h1.1 hrt) γ v
    exact gMap_d_other SA hv R h K t lam hA q r hrt h1 γ v
  exact LinearMap.congr_fun key x

/-- `gMap` as a cochain map. -/
def gHom (hA : CoboundaryAnticommute SA) :
    stratumTotal SA hv R h K hA ⟶ (virtualAbs (closedAtlas SA hv t) R h).obj (closedK SA K t) where
  f q := ModuleCat.ofHom (gMap SA hv R h K t lam q)
  comm' i j hij := by
    rw [ComplexShape.up_Rel] at hij
    subst hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [stratumTotal_d]
    change (((HA.totalDiagram (absDiagram (closedAtlas SA hv t) R h (closedK SA K t))).d
        i (i+1)).hom) (gMap SA hv R h K t lam i x) =
      gMap SA hv R h K t lam (i+1) (stratumD SA hv R h K i x)
    rw [HA.totalDiagram_d]
    exact gMap_d SA hv R h K t lam hA i x

/-! ## Naturality in the compactum -/

theorem lowBdyOp_res {L : KSet X} (hKL : L.1 ⊆ K.1) {r s : S} (hrs : r < s)
    (hd : SA.baseStrata.dim s = SA.baseStrata.dim r + 1) (q : ℤ)
    (x : HA.flagSum (stratumDiagram SA hv R h K r) q) :
    HA.flagSumMap (absDiagramRes (closedAtlas SA hv s) R h (closedK SA K s) (closedK SA L s)
        (Set.preimage_mono hKL)) q (lowBdyOp SA hv R h K hrs hd q x) =
      lowBdyOp SA hv R h L hrs hd q (HA.flagSumMap (strataRes SA hv R h hKL r) q x) := by
  have hd0 : SA.baseStrata.dim s = SA.baseStrata.dim r + (0+1) := by omega
  rw [lowBdyOp_eq SA hv R h K hrs hd hd0, lowBdyOp_eq SA hv R h L hrs hd hd0]
  refine flagShift_flagSumMap _ _ 0 _ _ (fun I J _ m m' e y => ?_) q q (by omega) x
  change ((partialAbs (closedAtlas SA hv s) R I J).res (closedK SA K s) (closedK SA L s)
      (Set.preimage_mono hKL)).f m'
      (HA.shiftSign R m • ((regradeShift (fun i => ((fixStratumBdy SA hv hrs I J R K).f i).hom)
        (SA.baseStrata.dim r + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
        (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) m (m'+1) (by omega) y,
          (0 : ((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA K s)).X m')) :
        ((boundaryK (closedAtlas SA hv s) R I J).obj (closedK SA K s)).X (m'+1) ×
          ((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA K s)).X m')) =
    HA.shiftSign R m • ((regradeShift (fun i => ((fixStratumBdy SA hv hrs I J R L).f i).hom)
        (SA.baseStrata.dim r + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
        (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) m (m'+1) (by omega)
          (((partialRel (closedAtlas SA hv r) R I J).res (closedK SA K r) (closedK SA L r)
            (Set.preimage_mono hKL)).f m y),
          (0 : ((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA L s)).X m')) :
        ((boundaryK (closedAtlas SA hv s) R I J).obj (closedK SA L s)).X (m'+1) ×
          ((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA L s)).X m')
  rw [map_smul]
  refine congrArg (HA.shiftSign R m • ·) ?_
  rw [ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.partialAbs_res_apply, map_zero]
  refine congrArg (fun z => ((z, 0) :
    ((boundaryK (closedAtlas SA hv s) R I J).obj (closedK SA L s)).X (m'+1) ×
      ((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA L s)).X m')) ?_
  refine regradeShift_natural _ _
    (twistedRestrict (closedAtlas SA hv r) R I J (closedK SA K r) (closedK SA L r)
      (Set.preimage_mono hKL))
    (boundaryRestrict (closedAtlas SA hv s) R I J (closedK SA K s) (closedK SA L s)
      (Set.preimage_mono hKL)) (fun i z => ?_) _ _ _ _ _ y
  exact ConcreteCategory.congr_hom
    (congrArg (fun φ => φ.f i) (fixStratumBdy_res SA hv R hKL hrs I J)) z

theorem gMap_res {L : KSet X} (hKL : L.1 ⊆ K.1) (q : ℤ) (x : StratumTerm SA hv R h K q) :
    HA.flagSumMap (absDiagramRes (closedAtlas SA hv t) R h (closedK SA K t) (closedK SA L t)
        (Set.preimage_mono hKL)) q (gMap SA hv R h K t lam q x) =
      gMap SA hv R h L t lam q (resTerm SA hv R h hKL q x) := by
  have key : (HA.flagSumMap (absDiagramRes (closedAtlas SA hv t) R h (closedK SA K t)
        (closedK SA L t) (Set.preimage_mono hKL)) q).comp (gMap SA hv R h K t lam q) =
      (gMap SA hv R h L t lam q).comp (resTerm SA hv R h hKL q) := by
    refine DirectSum.linearMap_ext R fun r => ?_
    refine line_ext fun γ v => ?_
    change HA.flagSumMap (absDiagramRes (closedAtlas SA hv t) R h (closedK SA K t)
        (closedK SA L t) (Set.preimage_mono hKL)) q (gMap SA hv R h K t lam q
          (stratumIn SA hv R h K r q (γ ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] v)))) =
      gMap SA hv R h L t lam q (resTerm SA hv R h hKL q
        (stratumIn SA hv R h K r q (γ ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] v))))
    rw [resTerm_tmul]
    by_cases hrt : r = t
    · subst hrt
      rw [gMap_self, gMap_self, map_smul]
      refine congrArg _ ?_
      have e := inclDiagramHom_naturality (closedAtlas SA hv r) R h (closedK SA K r)
        (closedK SA L r) (Set.preimage_mono hKL)
      have e' := ConcreteCategory.congr_hom (congrArg (fun φ => φ.f q)
        ((HA.totalMap_comp _ _).symm.trans ((congrArg HA.totalMap e).trans
          (HA.totalMap_comp _ _)))) γ
      exact e'.symm
    by_cases h1 : r ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim r + 1
    · have hlt : r < t := lt_of_le_of_ne h1.1 hrt
      rw [gMap_cover SA hv R h K t lam r h1.1 h1.2 hlt,
        gMap_cover SA hv R h L t lam r h1.1 h1.2 hlt, map_smul, lowBdyOp_res SA hv R h K hKL]
    rw [gMap_other SA hv R h K t lam r hrt h1, gMap_other SA hv R h L t lam r hrt h1, map_zero]
  exact LinearMap.congr_fun key x

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
end
