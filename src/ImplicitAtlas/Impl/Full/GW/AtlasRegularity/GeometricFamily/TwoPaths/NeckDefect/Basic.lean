import ImplicitAtlas.Specs.Full.GW.AtlasFamilyNeck
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.SmoothCoeff
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Linearization.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Commutator.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Multipliers.Basic

noncomputable section
open scoped ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyNeck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open AN EL Filter Topology Set MeasureTheory

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Basic

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

variable {I : Context} {g : G I} {w : W g}

theorem piece_zero {ι : Type} [Fintype ι] {r : CylinderRegion} {k : ℕ} {δ t : ℝ}
    {f : PlaneCoord → ι → ℝ} (h : HasPieceNormSq r 0 k δ 0 f t)
    (hf : ∀ y ∈ r.strip, f y = 0) : t = 0 := by
  obtain ⟨G,hG,_,ht⟩ := h
  have hf₀ : f =ᵐ[volume.restrict r.strip] (fun _ => (0 : ι → ℝ)) :=
    (ae_restrict_mem r.isOpen_strip.measurableSet).mono hf
  have h₀ : HasCovJet r.strip 0 k (fun _ => (0 : ι → ℝ)) 0 := by
    have he : (fun w : List (Fin 2) => if w = [] then fun _ : PlaneCoord => (0 : ι → ℝ) else 0) = 0 := by
      funext w
      split <;> rfl
    have hconst := hasCovJet_const (k := k) r.isOpen_strip (0 : ι → ℝ)
    rwa [he] at hconst
  have hall : ∀ᵐ y ∂(volume.restrict r.period), ∀ u : List (Fin 2), u.length ≤ k → G u y = 0 := by
    apply ae_restrict_period_of_ae_restrict_strip
    rw [ae_all_iff]
    intro u
    by_cases hu : u.length ≤ k
    · exact (HasCovJet.ae_unique r.isOpen_strip hf₀ hG h₀ u hu).mono fun y hy _ => hy
    · exact Eventually.of_forall fun y hle => (hu hle).elim
  rw [ht, show frameNormSq (0 : ι → ℝ) = 0 by simp [frameNormSq], zero_add]
  unfold weightedIntegral
  apply integral_eq_zero_of_ae
  filter_upwards [hall, ae_restrict_period_of_ae_restrict_strip hf₀] with y hy hy₀
  apply mul_eq_zero_of_left
  apply Finset.sum_eq_zero
  intro j hj
  cases j with
  | zero => simp [pieceJets, hy₀, frameNormSq]
  | succ j =>
    have hw : ∀ u : Fin (j+1) → Fin 2, G (List.ofFn u) y = 0 :=
      fun u => hy _ (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    simp only [pieceJets, covTensorNormSq, hw]
    simp [frameNormSq]

theorem ends_zero {ι : Type} [Fintype ι] {k : ℕ} {δ t : ℝ}
    {f : Bool → PlaneCoord → ι → ℝ} (h : CylSq false k δ 0 f 0 t)
    (hf : ∀ b y, 0 < y 1 → f b y = 0) : t = 0 := by
  unfold CylSq at h
  simp only [↓reduceIte] at h
  obtain ⟨x,z,hx,hz,rfl⟩ := h
  rw [piece_zero hx.2.2.2 (hf true), piece_zero hz.2.2.2 (hf false), add_zero]

theorem end_identity (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) {j : Fin g.D.N}
    (ha : p.1 j = 0) (b : Bool) (y : PlaneCoord) (hy : 0 < y 1) :
    g.u p (g.c.endPt p j b y) = g.u 0 (g.c.endPt 0 j b y) := by
  have hp₀ : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y ⟨hy.le, Or.inl ha⟩
  have h₀ := ((hg.2.2.2.2.1.2.2 0 hp₀).2.2.2 j).2 b y ⟨hy.le, Or.inl rfl⟩
  rw [h.1, h₀.1, flat_eq_old_left (Or.inl ha), flat_eq_old_left (p := 0) (Or.inl rfl)]


/-- Exact cancellation at every unsmoothed node, even in a partially smoothed family. -/
theorem unsmoothed (hg : g.Good) (hw : w.Good) {R : Fin g.D.N → AtlasFamilyNeck.Coeff I}
    (hR : Formula w R) :
    ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ j, p.1 j = 0 →
      ∀ (ξ : (w.f 0).X) (η : (w.f p).H), (w.f 0).D ξ = w.back p η →
      ∀ b y, 0 < y 1 →
        g.neckForm p (w.form p ((w.f p).D (w.forward p ξ) - η)) j b y = 0 := by
  have hΩ : g.D.Ω ∈ 𝓝 (0 : g.D.P) :=
    hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1.mem_nhds hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  filter_upwards [hΩ, hw.2.2.2.2.2, hR.2] with p hp hW hD
  intro j ha ξ η he b y hy
  have hu := end_identity hg hp ha b
  have hpull := (hW.2.2.2.2 η).2 j b y hy.le
  have hpt : ∀ x v, g.tube.pt x x v = v :=
    fun x v => (hg.2.2.2.1.2.2.2.2.2.1 x).2.2.2 v
  simp only [ha, ne_eq, not_true_eq_false, false_and, ↓reduceIte, hu y hy, hpt] at hpull
  have hf : g.neckField p (w.fld p (w.forward p ξ)) j b =ᶠ[𝓝 y]
      g.neckField 0 (w.fld 0 ξ) j b := by
    have hpos : ∀ᶠ z : PlaneCoord in 𝓝 y, 0 < z 1 :=
      (isOpen_lt continuous_const (ContinuousLinearMap.continuous (EuclideanSpace.proj 1))).mem_nhds hy
    filter_upwards [hpos] with z hz
    have hins := ((hW.2.2.2.1 ξ).2.2 j).2 b z ⟨hz.le, Or.inl ha⟩
    simp only [ha, ↓reduceIte, plane_eta] at hins
    unfold G.neckField G.anchored
    rw [hins, hu z hz]
  have hx : position g p j b = position g 0 j b := by
    funext z
    exact (flat_eq_old_left (p := p) (j := j) (b := b) (q := (z 1, z 0)) (Or.inl ha)).trans
      (flat_eq_old_left (p := 0) (Or.inl rfl)).symm
  have hDp := (hD (w.forward p ξ) j b y ⟨hy, Or.inl ha⟩).2
  have hDz := (hR.2.self_of_nhds ξ j b y ⟨hy, Or.inl rfl⟩).2
  dsimp only at hDp hDz
  rw [hf.eq_of_nhds, hf.fderiv_eq, hx, ← hDz, he] at hDp
  funext i
  have hi := congrFun hDp i
  unfold G.neckForm G.anchored at hi ⊢
  rw [hpull, hu y hy] at hi
  simp only [map_sub, Pi.sub_apply, hu y hy, hi, sub_self, Pi.zero_apply]

/-- Weighted end estimates are summed before converting to the input norm.
No loss depending on the number or pattern of smoothed nodes occurs. -/
theorem reduce (hL : Linearization) (hC : Commutator) (hM : Multipliers) :
    AtlasFamilyTwoPaths.NeckDefectLimit := by
  intro I g w σ hg hw hi hB A hA ε hε
  obtain ⟨R,hR⟩ := hL I g w σ hg hw hi hB
  obtain ⟨C,hCpos,hComm⟩ := hC I g w σ hg hw hi hB R hR
  obtain ⟨B,hBpos,hops⟩ := hB
  let L := ‖A‖ * B + 1
  have hLpos : 0 < L := by unfold L; positivity
  let τ := ε / L ^ 2
  have hτ : 0 < τ := div_pos hε (sq_pos_of_pos hLpos)
  have hW₀ : w.SpacesAt 0 := hw.2.2.2.2.2.self_of_nhds.1
  filter_upwards [hops,hComm,hM I g hg C hCpos τ hτ,unsmoothed hg hw hR] with p hop hcomm hm hend
  intro η t ht
  let ξ := A (w.back p η)
  have hξ : (w.f 0).D ξ = w.back p η := hA.1 _
  obtain ⟨_,a,r,ha,hr,he⟩ := hW₀.2.2.1 ξ
  have hsum : ∑ j, r j ≤ ‖ξ‖ ^ 2 := by
    rw [he]
    exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun i _ => compactSq_nonneg (ha i)))
  have hnorm : ‖ξ‖ ≤ L * ‖η‖ := by
    calc
      ‖ξ‖ ≤ ‖A‖ * ‖w.back p η‖ := A.le_opNorm _
      _ ≤ ‖A‖ * (B * ‖η‖) := mul_le_mul_of_nonneg_left
        ((w.back p).le_opNorm η |>.trans (mul_le_mul_of_nonneg_right hop.1 (norm_nonneg _)))
        (norm_nonneg _)
      _ ≤ L * ‖η‖ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
  have hj : ∀ j, t j ≤ τ * r j := by
    intro j
    by_cases h : p.1 j = 0
    · have htj := ht j
      rw [h] at htj
      rw [ends_zero htj (hend j h ξ η hξ)]
      exact mul_nonneg hτ.le (cylSq_zero_nonneg (hr j))
    · obtain ⟨M,K,hMK,heq⟩ := hcomm j h
      exact hm j h M K hMK _ _ _ _ _ (hr j) (ht j) (heq ξ η hξ)
  calc
    ∑ j, t j ≤ ∑ j, τ * r j := Finset.sum_le_sum fun j _ => hj j
    _ = τ * ∑ j, r j := (Finset.mul_sum ..).symm
    _ ≤ τ * (L * ‖η‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (hsum.trans (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)) hτ.le
    _ = ε * ‖η‖ ^ 2 := by
      unfold τ; rw [mul_pow, ← mul_assoc, div_mul_cancel₀ ε (ne_of_gt (sq_pos_of_pos hLpos))]

theorem proved : AtlasFamilyTwoPaths.NeckDefectLimit :=
  reduce
    (@ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Linearization.Basic.proved)
    (@ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Commutator.Basic.proved)
    (@ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Multipliers.Basic.proved)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Basic
end
