import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.CylinderStokes
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.DiskContract
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SimplexEquiv

/-!
# Homology Equivalences for `stdStripChain`

1. `strip_subdiv_relBoundaries`: horizontal splitting `[a, b] = [a, c] ∪ [c, b]`.
2. `strip_reparam_relBoundaries`: `s`-reparametrization `(t, ρ) ↦ (t, ψ ρ)`.
3. `strip_homotopy_relBoundaries`: `2π`-periodic homotopy fixing `s = a` and `s = b`.
4. `ev_zero_of_mem_relBoundaries`: `ev (valX M gX) (Sp X 2 m (toQ 2 c)) = 0` eventually.
-/

noncomputable section

open scoped Classical Topology Manifold ContDiff
open Filter Set

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.StripHomology

open ImplicitAtlas.Full ImplicitAtlas.Full.AN.SingHom VFC
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassHomotopy.Basic
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Target
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Chains
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Basic
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.DiskContract
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SimplexEquiv
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.SphereModel
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.StripChains
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.CylinderStokes

section Helpers
variable {Y Z W : Type} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]

/-- The unique point of `stdSimplex ℝ (Fin 1)`. -/
def pt0 : stdSimplex ℝ (Fin 1) :=
  ⟨fun _ => 1, ⟨fun _ => zero_le_one, by simp⟩⟩

theorem boundaryPos_pushChain (f : C(Y, Z)) (n : ℕ) (c : Chain (n + 1) Y) :
    boundaryPos n (pushChain f (n + 1) c) = pushChain f n (boundaryPos n c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsingle σ m =>
    rw [pushChain_single, boundaryPos_single, boundaryPos_single, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [pushChain_single, ContinuousMap.comp_assoc]

theorem pushChain_mem_relBoundaries (f : C(Y, Z)) {c : Chain 2 Y}
    (hc : c ∈ relBoundaries (∅ : Set Y) 2) :
    pushChain f 2 c ∈ relBoundaries (∅ : Set Z) 2 := by
  rw [mem_relBoundaries_empty_iff] at hc ⊢
  obtain ⟨b, rfl⟩ := hc
  exact ⟨pushChain f 3 b, boundaryPos_pushChain f 2 b⟩

theorem vec_cycle_is_boundary {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : Chain 2 V} (hcyc : boundary 2 c = 0) :
    c ∈ relBoundaries (∅ : Set V) 2 := by
  rw [mem_relBoundaries_empty_iff]
  let H : C(unitInterval × V, V) :=
    ⟨fun p => (p.1 : ℝ) • p.2,
      (continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩
  have hsum : chainSum 2 c = 0 := by rw [← chainSum_boundary2, hcyc, map_zero]
  refine ⟨prism2 H c, ?_⟩
  have h := LinearMap.congr_fun
    (prism_formula H (ContinuousMap.const V (0 : V)) (ContinuousMap.id V)
      (fun v => by simp [H]) (fun v => by simp [H])) c
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply] at h
  have hbd : boundaryPos 1 c = 0 := hcyc
  rw [hbd, map_zero, add_zero, pushChain_id, pushChain_const, hsum, zero_smul, sub_zero] at h
  exact h

theorem prism1_pushChain (g : C(Y, Z)) (H : C(unitInterval × Z, W)) (c : Chain 1 Y) :
    prism1 H (pushChain g 1 c) =
      prism1 (H.comp (ContinuousMap.prodMap (ContinuousMap.id _) g)) c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsingle σ m =>
    rw [pushChain_single, single_eq_smul, single_eq_smul σ m, map_smul, map_smul]
    congr 1; simp only [prism1, lift_single_one]; rfl

theorem pushChain_prism1 (f : C(Z, W)) (H : C(unitInterval × Y, Z)) (c : Chain 1 Y) :
    pushChain f 2 (prism1 H c) = prism1 (f.comp H) c := by
  induction c using Finsupp.induction_linear with
  | h0 => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsingle σ m =>
    rw [single_eq_smul σ m, map_smul, map_smul, map_smul]
    congr 1; simp only [prism1, lift_single_one, map_sub, pushChain_single]; rfl

theorem boundary_constSimplex2 (y : Y) :
    boundary 2 (Finsupp.single (constSimplex 2 y) 1) =
      Finsupp.single (constSimplex 1 y) 1 := by
  change boundaryPos 1 (Finsupp.single (constSimplex 2 y) 1) = _
  rw [boundary_single_one, Fin.sum_univ_three]
  have hf : ∀ i : Fin 3, (constSimplex 2 y).comp (faceMap 1 i) = constSimplex 1 y :=
    fun _ => ContinuousMap.ext fun _ => rfl
  simp only [hf, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    one_smul, neg_smul, show ((-1 : ℤ) ^ 2) = 1 from by norm_num]; abel

theorem boundary_prism1_single (H : C(unitInterval × Y, Z)) (σ : Simplex 1 Y)
    (f0 f1 : C(Y, Z)) (h0 : ∀ y, H (0, y) = f0 y) (h1 : ∀ y, H (1, y) = f1 y)
    (p0 p1 : Z)
    (he0 : ∀ t : unitInterval, H (t, σ (faceMap 0 1 pt0)) = p0)
    (he1 : ∀ t : unitInterval, H (t, σ (faceMap 0 0 pt0)) = p1) :
    boundary 2 (prism1 H (Finsupp.single σ 1)) =
      Finsupp.single (f1.comp σ) 1 - Finsupp.single (f0.comp σ) 1 +
      Finsupp.single (constSimplex 1 p0) 1 - Finsupp.single (constSimplex 1 p1) 1 := by
  change boundaryPos 1 (prism1 H (Finsupp.single σ 1)) = _
  simp only [prism1, lift_single_one, map_sub, boundary_single_one, term_face]
  change (∑ x : Fin 3, ((-1 : ℤ) ^ (x : ℕ)) • Finsupp.single (term H σ (![(0, false), (0, true), (1, true)] ∘ x.succAbove)) 1) -
      (∑ x : Fin 3, ((-1 : ℤ) ^ (x : ℕ)) • Finsupp.single (term H σ (![(0, false), (1, false), (1, true)] ∘ x.succAbove)) 1) = _
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  have a0 : (![(0, false), (0, true), (1, true)] : Fin 3 → Fin 2 × Bool) ∘ (0 : Fin 3).succAbove = fun j => (j, true) := by decide
  have a1 : (![(0, false), (0, true), (1, true)] : Fin 3 → Fin 2 × Bool) ∘ (1 : Fin 3).succAbove = ![(0, false), (1, true)] := by decide
  have a2 : (![(0, false), (0, true), (1, true)] : Fin 3 → Fin 2 × Bool) ∘ (2 : Fin 3).succAbove = ![(0, false), (0, true)] := by decide
  have b0 : (![(0, false), (1, false), (1, true)] : Fin 3 → Fin 2 × Bool) ∘ (0 : Fin 3).succAbove = ![(1, false), (1, true)] := by decide
  have b1 : (![(0, false), (1, false), (1, true)] : Fin 3 → Fin 2 × Bool) ∘ (1 : Fin 3).succAbove = ![(0, false), (1, true)] := by decide
  have b2 : (![(0, false), (1, false), (1, true)] : Fin 3 → Fin 2 × Bool) ∘ (2 : Fin 3).succAbove = fun j => (j, false) := by decide
  rw [a0, a1, a2, b0, b1, b2]
  have ht1 : term H σ (fun j => (j, true)) = f1.comp σ :=
    ContinuousMap.ext fun x => (term_end H σ true x).trans (h1 _)
  have ht0 : term H σ (fun j => (j, false)) = f0.comp σ :=
    ContinuousMap.ext fun x => (term_end H σ false x).trans (h0 _)
  have hc0 : term H σ ![(0, false), (0, true)] = constSimplex 1 p0 := by
    refine ContinuousMap.ext fun x => ?_
    rw [term_apply]
    have hx : x.1 0 + x.1 1 = 1 := by simpa [Fin.sum_univ_two] using x.2.2
    have hsp : spaceCoord ![(0, false), (0, true)] x = faceMap 0 1 pt0 := by
      refine Subtype.ext (funext fun k => ?_)
      fin_cases k
      · simpa [spaceCoord, faceMap_val, pt0, Fin.sum_univ_two] using hx
      · simp [spaceCoord, faceMap_val, pt0, Fin.sum_univ_two]
    rw [hsp]; exact he0 _
  have hc1 : term H σ ![(1, false), (1, true)] = constSimplex 1 p1 := by
    refine ContinuousMap.ext fun x => ?_
    rw [term_apply]
    have hx : x.1 0 + x.1 1 = 1 := by simpa [Fin.sum_univ_two] using x.2.2
    have hsp : spaceCoord ![(1, false), (1, true)] x = faceMap 0 0 pt0 := by
      refine Subtype.ext (funext fun k => ?_)
      fin_cases k
      · simp [spaceCoord, faceMap_val, pt0, Fin.sum_univ_two]
      · simpa [spaceCoord, faceMap_val, pt0, Fin.sum_univ_two] using hx
    rw [hsp]; exact he1 _
  rw [ht1, ht0, hc0, hc1]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    one_smul, neg_smul, show ((-1 : ℤ) ^ 2) = 1 from by norm_num]; abel

lemma segSimplex_face1 (a b : ℝ) : segSimplex a b (faceMap 0 1 pt0) = a := by
  simp only [segSimplex, ContinuousMap.coe_mk, faceMap_val, pt0]
  change (1 : ℝ) * a + 0 * b = a; ring

lemma segSimplex_face0 (a b : ℝ) : segSimplex a b (faceMap 0 0 pt0) = b := by
  simp [segSimplex, faceMap_val, pt0]
end Helpers

section StripEquiv
variable {X : Type} [TopologicalSpace X]

theorem strip_subdiv_relBoundaries (U : C(ℝ × ℝ, X))
    (hper : ∀ t s, U (t + 2 * Real.pi, s) = U (t, s)) (a c b : ℝ) :
    stdStripChain U a b - (stdStripChain U a c + stdStripChain U c b) ∈
      relBoundaries (∅ : Set X) 2 := by
  let vTri : ℝ → Chain 2 (ℝ × ℝ) := fun t₀ =>
    Finsupp.single (stdTriSimplex (ContinuousMap.id (ℝ × ℝ)) (t₀, a) (t₀, c) (t₀, b)) 1
  have hvTri_bd : ∀ t₀ : ℝ, boundary 2 (vTri t₀) =
      pushChain (vertMap t₀) 1 (Finsupp.single (segSimplex c b) 1) -
      pushChain (vertMap t₀) 1 (Finsupp.single (segSimplex a b) 1) +
      pushChain (vertMap t₀) 1 (Finsupp.single (segSimplex a c) 1) := fun t₀ => by
    dsimp only [vTri]; change boundaryPos 1 _ = _
    rw [boundaryPos_single, Fin.sum_univ_three]
    have hsum : ∀ p : stdSimplex ℝ (Fin 2), p.1 0 + p.1 1 = 1 := fun p => by
      simpa [Fin.sum_univ_two] using p.2.2
    have hf0 : (stdTriSimplex (ContinuousMap.id (ℝ × ℝ)) (t₀, a) (t₀, c) (t₀, b)).comp (faceMap 1 0) =
        (vertMap t₀).comp (segSimplex c b) := ContinuousMap.ext fun p => by
      have hs := hsum p
      change ((1 - (p.1 0 + p.1 1)) * t₀ + (p.1 0 + p.1 1 - p.1 1) * t₀ + p.1 1 * t₀,
        (1 - (p.1 0 + p.1 1)) * a + (p.1 0 + p.1 1 - p.1 1) * c + p.1 1 * b) =
        (t₀, p.1 0 * c + p.1 1 * b)
      exact Prod.ext (by ring) (by linear_combination -a * hs)
    have hf1 : (stdTriSimplex (ContinuousMap.id (ℝ × ℝ)) (t₀, a) (t₀, c) (t₀, b)).comp (faceMap 1 1) =
        (vertMap t₀).comp (segSimplex a b) := ContinuousMap.ext fun p => by
      have hs := hsum p
      change ((1 - (0 + p.1 1)) * t₀ + (0 + p.1 1 - p.1 1) * t₀ + p.1 1 * t₀,
        (1 - (0 + p.1 1)) * a + (0 + p.1 1 - p.1 1) * c + p.1 1 * b) =
        (t₀, p.1 0 * a + p.1 1 * b)
      exact Prod.ext (by ring) (by linear_combination -a * hs)
    have hf2 : (stdTriSimplex (ContinuousMap.id (ℝ × ℝ)) (t₀, a) (t₀, c) (t₀, b)).comp (faceMap 1 2) =
        (vertMap t₀).comp (segSimplex a c) := ContinuousMap.ext fun p => by
      have hs := hsum p
      change ((1 - (p.1 1 + 0)) * t₀ + (p.1 1 + 0 - 0) * t₀ + 0 * t₀,
        (1 - (p.1 1 + 0)) * a + (p.1 1 + 0 - 0) * c + 0 * b) =
        (t₀, p.1 0 * a + p.1 1 * c)
      exact Prod.ext (by ring) (by linear_combination -a * hs)
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, neg_mul,
      show ((-1 : ℤ) ^ 2) = 1 from by norm_num, hf0, hf1, hf2, Finsupp.single_neg, pushChain_single]; abel
  let z : Chain 2 (ℝ × ℝ) :=
    stdStripChain (ContinuousMap.id (ℝ × ℝ)) a b -
    (stdStripChain (ContinuousMap.id (ℝ × ℝ)) a c +
     stdStripChain (ContinuousMap.id (ℝ × ℝ)) c b) + vTri 0 - vTri (2 * Real.pi)
  have hcyc : boundary 2 z = 0 := by
    dsimp only [z]; simp only [map_add, map_sub, boundary_stdStripChain_id, hvTri_bd]; abel
  have hpush : pushChain U 2 z =
      stdStripChain U a b - (stdStripChain U a c + stdStripChain U c b) := by
    dsimp only [z]
    simp only [map_add, map_sub, pushChain_stdStripChain, ContinuousMap.comp_id]
    have hcancel : pushChain U 2 (vTri 0) = pushChain U 2 (vTri (2 * Real.pi)) := by
      dsimp only [vTri]; simp only [pushChain_single]; congr 1; ext x
      simp only [ContinuousMap.comp_apply, stdTriSimplex, ContinuousMap.coe_mk,
        ContinuousMap.id_apply, AN.affinePoint, zero_mul, mul_zero, zero_add]
      have h1 : (1 - (stdToFloer2 x).1 1) * (2 * Real.pi) +
          ((stdToFloer2 x).1 1 - (stdToFloer2 x).1 0) * (2 * Real.pi) +
          (stdToFloer2 x).1 0 * (2 * Real.pi) = 0 + 2 * Real.pi := by ring
      rw [h1, hper]
    rw [hcancel, add_sub_cancel_right]
  rw [← hpush]; exact pushChain_mem_relBoundaries U (vec_cycle_is_boundary hcyc)

theorem strip_reparam_relBoundaries (V : C(ℝ × ℝ, X))
    (hper : ∀ t s, V (t + 2 * Real.pi, s) = V (t, s))
    (ψ : C(ℝ, ℝ)) {ρ₁ ρ₂ R₁ R₂ : ℝ} (h1 : ψ ρ₁ = R₁) (h2 : ψ ρ₂ = R₂) :
    stdStripChain (V.comp (ContinuousMap.prodMap (ContinuousMap.id ℝ) ψ)) ρ₁ ρ₂ -
      stdStripChain V R₁ R₂ ∈ relBoundaries (∅ : Set X) 2 := by
  let Φ : C(ℝ × ℝ, ℝ × ℝ) := ContinuousMap.prodMap (ContinuousMap.id ℝ) ψ
  let σ₁ : Simplex 1 ℝ := ψ.comp (segSimplex ρ₁ ρ₂)
  let σ₀ : Simplex 1 ℝ := segSimplex R₁ R₂
  let H : C(unitInterval × stdSimplex ℝ (Fin 2), ℝ) :=
    ⟨fun p => (1 - (p.1 : ℝ)) * σ₀ p.2 + (p.1 : ℝ) * σ₁ p.2,
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (σ₀.continuous.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).mul (σ₁.continuous.comp continuous_snd))⟩
  let c_seam : Chain 2 ℝ := prism1 H (Finsupp.single (ContinuousMap.id _) 1) -
    Finsupp.single (constSimplex 2 R₁) 1 + Finsupp.single (constSimplex 2 R₂) 1
  have hc_seam_bd : boundary 2 c_seam =
      pushChain ψ 1 (Finsupp.single (segSimplex ρ₁ ρ₂) 1) -
      Finsupp.single (segSimplex R₁ R₂) 1 := by
    dsimp only [c_seam]
    rw [map_add, map_sub, boundary_constSimplex2, boundary_constSimplex2,
      boundary_prism1_single H (ContinuousMap.id _) σ₀ σ₁
        (fun x => by simp [H]) (fun x => by simp [H]) R₁ R₂
        (fun t => by simp [H, σ₀, σ₁, segSimplex_face1, h1]; ring)
        (fun t => by simp [H, σ₀, σ₁, segSimplex_face0, h2]; ring),
      pushChain_single]
    change Finsupp.single σ₁ 1 - Finsupp.single σ₀ 1 +
      Finsupp.single (constSimplex 1 R₁) 1 - Finsupp.single (constSimplex 1 R₂) 1 -
      Finsupp.single (constSimplex 1 R₁) 1 + Finsupp.single (constSimplex 1 R₂) 1 =
      Finsupp.single σ₁ 1 - Finsupp.single σ₀ 1; abel
  let z : Chain 2 (ℝ × ℝ) :=
    pushChain Φ 2 (stdStripChain (ContinuousMap.id (ℝ × ℝ)) ρ₁ ρ₂) -
    stdStripChain (ContinuousMap.id (ℝ × ℝ)) R₁ R₂ -
    pushChain (vertMap 0) 2 c_seam + pushChain (vertMap (2 * Real.pi)) 2 c_seam
  have hcyc : boundary 2 z = 0 := by
    dsimp only [z]; change boundaryPos 1 _ = 0
    simp only [map_add, map_sub, boundaryPos_pushChain]
    change pushChain Φ 1 (boundary 2 (stdStripChain (ContinuousMap.id (ℝ × ℝ)) ρ₁ ρ₂)) -
      boundary 2 (stdStripChain (ContinuousMap.id (ℝ × ℝ)) R₁ R₂) -
      pushChain (vertMap 0) 1 (boundary 2 c_seam) +
      pushChain (vertMap (2 * Real.pi)) 1 (boundary 2 c_seam) = 0
    rw [boundary_stdStripChain_id, boundary_stdStripChain_id, hc_seam_bd]
    simp only [map_add, map_sub, ← pushChain_comp]
    have hh1 : Φ.comp (horizMap ρ₁) = horizMap R₁ := by ext t <;> simp [Φ, horizMap, h1]
    have hh2 : Φ.comp (horizMap ρ₂) = horizMap R₂ := by ext t <;> simp [Φ, horizMap, h2]
    have hv : ∀ t₀ : ℝ, Φ.comp (vertMap t₀) = (vertMap t₀).comp ψ := fun t₀ => by
      ext s <;> simp [Φ, vertMap]
    rw [hh1, hh2, hv 0, hv (2 * Real.pi), pushChain_comp (vertMap 0) ψ,
      pushChain_comp (vertMap (2 * Real.pi)) ψ]; abel
  have hpush : pushChain V 2 z =
      stdStripChain (V.comp Φ) ρ₁ ρ₂ - stdStripChain V R₁ R₂ := by
    dsimp only [z]
    simp only [map_add, map_sub, ← pushChain_comp, pushChain_stdStripChain, ContinuousMap.comp_id]
    have hvc : V.comp (vertMap (2 * Real.pi)) = V.comp (vertMap 0) := by
      ext s; simpa [vertMap] using hper 0 s
    rw [hvc]; abel
  rw [← hpush]; exact pushChain_mem_relBoundaries V (vec_cycle_is_boundary hcyc)

theorem strip_homotopy_relBoundaries (H : C(unitInterval × (ℝ × ℝ), X))
    (U0 U1 : C(ℝ × ℝ, X)) (h0 : ∀ p, H (0, p) = U0 p) (h1 : ∀ p, H (1, p) = U1 p)
    (hper : ∀ l t s, H (l, (t + 2 * Real.pi, s)) = H (l, (t, s))) {a b : ℝ}
    (ha : ∀ l t, H (l, (t, a)) = U0 (t, a)) (hb : ∀ l t, H (l, (t, b)) = U0 (t, b)) :
    stdStripChain U1 a b - stdStripChain U0 a b ∈ relBoundaries (∅ : Set X) 2 := by
  let c : Chain 2 (ℝ × ℝ) := stdStripChain (ContinuousMap.id (ℝ × ℝ)) a b
  have hpf := LinearMap.congr_fun (prism_formula H U0 U1 h0 h1) c
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    pushChain_stdStripChain, pushChain_stdStripChain, ContinuousMap.comp_id,
    ContinuousMap.comp_id] at hpf
  have hbd : boundaryPos 1 c =
      pushChain (horizMap b) 1 loopChainRaw - pushChain (horizMap a) 1 loopChainRaw +
      pushChain (vertMap 0) 1 (Finsupp.single (segSimplex a b) 1) -
      pushChain (vertMap (2 * Real.pi)) 1 (Finsupp.single (segSimplex a b) 1) :=
    boundary_stdStripChain_id a b
  have hp1_mem : prism1 H (boundaryPos 1 c) ∈ relBoundaries (∅ : Set X) 2 := by
    rw [hbd, map_sub, map_add, map_sub, prism1_pushChain, prism1_pushChain,
      prism1_pushChain, prism1_pushChain]
    have hvc : H.comp (ContinuousMap.prodMap (ContinuousMap.id _) (vertMap (2 * Real.pi))) =
        H.comp (ContinuousMap.prodMap (ContinuousMap.id _) (vertMap 0)) := by
      ext ⟨l, s⟩; simpa [vertMap] using hper l 0 s
    rw [hvc, add_sub_cancel_right]
    have hproj : ∀ (s₀ : ℝ) (hs : ∀ l t, H (l, (t, s₀)) = U0 (t, s₀)),
        prism1 (H.comp (ContinuousMap.prodMap (ContinuousMap.id _) (horizMap s₀))) loopChainRaw ∈
          relBoundaries (∅ : Set X) 2 := fun s₀ hs => by
      let g : C(ℝ, X) := U0.comp (horizMap s₀)
      let P : C(unitInterval × ℝ, ℝ) := ContinuousMap.snd
      have hfac : H.comp (ContinuousMap.prodMap (ContinuousMap.id _) (horizMap s₀)) = g.comp P := by
        ext ⟨l, t⟩; exact hs l t
      rw [hfac, ← pushChain_prism1]
      let z_loop : Chain 2 ℝ := prism1 P loopChainRaw +
        Finsupp.single (constSimplex 2 (2 * Real.pi)) 1 - Finsupp.single (constSimplex 2 0) 1
      have hz_cyc : boundary 2 z_loop = 0 := by
        have hseg_b : ∀ r1 r2 : ℝ, boundary 2 (prism1 P (Finsupp.single (segSimplex r1 r2) 1)) =
            Finsupp.single (constSimplex 1 r1) 1 - Finsupp.single (constSimplex 1 r2) 1 := fun r1 r2 => by
          rw [boundary_prism1_single P (segSimplex r1 r2) (ContinuousMap.id ℝ) (ContinuousMap.id ℝ)
            (fun _ => rfl) (fun _ => rfl) r1 r2
            (fun _ => segSimplex_face1 r1 r2) (fun _ => segSimplex_face0 r1 r2)]
          change Finsupp.single (segSimplex r1 r2) 1 - Finsupp.single (segSimplex r1 r2) 1 + _ - _ = _; abel
        dsimp only [z_loop]; unfold loopChainRaw
        simp only [map_add, map_sub, hseg_b, boundary_constSimplex2]; abel
      have hgp : pushChain g 2 z_loop = pushChain g 2 (prism1 P loopChainRaw) := by
        dsimp only [z_loop]; simp only [map_add, map_sub, pushChain_single]
        have hg2 : g.comp (constSimplex 2 (2 * Real.pi)) = g.comp (constSimplex 2 0) := by
          ext _; simpa [g, horizMap, constSimplex, ← h0] using hper 0 0 s₀
        rw [hg2, add_sub_cancel_right]
      rw [← hgp]; exact pushChain_mem_relBoundaries g (vec_cycle_is_boundary hz_cyc)
    exact Submodule.sub_mem _ (hproj b hb) (hproj a ha)
  rw [show stdStripChain U1 a b - stdStripChain U0 a b =
    boundaryPos 2 (prism2 H c) + prism1 H (boundaryPos 1 c) from hpf.symm]
  exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨prism2 H c, rfl⟩) hp1_mem
end StripEquiv
section EvalZero
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
theorem ev_zero_of_mem_relBoundaries (M : GW.ClosedSymplectic E X) (gX : GoodAtlas E X)
    {c : Chain 2 X} (hc : c ∈ relBoundaries (∅ : Set X) 2) :
    ∀ᶠ m in atTop, ev (valX M gX) (Sp X 2 m (toQ 2 c)) = 0 := by
  rw [mem_relBoundaries_empty_iff] at hc
  obtain ⟨b, rfl⟩ := hc
  have hcov : ∀ x : X, ∃ q : X, x ∈ Metric.ball q (gX.δ / 2) :=
    fun x => ⟨x, Metric.mem_ball_self (by linarith [gX.δpos])⟩
  have hco : ∀ t : C(DeltaQ 3, X), (∃ q : X, range t ⊆ Metric.ball q (gX.δ / 2)) →
      ev (valX M gX) (dL 2 (simplexChain t 1)) = 0 := fun t ⟨q, hq⟩ =>
    valX_cocycle M gX t fun i j => by
      have hi : dist (t (vtx 3 i)) q < gX.δ / 2 := hq (mem_range_self _)
      have hj : dist (t (vtx 3 j)) q < gX.δ / 2 := hq (mem_range_self _)
      exact lt_of_le_of_lt (dist_triangle_right _ _ q) (by linarith)
  change ∀ᶠ m in atTop, ev (valX M gX) (Sp X 2 m (toQ 2 (boundary 3 b))) = 0
  rw [← toQ_boundary (n := 2) b]
  exact eventually_boundary (fun q : X => Metric.ball q (gX.δ / 2)) (valX M gX)
    (fun _ => Metric.isOpen_ball) hcov hco (toQ 3 b)
end EvalZero
end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.StripHomology
end
