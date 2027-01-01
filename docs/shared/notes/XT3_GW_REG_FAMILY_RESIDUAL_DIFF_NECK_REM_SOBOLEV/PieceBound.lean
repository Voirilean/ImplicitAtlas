import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Sobolev.ConstVanish
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Sobolev.JetInputs

/-!
# Uniform Piece-Level `HasPieceNormSq` Bound for `remForm` (`PieceBound`)

Combines `BaseDecay`, `ConstVanish`, `TaylorOp`, `WeakFdb`, `WeightedAlgebra`, and `JetInputs`
to prove `neckRem_piece_uniform_bound`:
there exist uniform `R' > 0` and `C_piece > 0` such that eventually for `p ∈ 𝓝 0`, for all
`‖ξ‖, ‖h‖ ≤ R'`, all `j : Fin g.D.N`, and all `b : Bool` with `p.1 j = 0 ∨ b = true`,
there exists `s : ℝ` with
`HasPieceNormSq (neckKind g p j).region 0 (g.D.k - 1) g.D.δ 0 (g.neckForm p (remForm w p ξ h) j b) s`
and `s ≤ C_piece * ‖h‖ ^ 4`.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyNeck ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff
open ImplicitAtlas.Full.GW.AtlasFamilyResidualNeck ImplicitAtlas.Full.GW.AtlasFamilyResidualNeckRem
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
open Set MeasureTheory Filter
open scoped Topology ContDiff Classical BigOperators

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Sobolev

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4000

variable {I : Context}

/-! ### 1. Coordinate-space `farZEquiv`, `Bcoord_pi`, `Hcoord_pi`, and compact derivative bounds -/

abbrev FarZIdx (I : Context) := FarWIdx I ⊕ G.UnitFrame (I := I) ⊕ G.UnitFrame (I := I)

private lemma t2Space_of_metric_pb {α : Type*} [MetricSpace α] : T2Space α :=
  ⟨fun x y hxy => by
    refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
      Metric.isOpen_ball, Metric.isOpen_ball,
      Metric.mem_ball_self (half_pos (dist_pos.mpr hxy)),
      Metric.mem_ball_self (half_pos (dist_pos.mpr hxy)),
      Set.disjoint_left.mpr fun z hzx hzy => ?_⟩
    rw [Metric.mem_ball] at hzx hzy
    linarith [dist_triangle x z y, dist_comm z x]⟩

/-- Coordinate equivalence `((JetBase I × JetField I × JetField I) × (I.R × I.R)) ≃L[ℝ] (FarZIdx I → ℝ)`. -/
def farZEquiv (g : G I) (j : Fin g.D.N) :
    ((JetBase I × JetField I × JetField I) × (I.R × I.R)) ≃L[ℝ] (FarZIdx I → ℝ) :=
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  letI : T2Space ((JetBase I × JetField I × JetField I) × (I.R × I.R)) := t2Space_of_metric_pb
  letI : T2Space (FarZIdx I → ℝ) := t2Space_of_metric_pb
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q idx => match idx with
        | .inl a => farWEquiv g j q.1 a
        | .inr (.inl a) => q.2.1 a
        | .inr (.inr a) => q.2.2 a
      invFun := fun c =>
        ((farWEquiv g j).symm (fun a => c (.inl a)),
         (fun a => c (.inr (.inl a)), fun a => c (.inr (.inr a))))
      map_add' := fun p q => by funext idx; rcases idx with a | a | a <;> simp
      map_smul' := fun r p => by funext idx; rcases idx with a | a | a <;> simp
      left_inv := fun q => by
        rcases q with ⟨w, cu, cv⟩
        refine Prod.ext ((farWEquiv g j).symm_apply_apply w) (Prod.ext rfl rfl)
      right_inv := fun c => by
        funext idx; rcases idx with a | a | a
        · exact congrFun ((farWEquiv g j).apply_symm_apply (fun b => c (.inl b))) a
        · rfl
        · rfl }

/-- Helper: finite-order derivative bound for a `ContDiffOn ℝ ∞` map on a compact subset of an open set. -/
private lemma exists_iteratedFDeriv_bound_on_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω K₀ : Set E} (hΩ : IsOpen Ω) (hK₀ : IsCompact K₀) (hK₀Ω : K₀ ⊆ Ω)
    {F : E → ℝ} (hF : ContDiffOn ℝ ∞ F Ω) (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ l ≤ m, ∀ x ∈ K₀, ‖iteratedFDeriv ℝ l F x‖ ≤ M := by
  have h1 : ∀ l : Fin (m + 1), ∃ M : ℝ, ∀ x ∈ K₀, ‖iteratedFDeriv ℝ l.1 F x‖ ≤ M := fun l =>
    hK₀.exists_bound_of_continuousOn
      ((contDiffOn_iteratedFDeriv_infty hΩ hF l.1).continuousOn.mono hK₀Ω)
  choose Ml hMl using h1
  let M : ℝ := ∑ l : Fin (m + 1), max (Ml l) 0
  refine ⟨M, Finset.sum_nonneg fun l _ => le_max_right _ _, fun l hl x hx => ?_⟩
  have hlt : l < m + 1 := Nat.lt_succ_of_le hl
  calc ‖iteratedFDeriv ℝ l F x‖
      ≤ max (Ml ⟨l, hlt⟩) 0 := (hMl ⟨l, hlt⟩ x hx).trans (le_max_left _ _)
    _ ≤ M := Finset.single_le_sum (f := fun l' : Fin (m + 1) => max (Ml l') 0)
        (fun l' _ => le_max_right (Ml l') 0) (Finset.mem_univ (⟨l, hlt⟩ : Fin (m + 1)))

/-- Helper: uniform bound over a finite family of `ContDiffOn ℝ ∞` functions. -/
private lemma exists_uniform_iteratedFDeriv_bound {α E : Type*} [Fintype α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω K₀ : α → Set E} (hΩ : ∀ a, IsOpen (Ω a)) (hK₀ : ∀ a, IsCompact (K₀ a))
    (hK₀Ω : ∀ a, K₀ a ⊆ Ω a) {F : α → E → ℝ} (hF : ∀ a, ContDiffOn ℝ ∞ (F a) (Ω a)) (m : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ a : α, ∀ l ≤ m, ∀ x ∈ K₀ a, ‖iteratedFDeriv ℝ l (F a) x‖ ≤ M := by
  have h1 : ∀ a : α, ∃ M : ℝ, 0 ≤ M ∧ ∀ l ≤ m, ∀ x ∈ K₀ a, ‖iteratedFDeriv ℝ l (F a) x‖ ≤ M :=
    fun a => exists_iteratedFDeriv_bound_on_compact (hΩ a) (hK₀ a) (hK₀Ω a) (hF a) m
  choose Ma hMa_nn hMa using h1
  refine ⟨1 + ∑ a : α, Ma a, by
    have : 0 ≤ ∑ a : α, Ma a := Finset.sum_nonneg fun a _ => hMa_nn a
    linarith, fun a l hl x hx => ?_⟩
  have hle : Ma a ≤ ∑ a' : α, Ma a' := Finset.single_le_sum (fun a' _ => hMa_nn a') (Finset.mem_univ a)
  linarith [hMa a l hl x hx]

/-- Helper: uniform `C_fdb` upper bound for `((fdbTerms w).length : ℝ)` over `w.length ≤ m`. -/
private def fdbCardMax (m : ℕ) : ℝ :=
  1 + ∑ l : Fin (m + 1), ∑ w : Fin l.1 → Fin 2, ((fdbTerms (List.ofFn w)).length : ℝ)

private lemma fdbCardMax_pos (m : ℕ) : 0 < fdbCardMax m := by
  unfold fdbCardMax
  have hnn : 0 ≤ ∑ l : Fin (m + 1), ∑ w : Fin l.1 → Fin 2, ((fdbTerms (List.ofFn w)).length : ℝ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith

private lemma fdbTerms_length_le_fdbCardMax {m : ℕ} {w : List (Fin 2)} (hw : w.length ≤ m) :
    ((fdbTerms w).length : ℝ) ≤ fdbCardMax m := by
  let wf : Fin w.length → Fin 2 := fun i => w.get i
  have hwf : List.ofFn wf = w := List.ofFn_get w
  have hlt : w.length < m + 1 := Nat.lt_succ_of_le hw
  have h1 : ((fdbTerms w).length : ℝ) ≤
      ∑ u : Fin w.length → Fin 2, ((fdbTerms (List.ofFn u)).length : ℝ) := by
    have h1' := Finset.single_le_sum
      (f := fun u : Fin w.length → Fin 2 => ((fdbTerms (List.ofFn u)).length : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ wf)
    dsimp only at h1'
    rwa [hwf] at h1'
  have h2 : (∑ u : Fin w.length → Fin 2, ((fdbTerms (List.ofFn u)).length : ℝ)) ≤
      ∑ l : Fin (m + 1), ∑ u : Fin l.1 → Fin 2, ((fdbTerms (List.ofFn u)).length : ℝ) :=
    Finset.single_le_sum
      (f := fun l : Fin (m + 1) => ∑ u : Fin l.1 → Fin 2, ((fdbTerms (List.ofFn u)).length : ℝ))
      (fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ (⟨w.length, hlt⟩ : Fin (m + 1)))
  unfold fdbCardMax; linarith

private lemma chartWeakDeriv_const_mul_local {U : Set PlaneCoord} {v : PlaneCoord}
    {f g : PlaneCoord → ℝ} (c : ℝ) (h : chartWeakDeriv U v f g) :
    chartWeakDeriv U v (fun y => c * f y) (fun y => c * g y) := by
  refine ⟨fun x hx => let ⟨s, hs, hint⟩ := h.1 x hx; ⟨s, hs, hint.const_mul c⟩,
    fun x hx => let ⟨s, hs, hint⟩ := h.2.1 x hx; ⟨s, hs, hint.const_mul c⟩, fun φ hφ => ?_⟩
  have h1 : (∫ x in U, (c * f x) * (fderiv ℝ φ x) v) = c * ∫ x in U, f x * (fderiv ℝ φ x) v := by
    simp_rw [mul_assoc]; exact integral_mul_left c _
  have h2 : (∫ x in U, (c * g x) * φ x) = c * ∫ x in U, g x * φ x := by
    simp_rw [mul_assoc]; exact integral_mul_left c _
  rw [h1, h2, h.2.2 φ hφ]; ring

private lemma chartWeakCovWord_congr_f_pb {ι : Type*} [Fintype ι] {U : Set PlaneCoord}
    {f₁ f₂ : PlaneCoord → ι → ℝ} (hf : f₁ =ᵐ[volume.restrict U] f₂) :
    ∀ (w : List (Fin 2)) (h : PlaneCoord → ι → ℝ),
      chartWeakCovWord U 0 w f₁ h → chartWeakCovWord U 0 w f₂ h
  | [], _, h => hf.symm.trans h
  | _ :: w, _, ⟨g, hg, dg, hdg, heq⟩ => ⟨g, chartWeakCovWord_congr_f_pb hf w g hg, dg, hdg, heq⟩

/-! ### 2. Reusable term-level `HasCovJet` + `WeightedL2On` combinators -/

/-- `HasCovJet` + `WeightedL2On` for `c * (F (z y) * g y)` on `E ⊆ U`. -/
private lemma comp_mul_term_bound {κ : Type} [Fintype κ] {r : CylinderRegion} {δ : ℝ}
    {U E : Set PlaneCoord} (hU : IsOpen U) (haeE : ∀ᵐ y ∂(volume.restrict E), y ∈ U)
    {Ω K₀ : Set (κ → ℝ)} (hΩ : IsOpen Ω) (hK₀Ω : K₀ ⊆ Ω)
    {F : (κ → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F Ω)
    {k : ℕ} (hk : 6 ≤ k)
    {z : PlaneCoord → κ → ℝ} {Jz : List (Fin 2) → PlaneCoord → κ → ℝ}
    (hz : ContDiffOn ℝ ((k - 3 : ℕ) : WithTop ℕ∞) z U) (hzK : ∀ y ∈ U, z y ∈ K₀)
    (hJz : HasCovJet U 0 (k - 1) z Jz)
    {g : PlaneCoord → Fin 1 → ℝ} {Jg : List (Fin 2) → PlaneCoord → Fin 1 → ℝ}
    (hg_cd : ContDiffOn ℝ ((k - 3 : ℕ) : WithTop ℕ∞) (fun y => g y 0) U)
    (hJg : HasCovJet U 0 (k - 1) g Jg)
    {M_F M_z L_z M_g L_g c_bd : ℝ}
    (hMF : 0 ≤ M_F) (hMz : 0 ≤ M_z) (hLz : 0 ≤ L_z) (hMg : 0 ≤ M_g) (hLg : 0 ≤ L_g) (_hcbd : 0 ≤ c_bd)
    (hF_bd : ∀ l ≤ k - 1, ∀ x ∈ K₀, ‖iteratedFDeriv ℝ l F x‖ ≤ M_F)
    (hJz_inf : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ k - 3 →
      ∀ᵐ y ∂(volume.restrict E), ‖Jz u y‖ ≤ M_z)
    (hJz_l2 : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ k - 1 → ∀ a : κ,
      WeightedL2On r δ E (fun y => Jz u y a) L_z)
    (hJg_inf : ∀ v : List (Fin 2), v.length ≤ k - 3 →
      AEStronglyMeasurable (fun y => Jg v y 0) (volume.restrict E) ∧
      ∀ᵐ y ∂(volume.restrict E), ‖Jg v y 0‖ ≤ M_g)
    (hJg_l2 : ∀ v : List (Fin 2), v.length ≤ k - 1 →
      WeightedL2On r δ E (fun y => Jg v y 0) L_g)
    (c : ℝ) (hc : |c| ≤ c_bd) :
    ∃ J : List (Fin 2) → PlaneCoord → Fin 1 → ℝ,
      HasCovJet U 0 (k - 1) (fun y i => c * (F (z y) * g y i)) J ∧
      ∀ w : List (Fin 2), w.length ≤ k - 1 →
        WeightedL2On r δ E (fun y => J w y 0)
          (c_bd * ((2 : ℝ) ^ (k - 1) *
            ((fdbCardMax (k - 1) * M_F * (max M_z 1) ^ (k - 1)) * L_g +
             (fdbCardMax (k - 1) * (M_F * (max M_z 1) ^ (k - 1) * ((Fintype.card κ : ℝ) * L_z))) * M_g))) := by
  have hFz_cov := hasCovJet_comp_fdb hU hΩ hF hk hz (fun y hy => hK₀Ω (hzK y hy)) hJz
  have hFz_cd : ContDiffOn ℝ ((k - 3 : ℕ) : WithTop ℕ∞) (fun y => F (z y)) U :=
    (hF.of_le (WithTop.coe_le_coe.mpr le_top)).comp hz (fun y hy => hK₀Ω (hzK y hy))
  have hmul_cov := hasCovJet_mul_k6 hU hk hFz_cd hg_cd hFz_cov hJg
  let J : List (Fin 2) → PlaneCoord → Fin 1 → ℝ := fun w y i => c * mulJet (fdbJet F z Jz) Jg w y i
  have hJ_cov : HasCovJet U 0 (k - 1) (fun y i => c * (F (z y) * g y i)) J := by
    intro w; induction w with
    | nil =>
      intro _
      filter_upwards [hmul_cov [] (Nat.zero_le _)] with y hy
      funext i; simp [J, congrFun hy i]
    | cons d w ih =>
      intro hlen
      refine ⟨J w, ih (Nat.le_of_succ_le hlen), J (d :: w), fun i => ?_,
        Eventually.of_forall fun _ => by simp⟩
      have hwd := hasCovJet_step_weakDeriv hU hmul_cov hlen i
      simpa [J] using chartWeakDeriv_const_mul_local c hwd
  have hfdb_bd := fdbJet_weightedL2On_bound hU haeE hΩ hK₀Ω hF hk
    (hz.of_le (by exact_mod_cast (by omega : 1 ≤ k - 3))) hzK hMF hMz hLz hF_bd hJz_inf hJz_l2
  let M_A : ℝ := fdbCardMax (k - 1) * M_F * (max M_z 1) ^ (k - 1)
  let L_A : ℝ := fdbCardMax (k - 1) * (M_F * (max M_z 1) ^ (k - 1) * ((Fintype.card κ : ℝ) * L_z))
  have hMA_nn : 0 ≤ M_A := by have := fdbCardMax_pos (k - 1); positivity
  have hLA_nn : 0 ≤ L_A := by have := fdbCardMax_pos (k - 1); positivity
  have hJA_inf : ∀ u : List (Fin 2), u.length ≤ k - 3 →
      AEStronglyMeasurable (fun y => fdbJet F z Jz u y 0) (volume.restrict E) ∧
      ∀ᵐ y ∂(volume.restrict E), ‖fdbJet F z Jz u y 0‖ ≤ M_A := by
    intro u hu
    refine ⟨(hfdb_bd.1 u hu).1, ?_⟩
    filter_upwards [(hfdb_bd.1 u hu).2] with y hy
    refine hy.trans ?_
    have hlen := fdbTerms_length_le_fdbCardMax (m := k - 1) (w := u) (by omega)
    dsimp only [M_A]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlen hMF) (by positivity)
  have hJA_l2 : ∀ u : List (Fin 2), k - 2 ≤ u.length → u.length ≤ k - 1 →
      WeightedL2On r δ E (fun y => fdbJet F z Jz u y 0) L_A := by
    intro u hu1 hu2
    refine weightedL2On_mono ?_ (hfdb_bd.2 u (by omega) hu2)
    have hlen := fdbTerms_length_le_fdbCardMax (m := k - 1) (w := u) hu2
    dsimp only [L_A]
    exact mul_le_mul_of_nonneg_right hlen (by positivity)
  have hmul_bd := mulJet_weightedL2On_bound hk hMA_nn hLA_nn hMg hLg hJA_inf hJA_l2 hJg_inf hJg_l2
  refine ⟨J, hJ_cov, fun w hw => ?_⟩
  exact weightedL2On_mono (mul_le_mul_of_nonneg_right hc (by positivity))
    (weightedL2On_const_mul c (hmul_bd.2 w hw))

/-- Combine a finite sum of `HasCovJet` + `WeightedL2On` terms. -/
private lemma finset_sum_cov_l2 {α : Type} [Fintype α] {r : CylinderRegion} {δ : ℝ}
    {U E : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    (f : α → PlaneCoord → Fin 1 → ℝ) (J : α → List (Fin 2) → PlaneCoord → Fin 1 → ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hcov : ∀ a : α, HasCovJet U 0 m (f a) (J a))
    (hl2 : ∀ a : α, ∀ w : List (Fin 2), w.length ≤ m →
      WeightedL2On r δ E (fun y => J a w y 0) B) :
    ∃ Js : List (Fin 2) → PlaneCoord → Fin 1 → ℝ,
      HasCovJet U 0 m (fun y i => ∑ a : α, f a y i) Js ∧
      ∀ w : List (Fin 2), w.length ≤ m →
        WeightedL2On r δ E (fun y => Js w y 0) ((Fintype.card α : ℝ) * B) := by
  let Js : List (Fin 2) → PlaneCoord → Fin 1 → ℝ := fun w y i => ∑ a : α, J a w y i
  have hJs_cov : HasCovJet U 0 m (fun y i => ∑ a : α, f a y i) Js :=
    hasCovJet_finset_sum hU Finset.univ f J (fun a _ => hcov a)
  refine ⟨Js, hJs_cov, fun w hw => ?_⟩
  simpa [Js] using weightedL2On_finset_sum Finset.univ (fun a y => J a w y 0) hB
    (fun a _ => hl2 a w hw)

/-- Combine a sum of two `HasCovJet` + `WeightedL2On` terms. -/
private lemma add_cov_l2 {r : CylinderRegion} {δ : ℝ} {U E : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    {f₁ f₂ : PlaneCoord → Fin 1 → ℝ} {J₁ J₂ : List (Fin 2) → PlaneCoord → Fin 1 → ℝ}
    {B₁ B₂ : ℝ} (h1 : HasCovJet U 0 m f₁ J₁) (h2 : HasCovJet U 0 m f₂ J₂)
    (hl1 : ∀ w, w.length ≤ m → WeightedL2On r δ E (fun y => J₁ w y 0) B₁)
    (hl2 : ∀ w, w.length ≤ m → WeightedL2On r δ E (fun y => J₂ w y 0) B₂) :
    ∃ J : List (Fin 2) → PlaneCoord → Fin 1 → ℝ,
      HasCovJet U 0 m (fun y i => f₁ y i + f₂ y i) J ∧
      ∀ w, w.length ≤ m → WeightedL2On r δ E (fun y => J w y 0) (Real.sqrt 2 * (B₁ + B₂)) := by
  let J : List (Fin 2) → PlaneCoord → Fin 1 → ℝ := fun w y i => J₁ w y i + J₂ w y i
  have hcov : HasCovJet U 0 m (fun y i => f₁ y i + f₂ y i) J := by
    have h := hasCovJet_finset_sum hU (Finset.univ : Finset Bool)
      (fun b => if b then f₁ else f₂) (fun b => if b then J₁ else J₂)
      (fun b _ => by cases b <;> simpa using ‹_›)
    simpa [Fintype.sum_bool, J] using h
  exact ⟨J, hcov, fun w hw => weightedL2On_add (hl1 w hw) (hl2 w hw)⟩

/-- Abstract double-sum bilinear bound `∑ a b, F a b (z y) * (V y a * V y b)`. -/
private lemma piece_double_sum_bilin {α κ : Type} [Fintype α] [Fintype κ]
    {r : CylinderRegion} {δ : ℝ} {U E : Set PlaneCoord} (hU : IsOpen U)
    (haeE : ∀ᵐ y ∂(volume.restrict E), y ∈ U)
    {Ω K₀ : Set (κ → ℝ)} (hΩ : IsOpen Ω) (hK₀Ω : K₀ ⊆ Ω)
    {F : α → α → (κ → ℝ) → ℝ} (hF : ∀ a b, ContDiffOn ℝ ∞ (F a b) Ω)
    {k : ℕ} (hk : 6 ≤ k)
    {z : PlaneCoord → κ → ℝ} {Jz : List (Fin 2) → PlaneCoord → κ → ℝ}
    (hz : ContDiffOn ℝ ((k - 3 : ℕ) : WithTop ℕ∞) z U) (hzK : ∀ y ∈ U, z y ∈ K₀)
    (hJz : HasCovJet U 0 (k - 1) z Jz)
    {V : PlaneCoord → α → ℝ} {JV : List (Fin 2) → PlaneCoord → α → ℝ}
    (hV_cd : ContDiffOn ℝ ((k - 3 : ℕ) : WithTop ℕ∞) V U)
    (hJV : HasCovJet U 0 (k - 1) V JV)
    {M_F M_z L_z M_V L_V : ℝ}
    (hMF : 0 ≤ M_F) (hMz : 0 ≤ M_z) (hLz : 0 ≤ L_z) (hMV : 0 ≤ M_V) (hLV : 0 ≤ L_V)
    (hF_bd : ∀ a b, ∀ l ≤ k - 1, ∀ x ∈ K₀, ‖iteratedFDeriv ℝ l (F a b) x‖ ≤ M_F)
    (hJz_inf : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ k - 3 →
      ∀ᵐ y ∂(volume.restrict E), ‖Jz u y‖ ≤ M_z)
    (hJz_l2 : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ k - 1 → ∀ c : κ,
      WeightedL2On r δ E (fun y => Jz u y c) L_z)
    (hJV_inf : ∀ v : List (Fin 2), v.length ≤ k - 3 → ∀ a : α,
      AEStronglyMeasurable (fun y => JV v y a) (volume.restrict E) ∧
      ∀ᵐ y ∂(volume.restrict E), ‖JV v y a‖ ≤ M_V)
    (hJV_l2 : ∀ v : List (Fin 2), v.length ≤ k - 1 → ∀ a : α,
      WeightedL2On r δ E (fun y => JV v y a) L_V) :
    ∃ J : List (Fin 2) → PlaneCoord → Fin 1 → ℝ,
      HasCovJet U 0 (k - 1) (fun y _ => ∑ a : α, ∑ b : α, F a b (z y) * (V y a * V y b)) J ∧
      ∀ u : List (Fin 2), u.length ≤ k - 1 →
        WeightedL2On r δ E (fun y => J u y 0)
          ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) *
            ((2 : ℝ) ^ (k - 1) *
              ((fdbCardMax (k - 1) * M_F * (max M_z 1) ^ (k - 1)) *
                  ((2 : ℝ) ^ (k - 1) * (M_V * L_V + L_V * M_V)) +
               (fdbCardMax (k - 1) * (M_F * (max M_z 1) ^ (k - 1) * ((Fintype.card κ : ℝ) * L_z))) *
                  ((2 : ℝ) ^ (k - 1) * M_V * M_V))))) := by
  let B_term : ℝ := (2 : ℝ) ^ (k - 1) *
    ((fdbCardMax (k - 1) * M_F * (max M_z 1) ^ (k - 1)) *
        ((2 : ℝ) ^ (k - 1) * (M_V * L_V + L_V * M_V)) +
     (fdbCardMax (k - 1) * (M_F * (max M_z 1) ^ (k - 1) * ((Fintype.card κ : ℝ) * L_z))) *
        ((2 : ℝ) ^ (k - 1) * M_V * M_V))
  have hBterm_nn : 0 ≤ B_term := by have := fdbCardMax_pos (k - 1); dsimp only [B_term]; positivity
  have hV_coord_cov : ∀ a : α, HasCovJet U 0 (k - 1) (fun y (_ : Fin 1) => V y a) (fun u y _ => JV u y a) := by
    intro a u; induction u with
    | nil => intro _; filter_upwards [hJV [] (Nat.zero_le _)] with y hy; funext _; exact congrFun hy a
    | cons d u ih =>
      intro hlen
      refine ⟨fun y _ => JV u y a, ih (Nat.le_of_succ_le hlen), fun y _ => JV (d :: u) y a,
        fun _ => hasCovJet_step_weakDeriv hU hJV hlen a, Eventually.of_forall fun _ => by simp⟩
  have hterm : ∀ a b : α,
      ∃ J : List (Fin 2) → PlaneCoord → Fin 1 → ℝ,
        HasCovJet U 0 (k - 1) (fun y _ => F a b (z y) * (V y a * V y b)) J ∧
        ∀ u, u.length ≤ k - 1 → WeightedL2On r δ E (fun y => J u y 0) B_term := by
    intro a b
    have hVa_cd : ContDiffOn ℝ ((k - 3 : ℕ) : WithTop ℕ∞) (fun y => V y a) U :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α => ℝ) a).contDiff.comp_contDiffOn hV_cd
    have hVb_cd : ContDiffOn ℝ ((k - 3 : ℕ) : WithTop ℕ∞) (fun y => V y b) U :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α => ℝ) b).contDiff.comp_contDiffOn hV_cd
    have hVV_cov := hasCovJet_mul_k6 hU hk hVa_cd hVb_cd (hV_coord_cov a) (hV_coord_cov b)
    have hVV_bd := mulJet_weightedL2On_bound (r := r) (δ := δ) (E := E)
      (JA := fun u y _ => JV u y a) (JB := fun u y _ => JV u y b)
      hk hMV hLV hMV hLV
      (fun u hu => hJV_inf u hu a) (fun u _ hu2 => hJV_l2 u hu2 a)
      (fun v hv => hJV_inf v hv b) (fun v hv => hJV_l2 v hv b)
    obtain ⟨J, hc, hl⟩ := comp_mul_term_bound hU haeE hΩ hK₀Ω (hF a b) hk hz hzK hJz
      (g := fun y _ => V y a * V y b) (Jg := mulJet (fun u y _ => JV u y a) (fun u y _ => JV u y b))
      (hVa_cd.mul hVb_cd) hVV_cov hMF hMz hLz (by positivity) (by positivity) zero_le_one
      (hF_bd a b) hJz_inf hJz_l2 hVV_bd.1 hVV_bd.2 1 (by simp)
    refine ⟨J, by simpa using hc, fun u hu => weightedL2On_mono (le_of_eq (by dsimp only [B_term]; ring)) (hl u hu)⟩
  choose Jab hJab_cov hJab_l2 using hterm
  have h1 : ∀ a : α,
      ∃ J : List (Fin 2) → PlaneCoord → Fin 1 → ℝ,
        HasCovJet U 0 (k - 1) (fun y _ => ∑ b : α, F a b (z y) * (V y a * V y b)) J ∧
        ∀ u, u.length ≤ k - 1 → WeightedL2On r δ E (fun y => J u y 0) ((Fintype.card α : ℝ) * B_term) :=
    fun a => finset_sum_cov_l2 hU _ (Jab a) hBterm_nn (hJab_cov a) (hJab_l2 a)
  choose Ja hJa_cov hJa_l2 using h1
  exact finset_sum_cov_l2 hU _ Ja (mul_nonneg (Nat.cast_nonneg _) hBterm_nn) hJa_cov hJa_l2

/-- Abstract double-sum linear bound `∑ a b, c a b * (F a b (z y) * V y (pick a b))`. -/
private lemma piece_double_sum_linear {α β γ κ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype κ]
    {r : CylinderRegion} {δ : ℝ} {U E : Set PlaneCoord} (hU : IsOpen U)
    (haeE : ∀ᵐ y ∂(volume.restrict E), y ∈ U)
    {Ω K₀ : Set (κ → ℝ)} (hΩ : IsOpen Ω) (hK₀Ω : K₀ ⊆ Ω)
    {F : α → β → (κ → ℝ) → ℝ} (hF : ∀ a b, ContDiffOn ℝ ∞ (F a b) Ω)
    (pick : α → β → γ) (c : α → β → ℝ)
    {k : ℕ} (hk : 6 ≤ k)
    {z : PlaneCoord → κ → ℝ} {Jz : List (Fin 2) → PlaneCoord → κ → ℝ}
    (hz : ContDiffOn ℝ ((k - 3 : ℕ) : WithTop ℕ∞) z U) (hzK : ∀ y ∈ U, z y ∈ K₀)
    (hJz : HasCovJet U 0 (k - 1) z Jz)
    {V : PlaneCoord → γ → ℝ} {JV : List (Fin 2) → PlaneCoord → γ → ℝ}
    (hV_cd : ContDiffOn ℝ ((k - 3 : ℕ) : WithTop ℕ∞) V U)
    (hJV : HasCovJet U 0 (k - 1) V JV)
    {M_F M_z L_z M_V L_V c_bd : ℝ}
    (hMF : 0 ≤ M_F) (hMz : 0 ≤ M_z) (hLz : 0 ≤ L_z) (hMV : 0 ≤ M_V) (hLV : 0 ≤ L_V) (hcbd : 0 ≤ c_bd)
    (hc : ∀ a b, |c a b| ≤ c_bd)
    (hF_bd : ∀ a b, ∀ l ≤ k - 1, ∀ x ∈ K₀, ‖iteratedFDeriv ℝ l (F a b) x‖ ≤ M_F)
    (hJz_inf : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ k - 3 →
      ∀ᵐ y ∂(volume.restrict E), ‖Jz u y‖ ≤ M_z)
    (hJz_l2 : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ k - 1 → ∀ idx : κ,
      WeightedL2On r δ E (fun y => Jz u y idx) L_z)
    (hJV_inf : ∀ v : List (Fin 2), v.length ≤ k - 3 → ∀ g_idx : γ,
      AEStronglyMeasurable (fun y => JV v y g_idx) (volume.restrict E) ∧
      ∀ᵐ y ∂(volume.restrict E), ‖JV v y g_idx‖ ≤ M_V)
    (hJV_l2 : ∀ v : List (Fin 2), v.length ≤ k - 1 → ∀ g_idx : γ,
      WeightedL2On r δ E (fun y => JV v y g_idx) L_V) :
    ∃ J : List (Fin 2) → PlaneCoord → Fin 1 → ℝ,
      HasCovJet U 0 (k - 1) (fun y _ => ∑ a : α, ∑ b : β, c a b * (F a b (z y) * V y (pick a b))) J ∧
      ∀ u : List (Fin 2), u.length ≤ k - 1 →
        WeightedL2On r δ E (fun y => J u y 0)
          ((Fintype.card α : ℝ) * ((Fintype.card β : ℝ) *
            (c_bd * ((2 : ℝ) ^ (k - 1) *
              ((fdbCardMax (k - 1) * M_F * (max M_z 1) ^ (k - 1)) * L_V +
               (fdbCardMax (k - 1) * (M_F * (max M_z 1) ^ (k - 1) * ((Fintype.card κ : ℝ) * L_z))) * M_V))))) := by
  let B_term : ℝ := c_bd * ((2 : ℝ) ^ (k - 1) *
    ((fdbCardMax (k - 1) * M_F * (max M_z 1) ^ (k - 1)) * L_V +
     (fdbCardMax (k - 1) * (M_F * (max M_z 1) ^ (k - 1) * ((Fintype.card κ : ℝ) * L_z))) * M_V))
  have hBterm_nn : 0 ≤ B_term := by have := fdbCardMax_pos (k - 1); dsimp only [B_term]; positivity
  have hV_coord_cov : ∀ g_idx : γ, HasCovJet U 0 (k - 1) (fun y (_ : Fin 1) => V y g_idx) (fun u y _ => JV u y g_idx) := by
    intro g_idx u; induction u with
    | nil => intro _; filter_upwards [hJV [] (Nat.zero_le _)] with y hy; funext _; exact congrFun hy g_idx
    | cons d u ih =>
      intro hlen
      refine ⟨fun y _ => JV u y g_idx, ih (Nat.le_of_succ_le hlen), fun y _ => JV (d :: u) y g_idx,
        fun _ => hasCovJet_step_weakDeriv hU hJV hlen g_idx, Eventually.of_forall fun _ => by simp⟩
  have hterm : ∀ a b,
      ∃ J : List (Fin 2) → PlaneCoord → Fin 1 → ℝ,
        HasCovJet U 0 (k - 1) (fun y _ => c a b * (F a b (z y) * V y (pick a b))) J ∧
        ∀ u, u.length ≤ k - 1 → WeightedL2On r δ E (fun y => J u y 0) B_term := fun a b =>
    comp_mul_term_bound hU haeE hΩ hK₀Ω (hF a b) hk hz hzK hJz
      (g := fun y _ => V y (pick a b)) (Jg := fun u y _ => JV u y (pick a b))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : γ => ℝ) (pick a b)).contDiff.comp_contDiffOn hV_cd)
      (hV_coord_cov (pick a b)) hMF hMz hLz hMV hLV hcbd (hF_bd a b) hJz_inf hJz_l2
      (fun v hv => hJV_inf v hv (pick a b)) (fun v hv => hJV_l2 v hv (pick a b)) (c a b) (hc a b)
  choose Jab hJab_cov hJab_l2 using hterm
  have h1 : ∀ a : α,
      ∃ J : List (Fin 2) → PlaneCoord → Fin 1 → ℝ,
        HasCovJet U 0 (k - 1) (fun y _ => ∑ b : β, c a b * (F a b (z y) * V y (pick a b))) J ∧
        ∀ u, u.length ≤ k - 1 → WeightedL2On r δ E (fun y => J u y 0) ((Fintype.card β : ℝ) * B_term) :=
    fun a => finset_sum_cov_l2 hU _ (Jab a) hBterm_nn (hJab_cov a) (hJab_l2 a)
  choose Ja hJa_cov hJa_l2 using h1
  exact finset_sum_cov_l2 hU _ Ja (mul_nonneg (Nat.cast_nonneg _) hBterm_nn) hJa_cov hJa_l2

/-- Abstract triple-sum linear bound `∑ γ b₁ b₂, (c b₁ * c b₂) * (F γ b₁ b₂ (z y) * W y γ)`. -/
private lemma piece_triple_sum_linear {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
    {r : CylinderRegion} {δ : ℝ} {U E : Set PlaneCoord} (hU : IsOpen U)
    (haeE : ∀ᵐ y ∂(volume.restrict E), y ∈ U)
    {Ω K₀ : Set (κ → ℝ)} (hΩ : IsOpen Ω) (hK₀Ω : K₀ ⊆ Ω)
    {F : α → β → β → (κ → ℝ) → ℝ} (hF : ∀ a b₁ b₂, ContDiffOn ℝ ∞ (F a b₁ b₂) Ω)
    (c : β → ℝ)
    {k : ℕ} (hk : 6 ≤ k)
    {z : PlaneCoord → κ → ℝ} {Jz : List (Fin 2) → PlaneCoord → κ → ℝ}
    (hz : ContDiffOn ℝ ((k - 3 : ℕ) : WithTop ℕ∞) z U) (hzK : ∀ y ∈ U, z y ∈ K₀)
    (hJz : HasCovJet U 0 (k - 1) z Jz)
    {W : PlaneCoord → α → ℝ} {JW : List (Fin 2) → PlaneCoord → α → ℝ}
    (hW_cd : ContDiffOn ℝ ((k - 3 : ℕ) : WithTop ℕ∞) W U)
    (hJW : HasCovJet U 0 (k - 1) W JW)
    {M_F M_z L_z c_bd : ℝ}
    (hMF : 0 ≤ M_F) (hMz : 0 ≤ M_z) (hLz : 0 ≤ L_z) (hcbd : 0 ≤ c_bd)
    (hc : ∀ b, |c b| ≤ c_bd)
    (hF_bd : ∀ a b₁ b₂, ∀ l ≤ k - 1, ∀ x ∈ K₀, ‖iteratedFDeriv ℝ l (F a b₁ b₂) x‖ ≤ M_F)
    (hJz_inf : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ k - 3 →
      ∀ᵐ y ∂(volume.restrict E), ‖Jz u y‖ ≤ M_z)
    (hJz_l2 : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ k - 1 → ∀ idx : κ,
      WeightedL2On r δ E (fun y => Jz u y idx) L_z)
    (hJW_inf : ∀ v : List (Fin 2), v.length ≤ k - 3 → ∀ a : α,
      AEStronglyMeasurable (fun y => JW v y a) (volume.restrict E) ∧
      ∀ᵐ y ∂(volume.restrict E), ‖JW v y a‖ ≤ M_z)
    (hJW_l2 : ∀ v : List (Fin 2), v.length ≤ k - 1 → ∀ a : α,
      WeightedL2On r δ E (fun y => JW v y a) L_z) :
    ∃ J : List (Fin 2) → PlaneCoord → Fin 1 → ℝ,
      HasCovJet U 0 (k - 1)
        (fun y _ => ∑ a : α, ∑ b₁ : β, ∑ b₂ : β, (c b₁ * c b₂) * (F a b₁ b₂ (z y) * W y a)) J ∧
      ∀ u : List (Fin 2), u.length ≤ k - 1 →
        WeightedL2On r δ E (fun y => J u y 0)
          ((Fintype.card α : ℝ) * ((Fintype.card β : ℝ) * ((Fintype.card β : ℝ) *
            (c_bd ^ 2 * ((2 : ℝ) ^ (k - 1) *
              ((fdbCardMax (k - 1) * M_F * (max M_z 1) ^ (k - 1)) * L_z +
               (fdbCardMax (k - 1) * (M_F * (max M_z 1) ^ (k - 1) * ((Fintype.card κ : ℝ) * L_z))) * M_z)))))) := by
  let B_term : ℝ := c_bd ^ 2 * ((2 : ℝ) ^ (k - 1) *
    ((fdbCardMax (k - 1) * M_F * (max M_z 1) ^ (k - 1)) * L_z +
     (fdbCardMax (k - 1) * (M_F * (max M_z 1) ^ (k - 1) * ((Fintype.card κ : ℝ) * L_z))) * M_z))
  have hBterm_nn : 0 ≤ B_term := by have := fdbCardMax_pos (k - 1); dsimp only [B_term]; positivity
  have h1 : ∀ a : α,
      ∃ J : List (Fin 2) → PlaneCoord → Fin 1 → ℝ,
        HasCovJet U 0 (k - 1)
          (fun y _ => ∑ b₁ : β, ∑ b₂ : β, (c b₁ * c b₂) * (F a b₁ b₂ (z y) * W y a)) J ∧
        ∀ u, u.length ≤ k - 1 → WeightedL2On r δ E (fun y => J u y 0)
          ((Fintype.card β : ℝ) * ((Fintype.card β : ℝ) * B_term)) := fun a =>
    piece_double_sum_linear hU haeE hΩ hK₀Ω (F := F a) (hF a) (fun _ _ => a)
      (fun b₁ b₂ => c b₁ * c b₂) hk hz hzK hJz hW_cd hJW hMF hMz hLz hMz hLz (sq_nonneg c_bd)
      (fun b₁ b₂ => by rw [abs_mul, sq]; exact mul_le_mul (hc b₁) (hc b₂) (abs_nonneg _) hcbd)
      (hF_bd a) hJz_inf hJz_l2 hJW_inf hJW_l2
  choose Ja hJa_cov hJa_l2 using h1
  exact finset_sum_cov_l2 hU _ Ja (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hBterm_nn))
    hJa_cov hJa_l2

/-! ### 3. Main uniform piece bound -/

/-- Uniform piece-level `HasPieceNormSq` existence and quartic bound `s ≤ C_piece * ‖h‖ ^ 4`. -/
theorem neckRem_piece_uniform_bound {g : G I} {w : W g} (hg : g.Good) (hw : w.Good)
    {R : ℝ} {Ψ : Fin g.D.N → JetBase I × JetField I → Values I}
    (hRem : NeckRemFormula I g w R Ψ) :
    ∃ R' C_piece : ℝ, 0 < R' ∧ 0 < C_piece ∧
      ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X, ‖ξ‖ ≤ R' → ∀ h : (w.f p).X, ‖h‖ ≤ R' →
        ∀ j : Fin g.D.N, ∀ b : Bool, (p.1 j = 0 ∨ b = true) →
          ∃ s : ℝ, HasPieceNormSq (neckKind g p j).region 0 (g.D.k - 1) g.D.δ 0
            (g.neckForm p (remForm w p ξ h) j b) s ∧ s ≤ C_piece * ‖h‖ ^ 4 := by
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  haveI : ProperSpace (JetBase I) := inferInstance
  haveI : ProperSpace (JetField I) := inferInstance
  haveI : ProperSpace I.R := inferInstance
  have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hδ0 : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  rcases hRem with ⟨hR_pos, K, U, ρ, hρ_pos, hKU, hev_rem⟩
  rcases hw.2.2.2.2.1 with ⟨C_emb, r_emb, hCemb_pos, hremb_pos, hev_emb⟩
  obtain ⟨h0_K, h0_rem⟩ := hev_rem.self_of_nhds
  obtain ⟨h0K, η, hη_pos, hη_sub⟩ :=
    zero_mem_K_and_ball hg hρ_pos (fun j => ⟨(hKU j).1, (hKU j).2.1, (hKU j).2.2.1⟩) h0_K
  obtain ⟨r₀, hr₀_pos, hr₀_le, hvan⟩ :=
    remOp_zero_const_vanish hg hw hR_pos hρ_pos hKU h0_K
      (fun ξ hξ h hh j b y hy => (h0_rem ξ hξ h hh j b).2.2 y hy)
  obtain ⟨C_base, hCbase_pos, hCbase⟩ := flatPlane_uniform_decay g hg
  obtain ⟨M_x, L_x, hMx_pos, hLx_pos, hxJet_bd⟩ := xJet_uniform_bounds g hg
  -- Uniform collar threshold `S₀` so `r.distance y > S₀ → ‖xb y‖ ≤ η`
  let S₀ : ℝ := max 1 (Real.log (2 * C_base / η) + 1)
  have hS₀_pos : 0 < S₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  -- Uniform radius `R'`
  let R' : ℝ := min R (min r_emb (min (min (ρ / 4) r₀) 1 / (2 * C_emb + 1)))
  have hR'_pos : 0 < R' := lt_min hR_pos
    (lt_min hremb_pos (div_pos (lt_min (lt_min (by positivity) hr₀_pos) one_pos) (by positivity)))
  have hR'_le_R : R' ≤ R := min_le_left _ _
  have hR'_le_1 : R' ≤ 1 := by
    have h1 : R' ≤ min (min (ρ / 4) r₀) 1 / (2 * C_emb + 1) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 : min (min (ρ / 4) r₀) 1 / (2 * C_emb + 1) ≤ 1 / 1 :=
      div_le_div₀ zero_le_one (min_le_right _ _) zero_lt_one (by linarith)
    linarith
  have h2CR' : 2 * C_emb * R' ≤ min (ρ / 4) r₀ := by
    have h1 : R' ≤ min (min (ρ / 4) r₀) 1 / (2 * C_emb + 1) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 : (2 * C_emb + 1) * R' ≤ min (min (ρ / 4) r₀) 1 := by
      have := (le_div_iff₀ (show 0 < 2 * C_emb + 1 by positivity)).mp h1
      linarith
    have h3 : 2 * C_emb * R' ≤ (2 * C_emb + 1) * R' := by nlinarith [hR'_pos]
    exact h3.trans (h2.trans (min_le_left _ _))
  -- Compact subsets `K_glob_pi j` and `K_far_pi j` and uniform derivative bounds `M_B`, `M_H`
  let K_glob : Fin g.D.N → Set (JetBase I × JetField I × JetField I) := fun j =>
    K j ×ˢ (Metric.closedBall (0 : JetField I) (ρ / 4) ×ˢ Metric.closedBall (0 : JetField I) (ρ / 4))
  let K_far : Fin g.D.N → Set ((JetBase I × JetField I × JetField I) × (I.R × I.R)) := fun _ =>
    (Metric.closedBall (0 : JetBase I) η ×ˢ
      (Metric.closedBall (0 : JetField I) (ρ / 4) ×ˢ Metric.closedBall (0 : JetField I) (ρ / 4))) ×ˢ
    (Metric.closedBall (0 : I.R) (ρ / 4) ×ˢ Metric.closedBall (0 : I.R) (ρ / 4))
  have hclm_smul : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (t : ℝ) (L : PlaneCoord →L[ℝ] F), ‖t • L‖ = |t| * ‖L‖ := by
    intro F _ _ t L
    by_cases ht : t = 0
    · subst ht; simp
    · apply le_antisymm
      · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        rw [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left (L.le_opNorm v) (abs_nonneg t)
      · have h1 : ‖L‖ ≤ |t⁻¹| * ‖t • L‖ := by
          have heq : L = t⁻¹ • (t • L) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
          conv_lhs => rw [heq]
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
          rw [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
          exact mul_le_mul_of_nonneg_left ((t • L).le_opNorm v) (abs_nonneg t⁻¹)
        rw [abs_inv] at h1
        have ht_pos : 0 < |t| := abs_pos.mpr ht
        have := mul_le_mul_of_nonneg_left h1 ht_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at this
  have hnorm_smul_jf : ∀ (t : ℝ) (x : JetField I), ‖t • x‖ = |t| * ‖x‖ := fun t x => by
    rw [Prod.norm_def, Prod.norm_def, Prod.smul_fst, Prod.smul_snd,
      mul_max_of_nonneg _ _ (abs_nonneg t), hclm_smul t x.2, norm_smul, Real.norm_eq_abs]
  have hnorm_smul_jb : ∀ (t : ℝ) (x : JetBase I), ‖t • x‖ = |t| * ‖x‖ := fun t x => by
    rw [Prod.norm_def, Prod.norm_def, Prod.smul_fst, Prod.smul_snd,
      mul_max_of_nonneg _ _ (abs_nonneg t), hclm_smul t x.2, norm_smul, Real.norm_eq_abs]
  have hKglob_sub : ∀ j, K_glob j ⊆ segOpen (U j) := by
    intro j q hq t ht
    refine (hKU j).2.2.1 ⟨hq.1, ?_⟩
    have hq1 : ‖q.2.1‖ ≤ ρ / 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hq.2.1
    have hq2 : ‖q.2.2‖ ≤ ρ / 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hq.2.2
    simp only [Metric.mem_closedBall, dist_zero_right]
    calc ‖q.2.1 + t • q.2.2‖ ≤ ‖q.2.1‖ + ‖t • q.2.2‖ := norm_add_le _ _
      _ = ‖q.2.1‖ + |t| * ‖q.2.2‖ := by rw [hnorm_smul_jf]
      _ ≤ ρ / 4 + 1 * (ρ / 4) := by
          gcongr
          rw [abs_of_nonneg ht.1]; exact ht.2
      _ ≤ ρ := by linarith
  have hKfar_sub : ∀ j, K_far j ⊆ farSegOpen (U j) := by
    intro j q hq s hs t ht
    have hq11 : ‖q.1.1‖ ≤ η := by simpa [Metric.mem_closedBall, dist_zero_right] using hq.1.1
    have hq121 : ‖q.1.2.1‖ ≤ ρ / 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hq.1.2.1
    have hq122 : ‖q.1.2.2‖ ≤ ρ / 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hq.1.2.2
    have hq21 : ‖q.2.1‖ ≤ ρ / 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hq.2.1
    have hq22 : ‖q.2.2‖ ≤ ρ / 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hq.2.2
    refine hη_sub j ⟨?_, ?_⟩
    · simp only [Metric.mem_closedBall, dist_zero_right]
      rw [hnorm_smul_jb, abs_of_nonneg hs.1]
      calc s * ‖q.1.1‖ ≤ 1 * η := mul_le_mul hs.2 hq11 (norm_nonneg _) zero_le_one
        _ = η := one_mul η
    · simp only [Metric.mem_closedBall, dist_zero_right]
      have hc1 : ‖((q.2.1, (0 : PlaneCoord →L[ℝ] I.R)) : JetField I)‖ ≤ ρ / 4 := by
        simpa [Prod.norm_def, norm_nonneg] using hq21
      have hc2 : ‖((q.2.2, (0 : PlaneCoord →L[ℝ] I.R)) : JetField I)‖ ≤ ρ / 4 := by
        simpa [Prod.norm_def, norm_nonneg] using hq22
      have hs1 : ‖s • q.1.2.1‖ ≤ ρ / 4 := by
        rw [hnorm_smul_jf, abs_of_nonneg hs.1]
        calc s * ‖q.1.2.1‖ ≤ 1 * (ρ / 4) := mul_le_mul hs.2 hq121 (norm_nonneg _) zero_le_one
          _ = ρ / 4 := one_mul _
      have hs2 : ‖s • q.1.2.2‖ ≤ ρ / 4 := by
        rw [hnorm_smul_jf, abs_of_nonneg hs.1]
        calc s * ‖q.1.2.2‖ ≤ 1 * (ρ / 4) := mul_le_mul hs.2 hq122 (norm_nonneg _) zero_le_one
          _ = ρ / 4 := one_mul _
      have hterm2 : ‖t • ((q.2.2, (0 : PlaneCoord →L[ℝ] I.R)) + s • q.1.2.2)‖ ≤ ρ / 2 := by
        rw [hnorm_smul_jf, abs_of_nonneg ht.1]
        calc t * ‖((q.2.2, (0 : PlaneCoord →L[ℝ] I.R)) : JetField I) + s • q.1.2.2‖
            ≤ 1 * (‖((q.2.2, (0 : PlaneCoord →L[ℝ] I.R)) : JetField I)‖ + ‖s • q.1.2.2‖) :=
              mul_le_mul ht.2 (norm_add_le _ _) (norm_nonneg _) zero_le_one
          _ ≤ ρ / 2 := by linarith
      calc ‖((q.2.1, (0 : PlaneCoord →L[ℝ] I.R)) + s • q.1.2.1) +
              t • ((q.2.2, (0 : PlaneCoord →L[ℝ] I.R)) + s • q.1.2.2)‖
          ≤ ‖((q.2.1, (0 : PlaneCoord →L[ℝ] I.R)) : JetField I) + s • q.1.2.1‖ +
              ‖t • ((q.2.2, (0 : PlaneCoord →L[ℝ] I.R)) + s • q.1.2.2)‖ := norm_add_le _ _
        _ ≤ (‖((q.2.1, (0 : PlaneCoord →L[ℝ] I.R)) : JetField I)‖ + ‖s • q.1.2.1‖) + ρ / 2 :=
            add_le_add (norm_add_le _ _) hterm2
        _ ≤ ρ := by linarith
  let Ω_B : Fin g.D.N → Set (FarWIdx I → ℝ) := fun j => (farWEquiv g j).symm ⁻¹' segOpen (U j)
  let K_B : Fin g.D.N → Set (FarWIdx I → ℝ) := fun j => farWEquiv g j '' K_glob j
  let B_pi : (Fin g.D.N × Row I × FieldIdx I × FieldIdx I) → (FarWIdx I → ℝ) → ℝ :=
    fun idx c => Bcoord (Ψ idx.1) idx.2.1 idx.2.2.1 idx.2.2.2 ((farWEquiv g idx.1).symm c)
  have hΩB_open : ∀ j, IsOpen (Ω_B j) := fun j =>
    (isOpen_segOpen (hKU j).2.1).preimage (farWEquiv g j).symm.continuous
  have hKB_cpt : ∀ j, IsCompact (K_B j) := fun j =>
    (((hKU j).1).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).image
      (farWEquiv g j).continuous
  have hKB_sub : ∀ j, K_B j ⊆ Ω_B j := by
    rintro j _ ⟨q, hq, rfl⟩
    change (farWEquiv g j).symm (farWEquiv g j q) ∈ segOpen (U j)
    rw [(farWEquiv g j).symm_apply_apply]; exact hKglob_sub j hq
  have hBpi_cd : ∀ idx : Fin g.D.N × Row I × FieldIdx I × FieldIdx I,
      ContDiffOn ℝ ∞ (B_pi idx) (Ω_B idx.1) := fun idx =>
    (Bcoord_contDiffOn (hKU idx.1).2.1 (hKU idx.1).2.2.2 idx.2.1 idx.2.2.1 idx.2.2.2).comp
      (farWEquiv g idx.1).symm.contDiff.contDiffOn fun _ h => h
  obtain ⟨M_B, hMB_pos, hMB_bd⟩ := exists_uniform_iteratedFDeriv_bound
    (Ω := fun idx : Fin g.D.N × Row I × FieldIdx I × FieldIdx I => Ω_B idx.1)
    (K₀ := fun idx => K_B idx.1)
    (fun idx => hΩB_open idx.1) (fun idx => hKB_cpt idx.1) (fun idx => hKB_sub idx.1)
    hBpi_cd (g.D.k - 1)
  let Ω_H : Fin g.D.N → Set (FarZIdx I → ℝ) := fun j => (farZEquiv g j).symm ⁻¹' farSegOpen (U j)
  let K_H : Fin g.D.N → Set (FarZIdx I → ℝ) := fun j => farZEquiv g j '' K_far j
  let H_pi : (Fin g.D.N × Row I × FarWIdx I × G.UnitFrame (I := I) × G.UnitFrame (I := I)) →
      (FarZIdx I → ℝ) → ℝ :=
    fun idx c => Hcoord g idx.1 (Ψ idx.1) idx.2.1 idx.2.2.1 idx.2.2.2.1 idx.2.2.2.2
      ((farZEquiv g idx.1).symm c)
  have hΩH_open : ∀ j, IsOpen (Ω_H j) := fun j =>
    (isOpen_farSegOpen (hKU j).2.1).preimage (farZEquiv g j).symm.continuous
  have hKH_cpt : ∀ j, IsCompact (K_H j) := fun j =>
    (((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).image (farZEquiv g j).continuous
  have hKH_sub : ∀ j, K_H j ⊆ Ω_H j := by
    rintro j _ ⟨q, hq, rfl⟩
    change (farZEquiv g j).symm (farZEquiv g j q) ∈ farSegOpen (U j)
    rw [(farZEquiv g j).symm_apply_apply]; exact hKfar_sub j hq
  have hHpi_cd : ∀ idx : Fin g.D.N × Row I × FarWIdx I × G.UnitFrame (I := I) × G.UnitFrame (I := I),
      ContDiffOn ℝ ∞ (H_pi idx) (Ω_H idx.1) := fun idx =>
    (Hcoord_contDiffOn g idx.1 (hKU idx.1).2.1 (hKU idx.1).2.2.2 idx.2.1 idx.2.2.1
      idx.2.2.2.1 idx.2.2.2.2).comp (farZEquiv g idx.1).symm.contDiff.contDiffOn fun _ h => h
  obtain ⟨M_H, hMH_pos, hMH_bd⟩ := exists_uniform_iteratedFDeriv_bound
    (Ω := fun idx : Fin g.D.N × Row I × FarWIdx I × G.UnitFrame (I := I) × G.UnitFrame (I := I) => Ω_H idx.1)
    (K₀ := fun idx => K_H idx.1)
    (fun idx => hΩH_open idx.1) (fun idx => hKH_cpt idx.1) (fun idx => hKH_sub idx.1)
    hHpi_cd (g.D.k - 1)
  -- Uniform numeric constants for collar & far-neck bounds
  let M_z : ℝ := max M_x (2 * C_emb)
  let L_z : ℝ := max L_x 1
  have hMz_nn : 0 ≤ M_z := le_trans hMx_pos.le (le_max_left _ _)
  have hLz_nn : 0 ≤ L_z := le_trans zero_le_one (le_max_right _ _)
  let C_col : ℝ := max 1 (2 * C_emb * Real.sqrt (Real.exp (2 * g.D.δ * S₀) * (2 * S₀)))
  have hCcol_nn : 0 ≤ C_col := le_trans zero_le_one (le_max_left _ _)
  let C_B_A : ℝ := fdbCardMax (g.D.k - 1) * M_B * (max M_z 1) ^ (g.D.k - 1)
  let C_B_L : ℝ := fdbCardMax (g.D.k - 1) * (M_B * (max M_z 1) ^ (g.D.k - 1) * ((Fintype.card (FarWIdx I) : ℝ) * L_z))
  let C_H_A : ℝ := fdbCardMax (g.D.k - 1) * M_H * (max M_z 1) ^ (g.D.k - 1)
  let C_H_L : ℝ := fdbCardMax (g.D.k - 1) * (M_H * (max M_z 1) ^ (g.D.k - 1) * ((Fintype.card (FarZIdx I) : ℝ) * L_z))
  -- Collar constant `B_col` (multiplies `‖h‖ ^ 2`)
  let M_V2 : ℝ := (2 : ℝ) ^ (g.D.k - 1) * (2 * C_emb) * (2 * C_emb)
  let L_V2_col : ℝ := (2 : ℝ) ^ (g.D.k - 1) * ((2 * C_emb) * C_col + C_col * (2 * C_emb))
  let B_col_term : ℝ := (2 : ℝ) ^ (g.D.k - 1) * (C_B_A * L_V2_col + C_B_L * M_V2)
  let B_col : ℝ := (Fintype.card (FieldIdx I) : ℝ) * ((Fintype.card (FieldIdx I) : ℝ) * B_col_term)
  -- Far-neck constants `B_A`, `B_B`, `B_C`, `B_D` (each multiplies `‖h‖ ^ 2`)
  let B_A_term : ℝ := (C_emb ^ 2) * ((2 : ℝ) ^ (g.D.k - 1) * (C_H_A * L_z + C_H_L * M_z))
  let B_A : ℝ := (Fintype.card (FarWIdx I) : ℝ) *
    ((Fintype.card (G.UnitFrame (I := I)) : ℝ) * ((Fintype.card (G.UnitFrame (I := I)) : ℝ) * B_A_term))
  let B_B_term : ℝ := C_emb * ((2 : ℝ) ^ (g.D.k - 1) * (C_B_A * 1 + C_B_L * C_emb))
  let B_B : ℝ := (Fintype.card (G.UnitFrame (I := I)) : ℝ) * ((Fintype.card (FieldIdx I) : ℝ) * B_B_term)
  let B_C : ℝ := (Fintype.card (FieldIdx I) : ℝ) * ((Fintype.card (G.UnitFrame (I := I)) : ℝ) * B_B_term)
  let M_Vt2 : ℝ := (2 : ℝ) ^ (g.D.k - 1) * C_emb * C_emb
  let L_Vt2 : ℝ := (2 : ℝ) ^ (g.D.k - 1) * (C_emb * 1 + 1 * C_emb)
  let B_D_term : ℝ := (2 : ℝ) ^ (g.D.k - 1) * (C_B_A * L_Vt2 + C_B_L * M_Vt2)
  let B_D : ℝ := (Fintype.card (FieldIdx I) : ℝ) * ((Fintype.card (FieldIdx I) : ℝ) * B_D_term)
  let B_far : ℝ := Real.sqrt 2 * (Real.sqrt 2 * (Real.sqrt 2 * (B_A + B_B) + B_C) + B_D)
  let B_tot : ℝ := B_col + B_far
  have hBtot_nn : 0 ≤ B_tot := by
    have := fdbCardMax_pos (g.D.k - 1)
    dsimp only [B_tot, B_col, B_far, B_col_term, B_A, B_B, B_C, B_D, B_A_term, B_B_term, B_D_term,
      M_V2, L_V2_col, M_Vt2, L_Vt2, C_B_A, C_B_L, C_H_A, C_H_L]
    positivity
  let C_piece : ℝ := max 1 (((((g.D.k - 1 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (g.D.k - 1) *
    (Fintype.card (Row I) : ℝ)) * B_tot ^ 2)
  refine ⟨R', C_piece, hR'_pos, lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  have hΩ_nhds : ∀ᶠ p in 𝓝 (0 : g.D.P), p ∈ g.D.Ω :=
    hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1.mem_nhds hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  filter_upwards [hΩ_nhds, hev_rem, hev_emb, hw.2.2.2.2.2] with p hp hp_rem hp_emb hp_good
  intro ξ hξ h hh j b hb
  let r := (neckKind g p j).region
  have hae := ae_mem_strip_neckKind hg hp j
  -- Extract embedded constants & centered field jets for `ξ` and `h`
  obtain ⟨c_u, hc_u_const, hc_u_norm, hc_u_dec⟩ := (hp_emb ξ).2.2.2 j
  obtain ⟨c_v, hc_v_const, hc_v_norm, hc_v_dec⟩ := (hp_emb h).2.2.2 j
  have hξ_1 : ‖ξ‖ ≤ 1 := hξ.trans hR'_le_1
  have hh_1 : ‖h‖ ≤ 1 := hh.trans hR'_le_1
  have hcu_le : ‖c_u‖ ≤ min (ρ / 4) r₀ := by
    calc ‖c_u‖ ≤ C_emb * ‖ξ‖ := hc_u_norm
      _ ≤ 2 * C_emb * R' := by nlinarith [hCemb_pos, norm_nonneg ξ]
      _ ≤ min (ρ / 4) r₀ := h2CR'
  have hcv_le : ‖c_v‖ ≤ min (ρ / 4) r₀ := by
    calc ‖c_v‖ ≤ C_emb * ‖h‖ := hc_v_norm
      _ ≤ 2 * C_emb * R' := by nlinarith [hCemb_pos, norm_nonneg h]
      _ ≤ min (ρ / 4) r₀ := h2CR'
  have hvan_uv : remOp (Ψ j) (0 : JetBase I) (c_u, 0) (c_v, 0) = 0 :=
    hvan j c_u c_v (hcu_le.trans (min_le_right _ _)) (hcv_le.trans (min_le_right _ _))
  -- Base map 1-jet
  obtain ⟨hJx_cov, hJx_pt, hJx_l2⟩ := hxJet_bd p hp j b hb
  let Jx : List (Fin 2) → PlaneCoord → BaseIdx I → ℝ :=
    fun u y idx => partialWord u (fun z => xJet g p j b z idx) y
  have hxJet_cd : ContDiffOn ℝ ((g.D.k - 3 : ℕ) : WithTop ℕ∞) (xJet g p j b) r.strip :=
    (xJet_contDiffOn hg hp j b hb).of_le (WithTop.coe_le_coe.mpr le_top)
  -- Centered field 1-jets for `ξ` (`Ut`) and `h` (`Vt`)
  obtain ⟨hUt_cd, hUt_pt, JUt, hJUt_cov, hJUt_inf, hJUt_l2⟩ :=
    centeredFieldJet_bounds hg hp hp_good.1 ξ j b hb hCemb_pos hc_u_const hc_u_dec
  obtain ⟨hVt_cd, hVt_pt, JVt, hJVt_cov, hJVt_inf, hJVt_l2⟩ :=
    centeredFieldJet_bounds hg hp hp_good.1 h j b hb hCemb_pos hc_v_const hc_v_dec
  let u_f : PlaneCoord → I.R := g.neckField p (w.fld p ξ) j b
  let v_f : PlaneCoord → I.R := g.neckField p (w.fld p h) j b
  let ut_f : PlaneCoord → I.R := fun y => u_f y - c_u
  let vt_f : PlaneCoord → I.R := fun y => v_f y - c_v
  let Ut_coord : PlaneCoord → FieldIdx I → ℝ := fun y => jetFieldEquiv I (ut_f y, fderiv ℝ ut_f y)
  let Vt_coord : PlaneCoord → FieldIdx I → ℝ := fun y => jetFieldEquiv I (vt_f y, fderiv ℝ vt_f y)
  let U_coord : PlaneCoord → FieldIdx I → ℝ := fun y a =>
    jetFieldEquiv I (c_u, (0 : PlaneCoord →L[ℝ] I.R)) a + Ut_coord y a
  let V_coord : PlaneCoord → FieldIdx I → ℝ := fun y a =>
    jetFieldEquiv I (c_v, (0 : PlaneCoord →L[ℝ] I.R)) a + Vt_coord y a
  let JU : List (Fin 2) → PlaneCoord → FieldIdx I → ℝ := fun u y a =>
    (if u = [] then jetFieldEquiv I (c_u, (0 : PlaneCoord →L[ℝ] I.R)) a else 0) + JUt u y a
  let JV : List (Fin 2) → PlaneCoord → FieldIdx I → ℝ := fun u y a =>
    (if u = [] then jetFieldEquiv I (c_v, (0 : PlaneCoord →L[ℝ] I.R)) a else 0) + JVt u y a
  have hU_cd : ContDiffOn ℝ ((g.D.k - 3 : ℕ) : WithTop ℕ∞) U_coord r.strip :=
    contDiffOn_const.add hUt_cd
  have hV_cd : ContDiffOn ℝ ((g.D.k - 3 : ℕ) : WithTop ℕ∞) V_coord r.strip :=
    contDiffOn_const.add hVt_cd
  have hJU_cov : HasCovJet r.strip 0 (g.D.k - 1) U_coord JU :=
    hasCovJet_add_const_pi r.isOpen_strip _ hJUt_cov
  have hJV_cov : HasCovJet r.strip 0 (g.D.k - 1) V_coord JV :=
    hasCovJet_add_const_pi r.isOpen_strip _ hJVt_cov
  -- Show `(u_f y, fderiv ℝ u_f y) = (c_u, 0) + (ut_f y, fderiv ℝ ut_f y)`
  have hU_eq : ∀ y : PlaneCoord, (u_f y, fderiv ℝ u_f y) =
      ((c_u, (0 : PlaneCoord →L[ℝ] I.R)) : JetField I) + (ut_f y, fderiv ℝ ut_f y) := fun y => by
    refine Prod.ext (by simp [ut_f]) ?_
    simp only [Prod.snd_add, zero_add]
    exact (fderiv_sub_const c_u).symm
  have hV_eq : ∀ y : PlaneCoord, (v_f y, fderiv ℝ v_f y) =
      ((c_v, (0 : PlaneCoord →L[ℝ] I.R)) : JetField I) + (vt_f y, fderiv ℝ vt_f y) := fun y => by
    refine Prod.ext (by simp [vt_f]) ?_
    simp only [Prod.snd_add, zero_add]
    exact (fderiv_sub_const c_v).symm
  have hU_coord_eq : ∀ y : PlaneCoord, U_coord y = jetFieldEquiv I (u_f y, fderiv ℝ u_f y) := fun y => by
    rw [hU_eq y, map_add]; rfl
  have hV_coord_eq : ∀ y : PlaneCoord, V_coord y = jetFieldEquiv I (v_f y, fderiv ℝ v_f y) := fun y => by
    rw [hV_eq y, map_add]; rfl
  -- Partition `r.period = E₁ ∪ E₂`
  let E₁ : Set PlaneCoord := {y ∈ r.period | r.distance y ≤ S₀}
  let E₂ : Set PlaneCoord := {y ∈ r.period | S₀ < r.distance y}
  let U₂ : Set PlaneCoord := {y ∈ r.strip | S₀ < r.distance y}
  have hU₂_open : IsOpen U₂ := r.isOpen_strip.inter (isOpen_lt continuous_const r.continuous_distance)
  have hU₂_sub : U₂ ⊆ r.strip := sep_subset _ _
  have hE₁_sub : E₁ ⊆ r.period := sep_subset _ _
  have hE₂_sub : E₂ ⊆ r.period := sep_subset _ _
  obtain ⟨hE₁_meas, hE₁_unit, hE₁_vol⟩ := collar_set_measure_le g p j hS₀_pos.le
  have hper_meas : MeasurableSet r.period := by
    by_cases ha : p.1 j = 0
    · simpa [r, neckKind, ha, PieceKind.region] using measurableSet_period_pos 0
    · simpa [r, neckKind, ha, PieceKind.region] using measurableSet_period_finite 0 (6 * length (p.1 j))
  have hE₂_meas : MeasurableSet E₂ :=
    hper_meas.inter (isOpen_lt continuous_const r.continuous_distance).measurableSet
  have hdisj : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun y h1 h2 => not_lt_of_ge h1.2 h2.2
  have hunion : r.period = E₁ ∪ E₂ := by
    ext y; simp only [E₁, E₂, mem_union, mem_setOf_eq]
    constructor
    · intro hy; by_cases hle : r.distance y ≤ S₀
      · exact Or.inl ⟨hy, hle⟩
      · exact Or.inr ⟨hy, lt_of_not_ge hle⟩
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
  have haeE₁ : ∀ᵐ y ∂(volume.restrict E₁), y ∈ r.strip :=
    ae_restrict_of_ae_restrict_of_subset (sep_subset _ _) hae
  have haeE₂_strip : ∀ᵐ y ∂(volume.restrict E₂), y ∈ r.strip :=
    ae_restrict_of_ae_restrict_of_subset (sep_subset _ _) hae
  have haeE₂ : ∀ᵐ y ∂(volume.restrict E₂), y ∈ U₂ := by
    filter_upwards [haeE₂_strip, ae_restrict_mem hE₂_meas] with y hy hy2 using ⟨hy, hy2.2⟩
  -- Check `z_glob` and `z_far` range inclusions
  let z_glob : PlaneCoord → FarWIdx I → ℝ := fun y =>
    Sum.elim (xJet g p j b y) (Sum.elim (U_coord y) (V_coord y))
  let Jz_glob : List (Fin 2) → PlaneCoord → FarWIdx I → ℝ := fun u y =>
    Sum.elim (Jx u y) (Sum.elim (JU u y) (JV u y))
  have hz_glob_cd : ContDiffOn ℝ ((g.D.k - 3 : ℕ) : WithTop ℕ∞) z_glob r.strip := by
    rw [contDiffOn_pi]; intro idx; rcases idx with a | a | a
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BaseIdx I => ℝ) a).contDiff.comp_contDiffOn hxJet_cd
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : FieldIdx I => ℝ) a).contDiff.comp_contDiffOn hU_cd
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : FieldIdx I => ℝ) a).contDiff.comp_contDiffOn hV_cd
  have hJz_glob_cov : HasCovJet r.strip 0 (g.D.k - 1) z_glob Jz_glob :=
    hasCovJet_sum_elim r.isOpen_strip hJx_cov (hasCovJet_sum_elim r.isOpen_strip hJU_cov hJV_cov)
  have hz_glob_K : ∀ y ∈ r.strip, z_glob y ∈ K_B j := by
    intro y hy
    have hy_int : y ∈ AtlasFamilyNeck.interior (p.1 j) := by rwa [← neckKind_strip_eq_interior]
    have hq_mem : ((AtlasFamilyNeck.position g p j b y, fderiv ℝ (AtlasFamilyNeck.position g p j b) y),
        (u_f y, fderiv ℝ u_f y), (v_f y, fderiv ℝ v_f y)) ∈ K_glob j := by
      refine ⟨hp_rem.1 j b y hy_int, ?_, ?_⟩
      · simp only [Metric.mem_closedBall, dist_zero_right]
        rw [hU_eq y]
        have h1 : ‖((c_u, (0 : PlaneCoord →L[ℝ] I.R)) : JetField I)‖ ≤ C_emb * ‖ξ‖ := by
          simpa [Prod.norm_def, norm_nonneg] using hc_u_norm
        calc ‖((c_u, (0 : PlaneCoord →L[ℝ] I.R)) : JetField I) + (ut_f y, fderiv ℝ ut_f y)‖
            ≤ ‖((c_u, (0 : PlaneCoord →L[ℝ] I.R)) : JetField I)‖ + ‖(ut_f y, fderiv ℝ ut_f y)‖ := norm_add_le _ _
          _ ≤ C_emb * ‖ξ‖ + C_emb * ‖ξ‖ := add_le_add h1 (hUt_pt y hy)
          _ ≤ 2 * C_emb * R' := by nlinarith [hCemb_pos]
          _ ≤ ρ / 4 := h2CR'.trans (min_le_left _ _)
      · simp only [Metric.mem_closedBall, dist_zero_right]
        rw [hV_eq y]
        have h1 : ‖((c_v, (0 : PlaneCoord →L[ℝ] I.R)) : JetField I)‖ ≤ C_emb * ‖h‖ := by
          simpa [Prod.norm_def, norm_nonneg] using hc_v_norm
        calc ‖((c_v, (0 : PlaneCoord →L[ℝ] I.R)) : JetField I) + (vt_f y, fderiv ℝ vt_f y)‖
            ≤ ‖((c_v, (0 : PlaneCoord →L[ℝ] I.R)) : JetField I)‖ + ‖(vt_f y, fderiv ℝ vt_f y)‖ := norm_add_le _ _
          _ ≤ C_emb * ‖h‖ + C_emb * ‖h‖ := add_le_add h1 (hVt_pt y hy)
          _ ≤ 2 * C_emb * R' := by nlinarith [hCemb_pos]
          _ ≤ ρ / 4 := h2CR'.trans (min_le_left _ _)
    refine ⟨_, hq_mem, ?_⟩
    funext idx; rcases idx with a | a | a
    · rfl
    · exact (congrFun (hU_coord_eq y) a).symm
    · exact (congrFun (hV_coord_eq y) a).symm
  -- Uniform `L^∞` and `WeightedL2On` bounds for `Jz_glob` on `r.period` (orders `≥ 1`)
  have hJz_glob_inf : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ g.D.k - 3 →
      ∀ᵐ y ∂(volume.restrict r.period), ‖Jz_glob u y‖ ≤ M_z := by
    intro u hu1 hu3
    have hne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
    filter_upwards [hae, hJUt_inf u hu3, hJVt_inf u hu3] with y hy hyU hyV
    rw [pi_norm_le_iff_of_nonneg hMz_nn]
    intro idx; rcases idx with a | a | a
    · have hexp1 : Real.exp (-r.distance y) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (cylinderRegion_distance_nonneg_of_mem_strip r hy))
      calc ‖Jx u y a‖ ≤ ‖Jx u y‖ := norm_le_pi_norm _ a
        _ ≤ M_x * Real.exp (-r.distance y) := hJx_pt u (by omega) y hy
        _ ≤ M_x * 1 := mul_le_mul_of_nonneg_left hexp1 hMx_pos.le
        _ = M_x := mul_one _
        _ ≤ M_z := le_max_left _ _
    · simp only [Jz_glob, Sum.elim_inr, Sum.elim_inl, JU, hne, ↓reduceIte, zero_add]
      calc ‖JUt u y a‖ ≤ ‖JUt u y‖ := norm_le_pi_norm _ a
        _ ≤ C_emb * ‖ξ‖ := hyU
        _ ≤ 2 * C_emb := by nlinarith [hCemb_pos, norm_nonneg ξ]
        _ ≤ M_z := le_max_right _ _
    · simp only [Jz_glob, Sum.elim_inr, JV, hne, ↓reduceIte, zero_add]
      calc ‖JVt u y a‖ ≤ ‖JVt u y‖ := norm_le_pi_norm _ a
        _ ≤ C_emb * ‖h‖ := hyV
        _ ≤ 2 * C_emb := by nlinarith [hCemb_pos, norm_nonneg h]
        _ ≤ M_z := le_max_right _ _
  have hJz_glob_l2 : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ g.D.k - 1 → ∀ a : FarWIdx I,
      WeightedL2On r g.D.δ r.period (fun y => Jz_glob u y a) L_z := by
    intro u hu1 hu2 a
    have hne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
    rcases a with idx | idx | idx
    · exact weightedL2On_mono (le_max_left _ _) (hJx_l2 u hu2 idx)
    · have heq : (fun y => Jz_glob u y (.inr (.inl idx))) = fun y => JUt u y idx := by
        funext y; simp [Jz_glob, JU, hne]
      rw [heq]
      exact weightedL2On_mono (hξ_1.trans (le_max_right _ _)) (hJUt_l2 u hu2 idx)
    · have heq : (fun y => Jz_glob u y (.inr (.inr idx))) = fun y => JVt u y idx := by
        funext y; simp [Jz_glob, JV, hne]
      rw [heq]
      exact weightedL2On_mono (hh_1.trans (le_max_right _ _)) (hJVt_l2 u hu2 idx)
  -- Collar bounds for `JV` on `E₁`
  have hJV_inf : ∀ v : List (Fin 2), v.length ≤ g.D.k - 3 → ∀ α : FieldIdx I,
      AEStronglyMeasurable (fun y => JV v y α) (volume.restrict E₁) ∧
      ∀ᵐ y ∂(volume.restrict E₁), ‖JV v y α‖ ≤ 2 * C_emb * ‖h‖ := by
    intro v hv α
    have hmeas : AEStronglyMeasurable (fun y => JV v y α) (volume.restrict E₁) := by
      have hm_vt : AEStronglyMeasurable (fun y => JVt v y α) (volume.restrict E₁) :=
        (hJVt_l2 v (by omega) α).2.1.mono_measure
          (Measure.restrict_mono (sep_subset r.period fun y => r.distance y ≤ S₀) le_rfl)
      exact aestronglyMeasurable_const.add hm_vt
    refine ⟨hmeas, ?_⟩
    have hvt_E1 : ∀ᵐ y ∂(volume.restrict E₁), ‖JVt v y‖ ≤ C_emb * ‖h‖ :=
      ae_restrict_of_ae_restrict_of_subset (sep_subset r.period fun y => r.distance y ≤ S₀) (hJVt_inf v hv)
    filter_upwards [hvt_E1] with y hy
    by_cases hv0 : v = []
    · simp only [JV, hv0, ↓reduceIte]
      have hcv_α : ‖jetFieldEquiv I (c_v, (0 : PlaneCoord →L[ℝ] I.R)) α‖ ≤ C_emb * ‖h‖ := by
        rcases α with a | ⟨e, a⟩
        · change ‖c_v a‖ ≤ C_emb * ‖h‖
          exact (norm_le_pi_norm c_v a).trans hc_v_norm
        · change ‖(0 : ℝ)‖ ≤ C_emb * ‖h‖; simp; positivity
      calc ‖jetFieldEquiv I (c_v, (0 : PlaneCoord →L[ℝ] I.R)) α + JVt [] y α‖
          ≤ ‖jetFieldEquiv I (c_v, (0 : PlaneCoord →L[ℝ] I.R)) α‖ + ‖JVt [] y α‖ := norm_add_le _ _
        _ ≤ C_emb * ‖h‖ + C_emb * ‖h‖ := add_le_add hcv_α ((norm_le_pi_norm _ α).trans (hv0 ▸ hy))
        _ = 2 * C_emb * ‖h‖ := by ring
    · simp only [JV, hv0, ↓reduceIte, zero_add]
      calc ‖JVt v y α‖ ≤ ‖JVt v y‖ := norm_le_pi_norm _ α
        _ ≤ C_emb * ‖h‖ := hy
        _ ≤ 2 * C_emb * ‖h‖ := by nlinarith [hCemb_pos, norm_nonneg h]
  have hJV_l2_E1 : ∀ v : List (Fin 2), v.length ≤ g.D.k - 1 → ∀ α : FieldIdx I,
      WeightedL2On r g.D.δ E₁ (fun y => JV v y α) (C_col * ‖h‖) := by
    intro v hv α
    by_cases hv0 : v = []
    · subst hv0
      have hinf := hJV_inf [] (by simp) α
      have hw_ae : ∀ᵐ y ∂(volume.restrict E₁), Real.exp (2 * g.D.δ * r.distance y) ≤
          Real.exp (2 * g.D.δ * S₀) := by
        filter_upwards [ae_restrict_mem hE₁_meas] with y hy
        exact Real.exp_le_exp.mpr (by nlinarith [hy.2])
      have h1 := weightedL2On_of_ae_bound_unit (M := 2 * C_emb * ‖h‖)
        (W := Real.exp (2 * g.D.δ * S₀)) (V := 2 * S₀) (by positivity) (Real.exp_pos _).le (by linarith)
        hE₁_unit hE₁_vol hinf.1 hinf.2 hw_ae
      refine weightedL2On_mono ?_ h1
      calc 2 * C_emb * ‖h‖ * Real.sqrt (Real.exp (2 * g.D.δ * S₀) * (2 * S₀))
          = (2 * C_emb * Real.sqrt (Real.exp (2 * g.D.δ * S₀) * (2 * S₀))) * ‖h‖ := by ring
        _ ≤ C_col * ‖h‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg h)
    · have heq : (fun y => JV v y α) = fun y => JVt v y α := by funext y; simp [JV, hv0]
      rw [heq]
      have h1 := weightedL2On_mono_set hE₁_sub (hJVt_l2 v hv α)
      refine weightedL2On_mono ?_ h1
      calc ‖h‖ = 1 * ‖h‖ := (one_mul _).symm
        _ ≤ C_col * ‖h‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg h)
  -- Far-neck input `z_far` and `W_coord` on `U₂`
  let W_coord : PlaneCoord → FarWIdx I → ℝ := fun y =>
    Sum.elim (xJet g p j b y) (Sum.elim (Ut_coord y) (Vt_coord y))
  let JW : List (Fin 2) → PlaneCoord → FarWIdx I → ℝ := fun u y =>
    Sum.elim (Jx u y) (Sum.elim (JUt u y) (JVt u y))
  let z_far : PlaneCoord → FarZIdx I → ℝ := fun y =>
    Sum.elim (W_coord y) (Sum.elim c_u c_v)
  let Jz_far : List (Fin 2) → PlaneCoord → FarZIdx I → ℝ := fun u y =>
    Sum.elim (JW u y) (fun a => if u = [] then Sum.elim c_u c_v a else 0)
  have hW_cd : ContDiffOn ℝ ((g.D.k - 3 : ℕ) : WithTop ℕ∞) W_coord U₂ := by
    rw [contDiffOn_pi]; intro idx; rcases idx with a | a | a
    · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BaseIdx I => ℝ) a).contDiff.comp_contDiffOn hxJet_cd).mono hU₂_sub
    · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : FieldIdx I => ℝ) a).contDiff.comp_contDiffOn hUt_cd).mono hU₂_sub
    · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : FieldIdx I => ℝ) a).contDiff.comp_contDiffOn hVt_cd).mono hU₂_sub
  have hz_far_cd : ContDiffOn ℝ ((g.D.k - 3 : ℕ) : WithTop ℕ∞) z_far U₂ := by
    rw [contDiffOn_pi]; intro idx; rcases idx with a | a | a
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : FarWIdx I => ℝ) a).contDiff.comp_contDiffOn hW_cd
    · exact contDiffOn_const
    · exact contDiffOn_const
  have hJW_cov : HasCovJet U₂ 0 (g.D.k - 1) W_coord JW :=
    hasCovJet_mono r.isOpen_strip hU₂_sub
      (hasCovJet_sum_elim r.isOpen_strip hJx_cov (hasCovJet_sum_elim r.isOpen_strip hJUt_cov hJVt_cov))
  have hJz_far_cov : HasCovJet U₂ 0 (g.D.k - 1) z_far Jz_far :=
    hasCovJet_sum_elim hU₂_open hJW_cov (hasCovJet_const_pi hU₂_open (g.D.k - 1) (Sum.elim c_u c_v))
  have hz_far_K : ∀ y ∈ U₂, z_far y ∈ K_H j := by
    intro y hy
    have hxb_eta : ‖(flatPlane g p j b y, fderiv ℝ (flatPlane g p j b) y)‖ ≤ η := by
      have h0 := hCbase p hp j b hb y hy.1 [] (Nat.zero_le _)
      have hd0 := hCbase p hp j b hb y hy.1 [0] (by simp; omega)
      have hd1 := hCbase p hp j b hb y hy.1 [1] (by simp; omega)
      have hfd := norm_fderiv_le_of_partialWord (mul_nonneg hCbase_pos.le (Real.exp_pos _).le) hd0 hd1
      have hlog : Real.log (2 * C_base / η) < r.distance y := by
        have : Real.log (2 * C_base / η) + 1 ≤ S₀ := le_max_right _ _
        linarith [hy.2]
      have hexp : (2 * C_base) * Real.exp (-r.distance y) ≤ η := by
        have h1 : 2 * C_base / η ≤ Real.exp (r.distance y) := by
          rw [← Real.exp_log (by positivity : 0 < 2 * C_base / η)]
          exact Real.exp_le_exp.mpr hlog.le
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        have h2 := (div_le_iff₀ hη_pos).mp h1
        linarith [mul_comm (Real.exp (r.distance y)) η]
      rw [Prod.norm_def, max_le_iff]
      refine ⟨?_, by linarith [hfd, hexp]⟩
      have h0' : ‖flatPlane g p j b y‖ ≤ C_base * Real.exp (-r.distance y) := h0
      linarith [mul_nonneg hCbase_pos.le (Real.exp_pos (-r.distance y)).le]
    have hmem : (((flatPlane g p j b y, fderiv ℝ (flatPlane g p j b) y),
        (ut_f y, fderiv ℝ ut_f y), (vt_f y, fderiv ℝ vt_f y)), (c_u, c_v)) ∈ K_far j := by
      refine ⟨⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hxb_eta,
        ?_, ?_⟩, ?_, ?_⟩
      · simp only [Metric.mem_closedBall, dist_zero_right]
        exact (hUt_pt y hy.1).trans (by nlinarith [hCemb_pos, h2CR'.trans (min_le_left _ _)])
      · simp only [Metric.mem_closedBall, dist_zero_right]
        exact (hVt_pt y hy.1).trans (by nlinarith [hCemb_pos, h2CR'.trans (min_le_left _ _)])
      · simpa [Metric.mem_closedBall, dist_zero_right] using hcu_le.trans (min_le_left _ _)
      · simpa [Metric.mem_closedBall, dist_zero_right] using hcv_le.trans (min_le_left _ _)
    refine ⟨_, hmem, ?_⟩
    funext idx; rcases idx with a | a | a
    · rcases a with a | a | a <;> rfl
    · rfl
    · rfl
  -- Bounds for `JW` and `Jz_far` on `E₂`
  have hJW_inf_E2 : ∀ u : List (Fin 2), u.length ≤ g.D.k - 3 →
      ∀ᵐ y ∂(volume.restrict E₂), ‖JW u y‖ ≤ M_z := by
    intro u hu
    filter_upwards [haeE₂_strip, ae_restrict_of_ae_restrict_of_subset hE₂_sub (hJUt_inf u hu),
      ae_restrict_of_ae_restrict_of_subset hE₂_sub (hJVt_inf u hu)] with y hy hyU hyV
    rw [pi_norm_le_iff_of_nonneg hMz_nn]
    intro idx; rcases idx with a | a | a
    · have hexp1 : Real.exp (-r.distance y) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (cylinderRegion_distance_nonneg_of_mem_strip r hy))
      calc ‖Jx u y a‖ ≤ ‖Jx u y‖ := norm_le_pi_norm _ a
        _ ≤ M_x * Real.exp (-r.distance y) := hJx_pt u (by omega) y hy
        _ ≤ M_x * 1 := mul_le_mul_of_nonneg_left hexp1 hMx_pos.le
        _ = M_x := mul_one _
        _ ≤ M_z := le_max_left _ _
    · calc ‖JUt u y a‖ ≤ ‖JUt u y‖ := norm_le_pi_norm _ a
        _ ≤ C_emb * ‖ξ‖ := hyU
        _ ≤ 2 * C_emb := by nlinarith [hCemb_pos, norm_nonneg ξ]
        _ ≤ M_z := le_max_right _ _
    · calc ‖JVt u y a‖ ≤ ‖JVt u y‖ := norm_le_pi_norm _ a
        _ ≤ C_emb * ‖h‖ := hyV
        _ ≤ 2 * C_emb := by nlinarith [hCemb_pos, norm_nonneg h]
        _ ≤ M_z := le_max_right _ _
  have hJW_l2_E2 : ∀ u : List (Fin 2), u.length ≤ g.D.k - 1 → ∀ γ : FarWIdx I,
      WeightedL2On r g.D.δ E₂ (fun y => JW u y γ) L_z := by
    intro u hu γ
    rcases γ with idx | idx | idx
    · exact weightedL2On_mono (le_max_left _ _) (weightedL2On_mono_set (sep_subset _ _) (hJx_l2 u hu idx))
    · exact weightedL2On_mono (hξ_1.trans (le_max_right _ _))
        (weightedL2On_mono_set (sep_subset _ _) (hJUt_l2 u hu idx))
    · exact weightedL2On_mono (hh_1.trans (le_max_right _ _))
        (weightedL2On_mono_set (sep_subset _ _) (hJVt_l2 u hu idx))
  have hJz_far_inf : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ g.D.k - 3 →
      ∀ᵐ y ∂(volume.restrict E₂), ‖Jz_far u y‖ ≤ M_z := by
    intro u hu1 hu3
    have hne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
    filter_upwards [hJW_inf_E2 u hu3] with y hy
    rw [pi_norm_le_iff_of_nonneg hMz_nn]
    intro idx; rcases idx with a | a | a
    · exact (norm_le_pi_norm (JW u y) a).trans hy
    · simp [Jz_far, hne, hMz_nn]
    · simp [Jz_far, hne, hMz_nn]
  have hJz_far_l2 : ∀ u : List (Fin 2), 1 ≤ u.length → u.length ≤ g.D.k - 1 → ∀ a : FarZIdx I,
      WeightedL2On r g.D.δ E₂ (fun y => Jz_far u y a) L_z := by
    intro u hu1 hu2 a
    have hne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
    rcases a with idx | idx | idx
    · exact hJW_l2_E2 u hu2 idx
    · simpa [Jz_far, hne] using weightedL2On_mono hLz_nn (weightedL2On_zero r g.D.δ E₂)
    · simpa [Jz_far, hne] using weightedL2On_mono hLz_nn (weightedL2On_zero r g.D.δ E₂)
  -- Coordinatewise assembly for each `i : Row I`
  have hcoord : ∀ i : Row I,
      ∃ J : List (Fin 2) → PlaneCoord → Fin 1 → ℝ,
        HasCovJet r.strip 0 (g.D.k - 1) (fun y _ => g.neckForm p (remForm w p ξ h) j b y i) J ∧
        ∀ u : List (Fin 2), u.length ≤ g.D.k - 1 →
          WeightedL2On r g.D.δ r.period (fun y => J u y 0) (B_tot * ‖h‖ ^ 2) := by
    intro i
    -- (A) Global jet `J_glob` on `r.strip` + `E₁` bound
    obtain ⟨J_glob, hJ_glob_cov0, hJ_glob_E1_raw⟩ := piece_double_sum_bilin
      r.isOpen_strip haeE₁ (hΩB_open j) (hKB_sub j)
      (F := fun α β => B_pi (j, i, α, β)) (fun α β => hBpi_cd (j, i, α, β)) hk6
      hz_glob_cd hz_glob_K hJz_glob_cov hV_cd hJV_cov
      hMB_pos.le hMz_nn hLz_nn (by positivity : 0 ≤ 2 * C_emb * ‖h‖) (by positivity : 0 ≤ C_col * ‖h‖)
      (fun α β => hMB_bd (j, i, α, β))
      (fun u hu1 hu3 => ae_restrict_of_ae_restrict_of_subset (sep_subset _ _) (hJz_glob_inf u hu1 hu3))
      (fun u hu1 hu2 a => weightedL2On_mono_set (sep_subset _ _) (hJz_glob_l2 u hu1 hu2 a))
      hJV_inf hJV_l2_E1
    have hrem_eq_glob : (fun y (_ : Fin 1) => ∑ α : FieldIdx I, ∑ β : FieldIdx I,
          B_pi (j, i, α, β) (z_glob y) * (V_coord y α * V_coord y β)) =ᵐ[volume.restrict r.strip]
        (fun y (_ : Fin 1) => g.neckForm p (remForm w p ξ h) j b y i) := by
      filter_upwards [ae_restrict_mem r.isOpen_strip.measurableSet] with y hy
      funext _
      have hy_int : y ∈ AtlasFamilyNeck.interior (p.1 j) := by rwa [← neckKind_strip_eq_interior]
      rw [(hp_rem.2 ξ (hξ.trans hR'_le_R) h (hh.trans hR'_le_R) j b).2.2 y hy_int]
      have hinv : (farWEquiv g j).symm (z_glob y) =
          ((AtlasFamilyNeck.position g p j b y, fderiv ℝ (AtlasFamilyNeck.position g p j b) y),
           (u_f y, fderiv ℝ u_f y), (v_f y, fderiv ℝ v_f y)) := by
        apply (farWEquiv g j).injective
        rw [(farWEquiv g j).apply_symm_apply]
        funext idx; rcases idx with a | a | a
        · rfl
        · exact congrFun (hU_coord_eq y) a
        · exact congrFun (hV_coord_eq y) a
      have hseg : ((AtlasFamilyNeck.position g p j b y, fderiv ℝ (AtlasFamilyNeck.position g p j b) y),
          (u_f y, fderiv ℝ u_f y), (v_f y, fderiv ℝ v_f y)) ∈ segOpen (U j) := by
        rw [← hinv]; exact hKB_sub j (hz_glob_K y hy)
      rw [remOp_eq_Bcoord_sum (hKU j).2.1 (hKU j).2.2.2 hseg i]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      simp only [B_pi, hinv, hV_coord_eq y]; ring
    have hJ_glob_cov : HasCovJet r.strip 0 (g.D.k - 1)
        (fun y _ => g.neckForm p (remForm w p ξ h) j b y i) J_glob :=
      fun u hu => chartWeakCovWord_congr_f_pb hrem_eq_glob u _ (hJ_glob_cov0 u hu)
    -- (B) Far-neck jet `J_far` on `U₂` + `E₂` bound
    have hVt_inf_E2 : ∀ v : List (Fin 2), v.length ≤ g.D.k - 3 → ∀ α : FieldIdx I,
        AEStronglyMeasurable (fun y => JVt v y α) (volume.restrict E₂) ∧
        ∀ᵐ y ∂(volume.restrict E₂), ‖JVt v y α‖ ≤ C_emb * ‖h‖ := fun v hv α =>
      ⟨(hJVt_l2 v (by omega) α).2.1.mono_measure (Measure.restrict_mono hE₂_sub le_rfl),
        (ae_restrict_of_ae_restrict_of_subset hE₂_sub (hJVt_inf v hv)).mono
          fun y hy => (norm_le_pi_norm _ α).trans hy⟩
    have hcv_bd : ∀ b₁ : G.UnitFrame (I := I), |c_v b₁| ≤ C_emb * ‖h‖ := fun b₁ => by
      rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm c_v b₁).trans hc_v_norm
    have hJz_glob_U2 : HasCovJet U₂ 0 (g.D.k - 1) z_glob Jz_glob :=
      hasCovJet_mono r.isOpen_strip hU₂_sub hJz_glob_cov
    have hJVt_U2 : HasCovJet U₂ 0 (g.D.k - 1) Vt_coord JVt :=
      hasCovJet_mono r.isOpen_strip hU₂_sub hJVt_cov
    -- Term A
    obtain ⟨J_A, hJA_cov, hJA_l2⟩ := piece_triple_sum_linear
      hU₂_open haeE₂ (hΩH_open j) (hKH_sub j)
      (F := fun γ b₁ b₂ => H_pi (j, i, γ, b₁, b₂)) (fun γ b₁ b₂ => hHpi_cd (j, i, γ, b₁, b₂))
      c_v hk6 hz_far_cd hz_far_K hJz_far_cov hW_cd hJW_cov
      hMH_pos.le hMz_nn hLz_nn (by positivity : 0 ≤ C_emb * ‖h‖) hcv_bd
      (fun γ b₁ b₂ => hMH_bd (j, i, γ, b₁, b₂)) hJz_far_inf hJz_far_l2
      (fun v hv γ => ⟨(hJW_l2_E2 v (by omega) γ).2.1,
        (hJW_inf_E2 v hv).mono fun y hy => (norm_le_pi_norm _ γ).trans hy⟩)
      hJW_l2_E2
    -- Term B
    obtain ⟨J_B, hJB_cov, hJB_l2⟩ := piece_double_sum_linear
      hU₂_open haeE₂ (hΩB_open j) (hKB_sub j)
      (F := fun b₁ β => B_pi (j, i, .inl b₁, β)) (fun b₁ β => hBpi_cd (j, i, .inl b₁, β))
      (fun _ β => β) (fun b₁ _ => c_v b₁) hk6
      (hz_glob_cd.mono hU₂_sub) (fun y hy => hz_glob_K y hy.1) hJz_glob_U2
      (hVt_cd.mono hU₂_sub) hJVt_U2
      hMB_pos.le hMz_nn hLz_nn (by positivity : 0 ≤ C_emb * ‖h‖) (norm_nonneg h)
      (by positivity : 0 ≤ C_emb * ‖h‖) (fun b₁ _ => hcv_bd b₁)
      (fun b₁ β => hMB_bd (j, i, .inl b₁, β))
      (fun u hu1 hu3 => ae_restrict_of_ae_restrict_of_subset (sep_subset _ _) (hJz_glob_inf u hu1 hu3))
      (fun u hu1 hu2 a => weightedL2On_mono_set (sep_subset _ _) (hJz_glob_l2 u hu1 hu2 a))
      hVt_inf_E2 (fun v hv α => weightedL2On_mono_set (sep_subset _ _) (hJVt_l2 v hv α))
    -- Term C
    obtain ⟨J_C, hJC_cov, hJC_l2⟩ := piece_double_sum_linear
      hU₂_open haeE₂ (hΩB_open j) (hKB_sub j)
      (F := fun α b₂ => B_pi (j, i, α, .inl b₂)) (fun α b₂ => hBpi_cd (j, i, α, .inl b₂))
      (fun α _ => α) (fun _ b₂ => c_v b₂) hk6
      (hz_glob_cd.mono hU₂_sub) (fun y hy => hz_glob_K y hy.1) hJz_glob_U2
      (hVt_cd.mono hU₂_sub) hJVt_U2
      hMB_pos.le hMz_nn hLz_nn (by positivity : 0 ≤ C_emb * ‖h‖) (norm_nonneg h)
      (by positivity : 0 ≤ C_emb * ‖h‖) (fun _ b₂ => hcv_bd b₂)
      (fun α b₂ => hMB_bd (j, i, α, .inl b₂))
      (fun u hu1 hu3 => ae_restrict_of_ae_restrict_of_subset (sep_subset _ _) (hJz_glob_inf u hu1 hu3))
      (fun u hu1 hu2 a => weightedL2On_mono_set (sep_subset _ _) (hJz_glob_l2 u hu1 hu2 a))
      hVt_inf_E2 (fun v hv α => weightedL2On_mono_set (sep_subset _ _) (hJVt_l2 v hv α))
    -- Term D
    obtain ⟨J_D, hJD_cov, hJD_l2⟩ := piece_double_sum_bilin
      hU₂_open haeE₂ (hΩB_open j) (hKB_sub j)
      (F := fun α β => B_pi (j, i, α, β)) (fun α β => hBpi_cd (j, i, α, β)) hk6
      (hz_glob_cd.mono hU₂_sub) (fun y hy => hz_glob_K y hy.1) hJz_glob_U2
      (hVt_cd.mono hU₂_sub) hJVt_U2
      hMB_pos.le hMz_nn hLz_nn (by positivity : 0 ≤ C_emb * ‖h‖) (norm_nonneg h)
      (fun α β => hMB_bd (j, i, α, β))
      (fun u hu1 hu3 => ae_restrict_of_ae_restrict_of_subset (sep_subset _ _) (hJz_glob_inf u hu1 hu3))
      (fun u hu1 hu2 a => weightedL2On_mono_set (sep_subset _ _) (hJz_glob_l2 u hu1 hu2 a))
      hVt_inf_E2 (fun v hv α => weightedL2On_mono_set (sep_subset _ _) (hJVt_l2 v hv α))
    -- Sum `J_A + J_B + J_C + J_D`
    have hJA_l2' : ∀ u, u.length ≤ g.D.k - 1 → WeightedL2On r g.D.δ E₂ (fun y => J_A u y 0) (B_A * ‖h‖ ^ 2) :=
      fun u hu => weightedL2On_mono
        (le_of_eq (by dsimp only [B_A, B_A_term, C_H_A, C_H_L]; ring)) (hJA_l2 u hu)
    have hJB_l2' : ∀ u, u.length ≤ g.D.k - 1 → WeightedL2On r g.D.δ E₂ (fun y => J_B u y 0) (B_B * ‖h‖ ^ 2) :=
      fun u hu => weightedL2On_mono
        (le_of_eq (by dsimp only [B_B, B_B_term, C_B_A, C_B_L]; ring)) (hJB_l2 u hu)
    have hJC_l2' : ∀ u, u.length ≤ g.D.k - 1 → WeightedL2On r g.D.δ E₂ (fun y => J_C u y 0) (B_C * ‖h‖ ^ 2) :=
      fun u hu => weightedL2On_mono
        (le_of_eq (by dsimp only [B_C, B_B_term, C_B_A, C_B_L]; ring)) (hJC_l2 u hu)
    have hJD_l2' : ∀ u, u.length ≤ g.D.k - 1 → WeightedL2On r g.D.δ E₂ (fun y => J_D u y 0) (B_D * ‖h‖ ^ 2) :=
      fun u hu => weightedL2On_mono
        (le_of_eq (by dsimp only [B_D, B_D_term, C_B_A, C_B_L, M_Vt2, L_Vt2]; ring)) (hJD_l2 u hu)
    obtain ⟨J_AB, hJAB_cov, hJAB_l2⟩ := add_cov_l2 hU₂_open hJA_cov hJB_cov hJA_l2' hJB_l2'
    obtain ⟨J_ABC, hJABC_cov, hJABC_l2⟩ := add_cov_l2 hU₂_open hJAB_cov hJC_cov hJAB_l2 hJC_l2'
    obtain ⟨J_far, hJfar_cov0, hJfar_l2⟩ := add_cov_l2 hU₂_open hJABC_cov hJD_cov hJABC_l2 hJD_l2'
    -- Identify `J_far` with `g.neckForm p (remForm w p ξ h) j b · i` on `U₂`
    have hrem_eq_far : (fun y (_ : Fin 1) =>
          ((∑ γ : FarWIdx I, ∑ b₁ : G.UnitFrame (I := I), ∑ b₂ : G.UnitFrame (I := I),
              (c_v b₁ * c_v b₂) * (H_pi (j, i, γ, b₁, b₂) (z_far y) * W_coord y γ)) +
            (∑ b₁ : G.UnitFrame (I := I), ∑ β : FieldIdx I,
              c_v b₁ * (B_pi (j, i, .inl b₁, β) (z_glob y) * Vt_coord y β))) +
            (∑ α : FieldIdx I, ∑ b₂ : G.UnitFrame (I := I),
              c_v b₂ * (B_pi (j, i, α, .inl b₂) (z_glob y) * Vt_coord y α)) +
            (∑ α : FieldIdx I, ∑ β : FieldIdx I,
              B_pi (j, i, α, β) (z_glob y) * (Vt_coord y α * Vt_coord y β))) =ᵐ[volume.restrict U₂]
        (fun y (_ : Fin 1) => g.neckForm p (remForm w p ξ h) j b y i) := by
      filter_upwards [ae_restrict_mem hU₂_open.measurableSet] with y hy
      funext _
      have hy_int : y ∈ AtlasFamilyNeck.interior (p.1 j) := by
        rw [← neckKind_strip_eq_interior]; exact hy.1
      rw [(hp_rem.2 ξ (hξ.trans hR'_le_R) h (hh.trans hR'_le_R) j b).2.2 y hy_int, hU_eq y, hV_eq y]
      have hinv_far : (farZEquiv g j).symm (z_far y) =
          (((AtlasFamilyNeck.position g p j b y, fderiv ℝ (AtlasFamilyNeck.position g p j b) y),
            (ut_f y, fderiv ℝ ut_f y), (vt_f y, fderiv ℝ vt_f y)), (c_u, c_v)) := by
        apply (farZEquiv g j).injective
        rw [(farZEquiv g j).apply_symm_apply]
        funext idx; rcases idx with a | a | a
        · rcases a with a | a | a <;> rfl
        · rfl
        · rfl
      have hfar_mem : (((AtlasFamilyNeck.position g p j b y, fderiv ℝ (AtlasFamilyNeck.position g p j b) y),
            (ut_f y, fderiv ℝ ut_f y), (vt_f y, fderiv ℝ vt_f y)), (c_u, c_v)) ∈ farSegOpen (U j) := by
        rw [← hinv_far]; exact hKH_sub j (hz_far_K y hy)
      have hinv_glob : (farWEquiv g j).symm (z_glob y) =
          ((AtlasFamilyNeck.position g p j b y, fderiv ℝ (AtlasFamilyNeck.position g p j b) y),
           ((c_u, (0 : PlaneCoord →L[ℝ] I.R)) : JetField I) + (ut_f y, fderiv ℝ ut_f y),
           ((c_v, (0 : PlaneCoord →L[ℝ] I.R)) : JetField I) + (vt_f y, fderiv ℝ vt_f y)) := by
        apply (farWEquiv g j).injective
        rw [(farWEquiv g j).apply_symm_apply]
        funext idx; rcases idx with a | a | a
        · rfl
        · rw [← hU_eq y]; exact congrFun (hU_coord_eq y) a
        · rw [← hV_eq y]; exact congrFun (hV_coord_eq y) a
      have hW_eq : ∀ γ : FarWIdx I, W_coord y γ =
          farWEquiv g j ((AtlasFamilyNeck.position g p j b y, fderiv ℝ (AtlasFamilyNeck.position g p j b) y),
            (ut_f y, fderiv ℝ ut_f y), (vt_f y, fderiv ℝ vt_f y)) γ := fun γ => by
        rcases γ with a | a | a <;> rfl
      rw [remOp_far_decomp g j (hKU j).2.1 (hKU j).2.2.2 hfar_mem hvan_uv i]
      simp only [H_pi, B_pi, hinv_far, hinv_glob, hW_eq, Vt_coord]
    have hJfar_cov : HasCovJet U₂ 0 (g.D.k - 1)
        (fun y _ => g.neckForm p (remForm w p ξ h) j b y i) J_far :=
      fun u hu => chartWeakCovWord_congr_f_pb hrem_eq_far u _ (hJfar_cov0 u hu)
    -- Patch `E₁` and `E₂` using uniqueness of weak jets on `U₂`
    have hJ_glob_U2 : HasCovJet U₂ 0 (g.D.k - 1)
        (fun y _ => g.neckForm p (remForm w p ξ h) j b y i) J_glob :=
      hasCovJet_mono r.isOpen_strip hU₂_sub hJ_glob_cov
    refine ⟨J_glob, hJ_glob_cov, fun u hu => ?_⟩
    have hae_U2 : ∀ᵐ y ∂(volume.restrict U₂), J_far u y = J_glob u y :=
      chartWeakCovWord_zero_ae_unique hU₂_open u EventuallyEq.rfl (hJfar_cov u hu) (hJ_glob_U2 u hu)
    rw [ae_restrict_iff' hU₂_open.measurableSet] at hae_U2
    have hae_E2 : (fun y => J_far u y 0) =ᵐ[volume.restrict E₂] (fun y => J_glob u y 0) := by
      filter_upwards [haeE₂, ae_restrict_of_ae hae_U2] with y hy hyeq using congrFun (hyeq hy) 0
    have hE1_bd : WeightedL2On r g.D.δ E₁ (fun y => J_glob u y 0) (B_col * ‖h‖ ^ 2) :=
      weightedL2On_mono
        (le_of_eq (by dsimp only [B_col, B_col_term, C_B_A, C_B_L, M_V2, L_V2_col]; ring))
        (hJ_glob_E1_raw u hu)
    have hE2_bd : WeightedL2On r g.D.δ E₂ (fun y => J_glob u y 0) (B_far * ‖h‖ ^ 2) :=
      weightedL2On_congr_ae hae_E2
        (weightedL2On_mono (le_of_eq (by dsimp only [B_far]; ring)) (hJfar_l2 u hu))
    rw [hunion]
    exact weightedL2On_mono (le_of_eq (by dsimp only [B_tot]; ring))
      (weightedL2On_union hE₁_meas hE₂_meas hdisj hE1_bd hE2_bd)
  choose Jc hJc_cov hJc_l2 using hcoord
  have hJ_all : HasCovJet r.strip 0 (g.D.k - 1) (g.neckForm p (remForm w p ξ h) j b)
      (fun u y l => Jc l u y 0) :=
    hasCovJet_pi_of_coord r.isOpen_strip Jc hJc_cov
  obtain ⟨s, hs_norm, hs_le⟩ := hasPieceNormSq_bound_of_weightedL2On
    (B := B_tot * ‖h‖ ^ 2) (by positivity) hJ_all hae (fun u hu l => hJc_l2 l u hu)
  refine ⟨s, hs_norm, hs_le.trans ?_⟩
  calc ((((g.D.k - 1 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (g.D.k - 1) * (Fintype.card (Row I) : ℝ) *
          (B_tot * ‖h‖ ^ 2) ^ 2)
      = (((((g.D.k - 1 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (g.D.k - 1) * (Fintype.card (Row I) : ℝ)) * B_tot ^ 2) *
          ‖h‖ ^ 4 := by ring
    _ ≤ C_piece * ‖h‖ ^ 4 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Sobolev
