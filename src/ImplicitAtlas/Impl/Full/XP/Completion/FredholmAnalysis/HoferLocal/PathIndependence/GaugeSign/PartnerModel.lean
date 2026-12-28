import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign.ComplexLinear
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign.ConstOrbit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation.Model
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Weighted.Basic
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.End

/-!
# Constant complex-linear cylindrical elliptic partner and `Jm` isometries

Given a Floer cylindrical presentation `D = cylD C Cn hN reg E` with `0 < C.d`:
1. Constructs the constant complex-linear partner `constCylD` sharing identical surface, atlas,
   bundles, collars, frames, `srcSections`, `tgtSections`, `srcNorm`, and `tgtNorm` with `D`, and
   proves its admissibility `constCylD_admissible`.
2. Proves that pointwise multiplication by `Jm d` preserves `srcSections`, `tgtSections`, `srcNorm`,
   `tgtNorm`, and weak solutions of `constCylD`.
3. Provides universal `IsClassRealization` constructors `isoOfRealization` and
   `complexStructOfRealization` producing exact linear isometries between realizations.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign

open Set Filter MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Weighted
open scoped ENNReal ContDiff Manifold Topology Matrix

/-! ### 1. Universal `IsClassRealization` isometries -/

section RealizationIso

variable {T X₁ X₂ : Type} [AddCommGroup T] [Module ℝ T]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  {rel₁ : X₁ → T → Prop} {rel₂ : X₂ → T → Prop}
  {carrier : Set T} {nrm : T → ℝ}

private lemma rel_sub_of_realization {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {rel : X → T → Prop} (r : IsClassRealization X rel carrier nrm)
    {x y : X} {s t : T} (hx : rel x s) (hy : rel y t) :
    rel (x - y) (s - t) := by
  have h := r.rel_add x (-1 • y) s (-1 • t) hx (r.rel_smul (-1) y t hy)
  rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h

/-- Canonical linear isometry between any two realizations of the same `(carrier, nrm)`. -/
def isoOfRealization (r₁ : IsClassRealization X₁ rel₁ carrier nrm)
    (r₂ : IsClassRealization X₂ rel₂ carrier nrm) : X₁ ≃L[ℝ] X₂ := by
  have hrel : ∀ x : X₁, ∃ y : X₂, ∀ t, rel₁ x t → rel₂ y t := by
    intro x
    obtain ⟨t₀, ht₀⟩ := r₁.exists_rep x
    obtain ⟨y, hy⟩ := r₂.surj t₀ (r₁.rep_mem x t₀ ht₀)
    refine ⟨y, fun t ht => ?_⟩
    obtain ⟨y', hy'⟩ := r₂.surj t (r₁.rep_mem x t ht)
    have h0 : rel₁ 0 (t₀ - t) := by simpa [sub_self] using rel_sub_of_realization r₁ ht₀ ht
    have hn0 : nrm (t₀ - t) = 0 := by rw [← r₁.norm_rep 0 (t₀ - t) h0, norm_zero]
    have hsub := rel_sub_of_realization r₂ hy hy'
    have heq : y = y' := sub_eq_zero.mp (norm_eq_zero.mp (by rw [r₂.norm_rep _ _ hsub, hn0]))
    rwa [heq]
  choose fwd hfwd using hrel
  have hrel' : ∀ y : X₂, ∃ x : X₁, ∀ t, rel₂ y t → rel₁ x t := by
    intro y
    obtain ⟨t₀, ht₀⟩ := r₂.exists_rep y
    obtain ⟨x, hx⟩ := r₁.surj t₀ (r₂.rep_mem y t₀ ht₀)
    refine ⟨x, fun t ht => ?_⟩
    obtain ⟨x', hx'⟩ := r₁.surj t (r₂.rep_mem y t ht)
    have h0 : rel₂ 0 (t₀ - t) := by simpa [sub_self] using rel_sub_of_realization r₂ ht₀ ht
    have hn0 : nrm (t₀ - t) = 0 := by rw [← r₂.norm_rep 0 (t₀ - t) h0, norm_zero]
    have hsub := rel_sub_of_realization r₁ hx hx'
    have heq : x = x' := sub_eq_zero.mp (norm_eq_zero.mp (by rw [r₁.norm_rep _ _ hsub, hn0]))
    rwa [heq]
  choose inv hinv using hrel'
  let e : X₁ ≃ₗᵢ[ℝ] X₂ :=
    { toFun := fwd
      invFun := inv
      map_add' := fun x₁ x₂ => by
        obtain ⟨t₁, ht₁⟩ := r₁.exists_rep x₁
        obtain ⟨t₂, ht₂⟩ := r₁.exists_rep x₂
        exact r₂.unique _ _ (t₁ + t₂) (hfwd _ _ (r₁.rel_add _ _ _ _ ht₁ ht₂))
          (r₂.rel_add _ _ _ _ (hfwd _ _ ht₁) (hfwd _ _ ht₂))
      map_smul' := fun c x => by
        obtain ⟨t, ht⟩ := r₁.exists_rep x
        exact r₂.unique _ _ (c • t) (hfwd _ _ (r₁.rel_smul c _ _ ht))
          (r₂.rel_smul c _ _ (hfwd _ _ ht))
      left_inv := fun x => by
        obtain ⟨t, ht⟩ := r₁.exists_rep x
        exact r₁.unique _ _ t (hinv _ _ (hfwd _ _ ht)) ht
      right_inv := fun y => by
        obtain ⟨t, ht⟩ := r₂.exists_rep y
        exact r₂.unique _ _ t (hfwd _ _ (hinv _ _ ht)) ht
      norm_map' := fun x => by
        obtain ⟨t, ht⟩ := r₁.exists_rep x
        change ‖fwd x‖ = ‖x‖
        rw [r₂.norm_rep _ _ (hfwd _ _ ht), r₁.norm_rep _ _ ht] }
  exact e.toContinuousLinearEquiv

theorem isoOfRealization_rel (r₁ : IsClassRealization X₁ rel₁ carrier nrm)
    (r₂ : IsClassRealization X₂ rel₂ carrier nrm)
    {x : X₁} {t : T} (hx : rel₁ x t) :
    rel₂ (isoOfRealization r₁ r₂ x) t := by
  -- Extract directly from `isoOfRealization` via norm comparison
  obtain ⟨t₀, ht₀⟩ := r₁.exists_rep x
  have hrel : ∀ x : X₁, ∃ y : X₂, ∀ s, rel₁ x s → rel₂ y s := by
    intro x'
    obtain ⟨s₀, hs₀⟩ := r₁.exists_rep x'
    obtain ⟨y, hy⟩ := r₂.surj s₀ (r₁.rep_mem x' s₀ hs₀)
    refine ⟨y, fun s hs => ?_⟩
    obtain ⟨y', hy'⟩ := r₂.surj s (r₁.rep_mem x' s hs)
    have h0 : rel₁ 0 (s₀ - s) := by simpa [sub_self] using rel_sub_of_realization r₁ hs₀ hs
    have hn0 : nrm (s₀ - s) = 0 := by rw [← r₁.norm_rep 0 (s₀ - s) h0, norm_zero]
    have hsub := rel_sub_of_realization r₂ hy hy'
    have heq : y = y' := sub_eq_zero.mp (norm_eq_zero.mp (by rw [r₂.norm_rep _ _ hsub, hn0]))
    rwa [heq]
  exact Classical.choose_spec (hrel x) t hx

/-- Build a continuous complex structure on a realization `X` from a linear complex structure
`L : T →ₗ[ℝ] T` preserving `carrier` and `nrm`. -/
def complexStructOfRealization {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {rel : X → T → Prop} (r : IsClassRealization X rel carrier nrm)
    (L : T →ₗ[ℝ] T)
    (hmem : ∀ t ∈ carrier, L t ∈ carrier)
    (hnrm : ∀ t ∈ carrier, nrm (L t) = nrm t)
    (hsq : ∀ t, L (L t) = -t) :
    { c : ContinuousComplexStruct X // ∀ x t, rel x t → rel (c.J x) (L t) } := by
  have hrel : ∀ x : X, ∃ y : X, ∀ t, rel x t → rel y (L t) := by
    intro x
    obtain ⟨t₀, ht₀⟩ := r.exists_rep x
    obtain ⟨y, hy⟩ := r.surj (L t₀) (hmem t₀ (r.rep_mem x t₀ ht₀))
    refine ⟨y, fun t ht => ?_⟩
    obtain ⟨y', hy'⟩ := r.surj (L t) (hmem t (r.rep_mem x t ht))
    have h0 : rel 0 (t₀ - t) := by simpa [sub_self] using rel_sub_of_realization r ht₀ ht
    have hn0 : nrm (t₀ - t) = 0 := by rw [← r.norm_rep 0 (t₀ - t) h0, norm_zero]
    have hsub : rel (y - y') (L (t₀ - t)) := by
      rw [map_sub]; exact rel_sub_of_realization r hy hy'
    have heq : y = y' := sub_eq_zero.mp (norm_eq_zero.mp (by
      rw [r.norm_rep _ _ hsub, hnrm _ (r.rep_mem _ _ h0), hn0]))
    rwa [heq]
  choose Jfun hJfun using hrel
  let Jiso : X →ₗᵢ[ℝ] X :=
    { toFun := Jfun
      map_add' := fun x₁ x₂ => by
        obtain ⟨t₁, ht₁⟩ := r.exists_rep x₁
        obtain ⟨t₂, ht₂⟩ := r.exists_rep x₂
        have h1 := hJfun _ _ (r.rel_add _ _ _ _ ht₁ ht₂)
        rw [map_add] at h1
        exact r.unique _ _ _ h1 (r.rel_add _ _ _ _ (hJfun _ _ ht₁) (hJfun _ _ ht₂))
      map_smul' := fun c x => by
        obtain ⟨t, ht⟩ := r.exists_rep x
        have h1 := hJfun _ _ (r.rel_smul c _ _ ht)
        rw [_root_.map_smul] at h1
        exact r.unique _ _ _ h1 (r.rel_smul c _ _ (hJfun _ _ ht))
      norm_map' := fun x => by
        obtain ⟨t, ht⟩ := r.exists_rep x
        change ‖Jfun x‖ = ‖x‖
        rw [r.norm_rep _ _ (hJfun _ _ ht), hnrm t (r.rep_mem x t ht), r.norm_rep _ _ ht] }
  have hsq' : ∀ x, Jiso (Jiso x) = -x := by
    intro x
    obtain ⟨t, ht⟩ := r.exists_rep x
    have h1 := hJfun _ _ (hJfun _ _ ht)
    rw [hsq t] at h1
    have h2 : rel (-x) (-t) := by simpa using r.rel_smul (-1) x t ht
    exact r.unique _ _ (-t) h1 h2
  let Jequiv : X ≃L[ℝ] X :=
    { toLinearEquiv :=
        { toFun := Jiso
          invFun := fun x => -Jiso x
          map_add' := Jiso.map_add
          map_smul' := Jiso.map_smul
          left_inv := fun x => by simp [hsq']
          right_inv := fun x => by simp [map_neg, hsq'] }
      continuous_toFun := Jiso.continuous
      continuous_invFun := Jiso.continuous.neg }
  exact ⟨⟨Jequiv, hsq'⟩, fun x t ht => hJfun x t ht⟩

end RealizationIso

/-! ### 2. Signed-permutation structure of `Jm d` and Sobolev norm invariance -/

section JmAction

/-- The involution on `Fin (2 * d)` swapping `(0, k)` and `(1, k)`. -/
def jmPerm (d : ℕ) : Equiv.Perm (Fin (2 * d)) :=
  ((idx d).trans ((Equiv.swap (0 : Fin 2) 1).prodCongr (Equiv.refl (Fin d)))).trans (idx d).symm

/-- The sign associated to each row of `Jm d`. -/
def jmSign (d : ℕ) (i : Fin (2 * d)) : ℝ :=
  if (idx d i).1 = 0 then -1 else 1

theorem jmPerm_apply_fst (d : ℕ) (i : Fin (2 * d)) :
    (idx d (jmPerm d i)).1 = if (idx d i).1 = 0 then 1 else 0 := by
  simp only [jmPerm, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply,
    Prod.map_fst]
  generalize h : (idx d i).1 = a
  fin_cases a <;> simp

theorem jmPerm_apply_snd (d : ℕ) (i : Fin (2 * d)) :
    (idx d (jmPerm d i)).2 = (idx d i).2 := by
  simp [jmPerm]

theorem jmSign_abs (d : ℕ) (i : Fin (2 * d)) : |jmSign d i| = 1 := by
  unfold jmSign; split_ifs <;> norm_num

theorem Jm_entry (d : ℕ) (i j : Fin (2 * d)) :
    Jm d i j = if j = jmPerm d i then jmSign d i else 0 := by
  have h1 : Jm d i j = J0m d (idx d i) (idx d j) := rfl
  rw [h1]
  have hiff : j = jmPerm d i ↔ idx d j = ((if (idx d i).1 = 0 then 1 else 0), (idx d i).2) := by
    constructor
    · rintro rfl
      exact Prod.ext (jmPerm_apply_fst d i) (jmPerm_apply_snd d i)
    · intro h
      apply (idx d).injective
      exact h.trans (Prod.ext (jmPerm_apply_fst d i).symm (jmPerm_apply_snd d i).symm)
  rw [if_congr hiff rfl rfl]
  unfold J0m jmSign
  rcases hpi : idx d i with ⟨a, k⟩
  rcases hpj : idx d j with ⟨b, l⟩
  fin_cases a <;> fin_cases b <;>
    (by_cases hlk : k = l <;> simp [Matrix.blockDiagonal_apply, hlk, eq_comm])

theorem Jm_mulVec_apply (d : ℕ) (v : Fin (2 * d) → ℝ) (i : Fin (2 * d)) :
    (Jm d *ᵥ v) i = jmSign d i * v (jmPerm d i) := by
  simp only [Matrix.mulVec, dotProduct, Jm_entry, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

theorem Jm_comm_rhoM (d : ℕ) (c : ℂ) : Jm d * rhoM d c = rhoM d c * Jm d := by
  unfold rhoM
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

theorem chartWeakDeriv_neg {U : Set PlaneCoord} {v : PlaneCoord} {f g : PlaneCoord → ℝ}
    (h : chartWeakDeriv U v f g) :
    chartWeakDeriv U v (fun x => -f x) (fun x => -g x) := by
  refine ⟨h.1.neg, h.2.1.neg, fun φ hφ => ?_⟩
  have h1 : (fun x => (-f x) * fderiv ℝ φ x v) = fun x => -(f x * fderiv ℝ φ x v) := by
    funext x; ring
  have h2 : (fun x => (-g x) * φ x) = fun x => -(g x * φ x) := by
    funext x; ring
  rw [h1, h2, integral_neg, integral_neg, h.2.2 φ hφ]

theorem chartWeakDerivWord_neg {U : Set PlaneCoord} :
    ∀ (w : List PlaneCoord) {f g : PlaneCoord → ℝ},
      chartWeakDerivWord U w f g → chartWeakDerivWord U w (fun x => -f x) (fun x => -g x)
  | [], _, _, h => h.mono fun _ hx => congrArg Neg.neg hx
  | _ :: w, _, _, ⟨h, hw, hv⟩ => ⟨fun x => -h x, chartWeakDerivWord_neg w hw, chartWeakDeriv_neg hv⟩

theorem hasChartWeakJet_neg {U : Set PlaneCoord} {k : ℕ} {p : ℝ≥0∞} {f : PlaneCoord → ℝ}
    {G : ℕ × ℕ → PlaneCoord → ℝ} (h : HasChartWeakJet U k p f G) :
    HasChartWeakJet U k p (fun x => -f x) (fun ab x => -G ab x) := by
  intro ab hab
  exact ⟨chartWeakDerivWord_neg _ (h ab hab).1, (h ab hab).2.neg⟩

theorem isChartSobolev_neg {U : Set PlaneCoord} {k : ℕ} {p : ℝ≥0∞} {f : PlaneCoord → ℝ}
    (h : IsChartSobolev U k p f) :
    IsChartSobolev U k p (fun x => -f x) := by
  obtain ⟨G, hG⟩ := h
  exact ⟨fun ab x => -G ab x, hasChartWeakJet_neg hG⟩

theorem chartSobolevNorm_neg (U : Set PlaneCoord) (k : ℕ) (p : ℝ≥0∞) (f : PlaneCoord → ℝ) :
    chartSobolevNorm U k p (fun x => -f x) = chartSobolevNorm U k p f := by
  have hpow : chartSobolevNormPow U k p (fun x => -f x) = chartSobolevNormPow U k p f := by
    apply le_antisymm
    · refine le_iInf fun G => le_iInf fun hG => ?_
      refine iInf₂_le (fun ab x => -G ab x) (hasChartWeakJet_neg hG) |>.trans_eq ?_
      unfold chartJetNormPow
      refine Finset.sum_congr rfl fun ab _ => ?_
      refine lintegral_congr fun x => ?_
      simp [nnnorm_neg]
    · refine le_iInf fun G => le_iInf fun hG => ?_
      have hG' : HasChartWeakJet U k p f (fun ab x => -G ab x) := by
        simpa [neg_neg] using hasChartWeakJet_neg hG
      refine iInf₂_le (fun ab x => -G ab x) hG' |>.trans_eq ?_
      unfold chartJetNormPow
      refine Finset.sum_congr rfl fun ab _ => ?_
      refine lintegral_congr fun x => ?_
      simp [nnnorm_neg]
  unfold chartSobolevNorm chartSobolevENorm
  rw [hpow]

theorem isChartSobolevVec_mulJm (d : ℕ) {U : Set PlaneCoord} {k : ℕ}
    {f : PlaneCoord → Fin (2 * d) → ℝ} (hf : IsChartSobolevVec U k 2 f) :
    IsChartSobolevVec U k 2 (fun y => Jm d *ᵥ f y) := by
  intro i
  have heq : (fun y => (Jm d *ᵥ f y) i) = fun y => jmSign d i * f y (jmPerm d i) :=
    funext fun y => Jm_mulVec_apply d (f y) i
  rw [heq]
  unfold jmSign
  split_ifs
  · simpa [neg_one_mul] using isChartSobolev_neg (hf (jmPerm d i))
  · simpa [one_mul] using hf (jmPerm d i)

theorem chartSobolevNormVec_mulJm (d : ℕ) (U : Set PlaneCoord) (k : ℕ)
    (f : PlaneCoord → Fin (2 * d) → ℝ) :
    chartSobolevNormVec U k 2 (fun y => Jm d *ᵥ f y) = chartSobolevNormVec U k 2 f := by
  unfold chartSobolevNormVec
  have hterm : ∀ i : Fin (2 * d),
      chartSobolevNorm U k 2 (fun y => (Jm d *ᵥ f y) i) =
        chartSobolevNorm U k 2 (fun y => f y (jmPerm d i)) := by
    intro i
    have heq : (fun y => (Jm d *ᵥ f y) i) = fun y => jmSign d i * f y (jmPerm d i) :=
      funext fun y => Jm_mulVec_apply d (f y) i
    rw [heq]
    unfold jmSign
    split_ifs
    · simpa [neg_one_mul] using chartSobolevNorm_neg U k 2 (fun y => f y (jmPerm d i))
    · simp only [one_mul]
  simp_rw [hterm]
  exact Equiv.sum_comp (jmPerm d) (fun j => chartSobolevNorm U k 2 (fun y => f y j))

theorem isEndSobolevVec_mulJm (d : ℕ) {dir : EndDirection} {N : ℝ} {k : ℕ} (hk : 1 ≤ k)
    {f : PlaneCoord → Fin (2 * d) → ℝ} (hf : IsEndSobolevVec (dir.region N) k f) :
    IsEndSobolevVec (dir.region N) k (fun y => Jm d *ᵥ f y) := by
  intro i
  have heq : (fun y => (Jm d *ᵥ f y) i) = fun y => jmSign d i * f y (jmPerm d i) :=
    funext fun y => Jm_mulVec_apply d (f y) i
  rw [heq]
  exact endSobolev_smul hk (jmSign d i) (hf (jmPerm d i))

theorem endSobolevNormVec_mulJm (d : ℕ) {dir : EndDirection} {N : ℝ} {k : ℕ} (hk : 1 ≤ k)
    {f : PlaneCoord → Fin (2 * d) → ℝ} (hf : IsEndSobolevVec (dir.region N) k f) :
    endSobolevNormVec (dir.region N) k (fun y => Jm d *ᵥ f y) =
      endSobolevNormVec (dir.region N) k f := by
  unfold endSobolevNormVec
  have hterm : ∀ i : Fin (2 * d),
      endSobolevNorm (dir.region N) k (fun y => (Jm d *ᵥ f y) i) =
        endSobolevNorm (dir.region N) k (fun y => f y (jmPerm d i)) := by
    intro i
    have heq : (fun y => (Jm d *ᵥ f y) i) = fun y => jmSign d i * f y (jmPerm d i) :=
      funext fun y => Jm_mulVec_apply d (f y) i
    rw [heq, endNorm_smul hk (jmSign d i) (hf (jmPerm d i)), jmSign_abs, one_mul]
  simp_rw [hterm]
  exact Equiv.sum_comp (jmPerm d) (fun j => endSobolevNorm (dir.region N) k (fun y => f y j))

/-- Pointwise multiplication by `Jm d` on `SrcTuple D`. -/
def mulJmSrc {d : ℕ} (D : CylindricalEllipticData (Fin (2 * d))) :
    SrcTuple D →ₗ[ℝ] SrcTuple D where
  toFun s := (fun a y => Jm d *ᵥ s.1 a y, fun e => Jm d *ᵥ s.2.1 e, fun e y => Jm d *ᵥ s.2.2 e y)
  map_add' u v := Prod.ext
    (funext fun a => funext fun y => Matrix.mulVec_add (Jm d) (u.1 a y) (v.1 a y))
    (Prod.ext
      (funext fun e => Matrix.mulVec_add (Jm d) (u.2.1 e) (v.2.1 e))
      (funext fun e => funext fun y => Matrix.mulVec_add (Jm d) (u.2.2 e y) (v.2.2 e y)))
  map_smul' c u := Prod.ext
    (funext fun a => funext fun y => by simp only [RingHom.id_apply]; exact Matrix.mulVec_smul (Jm d) c (u.1 a y))
    (Prod.ext
      (funext fun e => by simp only [RingHom.id_apply]; exact Matrix.mulVec_smul (Jm d) c (u.2.1 e))
      (funext fun e => funext fun y => by simp only [RingHom.id_apply]; exact Matrix.mulVec_smul (Jm d) c (u.2.2 e y)))

/-- Pointwise multiplication by `Jm d` on `TgtTuple D`. -/
def mulJmTgt {d : ℕ} (D : CylindricalEllipticData (Fin (2 * d))) :
    TgtTuple D →ₗ[ℝ] TgtTuple D where
  toFun η := (fun a y => Jm d *ᵥ η.1 a y, fun e y => Jm d *ᵥ η.2 e y)
  map_add' u v := Prod.ext
    (funext fun a => funext fun y => Matrix.mulVec_add (Jm d) (u.1 a y) (v.1 a y))
    (funext fun e => funext fun y => Matrix.mulVec_add (Jm d) (u.2 e y) (v.2 e y))
  map_smul' c u := Prod.ext
    (funext fun a => funext fun y => by simp only [RingHom.id_apply]; exact Matrix.mulVec_smul (Jm d) c (u.1 a y))
    (funext fun e => funext fun y => by simp only [RingHom.id_apply]; exact Matrix.mulVec_smul (Jm d) c (u.2 e y))

theorem mulJmSrc_sq {d : ℕ} (D : CylindricalEllipticData (Fin (2 * d))) (s : SrcTuple D) :
    mulJmSrc D (mulJmSrc D s) = -s := by
  refine Prod.ext (funext fun a => funext fun y => ?_)
    (Prod.ext (funext fun e => ?_) (funext fun e => funext fun y => ?_))
  · change Jm d *ᵥ (Jm d *ᵥ s.1 a y) = -(s.1 a y)
    rw [Matrix.mulVec_mulVec, Jm_sq, Matrix.neg_mulVec, Matrix.one_mulVec]
  · change Jm d *ᵥ (Jm d *ᵥ s.2.1 e) = -(s.2.1 e)
    rw [Matrix.mulVec_mulVec, Jm_sq, Matrix.neg_mulVec, Matrix.one_mulVec]
  · change Jm d *ᵥ (Jm d *ᵥ s.2.2 e y) = -(s.2.2 e y)
    rw [Matrix.mulVec_mulVec, Jm_sq, Matrix.neg_mulVec, Matrix.one_mulVec]

theorem mulJmTgt_sq {d : ℕ} (D : CylindricalEllipticData (Fin (2 * d))) (η : TgtTuple D) :
    mulJmTgt D (mulJmTgt D η) = -η := by
  refine Prod.ext (funext fun a => funext fun y => ?_) (funext fun e => funext fun y => ?_)
  · change Jm d *ᵥ (Jm d *ᵥ η.1 a y) = -(η.1 a y)
    rw [Matrix.mulVec_mulVec, Jm_sq, Matrix.neg_mulVec, Matrix.one_mulVec]
  · change Jm d *ᵥ (Jm d *ᵥ η.2 e y) = -(η.2 e y)
    rw [Matrix.mulVec_mulVec, Jm_sq, Matrix.neg_mulVec, Matrix.one_mulVec]

theorem mulJmSrc_mem {d : ℕ} {D : CylindricalEllipticData (Fin (2 * d))}
    {k : ℕ} {δb δm : ℝ} (hk : 1 ≤ k)
    (hsrc : ∀ a b x, Jm d * D.src.trans a b x = D.src.trans a b x * Jm d)
    (hend : ∀ e y, Jm d * (D.endData e).srcFrame y = (D.endData e).srcFrame y * Jm d)
    {s : SrcTuple D} (hs : s ∈ srcSections D k δb δm) :
    mulJmSrc D s ∈ srcSections D k δb δm := by
  refine ⟨⟨fun a b => ?_, fun a => isChartSobolevVec_mulJm d (hs.1.2 a)⟩,
    fun e he => by change Jm d *ᵥ s.2.1 e = 0; rw [hs.2.1 e he, Matrix.mulVec_zero],
    fun e => isEndSobolevVec_mulJm d hk (hs.2.2.1 e),
    fun e => ?_⟩
  · filter_upwards [hs.1.1 a b] with y hy
    change Jm d *ᵥ s.1 b (D.S.chart b ((D.S.chart a).symm y)) =
      D.src.trans a b ((D.S.chart a).symm y) *ᵥ (Jm d *ᵥ s.1 a y)
    rw [hy, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hsrc]
  · filter_upwards [hs.2.2.2 e] with y hy
    change Jm d *ᵥ s.1 (D.endData e).chartIdx ((D.endData e).change y) =
      (D.endData e).srcFrame y *ᵥ
        (Jm d *ᵥ s.2.1 e + Real.exp (-(D.endWeight δb δm e) * (D.endData e).region.distance y) •
          (Jm d *ᵥ s.2.2 e y))
    rw [hy, Matrix.mulVec_mulVec, hend, ← Matrix.mulVec_mulVec]
    congr 1
    simp only [srcEndExpr, Matrix.mulVec_add, Matrix.mulVec_smul]

theorem mulJmSrc_norm {d : ℕ} {D : CylindricalEllipticData (Fin (2 * d))}
    {k : ℕ} {δb δm : ℝ} (hk : 1 ≤ k)
    {s : SrcTuple D} (hs : s ∈ srcSections D k δb δm) :
    srcNorm D k (mulJmSrc D s) = srcNorm D k s := by
  unfold srcNorm CylindricalEllipticData.puncturedSobolevNorm
  congr 1
  · exact Finset.sum_congr rfl fun a _ => chartSobolevNormVec_mulJm d _ k (s.1 a)
  · refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    · have h1 : ∀ i, |(Jm d *ᵥ s.2.1 e) i| = |s.2.1 e (jmPerm d i)| := fun i => by
        rw [Jm_mulVec_apply, abs_mul, jmSign_abs, one_mul]
      change ∑ i, |(Jm d *ᵥ s.2.1 e) i| = ∑ i, |s.2.1 e i|
      simp_rw [h1]
      exact Equiv.sum_comp (jmPerm d) (fun j => |s.2.1 e j|)
    · exact endSobolevNormVec_mulJm d hk (hs.2.2.1 e)

theorem mulJmTgt_mem {d : ℕ} {D : CylindricalEllipticData (Fin (2 * d))}
    {k : ℕ} {δb δm : ℝ} (hk : 1 ≤ k - 1)
    (htgt : ∀ a b x, Jm d * D.tgt.trans a b x = D.tgt.trans a b x * Jm d)
    (hend : ∀ e y, Jm d * (D.endData e).tgtFrame y = (D.endData e).tgtFrame y * Jm d)
    {η : TgtTuple D} (hη : η ∈ tgtSections D k δb δm) :
    mulJmTgt D η ∈ tgtSections D k δb δm := by
  refine ⟨⟨fun a b => ?_, fun a => isChartSobolevVec_mulJm d (hη.1.2 a)⟩,
    fun e => ?_, fun e => ?_⟩
  · filter_upwards [hη.1.1 a b] with y hy
    change Jm d *ᵥ η.1 b (D.S.chart b ((D.S.chart a).symm y)) =
      D.tgt.trans a b ((D.S.chart a).symm y) *ᵥ (Jm d *ᵥ η.1 a y)
    rw [hy, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, htgt]
  · have hw : tgtWeighted D δb δm (mulJmTgt D η) e = fun y => Jm d *ᵥ tgtWeighted D δb δm η e y := by
      funext y
      change _ • (Jm d *ᵥ η.2 e y) = Jm d *ᵥ (_ • η.2 e y)
      rw [Matrix.mulVec_smul]
    rw [hw]
    exact isEndSobolevVec_mulJm d hk (hη.2.1 e)
  · filter_upwards [hη.2.2 e] with y hy
    change Jm d *ᵥ η.1 (D.endData e).chartIdx ((D.endData e).change y) =
      (D.endData e).tgtFrame y *ᵥ (Jm d *ᵥ η.2 e y)
    rw [hy, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hend]

theorem mulJmTgt_norm {d : ℕ} {D : CylindricalEllipticData (Fin (2 * d))}
    {k : ℕ} {δb δm : ℝ} (hk : 1 ≤ k - 1)
    {η : TgtTuple D} (hη : η ∈ tgtSections D k δb δm) :
    tgtNorm D k δb δm (mulJmTgt D η) = tgtNorm D k δb δm η := by
  unfold tgtNorm CylindricalEllipticData.puncturedSobolevNorm
  congr 1
  · exact Finset.sum_congr rfl fun a _ => chartSobolevNormVec_mulJm d _ (k - 1) (η.1 a)
  · refine Finset.sum_congr rfl fun e _ => ?_
    have hw : tgtWeighted D δb δm (mulJmTgt D η) e = fun y => Jm d *ᵥ tgtWeighted D δb δm η e y := by
      funext y
      change _ • (Jm d *ᵥ η.2 e y) = Jm d *ᵥ (_ • η.2 e y)
      rw [Matrix.mulVec_smul]
    rw [hw]
    exact endSobolevNormVec_mulJm d hk (hη.2.1 e)

/-! ### 3. Weak-equation commutation with `Jm d` -/

theorem weakEquation_mulJm_of_comm {d : ℕ} (L : ChartFirstOrder (Fin (2 * d)))
    {U : Set PlaneCoord}
    (hAconst : ∀ x dir, L.A x dir = L.A 0 dir)
    (hAcomm : ∀ dir, L.A 0 dir * Jm d = Jm d * L.A 0 dir)
    (hBcomm : ∀ x, L.B x * Jm d = Jm d * L.B x)
    {u η : PlaneCoord → Fin (2 * d) → ℝ}
    (hW : L.WeakEquation U u η) :
    L.WeakEquation U (fun x => Jm d *ᵥ u x) (fun x => Jm d *ᵥ η x) := by
  let Ljm : (Fin (2 * d) → ℝ) →L[ℝ] (Fin (2 * d) → ℝ) :=
    (Matrix.toLin' (Jm d)).toContinuousLinearMap
  have hlu : LocallyIntegrableOn (fun x => Jm d *ᵥ u x) U volume := fun x hx => by
    obtain ⟨s, hs, hInt⟩ := hW.1 x hx
    exact ⟨s, hs, Ljm.integrable_comp hInt⟩
  have hlη : LocallyIntegrableOn (fun x => Jm d *ᵥ η x) U volume := fun x hx => by
    obtain ⟨s, hs, hInt⟩ := hW.2.1 x hx
    exact ⟨s, hs, Ljm.integrable_comp hInt⟩
  refine ⟨hlu, hlη, fun b φ hφ => ?_⟩
  have hadv : ∀ x, ∑ a, (Jm d *ᵥ u x) a * L.adjointTest b φ x a =
      jmSign d b * ∑ c, u x c * L.adjointTest (jmPerm d b) φ x c := by
    intro x
    have htest : ∀ b' a, L.adjointTest b' φ x a =
        L.B x b' a * φ x - ∑ dir : Fin 2, L.A 0 dir b' a * fderiv ℝ φ x (planeDir dir) := by
      intro b' a
      unfold ChartFirstOrder.adjointTest ChartFirstOrder.formalAdjoint
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun dir _ => ?_
      have hfn : (fun y => L.A y dir b' a * φ y) = fun y => L.A 0 dir b' a * φ y :=
        funext fun y => by rw [hAconst y dir]
      rw [hfn]
      have hd : DifferentiableAt ℝ φ x := (hφ.1 1).differentiable le_rfl x
      rw [fderiv_const_mul hd, ContinuousLinearMap.smul_apply, smul_eq_mul]
    simp_rw [htest, Matrix.mulVec, dotProduct]
    have hB : ∑ a, (∑ c, Jm d a c * u x c) * (L.B x b a * φ x) =
        jmSign d b * ∑ c, u x c * (L.B x (jmPerm d b) c * φ x) := by
      calc ∑ a, (∑ c, Jm d a c * u x c) * (L.B x b a * φ x)
          = ∑ c, u x c * ((∑ a, L.B x b a * Jm d a c) * φ x) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
        _ = ∑ c, u x c * ((Jm d * L.B x) b c * φ x) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [← Matrix.mul_apply, hBcomm x]
        _ = jmSign d b * ∑ c, u x c * (L.B x (jmPerm d b) c * φ x) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            have hm : (Jm d * L.B x) b c = jmSign d b * L.B x (jmPerm d b) c := by
              rw [Matrix.mul_apply]
              simp only [Jm_entry, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rw [hm]; ring
    have hA : ∀ dir : Fin 2,
        ∑ a, (∑ c, Jm d a c * u x c) * (L.A 0 dir b a * fderiv ℝ φ x (planeDir dir)) =
        jmSign d b * ∑ c, u x c * (L.A 0 dir (jmPerm d b) c * fderiv ℝ φ x (planeDir dir)) := by
      intro dir
      calc ∑ a, (∑ c, Jm d a c * u x c) * (L.A 0 dir b a * fderiv ℝ φ x (planeDir dir))
          = ∑ c, u x c * ((∑ a, L.A 0 dir b a * Jm d a c) * fderiv ℝ φ x (planeDir dir)) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
        _ = ∑ c, u x c * ((Jm d * L.A 0 dir) b c * fderiv ℝ φ x (planeDir dir)) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [← Matrix.mul_apply, hAcomm dir]
        _ = jmSign d b * ∑ c, u x c * (L.A 0 dir (jmPerm d b) c * fderiv ℝ φ x (planeDir dir)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            have hm : (Jm d * L.A 0 dir) b c = jmSign d b * L.A 0 dir (jmPerm d b) c := by
              rw [Matrix.mul_apply]
              simp only [Jm_entry, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rw [hm]; ring
    calc ∑ a, (∑ c, Jm d a c * u x c) *
            (L.B x b a * φ x - ∑ dir : Fin 2, L.A 0 dir b a * fderiv ℝ φ x (planeDir dir))
        = (∑ a, (∑ c, Jm d a c * u x c) * (L.B x b a * φ x)) -
            ∑ dir : Fin 2, ∑ a, (∑ c, Jm d a c * u x c) *
              (L.A 0 dir b a * fderiv ℝ φ x (planeDir dir)) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1
          exact Finset.sum_comm
      _ = jmSign d b * ∑ c, u x c * (L.B x (jmPerm d b) c * φ x) -
            ∑ dir : Fin 2, jmSign d b * ∑ c, u x c *
              (L.A 0 dir (jmPerm d b) c * fderiv ℝ φ x (planeDir dir)) := by
          rw [hB]; congr 1; exact Finset.sum_congr rfl fun dir _ => hA dir
      _ = jmSign d b * ∑ c, u x c *
            (L.B x (jmPerm d b) c * φ x - ∑ dir : Fin 2, L.A 0 dir (jmPerm d b) c * fderiv ℝ φ x (planeDir dir)) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          rw [mul_sub]
          congr 1
          · exact (Finset.mul_sum _ _ _).symm
          · calc ∑ dir : Fin 2, ∑ c : Fin (2 * d),
                  jmSign d b * (u x c * (L.A 0 dir (jmPerm d b) c * fderiv ℝ φ x (planeDir dir)))
              = ∑ c : Fin (2 * d), ∑ dir : Fin 2,
                  jmSign d b * (u x c * (L.A 0 dir (jmPerm d b) c * fderiv ℝ φ x (planeDir dir))) :=
                Finset.sum_comm
            _ = ∑ c : Fin (2 * d), jmSign d b * ∑ dir : Fin 2,
                  u x c * (L.A 0 dir (jmPerm d b) c * fderiv ℝ φ x (planeDir dir)) :=
                Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
            _ = jmSign d b * ∑ c : Fin (2 * d), ∑ dir : Fin 2,
                  u x c * (L.A 0 dir (jmPerm d b) c * fderiv ℝ φ x (planeDir dir)) :=
                (Finset.mul_sum _ _ _).symm
  unfold ChartFirstOrder.defect nodeDefectPairing
  have h1 : (∫ x in U, ∑ a, (Jm d *ᵥ u x) a * L.adjointTest b φ x a) =
      jmSign d b * ∫ x in U, ∑ c, u x c * L.adjointTest (jmPerm d b) φ x c := by
    simp_rw [hadv, integral_mul_left]
  have h2 : (∫ x in U, (Jm d *ᵥ η x) b * φ x) =
      jmSign d b * ∫ x in U, η x (jmPerm d b) * φ x := by
    have heq : (fun x => (Jm d *ᵥ η x) b * φ x) =
        fun x => jmSign d b * (η x (jmPerm d b) * φ x) :=
      funext fun x => by rw [Jm_mulVec_apply, mul_assoc]
    rw [heq, integral_mul_left]
  rw [h1, h2, ← mul_sub]
  have hz : L.defect U u η (jmPerm d b) φ = 0 := hW.2.2 (jmPerm d b) φ hφ
  unfold ChartFirstOrder.defect nodeDefectPairing at hz
  rw [hz, mul_zero]

end JmAction

/-! ### 4. The constant `ℂ`-linear cylindrical elliptic partner `constCylD` -/

section ConstPartner

variable {X : FloerCylinderInput} {R : ℝ}
  (C : CylFrame X R) (Cn : FloerConnectionData X) {δ T' N : ℝ} (hN : 3 ≤ N) (reg : ℕ)
  (E : ∀ a, EndInput C δ T' a)

/-- The core zero-order coefficient of the constant `ℂ`-linear partner. -/
def coreBB (d : ℕ) (r : ℝ) (a : Bool) (w : PlaneCoord) : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
  cut r w • (rhoM d (lam a w) * ((Real.pi / 2 : ℝ) • (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ)))

/-- The core first-order operator of the constant `ℂ`-linear partner. -/
def coreOpB (d : ℕ) (r : ℝ) (a : Bool) : ChartFirstOrder (Fin (2 * d)) where
  A _ e := if e = 0 then (1 / 2 : ℝ) • 1 else (1 / 2 : ℝ) • Jm d
  B := coreBB d r a

theorem contDiff_coreBB (d : ℕ) {r : ℝ} (hr : 0 < r) (a : Bool) (i j : Fin (2 * d)) :
    ContDiff ℝ ∞ (fun w => coreBB d r a w i j) := by
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  by_cases hw : w = 0
  · subst hw
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : PlaneCoord) (show 0 < r / 4 by positivity)]
      with z hz
    have hz' : ‖z‖ ≤ r / 4 := le_of_lt (by simpa using hz)
    rw [coreBB, cut_zero hr hz', zero_smul]
    rfl
  · have hl := contDiffAt_lam a hw
    have h1 : ∀ i j : Fin (2 * d), ContDiffAt ℝ ∞ (fun w => rhoM d (lam a w) i j) w := by
      intro i j
      simp only [rhoM, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact ((Complex.reCLM.contDiff.contDiffAt.comp w hl).mul contDiffAt_const).sub
        ((Complex.imCLM.contDiff.contDiffAt.comp w hl).mul contDiffAt_const)
    simp only [coreBB, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    exact (contDiff_cut r).contDiffAt.mul (ContDiffAt.sum fun k _ => (h1 i k).mul contDiffAt_const)

theorem coreBB_eu (d : ℕ) {r : ℝ} (hr : 0 < r) (a : Bool) {w : PlaneCoord} (hw : r / 2 ≤ ‖w‖)
    (v : EuclideanSpace ℝ (Fin (2 * d))) :
    (coreBB d r a w).mulVec (eu d v) = eu d (rhoE d (lam a w) ((Real.pi / 2 : ℝ) • v)) := by
  unfold coreBB
  rw [cut_one hr hw, one_smul, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
    ← map_smul (eu d), rhoM_eu]

theorem endOpB_B_eq (d : ℕ) (y : PlaneCoord) :
    (endOp d (fun _ => Real.pi • JmL d)).B y = (Real.pi / 2 : ℝ) • (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ) := by
  change (-(1 / 2) : ℝ) • (Jm d * matOf (Real.pi • JmL d)) = _
  have hmat : matOf (Real.pi • JmL d) = Real.pi • Jm d := by
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro v
    change eucMulVec (matOf (Real.pi • JmL d)) v = eucMulVec (Real.pi • Jm d) v
    rw [emv_matOf, emv_smul]
    rfl
  rw [hmat, Matrix.mul_smul, Jm_sq, smul_neg, smul_neg, neg_smul, neg_neg, smul_smul]
  congr 1
  ring

/-- The constant `ℂ`-linear cylindrical elliptic data sharing all geometric and bundle structure
with `cylD C Cn hN reg E`. -/
def constCylD (hd : 0 < C.d) : CylindricalEllipticData (Fin (2 * C.d)) :=
  let M := Classical.choose (exists_constMainOrbitData C.d hd)
  { cylD C Cn hN reg E with
    op := fun a => coreOpB C.d (r0 N) a
    endData := fun a =>
      { (cylD C Cn hN reg E).endData a with
        op := endOp C.d (fun _ => Real.pi • JmL C.d)
        limit := constEndLimit C.d
        spectral := .main M } }

theorem constCylD_admissible (hd : 0 < C.d) (hDa : (cylD C Cn hN reg E).Admissible k (1 / 2) δ) :
    (constCylD C Cn hN reg E hd).Admissible k (1 / 2) δ := by
  let M := Classical.choose (exists_constMainOrbitData C.d hd)
  have hM := Classical.choose_spec (exists_constMainOrbitData C.d hd)
  have hpi : Real.pi ≤ M.gap := hM.1
  have hlim : IsLimitAsymptoticOperator (constEndLimit C.d) M.A := hM.2
  have hexc : (constCylD C Cn hN reg E hd).excisedSurf = (cylD C Cn hN reg E).excisedSurf := rfl
  have hpunctT : ∀ a, (constCylD C Cn hN reg E hd).puncturedTarget a = punct N :=
    fun a => punctT C Cn hN reg E a
  have hpunctO : ∀ a b, (constCylD C Cn hN reg E hd).puncturedOverlap a b = punct N :=
    fun a b => punctO C Cn hN reg E a b
  refine
    { order := hDa.order
      openOverlaps := hDa.openOverlaps
      smoothAtlas := hDa.smoothAtlas
      separatedAtlas := hDa.separatedAtlas
      smoothSrc := hDa.smoothSrc
      smoothTgt := hDa.smoothTgt
      core_elliptic := fun a => by
        refine ⟨fun _ _ _ _ => contDiffOn_const, fun i j _ => ?_, fun x _ ξ hξ => ?_⟩
        · exact ((contDiff_coreBB C.d (r0_pos N) a i j).of_le
            (by exact_mod_cast le_top)).contDiffOn
        · have h10 : (1 : Fin 2) ≠ 0 := by decide
          have e : (coreOpB C.d (r0 N) a).symbol x ξ =
              ξ 0 • ((1 / 2 : ℝ) • (1 : Matrix (Fin (2 * C.d)) (Fin (2 * C.d)) ℝ)) +
                ξ 1 • ((1 / 2 : ℝ) • Jm C.d) := by
            unfold ChartFirstOrder.symbol
            rw [Fin.sum_univ_two]
            simp only [coreOpB, if_true, if_neg h10]
          show Function.Bijective ((coreOpB C.d (r0 N) a).symbol x ξ).mulVec
          rw [e]
          exact core_symbol C.d hξ
      natural := fun s hs hsm a b => by
        have hsrc : ∀ᵐ y ∂(volume.restrict ((constCylD C Cn hN reg E hd).puncturedOverlap a b)),
            s b (sphChart (rho N) (one_lt_rho hN) b ((sphChart (rho N) (one_lt_rho hN) a).symm y)) =
              (1 : Matrix (Fin (2 * C.d)) (Fin (2 * C.d)) ℝ).mulVec (s a y) := hs a b
        have hT : ∀ (c : Bool) (m : ℕ), ContDiffOn ℝ m (s c) (punct N) := fun c m =>
          (hsm c m).mono (hpunctT c).symm.subset
        rw [hpunctO] at hsrc ⊢
        refine (ae_restrict_iff' (isOpen_punct N).measurableSet).2 (Eventually.of_forall fun y hy => ?_)
        have hy0 := punct_ne hy
        by_cases hab : a = b
        · subst hab
          change (coreOpB C.d (r0 N) a).applySmooth (s a)
              (sphChart (rho N) (one_lt_rho hN) a ((sphChart (rho N) (one_lt_rho hN) a).symm y)) =
            (tgtT C.d N hN reg a a ((sphChart (rho N) (one_lt_rho hN) a).symm y)).mulVec
              ((coreOpB C.d (r0 N) a).applySmooth (s a) y)
          rw [sph_change_self _ _ a (punct_norm_lt hy)]
          rw [show tgtT C.d N hN reg a a ((sphChart (rho N) (one_lt_rho hN) a).symm y) = 1 from
            if_pos rfl, Matrix.one_mulVec]
        · have hb : b = !a := by cases a <;> cases b <;> simp_all
          have hch : ∀ z ∈ punct N,
              sphChart (rho N) (one_lt_rho hN) b ((sphChart (rho N) (one_lt_rho hN) a).symm z) =
                invc z := fun z hz => sph_change_ne _ _ hab (punct_ne hz)
          have heq : EqOn (s a) (fun z => s b (invc z)) (punct N) := by
            refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (isOpen_punct N)
              (hT a 0).continuousOn ?_
            · filter_upwards [hsrc, ae_restrict_mem (isOpen_punct N).measurableSet] with z hz hzm
              rw [hch z hzm, Matrix.one_mulVec] at hz
              exact hz.symm
            · refine (hT b 0).continuousOn.comp ?_ fun z hz => punct_invc hz
              exact fun z hz => (contDiffAt_invc (punct_ne hz)).continuousAt.continuousWithinAt
          have hev : s a =ᶠ[𝓝 y] fun z => s b (invc z) :=
            heq.eventuallyEq_of_mem ((isOpen_punct N).mem_nhds hy)
          set t : PlaneCoord → EuclideanSpace ℝ (Fin (2 * C.d)) := fun z => (eu C.d).symm (s b z)
          have hsb : s b = fun z => eu C.d (t z) := funext fun z => ((eu C.d).apply_symm_apply _).symm
          have htd : DifferentiableAt ℝ t (invc y) := by
            have h : DifferentiableAt ℝ (s b) (invc y) :=
              ((hT b 1).contDiffAt ((isOpen_punct N).mem_nhds (punct_invc hy))).differentiableAt le_rfl
            exact (eu C.d).symm.differentiableAt.comp (invc y) h
          have happlyB : ∀ (c : Bool) (V : PlaneCoord → EuclideanSpace ℝ (Fin (2 * C.d))) (z : PlaneCoord),
              (coreOpB C.d (r0 N) c).applySmooth (fun w => eu C.d (V w)) z =
                eu C.d ((1 / 2 : ℝ) • (fderiv ℝ V z (planeDir 0) +
                  JmL C.d (fderiv ℝ V z (planeDir 1)))) +
                (coreBB C.d (r0 N) c z).mulVec (eu C.d (V z)) := by
            intro c V z
            unfold ChartFirstOrder.applySmooth ChartFirstOrder.onJet
            rw [Fin.sum_univ_two]
            dsimp only
            rw [fderiv_eu, fderiv_eu]
            have h10 : (1 : Fin 2) ≠ 0 := by decide
            simp only [coreOpB, if_true, if_neg h10, Matrix.smul_mulVec_assoc, Matrix.one_mulVec, Jm_eu]
            rw [← _root_.map_smul (eu C.d), ← _root_.map_smul (eu C.d), ← map_add (eu C.d), ← smul_add]
          have h2 : (coreOpB C.d (r0 N) a).applySmooth (s a) y =
              (coreOpB C.d (r0 N) a).applySmooth (fun z => eu C.d (t (invc z))) y :=
            applySmooth_congr _ (hev.trans (Eventually.of_forall fun z => congrFun hsb (invc z)))
          change (coreOpB C.d (r0 N) b).applySmooth (s b)
              (sphChart (rho N) (one_lt_rho hN) b ((sphChart (rho N) (one_lt_rho hN) a).symm y)) =
            (tgtT C.d N hN reg a b ((sphChart (rho N) (one_lt_rho hN) a).symm y)).mulVec
              ((coreOpB C.d (r0 N) a).applySmooth (s a) y)
          rw [hch y hy, h2, happlyB a (fun z => t (invc z)) y, hsb, happlyB b t (invc y),
            coreBB_eu C.d (r0_pos N) a (punct_half hy),
            coreBB_eu C.d (r0_pos N) b (punct_half (punct_invc hy)),
            show tgtT C.d N hN reg a b ((sphChart (rho N) (one_lt_rho hN) a).symm y) =
              rhoM C.d (-(cxi y) ^ 2) from by
                rw [tgtT, if_neg hab]
                show rhoM C.d (-(cxi (sphChart (rho N) (one_lt_rho hN) a
                  ((sphChart (rho N) (one_lt_rho hN) a).symm y))) ^ 2) = _
                rw [sph_change_self _ _ a (punct_norm_lt hy)],
            ← map_add (eu C.d), ← map_add (eu C.d), rhoM_eu]
          refine congrArg (eu C.d) ?_
          have hD : fderiv ℝ (fun z => t (invc z)) y =
              (fderiv ℝ t (invc y)).comp (mulC (-((cxi y) ^ 2)⁻¹)) :=
            (htd.hasFDerivAt.comp y (hasFDerivAt_invc hy0)).fderiv
          rw [hD]
          simp only [ContinuousLinearMap.comp_apply]
          rw [conf_mul, rhoE_add, rhoE_rhoE, rhoE_rhoE]
          have hsq : -(cxi y) ^ 2 * -((cxi y) ^ 2)⁻¹ = 1 := by
            rw [neg_mul_neg, mul_inv_cancel₀ (pow_ne_zero 2 (cxi_ne hy0))]
          have hlam : -(cxi y) ^ 2 * lam a y = lam b (invc y) := by
            rw [hb]
            have hl := lam_invc a hy0
            rw [← hl, mul_comm (lam (!a) (invc y)), ← mul_assoc, neg_mul_neg,
              mul_inv_cancel₀ (pow_ne_zero 2 (cxi_ne hy0)), one_mul]
          rw [hsq, rhoE_one, hlam]
      glue_natural := fun e sc se hsc _ hcol y hy => by
        change Bool at e
        have hyc : y ∈ ((dirA e).region (stA N e)).collarStrip 1 := hy
        have hy1 : N - 1 < sg e * y 1 ∧ sg e * y 1 < N := by
          have h1 := hyc.1; have h2 := hyc.2
          rw [dist_eq] at h1 h2
          constructor <;> linarith
        have hsc' : ∀ m : ℕ, ContDiffOn ℝ m sc (punct N) := fun m =>
          (hsc m).mono (hpunctT e).symm.subset
        have hcp : chg e y ∈ punct N := chg_mem_punct hN e (by linarith) hy1.2
        set W : PlaneCoord → EuclideanSpace ℝ (Fin (2 * C.d)) := fun w => (eu C.d).symm (sc w)
        have hscW : sc = fun w => eu C.d (W w) := funext fun w => ((eu C.d).apply_symm_apply _).symm
        have hWd : DifferentiableAt ℝ W (chg e y) := by
          have h : DifferentiableAt ℝ sc (chg e y) :=
            ((hsc' 1).contDiffAt ((isOpen_punct N).mem_nhds hcp)).differentiableAt le_rfl
          exact (eu C.d).symm.differentiableAt.comp (chg e y) h
        have hse : se =ᶠ[𝓝 y] fun z => eu C.d (W (chg e z)) := by
          filter_upwards [(CylinderRegion.isOpen_collarStrip _ 1).mem_nhds hyc] with z hz
          have h : sc (chg e z) = (1 : Matrix (Fin (2 * C.d)) (Fin (2 * C.d)) ℝ).mulVec (se z) :=
            hcol z hz
          rw [Matrix.one_mulVec] at h
          rw [← h]
          exact ((eu C.d).apply_symm_apply _).symm
        have happlyB : (coreOpB C.d (r0 N) e).applySmooth (fun w => eu C.d (W w)) (chg e y) =
            eu C.d ((1 / 2 : ℝ) • (fderiv ℝ W (chg e y) (planeDir 0) +
              JmL C.d (fderiv ℝ W (chg e y) (planeDir 1)))) +
            (coreBB C.d (r0 N) e (chg e y)).mulVec (eu C.d (W (chg e y))) := by
          unfold ChartFirstOrder.applySmooth ChartFirstOrder.onJet
          rw [Fin.sum_univ_two]; dsimp only; rw [fderiv_eu, fderiv_eu]
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp only [coreOpB, if_true, if_neg h10, Matrix.smul_mulVec_assoc, Matrix.one_mulVec, Jm_eu]
          rw [← _root_.map_smul (eu C.d), ← _root_.map_smul (eu C.d), ← map_add (eu C.d), ← smul_add]
        show (coreOpB C.d (r0 N) e).applySmooth sc (chg e y) =
          (rhoM C.d (lam e (chg e y))).mulVec ((endOp C.d (fun _ => Real.pi • JmL C.d)).applySmooth se y)
        rw [applySmooth_congr _ hse, end_apply C.d _ (fun z => W (chg e z)) y, hscW,
          happlyB, coreBB_eu C.d (r0_pos N) e (punct_half hcp), rhoM_eu, ← map_add]
        refine congrArg (eu C.d) ?_
        have hch : DifferentiableAt ℝ (chg e) y :=
          ((contDiff_chg e).differentiable (by exact_mod_cast le_top)).differentiableAt
        have hD : fderiv ℝ (fun z => W (chg e z)) y =
            (fderiv ℝ W (chg e y)).comp (fderiv ℝ (chg e) y) := fderiv_comp y hWd hch
        have hneg : (-(1 / 2) : ℝ) • JmL C.d ((Real.pi • JmL C.d) (W (chg e y))) =
            (Real.pi / 2 : ℝ) • W (chg e y) := by
          rw [ContinuousLinearMap.smul_apply, _root_.map_smul, JmL_JmL, smul_neg, smul_neg,
            neg_smul, neg_neg, smul_smul]
          congr 1; ring
        rw [hD, hneg]
        simp only [ContinuousLinearMap.comp_apply]
        rw [fderiv_chg_e1, fderiv_chg_e0, conf_mul, rhoE_add, rhoE_rhoE,
          mul_inv_cancel₀ (lam_ne e (chg_ne e y)), rhoE_one]
      ends := fun a =>
        { collar_gluing := (hDa.ends a).collar_gluing
          elliptic := by
            refine ⟨fun _ _ _ _ => contDiffOn_const, fun i j _ => ?_, fun x _ ξ hξ => ?_⟩
            · change ContDiffOn ℝ _ (fun y : PlaneCoord => (endOp C.d (fun _ => Real.pi • JmL C.d)).B y i j) _
              have heq : (fun y : PlaneCoord => (endOp C.d (fun _ => Real.pi • JmL C.d)).B y i j) =
                  fun _ => ((Real.pi / 2 : ℝ) • (1 : Matrix (Fin (2 * C.d)) (Fin (2 * C.d)) ℝ)) i j :=
                funext fun y => by rw [endOpB_B_eq]
              rw [heq]; exact contDiffOn_const
            · have h10 : (1 : Fin 2) ≠ 0 := by decide
              have e : (endOp C.d (fun _ => Real.pi • JmL C.d)).symbol x ξ =
                  ξ 0 • ((1 / 2 : ℝ) • Jm C.d) +
                    ξ 1 • ((1 / 2 : ℝ) • (1 : Matrix (Fin (2 * C.d)) (Fin (2 * C.d)) ℝ)) := by
                unfold ChartFirstOrder.symbol
                rw [Fin.sum_univ_two]
                simp only [endOp, if_true, if_neg h10]
              show Function.Bijective ((endOp C.d (fun _ => Real.pi • JmL C.d)).symbol x ξ).mulVec
              rw [e]
              exact end_symbol C.d hξ
          periodic_A := fun _ _ _ => rfl
          periodic_B := fun _ _ => rfl
          limit_elliptic := fun _ ξ hξ => end_symbol C.d hξ
          converges_a₁ := converges_of_eq _ _ _ _ fun _ => rfl
          converges_a₀ := converges_of_eq _ _ _ _ fun _ => rfl
          converges_b := converges_of_eq _ _ _ _ fun y => by
            change (endOp C.d (fun _ => Real.pi • JmL C.d)).B y = (constEndLimit C.d).b (y 0)
            rw [endOpB_B_eq, constEndLimit_b]
          spectral := hlim }
      ends_disjoint := hDa.ends_disjoint
      weights := by
        refine ⟨hDa.weights.1, hDa.weights.2.1, fun e => ?_⟩
        exact lt_of_lt_of_le (lt_trans hDa.weights.2.1.2 (by linarith [Real.pi_gt_three])) hpi }

theorem constCylD_op (hd : 0 < C.d) (a : Bool) :
    (constCylD C Cn hN reg E hd).op a = coreOpB C.d (r0 N) a := rfl

theorem constCylD_endOp (hd : 0 < C.d) (e : Bool) :
    ((constCylD C Cn hN reg E hd).endData e).op = endOp C.d (fun _ => Real.pi • JmL C.d) := rfl

set_option maxHeartbeats 800000 in
theorem constCylD_weakImage_mulJm (hd : 0 < C.d) {δb δm : ℝ}
    {s : SrcTuple (constCylD C Cn hN reg E hd)} {η : TgtTuple (constCylD C Cn hN reg E hd)}
    (hW : IsWeakImage (constCylD C Cn hN reg E hd) δb δm s η) :
    IsWeakImage (constCylD C Cn hN reg E hd) δb δm
      (mulJmSrc (constCylD C Cn hN reg E hd) s) (mulJmTgt (constCylD C Cn hN reg E hd) η) := by
  refine ⟨fun a => ?_, fun e => ?_⟩
  · have hWa := hW.1 a
    rw [constCylD_op] at hWa ⊢
    refine weakEquation_mulJm_of_comm (coreOpB C.d (r0 N) a) (fun _ _ => rfl) (fun dir => ?_)
      (fun x => ?_) hWa
    · fin_cases dir <;> simp [coreOpB, Matrix.smul_mul, Matrix.mul_smul]
    · simp only [coreOpB, coreBB, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul]
      rw [Jm_comm_rhoM]
  · have hWe := hW.2 e
    rw [constCylD_endOp] at hWe ⊢
    have hsrc : srcEndExpr (constCylD C Cn hN reg E hd) δb δm
        (mulJmSrc (constCylD C Cn hN reg E hd) s) e =
        fun y => Jm C.d *ᵥ srcEndExpr (constCylD C Cn hN reg E hd) δb δm s e y := by
      funext y
      simp only [srcEndExpr, mulJmSrc, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_add,
        Matrix.mulVec_smul]
    rw [hsrc]
    refine weakEquation_mulJm_of_comm (endOp C.d (fun _ => Real.pi • JmL C.d))
      (fun _ _ => rfl) (fun dir => ?_) (fun x => ?_) hWe
    · fin_cases dir <;> simp [endOp, Matrix.smul_mul, Matrix.mul_smul]
    · rw [endOpB_B_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

end ConstPartner

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign
end
