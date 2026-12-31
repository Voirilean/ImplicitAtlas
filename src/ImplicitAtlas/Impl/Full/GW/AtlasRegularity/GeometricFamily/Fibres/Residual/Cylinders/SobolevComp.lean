import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders.SobolevAlgebra

/-!
# Composition and Vector Assembly for the Weighted Sobolev Algebra

Proves:
1. `GoodReg.of_derivs`: upgrading first-order `GoodDecay` derivatives to `GoodReg (n + 1)`.
2. `goodReg_comp_smooth`: `C^∞` composition `φ ∘ F` preserves `GoodReg` with constants uniform in `F`.
3. `goodDecay_to_hasPieceNormSq`: componentwise `GoodDecay (k - 1)` yields `HasPieceNormSq` with
   explicit quadratic bound in the `L²` parameters.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders

set_option maxHeartbeats 2000000

section TailJet

/-- Split off the last element of a non-empty word. -/
def splitLast : List (Fin 2) → Option (List (Fin 2) × Fin 2)
  | [] => none
  | [d] => some ([], d)
  | e :: d :: w => (splitLast (d :: w)).map fun p => (e :: p.1, p.2)

lemma splitLast_cons_ne_nil (e : Fin 2) {w : List (Fin 2)} (hw : w ≠ []) :
    splitLast (e :: w) = (splitLast w).map fun p => (e :: p.1, p.2) := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons d w' => rfl

lemma splitLast_spec : ∀ w : List (Fin 2), w ≠ [] →
    ∃ u d, splitLast w = some (u, d) ∧ w = u ++ [d] ∧ u.length + 1 = w.length
  | [], h => (h rfl).elim
  | [d], _ => ⟨[], d, rfl, rfl, rfl⟩
  | e :: d :: w, _ => by
    obtain ⟨u, d', hsp, heq, hlen⟩ := splitLast_spec (d :: w) (by simp)
    refine ⟨e :: u, d', ?_, ?_, ?_⟩
    · simp [splitLast, hsp]
    · simp [heq]
    · simp [hlen]

/-- Reconstruct a scalar weak jet of order `n + 1` from the function and jets of its two
coordinate partial derivatives. -/
def tailJet (f : PlaneCoord → ℝ) (Jd : Fin 2 → List (Fin 2) → PlaneCoord → ℝ)
    (w : List (Fin 2)) : PlaneCoord → ℝ :=
  match splitLast w with
  | none => f
  | some (u, d) => Jd d u

lemma tailJet_nil (f : PlaneCoord → ℝ) (Jd : Fin 2 → List (Fin 2) → PlaneCoord → ℝ) :
    tailJet f Jd [] = f := rfl

lemma tailJet_single (f : PlaneCoord → ℝ) (Jd : Fin 2 → List (Fin 2) → PlaneCoord → ℝ) (d : Fin 2) :
    tailJet f Jd [d] = Jd d [] := rfl

lemma partialWord_append_scalar {u v : List (Fin 2)} (f : PlaneCoord → ℝ) :
    partialWord (u ++ v) f = partialWord u (partialWord v f) := by
  induction u with
  | nil => rfl
  | cons d u ih =>
    ext y
    simp only [List.cons_append, partialWord, ih]

lemma hasScalarJet_tailJet {U : Set PlaneCoord} (hU : IsOpen U) {n : ℕ}
    {f : PlaneCoord → ℝ} (hf : ContDiffOn ℝ 1 f U)
    {Jd : Fin 2 → List (Fin 2) → PlaneCoord → ℝ}
    (hJd : ∀ d : Fin 2, HasScalarJet U n (fun y => fderiv ℝ f y (planeDir d)) (Jd d)) :
    HasScalarJet U (n + 1) f (tailJet f Jd) := by
  refine hasScalarJet_of_step EventuallyEq.rfl fun d w hw => ?_
  cases w with
  | nil =>
    have h1 := chartWeakDeriv_of_contDiffOn hU hf d
    exact chartWeakDeriv_congr EventuallyEq.rfl (hasScalarJet_nil (hJd d)) h1
  | cons e w' =>
    obtain ⟨u, d₀, hsp, _, hlen⟩ := splitLast_spec (e :: w') (by simp)
    have hsp' : splitLast (d :: e :: w') = some (d :: u, d₀) := by
      simp [splitLast_cons_ne_nil d (show e :: w' ≠ [] by simp), hsp]
    have htail1 : tailJet f Jd (e :: w') = Jd d₀ u := by simp [tailJet, hsp]
    have htail2 : tailJet f Jd (d :: e :: w') = Jd d₀ (d :: u) := by simp [tailJet, hsp']
    rw [htail1, htail2]
    exact hasScalarJet_step hU (hJd d₀) (by simp at hw hlen; omega)

end TailJet

section Composition

/-- Upgrading first-order `GoodDecay n` derivatives to `GoodReg (n + 1)`. -/
theorem GoodReg.of_derivs {r : CylinderRegion} {k n : ℕ} (hk : 6 ≤ k) (_hn : n + 1 ≤ k - 1)
    {δ B M L : ℝ} (hB : 0 ≤ B) {f : PlaneCoord → ℝ}
    (hcd : ContDiffOn ℝ ((min (n + 1) (k - 3) : ℕ) : WithTop ℕ∞) f r.strip)
    (hbd0 : ∀ y ∈ r.strip, |f y| ≤ B)
    (hd : ∀ d : Fin 2, GoodDecay r k δ n (fun y => fderiv ℝ f y (planeDir d)) M L) :
    GoodReg r k δ (n + 1) f (max B M) L := by
  have hM : 0 ≤ M := (hd 0).1.1
  have hL : 0 ≤ L := (hd 0).1.2.1
  choose Jd hJd_jet hJd_ae hJd_L2 using fun d => (hd d).1.2.2.2.2
  have hf1 : ContDiffOn ℝ 1 f r.strip := by
    have hge : (1 : WithTop ℕ∞) ≤ ((min (n + 1) (k - 3) : ℕ) : WithTop ℕ∞) := by
      have : 1 ≤ min (n + 1) (k - 3) := by omega
      exact_mod_cast this
    exact hcd.of_le hge
  refine ⟨le_trans hB (le_max_left _ _), hL, hcd, ?_, tailJet f Jd,
    hasScalarJet_tailJet r.isOpen_strip hf1 hJd_jet, ?_, ?_⟩
  · intro w hw y hy
    cases w with
    | nil => exact (hbd0 y hy).trans (le_max_left _ _)
    | cons e w' =>
      obtain ⟨u, d, _, heq, hlen⟩ := splitLast_spec (e :: w') (by simp)
      have hu : u.length ≤ min n (k - 3) := by omega
      have hpw : partialWord (e :: w') f y =
          partialWord u (fun z => fderiv ℝ f z (planeDir d)) y := by
        rw [heq, partialWord_append_scalar]; rfl
      rw [hpw]
      exact ((hd d).1.2.2.2.1 u hu y hy).trans (le_max_right _ _)
  · intro w hw
    cases w with
    | nil => exact EventuallyEq.rfl
    | cons e w' =>
      obtain ⟨u, d, hsp, heq, hlen⟩ := splitLast_spec (e :: w') (by simp)
      have hu : u.length ≤ min n (k - 3) := by omega
      have htail : tailJet f Jd (e :: w') = Jd d u := by simp [tailJet, hsp]
      have hpw : partialWord (e :: w') f =
          partialWord u (fun z => fderiv ℝ f z (planeDir d)) := by
        rw [heq, partialWord_append_scalar]; rfl
      rw [htail, hpw]
      exact hJd_ae d u hu
  · intro w hw1 hwn
    obtain ⟨u, d, hsp, _, hlen⟩ := splitLast_spec w (List.ne_nil_of_length_pos (by omega))
    have htail : tailJet f Jd w = Jd d u := by simp [tailJet, hsp]
    rw [htail]
    cases u with
    | nil =>
      have hnil := ae_period_of_ae_strip (hasScalarJet_nil (hJd_jet d))
      exact (hd d).2.congr_ae hnil
    | cons e u' =>
      exact hJd_L2 d (e :: u') (by simp) (by omega)

/-- Smooth composition `φ ∘ F` preserves `GoodReg` with constants uniform over all `F` mapping
into a fixed compact subset `K ⊆ W`. -/
theorem goodReg_comp_smooth {r : CylinderRegion} {k : ℕ} (hk : 6 ≤ k) {δ : ℝ}
    {N : ℕ} {K W : Set (Fin N → ℝ)} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W)
    {M_F L_F : ℝ} (hMF : 0 ≤ M_F) (hLF : 0 ≤ L_F)
    (n : ℕ) (hn : n ≤ k - 1) :
    ∀ {φ : (Fin N → ℝ) → ℝ}, ContDiffOn ℝ ∞ φ W →
      ∃ M' L' : ℝ, 0 ≤ M' ∧ 0 ≤ L' ∧
        ∀ F : PlaneCoord → (Fin N → ℝ),
          (∀ y ∈ r.strip, F y ∈ K) →
          (∀ i, ContDiffOn ℝ ((k - 2 : ℕ) : WithTop ℕ∞) (fun y => F y i) r.strip) →
          (∀ i (d : Fin 2), GoodDecay r k δ (k - 1)
            (fun y => fderiv ℝ (fun z => F z i) y (planeDir d)) M_F L_F) →
          GoodReg r k δ n (fun y => φ (F y)) M' L' := by
  induction n with
  | zero =>
    intro φ hφ
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hφ.continuousOn.mono hKW)
    refine ⟨max B 0, 0, le_max_right _ _, le_rfl, fun F hFK hFcd _ => ?_⟩
    have hFcont : ContinuousOn F r.strip := continuousOn_pi.mpr fun i => (hFcd i).continuousOn
    have hcomp : ContinuousOn (fun y => φ (F y)) r.strip :=
      hφ.continuousOn.comp hFcont fun y hy => hKW (hFK y hy)
    refine ⟨le_max_right _ _, le_rfl, by simpa using (contDiffOn_zero (𝕜 := ℝ)).mpr hcomp, ?_,
      fun _ => fun y => φ (F y), hasScalarJet_of_step EventuallyEq.rfl (fun _ _ hw => by omega),
      fun w hw => by
        have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hw0; exact EventuallyEq.rfl,
      fun w hw1 hwn => by omega⟩
    intro w hw y hy
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hw0
    exact le_trans (by simpa [partialWord, Real.norm_eq_abs] using hB (F y) (hFK y hy))
      (le_max_left _ _)
  | succ n ih =>
    intro φ hφ
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hφ.continuousOn.mono hKW)
    let ψ : Fin N → (Fin N → ℝ) → ℝ := fun i z => fderiv ℝ φ z (Pi.single i 1)
    have hψ : ∀ i, ContDiffOn ℝ ∞ (ψ i) W := fun i =>
      (hφ.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const
    choose Mi Li hMi_nn hLi_nn hψ_reg using fun i => ih (Nat.le_of_succ_le hn) (hψ i)
    let Mterm : Fin N → ℝ := fun i => (2 : ℝ) ^ k * (Mi i * M_F)
    let Lterm : Fin N → ℝ := fun i => (4 : ℝ) ^ k * (Mi i * L_F + M_F * Li i)
    let Md : ℝ := ∑ i : Fin N, Mterm i
    let Ld : ℝ := (Real.sqrt 2) ^ N * ∑ i : Fin N, Lterm i
    have hMd_nn : 0 ≤ Md := Finset.sum_nonneg fun i _ => by
      have := hMi_nn i; dsimp [Mterm]; positivity
    have hLd_nn : 0 ≤ Ld := mul_nonneg (pow_nonneg (Real.sqrt_nonneg 2) N)
      (Finset.sum_nonneg fun i _ => by
        have := hMi_nn i; have := hLi_nn i; dsimp [Lterm]; positivity)
    refine ⟨max (max B 0) Md, Ld, le_trans (le_max_right B 0) (le_max_left _ _), hLd_nn,
      fun F hFK hFcd hFd => ?_⟩
    have hFcd_all : ContDiffOn ℝ ((k - 2 : ℕ) : WithTop ℕ∞) F r.strip := contDiffOn_pi.mpr hFcd
    have hcomp_cd : ContDiffOn ℝ ((min (n + 1) (k - 3) : ℕ) : WithTop ℕ∞)
        (fun y => φ (F y)) r.strip := by
      have h1 : ContDiffOn ℝ ((k - 2 : ℕ) : WithTop ℕ∞) (fun y => φ (F y)) r.strip :=
        (contDiffOn_infty.mp hφ (k - 2)).comp hFcd_all fun y hy => hKW (hFK y hy)
      have hle : min (n + 1) (k - 3) ≤ k - 2 := by omega
      exact h1.of_le (by exact_mod_cast hle)
    have hbd0 : ∀ y ∈ r.strip, |φ (F y)| ≤ max B 0 := fun y hy =>
      le_trans (by simpa [Real.norm_eq_abs] using hB (F y) (hFK y hy)) (le_max_left _ _)
    have hderiv_decay : ∀ d : Fin 2, GoodDecay r k δ n
        (fun y => fderiv ℝ (fun z => φ (F z)) y (planeDir d)) Md Ld := by
      intro d
      have hterm : ∀ i : Fin N, GoodDecay r k δ n
          (fun y => ψ i (F y) * fderiv ℝ (fun z => F z i) y (planeDir d)) (Mterm i) (Lterm i) :=
        fun i => (hψ_reg i F hFK hFcd hFd).mul_decay hk (Nat.le_of_succ_le hn)
          ((hFd i d).mono_order (Nat.le_of_succ_le hn))
      obtain ⟨M', L', hM', hL', hsum⟩ := GoodDecay.finset_sum hterm
      have hMeq : M' = Md := hM'
      have hLeq : L' = Ld := by rw [hL', Fintype.card_fin]
      rw [hMeq, hLeq] at hsum
      refine hsum.congr fun y hy => ?_
      have hφ_diff : DifferentiableAt ℝ φ (F y) :=
        (hφ.contDiffAt (hW.mem_nhds (hKW (hFK y hy)))).differentiableAt (by simp)
      have h1le : (1 : WithTop ℕ∞) ≤ ((k - 2 : ℕ) : WithTop ℕ∞) := by
        have : 1 ≤ k - 2 := by omega
        exact_mod_cast this
      have hF_diff : DifferentiableAt ℝ F y :=
        ((hFcd_all.of_le h1le).contDiffAt (r.isOpen_strip.mem_nhds hy)).differentiableAt le_rfl
      have hchain := (hφ_diff.hasFDerivAt.comp y hF_diff.hasFDerivAt).fderiv
      change (∑ i : Fin N, ψ i (F y) * fderiv ℝ (fun z => F z i) y (planeDir d)) =
        fderiv ℝ (φ ∘ F) y (planeDir d)
      rw [hchain, ContinuousLinearMap.comp_apply]
      set v : Fin N → ℝ := fderiv ℝ F y (planeDir d)
      have hv_eq : v = ∑ i : Fin N, v i • (Pi.single i (1 : ℝ) : Fin N → ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have hcoord : ∀ i : Fin N, v i = fderiv ℝ (fun z => F z i) y (planeDir d) := fun i => by
        have hproj := (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp y hF_diff.hasFDerivAt
        change ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ F y)) (planeDir d) = _
        rw [← hproj.fderiv]; rfl
      conv_rhs => rw [hv_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [_root_.map_smul, smul_eq_mul, hcoord i, mul_comm]
    exact GoodReg.of_derivs hk hn (le_max_right B 0) hcomp_cd hbd0 hderiv_decay

end Composition

section Assembly

/-- Componentwise `GoodDecay (k - 1)` yields `HasPieceNormSq r 0 (k - 1) δ 0` with explicit
quadratic bound in the weighted `L²` bounds `L i`. -/
theorem goodDecay_to_hasPieceNormSq {ι : Type*} [Fintype ι] {r : CylinderRegion} {k : ℕ}
    (hk : 6 ≤ k) {δ : ℝ} {v : PlaneCoord → ι → ℝ} {M L : ι → ℝ}
    (hv : ∀ i, GoodDecay r k δ (k - 1) (fun y => v y i) (M i) (L i)) :
    ∃ s : ℝ, HasPieceNormSq r 0 (k - 1) δ 0 v s ∧
      s ≤ (k : ℝ) * (2 : ℝ) ^ (k - 1) * ∑ i : ι, (L i) ^ 2 := by
  choose Ji hJi_jet _ hJi_L2 using fun i => (hv i).1.2.2.2.2
  let J : List (Fin 2) → PlaneCoord → ι → ℝ := fun w y i => Ji i w y
  have hJ : HasCovJet r.strip 0 (k - 1) v J := by
    intro w hw
    induction w with
    | nil =>
      have hall : ∀ᵐ y ∂(volume.restrict r.strip), ∀ i : ι, v y i = Ji i [] y :=
        ae_all_iff.mpr fun i => hasScalarJet_nil (hJi_jet i)
      exact hall.mono fun _ hy => funext hy
    | cons d w ih =>
      refine ⟨fun y i => Ji i w y, ih (Nat.le_of_succ_le hw), ?_⟩
      rw [chartWeakCovDeriv_zero_iff]
      intro i
      exact hasScalarJet_step r.isOpen_strip (hJi_jet i) hw
  have hsum_L_nn : 0 ≤ ∑ i : ι, (L i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hterm : ∀ j ∈ Finset.range ((k - 1) + 1),
      Integrable (fun y => (pieceJets 0 v J y j) ^ 2 * Real.exp (2 * δ * r.distance y))
        (volume.restrict r.period) ∧
      (∫ y in r.period, (pieceJets 0 v J y j) ^ 2 * Real.exp (2 * δ * r.distance y)) ≤
        (2 : ℝ) ^ (k - 1) * ∑ i : ι, (L i) ^ 2 := by
    intro j hj
    have hjk : j ≤ k - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    cases j with
    | zero =>
      have heq : (fun y => (pieceJets 0 v J y 0) ^ 2 * Real.exp (2 * δ * r.distance y)) =
          fun y => ∑ i : ι, (v y i) ^ 2 * Real.exp (2 * δ * r.distance y) := by
        ext y
        simp only [pieceJets, sub_zero, frameNormSq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.sum_mul]
      rw [heq]
      have hint : Integrable (fun y => ∑ i : ι, (v y i) ^ 2 * Real.exp (2 * δ * r.distance y))
          (volume.restrict r.period) :=
        integrable_finset_sum Finset.univ fun i _ => (hv i).2.2.2.1
      refine ⟨hint, ?_⟩
      rw [integral_finset_sum _ fun i _ => (hv i).2.2.2.1]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
      calc ∑ i : ι, ∫ y in r.period, (v y i) ^ 2 * Real.exp (2 * δ * r.distance y)
          ≤ ∑ i : ι, (L i) ^ 2 := Finset.sum_le_sum fun i _ => (hv i).2.2.2.2
        _ ≤ (2 : ℝ) ^ (k - 1) * ∑ i : ι, (L i) ^ 2 := by nlinarith
    | succ m =>
      have heq : (fun y => (pieceJets 0 v J y (m + 1)) ^ 2 * Real.exp (2 * δ * r.distance y)) =
          fun y => ∑ w : Fin (m + 1) → Fin 2, ∑ i : ι,
            (Ji i (List.ofFn w) y) ^ 2 * Real.exp (2 * δ * r.distance y) := by
        ext y
        simp only [pieceJets, covTensorNormSq, frameNormSq, J,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Finset.sum_mul]
      rw [heq]
      have hw_int : ∀ (w : Fin (m + 1) → Fin 2) (i : ι),
          Integrable (fun y => (Ji i (List.ofFn w) y) ^ 2 * Real.exp (2 * δ * r.distance y))
            (volume.restrict r.period) := fun w i =>
        (hJi_L2 i (List.ofFn w) (by simp) (by simpa using hjk)).2.2.1
      have hint : Integrable (fun y => ∑ w : Fin (m + 1) → Fin 2, ∑ i : ι,
          (Ji i (List.ofFn w) y) ^ 2 * Real.exp (2 * δ * r.distance y))
          (volume.restrict r.period) :=
        integrable_finset_sum Finset.univ fun w _ =>
          integrable_finset_sum Finset.univ fun i _ => hw_int w i
      refine ⟨hint, ?_⟩
      rw [integral_finset_sum _ fun w _ =>
        integrable_finset_sum Finset.univ fun i _ => hw_int w i]
      have hcard : (Fintype.card (Fin (m + 1) → Fin 2) : ℝ) = (2 : ℝ) ^ (m + 1) := by simp
      have hpow : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (k - 1) :=
        pow_le_pow_right₀ (by norm_num) hjk
      calc ∑ w : Fin (m + 1) → Fin 2, ∫ y in r.period, ∑ i : ι,
            (Ji i (List.ofFn w) y) ^ 2 * Real.exp (2 * δ * r.distance y)
          = ∑ w : Fin (m + 1) → Fin 2, ∑ i : ι, ∫ y in r.period,
            (Ji i (List.ofFn w) y) ^ 2 * Real.exp (2 * δ * r.distance y) :=
            Finset.sum_congr rfl fun w _ => integral_finset_sum _ fun i _ => hw_int w i
        _ ≤ ∑ _w : Fin (m + 1) → Fin 2, ∑ i : ι, (L i) ^ 2 :=
            Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun i _ =>
              (hJi_L2 i (List.ofFn w) (by simp) (by simpa using hjk)).2.2.2
        _ = (2 : ℝ) ^ (m + 1) * ∑ i : ι, (L i) ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        _ ≤ (2 : ℝ) ^ (k - 1) * ∑ i : ι, (L i) ^ 2 :=
            mul_le_mul_of_nonneg_right hpow hsum_L_nn
  have hfin : weightedFinite (volume.restrict r.period) (k - 1) δ r.distance (pieceJets 0 v J) := by
    have heq : (fun y => (∑ j ∈ Finset.range ((k - 1) + 1), (pieceJets 0 v J y j) ^ 2) *
        Real.exp (2 * δ * r.distance y)) =
        fun y => ∑ j ∈ Finset.range ((k - 1) + 1),
          (pieceJets 0 v J y j) ^ 2 * Real.exp (2 * δ * r.distance y) := by
      ext y; rw [Finset.sum_mul]
    unfold weightedFinite
    rw [heq]
    exact integrable_finset_sum _ fun j hj => (hterm j hj).1
  refine ⟨weightedIntegral (volume.restrict r.period) (k - 1) δ r.distance (pieceJets 0 v J),
    ⟨J, hJ, hfin, by simp [frameNormSq]⟩, ?_⟩
  have heq : weightedIntegral (volume.restrict r.period) (k - 1) δ r.distance (pieceJets 0 v J) =
      ∑ j ∈ Finset.range ((k - 1) + 1),
        ∫ y in r.period, (pieceJets 0 v J y j) ^ 2 * Real.exp (2 * δ * r.distance y) := by
    unfold weightedIntegral
    have hmul : (fun y => (∑ j ∈ Finset.range ((k - 1) + 1), (pieceJets 0 v J y j) ^ 2) *
        Real.exp (2 * δ * r.distance y)) =
        fun y => ∑ j ∈ Finset.range ((k - 1) + 1),
          (pieceJets 0 v J y j) ^ 2 * Real.exp (2 * δ * r.distance y) := by
      ext y; rw [Finset.sum_mul]
    rw [hmul, integral_finset_sum _ fun j hj => (hterm j hj).1]
  rw [heq]
  have hcard : ((Finset.range ((k - 1) + 1)).card : ℝ) = (k : ℝ) := by
    rw [Finset.card_range]; norm_cast; omega
  calc ∑ j ∈ Finset.range ((k - 1) + 1),
        ∫ y in r.period, (pieceJets 0 v J y j) ^ 2 * Real.exp (2 * δ * r.distance y)
      ≤ ∑ _j ∈ Finset.range ((k - 1) + 1), ((2 : ℝ) ^ (k - 1) * ∑ i : ι, (L i) ^ 2) :=
        Finset.sum_le_sum fun j hj => (hterm j hj).2
    _ = (k : ℝ) * (2 : ℝ) ^ (k - 1) * ∑ i : ι, (L i) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_assoc]

end Assembly

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders
