import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Back.CoreSmooth

/-!
# Pointwise Matrix-Jet Bound and Core Uniform Bound for `w.back` (Pardon B.7.3)

Establishes a reusable pointwise `pieceJets` bound for `matrixJet M J` and applies it to
`coreBackMat g i` on `disk 1 ⊆ disk 2` to obtain a `p`-independent `CompactSq` norm bound
for `g.coreForm 0 (w.form 0 (w.back p h)) i`.
-/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open Set Topology Filter MeasureTheory AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Back

section CoreBound

private theorem wordSplits_length : ∀ u : List (Fin 2), (wordSplits u).length = 2 ^ u.length
  | [] => rfl
  | d :: w => by
    simp [wordSplits, List.length_flatMap, Function.comp_def, wordSplits_length w, pow_succ]

private theorem list_sum_le_of_forall_le {α : Type*} :
    ∀ (l : List α) (f g : α → ℝ), (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum
  | [], _, _, _ => le_rfl
  | a :: t, f, g, h => by
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (List.mem_cons_self a t))
      (list_sum_le_of_forall_le t f g fun b hb => h b (List.mem_cons_of_mem a hb))

private theorem list_sum_sq_le_length_mul_sum_sq {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map f).sum ^ 2 ≤ (l.length : ℝ) * (l.map fun a => f a ^ 2).sum := by
  have hmap : ∀ g : α → ℝ, (l.map g).sum = ∑ i : Fin l.length, g (l.get i) := fun g => by
    rw [← List.sum_ofFn]; congr 1
    exact List.ext_getElem (by simp) fun n hn1 hn2 => by simp
  rw [hmap f, hmap (fun a => f a ^ 2)]
  simpa [Finset.card_univ, Fintype.card_fin] using
    sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin l.length))) (f := fun i => f (l.get i))

/-- Pointwise bound on `frameNormSq (matrixJet M J u z)` in terms of `∑ l ≤ k, (pieceJets 0 f J z l)^2`. -/
theorem frameNormSq_matrixJet_le {ι : Type*} [Fintype ι] {k : ℕ} {B : ℝ} (hB0 : 0 ≤ B)
    {M : PlaneCoord → ι → ι → ℝ} {f : PlaneCoord → ι → ℝ}
    {J : List (Fin 2) → PlaneCoord → ι → ℝ} {z : PlaneCoord}
    (hJ0 : J [] z = f z)
    (hB : ∀ w : List (Fin 2), w.length ≤ k → ∀ r c : ι, |dirDerivWord w (fun y => M y r c) z| ≤ B)
    {u : List (Fin 2)} (hu : u.length ≤ k) :
    frameNormSq (matrixJet M J u z) ≤
      (Fintype.card ι : ℝ) ^ 2 * (2 ^ k : ℝ) ^ 2 * B ^ 2 *
        ∑ l ∈ Finset.range (k + 1), (pieceJets 0 f J z l) ^ 2 := by
  set d_ι : ℝ := (Fintype.card ι : ℝ)
  set S : ℝ := ∑ l ∈ Finset.range (k + 1), (pieceJets 0 f J z l) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcard_ws : ((wordSplits u).length : ℝ) ≤ 2 ^ k := by
    rw [wordSplits_length]
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hu
  have hq_le : ∀ q ∈ wordSplits u, frameNormSq (J q.2 z) ≤ S := by
    intro q hq
    have hq2 : q.2.length ≤ k := by have := wordSplits_length_sum u q hq; omega
    have hmem : q.2.length ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hq2)
    have hstep : frameNormSq (J q.2 z) ≤ (pieceJets 0 f J z q.2.length) ^ 2 := by
      cases hlen : q.2.length with
      | zero =>
        have hnil : q.2 = [] := List.eq_nil_of_length_eq_zero hlen
        rw [hnil, hJ0, pieceJets_zero_sq, sub_zero]
      | succ l' =>
        rw [pieceJets_succ_sq]
        let v : Fin (l' + 1) → Fin 2 := fun m => q.2.get (m.cast hlen.symm)
        have hofFn : List.ofFn v = q.2 := by
          apply List.ext_getElem (by simp [hlen])
          intro n hn1 hn2
          simp only [List.getElem_ofFn, v, Fin.cast_mk]
          rfl
        rw [← hofFn]
        unfold covTensorNormSq
        exact Finset.single_le_sum (f := fun w : Fin (l' + 1) → Fin 2 => frameNormSq (J (List.ofFn w) z))
          (fun _ _ => frameNormSq_nonneg _) (Finset.mem_univ v)
    exact hstep.trans (Finset.single_le_sum (f := fun l => (pieceJets 0 f J z l) ^ 2)
      (fun _ _ => sq_nonneg _) hmem)
  have hswap : ∑ c : ι, ((wordSplits u).map (fun q => (J q.2 z c) ^ 2)).sum =
      ((wordSplits u).map (fun q => frameNormSq (J q.2 z))).sum := by
    induction wordSplits u with
    | nil => simp
    | cons q qs ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, frameNormSq]
  have hws_sum : ((wordSplits u).map (fun q => frameNormSq (J q.2 z))).sum ≤ (2 ^ k : ℝ) * S := by
    have h1 : ((wordSplits u).map (fun q => frameNormSq (J q.2 z))).sum ≤
        ((wordSplits u).map (fun _ => S)).sum :=
      list_sum_le_of_forall_le _ _ _ hq_le
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hcard_ws hS_nn)
  have hrow : ∀ r : ι, (matrixJet M J u z r) ^ 2 ≤ d_ι * (2 ^ k : ℝ) ^ 2 * B ^ 2 * S := by
    intro r
    have hcs1 : (∑ c : ι, ((wordSplits u).map (fun q =>
        dirDerivWord q.1 (fun y => M y r c) z * J q.2 z c)).sum) ^ 2 ≤
        d_ι * ∑ c : ι, (((wordSplits u).map (fun q =>
          dirDerivWord q.1 (fun y => M y r c) z * J q.2 z c)).sum) ^ 2 := by
      simpa [d_ι, Finset.card_univ] using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun c : ι => ((wordSplits u).map (fun q =>
          dirDerivWord q.1 (fun y => M y r c) z * J q.2 z c)).sum)
    have hcs2 : ∀ c : ι, (((wordSplits u).map (fun q =>
        dirDerivWord q.1 (fun y => M y r c) z * J q.2 z c)).sum) ^ 2 ≤
        ((wordSplits u).length : ℝ) * ((wordSplits u).map (fun q =>
          (dirDerivWord q.1 (fun y => M y r c) z * J q.2 z c) ^ 2)).sum := fun c =>
      list_sum_sq_le_length_mul_sum_sq (wordSplits u)
        (fun q => dirDerivWord q.1 (fun y => M y r c) z * J q.2 z c)
    have hterm : ∀ c : ι, ((wordSplits u).map (fun q =>
        (dirDerivWord q.1 (fun y => M y r c) z * J q.2 z c) ^ 2)).sum ≤
        B ^ 2 * ((wordSplits u).map (fun q => (J q.2 z c) ^ 2)).sum := by
      intro c
      rw [← List.sum_map_mul_left]
      refine list_sum_le_of_forall_le _ _ _ fun q hq => ?_
      have hq1 : q.1.length ≤ k := by have := wordSplits_length_sum u q hq; omega
      have hbq := hB q.1 hq1 r c
      have hsq : (dirDerivWord q.1 (fun y => M y r c) z) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (dirDerivWord q.1 (fun y => M y r c) z)]) hbq
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    calc (matrixJet M J u z r) ^ 2
        ≤ d_ι * ∑ c : ι, (((wordSplits u).map (fun q =>
            dirDerivWord q.1 (fun y => M y r c) z * J q.2 z c)).sum) ^ 2 := hcs1
      _ ≤ d_ι * ∑ c : ι, ((wordSplits u).length : ℝ) *
            (B ^ 2 * ((wordSplits u).map (fun q => (J q.2 z c) ^ 2)).sum) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) (by positivity)
          exact (hcs2 c).trans (mul_le_mul_of_nonneg_left (hterm c) (Nat.cast_nonneg _))
      _ = d_ι * ((wordSplits u).length : ℝ) * B ^ 2 *
            ((wordSplits u).map (fun q => frameNormSq (J q.2 z))).sum := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, hswap]; ring
      _ ≤ d_ι * (2 ^ k : ℝ) * B ^ 2 * ((2 ^ k : ℝ) * S) := by
          have h1 : d_ι * ((wordSplits u).length : ℝ) * B ^ 2 ≤ d_ι * (2 ^ k : ℝ) * B ^ 2 := by
            have : 0 ≤ d_ι * B ^ 2 := by positivity
            nlinarith
          have hnn : 0 ≤ ((wordSplits u).map (fun q => frameNormSq (J q.2 z))).sum := by
            refine List.sum_nonneg fun x hx => ?_
            rw [List.mem_map] at hx; rcases hx with ⟨q, _, rfl⟩; exact frameNormSq_nonneg _
          exact mul_le_mul h1 hws_sum hnn (by positivity)
      _ = d_ι * (2 ^ k : ℝ) ^ 2 * B ^ 2 * S := by ring
  calc frameNormSq (matrixJet M J u z)
      ≤ ∑ _r : ι, d_ι * (2 ^ k : ℝ) ^ 2 * B ^ 2 * S := Finset.sum_le_sum fun r _ => hrow r
    _ = d_ι ^ 2 * (2 ^ k : ℝ) ^ 2 * B ^ 2 * S := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Pointwise bound on `∑ l ≤ k, (pieceJets 0 f₀ J₀ z l)^2` when `J₀` agrees with `matrixJet M Jₚ` at `z`. -/
theorem sum_pieceJets_matrixJet_le {ι : Type*} [Fintype ι] {k : ℕ} {B : ℝ} (hB0 : 0 ≤ B)
    {M : PlaneCoord → ι → ι → ℝ} {f₀ fₚ : PlaneCoord → ι → ℝ}
    {J₀ Jₚ : List (Fin 2) → PlaneCoord → ι → ℝ} {z : PlaneCoord}
    (hf₀ : f₀ z = matrixJet M Jₚ [] z)
    (hJp0 : Jₚ [] z = fₚ z)
    (hJeq : ∀ u : List (Fin 2), u.length ≤ k → J₀ u z = matrixJet M Jₚ u z)
    (hB : ∀ w : List (Fin 2), w.length ≤ k → ∀ r c : ι, |dirDerivWord w (fun y => M y r c) z| ≤ B) :
    ∑ l ∈ Finset.range (k + 1), (pieceJets 0 f₀ J₀ z l) ^ 2 ≤
      (k + 1 : ℝ) * (2 ^ k : ℝ) ^ 3 * (Fintype.card ι : ℝ) ^ 2 * B ^ 2 *
        ∑ m ∈ Finset.range (k + 1), (pieceJets 0 fₚ Jₚ z m) ^ 2 := by
  set d_ι : ℝ := (Fintype.card ι : ℝ)
  set S : ℝ := ∑ m ∈ Finset.range (k + 1), (pieceJets 0 fₚ Jₚ z m) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlevel : ∀ l ∈ Finset.range (k + 1),
      (pieceJets 0 f₀ J₀ z l) ^ 2 ≤ (2 ^ k : ℝ) ^ 3 * d_ι ^ 2 * B ^ 2 * S := by
    intro l hl
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    cases l with
    | zero =>
      rw [pieceJets_zero_sq, sub_zero, hf₀]
      have h1 := frameNormSq_matrixJet_le hB0 hJp0 hB (u := []) (Nat.zero_le k)
      have h2 : (1 : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      have hnn : 0 ≤ d_ι ^ 2 * (2 ^ k : ℝ) ^ 2 * B ^ 2 * S := by positivity
      nlinarith
    | succ l' =>
      rw [pieceJets_succ_sq]
      have hcard : ((Finset.univ : Finset (Fin (l' + 1) → Fin 2)).card : ℝ) ≤ 2 ^ k := by
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hlk
      calc ∑ u : Fin (l' + 1) → Fin 2, frameNormSq (J₀ (List.ofFn u) z)
          = ∑ u : Fin (l' + 1) → Fin 2, frameNormSq (matrixJet M Jₚ (List.ofFn u) z) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [hJeq (List.ofFn u) (by simp [hlk])]
        _ ≤ ∑ _u : Fin (l' + 1) → Fin 2, d_ι ^ 2 * (2 ^ k : ℝ) ^ 2 * B ^ 2 * S :=
            Finset.sum_le_sum fun u _ => frameNormSq_matrixJet_le hB0 hJp0 hB (by simp [hlk])
        _ = ((Finset.univ : Finset (Fin (l' + 1) → Fin 2)).card : ℝ) *
              (d_ι ^ 2 * (2 ^ k : ℝ) ^ 2 * B ^ 2 * S) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 ^ k : ℝ) * (d_ι ^ 2 * (2 ^ k : ℝ) ^ 2 * B ^ 2 * S) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (2 ^ k : ℝ) ^ 3 * d_ι ^ 2 * B ^ 2 * S := by ring
  calc ∑ l ∈ Finset.range (k + 1), (pieceJets 0 f₀ J₀ z l) ^ 2
      ≤ ∑ _l ∈ Finset.range (k + 1), (2 ^ k : ℝ) ^ 3 * d_ι ^ 2 * B ^ 2 * S :=
        Finset.sum_le_sum hlevel
    _ = (k + 1 : ℝ) * (2 ^ k : ℝ) ^ 3 * d_ι ^ 2 * B ^ 2 * S := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

variable {I : Context} (g : G I)

/-- Algebraic identity expressing `g.coreForm 0 (back p h) i` via `coreBackMat g i`. -/
theorem coreForm_back_eq_mul (hg : g.Good) {w : W g} {p : g.D.P} (hp : p ∈ g.D.Ω)
    {h : (w.f p).H} (hret : w.Return p h) {rₚ : ℝ} (htgt : g.TargetSq p (w.form p h) rₚ)
    (i : Fin g.c.m) {z : PlaneCoord} (hz : z ∈ disk 2) (r : Fin 2 × G.UnitFrame (I := I)) :
    g.coreForm 0 (w.form 0 (w.back p h)) i z r =
      ∑ c : Fin 2 × G.UnitFrame (I := I), coreBackMat g i z r c * g.coreForm p (w.form p h) i z c := by
  set u := coreJ0 g i z r.1
  let Dp : PlaneCoord →L[ℝ] ℂ := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch p i) z
  let q_p := g.c.patch p i z
  let Ju : I.V →L[ℝ] I.V := I.J.ac.endo (g.u 0 (g.c.pos 0 i z))
  have hu_spec := coreJ0_spec g hg i hz r.1
  have hret_pt := hret.1 i z hz (planeDir r.1) u hu_spec
  obtain ⟨⟨L, hL⟩, _, hanti⟩ := htgt.1 q_p
  have hu_eq : g.u p (g.c.pos p i z) = g.u 0 (g.c.pos 0 i z) :=
    (hg.2.2.2.2.1.2.2 p hp).2.1 i z hz
  have hlin : w.form p h q_p ((Dp (planeDir r.1) - Complex.I * Dp u) / 2) =
      (1 / 2 : ℝ) • w.form p h q_p (Dp (planeDir r.1)) +
      (1 / 2 : ℝ) • Ju (w.form p h q_p (Dp u)) := by
    have hdiv : (Dp (planeDir r.1) - Complex.I * Dp u) / 2 =
        (1 / 2 : ℝ) • Dp (planeDir r.1) - (1 / 2 : ℝ) • (Complex.I * Dp u) := by
      simp [Complex.real_smul]; ring
    rw [hdiv, hL, map_sub, _root_.map_smul, _root_.map_smul, ← hL, hanti, hu_eq, smul_neg, sub_neg_eq_add]
    rfl
  have hu_decomp : u = u 0 • planeDir 0 + u 1 • planeDir 1 := by
    ext k; fin_cases k <;> simp [planeDir, EuclideanSpace.single_apply]
  have hdu : w.form p h q_p (Dp u) =
      u 0 • w.form p h q_p (Dp (planeDir 0)) + u 1 • w.form p h q_p (Dp (planeDir 1)) := by
    conv_lhs => rw [hu_decomp]
    rw [map_add, _root_.map_smul, _root_.map_smul, hL, map_add, _root_.map_smul, _root_.map_smul, ← hL]
  have hframe_J : ∀ v : I.V, g.frame i z (Ju v) r.2 =
      ∑ m : G.UnitFrame (I := I), coreFrameJ g i z m r.2 * g.frame i z v m := by
    intro v
    have hv : v = ∑ m : G.UnitFrame (I := I), g.frame i z v m • (g.frame i z).symm (Pi.single m 1) := by
      simp_rw [← _root_.map_smul]
      rw [← map_sum]
      conv_lhs => rw [← (g.frame i z).symm_apply_apply v]
      congr 1; ext m; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [_root_.map_smul, _root_.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
  change g.frame i z (w.form 0 (w.back p h) (g.c.patch 0 i z)
    (g.deriv 0 (g.c.patch 0 i) z (planeDir r.1))) r.2 = _
  rw [hret_pt]
  change g.frame i z (w.form p h q_p ((Dp (planeDir r.1) - Complex.I * Dp u) / 2)) r.2 = _
  rw [hlin, map_add, _root_.map_smul, _root_.map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, hdu, map_add, _root_.map_smul, _root_.map_smul,
    map_add, _root_.map_smul, _root_.map_smul,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hframe_J, hframe_J]
  rw [Fintype.sum_prod_type]
  simp only [coreBackMat, add_mul, Finset.sum_add_distrib, Fin.sum_univ_two]
  let cf := g.coreForm p (w.form p h) i z
  have hdiag_sum :
      (∑ x, (if r.1 = 0 ∧ r.2 = x then (1 / 2 : ℝ) else 0) * cf (0, x)) +
      (∑ x, (if r.1 = 1 ∧ r.2 = x then (1 / 2 : ℝ) else 0) * cf (1, x)) = (1 / 2 : ℝ) * cf r := by
    rcases r with ⟨r1, r2⟩; fin_cases r1 <;> simp [Finset.sum_ite_eq, Finset.mem_univ]
  change (1 / 2 : ℝ) * cf r + (1 / 2 : ℝ) * (u 0 * ∑ x, coreFrameJ g i z x r.2 * cf (0, x) +
      u 1 * ∑ x, coreFrameJ g i z x r.2 * cf (1, x)) =
    ((∑ x, (if r.1 = 0 ∧ r.2 = x then (1 / 2 : ℝ) else 0) * cf (0, x)) +
      (∑ x, (if r.1 = 1 ∧ r.2 = x then (1 / 2 : ℝ) else 0) * cf (1, x))) +
    ((∑ x, (1 / 2 : ℝ) * u 0 * coreFrameJ g i z x r.2 * cf (0, x)) +
      (∑ x, (1 / 2 : ℝ) * u 1 * coreFrameJ g i z x r.2 * cf (1, x)))
  rw [hdiag_sum, mul_add, ← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  simp only [mul_assoc]

/-- Uniform `CompactSq` bound on a core disk `i : Fin g.c.m`, independent of `p ∈ g.D.Ω`. -/
theorem core_back_bound (hg : g.Good) (w : W g) (i : Fin g.c.m) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ g.D.Ω, ∀ h : (w.f p).H, w.Return p h →
      ∀ r₀ rₚ r_tot : ℝ, g.TargetSq p (w.form p h) r_tot →
      CompactSq (g.D.k - 1) (g.coreForm 0 (w.form 0 (w.back p h)) i) r₀ →
      CompactSq (g.D.k - 1) (g.coreForm p (w.form p h) i) rₚ →
      r₀ ≤ C * rₚ := by
  let ι := Fin 2 × G.UnitFrame (I := I)
  set k := g.D.k - 1
  have hU : IsOpen (disk 2) := Metric.isOpen_ball
  have hK : IsCompact (Metric.closedBall (0 : PlaneCoord) 1) := isCompact_closedBall 0 1
  have hKU : Metric.closedBall (0 : PlaneCoord) 1 ⊆ disk 2 :=
    Metric.closedBall_subset_ball (by norm_num)
  have hM_sm : ∀ r c : ι, ContDiffOn ℝ ∞ (fun z => coreBackMat g i z r c) (disk 2) :=
    fun r c => contDiffOn_coreBackMat g hg i r c
  let words : Finset (List (Fin 2)) :=
    (Finset.range (k + 1)).biUnion fun l => Finset.univ.image (fun u : Fin l → Fin 2 => List.ofFn u)
  have hmem_words : ∀ u : List (Fin 2), u.length ≤ k → u ∈ words := by
    intro u hu
    simp only [words, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨u.length, Nat.lt_succ_of_le hu, fun m => u.get m, List.ofFn_get u⟩
  have hB_ex : ∃ B : ℝ, 1 ≤ B ∧ ∀ u : List (Fin 2), u.length ≤ k →
      ∀ z ∈ Metric.closedBall (0 : PlaneCoord) 1,
        ∀ r c : ι, |dirDerivWord u (fun y => coreBackMat g i y r c) z| ≤ B := by
    choose BM hBM0 hBM using fun (u : List (Fin 2)) (r c : ι) =>
      compact_bound_dirDerivWord hU hK hKU (hM_sm r c) u
    let B := 1 + ∑ u ∈ words, ∑ r : ι, ∑ c : ι, BM u r c
    refine ⟨B, ?_, fun u hu z hz r c => ?_⟩
    · have : 0 ≤ ∑ u ∈ words, ∑ r : ι, ∑ c : ι, BM u r c :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hBM0 _ _ _
      dsimp only [B]; linarith
    · have h1 : BM u r c ≤ ∑ u' ∈ words, ∑ r' : ι, ∑ c' : ι, BM u' r' c' :=
        le_trans (Finset.single_le_sum (fun c' _ => hBM0 u r c') (Finset.mem_univ c))
          (le_trans (Finset.single_le_sum (fun r' _ => Finset.sum_nonneg fun c' _ => hBM0 u r' c')
              (Finset.mem_univ r))
            (Finset.single_le_sum (fun u' _ => Finset.sum_nonneg fun r' _ =>
              Finset.sum_nonneg fun c' _ => hBM0 u' r' c') (hmem_words u hu)))
      dsimp only [B]; linarith [hBM u r c z hz]
  obtain ⟨B, hB1, hB⟩ := hB_ex
  set C : ℝ := 1 + (k + 1 : ℝ) * (2 ^ k : ℝ) ^ 3 * (Fintype.card ι : ℝ) ^ 2 * B ^ 2
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun p hp h hret r₀ rₚ r_tot htgt hc₀ hcₚ => ?_⟩
  rcases hc₀ with ⟨_, J₀, hJ₀, hfin₀, hr₀⟩
  rcases hcₚ with ⟨_, Jₚ, hJₚ, hfinₚ, hrₚ⟩
  have hsub12 : disk 1 ⊆ disk 2 := Metric.ball_subset_ball (by norm_num)
  have hsub1c : disk 1 ⊆ Metric.closedBall (0 : PlaneCoord) 1 := Metric.ball_subset_closedBall
  have hJ_mat := hasCovJet_matrix_smooth hU hM_sm hJₚ
  have hae2 : g.coreForm 0 (w.form 0 (w.back p h)) i =ᵐ[volume.restrict (disk 2)]
      (fun z r => ∑ c : ι, coreBackMat g i z r c * g.coreForm p (w.form p h) i z c) := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    ext r; exact coreForm_back_eq_mul g hg hp hret htgt i hz r
  have hJ_all : ∀ᵐ z ∂(volume.restrict (disk 1)),
      ∀ u ∈ words, J₀ u z = matrixJet (coreBackMat g i) Jₚ u z :=
    (ae_ball_iff (Finset.countable_toSet words)).mpr fun u hu => by
      have hlen : u.length ≤ k := by
        simp only [words, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
          Finset.mem_univ, true_and] at hu
        rcases hu with ⟨l, hl, _, rfl⟩
        simp only [List.length_ofFn]; omega
      exact ae_restrict_of_ae_restrict_of_subset hsub12
        (chartWeakCovWord_zero_ae_unique hU u hae2 (hJ₀ u hlen) (hJ_mat u hlen))
  have hJₚ0 : Jₚ [] =ᵐ[volume.restrict (disk 1)] g.coreForm p (w.form p h) i :=
    ae_restrict_of_ae_restrict_of_subset hsub12 (hJₚ [] (Nat.zero_le k)).symm
  have hpw : ∀ᵐ z ∂(volume.restrict (disk 1)),
      (∑ l ∈ Finset.range (k + 1), (pieceJets 0 (g.coreForm 0 (w.form 0 (w.back p h)) i) J₀ z l) ^ 2) *
        Real.exp (2 * 0 * 0) ≤
      C * ((∑ l ∈ Finset.range (k + 1), (pieceJets 0 (g.coreForm p (w.form p h) i) Jₚ z l) ^ 2) *
        Real.exp (2 * 0 * 0)) := by
    filter_upwards [ae_restrict_mem (Metric.isOpen_ball (x := (0 : PlaneCoord)) (ε := 1)).measurableSet,
      hJ_all, hJₚ0] with z hz1 hJz hJp0
    simp only [mul_zero, Real.exp_zero, mul_one]
    have hf₀ : g.coreForm 0 (w.form 0 (w.back p h)) i z = matrixJet (coreBackMat g i) Jₚ [] z := by
      ext r
      simp only [matrixJet, wordSplits, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, dirDerivWord, hJp0]
      exact coreForm_back_eq_mul g hg hp hret htgt i (hsub12 hz1) r
    have hle := sum_pieceJets_matrixJet_le (by linarith : (0 : ℝ) ≤ B) hf₀ hJp0
      (fun u hu => hJz u (hmem_words u hu)) (fun u hu => hB u hu z (hsub1c hz1))
    refine hle.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    dsimp only [C]; linarith
  rw [hr₀, hrₚ, zero_add, zero_add]
  unfold weightedIntegral
  have hle := integral_mono_ae hfin₀ (hfinₚ.const_mul C) hpw
  rwa [integral_mul_left] at hle

end CoreBound

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Back
