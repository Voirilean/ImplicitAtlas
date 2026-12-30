import ImplicitAtlas.Impl.Full.EQ.MFPLTriRel.Adm

/-!
Existence and uniqueness of the open cone cell containing a point of the open prism over a
boundary simplex: induction over the gauge decomposition from the centre of the prism.
-/

open Set
open scoped Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.EQ.MFPLCollar

noncomputable section
namespace ImplicitAtlas.Full.EQ.MFPLTriRel

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

variable {M : PLCellsData} {U₀ : Set (Par M.space)} {B : Set M.space} {T : Set (Par M.space)}

/-! ### Faces of the prism -/

lemma face_data {d : ℕ} (S : Finset (Fin (d + 1))) (hS : S.Nonempty) :
    ∃ (e : ℕ) (ε : Fin (e + 1) → Fin (d + 1)), StrictMono ε ∧ Finset.univ.image ε = S := by
  obtain ⟨e, he⟩ : ∃ e, S.card = e + 1 := ⟨S.card - 1, by have := hS.card_pos; omega⟩
  refine ⟨e, S.orderEmbOfFin he, (S.orderEmbOfFin he).strictMono, ?_⟩
  apply Finset.coe_injective
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.range_orderEmbOfFin]

lemma affine_sum {m k : ℕ} (L : Euc (m + 1) →ᵃ[ℝ] Euc k) (v : Euc (m + 1)) (hv : ∑ i, v i = 1) :
    L v = ∑ i, v i • L (vtx i) := by
  have hdec : ∀ x : Euc (m + 1), L x = L.linear x + L 0 := fun x => by
    simpa [vadd_eq_add] using L.map_vadd 0 x
  have hv' : v = ∑ i, v i • vtx i := by
    funext j
    simp [vtx, Finset.sum_apply, Pi.single_apply]
  have h1 : L.linear v = ∑ i, v i • L.linear (vtx i) := by
    conv_lhs => rw [hv']
    rw [map_sum]
    simp only [map_smul]
  have h2 : ∀ i, v i • L (vtx i) = v i • L.linear (vtx i) + v i • L 0 := fun i => by
    rw [hdec (vtx i), smul_add]
  rw [hdec, h1]
  simp only [h2, Finset.sum_add_distrib, ← Finset.sum_smul, hv, one_smul]

lemma mix_ins {n k : ℕ} (s : ℝ) (f : Fin (n + 1) → Euc k) (v : Euc (n + 1)) (hv : ∑ i, v i = 1) :
    mix (fun i => (ins s (f i) : Euc (k + 1))) v = ins s (∑ i, v i • f i) := by
  rw [mix_apply]
  funext x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp only [Finset.sum_apply, Pi.smul_apply, ins_zero_apply, smul_eq_mul, ← Finset.sum_mul, hv,
      one_mul]
  · simp [Finset.sum_apply, ins]

lemma push_vtx {m k : ℕ} (g : Fin (m + 1) → Fin (k + 1)) (b : Fin (m + 1)) :
    push g (vtx b) = vtx (g b) := by
  have := mix_vtx (fun i => vtx (g i)) b
  rw [mix_apply] at this
  exact this

def lift {m k : ℕ} (g : Fin (m + 1) → Fin (k + 1)) : Euc (m + 2) →ₗ[ℝ] Euc (k + 2) where
  toFun z := ins (z 0) (push g (Fin.tail z))
  map_add' x y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [ins]
    · simp [ins, push, Fin.tail, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [ins]
    · simp [ins, push, Fin.tail, Finset.mul_sum, mul_assoc]

lemma lift_apply {m k : ℕ} (g : Fin (m + 1) → Fin (k + 1)) (z : Euc (m + 2)) :
    lift g z = ins (z 0) (push g (Fin.tail z)) := rfl

lemma lift_ins {m k : ℕ} (g : Fin (m + 1) → Fin (k + 1)) (t : ℝ) (x : Euc (m + 1)) :
    lift g (ins t x) = ins t (push g x) := by
  rw [lift_apply, tail_ins]; rfl

lemma lift_injective {m k : ℕ} {g : Fin (m + 1) → Fin (k + 1)} (hg : Function.Injective g) :
    Function.Injective (lift g) := by
  intro z z' h
  rw [lift_apply, lift_apply] at h
  obtain ⟨h0, h1⟩ := ins_injective h
  have h2 : Fin.tail z = Fin.tail z' := by
    funext b
    have := congrFun h1 (g b)
    rwa [push_apply_inj hg, push_apply_inj hg] at this
  rw [← ins_head_tail z, ← ins_head_tail z', h0, h2]

lemma lift_cpt {m k : ℕ} {g : Fin (m + 1) → Fin (k + 1)} (hg : Function.Injective g)
    (S : Finset (Fin (m + 1))) : lift g (cpt S) = cpt (S.image g) := by
  funext x
  refine Fin.cases ?_ (fun a => ?_) x
  · rfl
  · show push g (Fin.tail (cpt S)) a = cpt (S.image g) a.succ
    rw [cpt_succ, Finset.card_image_of_injective _ hg]
    by_cases ha : ∃ b, g b = a
    · obtain ⟨b, rfl⟩ := ha
      rw [push_apply_inj hg]
      show cpt S b.succ = _
      rw [cpt_succ]
      simp only [Finset.mem_image, hg.eq_iff, exists_eq_right]
    · push_neg at ha
      rw [push_apply_notMem g _ a ha, if_neg]
      simp [ha]

lemma mix_lift {m k n : ℕ} (g : Fin (m + 1) → Fin (k + 1)) (V : Fin (n + 1) → Euc (m + 2))
    (v : Euc (n + 1)) : mix (fun i => lift g (V i)) v = lift g (mix V v) := by
  rw [mix_apply, mix_apply, map_sum]
  simp only [map_smul]

/-! ### Adding the centre -/

lemma adm_snoc {q : Par M.space} {n : ℕ} {V : Fin (n + 1) → Euc (q.1 + 2)}
    {κ : Fin (n + 1) → Option (Finset (Fin (q.1 + 1)))} (h : Adm M U₀ q V κ)
    (hne : ∀ i S, κ i = some S → S ≠ Finset.univ) :
    Adm M U₀ q (Fin.snoc V (centre q.1) : Fin (n + 2) → Euc (q.1 + 2))
      (Fin.snoc κ (some Finset.univ) : Fin (n + 2) → Option (Finset (Fin (q.1 + 1)))) := by
  refine ⟨fun i j => ?_, fun i => ?_, ?_, fun i j => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · intro hij; exact absurd hij (not_lt.mpr (Fin.le_last j))
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · intro _ S hS
        rw [Fin.snoc_castSucc] at hS
        exact ⟨Finset.univ, by rw [Fin.snoc_last], Finset.ssubset_univ_iff.mpr (hne i S hS)⟩
      · intro hij S hS
        rw [Fin.snoc_castSucc] at hS
        rw [Fin.snoc_castSucc]
        exact h.up i j (Fin.castSucc_lt_castSucc_iff.mp hij) S hS
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · intro S hS
      rw [Fin.snoc_last] at hS
      cases hS
      exact ⟨Finset.univ_nonempty, by rw [Fin.snoc_last]⟩
    · intro S hS
      rw [Fin.snoc_castSucc] at hS
      rw [Fin.snoc_castSucc]
      exact h.cone i S hS
  · have mono : ∀ {c : ℕ} (g : Fin (n + 1) → Fin (c + 1)),
        (∀ i j, i < j → κ i = none → κ j = none → g i < g j) →
        ∀ i j : Fin (n + 2), i < j →
          (Fin.snoc κ (some Finset.univ) : Fin (n + 2) → Option (Finset (Fin (q.1 + 1)))) i = none →
          (Fin.snoc κ (some Finset.univ) : Fin (n + 2) → Option (Finset (Fin (q.1 + 1)))) j = none →
          (Fin.snoc g 0 : Fin (n + 2) → Fin (c + 1)) i <
            (Fin.snoc g 0 : Fin (n + 2) → Fin (c + 1)) j := by
      intro c g hg i j
      refine Fin.lastCases ?_ (fun i => ?_) i
      · intro hij; exact absurd hij (not_lt.mpr (Fin.le_last j))
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · intro _ _ hj; rw [Fin.snoc_last] at hj; cases hj
        · intro hij hi hj
          rw [Fin.snoc_castSucc] at hi hj
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hg i j (Fin.castSucc_lt_castSucc_iff.mp hij) hi hj
    have verts : ∀ {c : ℕ} (g : Fin (n + 1) → Fin (c + 1)) (F : Fin (c + 1) → Euc (q.1 + 2)),
        (∀ i, κ i = none → V i = F (g i)) →
        ∀ i : Fin (n + 2),
          (Fin.snoc κ (some Finset.univ) : Fin (n + 2) → Option (Finset (Fin (q.1 + 1)))) i = none →
          (Fin.snoc V (centre q.1) : Fin (n + 2) → Euc (q.1 + 2)) i =
            F ((Fin.snoc g 0 : Fin (n + 2) → Fin (c + 1)) i) := by
      intro c g F hV i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · intro hi; rw [Fin.snoc_last] at hi; cases hi
      · intro hi
        rw [Fin.snoc_castSucc] at hi
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hV i hi
    rcases h.base with ⟨σ, hσ, L, g, hg, hV, hL⟩ | ⟨g, hg, hV⟩
    · refine Or.inl ⟨σ, hσ, L, (Fin.snoc g 0 : Fin (n + 2) → Fin (σ.1 + 1)), mono g hg,
        verts g (fun a => ins 0 (L (vtx a))) hV, fun v hv => hL v fun a ha => ?_⟩
      obtain ⟨i, hi, hgi⟩ := hv a ha
      revert hi hgi
      refine Fin.lastCases ?_ (fun i => ?_) i
      · intro hi; rw [Fin.snoc_last] at hi; cases hi
      · intro hi hgi
        rw [Fin.snoc_castSucc] at hi hgi
        exact ⟨i, hi, hgi⟩
    · exact Or.inr ⟨(Fin.snoc g 0 : Fin (n + 2) → Fin (q.1 + 1)), mono g hg,
        verts g (fun a => ins 1 (vtx a)) hV⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · intro S hi; rw [Fin.snoc_last] at hi; cases hi
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · intro S _ hj a ha
        rw [Fin.snoc_last] at hj; cases hj
        exact absurd (Finset.mem_univ a) ha
      · intro S hi hj a ha
        rw [Fin.snoc_castSucc] at hi hj
        rw [Fin.snoc_castSucc]
        exact h.supp i j S hi hj a ha

/-! ### Pushing a tuple from a face -/

lemma adm_push {q : Par M.space} {e n : ℕ} {ε : Fin (e + 1) → Fin (q.1 + 1)} (hε : StrictMono ε)
    {V : Fin (n + 1) → Euc (e + 2)} {κ : Fin (n + 1) → Option (Finset (Fin (e + 1)))}
    (h : Adm M U₀ ⟨e, fun v => q.2 (pushS ε v)⟩ V κ) :
    Adm M U₀ q (fun i => lift ε (V i)) (fun i => (κ i).map (fun S => S.image ε)) := by
  have hnone : ∀ i, (κ i).map (fun S => S.image ε) = none → κ i = none := fun i hi => by
    simpa using hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij S hS
    obtain ⟨S1, hS1, rfl⟩ := Option.map_eq_some'.mp hS
    obtain ⟨S2, hS2, hss⟩ := h.up i j hij S1 hS1
    refine ⟨S2.image ε, by simp [hS2], ?_⟩
    exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.image_subset_image hss.subset,
      fun he => hss.ne (Finset.image_injective hε.injective he)⟩
  · intro i S hS
    obtain ⟨S1, hS1, rfl⟩ := Option.map_eq_some'.mp hS
    obtain ⟨hne, hV⟩ := h.cone i S1 hS1
    refine ⟨hne.image _, ?_⟩
    show lift ε (V i) = cpt (S1.image ε)
    rw [hV]
    exact lift_cpt hε.injective S1
  · rcases h.base with ⟨σ, hσ, L, g, hg, hV, hL⟩ | ⟨g, hg, hV⟩
    · refine Or.inl ⟨σ, hσ, (mix (fun b => vtx (ε b))).toAffineMap.comp L, g, ?_, ?_, ?_⟩
      · intro i j hij hi hj
        exact hg i j hij (hnone i hi) (hnone j hj)
      · intro i hi
        show lift ε (V i) = ins 0 (mix (fun b => vtx (ε b)) (L (vtx (g i))))
        rw [hV i (hnone i hi), lift_ins, mix_apply]
        rfl
      · intro v hv
        obtain ⟨w, hw, ew⟩ := hL v (fun a ha => by
          obtain ⟨i, hi, he⟩ := hv a ha
          exact ⟨i, hnone i hi, he⟩)
        refine ⟨pushS ε w, hw, ?_⟩
        show push ε w.val = mix (fun b => vtx (ε b)) (L v.val)
        rw [ew, mix_apply]
        rfl
    · refine Or.inr ⟨fun i => ε (g i), fun i j hij hi hj =>
        hε (hg i j hij (hnone i hi) (hnone j hj)), fun i hi => ?_⟩
      show lift ε (V i) = ins 1 (vtx (ε (g i)))
      rw [hV i (hnone i hi), lift_ins, push_vtx]
  · intro i j S hi hj a ha
    obtain ⟨S1, hS1, rfl⟩ := Option.map_eq_some'.mp hj
    show push ε (Fin.tail (V i)) a = 0
    by_cases hab : ∃ b, ε b = a
    · obtain ⟨b, rfl⟩ := hab
      rw [push_apply_inj hε.injective]
      exact h.supp i j S1 (hnone i hi) hS1 b (fun hb => ha (Finset.mem_image_of_mem _ hb))
    · push_neg at hab
      exact push_apply_notMem ε _ a hab

/-! ### Existence -/

lemma cone_exists (hS : Setup M B U₀ T) : ∀ (d : ℕ) (q2 : Δ d → M.space),
    (⟨d, q2⟩ : Par M.space) ∈ T → ∀ lam : Δ d, (∀ j, 0 < lam.val j) → ∀ t : ℝ, 0 < t → t < 1 →
    ∃ (n : ℕ) (V : Fin (n + 1) → Euc (d + 2)) (κ : Fin (n + 1) → Option (Finset (Fin (d + 1)))),
      Adm M U₀ ⟨d, q2⟩ V κ ∧ κ (Fin.last n) ≠ none ∧
      ∃ v : Δ n, (∀ j, 0 < v.val j) ∧ mix V v.val = ins t lam.val := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro q2 hq lam hlam t ht0 ht1
    have hd : (0 : ℝ) < d + 1 := by positivity
    obtain ⟨Z, hZ⟩ : ∃ Z : Euc (d + 2), Z = ins t lam.val := ⟨_, rfl⟩
    have Z0 : Z 0 = t := by rw [hZ]; rfl
    have Za : ∀ a : Fin (d + 1), Z a.succ = lam.val a := fun a => by rw [hZ]; rfl
    obtain ⟨μ, hμ⟩ : ∃ μ, μ = gauge Z := ⟨_, rfl⟩
    have hμ0 : 0 ≤ μ := by rw [hμ]; exact le_trans (abs_nonneg _) (le_gauge_t Z)
    have hμ1 : μ < 1 := by
      rw [hμ]
      unfold gauge
      refine max_lt ?_ ?_
      · rw [abs_lt, Z0]; constructor <;> linarith
      · rw [Finset.sup'_lt_iff]
        intro a _
        rw [Za]
        have := mul_pos hd (hlam a)
        linarith
    rcases hμ0.eq_or_lt with h0 | hμpos
    · have h1 : |2 * Z 0 - 1| ≤ 0 := by rw [h0, hμ]; exact le_gauge_t Z
      have h2 : ∀ a : Fin (d + 1), 1 - ((d : ℝ) + 1) * Z a.succ ≤ 0 := fun a => by
        rw [h0, hμ]; exact le_gauge_a Z a
      have h3 : Z 0 = 1 / 2 := by
        have := abs_nonpos_iff.mp h1
        linarith
      have h4 : ∀ a, lam.val a = ((d : ℝ) + 1)⁻¹ := by
        have hle : ∀ a, ((d : ℝ) + 1)⁻¹ ≤ lam.val a := by
          intro a
          have h5 := h2 a
          rw [Za] at h5
          have h6 : 1 ≤ ((d : ℝ) + 1) * lam.val a := by linarith
          calc ((d : ℝ) + 1)⁻¹ = ((d : ℝ) + 1)⁻¹ * 1 := (mul_one _).symm
            _ ≤ ((d : ℝ) + 1)⁻¹ * (((d : ℝ) + 1) * lam.val a) :=
              mul_le_mul_of_nonneg_left h6 (inv_nonneg.mpr hd.le)
            _ = lam.val a := by rw [← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
        have hsum : ∑ _a : Fin (d + 1), ((d : ℝ) + 1)⁻¹ = ∑ a, lam.val a := by
          rw [lam.property.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          rw [mul_inv_cancel₀ hd.ne']
        intro a
        exact ((Finset.sum_eq_sum_iff_of_le (fun a _ => hle a)).mp hsum a (Finset.mem_univ _)).symm
      have hZc : Z = centre d := by
        funext x
        refine Fin.cases ?_ (fun a => ?_) x
        · rw [h3]; exact (cpt_zero _).symm
        · rw [centre_succ, Za]; exact h4 a
      have sub1 : ∀ i j : Fin 1, ¬ i < j := fun i j hij => by
        rw [Subsingleton.elim i j] at hij; exact lt_irrefl _ hij
      refine ⟨0, fun _ => centre d, fun _ => some Finset.univ, ⟨?_, ?_, ?_, ?_⟩, by simp,
        vtxS 0, ?_, ?_⟩
      · intro i j hij; exact absurd hij (sub1 i j)
      · intro i S hS'
        cases hS'
        exact ⟨Finset.univ_nonempty, rfl⟩
      · refine Or.inr ⟨fun _ => 0, fun i j hij => absurd hij (sub1 i j), fun i hi => ?_⟩
        cases hi
      · intro i j S hi
        cases hi
      · intro j
        have : j = 0 := Subsingleton.elim (α := Fin 1) _ _
        subst this
        show (0 : ℝ) < vtx (0 : Fin 1) 0
        simp [vtx]
      · show mix (fun _ : Fin 1 => centre d) (vtx 0) = ins t lam.val
        rw [mix_vtx, ← hZ, hZc]
    · obtain ⟨Zm, hZm⟩ : ∃ Zm : Euc (d + 2), Zm = centre d + μ⁻¹ • (Z - centre d) := ⟨_, rfl⟩
      have hZ' : Z = (1 - (1 - μ)) • Zm + (1 - μ) • centre d := by
        rw [hZm, sub_sub_cancel]
        funext x
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        field_simp
        ring
      have hZm0 : Zm 0 = 1 / 2 + μ⁻¹ * (t - 1 / 2) := by
        rw [hZm]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Z0]
        rw [show centre d 0 = 1 / 2 from cpt_zero _]
      have hZma : ∀ a : Fin (d + 1),
          Zm a.succ = ((d : ℝ) + 1)⁻¹ + μ⁻¹ * (lam.val a - ((d : ℝ) + 1)⁻¹) := by
        intro a
        rw [hZm]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, centre_succ, Za]
      have htm : 0 ≤ Zm 0 ∧ Zm 0 ≤ 1 := by
        have h1 : |2 * t - 1| ≤ μ := by rw [hμ, ← Z0]; exact le_gauge_t Z
        rw [abs_le] at h1
        have e : μ⁻¹ * (t - 1 / 2) = (2 * t - 1) / (2 * μ) := by
          field_simp
          ring
        rw [hZm0, e]
        have h2 : -(1 / 2) ≤ (2 * t - 1) / (2 * μ) := by
          rw [le_div_iff₀ (by positivity)]; linarith [h1.1]
        have h3 : (2 * t - 1) / (2 * μ) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]; linarith [h1.2]
        constructor <;> linarith
      have hlm0 : ∀ a : Fin (d + 1), 0 ≤ Zm a.succ := by
        intro a
        have h1 : 1 - ((d : ℝ) + 1) * lam.val a ≤ μ := by rw [hμ, ← Za a]; exact le_gauge_a Z a
        have e : Zm a.succ = (μ - (1 - ((d : ℝ) + 1) * lam.val a)) / (((d : ℝ) + 1) * μ) := by
          rw [hZma]
          field_simp
          ring
        rw [e]
        exact div_nonneg (by linarith) (by positivity)
      have hlm1 : ∑ a : Fin (d + 1), Zm a.succ = 1 := by
        simp only [hZma, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
          lam.property.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [mul_inv_cancel₀ hd.ne']
        ring
      obtain ⟨lm, hlm⟩ : ∃ lm : Δ d, lm.val = Fin.tail Zm := ⟨⟨Fin.tail Zm, ⟨hlm0, hlm1⟩⟩, rfl⟩
      have hZmins : (ins (Zm 0) lm.val : Euc (d + 2)) = Zm := by rw [hlm]; exact ins_head_tail Zm
      have hgm : gauge Zm = 1 := by
        have h1 := gauge_mix Z Zm (1 - μ) (by linarith) hZ'
        rw [← hμ, sub_sub_cancel] at h1
        exact mul_left_cancel₀ hμpos.ne' (by rw [mul_one]; exact h1.symm)
      have key : ∃ (n : ℕ) (V : Fin (n + 1) → Euc (d + 2))
          (κ : Fin (n + 1) → Option (Finset (Fin (d + 1)))),
          Adm M U₀ ⟨d, q2⟩ V κ ∧ (∀ i S, κ i = some S → S ≠ Finset.univ) ∧
          ∃ v : Δ n, (∀ j, 0 < v.val j) ∧ mix V v.val = Zm := by
        by_cases h0 : Zm 0 = 0
        · obtain ⟨σ, ⟨hσ, w, hw, ew⟩, _⟩ := hS.uniqU (q2 lm)
          obtain ⟨L, hL⟩ := hS.rel ⟨d, q2⟩ hq σ hσ ⟨w, hw, lm, ew.symm⟩
          refine ⟨σ.1, fun i => ins 0 (L (vtx i)), fun _ => none,
            ⟨?_, ?_, Or.inl ⟨σ, hσ, L, id, fun i j h _ _ => h, fun i _ => rfl, fun v _ => hL v⟩,
              ?_⟩, ?_, w, hw, ?_⟩
          · intro i j _ S hS'; cases hS'
          · intro i S hS'; cases hS'
          · intro i j S _ hS'; cases hS'
          · intro i S hS'; cases hS'
          · have h1 : ∑ i, w.val i = 1 := w.property.2
            rw [mix_ins 0 (fun i => L (vtx i)) w.val h1, ← affine_sum L w.val h1]
            obtain ⟨w', hw', ew'⟩ := hL w
            have : w' = lm := (hS.niceT ⟨d, q2⟩ hq).inj (show q2 w' = q2 lm from hw'.trans ew)
            have e2 : L w.val = lm.val := by rw [← this]; exact ew'.symm
            rw [e2, ← h0]
            exact hZmins
        obtain ⟨S, hSdef⟩ : ∃ S : Finset (Fin (d + 1)),
            S = Finset.univ.filter (fun a => lm.val a ≠ 0) := ⟨_, rfl⟩
        have hSne : S.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h
          have : ∑ a, lm.val a = 0 := Finset.sum_eq_zero fun a _ => by
            by_contra ha
            have : a ∈ S := by rw [hSdef]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
            rw [h] at this
            exact Finset.not_mem_empty _ this
          rw [lm.property.2] at this
          exact one_ne_zero this
        obtain ⟨e, ε, hε, himg⟩ := face_data S hSne
        have h0' : ∀ a, (∀ b, ε b ≠ a) → lm.val a = 0 := by
          intro a ha
          by_contra hne
          have : a ∈ Finset.univ.image ε := by
            rw [himg, hSdef]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          obtain ⟨b, _, hb⟩ := Finset.mem_image.mp this
          exact ha b hb
        obtain ⟨l1, hl1v⟩ : ∃ l1 : Δ e, l1.val = lm.val ∘ ε :=
          ⟨⟨lm.val ∘ ε, restrict_mem hε.injective lm.val lm.property h0'⟩, rfl⟩
        have hl1 : ∀ b, 0 < l1.val b := fun b => by
          have hmem : ε b ∈ S := by
            rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          rw [hSdef] at hmem
          rw [hl1v]
          exact lt_of_le_of_ne (lm.property.1 _) (Finset.mem_filter.mp hmem).2.symm
        have hpush : push ε l1.val = lm.val := by
          rw [hl1v]; exact push_restrict hε.injective lm.val h0'
        by_cases h1 : Zm 0 = 1
        · refine ⟨e, fun b => ins 1 (vtx (ε b)), fun _ => none,
            ⟨?_, ?_, Or.inr ⟨ε, fun i j h _ _ => hε h, fun i _ => rfl⟩, ?_⟩, ?_, l1, hl1, ?_⟩
          · intro i j _ S' hS'; cases hS'
          · intro i S' hS'; cases hS'
          · intro i j S' _ hS'; cases hS'
          · intro i S' hS'; cases hS'
          · rw [mix_ins 1 (fun b => vtx (ε b)) l1.val l1.property.2]
            have : (∑ i, l1.val i • vtx (ε i)) = lm.val := hpush
            rw [this, ← h1]
            exact hZmins
        · have htm0 : 0 < Zm 0 := lt_of_le_of_ne htm.1 (Ne.symm h0)
          have htm1 : Zm 0 < 1 := lt_of_le_of_ne htm.2 h1
          have hz : ∃ a, lm.val a = 0 := by
            by_contra hcon
            push_neg at hcon
            have : gauge Zm < 1 := by
              unfold gauge
              refine max_lt ?_ ?_
              · rw [abs_lt]; constructor <;> linarith
              · rw [Finset.sup'_lt_iff]
                intro a _
                have hpos : 0 < lm.val a := lt_of_le_of_ne (lm.property.1 a) (hcon a).symm
                have : Zm a.succ = lm.val a := by rw [hlm]; rfl
                rw [this]
                have := mul_pos hd hpos
                linarith
            rw [hgm] at this
            exact lt_irrefl _ this
          have hed : e < d := by
            obtain ⟨a, ha⟩ := hz
            have haS : a ∉ S := by
              rw [hSdef]; exact fun h => (Finset.mem_filter.mp h).2 ha
            have : S.card < (Finset.univ : Finset (Fin (d + 1))).card :=
              Finset.card_lt_card ⟨Finset.subset_univ _, fun h => haS (h (Finset.mem_univ a))⟩
            rw [← himg, card_face ε hε, Finset.card_univ, Fintype.card_fin] at this
            omega
          have hface : (⟨e, fun v => q2 (pushS ε v)⟩ : Par M.space) ∈ T :=
            face_mem hS.closedT ⟨d, q2⟩ hq ε hε
          obtain ⟨n1, V1, κ1, hA1, _, v1, hv1, hm1⟩ :=
            ih e hed (fun v => q2 (pushS ε v)) hface l1 hl1 (Zm 0) htm0 htm1
          refine ⟨n1, fun i => lift ε (V1 i), fun i => (κ1 i).map (fun S => S.image ε),
            adm_push (q := ⟨d, q2⟩) hε hA1, ?_, v1, hv1, ?_⟩
          · intro i S' hS' h
            obtain ⟨S1, _, rfl⟩ := Option.map_eq_some'.mp hS'
            obtain ⟨a, ha⟩ := hz
            have : a ∈ S1.image ε := by rw [h]; exact Finset.mem_univ a
            obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp this
            have h5 := hl1 b
            rw [hl1v] at h5
            exact h5.ne' ha
          · rw [mix_lift, hm1, lift_ins, hpush]
            exact hZmins
      obtain ⟨n, V, κ, hA, hne, v, hv, hmix⟩ := key
      have hA' := adm_snoc (q := ⟨d, q2⟩) hA hne
      have hmem : (Fin.snoc (fun i => μ * v.val i) (1 - μ) : Fin (n + 2) → ℝ) ∈
          stdSimplex ℝ (Fin (n + 2)) := by
        constructor
        · intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [Fin.snoc_last]; linarith
          · rw [Fin.snoc_castSucc]; exact mul_nonneg hμpos.le (v.property.1 j)
        · have h1 : ∑ i, v.val i = 1 := v.property.2
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, ← Finset.mul_sum, h1]
          ring
      refine ⟨n + 1, _, _, hA', by rw [Fin.snoc_last]; simp, ⟨_, hmem⟩, fun j => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · show (0 : ℝ) < (Fin.snoc (fun i => μ * v.val i) (1 - μ) : Fin (n + 2) → ℝ)
            (Fin.last (n + 1))
          rw [Fin.snoc_last]; linarith
        · show (0 : ℝ) < (Fin.snoc (fun i => μ * v.val i) (1 - μ) : Fin (n + 2) → ℝ) j.castSucc
          rw [Fin.snoc_castSucc]; exact mul_pos hμpos (hv j)
      · rw [← hZ, hZ', sub_sub_cancel, ← hmix]
        show mix (Fin.snoc V (centre d) : Fin (n + 2) → Euc (d + 2))
          (Fin.snoc (fun i => μ * v.val i) (1 - μ) : Fin (n + 2) → ℝ) = _
        rw [mix_apply, mix_apply, Fin.sum_univ_castSucc, Finset.smul_sum]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, smul_smul]

/-! ### Normalisation to the face carrying the top cone point -/

lemma φ_face (q : Par M.space) {e : ℕ} (ε : Fin (e + 1) → Fin (q.1 + 1)) (z : Euc (e + 2))
    (hz : Fin.tail z ∈ stdSimplex ℝ (Fin (e + 1))) :
    φ M q (lift ε z) = φ M ⟨e, fun x => q.2 (pushS ε x)⟩ z := by
  have h1 : Fin.tail (lift ε z) = (pushS ε ⟨Fin.tail z, hz⟩).val := by
    rw [lift_apply, tail_ins]; rfl
  rw [φ_of_mem M q _ (by rw [h1]; exact (pushS ε ⟨Fin.tail z, hz⟩).property),
    φ_of_mem M ⟨e, fun x => q.2 (pushS ε x)⟩ z hz]
  exact congrArg (fun y => (ins (z 0) (M.emb (q.2 y)) : Euc (M.amb + 1))) (Subtype.ext h1)

lemma cone_normalize (hS : Setup M B U₀ T) {q : Par M.space} (hq : q ∈ T) {n : ℕ}
    {V : Fin (n + 1) → Euc (q.1 + 2)} {κ : Fin (n + 1) → Option (Finset (Fin (q.1 + 1)))}
    (h : Adm M U₀ q V κ) (hc : κ (Fin.last n) ≠ none) (v : Δ n) (hv : ∀ j, 0 < v.val j) :
    ∃ (r : Par M.space) (V1 : Fin (n + 1) → Euc (r.1 + 2))
      (κ1 : Fin (n + 1) → Option (Finset (Fin (r.1 + 1)))) (l1 : Δ r.1),
      r ∈ T ∧ Adm M U₀ r V1 κ1 ∧ κ1 (Fin.last n) = some Finset.univ ∧ (∀ b, 0 < l1.val b) ∧
      r.2 l1 = q.2 (clamp q.1 (Fin.tail (mix V v.val))) ∧
      mix V1 v.val = ins (mix V v.val 0) l1.val ∧ cm M r V1 = cm M q V := by
  obtain ⟨S, hSl⟩ := Option.ne_none_iff_exists'.mp hc
  obtain ⟨e, ε, hε, himg⟩ := face_data S (h.cone _ _ hSl).1
  have hmemS : ∀ b, ε b ∈ S := fun b => by
    rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hpre : ∀ a ∈ S, ∃ b, ε b = a := fun a ha => by
    rw [← himg] at ha
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp ha
    exact ⟨b, hb⟩
  have hsub : ∀ i S', κ i = some S' → S' ⊆ S := by
    intro i S' hi
    rcases lt_or_eq_of_le (Fin.le_last i) with hl | he
    · obtain ⟨S2, hS2, hss⟩ := h.up _ _ hl S' hi
      rw [hSl] at hS2; cases hS2
      exact hss.subset
    · rw [he, hSl] at hi; cases hi; exact subset_rfl
  have hsupp : ∀ i a, a ∉ S → V i a.succ = 0 := by
    intro i a ha
    cases hi : κ i with
    | none => exact h.supp _ _ S hi hSl a ha
    | some Si =>
      rw [(h.cone _ _ hi).2, cpt_succ, if_neg fun hm => ha (hsub i Si hi hm)]
  obtain ⟨V1, hV1⟩ : ∃ V1 : Fin (n + 1) → Euc (e + 2),
      ∀ i, V1 i = ins (V i 0) (Fin.tail (V i) ∘ ε) := ⟨_, fun _ => rfl⟩
  have hlift : ∀ i, lift ε (V1 i) = V i := by
    intro i
    rw [hV1, lift_ins, push_restrict hε.injective (Fin.tail (V i)) (fun a ha => ?_),
      ins_head_tail]
    refine hsupp i a fun hm => ?_
    obtain ⟨b, hb⟩ := hpre a hm
    exact ha b hb
  have hmixlift : ∀ x : Euc (n + 1), mix V x = lift ε (mix V1 x) := by
    intro x
    rw [← mix_lift]
    simp only [hlift]
  have hmem := mix_mem h v
  have h0l : ∀ a, (∀ b, ε b ≠ a) → Fin.tail (mix V v.val) a = 0 := by
    intro a ha
    show mix V v.val a.succ = 0
    rw [mix_coord]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hsupp i a fun hm => ?_, mul_zero]
    obtain ⟨b, hb⟩ := hpre a hm
    exact ha b hb
  obtain ⟨l1, hl1v⟩ : ∃ l1 : Δ e, l1.val = Fin.tail (mix V v.val) ∘ ε :=
    ⟨⟨_, restrict_mem hε.injective _ hmem.1 h0l⟩, rfl⟩
  obtain ⟨κ1, hκ1⟩ : ∃ κ1 : Fin (n + 1) → Option (Finset (Fin (e + 1))),
      ∀ i, κ1 i = (κ i).map (fun S' => Finset.univ.filter (fun b => ε b ∈ S')) :=
    ⟨_, fun _ => rfl⟩
  have hnone : ∀ i, κ1 i = none → κ i = none := fun i hi => by
    rw [hκ1] at hi
    simpa using hi
  have hsome : ∀ i S1, κ1 i = some S1 → ∃ S', κ i = some S' ∧
      Finset.univ.filter (fun b => ε b ∈ S') = S1 := fun i S1 hi => by
    rw [hκ1] at hi
    exact Option.map_eq_some'.mp hi
  have himgpre : ∀ i S', κ i = some S' →
      (Finset.univ.filter (fun b => ε b ∈ S')).image ε = S' := by
    intro i S' hi
    ext a
    constructor
    · intro ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      exact (Finset.mem_filter.mp hb).2
    · intro ha
      obtain ⟨b, rfl⟩ := hpre a (hsub i S' hi ha)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
  have hA1 : Adm M U₀ ⟨e, fun x => q.2 (pushS ε x)⟩ V1 κ1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij S1 hS1
      obtain ⟨Si, hSi, rfl⟩ := hsome i S1 hS1
      obtain ⟨Sj, hSj, hss⟩ := h.up i j hij Si hSi
      refine ⟨Finset.univ.filter (fun b => ε b ∈ Sj), by rw [hκ1, hSj]; rfl, ?_⟩
      obtain ⟨a, ha, ha'⟩ := Finset.exists_of_ssubset hss
      obtain ⟨b, rfl⟩ := hpre a (hsub j Sj hSj ha)
      refine (Finset.ssubset_iff_of_subset fun b hb => ?_).mpr ⟨b, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hss.subset (Finset.mem_filter.mp hb).2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      · exact fun h => ha' (Finset.mem_filter.mp h).2
    · intro i S1 hS1
      obtain ⟨Si, hSi, rfl⟩ := hsome i S1 hS1
      obtain ⟨hne, hVi⟩ := h.cone i Si hSi
      refine ⟨?_, ?_⟩
      · obtain ⟨a, ha⟩ := hne
        obtain ⟨b, rfl⟩ := hpre a (hsub i Si hSi ha)
        exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
      · show V1 i = cpt (Finset.univ.filter (fun b => ε b ∈ Si))
        apply lift_injective hε.injective
        rw [hlift, lift_cpt hε.injective, himgpre i Si hSi, hVi]
    · rcases h.base with ⟨σ, hσ, L, g, hg, hV, hL⟩ | ⟨g, hg, hV⟩
      · refine Or.inl ⟨σ, hσ, (LinearMap.funLeft ℝ ℝ ε).toAffineMap.comp L, g, ?_, ?_, ?_⟩
        · intro i j hij hi hj
          exact hg i j hij (hnone i hi) (hnone j hj)
        · intro i hi
          show V1 i = ins 0 (L (vtx (g i)) ∘ ε)
          rw [hV1, hV i (hnone i hi), tail_ins]
          rfl
        · intro x hx
          have hx' : ∀ a, x.val a ≠ 0 → ∃ i, κ i = none ∧ g i = a := fun a ha => by
            obtain ⟨i, hi, he⟩ := hx a ha
            exact ⟨i, hnone i hi, he⟩
          obtain ⟨w', hw', ew'⟩ := hL x hx'
          have hws : ∀ a, (∀ b, ε b ≠ a) → w'.val a = 0 := by
            intro a ha
            have haS : a ∉ S := fun hm => by
              obtain ⟨b, hb⟩ := hpre a hm
              exact ha b hb
            rw [ew', affine_sum L x.val x.property.2, Finset.sum_apply]
            refine Finset.sum_eq_zero fun j _ => ?_
            by_cases hj : x.val j = 0
            · rw [hj, zero_smul]; rfl
            · obtain ⟨i, hi, rfl⟩ := hx' j hj
              have h5 := hsupp i a haS
              rw [hV i hi] at h5
              rw [Pi.smul_apply, show L (vtx (g i)) a = 0 from h5, smul_zero]
          obtain ⟨w1, hw1⟩ : ∃ w1 : Δ e, w1.val = w'.val ∘ ε :=
            ⟨⟨_, restrict_mem hε.injective _ w'.property hws⟩, rfl⟩
          refine ⟨w1, ?_, ?_⟩
          · have : pushS ε w1 = w' := Subtype.ext (by
              show push ε w1.val = w'.val
              rw [hw1]
              exact push_restrict hε.injective _ hws)
            show q.2 (pushS ε w1) = σ.2 x
            rw [this, hw']
          · show w1.val = (L x.val) ∘ ε
            rw [hw1, ew']
      · have hg1 : ∀ i, ∃ b, κ i = none → ε b = g i := by
          intro i
          by_cases hi : κ i = none
          · have hgS : g i ∈ S := by
              by_contra hn
              have h5 := hsupp i (g i) hn
              rw [hV i hi] at h5
              have h6 : vtx (g i) (g i) = 0 := h5
              simp [vtx] at h6
            obtain ⟨b, hb⟩ := hpre _ hgS
            exact ⟨b, fun _ => hb⟩
          · exact ⟨0, fun h => absurd h hi⟩
        choose g1 hg1 using hg1
        refine Or.inr ⟨g1, fun i j hij hi hj => ?_, fun i hi => ?_⟩
        · have := hg i j hij (hnone i hi) (hnone j hj)
          rw [← hg1 i (hnone i hi), ← hg1 j (hnone j hj)] at this
          exact hε.lt_iff_lt.mp this
        · show V1 i = ins 1 (vtx (g1 i))
          rw [hV1, hV i (hnone i hi), tail_ins]
          have : vtx (g i) ∘ ε = vtx (g1 i) := by
            funext b
            show vtx (g i) (ε b) = vtx (g1 i) b
            rw [← hg1 i (hnone i hi)]
            simp only [vtx, Pi.single_apply, hε.injective.eq_iff]
          rw [this]
          rfl
    · intro i j S1 hi hj b hb
      obtain ⟨Sj, hSj, rfl⟩ := hsome j S1 hj
      rw [hV1]
      show V i (ε b).succ = 0
      exact h.supp i j Sj (hnone i hi) hSj (ε b)
        (fun hm => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩))
  have hmix1 : mix V1 v.val = ins (mix V v.val 0) l1.val := by
    funext x
    refine Fin.cases ?_ (fun b => ?_) x
    · show mix V1 v.val 0 = mix V v.val 0
      rw [mix_coord, mix_coord]
      exact Finset.sum_congr rfl fun i _ => by rw [hV1]; rfl
    · show mix V1 v.val b.succ = l1.val b
      rw [hl1v]
      show mix V1 v.val b.succ = mix V v.val (ε b).succ
      rw [mix_coord, mix_coord]
      exact Finset.sum_congr rfl fun i _ => by rw [hV1]; rfl
  refine ⟨⟨e, fun x => q.2 (pushS ε x)⟩, V1, κ1, l1, face_mem hS.closedT q hq ε hε, hA1, ?_, ?_,
    ?_, hmix1, ?_⟩
  · rw [hκ1, hSl]
    show some (Finset.univ.filter (fun b => ε b ∈ S)) = some Finset.univ
    rw [Finset.filter_true_of_mem fun b _ => hmemS b]
  · intro b
    rw [hl1v]
    show 0 < mix V v.val (ε b).succ
    rw [mix_coord]
    refine Finset.sum_pos' (fun i _ => mul_nonneg (hv i).le ((vert_mem h i).1.1 (ε b)))
      ⟨Fin.last n, Finset.mem_univ _, ?_⟩
    rw [(h.cone _ _ hSl).2, cpt_succ, if_pos (hmemS b)]
    exact mul_pos (hv _) (inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, hmemS b⟩)))
  · show q.2 (pushS ε l1) = q.2 (clamp q.1 (Fin.tail (mix V v.val)))
    rw [clamp_of_mem hmem.1]
    refine congrArg q.2 (Subtype.ext ?_)
    show push ε l1.val = Fin.tail (mix V v.val)
    rw [hl1v]
    exact push_restrict hε.injective _ h0l
  · funext w
    show φ M ⟨e, fun x => q.2 (pushS ε x)⟩ (mix V1 w.val) = φ M q (mix V w.val)
    rw [hmixlift, φ_face q ε _ (mix_mem hA1 w).1]

/-! ### Uniqueness -/

lemma all_none {q : Par M.space} {n : ℕ} {V : Fin (n + 1) → Euc (q.1 + 2)}
    {κ : Fin (n + 1) → Option (Finset (Fin (q.1 + 1)))} (h : Adm M U₀ q V κ)
    (hk : κ (Fin.last n) = none) : ∀ i, κ i = none := by
  intro i
  by_contra hne
  obtain ⟨S, hS⟩ := Option.ne_none_iff_exists'.mp hne
  rcases lt_or_eq_of_le (Fin.le_last i) with hl | he
  · obtain ⟨S', hS', _⟩ := h.up _ _ hl S hS
    rw [hk] at hS'; cases hS'
  · rw [he, hk] at hS; cases hS

lemma gauge_centre (d : ℕ) : gauge (centre d) = 0 := by
  unfold gauge
  have h1 : |2 * centre d 0 - 1| = 0 := by
    rw [show centre d 0 = 1 / 2 from cpt_zero _]
    norm_num
  have h2 : ∀ a : Fin (d + 1), 1 - ((d : ℝ) + 1) * centre d a.succ = 0 := fun a => by
    have : ((d : ℝ) + 1) ≠ 0 := by positivity
    rw [centre_succ, mul_inv_cancel₀ this, sub_self]
  simp only [h1, h2, Finset.sup'_const, max_self]

lemma gauge_top {q : Par M.space} {n : ℕ} {V : Fin (n + 1) → Euc (q.1 + 2)}
    {κ : Fin (n + 1) → Option (Finset (Fin (q.1 + 1)))} (h : Adm M U₀ q V κ)
    (hlast : κ (Fin.last n) = some Finset.univ) (v : Δ n) (hv : ∀ j, 0 < v.val j) :
    gauge (mix V v.val) = 1 - v.val (Fin.last n) := by
  cases n with
  | zero =>
    have h1 : v.val (Fin.last 0) = 1 := by
      have : ∑ i : Fin 1, v.val i = 1 := v.property.2
      simpa using this
    have h2 : mix V v.val = centre q.1 := by
      rw [mix_apply, Fin.sum_univ_one]
      have h3 : v.val 0 = 1 := h1
      rw [h3, one_smul]
      exact (h.cone _ _ hlast).2
    rw [h2, gauge_centre, h1, sub_self]
  | succ m =>
    obtain ⟨w, _, hmw, hlt⟩ := adm_split h hlast v hv
    rw [gauge_mix _ _ _ hlt.le hmw, gauge_face h hlast w, mul_one]

lemma cone_unique (hS : Setup M B U₀ T) : ∀ (n : ℕ) (q q' : Par M.space), q ∈ T → q' ∈ T →
    ∀ (V : Fin (n + 1) → Euc (q.1 + 2)) (κ : Fin (n + 1) → Option (Finset (Fin (q.1 + 1)))),
    Adm M U₀ q V κ → κ (Fin.last n) ≠ none →
    ∀ (n' : ℕ) (V' : Fin (n' + 1) → Euc (q'.1 + 2))
      (κ' : Fin (n' + 1) → Option (Finset (Fin (q'.1 + 1)))),
    Adm M U₀ q' V' κ' → κ' (Fin.last n') ≠ none →
    ∀ (v : Δ n) (v' : Δ n'), (∀ j, 0 < v.val j) → (∀ j, 0 < v'.val j) →
    cm M q V v = cm M q' V' v' →
    (⟨n, cm M q V⟩ : Par (Euc (M.amb + 1))) = ⟨n', cm M q' V'⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q q' hq hq' V κ hA hc n' V' κ' hA' hc' v v' hv hv' heq
    obtain ⟨r, V1, κ1, l1, hr, hA1, hlast, hl1, hx, hm, hcm⟩ := cone_normalize hS hq hA hc v hv
    obtain ⟨r', V1', κ1', l1', hr', hA1', hlast', hl1', hx', hm', hcm'⟩ :=
      cone_normalize hS hq' hA' hc' v' hv'
    have hval : ∀ (p r : Par M.space) (k : ℕ) (W : Fin (k + 1) → Euc (p.1 + 2)) (u : Δ k) (l : Δ r.1),
        mix W u.val ∈ prism p.1 → r.2 l = p.2 (clamp p.1 (Fin.tail (mix W u.val))) →
        cm M p W u = ins (mix W u.val 0) (M.emb (r.2 l)) := by
      intro p r k W u l hmem hx
      show φ M p (mix W u.val) = _
      rw [hx, φ_of_mem M p _ hmem.1, clamp_of_mem hmem.1]
    have hpt : mix V v.val 0 = mix V' v'.val 0 ∧ r.2 l1 = r'.2 l1' := by
      rw [hval q r n V v l1 (mix_mem hA v) hx, hval q' r' n' V' v' l1' (mix_mem hA' v') hx'] at heq
      obtain ⟨a, b⟩ := ins_injective heq
      exact ⟨a, hS.emb b⟩
    have hrx : r.2 l1 ∈ B := hS.subT r hr (mem_range_self _)
    have hrr : r' = r := by
      obtain ⟨p, _, hu⟩ := hS.uniqT (r.2 l1) hrx
      rw [hu r ⟨hr, l1, hl1, rfl⟩, hu r' ⟨hr', l1', hl1', hpt.2.symm⟩]
    subst r'
    have hll : l1' = l1 := (hS.niceT r hr).inj hpt.2.symm
    subst l1'
    have hz : mix V1 v.val = mix V1' v'.val := by rw [hm, hm', hpt.1]
    rw [← hcm, ← hcm']
    have hg := gauge_top hA1 hlast v hv
    have hg' := gauge_top hA1' hlast' v' hv'
    rw [← hz] at hg'
    have hβ : v.val (Fin.last n) = v'.val (Fin.last n') := by linarith
    clear hcm hcm' hm hm' hx hx' heq hpt hg hg' hrx hval
    cases n with
    | zero =>
      cases n' with
      | zero =>
        have e1 : V1 = V1' := by
          funext i
          have hi : i = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
          rw [hi, (hA1.cone _ _ hlast).2, (hA1'.cone _ _ hlast').2]
        rw [e1]
      | succ m' =>
        exfalso
        have h1 : v.val (Fin.last 0) = 1 := by
          have : ∑ i : Fin 1, v.val i = 1 := v.property.2
          simpa using this
        obtain ⟨_, _, _, h2⟩ := adm_split hA1' hlast' v' hv'
        rw [← hβ, h1] at h2
        exact lt_irrefl _ h2
    | succ m =>
      cases n' with
      | zero =>
        exfalso
        have h1 : v'.val (Fin.last 0) = 1 := by
          have : ∑ i : Fin 1, v'.val i = 1 := v'.property.2
          simpa using this
        obtain ⟨_, _, _, h2⟩ := adm_split hA1 hlast v hv
        rw [hβ, h1] at h2
        exact lt_irrefl _ h2
      | succ m' =>
        obtain ⟨w, hw, hmw, hlt⟩ := adm_split hA1 hlast v hv
        obtain ⟨w', hw', hmw', _⟩ := adm_split hA1' hlast' v' hv'
        have hzz : mix (V1 ∘ Fin.castSucc) w.val = mix (V1' ∘ Fin.castSucc) w'.val := by
          rw [hmw, hmw', ← hβ] at hz
          exact smul_right_injective (Euc (r.1 + 2))
            (by linarith : (1 - v.val (Fin.last (m + 1))) ≠ 0) (add_right_cancel hz)
        have hB1 := adm_comp hA1 Fin.castSucc Fin.strictMono_castSucc
        have hB1' := adm_comp hA1' Fin.castSucc Fin.strictMono_castSucc
        have hcells : (⟨m, cm M r (V1 ∘ Fin.castSucc)⟩ : Par (Euc (M.amb + 1))) =
            ⟨m', cm M r (V1' ∘ Fin.castSucc)⟩ := by
          have hcm1 : cm M r (V1 ∘ Fin.castSucc) w = cm M r (V1' ∘ Fin.castSucc) w' := by
            show φ M r (mix _ w.val) = φ M r (mix _ w'.val)
            rw [hzz]
          have ht : mix (V1 ∘ Fin.castSucc) w.val 0 = mix (V1' ∘ Fin.castSucc) w'.val 0 := by
            rw [hzz]
          by_cases hk : (κ1 ∘ Fin.castSucc) (Fin.last m) = none
          · have hk' : (κ1' ∘ Fin.castSucc) (Fin.last m') = none := by
              by_contra hne
              have h1 := cone_time hB1' hne w' hw'
              rcases base_cell hS hr hB1 (all_none hB1 hk) with ⟨_, _, _, h0⟩ | ⟨_, _, _, h0⟩
              · rw [← ht, h0 w] at h1; exact lt_irrefl _ h1.1
              · rw [← ht, h0 w] at h1; exact lt_irrefl _ h1.2
            rcases base_cell hS hr hB1 (all_none hB1 hk) with ⟨τ, hτ, hc1, h0⟩ | ⟨τ, hτ, hc1, h0⟩ <;>
              rcases base_cell hS hr hB1' (all_none hB1' hk') with
                ⟨τ', hτ', hc1', h0'⟩ | ⟨τ', hτ', hc1', h0'⟩
            · have he : τ w = τ' w' := by
                rw [hc1, hc1'] at hcm1
                exact hS.emb (ins_injective hcm1).2
              have hp : (⟨m, τ⟩ : Par M.space) = ⟨m', τ'⟩ := by
                obtain ⟨p, _, hu⟩ := hS.uniqU (τ w)
                rw [hu ⟨m, τ⟩ ⟨hτ, w, hw, rfl⟩, hu ⟨m', τ'⟩ ⟨hτ', w', hw', he.symm⟩]
              rw [funext hc1, funext hc1']
              exact congrArg (fun p : Par M.space =>
                (⟨p.1, fun x => ins 0 (M.emb (p.2 x))⟩ : Par (Euc (M.amb + 1)))) hp
            · rw [h0 w, h0' w'] at ht; exact absurd ht zero_ne_one
            · rw [h0 w, h0' w'] at ht; exact absurd ht one_ne_zero
            · have he : τ w = τ' w' := by
                rw [hc1, hc1'] at hcm1
                exact hS.emb (ins_injective hcm1).2
              have hp : (⟨m, τ⟩ : Par M.space) = ⟨m', τ'⟩ := by
                obtain ⟨p, _, hu⟩ := hS.uniqT (τ w) (hS.subT _ hτ (mem_range_self w))
                rw [hu ⟨m, τ⟩ ⟨hτ, w, hw, rfl⟩, hu ⟨m', τ'⟩ ⟨hτ', w', hw', he.symm⟩]
              rw [funext hc1, funext hc1']
              exact congrArg (fun p : Par M.space =>
                (⟨p.1, fun x => ins 1 (M.emb (p.2 x))⟩ : Par (Euc (M.amb + 1)))) hp
          · have hk' : (κ1' ∘ Fin.castSucc) (Fin.last m') ≠ none := by
              intro hn
              have h1 := cone_time hB1 hk w hw
              rcases base_cell hS hr hB1' (all_none hB1' hn) with ⟨_, _, _, h0⟩ | ⟨_, _, _, h0⟩
              · rw [ht, h0 w'] at h1; exact lt_irrefl _ h1.1
              · rw [ht, h0 w'] at h1; exact lt_irrefl _ h1.2
            exact ih m (Nat.lt_succ_self m) r r hr hr _ _ hB1 hk m' _ _ hB1' hk' w w' hw hw' hcm1
        obtain rfl : m = m' := congrArg Sigma.fst hcells
        have hfun : cm M r (V1 ∘ Fin.castSucc) = cm M r (V1' ∘ Fin.castSucc) :=
          sigma_mk_injective hcells
        have hVV : V1 = V1' := by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [(hA1.cone _ _ hlast).2, (hA1'.cone _ _ hlast').2]
          · have h1 := congrFun hfun (vtxS j)
            change φ M r (mix (V1 ∘ Fin.castSucc) (vtx j)) =
              φ M r (mix (V1' ∘ Fin.castSucc) (vtx j)) at h1
            rw [mix_vtx, mix_vtx] at h1
            exact φ_injOn M hS.emb r (hS.niceT r hr).inj (vert_mem hB1 j) (vert_mem hB1' j) h1
        rw [hVV]

end ImplicitAtlas.Full.EQ.MFPLTriRel

end
