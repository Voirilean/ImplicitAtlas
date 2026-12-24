import ImplicitAtlas.Specs.Full.HA.OpenCechSupports

/-! Pardon A.4.1 (Remark): prism homotopy between two refinement maps which differ at a single
index.  The cochain is `(Hz)(s) = ∑_{s j = b} (-1)^j z(f s₀, …, f sⱼ, g sⱼ, f s_{j+1}, …)`;
for alternating `z` all degenerate tuples drop out, so no alternation over `R` is needed. -/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA
open scoped Topology DirectSum
open Classical
noncomputable section
namespace ImplicitAtlas.Full.HA.FiniteFiberRefinement.PrismOnePoint

variable {R X : Type} [CommRing R] [TopologicalSpace X]

private theorem val_succAbove' {n : ℕ} (q : Fin (n + 1)) (i : Fin n) :
    (q.succAbove i : ℕ) = if (i : ℕ) < q then (i : ℕ) else i + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def]

private theorem face_perm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    ∃ ρ : Equiv.Perm (Fin n), (∀ m, σ (i.succAbove m) = (σ i).succAbove (ρ m)) ∧
      Equiv.Perm.sign ρ = Equiv.Perm.sign σ * (-1) ^ (i : ℕ) * (-1) ^ ((σ i : Fin (n + 1)) : ℕ) := by
  set π : Equiv.Perm (Fin (n + 1)) :=
    ((Fin.cycleRange i).symm.trans σ).trans (Fin.cycleRange (σ i)) with hπ
  have h0 : π 0 = 0 := by
    simp [hπ, Equiv.trans_apply, Fin.cycleRange_symm_zero, Fin.cycleRange_self]
  obtain ⟨⟨q, ρ⟩, hq⟩ := Equiv.Perm.decomposeFin.symm.surjective π
  have q0 : q = 0 := by rw [← h0, ← hq, Equiv.Perm.decomposeFin_symm_apply_zero]
  subst q0
  refine ⟨ρ, fun m => ?_, ?_⟩
  · have h1 : π m.succ = (ρ m).succ := by
      rw [← hq, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self]; rfl
    have h2 : Fin.cycleRange (σ i) (σ (i.succAbove m)) = (ρ m).succ := by
      rw [← h1, hπ]; simp [Equiv.trans_apply, Fin.cycleRange_symm_succ]
    have h3 := congrArg (Fin.cycleRange (σ i)).symm h2
    rwa [Equiv.symm_apply_apply, Fin.cycleRange_symm_succ] at h3
  · have h1 : Equiv.Perm.sign π = Equiv.Perm.sign ρ := by
      rw [← hq, Equiv.Perm.decomposeFin.symm_sign]; simp
    rw [← h1, hπ, Equiv.Perm.sign_trans, Equiv.Perm.sign_trans, Equiv.Perm.sign_symm,
      Fin.sign_cycleRange, Fin.sign_cycleRange]
    simp only [mul_comm, mul_left_comm]

private theorem res_res (F : OpenModule R X) {U₁ U₂ U₃ : Opens X} (h : U₂ ≤ U₁) (k : U₃ ≤ U₂)
    (x : F.obj U₁) :
    (F.res U₂ U₃ k).hom ((F.res U₁ U₂ h).hom x) = (F.res U₁ U₃ (k.trans h)).hom x :=
  F.res_res_apply h k x

private theorem res_congr (F : OpenModule R X) {V : OpenCechCover X} {n : ℕ}
    (z : CechCochains F V n) {t t' : Fin (n + 1) → V.ι} (h : t = t') {U : Opens X}
    (h₁ : U ≤ cechPatch V t) (h₂ : U ≤ cechPatch V t') :
    (F.res _ U h₁).hom (z t) = (F.res _ U h₂).hom (z t') := by
  subst h; rfl

/-- The tuple `(f s₀, …, f sⱼ, g sⱼ, f s_{j+1}, …)`. -/
private def doubled {V W : OpenCechCover X} (f g : CoverRefinement V W) {n : ℕ}
    (s : Fin (n + 1) → W.ι) (j : Fin (n + 1)) : Fin (n + 2) → V.ι :=
  Fin.insertNth (α := fun _ => V.ι) j.succ (g.toFun (s j)) (f.toFun ∘ s)

private theorem doubled_same {V W : OpenCechCover X} (f g : CoverRefinement V W) {n : ℕ}
    (s : Fin (n + 1) → W.ι) (j : Fin (n + 1)) : doubled f g s j j.succ = g.toFun (s j) := by
  simp [doubled]

private theorem doubled_succAbove {V W : OpenCechCover X} (f g : CoverRefinement V W) {n : ℕ}
    (s : Fin (n + 1) → W.ι) (j r : Fin (n + 1)) :
    doubled f g s j (j.succ.succAbove r) = f.toFun (s r) := by
  simp [doubled]

private theorem patch_le_doubled {V W : OpenCechCover X} (f g : CoverRefinement V W) {n : ℕ}
    (s : Fin (n + 1) → W.ι) (j : Fin (n + 1)) :
    cechPatch W s ≤ cechPatch V (doubled f g s j) := by
  intro x hx m
  refine Fin.succAboveCases (α := fun m => x ∈ V.set (doubled f g s j m)) j.succ ?_
    (fun r => ?_) m
  · dsimp only; rw [doubled_same]; exact g.le (s j) (hx j)
  · dsimp only; rw [doubled_succAbove]; exact f.le (s r) (hx r)

private def term (F : OpenModule R X) {V W : OpenCechCover X} (f g : CoverRefinement V W) {n : ℕ}
    (z : CechCochains F V (n + 1)) (s : Fin (n + 1) → W.ι) (j : Fin (n + 1)) :
    F.obj (cechPatch W s) :=
  (F.res (cechPatch V (doubled f g s j)) (cechPatch W s) (patch_le_doubled f g s j)).hom
    (z (doubled f g s j))

/-- The prism cochain. -/
noncomputable def prismOnePoint (F : OpenModule R X) {V W : OpenCechCover X}
    (f g : CoverRefinement V W) (b : W.ι) (p : ℕ) (z : CechCochains F V (p + 1)) :
    CechCochains F W p :=
  fun s => ∑ j : Fin (p + 1), if s j = b then ((-1 : ℤ) ^ (j : ℕ)) • term F f g z s j else 0

private theorem prism_noninj (F : OpenModule R X) {V W : OpenCechCover X}
    (f g : CoverRefinement V W) (b : W.ι) {p : ℕ} (z : CechCochains F V (p + 1))
    (hz : z ∈ cechAlt F V (p + 1)) (s : Fin (p + 1) → W.ι) (hs : ¬ Function.Injective s) :
    prismOnePoint F f g b p z s = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  have hni : ¬ Function.Injective (doubled f g s j) := by
    intro hinj
    refine hs fun a c hac => ?_
    have h : doubled f g s j (j.succ.succAbove a) = doubled f g s j (j.succ.succAbove c) := by
      rw [doubled_succAbove, doubled_succAbove, hac]
    exact Fin.succAbove_right_injective (hinj h)
  have h0 : term F f g z s j = 0 := by rw [term, hz.1 _ hni, map_zero]
  rw [h0, smul_zero, ite_self]

private theorem term_perm (F : OpenModule R X) {V W : OpenCechCover X}
    (f g : CoverRefinement V W) {n : ℕ} (z : CechCochains F V (n + 1))
    (hz : z ∈ cechAlt F V (n + 1)) (s : Fin (n + 1) → W.ι) (σ : Equiv.Perm (Fin (n + 1)))
    (j : Fin (n + 1)) :
    ((-1 : ℤ) ^ (j : ℕ)) •
        (F.res (cechPatch W (s ∘ σ)) (cechPatch W s) (cechPatch_le_comp W s σ)).hom
          (term F f g z (s ∘ σ) j) =
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ) •
        (((-1 : ℤ) ^ ((σ j : Fin (n + 1)) : ℕ)) • term F f g z s (σ j)) := by
  set τ : Equiv.Perm (Fin (n + 2)) :=
    ((Fin.cycleRange j.succ).trans (Equiv.Perm.decomposeFin.symm (0, σ))).trans
      (Fin.cycleRange (σ j).succ).symm with hτdef
  have hτ0 : τ j.succ = (σ j).succ := by
    simp [hτdef, Equiv.trans_apply, Fin.cycleRange_self, Fin.cycleRange_symm_zero]
  have hτ1 : ∀ r, τ (j.succ.succAbove r) = (σ j).succ.succAbove (σ r) := by
    intro r
    simp [hτdef, Equiv.trans_apply, Fin.cycleRange_succAbove, Fin.cycleRange_symm_succ]
  have hτ : doubled f g (s ∘ σ) j = doubled f g s (σ j) ∘ τ := by
    funext m
    refine Fin.succAboveCases
      (α := fun m => doubled f g (s ∘ σ) j m = (doubled f g s (σ j) ∘ τ) m) j.succ ?_
      (fun r => ?_) m
    · dsimp only; rw [Function.comp_apply, hτ0, doubled_same, doubled_same]; rfl
    · dsimp only; rw [Function.comp_apply, hτ1, doubled_succAbove, doubled_succAbove]; rfl
  have hsign : Equiv.Perm.sign τ =
      Equiv.Perm.sign σ * (-1) ^ (j : ℕ) * (-1) ^ ((σ j : Fin (n + 1)) : ℕ) := by
    rw [hτdef, Equiv.Perm.sign_trans, Equiv.Perm.sign_trans, Equiv.Perm.sign_symm,
      Fin.sign_cycleRange, Fin.sign_cycleRange, Equiv.Perm.decomposeFin.symm_sign]
    simp [pow_succ, mul_comm, mul_left_comm]
  have h1 := patch_le_doubled f g s (σ j)
  have key : (F.res (cechPatch W (s ∘ σ)) (cechPatch W s) (cechPatch_le_comp W s σ)).hom
        (term F f g z (s ∘ σ) j) =
      ((Equiv.Perm.sign τ : ℤˣ) : ℤ) • term F f g z s (σ j) := by
    rw [term, res_res, res_congr F z hτ _ (h1.trans (cechPatch_le_comp V _ τ)),
      ← res_res F (cechPatch_le_comp V (doubled f g s (σ j)) τ) h1, hz.2 τ, map_zsmul]
    rfl
  rw [key, hsign, smul_smul, smul_smul]
  congr 1
  have ha : ((-1 : ℤ) ^ (j : ℕ)) * (-1) ^ (j : ℕ) = 1 := by rw [← mul_pow]; simp
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  linear_combination
    (((Equiv.Perm.sign σ : ℤˣ) : ℤ) * (-1) ^ ((σ j : Fin (n + 1)) : ℕ)) * ha

private theorem prism_mem (F : OpenModule R X) {V W : OpenCechCover X}
    (f g : CoverRefinement V W) (b : W.ι) {p : ℕ} (z : CechCochains F V (p + 1))
    (hz : z ∈ cechAlt F V (p + 1)) : prismOnePoint F f g b p z ∈ cechAlt F W p := by
  refine ⟨fun s hs => prism_noninj F f g b z hz s hs, fun σ s => ?_⟩
  simp only [prismOnePoint, map_sum, Finset.smul_sum]
  rw [← Equiv.sum_comp σ (fun k => ((Equiv.Perm.sign σ : ℤˣ) : ℤ) •
    if s k = b then ((-1 : ℤ) ^ (k : ℕ)) • term F f g z s k else 0)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : s (σ j) = b
  · rw [if_pos (show (s ∘ σ) j = b from h), if_pos h, map_zsmul]
    exact term_perm F f g z hz s σ j
  · rw [if_neg (show (s ∘ σ) j ≠ b from h), if_neg h, map_zero, smul_zero]

private theorem cechD_noninj (F : OpenModule R X) {W : OpenCechCover X} {p : ℕ}
    (c : CechCochains F W p) (hc : c ∈ cechAlt F W p) (t : Fin (p + 2) → W.ι)
    (a a' : Fin (p + 2)) (haa : a ≠ a') (h : t a = t a') : cechD F W p c t = 0 := by
  have hdef : cechD F W p c t = ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
      (F.res (cechPatch W (t ∘ i.succAbove)) (cechPatch W t)
        (cechPatch_le_comp W t i.succAbove)).hom (c (t ∘ i.succAbove)) := rfl
  rw [hdef, Finset.sum_eq_add a a' haa]
  rotate_left
  · intro i _ hi
    obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq (x := a) (y := i) (Ne.symm hi.1)
    obtain ⟨m', hm'⟩ := Fin.exists_succAbove_eq (x := a') (y := i) (Ne.symm hi.2)
    have hni : ¬ Function.Injective (t ∘ i.succAbove) := by
      intro hinj
      have e : m = m' := hinj (by simp only [Function.comp_apply, hm, hm', h])
      exact haa (by rw [← hm, ← hm', e])
    rw [hc.1 _ hni, map_zero, smul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun h => absurd (Finset.mem_univ _) h
  obtain ⟨ρ, hρ, hsign⟩ := face_perm (Equiv.swap a a') a
  rw [Equiv.swap_apply_left] at hρ hsign
  rw [Equiv.Perm.sign_swap haa] at hsign
  have e : t ∘ a.succAbove = (t ∘ a'.succAbove) ∘ ρ := by
    funext m
    have hs : t (Equiv.swap a a' (a.succAbove m)) = t (a.succAbove m) := by
      rw [Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1, h]
      · rw [h2, h]
      · rfl
    simp only [Function.comp_apply, ← hρ]
    exact hs.symm
  have h1 : cechPatch W t ≤ cechPatch W (t ∘ a'.succAbove) := cechPatch_le_comp W t a'.succAbove
  have key : (F.res (cechPatch W (t ∘ a.succAbove)) (cechPatch W t)
        (cechPatch_le_comp W t a.succAbove)).hom (c (t ∘ a.succAbove)) =
      ((Equiv.Perm.sign ρ : ℤˣ) : ℤ) •
        (F.res (cechPatch W (t ∘ a'.succAbove)) (cechPatch W t) h1).hom (c (t ∘ a'.succAbove)) := by
    rw [res_congr F c e _ (h1.trans (cechPatch_le_comp W _ ρ)),
      ← res_res F (cechPatch_le_comp W (t ∘ a'.succAbove) ρ) h1, hc.2 ρ, map_zsmul]
  rw [key, smul_smul, ← add_smul]
  have h2 : ((-1 : ℤ) ^ (a : ℕ)) * ((Equiv.Perm.sign ρ : ℤˣ) : ℤ) + (-1) ^ (a' : ℕ) = 0 := by
    have ha : ((-1 : ℤ) ^ (a : ℕ)) * (-1) ^ (a : ℕ) = 1 := by rw [← mul_pow]; simp
    rw [hsign]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    linear_combination (-((-1 : ℤ) ^ (a' : ℕ))) * ha
  rw [h2, zero_smul]

/-- Two refinement maps differing only at `b` are homotopic on alternating cocycles. -/
theorem onePoint_prism : ∀ (F : OpenModule R X) {V W : OpenCechCover X}
    (f g : CoverRefinement V W) (b : W.ι), (∀ β, β ≠ b → f.toFun β = g.toFun β) →
    ∀ (p : ℕ) (z : CechCochains F V (p + 1)), z ∈ cechAlt F V (p + 1) →
      prismOnePoint F f g b p z ∈ cechAlt F W p ∧
      (∀ s : Fin (p + 1) → W.ι, (∀ j, s j ≠ b) → prismOnePoint F f g b p z s = 0) ∧
      (z ∈ cechCocycles F V (p + 1) → cechD F W p (prismOnePoint F f g b p z)
        = cechMap (𝟙 F.diagram) g (p + 1) z - cechMap (𝟙 F.diagram) f (p + 1) z) := by
  intro F V W f g b hfg p z hz
  refine ⟨prism_mem F f g b z hz, fun s hs => Finset.sum_eq_zero fun j _ => if_neg (hs j),
    fun hzc => ?_⟩
  funext t
  rw [Pi.sub_apply]
  have hL : cechD F W p (prismOnePoint F f g b p z) t = ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
      (F.res (cechPatch W (t ∘ i.succAbove)) (cechPatch W t)
        (cechPatch_le_comp W t i.succAbove)).hom (prismOnePoint F f g b p z (t ∘ i.succAbove)) :=
    rfl
  have hG : cechMap (𝟙 F.diagram) g (p + 1) z t =
      (F.res (cechPatch V (g.toFun ∘ t)) (cechPatch W t) (cechPatch_refine g t)).hom
        (z (g.toFun ∘ t)) := rfl
  have hF : cechMap (𝟙 F.diagram) f (p + 1) z t =
      (F.res (cechPatch V (f.toFun ∘ t)) (cechPatch W t) (cechPatch_refine f t)).hom
        (z (f.toFun ∘ t)) := rfl
  by_cases h1 : ∃ k, t k = b
  swap
  · have h1' : ∀ k, t k ≠ b := fun k hk => h1 ⟨k, hk⟩
    have e : g.toFun ∘ t = f.toFun ∘ t := funext fun r => (hfg _ (h1' r)).symm
    rw [hG, hF, res_congr F z e _ (cechPatch_refine f t), sub_self, hL]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : prismOnePoint F f g b p z (t ∘ i.succAbove) = 0 :=
      Finset.sum_eq_zero fun j _ => if_neg (h1' _)
    rw [h0, map_zero, smul_zero]
  obtain ⟨k, hk⟩ := h1
  by_cases h2 : ∃ l, l ≠ k ∧ t l = b
  · obtain ⟨l, hlk, hl⟩ := h2
    have hni : ∀ e : W.ι → V.ι, ¬ Function.Injective (e ∘ t) := fun e hinj =>
      hlk (hinj (by simp only [Function.comp_apply, hl, hk]))
    rw [cechD_noninj F _ (prism_mem F f g b z hz) t l k hlk (hl.trans hk.symm), hG, hF,
      hz.1 _ (hni g.toFun), hz.1 _ (hni f.toFun), map_zero, map_zero, sub_self]
  have h2' : ∀ l, l ≠ k → t l ≠ b := fun l hl e => h2 ⟨l, hl, e⟩
  have hle : cechPatch W t ≤ cechPatch V (doubled f g t k) := patch_le_doubled f g t k
  set Q : Fin (p + 3) → F.obj (cechPatch W t) := fun m =>
    (F.res (cechPatch V (doubled f g t k ∘ m.succAbove)) (cechPatch W t)
      (hle.trans (cechPatch_le_comp V (doubled f g t k) m.succAbove))).hom
      (z (doubled f g t k ∘ m.succAbove)) with hQ
  have hcoc : ∑ m : Fin (p + 3), ((-1 : ℤ) ^ (m : ℕ)) • Q m = 0 := by
    have h0 : cechD F V (p + 1) z (doubled f g t k) = 0 := by
      rw [show cechD F V (p + 1) z = 0 from LinearMap.mem_ker.mp hzc.2]; rfl
    have h0' : (∑ m : Fin (p + 3), ((-1 : ℤ) ^ (m : ℕ)) •
        (F.res (cechPatch V (doubled f g t k ∘ m.succAbove)) (cechPatch V (doubled f g t k))
          (cechPatch_le_comp V (doubled f g t k) m.succAbove)).hom
          (z (doubled f g t k ∘ m.succAbove))) = 0 := h0
    have h3 := congrArg (F.res (cechPatch V (doubled f g t k)) (cechPatch W t) hle).hom h0'
    rw [map_sum, map_zero] at h3
    refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) h3
    rw [map_zsmul, res_res]
  have hQf : Q k.succ = cechMap (𝟙 F.diagram) f (p + 1) z t := by
    rw [hF, hQ]
    refine res_congr F z ?_ _ _
    funext r
    rw [Function.comp_apply, doubled_succAbove]; rfl
  have hQg : Q k.castSucc = cechMap (𝟙 F.diagram) g (p + 1) z t := by
    rw [hG, hQ]
    refine res_congr F z ?_ _ _
    funext r
    rw [Function.comp_apply, Function.comp_apply]
    by_cases hr : r = k
    · subst hr
      rw [Fin.succAbove_castSucc_self, doubled_same]
    · have e : k.castSucc.succAbove r = k.succ.succAbove r := by
        apply Fin.ext
        have : (r : ℕ) ≠ k := Fin.val_ne_of_ne hr
        simp only [val_succAbove', Fin.val_succ, Fin.coe_castSucc]
        split_ifs <;> omega
      rw [e, doubled_succAbove]
      exact hfg _ (h2' r hr)
  have hsplit : ∀ G : Fin (p + 3) → F.obj (cechPatch W t),
      ∑ m, G m = G k.succ + (G k.castSucc +
        ∑ a : Fin (p + 1), G (k.succ.succAbove (k.succAbove a))) := by
    intro G
    rw [Fin.sum_univ_succAbove G k.succ,
      Fin.sum_univ_succAbove (fun c => G (k.succ.succAbove c)) k, Fin.succAbove_succ_self]
  have hterm : ∀ a : Fin (p + 1), ((-1 : ℤ) ^ ((k.succAbove a : Fin (p + 2)) : ℕ)) •
      (F.res (cechPatch W (t ∘ (k.succAbove a).succAbove)) (cechPatch W t)
        (cechPatch_le_comp W t (k.succAbove a).succAbove)).hom
        (prismOnePoint F f g b p z (t ∘ (k.succAbove a).succAbove)) =
      ((-1 : ℤ) ^ ((k : ℕ) + 1)) •
        (((-1 : ℤ) ^ ((k.succ.succAbove (k.succAbove a) : Fin (p + 3)) : ℕ)) •
          Q (k.succ.succAbove (k.succAbove a))) := by
    intro a
    set i : Fin (p + 2) := k.succAbove a with hi
    have hik : i ≠ k := Fin.succAbove_ne k a
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := k) (y := i) hik.symm
    have hp : prismOnePoint F f g b p z (t ∘ i.succAbove) =
        ((-1 : ℤ) ^ (j : ℕ)) • term F f g z (t ∘ i.succAbove) j := by
      unfold prismOnePoint
      rw [Finset.sum_eq_single j]
      · rw [if_pos (by rw [Function.comp_apply, hj, hk])]
      · intro j' _ hj'
        refine if_neg (h2' _ fun e => hj' ?_)
        exact Fin.succAbove_right_injective (e.trans hj.symm)
      · exact fun h => absurd (Finset.mem_univ _) h
    set m : Fin (p + 3) := k.succ.succAbove i with hm
    have hjv : (if (j : ℕ) < (i : ℕ) then (j : ℕ) else j + 1) = k := by
      rw [← val_succAbove']; exact congrArg Fin.val hj
    have hikv : (i : ℕ) ≠ k := Fin.val_ne_of_ne hik
    have hmv : (m : ℕ) = if (i : ℕ) < (k : ℕ) + 1 then (i : ℕ) else i + 1 := by
      rw [hm, val_succAbove', Fin.val_succ]
    have I1 : m.succAbove j.succ = k.succ := by
      apply Fin.ext
      simp only [val_succAbove', Fin.val_succ, hmv]
      split_ifs at hjv ⊢ <;> omega
    have I2 : ∀ r : Fin (p + 1),
        m.succAbove (j.succ.succAbove r) = k.succ.succAbove (i.succAbove r) := by
      intro r
      apply Fin.ext
      simp only [val_succAbove', Fin.val_succ, hmv]
      split_ifs at hjv ⊢ <;> omega
    have hv : doubled f g (t ∘ i.succAbove) j = doubled f g t k ∘ m.succAbove := by
      funext r'
      refine Fin.succAboveCases
        (α := fun r' => doubled f g (t ∘ i.succAbove) j r' =
          (doubled f g t k ∘ m.succAbove) r') j.succ ?_ (fun r => ?_) r'
      · dsimp only; rw [Function.comp_apply, I1, doubled_same, doubled_same, Function.comp_apply, hj]
      · dsimp only; rw [Function.comp_apply, I2, doubled_succAbove, doubled_succAbove]; rfl
    have hr : (F.res (cechPatch W (t ∘ i.succAbove)) (cechPatch W t)
        (cechPatch_le_comp W t i.succAbove)).hom (term F f g z (t ∘ i.succAbove) j) = Q m := by
      rw [hQ, term, res_res]
      exact res_congr F z hv _ _
    have hs : (k : ℕ) + 1 + (m : ℕ) = (i : ℕ) + (j : ℕ) + 2 := by
      rw [hmv]
      split_ifs at hjv ⊢ <;> omega
    rw [hp, map_zsmul, hr, smul_smul, smul_smul, ← pow_add, ← pow_add, hs,
      pow_add (-1 : ℤ) ((i : ℕ) + (j : ℕ)) 2]
    simp
  have hzero : prismOnePoint F f g b p z (t ∘ k.succAbove) = 0 :=
    Finset.sum_eq_zero fun j _ => if_neg (h2' _ (Fin.succAbove_ne k j))
  rw [hL, Fin.sum_univ_succAbove _ k, hzero, map_zero, smul_zero, zero_add,
    Finset.sum_congr rfl (fun a _ => hterm a), ← Finset.smul_sum]
  rw [hsplit] at hcoc
  have hS : (∑ a : Fin (p + 1),
        ((-1 : ℤ) ^ ((k.succ.succAbove (k.succAbove a) : Fin (p + 3)) : ℕ)) •
          Q (k.succ.succAbove (k.succAbove a))) =
      -(((-1 : ℤ) ^ ((k : ℕ) + 1)) • Q k.succ) - ((-1 : ℤ) ^ (k : ℕ)) • Q k.castSucc := by
    rw [Fin.val_succ, Fin.coe_castSucc, ← add_assoc] at hcoc
    rw [eq_neg_of_add_eq_zero_right hcoc]
    abel
  have e1 : (-1 : ℤ) ^ ((k : ℕ) + 1 + ((k : ℕ) + 1)) = 1 :=
    Even.neg_one_pow ⟨(k : ℕ) + 1, rfl⟩
  have e2 : (-1 : ℤ) ^ ((k : ℕ) + 1 + (k : ℕ)) = -1 :=
    Odd.neg_one_pow ⟨(k : ℕ), by ring⟩
  rw [hS, smul_sub, smul_neg, smul_smul, smul_smul, ← pow_add, ← pow_add, e1, e2, one_smul,
    neg_smul, one_smul, hQf, hQg]
  abel

end ImplicitAtlas.Full.HA.FiniteFiberRefinement.PrismOnePoint
